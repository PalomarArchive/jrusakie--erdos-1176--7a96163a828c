module

public import Puente.Conjuntos

@[expose] public section


/-!
# Internal functions, natural numbers, membership induction, collection and choice

Audit development (Claude Opus 5.6).
-/

namespace Puente
open OAI.PartitionConsistency

section
variable {M : Type} [SetModel M] {α β γ δ : Type} [Cod M α] [Cod M β] [Cod M γ] [Cod M δ]

/-! ### Internal functions -/

/-- The maps `α → β` that belong to the model (`α` small). -/
@[ext] structure Fn (M : Type) [SetModel M] (α β : Type) [Cod M α] [Cod M β] where
  toFun : α → β
  df : Df M toFun

instance : CoeFun (Fn M α β) fun _ => α → β := ⟨Fn.toFun⟩

theorem Fn.ext' {F G : Fn M α β} (h : ∀ a, F a = G a) : F = G := Fn.ext (funext h)

theorem fn_code_df (F : Fn M α β) : Df M (fun a => (a, F a)) := Df.id.pair F.df

theorem fn_pair_mem [Small M α] {F : Fn M α β} {a : α} {b : β} :
    (cd (a, b) : M) ε img (fun a => (a, F a)) ↔ b = F a := by
  rw [mem_img (fn_code_df F)]
  constructor
  · rintro ⟨a', h⟩
    have := cd_inj.1 h
    simp only [Prod.mk.injEq] at this
    rw [this.1]; exact this.2
  · rintro rfl; exact ⟨a, rfl⟩

noncomputable instance [Small M α] : Cod M (Fn M α β) where
  code F := img (fun a => (a, F a))
  inj F G h := Fn.ext' fun a => by
    have h1 : (cd (a, F a) : M) ε img (fun a => (a, F a)) := fn_pair_mem.2 rfl
    have h : img (M := M) (fun a => (a, F a)) = img (fun a => (a, G a)) := h
    rw [h] at h1; exact fn_pair_mem.1 h1
  dom' := by
    have hp : Df M (fun x : M => (∀ z : M, z ε x → ∃ w : α × β, z = cd w) ∧
      ∀ a : α, ∃ b : β, ∀ b' : β, (cd (a, b') : M) ε x ↔ b' = b) := by fun_prop
    refine hp.tr.congr fun v => ?_
    constructor
    · rintro ⟨F, h⟩
      refine ⟨_, rfl, ?_, fun a => ⟨F a, fun b' => ?_⟩⟩
      · rw [h]; intro z hz
        obtain ⟨a, h⟩ := (mem_img (fn_code_df F)).1 hz
        exact ⟨_, h⟩
      · rw [h]; exact fn_pair_mem
    · rintro ⟨x, h, h1, h2⟩
      change v 0 = x at h; subst h
      choose f hf using h2
      have hfd : Df M f := Df.of_unique (p := fun a b => (cd (a, b) : M) ε v 0) (by fun_prop) hf
      refine ⟨⟨f, hfd⟩, set_ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
      · obtain ⟨⟨a, b⟩, rfl⟩ := h1 z hz
        exact fn_pair_mem.2 ((hf a b).1 hz)
      · obtain ⟨a, rfl⟩ := (mem_img (fn_code_df ⟨f, hfd⟩)).1 hz
        exact (hf a _).2 rfl

theorem mem_cd_fn [Small M α] {F : Fn M α β} {a : α} {b : β} : (cd (a, b) : M) ε cd F ↔ b = F a := fn_pair_mem

theorem Df.app' [Small M α] : Df M (fun z : Fn M α β × α => z.1 z.2) :=
  Df.of_unique (p := fun z b => (cd (z.2, b) : M) ε cd z.1) (by fun_prop) fun _ _ => mem_cd_fn

@[fun_prop] theorem Df.app [Small M α] {F : γ → Fn M α β} {f : γ → α} (hF : Df M F) (hf : Df M f) :
    Df M (fun c => F c (f c)) := Df.app'.comp (hF.pair hf)

@[fun_prop] theorem Df.lam [Small M α] {h : γ → α → β} (H : Df M (fun z : γ × α => h z.1 z.2))
    (hh : ∀ c, Df M (h c)) : Df M (fun c => (⟨h c, hh c⟩ : Fn M α β)) :=
  Df.of_unique (p := fun c F => ∀ a, F a = h c a) (by fun_prop) fun _ _ =>
    ⟨fun e => Fn.ext' e, fun e a => by rw [e]⟩

instance [Small M α] [Small M β] : Small M (Fn M α β) :=
  Small.of_mem (pow (all M (α × β))) fun F => mem_pow.2 fun y hy => by
    obtain ⟨a, rfl⟩ := (mem_img (fn_code_df F)).1 hy
    exact mem_all (a, F a)

/-! ### Foundation and the natural numbers -/

theorem mem_irrefl (x : M) : ¬ x ε x := fun h => by
  obtain ⟨y, hy, h'⟩ := foundation' (x := sng x) ⟨x, mem_sng.2 rfl⟩
  rw [mem_sng.1 hy] at h'
  exact h' x h (mem_sng.2 rfl)

theorem mem_asymm {x y : M} (h : x ε y) : ¬ y ε x := fun h2 => by
  obtain ⟨z, hz, h'⟩ := foundation' (x := upair x y) ⟨x, mem_upair.2 (Or.inl rfl)⟩
  rcases mem_upair.1 hz with rfl | rfl
  · exact h' y h2 (mem_upair.2 (Or.inr rfl))
  · exact h' x h (mem_upair.2 (Or.inl rfl))

/-- The successor `x ∪ {x}`. -/
noncomputable def suc (x : M) : M := un x (sng x)
theorem mem_suc {x z : M} : z ε suc x ↔ z ε x ∨ z = x := by unfold suc; rw [mem_un, mem_sng]
@[fun_prop] theorem Df.suc {f : α → M} (hf : Df M f) : Df M (fun a => Puente.suc (f a)) := by
  unfold Puente.suc; fun_prop

theorem suc_inj {x y : M} (h : suc x = suc y) : x = y := by
  have h1 : x ε suc y := h ▸ mem_suc.2 (Or.inr rfl)
  have h2 : y ε suc x := h ▸ mem_suc.2 (Or.inr rfl)
  rcases mem_suc.1 h1 with h1 | h1
  · rcases mem_suc.1 h2 with h2 | h2
    · exact (mem_asymm h1 h2).elim
    · exact h2.symm
  · exact h1

theorem suc_ne_emp (x : M) : suc x ≠ emp := fun h => not_mem_emp (M := M) x (h ▸ mem_suc.2 (Or.inr rfl))

/-- `w` contains the empty set and is closed under successor. -/
def IsInd (w : M) : Prop := emp ε w ∧ ∀ x, x ε w → suc x ε w

theorem Df.isInd : Df M (IsInd (M := M)) := by unfold IsInd; fun_prop

theorem omega_ex : ∃ w : M, ∀ x, x ε w ↔ ∀ w', IsInd w' → x ε w' := by
  obtain ⟨W, ⟨z, hz, hz'⟩, hW⟩ := exists_infinite (M := M)
  have hi : IsInd W := by
    constructor
    · rwa [show (emp : M) = z from set_ext fun y => ⟨fun h => (not_mem_emp y h).elim, fun h => (hz' y h).elim⟩]
    · intro x hx
      obtain ⟨y, hy, h⟩ := hW x hx
      rwa [show suc x = y from set_ext fun u => mem_suc.trans (h u).symm]
  have := Df.isInd (M := M)
  obtain ⟨w, hw⟩ := sep' (M := M) (p := fun x => ∀ w', IsInd w' → x ε w') (by fun_prop) W
  exact ⟨w, fun x => (hw x).trans ⟨And.right, fun h => ⟨h W hi, h⟩⟩⟩

variable (M) in
/-- The set `ω` of the model. -/
noncomputable def omega : M := (omega_ex (M := M)).choose
theorem mem_omega {x : M} : x ε omega M ↔ ∀ w, IsInd w → x ε w := (omega_ex (M := M)).choose_spec x
theorem isInd_omega : IsInd (omega M) :=
  ⟨mem_omega.2 fun _ h => h.1, fun _ hx => mem_omega.2 fun w h => h.2 _ (mem_omega.1 hx w h)⟩

/-- The natural numbers of the model, some of which may be nonstandard. -/
abbrev Om (M : Type) [SetModel M] : Type := El (omega M)

namespace Om
/-- Zero. -/
noncomputable def zero : Om M := ⟨emp, isInd_omega.1⟩
/-- Successor. -/
noncomputable def succ (n : Om M) : Om M := ⟨suc n.1, isInd_omega.2 _ n.2⟩

@[fun_prop] theorem df_succ {f : α → Om M} (hf : Df M f) : Df M (fun a => succ (f a)) := by
  unfold succ; fun_prop

theorem succ_inj {m n : Om M} (h : succ m = succ n) : m = n := Subtype.ext (suc_inj (congrArg Subtype.val h))
theorem succ_ne_zero (n : Om M) : succ n ≠ zero := fun h => suc_ne_emp n.1 (congrArg Subtype.val h)

/-- Induction for the definable predicates. -/
theorem ind {p : Om M → Prop} (hp : Df M p) (h0 : p zero) (hs : ∀ n, p n → p (succ n)) (n : Om M) : p n := by
  have hi : IsInd (compr (M := M) p) := by
    refine ⟨(cd_mem_compr hp (a := zero)).2 h0, fun x hx => ?_⟩
    obtain ⟨n, rfl, hn⟩ := (mem_compr hp).1 hx
    exact (cd_mem_compr hp (a := succ n)).2 (hs n hn)
  exact (cd_mem_compr hp).1 (mem_omega.1 n.2 _ hi)

/-- Primitive recursion with parameters, for definable maps between coded types. -/
theorem rec_ex {x₀ : γ → α} {F : γ → Om M → α → α} (h0 : Df M x₀)
    (hF : Df M (fun z : γ × Om M × α => F z.1 z.2.1 z.2.2)) :
    ∃ g : γ → Om M → α, Df M (fun z : γ × Om M => g z.1 z.2) ∧ (∀ c, g c zero = x₀ c) ∧
      ∀ c n, g c (succ n) = F c n (g c n) := by
  let V : γ → Om M → α → Prop := fun c n a => ∃ s : M, (cd (n, a) : M) ε s ∧
    ∀ k b, (cd (k, b) : M) ε s → (k = zero ∧ b = x₀ c) ∨
      ∃ k' b', k = succ k' ∧ b = F c k' b' ∧ (cd (k', b') : M) ε s
  have hV : Df M (fun z : (γ × Om M) × α => V z.1.1 z.1.2 z.2) := by
    have : Df M (fun z : ((((((γ × Om M) × α) × M) × Om M) × α) × Om M) × α =>
      F z.1.1.1.1.1.1.1 z.1.2 z.2) := hF.comp (f := fun z : ((((((γ × Om M) × α) × M) × Om M) × α) × Om M) × α =>
        (z.1.1.1.1.1.1.1, z.1.2, z.2)) (by fun_prop)
    fun_prop
  have V0 : ∀ c a, V c zero a ↔ a = x₀ c := fun c a => by
    constructor
    · rintro ⟨s, hs, h⟩
      rcases h _ _ hs with h | ⟨k', b', h, _⟩
      · exact h.2
      · exact (succ_ne_zero _ h.symm).elim
    · rintro rfl
      refine ⟨sng (cd (zero (M := M), x₀ c)), mem_sng.2 rfl, fun k b h => Or.inl ?_⟩
      have := cd_inj.1 (mem_sng.1 h)
      simpa using this
  have Vs : ∀ c n a, V c (succ n) a ↔ ∃ b, V c n b ∧ a = F c n b := fun c n a => by
    constructor
    · rintro ⟨s, hs, h⟩
      rcases h _ _ hs with h | ⟨k', b', h1, h2, h3⟩
      · exact (succ_ne_zero _ h.1).elim
      · cases succ_inj h1; exact ⟨b', ⟨s, h3, h⟩, h2⟩
    · rintro ⟨b, ⟨s, hs, h⟩, rfl⟩
      refine ⟨un s (sng (cd (succ n, F c n b))), mem_un.2 (Or.inr (mem_sng.2 rfl)), fun k b' hk => ?_⟩
      rcases mem_un.1 hk with hk | hk
      · rcases h k b' hk with h | ⟨k', b'', h1, h2, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨k', b'', h1, h2, mem_un.2 (Or.inl h3)⟩
      · have := cd_inj.1 (mem_sng.1 hk)
        simp only [Prod.mk.injEq] at this
        exact Or.inr ⟨n, b, this.1, this.2, mem_un.2 (Or.inl hs)⟩
  have hV' : ∀ c, Df M (fun z : Om M × α => V c z.1 z.2) := fun c =>
    hV.comp (f := fun z : Om M × α => ((c, z.1), z.2)) (by fun_prop)
  have hE : ∀ c n, ∃ a, ∀ b, V c n b ↔ b = a := fun c n => by
    have := hV' c
    refine ind (p := fun n => ∃ a, ∀ b, V c n b ↔ b = a) (by fun_prop) ⟨x₀ c, V0 c⟩ ?_ n
    rintro n ⟨a, ha⟩
    exact ⟨F c n a, fun b => (Vs c n b).trans ⟨fun ⟨b', h, h'⟩ => by rw [h', (ha b').1 h],
      fun h => ⟨a, (ha a).2 rfl, h⟩⟩⟩
  choose g hg using hE
  refine ⟨g, Df.of_unique (p := fun z a => V z.1 z.2 a) hV fun z a => hg z.1 z.2 a, fun c => ?_, fun c n => ?_⟩
  · exact ((V0 c _).1 ((hg c zero _).2 rfl))
  · obtain ⟨b, hb, h⟩ := (Vs c n _).1 ((hg c (succ n) _).2 rfl)
    rw [h, (hg c n b).1 hb]

/-- Recursion without parameters. -/
theorem rec_ex' (x₀ : α) {F : Om M → α → α} (hF : Df M (fun z : Om M × α => F z.1 z.2)) :
    ∃ g : Om M → α, Df M g ∧ g zero = x₀ ∧ ∀ n, g (succ n) = F n (g n) := by
  obtain ⟨g, hg, h0, hs⟩ := rec_ex (M := M) (γ := Prop) (x₀ := fun _ => x₀) (F := fun _ => F) (by fun_prop)
    (hF.comp (f := fun z : Prop × Om M × α => z.2) (by fun_prop))
  exact ⟨g True, hg.sec True, h0 True, hs True⟩

end Om

/-! ### Transitive sets, induction and coinduction -/

/-- Every set belongs to a transitive set. -/
theorem exists_trans (x : M) : ∃ T : M, x ε T ∧ ∀ y z, y ε T → z ε y → z ε T := by
  obtain ⟨g, hg, h0, hs⟩ := Om.rec_ex' (M := M) (sng x) (F := fun _ y => sUn y) (by fun_prop)
  obtain ⟨T, hT⟩ := iUnion_ex hg
  refine ⟨T, (hT x).2 ⟨Om.zero, h0 ▸ mem_sng.2 rfl⟩, fun y z hy hz => ?_⟩
  obtain ⟨n, hn⟩ := (hT y).1 hy
  exact (hT z).2 ⟨Om.succ n, hs n ▸ mem_sUn.2 ⟨y, hn, hz⟩⟩

/-- Membership induction for the definable classes. -/
theorem mem_ind {p : M → Prop} (hp : Df M p) (h : ∀ x, (∀ y, y ε x → p y) → p x) (x : M) : p x := by
  by_contra hx
  obtain ⟨T, hT, hT'⟩ := exists_trans x
  obtain ⟨B, hB⟩ := sep' (M := M) (p := fun y => ¬ p y) (by fun_prop) T
  obtain ⟨y, hy, hy'⟩ := foundation' ⟨x, (hB x).2 ⟨hT, hx⟩⟩
  refine ((hB y).1 hy).2 (h y fun z hz => ?_)
  by_contra hz'
  exact hy' z hz ((hB z).2 ⟨hT' y z ((hB y).1 hy).1 hz, hz'⟩)

/-- The greatest fixed point of `Φ` among the sets of the model. -/
def nu (M : Type) [SetModel M] {α : Type} [Cod M α] (Φ : (α → Prop) → α → Prop) (a : α) : Prop :=
  ∃ s : M, (cd a : M) ε s ∧ ∀ b, (cd b : M) ε s → Φ (fun c => (cd c : M) ε s) b

/-- `Φ` is monotone, and `Φ X a` depends only on the members of `X` related to `a` by `dep`; each `a`
belongs to a set closed under `dep`. -/
structure Local (M : Type) [SetModel M] {α : Type} [Cod M α] (Φ : (α → Prop) → α → Prop) (dep : α → α → Prop) :
    Prop where
  loc : ∀ {X Y : α → Prop} {a : α}, (∀ b, dep a b → X b → Y b) → Φ X a → Φ Y a
  sup : ∀ a : α, ∃ T : M, (cd a : M) ε T ∧ ∀ b c : α, (cd b : M) ε T → dep b c → (cd c : M) ε T

variable {Φ : (α → Prop) → α → Prop} {dep : α → α → Prop}

theorem Local.unfold (H : Local M Φ dep) {a : α} (h : nu M Φ a) : Φ (nu M Φ) a := by
  obtain ⟨s, hs, h⟩ := h
  exact H.loc (fun b _ hb => ⟨s, hb, h⟩) (h a hs)

theorem Local.coind (H : Local M Φ dep) {Z : α → Prop} (hZ : Df M Z) (h : ∀ a, Z a → Φ Z a) {a : α}
    (ha : Z a) : nu M Φ a := by
  obtain ⟨T, hT, hT'⟩ := H.sup a
  obtain ⟨s, hs⟩ := sep' (M := M) (p := fun x => ∃ b, x = cd b ∧ Z b) (by fun_prop) T
  have hs' : ∀ b, (cd b : M) ε s ↔ (cd b : M) ε T ∧ Z b := fun b => (hs _).trans
    (and_congr_right fun _ => ⟨fun ⟨c, h, hc⟩ => cd_inj.1 h ▸ hc, fun h => ⟨b, rfl, h⟩⟩)
  refine ⟨s, (hs' a).2 ⟨hT, ha⟩, fun b hb => H.loc (fun c hc hZc => ?_) (h b ((hs' b).1 hb).2)⟩
  exact (hs' c).2 ⟨hT' b c ((hs' b).1 hb).1 hc, hZc⟩

theorem Local.fold (H : Local M Φ dep) (hd : Df M (nu M Φ)) (hd' : Df M (Φ (nu M Φ))) {a : α}
    (h : Φ (nu M Φ) a) : nu M Φ a :=
  H.coind hd' (fun _ hb => H.loc (fun _ _ hc => H.unfold hc) hb) h

/-! ### Comparison of ranks, and collection -/

/-- `rank x ≤ rank y`, without ranks. -/
def Le (x y : M) : Prop :=
  nu M (fun (X : M × M → Prop) z => ∀ a, a ε z.1 → ∃ b, b ε z.2 ∧ X (a, b)) (x, y)

theorem Df.le' : Df M (fun z : M × M => Le z.1 z.2) := by unfold Le nu; fun_prop

@[fun_prop] theorem Df.le {f g : α → M} (hf : Df M f) (hg : Df M g) : Df M (fun a => Le (f a) (g a)) :=
  Df.le'.comp (hf.pair hg)

theorem le_local : Local M (fun (X : M × M → Prop) z => ∀ a, a ε z.1 → ∃ b, b ε z.2 ∧ X (a, b))
    (fun z w => w.1 ε z.1 ∧ w.2 ε z.2) where
  loc h h' a ha := (h' a ha).imp fun b hb => ⟨hb.1, h (a, b) ⟨ha, hb.1⟩ hb.2⟩
  sup z := by
    obtain ⟨T, hT, hT'⟩ := exists_trans z.1
    obtain ⟨S, hS, hS'⟩ := exists_trans z.2
    refine ⟨all M (El T × El S), mem_all ((⟨z.1, hT⟩, ⟨z.2, hS⟩) : El T × El S), fun b c hb hc => ?_⟩
    obtain ⟨w, hw⟩ := of_mem_all hb
    have hw := pr_inj.1 hw
    have h1 : b.1 ε T := by rw [show b.1 = w.1.1 from hw.1]; exact w.1.2
    have h2 : b.2 ε S := by rw [show b.2 = w.2.1 from hw.2]; exact w.2.2
    exact mem_all ((⟨c.1, hT' _ _ h1 hc.1⟩, ⟨c.2, hS' _ _ h2 hc.2⟩) : El T × El S)

theorem le_iff {x y : M} : Le x y ↔ ∀ a, a ε x → ∃ b, b ε y ∧ Le a b := by
  constructor
  · exact fun h => le_local.unfold h
  · intro h
    have hd : Df M (nu M (fun (X : M × M → Prop) z => ∀ a, a ε z.1 → ∃ b, b ε z.2 ∧ X (a, b))) := Df.le'
    exact le_local.fold hd (by fun_prop) h

theorem le_or (x : M) : ∀ y, Le x y ∨ ∃ a, a ε x ∧ Le y a := by
  refine mem_ind (p := fun x => ∀ y, Le x y ∨ ∃ a, a ε x ∧ Le y a) (by fun_prop) (fun x ih y => ?_) x
  by_cases h : Le x y
  · exact Or.inl h
  · rw [le_iff] at h; push Not at h
    obtain ⟨a, ha, h⟩ := h
    refine Or.inr ⟨a, ha, le_iff.2 fun b hb => ?_⟩
    exact (ih a ha b).resolve_left (h b hb)

/-- The sets of bounded rank form a set. -/
theorem le_ex (y : M) : ∃ B : M, ∀ x, x ε B ↔ ∃ a : M, x = cd a ∧ Le a y := by
  refine mem_ind (p := fun y => ∃ B : M, ∀ x, x ε B ↔ ∃ a : M, x = cd a ∧ Le a y) (by fun_prop)
    (fun y ih => ?_) y
  have hd : Df M (fun b : El y => (compr (fun z : M => Le z b.1) : M)) :=
    Df.compr' (by fun_prop) fun b => ih b.1 b.2
  obtain ⟨U, hU⟩ := iUnion_ex hd
  refine compr_ex (p := fun x : M => Le x y) (by fun_prop) (pow U) fun x hx => mem_pow.2 fun a ha => ?_
  obtain ⟨b, hb, h⟩ := le_iff.1 hx a ha
  exact (hU a).2 ⟨⟨b, hb⟩, (mem_compr' (ih b hb)).2 ⟨a, rfl, h⟩⟩

/-- A nonempty class has a member of least rank. -/
theorem exists_le_min {p : α → Prop} (hp : Df M p) (h : ∃ a, p a) :
    ∃ a, p a ∧ ∀ b, p b → Le (cd a : M) (cd b) := by
  by_contra hn
  push Not at hn
  have key : ∀ z w : M, Le w z → ∀ a, w = cd a → ¬ p a := by
    refine mem_ind (p := fun z => ∀ w : M, Le w z → ∀ a, w = cd a → ¬ p a) (by fun_prop) ?_
    rintro z ih _ hw a rfl ha
    obtain ⟨b, hb, hab⟩ := hn a ha
    obtain ⟨c, hc, hbc⟩ := (le_or (cd a : M) (cd b)).resolve_left hab
    obtain ⟨z', hz', hcz⟩ := le_iff.1 hw c hc
    refine ih z' hz' (cd b) ?_ b rfl hb
    -- transitivity of the comparison
    have tr : ∀ x y z : M, Le x y → Le y z → Le x z := by
      intro x
      refine mem_ind (p := fun x => ∀ y z : M, Le x y → Le y z → Le x z) (by fun_prop) (fun x ih y z h1 h2 => ?_) x
      refine le_iff.2 fun a ha => ?_
      obtain ⟨b, hb, hab⟩ := le_iff.1 h1 a ha
      obtain ⟨c, hc, hbc⟩ := le_iff.1 h2 b hb
      exact ⟨c, hc, ih a ha b c hab hbc⟩
    exact tr _ _ _ hbc hcz
  have rf : ∀ x : M, Le x x := mem_ind (p := fun x => Le x x) (by fun_prop) fun x ih =>
    le_iff.2 fun a ha => ⟨a, ha, ih a ha⟩
  obtain ⟨a, ha⟩ := h
  exact key _ _ (rf (cd a)) a rfl ha

/-- Collection. -/
theorem collection [Small M α] {R : α → β → Prop} (hR : Df M (fun z : α × β => R z.1 z.2)) :
    ∃ B : M, ∀ a, (∃ b, R a b) → ∃ b, R a b ∧ (cd b : M) ε B := by
  let S : α → β → Prop := fun a b => R a b ∧ ∀ b', R a b' → Le (cd b : M) (cd b')
  have hS : Df M (fun z : α × β => S z.1 z.2) := by
    have : Df M (fun z : (α × β) × β => R z.1.1 z.2) :=
      hR.comp (f := fun z : (α × β) × β => (z.1.1, z.2)) (by fun_prop)
    fun_prop
  have hex : ∀ a, ∃ A : M, ∀ x, x ε A ↔ ∃ b, x = cd b ∧ S a b := fun a => by
    by_cases h : ∃ b, R a b
    · obtain ⟨b₀, hb₀⟩ := h
      obtain ⟨A, hA⟩ := le_ex (cd b₀ : M)
      exact compr_ex (hS.sec a) A fun b hb => (hA _).2 ⟨_, rfl, hb.2 b₀ hb₀⟩
    · exact compr_ex (hS.sec a) emp fun b hb => (h ⟨b, hb.1⟩).elim
  obtain ⟨B, hB⟩ := iUnion_ex (Df.compr' hS hex)
  refine ⟨B, fun a ha => ?_⟩
  obtain ⟨b, hb, hb'⟩ := exists_le_min (hR.sec a) ha
  exact ⟨b, hb, (hB _).2 ⟨a, (mem_compr' (hex a)).2 ⟨b, rfl, hb, hb'⟩⟩⟩

/-- Choice of definable selectors on a small type. -/
theorem choice [Small M α] {R : α → β → Prop} (hR : Df M (fun z : α × β => R z.1 z.2))
    (h : ∀ a, ∃ b, R a b) : ∃ f : α → β, Df M f ∧ ∀ a, R a (f a) := by
  obtain ⟨B, hB⟩ := collection hR
  have hex : ∀ a, ∃ A : M, ∀ x, x ε A ↔ ∃ b, x = cd b ∧ (R a b ∧ (cd b : M) ε B) := fun a =>
    compr_ex (p := fun b => R a b ∧ (cd b : M) ε B) ((hR.sec a).and (by fun_prop)) B fun b hb => hb.2
  let S : α → M := fun a => compr (fun b : β => R a b ∧ (cd b : M) ε B)
  have hSd : Df M S := Df.compr' (p := fun a b => R a b ∧ (cd b : M) ε B) (by fun_prop) hex
  have hS : ∀ a x, x ε S a ↔ ∃ b, x = cd b ∧ (R a b ∧ (cd b : M) ε B) := fun a x => mem_compr' (hex a)
  obtain ⟨c, ⟨_, h2⟩, h3⟩ := choice_ax (img S) fun x hx => by
    obtain ⟨a, rfl⟩ := (mem_img hSd).1 hx
    obtain ⟨b, hb, hb'⟩ := hB a (h a)
    exact ⟨cd b, (hS a _).2 ⟨b, rfl, hb, hb'⟩⟩
  simp only [isPr_iff, exists_eq_right] at h2 h3
  have key : ∀ a, ∃ b, (R a b) ∧ ∀ b', pr (S a) (cd b') ε c ↔ b' = b := fun a => by
    have ha : S a ε img S := (mem_img hSd).2 ⟨a, rfl⟩
    obtain ⟨y, hy, hyS⟩ := h3 _ ha
    obtain ⟨b, rfl, hb, _⟩ := (hS a _).1 hyS
    obtain ⟨y', hy', hu⟩ := h2 _ ha
    refine ⟨b, hb, fun b' => ⟨fun h => cd_inj.1 ((hu _ h).trans (hu _ hy).symm), fun h => h ▸ hy⟩⟩
  choose f hf hf' using key
  exact ⟨f, Df.of_unique (p := fun a b => pr (S a) (cd b) ε c) (by fun_prop) hf', hf⟩

end
end Puente
