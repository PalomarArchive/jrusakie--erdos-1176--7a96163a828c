module

public import Puente.Nombres

@[expose] public section


/-!
# Internal countable and finite sets, dependent choice, countable hulls

Audit development (Claude Opus 5.6). All the notions are those of the model `M`.
-/

namespace Puente
open OAI.PartitionConsistency

/-- A definable linear order in which the nonempty definable classes have a least member. -/
class IWO (M : Type) [SetModel M] (α : Type) [Cod M α] [LinearOrder α] : Prop extends DfOrder M α where
  min : ∀ {p : α → Prop}, Df M p → (∃ a, p a) → ∃ a, p a ∧ ∀ b, p b → a ≤ b

section
variable {M : Type} [SetModel M] {α β γ δ : Type} [Cod M α] [Cod M β] [Cod M γ] [Cod M δ]

@[fun_prop] theorem Df.plt {P : Type} [Cod M P] [Small M P] [Preorder P] [DfOrder M P] {f g : γ → P}
    (hf : Df M f) (hg : Df M g) : Df M (fun c => f c < g c) := by
  simp only [lt_iff_le_not_ge]; fun_prop

theorem IWO.ind [LinearOrder α] [h : IWO M α] {p : α → Prop} (hp : Df M p) (hs : ∀ a, (∀ b, b < a → p b) → p a)
    (a : α) : p a := by
  by_contra ha
  obtain ⟨b, hb, hb'⟩ := h.min hp.not ⟨a, ha⟩
  exact hb (hs b fun c hc => by_contra fun hc' => absurd (hb' c hc') (not_le.2 hc))

open Classical in
/-- The linear order given by a well-order of the model. -/
@[reducible] noncomputable def WO.lin {lt : α → α → Prop} (h : WO M lt) : LinearOrder α where
  le a b := lt a b ∨ a = b
  lt := lt
  le_refl a := Or.inr rfl
  le_trans a b c h1 h2 := by
    rcases h1 with h1 | rfl
    · rcases h2 with h2 | rfl
      · exact Or.inl (h.trans h1 h2)
      · exact Or.inl h1
    · exact h2
  lt_iff_le_not_ge a b := by
    constructor
    · exact fun h1 => ⟨Or.inl h1, fun h2 => h2.elim (h.asymm h1) fun e => h.irrefl a (e ▸ h1)⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact (h2 (Or.inr h1.symm)).elim
  le_antisymm a b h1 h2 := by
    rcases h1 with h1 | h1
    · exact h2.elim (fun h2 => (h.asymm h1 h2).elim) Eq.symm
    · exact h1
  le_total a b := by
    rcases h.tri a b with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr (Or.inl h1)
  toDecidableLE := Classical.decRel _

theorem WO.iwo {lt : α → α → Prop} (h : WO M lt) : @IWO M _ α _ h.lin :=
  letI := h.lin
  { le' := (h.df.or (by fun_prop : Df M (fun z : α × α => z.1 = z.2)))
    min := fun hp hne => by
      obtain ⟨a, ha, h'⟩ := h.min hp hne
      exact ⟨a, ha, fun b hb => not_lt.1 (h' b hb)⟩ }

end

theorem IWO.wo {M : Type} [SetModel M] {α : Type} [Cod M α] [LinearOrder α] [h : IWO M α] :
    WO M (fun a b : α => a < b) where
  df := by
    have := h.le'
    simp only [lt_iff_le_not_ge]
    exact this.and (this.comp (f := fun z : α × α => (z.2, z.1)) (by fun_prop)).not
  irrefl := lt_irrefl
  trans := lt_trans
  tri := lt_trichotomy
  min hp hne := by
    obtain ⟨a, ha, h'⟩ := h.min hp hne
    exact ⟨a, ha, fun b hb => not_lt.2 (h' b hb)⟩

section
variable {M : Type} [SetModel M] {α β γ δ : Type} [Cod M α] [Cod M β] [Cod M γ] [Cod M δ]

/-! ### The order of the natural numbers -/

namespace Om

theorem lt_trans' {k m n : Om M} (h : k.1 ε m.1) (h' : m.1 ε n.1) : k.1 ε n.1 := by
  refine ind (p := fun n => ∀ m : Om M, m.1 ε n.1 → ∀ k : Om M, k.1 ε m.1 → k.1 ε n.1) (by fun_prop) ?_ ?_ n m h' k h
  · intro m hm; exact (not_mem_emp _ hm).elim
  · intro n ih m hm k hk
    rcases mem_suc.1 hm with hm | hm
    · exact mem_suc.2 (Or.inl (ih m hm k hk))
    · exact mem_suc.2 (Or.inl (hm ▸ hk))

theorem zero_or (n : Om M) : n = zero ∨ (zero (M := M)).1 ε n.1 := by
  refine ind (p := fun n => n = zero ∨ (zero (M := M)).1 ε n.1) (by fun_prop) (Or.inl rfl) ?_ n
  rintro n (rfl | h)
  · exact Or.inr (mem_suc.2 (Or.inr rfl))
  · exact Or.inr (mem_suc.2 (Or.inl h))

theorem succ_or {n m : Om M} (h : n.1 ε m.1) : (succ n).1 ε m.1 ∨ succ n = m := by
  refine ind (p := fun m => n.1 ε m.1 → (succ n).1 ε m.1 ∨ succ n = m) (by fun_prop) ?_ ?_ m h
  · intro h; exact (not_mem_emp _ h).elim
  · intro m ih h
    rcases mem_suc.1 h with h | h
    · rcases ih h with h | h
      · exact Or.inl (mem_suc.2 (Or.inl h))
      · exact Or.inl (mem_suc.2 (Or.inr (congrArg Subtype.val h)))
    · exact Or.inr (by rw [Subtype.ext h])

theorem tri (m n : Om M) : m.1 ε n.1 ∨ m = n ∨ n.1 ε m.1 := by
  refine ind (p := fun n => ∀ m : Om M, m.1 ε n.1 ∨ m = n ∨ n.1 ε m.1) (by fun_prop) ?_ ?_ n m
  · intro m; rcases zero_or m with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro n ih m
    rcases ih m with h | rfl | h
    · exact Or.inl (mem_suc.2 (Or.inl h))
    · exact Or.inl (mem_suc.2 (Or.inr rfl))
    · rcases succ_or h with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h.symm)

theorem wo : WO M (fun m n : Om M => m.1 ε n.1) where
  df := by fun_prop
  irrefl n := mem_irrefl _
  trans := lt_trans'
  tri := tri
  min := by
    intro p hp h
    by_contra hn
    push Not at hn
    obtain ⟨a, ha⟩ := h
    have key : ∀ n : Om M, ∀ k : Om M, k.1 ε n.1 → ¬ p k := by
      refine ind (p := fun n => ∀ k : Om M, k.1 ε n.1 → ¬ p k) (by fun_prop) ?_ ?_
      · intro k hk; exact (not_mem_emp _ hk).elim
      · intro n ih k hk hpk
        rcases mem_suc.1 hk with hk | hk
        · exact ih k hk hpk
        · have e : k = n := Subtype.ext hk
          subst e
          obtain ⟨b, hb, h'⟩ := hn k hpk
          exact ih b h' hb
    exact key (succ a) a (mem_suc.2 (Or.inr rfl)) ha

noncomputable instance : LinearOrder (Om M) := wo.lin
instance : IWO M (Om M) := wo.iwo

theorem lt_def {m n : Om M} : m < n ↔ m.1 ε n.1 := Iff.rfl
theorem lt_succ {m n : Om M} : m < succ n ↔ m ≤ n := by
  rw [lt_def]
  change m.1 ε suc n.1 ↔ _
  rw [mem_suc, le_iff_lt_or_eq, lt_def, Subtype.ext_iff]
theorem not_lt_zero (n : Om M) : ¬ n < zero := not_mem_emp _
theorem lt_succ_self (n : Om M) : n < succ n := lt_succ.2 le_rfl
theorem zero_le (n : Om M) : zero ≤ n := not_lt.1 (not_lt_zero n)
theorem succ_le {m n : Om M} : succ m ≤ n ↔ m < n := by
  rw [← not_lt, lt_succ, not_le]
theorem cases (n : Om M) : n = zero ∨ ∃ k, n = succ k :=
  ind (p := fun n => n = zero ∨ ∃ k, n = succ k) (by fun_prop) (Or.inl rfl) (fun n _ => Or.inr ⟨n, rfl⟩) n

/-- Monotone sequences. -/
theorem mono_of_succ {f : Om M → α} {r : α → α → Prop} (hf : Df M f) (hr : Df M (fun z : α × α => r z.1 z.2))
    (r1 : ∀ a, r a a) (r2 : ∀ {a b c}, r a b → r b c → r a c) (h : ∀ n, r (f n) (f (succ n))) {n m : Om M}
    (hnm : n ≤ m) : r (f n) (f m) := by
  have h1 : Df M (fun m => r (f n) (f m)) := hr.comp (f := fun m => (f n, f m)) (by fun_prop)
  refine ind (p := fun m => n ≤ m → r (f n) (f m)) (by fun_prop) ?_ ?_ m hnm
  · intro h0
    rw [le_antisymm h0 (zero_le n)]; exact r1 _
  · intro m ih h0
    rcases le_iff_lt_or_eq.1 h0 with h0 | rfl
    · exact r2 (ih (lt_succ.1 h0)) (h m)
    · exact r1 _

/-- An enumeration of the pairs of natural numbers. -/
theorem exists_unpair : ∃ z : Om M → Om M × Om M, Df M z ∧ Function.Surjective z := by
  obtain ⟨ad, had, ad0, ads⟩ := rec_ex (M := M) (γ := Om M) (α := Om M) (x₀ := fun c => c) (F := fun _ _ y => succ y)
    (by fun_prop) (by fun_prop)
  obtain ⟨F, hF, hF'⟩ := choice (M := M) (α := Om M × Om M) (β := Om M × Om M)
    (R := fun x y => (x.1 = zero ∧ y = (succ x.2, zero)) ∨ ∃ k, x.1 = succ k ∧ y = (k, succ x.2)) (by fun_prop) (by
      rintro ⟨a, b⟩
      rcases cases a with rfl | ⟨k, rfl⟩
      · exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, Or.inr ⟨k, rfl, rfl⟩⟩)
  have F0 : ∀ b, F (zero, b) = (succ b, zero) := fun b => by
    rcases hF' (zero, b) with h | ⟨k, h, _⟩
    · exact h.2
    · exact (succ_ne_zero k h.symm).elim
  have Fs : ∀ a b, F (succ a, b) = (a, succ b) := fun a b => by
    rcases hF' (succ a, b) with h | ⟨k, h, h'⟩
    · exact (succ_ne_zero a h.1).elim
    · rw [h', succ_inj h]
  obtain ⟨z, hz, z0, zs⟩ := rec_ex' (M := M) (zero, zero) (F := fun _ y => F y) (by fun_prop)
  have ads' : ∀ c n, ad (succ c) n = succ (ad c n) := fun c => ind (p := fun n => ad (succ c) n = succ (ad c n))
    (by
      have h1 : Df M (fun n => ad (succ c) n) := had.sec _
      have h2 : Df M (fun n => ad c n) := had.sec _
      fun_prop) (by rw [ad0, ad0]) fun n ih => by rw [ads, ads, ih]
  have ad0' : ∀ n, ad zero n = n := ind (p := fun n => ad zero n = n) (by
      have h1 : Df M (fun n => ad zero n) := had.sec _
      fun_prop) (ad0 _) fun n ih => by rw [ads, ih]
  let R : Om M × Om M → Prop := fun x => ∃ n, z n = x
  have hR : Df M R := by fun_prop
  have Rs : ∀ x, R x → R (F x) := fun x ⟨n, h⟩ => ⟨succ n, by rw [zs, h]⟩
  -- down the diagonal
  have diag : ∀ k c, R (k, c) → R (zero, ad c k) := ind (p := fun k => ∀ c, R (k, c) → R (zero, ad c k)) (by
      have : Df M (fun x : Om M × Om M => ad x.2 x.1) := had.comp (f := fun x : Om M × Om M => (x.2, x.1)) (by fun_prop)
      fun_prop) (fun c h => by rwa [ad0]) fun k ih c h => by
      have := Rs _ h
      rw [Fs] at this
      have := ih _ this
      rwa [ads', ← ads] at this
  have base : ∀ a, R (a, zero) := ind (p := fun a => R (a, zero)) (by fun_prop) ⟨zero, z0⟩ fun a ih => by
    have := Rs _ (diag a zero ih)
    rwa [F0, ad0'] at this
  have main : ∀ b a, R (a, b) := ind (p := fun b => ∀ a, R (a, b)) (by fun_prop) base fun b ih a => by
    have := Rs _ (ih (succ a))
    rwa [Fs] at this
  exact ⟨z, hz, fun ⟨a, b⟩ => main b a⟩

end Om

/-! ### Dependent choice -/

/-- Dependent choice, with an invariant. -/
theorem dc [Small M α] {I : Om M → α → Prop} {R : Om M → α → α → Prop} (hI : Df M (fun z : Om M × α => I z.1 z.2))
    (hR : Df M (fun z : Om M × α × α => R z.1 z.2.1 z.2.2)) {x₀ : α} (h0 : I Om.zero x₀)
    (h : ∀ n x, I n x → ∃ y, I (Om.succ n) y ∧ R n x y) :
    ∃ s : Om M → α, Df M s ∧ s Om.zero = x₀ ∧ ∀ n, I n (s n) ∧ R n (s n) (s (Om.succ n)) := by
  obtain ⟨F, hF, hF'⟩ := choice (M := M) (α := Om M × α) (β := α)
    (R := fun x y => I x.1 x.2 → I (Om.succ x.1) y ∧ R x.1 x.2 y) (by
      have h1 : Df M (fun z : (Om M × α) × α => I z.1.1 z.1.2) :=
        hI.comp (f := fun z : (Om M × α) × α => (z.1.1, z.1.2)) (by fun_prop)
      have h2 : Df M (fun z : (Om M × α) × α => I (Om.succ z.1.1) z.2) :=
        hI.comp (f := fun z : (Om M × α) × α => (Om.succ z.1.1, z.2)) (by fun_prop)
      have h3 : Df M (fun z : (Om M × α) × α => R z.1.1 z.1.2 z.2) :=
        hR.comp (f := fun z : (Om M × α) × α => (z.1.1, z.1.2, z.2)) (by fun_prop)
      fun_prop) (by
      rintro ⟨n, x⟩
      by_cases hx : I n x
      · exact (h n x hx).imp fun y hy _ => hy
      · exact ⟨x₀, fun h' => (hx h').elim⟩)
  obtain ⟨s, hs, s0, ss⟩ := Om.rec_ex' (M := M) x₀ (F := fun n y => F (n, y)) (by fun_prop)
  have hIs : ∀ n, I n (s n) := by
    refine Om.ind (p := fun n => I n (s n)) (hI.comp (f := fun n => (n, s n)) (by fun_prop)) (by rwa [s0]) fun n ih => ?_
    rw [ss]; exact (hF' (n, s n) ih).1
  exact ⟨s, hs, s0, fun n => ⟨hIs n, by rw [ss]; exact (hF' (n, s n) (hIs n)).2⟩⟩

/-! ### Countable sets -/

/-- `s` is covered by a sequence of the model. -/
def Ctb (M : Type) [SetModel M] {α : Type} [Cod M α] (s : α → Prop) : Prop :=
  ∃ e : Fn M (Om M) α, ∀ a, s a → ∃ n, e n = a

@[fun_prop] theorem Df.ctb {s : γ → α → Prop} (hs : Df M (fun z : γ × α => s z.1 z.2)) :
    Df M (fun c => Ctb M (s c)) := by
  unfold Ctb
  have : Df M (fun z : (γ × Fn M (Om M) α) × α => s z.1.1 z.2) :=
    hs.comp (f := fun z : (γ × Fn M (Om M) α) × α => (z.1.1, z.2)) (by fun_prop)
  fun_prop

namespace Ctb
variable {s t : α → Prop}

theorem mk' {e : Om M → α} (he : Df M e) (h : ∀ a, s a → ∃ n, e n = a) : Ctb M s := ⟨⟨e, he⟩, h⟩

theorem mono (h : Ctb M s) (hts : ∀ a, t a → s a) : Ctb M t := h.imp fun _ he a ha => he a (hts a ha)

theorem image (h : Ctb M s) {f : α → β} (hf : Df M f) : Ctb M (fun b => ∃ a, s a ∧ b = f a) := by
  obtain ⟨e, he⟩ := h
  refine mk' (e := fun n => f (e n)) (by fun_prop) ?_
  rintro _ ⟨a, ha, rfl⟩
  exact (he a ha).imp fun n hn => by rw [hn]

theorem prod (h : Ctb M s) {t : β → Prop} (h' : Ctb M t) : Ctb M (fun z : α × β => s z.1 ∧ t z.2) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  obtain ⟨z, hz, hz'⟩ := Om.exists_unpair (M := M)
  refine mk' (e := fun n => (e (z n).1, e' (z n).2)) (by fun_prop) ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  obtain ⟨n, hn⟩ := he a ha
  obtain ⟨m, hm⟩ := he' b hb
  obtain ⟨k, hk⟩ := hz' (n, m)
  exact ⟨k, by rw [hk]; exact Prod.ext hn hm⟩

theorem iUnion {s : Om M → α → Prop} (hs : Df M (fun z : Om M × α => s z.1 z.2)) (h : ∀ n, Ctb M (s n)) :
    Ctb M (fun a => ∃ n, s n a) := by
  obtain ⟨E, hE, hE'⟩ := choice (M := M) (α := Om M) (β := Fn M (Om M) α)
    (R := fun n e => ∀ a, s n a → ∃ k, e k = a) (by
      have : Df M (fun z : (Om M × Fn M (Om M) α) × α => s z.1.1 z.2) :=
        hs.comp (f := fun z : (Om M × Fn M (Om M) α) × α => (z.1.1, z.2)) (by fun_prop)
      fun_prop) h
  obtain ⟨z, hz, hz'⟩ := Om.exists_unpair (M := M)
  refine mk' (e := fun n => E (z n).1 (z n).2) (by fun_prop) ?_
  rintro a ⟨n, ha⟩
  obtain ⟨k, hk⟩ := hE' n a ha
  obtain ⟨m, hm⟩ := hz' (n, k)
  exact ⟨m, by rw [hm]; exact hk⟩

theorem biUnion (hb : Ctb M t) {s : α → β → Prop} (hs : Df M (fun z : α × β => s z.1 z.2)) (h : ∀ a, t a → Ctb M (s a))
    (ht : Df M t) (hne : Nonempty β) : Ctb M (fun b => ∃ a, t a ∧ s a b) := by
  obtain ⟨e, he⟩ := hb
  have h1 : Df M (fun z : Om M × β => s (e z.1) z.2) := hs.comp (f := fun z : Om M × β => (e z.1, z.2)) (by fun_prop)
  refine (iUnion (s := fun n b => t (e n) ∧ s (e n) b) (by fun_prop) fun n => ?_).mono ?_
  · by_cases hn : t (e n)
    · exact (h _ hn).mono fun b hb => hb.2
    · exact mk' (e := fun _ => hne.some) (by fun_prop) fun b hb => (hn hb.1).elim
  · rintro b ⟨a, ha, hab⟩
    obtain ⟨n, rfl⟩ := he a ha
    exact ⟨n, ha, hab⟩

theorem union (h : Ctb M s) (h' : Ctb M t) : Ctb M (fun a => s a ∨ t a) := by
  classical
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  obtain ⟨z, hz, hz'⟩ := Om.exists_unpair (M := M)
  refine mk' (e := fun n => if (z n).1 = Om.zero then e (z n).2 else e' (z n).2) (by fun_prop) ?_
  rintro a (ha | ha)
  · obtain ⟨k, hk⟩ := he a ha
    obtain ⟨m, hm⟩ := hz' (Om.zero, k)
    exact ⟨m, by simp [hm, hk]⟩
  · obtain ⟨k, hk⟩ := he' a ha
    obtain ⟨m, hm⟩ := hz' (Om.succ Om.zero, k)
    exact ⟨m, by simp [hm, hk, Om.succ_ne_zero]⟩

theorem single (a : α) : Ctb M (fun b => b = a) :=
  mk' (e := fun _ => a) (by fun_prop) fun _ hb => ⟨Om.zero, hb.symm⟩

theorem om (s : Om M → Prop) : Ctb M s := mk' (e := fun n => n) (by fun_prop) fun n _ => ⟨n, rfl⟩

end Ctb

/-! ### Finite sets -/

/-- `s` is covered by the first `n` terms of a sequence of the model. -/
def Fnt (M : Type) [SetModel M] {α : Type} [Cod M α] (s : α → Prop) : Prop :=
  ∃ n : Om M, ∃ e : Fn M (Om M) α, ∀ a, s a → ∃ k, k < n ∧ e k = a

@[fun_prop] theorem Df.fnt {s : γ → α → Prop} (hs : Df M (fun z : γ × α => s z.1 z.2)) :
    Df M (fun c => Fnt M (s c)) := by
  unfold Fnt
  have : Df M (fun z : ((γ × Om M) × Fn M (Om M) α) × α => s z.1.1.1 z.2) :=
    hs.comp (f := fun z : ((γ × Om M) × Fn M (Om M) α) × α => (z.1.1.1, z.2)) (by fun_prop)
  fun_prop

namespace Fnt
variable {s t : α → Prop}

theorem mono (h : Fnt M s) (hts : ∀ a, t a → s a) : Fnt M t := by
  obtain ⟨n, e, he⟩ := h; exact ⟨n, e, fun a ha => he a (hts a ha)⟩

theorem ctb (h : Fnt M s) : Ctb M s := by
  obtain ⟨n, e, he⟩ := h; exact ⟨e, fun a ha => (he a ha).imp fun _ => And.right⟩

theorem image (h : Fnt M s) {f : α → β} (hf : Df M f) : Fnt M (fun b => ∃ a, s a ∧ b = f a) := by
  obtain ⟨n, e, he⟩ := h
  refine ⟨n, ⟨fun k => f (e k), by fun_prop⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact (he a ha).imp fun k hk => ⟨hk.1, congrArg f hk.2⟩

theorem empty [hne : Nonempty α] : Fnt M (fun _ : α => False) :=
  ⟨Om.zero, ⟨fun _ => hne.some, by fun_prop⟩, fun _ h => h.elim⟩

theorem lt_om (n : Om M) : Fnt M (fun k => k ≤ n) :=
  ⟨Om.succ n, ⟨fun k => k, by fun_prop⟩, fun k hk => ⟨k, Om.lt_succ.2 hk, rfl⟩⟩

/-- Induction on finite sets, for definable properties of sets of the model. -/
theorem ind [Small M α] {Q : Fn M α Prop → Prop} (hQ : Df M Q) (h0 : ∀ s : Fn M α Prop, (∀ a, ¬ s a) → Q s)
    (hs : ∀ (s t : Fn M α Prop) (a : α), Q s → (∀ b, t b ↔ s b ∨ b = a) → Q t) (s : Fn M α Prop) (h : Fnt M s) : Q s := by
  obtain ⟨n, e, he⟩ := h
  refine Om.ind (p := fun n => ∀ s : Fn M α Prop, (∀ a, s a → ∃ k, k < n ∧ e k = a) → Q s) (by fun_prop) ?_ ?_ n s he
  · intro s h; exact h0 s fun a ha => by
      obtain ⟨k, hk, _⟩ := h a ha; exact Om.not_lt_zero k hk
  · intro n ih s h
    let s' : Fn M α Prop := ⟨fun a => s a ∧ ¬ a = e n, by fun_prop⟩
    have h' : Q s' := ih s' fun a ha => by
      obtain ⟨k, hk, hka⟩ := h a ha.1
      rcases le_iff_lt_or_eq.1 (Om.lt_succ.1 hk) with hk | rfl
      · exact ⟨k, hk, hka⟩
      · exact (ha.2 hka.symm).elim
    by_cases hn : s (e n)
    · refine hs s' s (e n) h' fun b => ⟨fun hb => ?_, ?_⟩
      · by_cases hbe : b = e n
        · exact Or.inr hbe
        · exact Or.inl ⟨hb, hbe⟩
      · rintro (hb | rfl)
        · exact hb.1
        · exact hn
    · have : s' = s := Fn.ext' fun a => propext ⟨And.left, fun ha => ⟨ha, fun h => hn (h ▸ ha)⟩⟩
      rwa [this] at h'

/-- A finite set below `d` is bounded below `d`. -/
theorem bdd [Small M α] [LinearOrder α] [IWO M α] {s : α → Prop} (hsd : Df M s) (h : Fnt M s) {d a₀ : α}
    (ha₀ : a₀ < d) (hd : ∀ a, s a → a < d) : ∃ b, b < d ∧ a₀ ≤ b ∧ ∀ a, s a → a ≤ b := by
  refine ind (Q := fun s => (∀ a, s a → a < d) → ∃ b, b < d ∧ a₀ ≤ b ∧ ∀ a, s a → a ≤ b) (by fun_prop) ?_ ?_ ⟨s, hsd⟩ h hd
  · intro s h _; exact ⟨a₀, ha₀, le_rfl, fun a ha => (h a ha).elim⟩
  · intro s t c ih ht hd
    obtain ⟨b, hb, hb0, hb'⟩ := ih fun a ha => hd a ((ht a).2 (Or.inl ha))
    refine ⟨max b c, max_lt hb (hd c ((ht c).2 (Or.inr rfl))), hb0.trans (le_max_left _ _), fun a ha => ?_⟩
    rcases (ht a).1 ha with ha | rfl
    · exact (hb' a ha).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- A finite set of natural numbers is not everything. -/
theorem exists_not {s : Om M → Prop} (hsd : Df M s) (h : Fnt M s) : ∃ n, ¬ s n := by
  have : ∃ b, ∀ a, s a → a ≤ b := by
    refine ind (Q := fun s : Fn M (Om M) Prop => ∃ b, ∀ a, s a → a ≤ b) (by fun_prop) ?_ ?_ ⟨s, hsd⟩ h
    · intro s h; exact ⟨Om.zero, fun a ha => (h a ha).elim⟩
    · rintro s t c ⟨b, hb⟩ ht
      refine ⟨max b c, fun a ha => ?_⟩
      rcases (ht a).1 ha with ha | rfl
      · exact (hb a ha).trans (le_max_left _ _)
      · exact le_max_right _ _
  obtain ⟨b, hb⟩ := this
  exact ⟨Om.succ b, fun h => absurd (hb _ h) (not_le.2 (Om.lt_succ_self b))⟩

/-- A countable set has countably many finite subsets. -/
theorem ctb_subsets [Small M α] {V : α → Prop} (hVd : Df M V) (hV : Ctb M V) :
    Ctb M (fun F : Fn M α Prop => Fnt M F ∧ ∀ a, F a → V a) := by
  obtain ⟨e, he⟩ := hV
  let o : Fn M α Prop := ⟨fun _ => False, by fun_prop⟩
  let ins : Fn M α Prop → α → Fn M α Prop := fun F a => ⟨fun b => F b ∨ b = a, by fun_prop⟩
  have hins : Df M (fun z : Fn M α Prop × α => ins z.1 z.2) := Df.lam (by fun_prop) _
  obtain ⟨z, hz, hz'⟩ := Om.exists_unpair (M := M)
  -- `g k` enumerates the sets obtained in `k` steps
  obtain ⟨g, hg, g0, gs⟩ := Om.rec_ex' (M := M) (α := Fn M (Om M) (Fn M α Prop)) ⟨fun _ => o, by fun_prop⟩
    (F := fun _ f => ⟨fun n => ins (f (z n).1) (e (z n).2), by
      exact hins.comp (f := fun n => (f (z n).1, e (z n).2)) (by fun_prop)⟩)
    (Df.lam (hins.comp (f := fun x : (Om M × Fn M (Om M) (Fn M α Prop)) × Om M => (x.1.2 (z x.2).1, e (z x.2).2))
      (by fun_prop)) _)
  refine (Ctb.iUnion (s := fun k F => ∃ n, g k n = F) (by fun_prop) fun k => ⟨g k, fun F h => h⟩).mono ?_
  rintro F ⟨hF, hFV⟩
  refine ind (Q := fun F => (∀ a, F a → V a) → ∃ k n, g k n = F) (by fun_prop) ?_ ?_ F hF hFV
  · intro F h _
    refine ⟨Om.zero, Om.zero, ?_⟩
    rw [g0]; exact Fn.ext' fun a => propext ⟨fun h' => h'.elim, fun h' => (h a h').elim⟩
  · intro s t a ih ht hV'
    obtain ⟨k, n, hk⟩ := ih fun b hb => hV' b ((ht b).2 (Or.inl hb))
    obtain ⟨m, hm⟩ := he a (hV' a ((ht a).2 (Or.inr rfl)))
    obtain ⟨j, hj⟩ := hz' (n, m)
    refine ⟨Om.succ k, j, ?_⟩
    rw [gs]
    change ins (g k (z j).1) (e (z j).2) = t
    rw [hj, hk, hm]
    exact Fn.ext' fun b => propext (ht b).symm

end Fnt

/-! ### Countable hulls -/

open Classical in
/-- A map between coded types, as a map of the model. -/
noncomputable def clo (f : α → β) (x : M) : M := if h : ∃ a : α, x = cd a then cd (f h.choose) else x

theorem clo_cd (f : α → β) (a : α) : clo f (cd a : M) = cd (f a) := by
  have h : ∃ b : α, (cd a : M) = cd b := ⟨a, rfl⟩
  unfold clo; rw [dite_eq_left h, ← cd_inj.1 h.choose_spec]

theorem clo_df {f : α → β} (hf : Df M f) : Df M (clo f : M → M) := by
  refine Df.of_unique (p := fun x y => (∃ a, x = cd a ∧ y = cd (f a)) ∨ (¬ (∃ a : α, x = cd a) ∧ y = x)) (by fun_prop)
    fun x y => ?_
  by_cases h : ∃ a : α, x = cd a
  · obtain ⟨a, rfl⟩ := h
    rw [clo_cd]
    constructor
    · rintro (⟨b, hb, h⟩ | ⟨h, _⟩)
      · rw [h, cd_inj.1 hb]
      · exact (h ⟨a, rfl⟩).elim
    · exact fun h => Or.inl ⟨a, rfl, h⟩
  · have e : clo f x = x := by unfold clo; rw [dite_eq_right h]
    rw [e]
    constructor
    · rintro (⟨b, hb, _⟩ | ⟨_, h'⟩)
      · exact (h ⟨b, hb⟩).elim
      · exact h'
    · exact fun h' => Or.inr ⟨h, h'⟩

/-- The image of the set `x` under `g`. -/
noncomputable def ims (g : M → M) (x : M) : M := compr (fun y : M => ∃ a, a ε x ∧ y = g a)

theorem ims_ex {g : M → M} (hg : Df M g) (x : M) : ∃ A : M, ∀ z, z ε A ↔ ∃ y : M, z = cd y ∧ ∃ a, a ε x ∧ y = g a := by
  obtain ⟨B, hB⟩ := repl' (M := M) hg (A := x) fun y _ => ⟨y, rfl⟩
  exact ⟨B, fun z => (hB z).trans ⟨fun ⟨a, ha, e⟩ => ⟨g a, e, a, ha, rfl⟩, fun ⟨_, e, a, ha, e'⟩ => ⟨a, ha, by rw [e, e']⟩⟩⟩

theorem mem_ims {g : M → M} (hg : Df M g) {x z : M} : z ε ims g x ↔ ∃ a, a ε x ∧ z = g a := by
  unfold ims; rw [mem_compr' (ims_ex hg x)]
  exact ⟨fun ⟨_, e, h⟩ => (show z = _ from e) ▸ h, fun h => ⟨z, rfl, h⟩⟩

theorem Df.ims {g : M → M} (hg : Df M g) : Df M (Puente.ims g : M → M) :=
  Df.compr' (p := fun x y => ∃ a, a ε x ∧ y = g a) (by fun_prop) (ims_ex hg)

/-- The set of the pairs of members of `x`. -/
noncomputable def sqs (x : M) : M := compr (fun y : M => ∃ a b, a ε x ∧ b ε x ∧ y = pr a b)

theorem sqs_ex (x : M) : ∃ A : M, ∀ z, z ε A ↔ ∃ y : M, z = cd y ∧ ∃ a b, a ε x ∧ b ε x ∧ y = pr a b := by
  obtain ⟨B, hB⟩ := image_ex (M := M) (α := El x × El x) (f := fun z => pr z.1.1 z.2.1) (by fun_prop)
  exact ⟨B, fun z => (hB z).trans ⟨fun ⟨y, e, a, h⟩ => ⟨y, e, a.1.1, a.2.1, a.1.2, a.2.2, h⟩,
    fun ⟨y, e, a, b, ha, hb, h⟩ => ⟨y, e, (⟨a, ha⟩, ⟨b, hb⟩), h⟩⟩⟩

theorem mem_sqs {x z : M} : z ε sqs x ↔ ∃ a b, a ε x ∧ b ε x ∧ z = pr a b := by
  unfold sqs; rw [mem_compr' (sqs_ex x)]
  exact ⟨fun ⟨_, e, h⟩ => (show z = _ from e) ▸ h, fun h => ⟨z, rfl, h⟩⟩

theorem Df.sqs : Df M (Puente.sqs : M → M) :=
  Df.compr' (p := fun x y => ∃ a b, a ε x ∧ b ε x ∧ y = Puente.pr a b) (by fun_prop) sqs_ex

/-- A countable set that contains `x₀` and is closed under pairs and under finitely many definable maps. -/
theorem exists_hull (x₀ : M) (l : List (M → M)) (hl : ∀ g ∈ l, Df M g) : ∃ H : M, x₀ ε H ∧
    (∀ x y, x ε H → y ε H → pr x y ε H) ∧ (∀ g ∈ l, ∀ x, x ε H → g x ε H) ∧ Ctb M (fun x : M => x ε H) := by
  -- one step
  have step : ∀ l : List (M → M), (∀ g ∈ l, Df M g) → ∃ S : M → M, Df M S ∧ ∀ x, (∀ y, y ε x → y ε S x) ∧
      (∀ y z, y ε x → z ε x → pr y z ε S x) ∧ (∀ g ∈ l, ∀ y, y ε x → g y ε S x) ∧
        (Ctb M (fun y : M => y ε x) → Ctb M (fun y : M => y ε S x)) := by
    intro l
    induction l with
    | nil =>
      intro _
      have h1 : Df M (Puente.sqs : M → M) := Df.sqs
      refine ⟨fun x => un x (Puente.sqs x), by fun_prop, fun x => ⟨fun y hy => mem_un.2 (Or.inl hy),
        fun y z hy hz => mem_un.2 (Or.inr (mem_sqs.2 ⟨y, z, hy, hz, rfl⟩)), fun g hg => by simp at hg, fun h => ?_⟩⟩
      refine (h.union ((h.prod h).image (f := fun z : M × M => pr z.1 z.2) (by fun_prop))).mono fun y hy => ?_
      rcases mem_un.1 hy with hy | hy
      · exact Or.inl hy
      · obtain ⟨a, b, ha, hb, e⟩ := mem_sqs.1 hy
        exact Or.inr ⟨(a, b), ⟨ha, hb⟩, e⟩
    | cons g l ih =>
      intro h
      obtain ⟨S, hS, hS'⟩ := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
      have hg := h g List.mem_cons_self
      have h1 := Df.ims hg
      refine ⟨fun x => un (S x) (ims g x), by fun_prop, fun x => ⟨fun y hy => mem_un.2 (Or.inl ((hS' x).1 y hy)),
        fun y z hy hz => mem_un.2 (Or.inl ((hS' x).2.1 y z hy hz)), fun g' hg' y hy => ?_, fun hx => ?_⟩⟩
      · rcases List.mem_cons.1 hg' with rfl | hg'
        · exact mem_un.2 (Or.inr ((mem_ims hg).2 ⟨y, hy, rfl⟩))
        · exact mem_un.2 (Or.inl ((hS' x).2.2.1 g' hg' y hy))
      · refine (((hS' x).2.2.2 hx).union (hx.image hg)).mono fun y hy => ?_
        rcases mem_un.1 hy with hy | hy
        · exact Or.inl hy
        · exact Or.inr ((mem_ims hg).1 hy)
  obtain ⟨S, hS, hS'⟩ := step l hl
  obtain ⟨h, hh, h0, hs⟩ := Om.rec_ex' (M := M) (sng x₀) (F := fun _ y => S y) (by fun_prop)
  have mono : ∀ {n m : Om M}, n ≤ m → ∀ y, y ε h n → y ε h m := fun {n m} hnm =>
    Om.mono_of_succ (r := fun a b : M => ∀ y, y ε a → y ε b) hh (by fun_prop) (fun _ _ => id)
      (fun h1 h2 y hy => h2 y (h1 y hy)) (fun n y hy => by rw [hs]; exact (hS' _).1 y hy) hnm
  have hc : ∀ n, Ctb M (fun y : M => y ε h n) := by
    refine Om.ind (p := fun n => Ctb M (fun y : M => y ε h n)) (by fun_prop) ?_ fun n ih => ?_
    · rw [h0]; exact (Ctb.single x₀).mono fun y hy => mem_sng.1 hy
    · rw [hs]; exact (hS' _).2.2.2 ih
  obtain ⟨H, hH⟩ := iUnion_ex hh
  refine ⟨H, (hH _).2 ⟨Om.zero, by rw [h0]; exact mem_sng.2 rfl⟩, fun x y hx hy => ?_, fun g hg x hx => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := (hH _).1 hx
    obtain ⟨m, hm⟩ := (hH _).1 hy
    refine (hH _).2 ⟨Om.succ (max n m), ?_⟩
    rw [hs]; exact (hS' _).2.1 _ _ (mono (le_max_left _ _) _ hn) (mono (le_max_right _ _) _ hm)
  · obtain ⟨n, hn⟩ := (hH _).1 hx
    exact (hH _).2 ⟨Om.succ n, by rw [hs]; exact (hS' _).2.2.1 g hg x hn⟩
  · exact (Ctb.iUnion (s := fun n (x : M) => x ε h n) (by fun_prop) hc).mono fun x hx => (hH x).1 hx

end
end Puente
