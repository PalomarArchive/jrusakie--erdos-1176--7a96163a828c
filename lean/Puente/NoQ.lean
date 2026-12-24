module

public import Puente.LecturaQ
public import Puente.Numeros

@[expose] public section


/-!
# From the combinatorial core to the failure of Problem 1176 in the generic extension

Audit development (Claude Opus 5.6). `Core M W P ed` is the whole combinatorial content: `P` is a
preordered set of the model `M`, `W` a well-order of `M` with countable initial segments, and `ed p u v` says that
`p` puts the edge `uv` into the graph. The two main clauses are the monochromatic edge and the column of a name.
Nothing is assumed about `M`, except that it is a countable model of ZFC.
-/

namespace Puente
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula OAI.PartitionConsistency.ForcingQuotient
open Erdos1176.Sent

/-- The combinatorial core. -/
structure Core (M : Type) [SetModel M] (W P : Type) [Cod M W] [Small M W] [LinearOrder W] [IWO M W]
    [Cod M P] [Small M P] [Preorder P] [DfOrder M P] (ed : P → W → W → Prop) : Prop where
  ne : Nonempty P
  ctb : ∀ a : W, Ctb M (fun b => b < a)
  two : ∃ a b : W, a ≠ b
  df : Df M (fun z : P × W × W => ed z.1 z.2.1 z.2.2)
  lt : ∀ {p u v}, ed p u v → u < v
  mono : ∀ {p q u v}, q ≤ p → ed p u v → ed q u v
  mono_edge : ∀ F : P → W → Om M → Prop, Df M (fun z : P × W × Om M => F z.1 z.2.1 z.2.2) →
    (∀ {p q v n}, q ≤ p → F p v n → F q v n) → ∀ p, (∀ q, q ≤ p → ∀ v, ∃ r, r ≤ q ∧ ∃ n, F r v n) →
    ∃ q, q ≤ p ∧ ∃ u v n, ed q u v ∧ F q u n ∧ F q v n
  column : ∀ Z : P → W → W → Prop, Df M (fun z : P × W × W => Z z.1 z.2.1 z.2.2) →
    (∀ {p q u v}, q ≤ p → Z p u v → Z q u v) → ∃ (col : P → W → Om M → Prop) (bit : Om M → Prop),
      Df M (fun z : P × W × Om M => col z.1 z.2.1 z.2.2) ∧ (∀ {p q v n}, q ≤ p → col p v n → col q v n) ∧
      (∀ {p v n m}, col p v n → col p v m → n = m) ∧ (∀ p v, ∃ q, q ≤ p ∧ ∃ n, col q v n) ∧
      ∀ {p u v n}, ed p u v → col p u n → col p v n →
        (bit n → ∀ q, q ≤ p → ∃ r, r ≤ q ∧ Z r u v) ∧ (¬ bit n → ∀ q, q ≤ p → ¬ Z q u v)

section
variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
  {γ : Type} [Cod M γ]

/-! ### The extension as a model -/

noncomputable instance extModel {G : GenericFilter P} [h : Fact (Gen M G)] : SetModel (Ext M G) := ⟨EN G, models_N h.out⟩

section
variable {G : GenericFilter P} [hG : Fact (Gen M G)]

theorem mem_vl {τ : M} {x : Ext M G} : x ε vl G τ ↔ ∃ ρ, ∃ r : P, Ch τ ρ r ∧ Gm G r ∧ x = vl G ρ := vl_mem_iff hG.out

theorem vl_mem_vl {σ τ : M} : vl G σ ε vl G τ ↔ ∃ p, Gm G p ∧ MemF p σ τ := vl_mem'

theorem upair_vl (σ τ : M) : upair (vl G σ) (vl G τ) = vl G (upN P σ τ) :=
  (eq_upair_iff.2 fun _ => mem_upN hG.out).symm

theorem pr_vl (σ τ : M) : pr (vl G σ) (vl G τ) = vl G (opN P σ τ) := by
  unfold opN; rw [← upair_vl, ← upair_vl, ← upair_vl]; rfl

theorem mem_full' {A : M} {x : Ext M G} : x ε vl G (full P A) ↔ ∃ π, π ε A ∧ x = vl G π := mem_full hG.out

/-- Values of the names of the natural numbers. -/
theorem vl_num_zero : vl G (numN M P Om.zero) = emp := by
  rw [numN_zero]
  exact set_ext fun x => ⟨fun h => (not_mem_empN hG.out x h).elim, fun h => (not_mem_emp x h).elim⟩

theorem vl_num_succ (n : Om M) : vl G (numN M P (Om.succ n)) = suc (vl G (numN M P n)) := by
  rw [numN_succ]
  exact set_ext fun x => (mem_sucN hG.out).trans (mem_suc (M := Ext M G)).symm

variable (P) in
/-- The name of `ω`. -/
noncomputable def omN : M := full P (img (numN M P))

theorem mem_omN {x : Ext M G} : x ε vl G (omN P) ↔ ∃ n, x = vl G (numN M P n) := by
  unfold omN; rw [mem_full']
  constructor
  · rintro ⟨_, h, rfl⟩
    obtain ⟨n, rfl⟩ := (mem_img numN_df).1 h
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩; exact ⟨_, (mem_img numN_df).2 ⟨n, rfl⟩, rfl⟩

theorem vl_omN : vl G (omN (M := M) P) = omega (Ext M G) := by
  refine set_ext fun x => ⟨fun hx => ?_, fun hx => mem_omega.1 hx _ ⟨?_, fun y hy => ?_⟩⟩
  · by_contra hn
    -- a member of least rank outside `ω`
    obtain ⟨S, hS⟩ := sep' (M := Ext M G) (p := fun x => ¬ x ε omega (Ext M G)) (by fun_prop) (vl G (omN P))
    obtain ⟨y, hy, hy'⟩ := foundation' ⟨x, (hS x).2 ⟨hx, hn⟩⟩
    obtain ⟨h1, h2⟩ := (hS y).1 hy
    obtain ⟨n, rfl⟩ := mem_omN.1 h1
    rcases Om.cases n with rfl | ⟨k, rfl⟩
    · rw [vl_num_zero] at h2; exact h2 isInd_omega.1
    · rw [vl_num_succ] at h2 hy'
      refine hy' _ (mem_suc.2 (Or.inr rfl)) ((hS _).2 ⟨mem_omN.2 ⟨k, rfl⟩, fun h => h2 (isInd_omega.2 _ h)⟩)
  · exact mem_omN.2 ⟨Om.zero, vl_num_zero.symm⟩
  · obtain ⟨n, rfl⟩ := mem_omN.1 hy
    exact mem_omN.2 ⟨Om.succ n, (vl_num_succ n).symm⟩

theorem vl_num_mem (n : Om M) : vl G (numN M P n) ε omega (Ext M G) := by
  rw [← vl_omN (M := M)]; exact mem_omN.2 ⟨n, rfl⟩

theorem vl_num_inj {m n : Om M} (h : vl G (numN M P m) = vl G (numN M P n)) : m = n := by
  have key : ∀ {m n : Om M}, m < n → vl G (numN M P m) ε vl G (numN M P n) := by
    intro m n hmn
    have h2 := numN_df (M := M) (P := P)
    -- `m < n` puts the name of `m` into the name of `n`
    obtain ⟨p, hp⟩ := Gm.ne G
    have h3 : ∀ n, m < n → ∀ p : P, MemF p (numN M P m) (numN M P n) := by
      refine Om.ind (p := fun n => m < n → ∀ p : P, MemF p (numN M P m) (numN M P n)) (by fun_prop)
        (fun h => (Om.not_lt_zero m h).elim) fun n ih h p => ?_
      have hc : ∀ {π : M} {r : P}, Ch (sucN P (numN M P n)) π r ↔ Ch (numN M P n) π r ∨ π = numN M P n := by
        obtain ⟨A, hA⟩ := sucN_bd (P := P) (numN M P n)
        exact ch_nm (R := fun π (r : P) => Ch (numN M P n) π r ∨ π = numN M P n) (by fun_prop) A hA
      rw [numN_succ]
      rcases le_iff_lt_or_eq.1 (Om.lt_succ.1 h) with h | rfl
      · intro q hq
        obtain ⟨q', h1, ρ, s, h2, h3, h4⟩ := ih h p q hq
        exact ⟨q', h1, ρ, s, hc.2 (Or.inl h2), h3, h4⟩
      · exact MemF.of_ch (hc.2 (Or.inr rfl)) le_rfl
    exact vl_mem_vl.2 ⟨p, hp, h3 n hmn p⟩
  rcases lt_trichotomy m n with h1 | h1 | h1
  · have := key h1; rw [h] at this; exact (mem_irrefl _ this).elim
  · exact h1
  · have := key h1; rw [h] at this; exact (mem_irrefl _ this).elim

end

/-! ### Names of the members of `W` -/

variable {W : Type} [Cod M W] [Small M W] [LinearOrder W] [hW : IWO M W]

omit [Preorder P] hP in
variable (M P W) in
theorem chk_ex : ∃ c : W → M, Df M c ∧ ∀ a π (r : P), Ch (c a) π r ↔ ∃ b, b < a ∧ π = c b := by
  let H : W → Fn M W M → M := fun a F => nm (fun π (_ : P) => ∃ b, b < a ∧ π = F b)
  have hl := hW.wo.df
  have hb : ∀ (z : W × Fn M W M) (π : M) (_ : P), (∃ b, b < z.1 ∧ π = z.2 b) → π ε img z.2 := by
    rintro z _ _ ⟨b, _, rfl⟩; exact (mem_img z.2.df).2 ⟨b, rfl⟩
  have h1 : Df M (fun x : ((W × Fn M W M) × M × P) × W => x.2 < x.1.1.1) :=
    hl.comp (f := fun x : ((W × Fn M W M) × M × P) × W => (x.2, x.1.1.1)) (by fun_prop)
  have hH : Df M (fun z : W × Fn M W M => H z.1 z.2) :=
    Df.nm (R := fun (z : W × Fn M W M) π (_ : P) => ∃ b, b < z.1 ∧ π = z.2 b) (by fun_prop) (fun z => img z.2) hb
  obtain ⟨c, hc, h⟩ := hW.wo.rec_ex (β := M) emp hH
  refine ⟨c, hc, fun a π r => ?_⟩
  obtain ⟨hc', e⟩ := h a
  have h2 : Ch (c a) π r ↔ ∃ b, b < a ∧ π = cut (fun a b : W => a < b) emp a c b := by
    rw [e]
    refine ch_nm (R := fun π (_ : P) => ∃ b, b < a ∧ π = cut (fun a b : W => a < b) emp a c b) ?_ (img (cut (fun a b : W => a < b) emp a c)) ?_
    · have h3 : Df M (fun x : (M × P) × W => x.2 < a) :=
        hl.comp (f := fun x : (M × P) × W => (x.2, a)) (by fun_prop)
      have h4 : Df M (fun x : (M × P) × W => cut (fun a b : W => a < b) emp a c x.2) :=
        hc'.comp (f := fun x : (M × P) × W => x.2) (by fun_prop)
      fun_prop
    · rintro _ _ ⟨b, _, rfl⟩; exact (mem_img hc').2 ⟨b, rfl⟩
  rw [h2]
  refine exists_congr fun b => and_congr_right fun hb => ?_
  have : cut (fun a b : W => a < b) emp a c b = c b := by unfold cut; simp [hb]
  rw [this]

variable (M P) in
/-- The name of the member `a` of `W`; its value is the set of the values of the smaller ones. -/
noncomputable def chk (a : W) : M := (chk_ex M P W).choose a
omit [Preorder P] hP in
theorem chk_df : Df M (chk M P : W → M) := (chk_ex M P W).choose_spec.1
omit [Preorder P] hP in
theorem ch_chk {a : W} {π : M} {r : P} : Ch (chk M P a) π r ↔ ∃ b, b < a ∧ π = chk M P b :=
  (chk_ex M P W).choose_spec.2 a π r

variable (M P W) in
/-- The name of `W`. -/
noncomputable def wN : M := full P (img (chk M P : W → M))

variable {G : GenericFilter P} [hG : Fact (Gen M G)]

theorem mem_chk {a : W} {x : Ext M G} : x ε vl G (chk M P a) ↔ ∃ b, b < a ∧ x = vl G (chk M P b) := by
  rw [mem_vl]
  constructor
  · rintro ⟨π, r, h, _, rfl⟩
    obtain ⟨b, hb, rfl⟩ := ch_chk.1 h
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨p, hp⟩ := Gm.ne G
    exact ⟨_, p, ch_chk.2 ⟨b, hb, rfl⟩, hp, rfl⟩

theorem mem_wN {x : Ext M G} : x ε vl G (wN M P W) ↔ ∃ a : W, x = vl G (chk M P a) := by
  unfold wN; rw [mem_full']
  constructor
  · rintro ⟨_, h, rfl⟩
    obtain ⟨n, rfl⟩ := (mem_img chk_df).1 h
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩; exact ⟨_, (mem_img chk_df).2 ⟨n, rfl⟩, rfl⟩

theorem vl_chk_inj {a b : W} (h : vl G (chk M P a) = vl G (chk M P b)) : a = b := by
  have key : ∀ {a b : W}, a < b → vl G (chk M P a) ε vl G (chk M P b) := fun h => mem_chk.2 ⟨_, h, rfl⟩
  rcases lt_trichotomy a b with h1 | h1 | h1
  · have := key h1; rw [h] at this; exact (mem_irrefl _ this).elim
  · exact h1
  · have := key h1; rw [h] at this; exact (mem_irrefl _ this).elim

/-- Initial segments of `W` are countable in the extension. -/
theorem chk_ctb {a : W} (ha : Ctb M (fun b => b < a)) : Inj (vl G (chk M P a)) (omega (Ext M G)) := by
  obtain ⟨e, he⟩ := ha
  have hl := hW.wo.df
  have h1 := chk_df (M := M) (P := P) (W := W)
  have h2 := numN_df (M := M) (P := P)
  let R : M → P → Prop := fun x _ => ∃ n : Om M, x = opN P (chk M P (e n)) (numN M P n) ∧ e n < a ∧ ∀ k, k < n → e k ≠ e n
  have hR : Df M (fun z : M × P => R z.1 z.2) := by
    have h3 : Df M (fun x : (M × P) × Om M => e x.2 < a) :=
      hl.comp (f := fun x : (M × P) × Om M => (e x.2, a)) (by fun_prop)
    have h4 : Df M (fun x : (M × P) × Om M => (chk M P (e x.2) : M)) :=
      h1.comp (f := fun x : (M × P) × Om M => e x.2) (by fun_prop)
    simp only [R, ne_eq]
    fun_prop
  have hc : ∀ {π : M} {r : P}, Ch (nm R) π r ↔ R π r := by
    refine ch_nm hR (img (fun n : Om M => opN P (chk M P (e n)) (numN M P n))) ?_
    have h4 : Df M (fun n : Om M => (chk M P (e n) : M)) := h1.comp (by fun_prop)
    rintro _ _ ⟨n, rfl, _⟩
    exact (mem_img (by fun_prop)).2 ⟨n, rfl⟩
  have hm : ∀ {x y : Ext M G}, pr x y ε vl G (nm R) ↔ ∃ n, x = vl G (chk M P (e n)) ∧ y = vl G (numN M P n) ∧ e n < a ∧
      ∀ k, k < n → e k ≠ e n := fun {x y} => by
    rw [mem_vl]
    constructor
    · rintro ⟨π, r, h, _, h'⟩
      obtain ⟨n, rfl, h3, h4⟩ := hc.1 h
      rw [← pr_vl, pr_inj] at h'
      exact ⟨n, h'.1, h'.2, h3, h4⟩
    · rintro ⟨n, rfl, rfl, h3, h4⟩
      obtain ⟨p, hp⟩ := Gm.ne G
      exact ⟨_, p, hc.2 ⟨n, rfl, h3, h4⟩, hp, pr_vl _ _⟩
  refine ⟨vl G (nm R), ⟨fun p hp => ?_, fun x hx => ?_, fun x y _ h => ?_⟩, fun x y z _ _ h h' => ?_⟩
  · obtain ⟨π, r, h, _, rfl⟩ := mem_vl.1 hp
    obtain ⟨n, rfl, h3, _⟩ := hc.1 h
    exact ⟨_, _, mem_chk.2 ⟨_, h3, rfl⟩, (pr_vl _ _).symm⟩
  · obtain ⟨b, hb, rfl⟩ := mem_chk.1 hx
    obtain ⟨n, hn, h'⟩ := (inferInstance : IWO M (Om M)).min (p := fun n => e n = b) (by fun_prop) (he b hb)
    refine ⟨vl G (numN M P n), hm.2 ⟨n, by rw [hn], rfl, by rwa [hn], fun k hk hk' => ?_⟩, fun z hz => ?_⟩
    · exact absurd (h' k (hk'.trans hn)) (not_le.2 hk)
    · obtain ⟨m, h3, rfl, _, h5⟩ := hm.1 hz
      have h3 := vl_chk_inj h3
      rcases lt_trichotomy m n with h | h | h
      · exact absurd (h' m h3.symm) (not_le.2 h)
      · rw [h]
      · exact (h5 n h (hn.trans h3)).elim
  · obtain ⟨n, _, rfl, _⟩ := hm.1 h; exact vl_num_mem n
  · obtain ⟨n, rfl, rfl, _⟩ := hm.1 h
    obtain ⟨m, rfl, h4, _⟩ := hm.1 h'
    rw [vl_num_inj h4]

/-- The name of the graph. -/
noncomputable def edN (M : Type) [SetModel M] {P : Type} [Cod M P] [Small M P] {W : Type} [Cod M W] [Small M W]
    [LinearOrder W] [IWO M W] (ed : P → W → W → Prop) : M :=
  nm (fun x (q : P) => ∃ u v : W, x = upN P (chk M P u) (chk M P v) ∧ ed q u v)

variable {ed : P → W → W → Prop}

theorem mem_edN (hd : Df M (fun z : P × W × W => ed z.1 z.2.1 z.2.2)) {x : Ext M G} : x ε vl G (edN M ed) ↔
    ∃ u v q, Gm G q ∧ ed q u v ∧ x = upair (vl G (chk M P u)) (vl G (chk M P v)) := by
  have h1 := chk_df (M := M) (P := P) (W := W)
  have hu : Df M (fun z : M × M => upN P z.1 z.2) := by unfold upN; fun_prop
  have hc : ∀ {π : M} {r : P}, Ch (edN M ed) π r ↔ ∃ u v : W, π = upN P (chk M P u) (chk M P v) ∧ ed r u v := by
    refine ch_nm (R := fun π (r : P) => ∃ u v : W, π = upN P (chk M P u) (chk M P v) ∧ ed r u v) ?_
      (img (fun z : W × W => upN P (chk M P z.1) (chk M P z.2))) ?_
    · have h2 : Df M (fun x : ((M × P) × W) × W => ed x.1.1.2 x.1.2 x.2) :=
        hd.comp (f := fun x : ((M × P) × W) × W => (x.1.1.2, x.1.2, x.2)) (by fun_prop)
      have h3 : Df M (fun x : ((M × P) × W) × W => upN P (chk M P x.1.2) (chk M P x.2)) :=
        hu.comp (f := fun x : ((M × P) × W) × W => ((chk M P x.1.2 : M), (chk M P x.2 : M))) (by fun_prop)
      fun_prop
    · rintro _ _ ⟨u, v, rfl, _⟩
      exact (mem_img (hu.comp (f := fun z : W × W => ((chk M P z.1 : M), (chk M P z.2 : M))) (by fun_prop))).2 ⟨(u, v), rfl⟩
  rw [mem_vl]
  constructor
  · rintro ⟨π, r, h, hr, rfl⟩
    obtain ⟨u, v, rfl, h'⟩ := hc.1 h
    exact ⟨u, v, r, hr, h', (upair_vl _ _).symm⟩
  · rintro ⟨u, v, q, hq, h, rfl⟩
    exact ⟨_, q, hc.2 ⟨u, v, rfl, h⟩, hq, upair_vl _ _⟩

theorem upair_eq {N : Type} [SetModel N] {x y x' y' : N} (h : upair x y = upair x' y') :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  have h1 := eq_upair_iff.1 h
  have a := (h1 x).1 (mem_upair.2 (Or.inl rfl))
  have b := (h1 y).1 (mem_upair.2 (Or.inr rfl))
  have c := mem_upair.1 ((h1 x').2 (Or.inl rfl))
  have d := mem_upair.1 ((h1 y').2 (Or.inr rfl))
  rcases a with rfl | rfl
  · rcases b with rfl | rfl
    · rcases d with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · rcases b with rfl | rfl
    · exact Or.inr ⟨rfl, rfl⟩
    · rcases c with rfl | rfl <;> exact Or.inr ⟨rfl, rfl⟩

/-- No colouring with colours in `ω`. -/
theorem no_coloring [Countable M] (h : Core M W P ed) (f : Ext M G) (hf : IsMap f (vl G (wN M P W)) (omega (Ext M G))) :
    ∃ x, x ε vl G (wN M P W) ∧ ∃ y, y ε vl G (wN M P W) ∧ upair x y ε vl G (edN M ed) ∧ ∃ z, pr x z ε f ∧ pr y z ε f := by
  by_contra hn
  obtain ⟨φ, rfl⟩ := vl_surj f
  have h1 := chk_df (M := M) (P := P) (W := W)
  have h2 := numN_df (M := M) (P := P)
  -- a condition that forces this
  let w : Fin 4 → M := ![φ, wN M P W, omN P, edN M ed]
  have ew : ∀ (G' : GenericFilter P), vl (M := M) G' ∘ w = ![vl G' φ, vl G' (wN M P W), vl G' (omN P), vl G' (edN M ed)] := by
    intro G'; funext i; fin_cases i <;> rfl
  have ht : Realize (EN (M := M) G) (vl G ∘ w) (proper 0 1 2 3) := by
    rw [ew]
    refine (rd_proper (N := Ext M G) _ 0 1 2 3).2 ⟨?_, fun x hx y hy hxy hz => hn ⟨x, hx, y, hy, hxy, hz⟩⟩
    change IsMap (vl G φ) (vl G (wN M P W)) (vl G (omN P))
    rwa [vl_omN]
  obtain ⟨p, _, hp⟩ := (tr hG.out _ _).1 ht
  -- the same in other extensions
  have key : ∀ q, q ≤ p → ∀ (G' : GenericFilter P) [Fact (Gen M G')], Gm G' q →
      IsMap (vl G' φ) (vl G' (wN M P W)) (omega (Ext M G')) ∧ ∀ x, x ε vl G' (wN M P W) → ∀ y, y ε vl G' (wN M P W) →
        upair x y ε vl G' (edN M ed) → ¬ ∃ z, pr x z ε vl G' φ ∧ pr y z ε vl G' φ := by
    intro q hq G' hG' hqG
    have h3 := (tr hG'.out (proper 0 1 2 3) w).2 ⟨p, hqG.up hq, hp⟩
    rw [ew] at h3
    have h4 := (rd_proper (N := Ext M G') _ 0 1 2 3).1 h3
    refine ⟨?_, h4.2⟩
    have h5 : IsMap (vl G' φ) (vl G' (wN M P W)) (vl G' (omN P)) := h4.1
    rwa [vl_omN] at h5
  have hFd : Df M (fun z : P × W × Om M => MemF z.1 (opN P (chk M P z.2.1) (numN M P z.2.2)) φ) := by
    have h3 : Df M (fun z : P × W × Om M => (chk M P z.2.1 : M)) := h1.comp (by fun_prop)
    fun_prop
  obtain ⟨q, hq, u, v, n, hed, h3, h4⟩ := h.mono_edge (fun q v n => MemF q (opN P (chk M P v) (numN M P n)) φ) hFd
    (fun hq h => h.mono hq) p fun q hq v => by
      obtain ⟨G', hq', hG'⟩ := exists_gen M q
      have : Fact (Gen M G') := ⟨hG'⟩
      obtain ⟨h3, _⟩ := key q hq G' hq'
      have hv : vl G' (chk M P v) ε vl G' (wN M P W) := mem_wN.2 ⟨v, rfl⟩
      obtain ⟨y, hy, _⟩ := h3.tot _ hv
      have h4 := h3.ran _ _ hv hy
      rw [← vl_omN (M := M)] at h4
      obtain ⟨n, rfl⟩ := mem_omN.1 h4
      rw [pr_vl] at hy
      obtain ⟨r, hr, h5⟩ := vl_mem_vl.1 hy
      obtain ⟨s, _, h6, h7⟩ := hq'.dir hr
      exact ⟨s, h6, n, h5.mono h7⟩
  obtain ⟨G', hq', hG'⟩ := exists_gen M q
  have : Fact (Gen M G') := ⟨hG'⟩
  refine (key q hq G' hq').2 _ (mem_wN.2 ⟨u, rfl⟩) _ (mem_wN.2 ⟨v, rfl⟩) ((mem_edN h.df).2 ⟨u, v, q, hq', hed, rfl⟩)
    ⟨vl G' (numN M P n), ?_, ?_⟩
  · rw [pr_vl]; exact vl_mem_vl.2 ⟨q, hq', h3⟩
  · rw [pr_vl]; exact vl_mem_vl.2 ⟨q, hq', h4⟩

/-- Every colouring of the edges has a partition of the vertices each of whose classes misses a colour. -/
theorem no_good (h : Core M W P ed) (c : Ext M G) (hc : IsMap c (vl G (edN M ed)) (vl G (wN M P W))) :
    ∃ f, IsMap f (vl G (wN M P W)) (omega (Ext M G)) ∧ ∀ n, n ε omega (Ext M G) → ∃ a, a ε vl G (wN M P W) ∧
      ∀ x y, x ε vl G (wN M P W) → y ε vl G (wN M P W) → upair x y ε vl G (edN M ed) → pr x n ε f → pr y n ε f →
        ¬ pr (upair x y) a ε c := by
  obtain ⟨χ, rfl⟩ := vl_surj c
  obtain ⟨a₀, a₁, ha⟩ := h.two
  have h1 := chk_df (M := M) (P := P) (W := W)
  have h2 := numN_df (M := M) (P := P)
  let Z : P → W → W → Prop := fun q u v => MemF q (opN P (upN P (chk M P u) (chk M P v)) (chk M P a₀)) χ
  have hZ : Df M (fun z : P × W × W => Z z.1 z.2.1 z.2.2) := by
    have h3 : Df M (fun z : P × W × W => (chk M P z.2.1 : M)) := h1.comp (by fun_prop)
    have h4 : Df M (fun z : P × W × W => (chk M P z.2.2 : M)) := h1.comp (by fun_prop)
    simp only [Z]; unfold upN; fun_prop
  obtain ⟨col, bit, hcol, hmono, hfun, hden, hbit⟩ := h.column Z hZ fun hq h => h.mono hq
  let R : M → P → Prop := fun x q => ∃ v n, x = opN P (chk M P v) (numN M P n) ∧ col q v n
  have hR : Df M (fun z : M × P => R z.1 z.2) := by
    have h3 : Df M (fun z : ((M × P) × W) × Om M => col z.1.1.2 z.1.2 z.2) :=
      hcol.comp (f := fun z : ((M × P) × W) × Om M => (z.1.1.2, z.1.2, z.2)) (by fun_prop)
    have h4 : Df M (fun z : ((M × P) × W) × Om M => (chk M P z.1.2 : M)) := h1.comp (by fun_prop)
    fun_prop
  have hc' : ∀ {π : M} {r : P}, Ch (nm R) π r ↔ R π r := by
    refine ch_nm hR (img (fun z : W × Om M => opN P (chk M P z.1) (numN M P z.2))) ?_
    have h4 : Df M (fun z : W × Om M => (chk M P z.1 : M)) := h1.comp (by fun_prop)
    rintro _ _ ⟨v, n, rfl, _⟩
    exact (mem_img (by fun_prop)).2 ⟨(v, n), rfl⟩
  have hm : ∀ {x y : Ext M G}, pr x y ε vl G (nm R) ↔ ∃ v n q, Gm G q ∧ col q v n ∧ x = vl G (chk M P v) ∧
      y = vl G (numN M P n) := fun {x y} => by
    rw [mem_vl]
    constructor
    · rintro ⟨π, r, h, hr, h'⟩
      obtain ⟨v, n, rfl, h3⟩ := hc'.1 h
      rw [← pr_vl, pr_inj] at h'
      exact ⟨v, n, r, hr, h3, h'.1, h'.2⟩
    · rintro ⟨v, n, r, hr, h3, rfl, rfl⟩
      exact ⟨_, r, hc'.2 ⟨v, n, rfl, h3⟩, hr, pr_vl _ _⟩
  have hm' : ∀ {v : W} {n : Om M}, pr (vl G (chk M P v)) (vl G (numN M P n)) ε vl G (nm R) → ∃ q, Gm G q ∧ col q v n := by
    intro v n h
    obtain ⟨v', n', q, hq, h3, h4, h5⟩ := hm.1 h
    rw [vl_chk_inj h4, vl_num_inj h5]; exact ⟨q, hq, h3⟩
  refine ⟨vl G (nm R), ⟨fun p hp => ?_, fun x hx => ?_, fun x y _ h => ?_⟩, fun n hn => ?_⟩
  · obtain ⟨π, r, h, hr, rfl⟩ := mem_vl.1 hp
    obtain ⟨v, n, rfl, h3⟩ := hc'.1 h
    exact ⟨_, _, mem_wN.2 ⟨v, rfl⟩, (pr_vl _ _).symm⟩
  · obtain ⟨v, rfl⟩ := mem_wN.1 hx
    obtain ⟨q, hq, n, h3⟩ := hG.out.meet (fun q => ∃ n, col q v n) (by
      have : Df M (fun z : P × Om M => col z.1 v z.2) :=
        hcol.comp (f := fun z : P × Om M => (z.1, v, z.2)) (by fun_prop)
      fun_prop) fun p => hden p v
    refine ⟨vl G (numN M P n), hm.2 ⟨v, n, q, hq, h3, rfl, rfl⟩, fun z hz => ?_⟩
    obtain ⟨v', m, q', hq', h4, h5, rfl⟩ := hm.1 hz
    cases vl_chk_inj h5
    obtain ⟨r, _, h6, h7⟩ := hq.dir hq'
    rw [hfun (hmono h6 h3) (hmono h7 h4)]
  · obtain ⟨_, n, _, _, _, _, rfl⟩ := hm.1 h; exact vl_num_mem n
  · rw [← vl_omN (M := M) (P := P)] at hn
    obtain ⟨n, rfl⟩ := mem_omN.1 hn
    -- the values of `c` on the edges of the class `n`
    have key : ∀ x y a, upair x y ε vl G (edN M ed) → pr x (vl G (numN M P n)) ε vl G (nm R) →
        pr y (vl G (numN M P n)) ε vl G (nm R) → pr (upair x y) a ε vl G χ →
        (bit n → a = vl G (chk M P a₀)) ∧ (¬ bit n → a ≠ vl G (chk M P a₀)) := by
      intro x y a hxy hx hy hca
      have hxy' := hxy
      obtain ⟨u, v, q, hq, h3, e⟩ := (mem_edN h.df).1 hxy
      have hu : pr (vl G (chk M P u)) (vl G (numN M P n)) ε vl G (nm R) ∧
          pr (vl G (chk M P v)) (vl G (numN M P n)) ε vl G (nm R) := by
        rcases upair_eq e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hx, hy⟩
        · exact ⟨hy, hx⟩
      obtain ⟨q1, hq1, h4⟩ := hm' hu.1
      obtain ⟨q2, hq2, h5⟩ := hm' hu.2
      obtain ⟨r, hr, h6, h7⟩ := hq.dir hq1
      obtain ⟨s, hs, h8, h9⟩ := hr.dir hq2
      have h10 := hbit (h.mono (h8.trans h6) h3) (hmono (h8.trans h7) h4) (hmono h9 h5)
      rw [e] at hca hxy'
      constructor
      · intro hb
        obtain ⟨t, ht, _, h11⟩ := hG.out.below hs (D := fun t => Z t u v)
          (hZ.comp (f := fun t => (t, u, v)) (by fun_prop)) (h10.1 hb)
        refine hc.uniq hxy' hca ?_
        rw [upair_vl, pr_vl]; exact vl_mem_vl.2 ⟨t, ht, h11⟩
      · rintro hb rfl
        rw [upair_vl, pr_vl] at hca
        obtain ⟨t, ht, h11⟩ := vl_mem_vl.1 hca
        obtain ⟨t', _, h12, h13⟩ := hs.dir ht
        exact h10.2 hb t' h12 (h11.mono h13)
    by_cases hb : bit n
    · refine ⟨vl G (chk M P a₁), mem_wN.2 ⟨a₁, rfl⟩, fun x y _ _ hxy hx hy hca => ha ?_⟩
      exact (vl_chk_inj ((key x y _ hxy hx hy hca).1 hb)).symm
    · exact ⟨vl G (chk M P a₀), mem_wN.2 ⟨a₀, rfl⟩, fun x y _ _ hxy hx hy hca => (key x y _ hxy hx hy hca).2 hb rfl⟩

/-- **Problem 1176 fails in the generic extension.** -/
theorem not_Q_N [Countable M] (h : Core M W P ed) : ¬ Realize (EN (M := M) G) Fin.elim0 Q := by
  refine not_Q_of (N := Ext M G) (vl G (wN M P W)) (vl G (edN M ed)) ?_ ?_ ?_ ?_ ?_ (no_coloring h) (no_good h)
  · rintro x y hx hy
    obtain ⟨a, rfl⟩ := mem_wN.1 hx
    obtain ⟨b, _, rfl⟩ := mem_chk.1 hy
    exact mem_wN.2 ⟨b, rfl⟩
  · rintro x y hx hy
    obtain ⟨a, rfl⟩ := mem_wN.1 hx
    obtain ⟨b, rfl⟩ := mem_wN.1 hy
    rcases lt_trichotomy a b with h1 | rfl | h1
    · exact Or.inr (Or.inl (mem_chk.2 ⟨a, h1, rfl⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (mem_chk.2 ⟨b, h1, rfl⟩))
  · rintro x y z hz hx hy
    obtain ⟨a, rfl⟩ := mem_wN.1 hz
    obtain ⟨b, hb, rfl⟩ := mem_chk.1 hy
    obtain ⟨d, hd, rfl⟩ := mem_chk.1 hx
    exact mem_chk.2 ⟨d, hd.trans hb, rfl⟩
  · rintro x hx
    obtain ⟨a, rfl⟩ := mem_wN.1 hx
    exact chk_ctb (h.ctb a)
  · rintro p hp
    obtain ⟨u, v, q, _, h1, rfl⟩ := (mem_edN h.df).1 hp
    exact ⟨_, mem_wN.2 ⟨u, rfl⟩, _, mem_wN.2 ⟨v, rfl⟩, fun e => (h.lt h1).ne (vl_chk_inj e), rfl⟩

end

/-- Every condition forces the negation of Problem 1176. -/
theorem forces_not_Q {M : Type} [SetModel M] [Countable M] {P : Type} [Cod M P] [Small M P] [Preorder P] [DfOrder M P]
    {W : Type} [Cod M W] [Small M W] [LinearOrder W] [IWO M W] {ed : P → W → W → Prop} (h : Core M W P ed) (p : P) :
    (atom M P).Force Fin.elim0 p Q.neg.toBasic := by
  refine force_dense Q.neg.toBasic fun q _ => ?_
  obtain ⟨G, hq, hG⟩ := exists_gen M q
  have : Fact (Gen M G) := ⟨hG⟩
  have e : vl (M := M) G ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Ext M G) := Subsingleton.elim _ _
  have h1 : Realize (EN (M := M) G) Fin.elim0 Q.neg := not_Q_N h
  rw [← e] at h1
  obtain ⟨r, hr, h2⟩ := (tr hG Q.neg _).1 h1
  obtain ⟨s, _, h3, h4⟩ := hq.dir hr
  exact ⟨s, h3, (atom M P).force_mono _ _ h4 h2⟩

end Puente
