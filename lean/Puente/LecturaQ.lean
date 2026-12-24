module

public import Puente.Traduccion

@[expose] public section


/-!
# Reading Problem 1176 in an arbitrary model of ZFC

Audit development (Claude Opus 5.6). `not_Q_of` lists what has to be found in a model `N`, which may be
ill founded, for the sentence `Q` of the original development to fail in `N`.
-/

namespace Puente
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula OAI.PartitionConsistency.SetLanguage Erdos1176.Sent

section
variable {N : Type} [SetModel N] {n : ℕ} (v : Fin n → N)

/-- The set `f` is a map from `D` to `R`. -/
structure IsMap (f D R : N) : Prop where
  dom : ∀ p, p ε f → ∃ x y, x ε D ∧ p = pr x y
  tot : ∀ x, x ε D → ∃ y, pr x y ε f ∧ ∀ z, pr x z ε f → z = y
  ran : ∀ x y, x ε D → pr x y ε f → y ε R

theorem IsMap.uniq {f D R x y z : N} (h : IsMap f D R) (hx : x ε D) (h1 : pr x y ε f) (h2 : pr x z ε f) : y = z := by
  obtain ⟨w, _, hw⟩ := h.tot x hx
  rw [hw y h1, hw z h2]

theorem rd_mapsTo' (f d r : Fin n) : Realize SetModel.E v (mapsTo f d r) ↔ IsMap (v f) (v d) (v r) := by
  simp only [rd_mapsTo, rd_functionOn, isPr_iff, exists_eq_right]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

theorem rd_empty' (a : Fin n) : Realize SetModel.E v (SetLanguage.empty a) ↔ v a = emp := by
  rw [rd_empty]
  exact ⟨fun h => set_ext fun x => ⟨fun h' => (h x h').elim, fun h' => (not_mem_emp x h').elim⟩,
    fun h x => h ▸ not_mem_emp x⟩

theorem rd_successor' (b a : Fin n) : Realize SetModel.E v (successor b a) ↔ v b = suc (v a) := by
  rw [rd_successor]
  exact ⟨fun h => set_ext fun x => (h x).trans mem_suc.symm, fun h x => h ▸ mem_suc⟩

theorem rd_unorderedPair' (p x y : Fin n) : Realize SetModel.E v (unorderedPair p x y) ↔ v p = upair (v x) (v y) := by
  rw [rd_unorderedPair]; exact eq_upair_iff.symm

theorem rd_inductive (z : Fin n) : Realize SetModel.E v (inductive' z) ↔ IsInd (v z) := by
  simp only [inductive', realize_rename, Realize, rd_bEx, rd_bAll, rd_empty', rd_successor']
  simp [Fin.snoc, Fin.castPred, Fin.castLT, IsInd]

theorem rd_isOmega (w : Fin n) : Realize SetModel.E v (isOmega w) ↔ v w = omega N := by
  simp only [isOmega, realize_rename, Realize, rd_inductive, rd_subset]
  simp only [Fin.snoc, Fin.castPred, Fin.castLT, Function.comp]
  simp only [Matrix.cons_val_zero, Fin.val_zero, Fin.val_one, lt_self_iff_false, dite_false, dite_true, zero_lt_one,
    Fin.zero_eta, cast_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact set_ext fun x => ⟨h2 _ isInd_omega x, fun hx => mem_omega.1 hx _ h1⟩
  · intro h
    rw [h]
    exact ⟨isInd_omega, fun z hz x hx => mem_omega.1 hx z hz⟩

/-- There is an injection from `a` into `b`. -/
def Inj (a b : N) : Prop := ∃ f, IsMap f a b ∧ ∀ x y z, x ε a → y ε a → pr x z ε f → pr y z ε f → x = y

theorem rd_injects (a b : Fin n) : Realize SetModel.E v (injects a b) ↔ Inj (v a) (v b) := by
  simp only [injects, realize_rename, Realize, rd_injection, rd_mapsTo', isPr_iff, exists_eq_right]
  rfl

theorem rd_isOmegaOne (A w : Fin n) : Realize SetModel.E v (isOmegaOne A w) ↔
    Realize SetModel.E v (ordinal A) ∧ ¬ Inj (v A) (v w) ∧ ∀ x, x ε v A → Inj x (v w) := by
  simp only [isOmegaOne, realize_rename, Realize, rd_injects, rd_bAll, ordinal, rd_transitiveSet, rd_membershipLinear,
    rd_membershipWellFounded]
  rfl

theorem rd_adj (e x y : Fin n) : Realize SetModel.E v (adj e x y) ↔ upair (v x) (v y) ε v e := by
  simp only [adj, realize_rename, Realize, rd_unorderedPair']
  constructor
  · rintro ⟨p, h, h'⟩
    have h' : p = upair (v x) (v y) := h'
    rw [← h']; exact h
  · exact fun h => ⟨_, h, rfl⟩

theorem rd_isGraph (V e : Fin n) : Realize SetModel.E v (isGraph V e) ↔
    ∀ p, p ε v e → ∃ x, x ε v V ∧ ∃ y, y ε v V ∧ x ≠ y ∧ p = upair x y := by
  simp only [isGraph, realize_rename, Realize, rd_unorderedPair', rd_bEx, rd_bAll]
  rfl

theorem rd_proper (f V C e : Fin n) : Realize SetModel.E v (proper f V C e) ↔ IsMap (v f) (v V) (v C) ∧
    ∀ x, x ε v V → ∀ y, y ε v V → upair x y ε v e → ¬ ∃ z, pr x z ε v f ∧ pr y z ε v f := by
  simp only [proper, realize_rename, Realize, rd_mapsTo', rd_bAll, rd_adj, rd_edge']
  rfl

theorem rd_colorable (V C e : Fin n) : Realize SetModel.E v (colorable V C e) ↔ ∃ f, IsMap f (v V) (v C) ∧
    ∀ x, x ε v V → ∀ y, y ε v V → upair x y ε v e → ¬ ∃ z, pr x z ε f ∧ pr y z ε f := by
  simp only [colorable, realize_rename, Realize, rd_proper]
  rfl

theorem rd_spans (V E c f n a : N) : Realize SetModel.E ![V, E, c, f, n, a] spans ↔
    ∃ x, x ε V ∧ ∃ y, y ε V ∧ ∃ p, p ε E ∧ p = upair x y ∧ pr x n ε f ∧ pr y n ε f ∧ pr p a ε c := by
  simp only [spans, Realize, rd_bEx, rd_unorderedPair', rd_edge']
  rfl

/-- What refutes `Q` in the model `N`: a graph on `A = ω₁`. -/
theorem not_Q_of (A Eg : N) (htr : ∀ x y, x ε A → y ε x → y ε A)
    (hlin : ∀ x y, x ε A → y ε A → x = y ∨ x ε y ∨ y ε x) (htr' : ∀ x y z, z ε A → x ε y → y ε z → x ε z)
    (hctb : ∀ x, x ε A → Inj x (omega N))
    (hgr : ∀ p, p ε Eg → ∃ x, x ε A ∧ ∃ y, y ε A ∧ x ≠ y ∧ p = upair x y)
    (hnc : ∀ f, IsMap f A (omega N) → ∃ x, x ε A ∧ ∃ y, y ε A ∧ upair x y ε Eg ∧ ∃ z, pr x z ε f ∧ pr y z ε f)
    (hng : ∀ c, IsMap c Eg A → ∃ f, IsMap f A (omega N) ∧ ∀ n, n ε omega N → ∃ a, a ε A ∧
      ∀ x y, x ε A → y ε A → upair x y ε Eg → pr x n ε f → pr y n ε f → ¬ pr (upair x y) a ε c) :
    ¬ Realize (SetModel.E (M := N)) Fin.elim0 Q := by
  intro hQ
  have hne : ∀ x y, upair x y ε Eg → x ≠ y := by
    rintro x y h rfl
    obtain ⟨x', _, y', _, hxy, e⟩ := hgr _ h
    have h1 := (eq_upair_iff.1 e x').2 (Or.inl rfl)
    have h2 := (eq_upair_iff.1 e y').2 (Or.inr rfl)
    rw [mem_upair, or_self] at h1 h2
    exact hxy (h1.trans h2.symm)
  have h1 := hQ (omega N) ((rd_isOmega _ _).2 rfl) A ((rd_isOmegaOne _ _ _).2 ⟨?_, ?_, ?_⟩) A Eg ((rd_isGraph _ _ _).2 hgr)
    ((rd_colorable _ _ _ _).2 ?_) (fun h => ?_)
  · obtain ⟨c, hc, h⟩ := h1
    obtain ⟨f, hf, h'⟩ := hng c ((rd_mapsTo' _ _ _ _).1 hc)
    have h2 := h f ((rd_mapsTo' _ _ _ _).2 hf)
    obtain ⟨n, hn, h3⟩ := (rd_bEx _ _ _).1 h2
    obtain ⟨a, ha, h4⟩ := h' n hn
    have h5 := (rd_bAll _ _ _).1 h3 a ha
    rw [realize_rename] at h5
    have e : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 (omega N) : Fin 1 → N) A :
      Fin 2 → N) A : Fin 3 → N) Eg : Fin 4 → N) c : Fin 5 → N) f : Fin 6 → N) n : Fin 7 → N) a : Fin 8 → N) ∘
        ![2, 3, 4, 5, 6, 7] = ![A, Eg, c, f, n, a] := by
      funext i; fin_cases i <;> rfl
    rw [e] at h5
    obtain ⟨x, hx, y, hy, p, hp, rfl, h6, h7, h8⟩ := (rd_spans _ _ _ _ _ _).1 h5
    exact h4 x y hx hy hp h6 h7 h8
  · refine ⟨(rd_transitiveSet _ _).2 htr, (rd_membershipLinear _ _).2 ⟨fun x _ => mem_irrefl x,
      fun x y z _ _ hz => htr' x y z hz, hlin⟩, (rd_membershipWellFounded _ _).2 fun s _ hs =>
        (foundation' hs).imp fun x hx => ⟨hx.1, fun y hy h => hx.2 y h hy⟩⟩
  · rintro ⟨f, hf, hinj⟩
    obtain ⟨x, hx, y, hy, hxy, z, h1, h2⟩ := hnc f hf
    exact hne x y hxy (hinj x y z hx hy h1 h2)
  · exact hctb
  · obtain ⟨F, hF⟩ := image_ex (M := N) (α := El A) (f := fun x => pr x.1 x.1) (by fun_prop)
    have hF' : ∀ x y, pr x y ε F ↔ x ε A ∧ x = y := fun x y => by
      rw [hF]
      constructor
      · rintro ⟨p, e, a, rfl⟩
        have := pr_inj.1 e
        exact ⟨this.1 ▸ a.2, this.1.trans this.2.symm⟩
      · rintro ⟨h, rfl⟩; exact ⟨_, rfl, ⟨x, h⟩, rfl⟩
    refine ⟨F, ⟨fun p hp => ?_, fun x hx => ⟨x, (hF' _ _).2 ⟨hx, rfl⟩, fun z hz => ((hF' _ _).1 hz).2.symm⟩,
      fun x y hx h => ((hF' _ _).1 h).2 ▸ hx⟩, ?_⟩
    · obtain ⟨_, rfl, a, rfl⟩ := (hF p).1 hp; exact ⟨a.1, a.1, a.2, rfl⟩
    · rintro x _ y _ h ⟨z, h1, h2⟩
      exact hne x y h (((hF' _ _).1 h1).2.trans ((hF' _ _).1 h2).2.symm)
  · obtain ⟨f, hf, h⟩ := (rd_colorable _ _ _ _).1 h
    obtain ⟨x, hx, y, hy, h1, h2⟩ := hnc f hf
    exact h x hx y hy h1 h2

end
end Puente
