module

public import Erdos1176.Proof.Basics

@[expose] public section


/-!
# `ω₁` and graphs in the extension (module F2, part 1)

General lemmas for an arbitrary partial order `P` with top: check names of ordinals are forced to be ordinals, countable
ordinals are forced to be countable, unfolding lemmas for the formulas of `Sentence.lean`.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
set_option linter.unusedSectionVars false

namespace Erdos1176.Force

universe u
variable {P : Type u} [PartialOrder P] [OrderTop P]

noncomputable section

namespace Fn
open Tk

theorem forces_adj {n} (v : Fin n → (sys P).Name) (p : P) (E x y : Fin n) :
    (sys P).Forces v p (Sent.adj E x y) ↔ (sys P).atomic.MemF p ((v x).pair (v y)) (v E) := by
  simp only [SymmetricSystem.Forces, Sent.adj, (sys P).atomic.forceFormula_rename (sys P).atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_ex, ForcingQuotient.AtomicData.forceFormula_conj,
    ForcingQuotient.AtomicData.forceFormula_mem, forces_unorderedPair]
  constructor
  · intro h
    apply (sys P).atomic_regular.2
    intro q hqp
    obtain ⟨r, hrq, z, hm, he⟩ := h q hqp
    exact ⟨r, hrq, ((sys P).atomic.mem_congr he ((sys P).atomic.eq_refl r _)).mp hm⟩
  · intro h q hqp
    exact ⟨q, le_rfl, _, (sys P).atomic.mem_mono hqp h, (sys P).atomic.eq_refl _ _⟩

theorem forces_transitiveSet_ordN {n} (v : Fin n → (sys P).Name) (p : P) (a : Fin n) (o : Ordinal.{u}) (h : v a = ordN o) :
    (sys P).Forces v p (SetLanguage.transitiveSet a) := by
  simp only [SetLanguage.transitiveSet, SymmetricSystem.Forces,
    (sys P).atomic.forceFormula_rename (sys P).atomic_regular,
    (sys P).atomic.forceFormula_all (sys P).atomic_regular, (sys P).atomic.forceFormula_imp (sys P).atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_mem]
  intro x y q _ hx r hr hy
  change (sys P).atomic.MemF q x (v a) at hx
  change (sys P).atomic.MemF r y x at hy
  change (sys P).atomic.MemF r y (v a)
  rw [h] at hx ⊢
  rw [memF_ordN]
  intro s hs
  obtain ⟨t, ht, b, hb, he⟩ := memF_ordN.mp hx s (hs.trans hr)
  obtain ⟨t', ht', c, hc, he'⟩ := memF_ordN.mp ((memF_congr_right he).mp ((sys P).atomic.mem_mono (ht.trans hs) hy)) t le_rfl
  exact ⟨t', ht'.trans ht, c, hc.trans hb, he'⟩

theorem forces_membershipLinear_ordN {n} (v : Fin n → (sys P).Name) (p : P) (a : Fin n) (o : Ordinal.{u}) (h : v a = ordN o) :
    (sys P).Forces v p (SetLanguage.membershipLinear a) := by
  simp only [SetLanguage.membershipLinear, SymmetricSystem.Forces,
    (sys P).atomic.forceFormula_rename (sys P).atomic_regular,
    (sys P).atomic.forceFormula_all (sys P).atomic_regular, (sys P).atomic.forceFormula_imp (sys P).atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj, ForcingQuotient.AtomicData.forceFormula_disj,
    ForcingQuotient.AtomicData.forceFormula_equal,
    ForcingQuotient.AtomicData.forceFormula_mem]
  refine ⟨?_, ?_, ?_⟩
  · intro x q _ hx r hr hxx
    change (sys P).atomic.MemF q x (v a) at hx
    change (sys P).atomic.MemF r x x at hxx
    rw [h] at hx
    obtain ⟨s, hs, b, hb, he⟩ := memF_ordN.mp hx r hr
    have h1 := ((sys P).atomic.mem_congr he he).mp ((sys P).atomic.mem_mono hs hxx)
    exact lt_irrefl _ (memF_ordN_ordN_iff.mp h1)
  · intro x y z q _ hx r hr hy s hs hz t ht hxyz
    change (sys P).atomic.MemF s z (v a) at hz
    change (sys P).atomic.MemF t x y ∧ (sys P).atomic.MemF t y z at hxyz
    change (sys P).atomic.MemF t x z
    rw [h] at hz
    apply memF_of_dense
    intro t₁ ht₁
    obtain ⟨t₂, ht₂, b, hb, he⟩ := memF_ordN.mp hz t₁ (ht₁.trans ht)
    have h2 := ht₂.trans ht₁
    obtain ⟨t₃, ht₃, c, hc, he'⟩ := memF_ordN.mp ((memF_congr_right he).mp ((sys P).atomic.mem_mono h2 hxyz.2)) t₂ le_rfl
    obtain ⟨t₄, ht₄, d, hd, he''⟩ := memF_ordN.mp
      ((memF_congr_right he').mp ((sys P).atomic.mem_mono (ht₃.trans h2) hxyz.1)) t₃ le_rfl
    refine ⟨t₄, (ht₄.trans ht₃).trans ht₂, ?_⟩
    exact ((sys P).atomic.mem_congr he'' ((sys P).atomic.eq_mono (ht₄.trans ht₃) he)).mpr
      (memF_ordN_ordN_iff.mpr (hd.trans hc))
  · intro x y q _ hx r hr hy s hs
    change (sys P).atomic.MemF q x (v a) at hx
    change (sys P).atomic.MemF r y (v a) at hy
    rw [h] at hx hy
    obtain ⟨t, ht, b, hb, he⟩ := memF_ordN.mp hx s (hs.trans hr)
    obtain ⟨t', ht', c, hc, he'⟩ := memF_ordN.mp hy t (ht.trans hs)
    have he := (sys P).atomic.eq_mono ht' he
    refine ⟨t', ht'.trans ht, ?_⟩
    rcases lt_trichotomy b c with hbc | rfl | hbc
    · exact Or.inr fun q hq => ⟨q, le_rfl, Or.inl ((sys P).atomic.mem_mono hq
        (((sys P).atomic.mem_congr he he').mpr (memF_ordN_ordN_iff.mpr hbc)))⟩
    · exact Or.inl ((sys P).atomic.eq_trans he ((sys P).atomic.eq_symm he'))
    · exact Or.inr fun q hq => ⟨q, le_rfl, Or.inr ((sys P).atomic.mem_mono hq
        (((sys P).atomic.mem_congr he' he).mpr (memF_ordN_ordN_iff.mpr hbc)))⟩

theorem forces_membershipWellFounded_ordN {n} (v : Fin n → (sys P).Name) (p : P) (a : Fin n) (o : Ordinal.{u})
    (h : v a = ordN o) : (sys P).Forces v p (SetLanguage.membershipWellFounded a) := by
  simp only [SetLanguage.membershipWellFounded, SymmetricSystem.Forces,
    (sys P).atomic.forceFormula_rename (sys P).atomic_regular,
    (sys P).atomic.forceFormula_all (sys P).atomic_regular, (sys P).atomic.forceFormula_imp (sys P).atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj, ForcingQuotient.AtomicData.forceFormula_ex,
    ForcingQuotient.AtomicData.forceFormula_mem, (sys P).forces_subset, forces_nonempty]
  rintro x q _ ⟨hsub, hne⟩ r hr
  change (sys P).SubsetF q x (v a) at hsub
  change ∀ q', q' ≤ q → ∃ r, r ≤ q' ∧ ∃ y, (sys P).atomic.MemF r y x at hne
  rw [h] at hsub
  -- the least ordinal that some condition below `r` puts into `x`
  obtain ⟨r₁, hr₁, y, hy⟩ := hne r hr
  obtain ⟨r₂, hr₂, b, hb, he⟩ := memF_ordN.mp (hsub y r₁ (hr₁.trans hr) hy) r₁ le_rfl
  let T : Set Ordinal.{u} := {b | ∃ s ≤ r, (sys P).atomic.MemF s (ordN b) x}
  have hT : T.Nonempty := ⟨b, r₂, hr₂.trans hr₁, (memF_congr_left he).mp ((sys P).atomic.mem_mono hr₂ hy)⟩
  obtain ⟨s, hs, hm⟩ := wellFounded_lt.min_mem T hT
  refine ⟨s, hs, ordN (wellFounded_lt.min T hT), hm, ?_⟩
  intro z t ht hz t' ht' hzm
  change (sys P).atomic.MemF t z x at hz
  change (sys P).atomic.MemF t' z (ordN _) at hzm
  obtain ⟨t₂, ht₂, c, hc, he'⟩ := memF_ordN.mp hzm t' le_rfl
  refine wellFounded_lt.not_lt_min T (x := c) ⟨t₂, ((ht₂.trans ht').trans ht).trans hs, ?_⟩ hc
  exact (memF_congr_left he').mp ((sys P).atomic.mem_mono (ht₂.trans ht') hz)

theorem forces_ordinal_ordN {n} (v : Fin n → (sys P).Name) (p : P) (a : Fin n) (o : Ordinal.{u}) (h : v a = ordN o) :
    (sys P).Forces v p (SetLanguage.ordinal a) :=
  ⟨forces_transitiveSet_ordN v p a o h, forces_membershipLinear_ordN v p a o h, forces_membershipWellFounded_ordN v p a o h⟩

/-- An injection of ordinals in the ground model is an injection in the extension. -/
theorem forces_injection_ordN {a b : Ordinal.{u}} (j : Set.Iio a → Set.Iio b) (hj : Function.Injective j) (p : P) :
    (sys P).Forces ![nGraph (P := P) (fun i : Set.Iio a => ordN i.1) (fun i => ordN (j i).1), ordN a, ordN b] p
      (SetLanguage.injection 0 1 2) := by
  apply forces_injection_nGraph
  · exact fun i q _ => memF_ordN_ordN_iff.mpr i.2
  · exact fun i q _ => memF_ordN_ordN_iff.mpr (j i).2
  · intro x q _ hx r hr
    obtain ⟨s, hs, c, hc, he⟩ := memF_ordN.mp hx r hr
    exact ⟨s, hs, ⟨c, hc⟩, he⟩
  · intro i i' q _ he
    rw [Subtype.ext (eqF_ordN_iff.mp he)]
    exact (sys P).atomic.eq_refl _ _
  · intro i i' q _ he
    rw [hj (Subtype.ext (eqF_ordN_iff.mp he))]
    exact (sys P).atomic.eq_refl _ _

/-- If `ω₁` is not collapsed, then the check name of `ω₁` satisfies the formula `isOmegaOne`. -/
theorem forces_isOmegaOne {n} (v : Fin n → (sys P).Name) (p : P) (A w : Fin n) (hA : v A = ordN (Ordinal.omega 1))
    (hw : v w = omegaN)
    (hno : ∀ q ≤ p, ∀ f : (sys P).Name, ¬ (sys P).Forces ![f, ordN (Ordinal.omega 1), omegaN] q (SetLanguage.injection 0 1 2)) :
    (sys P).Forces v p (Sent.isOmegaOne A w) := by
  simp only [Sent.isOmegaOne, SymmetricSystem.Forces,
    (sys P).atomic.forceFormula_rename (sys P).atomic_regular, ForcingQuotient.AtomicData.forceFormula_conj,
    (sys P).atomic.forceFormula_neg (sys P).atomic_regular]
  refine ⟨forces_ordinal_ordN _ p 0 _ hA, ?_, ?_⟩
  · intro q hq h
    obtain ⟨r, hr, f, hf⟩ := (forces_injects_iff _ _ _ _).mp h q le_rfl
    refine hno r (hr.trans hq) f ?_
    have : (![f, (v ∘ ![A, w]) 0, (v ∘ ![A, w]) 1] : Fin 3 → (sys P).Name) = ![f, ordN (Ordinal.omega 1), omegaN] := by
      simp [hA, hw]
    rwa [this] at hf
  · refine (forces_bAll _ _ _ _).mpr fun x q hq hx => (forces_injects_iff _ _ _ _).mpr fun r hr => ?_
    change (sys P).atomic.MemF q x (v A) at hx
    rw [hA] at hx
    obtain ⟨s, hs, a, ha, he⟩ := memF_ordN.mp hx r hr
    have hc : Countable (Set.Iio a) := by
      rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal, ← Cardinal.lift_aleph0.{u + 1, u}, Cardinal.lift_le]
      rw [← Cardinal.ord_aleph, Cardinal.lt_ord] at ha
      exact Order.lt_succ_iff.1 (ha.trans_eq Cardinal.succ_aleph0.symm)
    obtain ⟨j, hj⟩ := exists_injective_nat (Set.Iio a)
    have h1 := forces_injection_ordN (P := P) (a := a) (b := Ordinal.omega0)
      (fun i => ⟨(j i : Ordinal.{u}), Ordinal.natCast_lt_omega0 _⟩)
      (fun i i' h => hj (by simpa using congrArg Subtype.val h)) s
    refine ⟨s, hs, nGraph (fun i : Set.Iio a => ordN i.1) (fun i => ordN (j i : Ordinal.{u})), ?_⟩
    refine ((sys P).atomic.forceFormula_tuple_congr _ _ _ _ ?_).mp h1
    intro i
    fin_cases i
    · exact (sys P).atomic.eq_refl _ _
    · exact (sys P).atomic.eq_symm he
    · change (sys P).atomic.EqF s omegaN (v w)
      rw [hw]; exact (sys P).atomic.eq_refl _ _

end Fn

end

end Erdos1176.Force
