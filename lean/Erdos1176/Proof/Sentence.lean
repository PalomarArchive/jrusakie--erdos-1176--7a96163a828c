module

public import OAI.SetTheory.PartitionConsistency.Logic.GroundModels

@[expose] public section


/-!
# Problem 1176 as a sentence of first-order set theory

The syntax (`Formula`: `∈` and `=` only), the calculus `Derives` and the axioms `ZF`, `AC` are those of
`openai/math`, `lean/OAI/SetTheory/PartitionConsistency` (Apache 2.0). A quantifier binds the last variable.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetLanguage Formula

namespace Erdos1176.Sent

-- The sentence definitions are in Erdos1176.Specification.

/-! ## Reading the formulas in `ZFSet` -/

section read
universe u
open ZFUniverse
variable {n : ℕ} (v : Fin n → ZFSet.{u})

@[simp] theorem realize_bAll (a : Fin n) (φ : Formula (n + 1)) :
    Realize E.{u} v (bAll a φ) ↔ ∀ x ∈ v a, Realize E.{u} (Fin.snoc v x) φ := by
  simp [bAll, Realize, E]

@[simp] theorem realize_bEx (a : Fin n) (φ : Formula (n + 1)) :
    Realize E.{u} v (bEx a φ) ↔ ∃ x ∈ v a, Realize E.{u} (Fin.snoc v x) φ := by
  simp [bEx, Realize, E]

@[simp] theorem realize_adj (e x y : Fin n) :
    Realize E.{u} v (adj e x y) ↔ ({v x, v y} : ZFSet) ∈ v e := by
  simp [adj, Realize, Fin.snoc, Fin.castPred, Fin.castLT, E]

@[simp] theorem realize_isGraph (V e : Fin n) :
    Realize E.{u} v (isGraph V e) ↔ ∀ p ∈ v e, ∃ x ∈ v V, ∃ y ∈ v V, x ≠ y ∧ p = {x, y} := by
  simp [isGraph, Realize, Fin.snoc, Fin.castPred, Fin.castLT]

@[simp] theorem realize_proper (f V C e : Fin n) :
    Realize E.{u} v (proper f V C e) ↔ ZFSet.IsFunc (v V) (v C) (v f) ∧
      ∀ x ∈ v V, ∀ y ∈ v V, ({x, y} : ZFSet) ∈ v e → ¬ ∃ z, ZFSet.pair x z ∈ v f ∧ ZFSet.pair y z ∈ v f := by
  simp [proper, Realize, Fin.snoc, Fin.castPred, Fin.castLT]

end read

end Erdos1176.Sent
