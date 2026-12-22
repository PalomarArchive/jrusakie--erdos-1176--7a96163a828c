import OAI.SetTheory.PartitionConsistency.Logic.GroundModels

/-!
# Problem 1176 as a sentence of first-order set theory

The syntax (`Formula`: `∈` and `=` only), the calculus `Derives` and the axioms `ZF`, `AC` are those of
`openai/math`, `lean/OAI/SetTheory/PartitionConsistency` (Apache 2.0). A quantifier binds the last variable.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetLanguage Formula

namespace Erdos1176.Sent

/-- ZFC. -/
def ZFC : Theory := ZF ∪ {AC}

/-- `∀ x ∈ a, φ`. -/
def bAll {n} (a : Fin n) (φ : Formula (n + 1)) : Formula n :=
  .all ((Formula.mem (Fin.last n) a.castSucc).imp φ)

/-- `∃ x ∈ a, φ`. -/
def bEx {n} (a : Fin n) (φ : Formula (n + 1)) : Formula n :=
  .ex ((Formula.mem (Fin.last n) a.castSucc).conj φ)

/-- `z` contains `∅` and is closed under successor. -/
def inductive' {n} (z : Fin n) : Formula n :=
  rename ![z] ((bEx 0 (empty 1)).conj (bAll 0 (bEx 0 (successor 2 1))) : Formula 1)

/-- `w = ω`, the least inductive set. -/
def isOmega {n} (w : Fin n) : Formula n :=
  rename ![w] ((inductive' 0).conj (.all ((inductive' 1).imp (subset 0 1))) : Formula 1)

/-- There is an injection from `a` into `b`. -/
def injects {n} (a b : Fin n) : Formula n := rename ![a, b] (.ex (injection 2 0 1) : Formula 2)

/-- `A = ω₁`: an uncountable ordinal all of whose members are countable. (`w` is `ω`.) -/
def isOmegaOne {n} (A w : Fin n) : Formula n :=
  rename ![A, w] ((ordinal 0).conj ((injects 0 1).neg.conj (bAll 0 (injects 2 1))) : Formula 2)

/-- `{x, y} ∈ E`. -/
def adj {n} (E x y : Fin n) : Formula n :=
  rename ![E, x, y] (.ex ((Formula.mem 3 0).conj (unorderedPair 3 1 2)) : Formula 3)

/-- `(V, E)` is a graph: every member of `E` is a pair of two different members of `V`. -/
def isGraph {n} (V E : Fin n) : Formula n :=
  rename ![V, E] (bAll 1 (bEx 0 (bEx 0 ((Formula.equal 3 4).neg.conj (unorderedPair 2 3 4)))) : Formula 2)

/-- `f : V → C` is a proper colouring of `(V, E)`. -/
def proper {n} (f V C E : Fin n) : Formula n :=
  rename ![f, V, C, E] ((mapsTo 0 1 2).conj
    (bAll 1 (bAll 1 ((adj 3 4 5).imp (Formula.ex ((edge 0 4 6).conj (edge 0 5 6))).neg))) : Formula 4)

/-- `(V, E)` has a proper colouring with colours in `C`. -/
def colorable {n} (V C E : Fin n) : Formula n := rename ![V, C, E] (.ex (proper 3 0 1 2) : Formula 3)

/-- The class `n` of `f` spans an edge of colour `a`. Arity 6: `0 = V`, `1 = E`, `2 = c`, `3 = f`, `4 = n`, `5 = a`. -/
def spans : Formula 6 :=
  bEx 0 (bEx 0 (bEx 1 ((unorderedPair 8 6 7).conj ((edge 3 6 4).conj ((edge 3 7 4).conj (edge 2 8 5))))))

/-- The conclusion for one graph. Arity 4: `0 = ω`, `1 = ω₁`, `2 = V`, `3 = E`; then `4 = c`, `5 = f`, `6 = n`, `7 = a`. -/
def good : Formula 4 :=
  .ex ((mapsTo 4 3 1).conj (.all ((mapsTo 5 2 0).imp (bEx 0 (bAll 1 (rename ![2, 3, 4, 5, 6, 7] spans))))))

/-- **Problem 1176**: every graph of chromatic number `ℵ₁` has an edge colouring with colours in `ω₁` such that for every
`f : V → ω` some class of `f` spans edges of all colours. Variables: `0 = ω`, `1 = ω₁`, `2 = V`, `3 = E`. -/
def Q : Sentence :=
  .all ((isOmega 0).imp (.all ((isOmegaOne 1 0).imp (.all (.all ((isGraph 2 3).imp
    ((colorable 2 1 3).imp ((colorable 2 0 3).neg.imp good))))))))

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
