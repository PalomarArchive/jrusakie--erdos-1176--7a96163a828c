module
-- Adapted from OpenAI's PartitionConsistency and the III-C3b draft. See NOTICE.
public import Mathlib
public import OAI.SetTheory.PartitionConsistency.Logic.Proofs

@[expose] public section

/-!
# The sentences on the proof side

The ZF axioms and AC come from OpenAI's SetLanguage. The graph sentence and
GCH come from Erdos1176.Proof.Sentence and Puente.GCH of the earlier development.
We group these definitions here to give the auxiliary proofs generated for finite
indices the same names as in the stand-alone specification. No proof module
imports Challenge. The other PartitionConsistency sentences remain in SetLanguage.
-/

namespace OAI

namespace PartitionConsistency
namespace SetLanguage
open Formula

/-! All abbreviations in this namespace expand to formulas of the pure language
of equality and membership. Functions are sets of Kuratowski pairs *inside the
structure*. In particular, no quantification over external Lean functions is
used in PP, Choice, or ordinal-indexed Choice. -/

/-- `a ⊆ b`. -/
def subset {n} (a b : Fin n) : Formula n :=
  rename ![a, b] (Formula.all ((Formula.mem 2 0).imp (Formula.mem 2 1)) : Formula 2)

/-- `a = ∅`. -/
def empty {n} (a : Fin n) : Formula n :=
  rename ![a] (Formula.all (Formula.mem 1 0).neg : Formula 1)

/-- `a ≠ ∅`, stated as existence of a member. -/
def nonempty {n} (a : Fin n) : Formula n :=
  rename ![a] (Formula.ex (Formula.mem 1 0) : Formula 1)

/-- `p = {x,y}`. -/
def unorderedPair {n} (p x y : Fin n) : Formula n :=
  rename ![p, x, y]
    (Formula.all ((Formula.mem 3 0).iff ((Formula.equal 3 1).disj (Formula.equal 3 2))) : Formula 3)

/-- `b = a ∪ {a}`. -/
def successor {n} (b a : Fin n) : Formula n :=
  rename ![b, a]
    (Formula.all ((Formula.mem 2 0).iff ((Formula.mem 2 1).disj (Formula.equal 2 1))) : Formula 2)

/-- Kuratowski ordered pair: `p = {{x},{x,y}}`. -/
def orderedPair {n} (p x y : Fin n) : Formula n :=
  rename ![p, x, y]
    (Formula.ex (Formula.ex ((unorderedPair 3 1 1).conj
      ((unorderedPair 4 1 2).conj (unorderedPair 0 3 4)))) : Formula 3)

/-- The internal graph relation `⟨x,y⟩ ∈ f`. -/
def edge {n} (f x y : Fin n) : Formula n :=
  rename ![f, x, y]
    (Formula.ex ((Formula.mem 3 0).conj (orderedPair 3 1 2)) : Formula 3)

/-- `f` is a set graph of a function whose domain is exactly `d`.
The first conjunct excludes non-pairs and graph entries outside the domain;
the second conjunct asserts totality and single-valuedness. -/
def functionOn {n} (f d : Fin n) : Formula n :=
  rename ![f, d]
    ((Formula.all ((Formula.mem 2 0).imp
        (Formula.ex (Formula.ex ((Formula.mem 3 1).conj (orderedPair 2 3 4)))))).conj
      (Formula.all ((Formula.mem 2 1).imp
        (Formula.ex ((edge 0 2 3).conj (Formula.all ((edge 0 2 4).imp (Formula.equal 4 3))))))) : Formula 2)

/-- Internal set function `f : d → r`. -/
def mapsTo {n} (f d r : Fin n) : Formula n :=
  rename ![f, d, r]
    ((functionOn 0 1).conj
      (Formula.all (Formula.all ((Formula.mem 3 1).imp ((edge 0 3 4).imp (Formula.mem 4 2))))) : Formula 3)

/-- Internal set surjection `f : d ↠ r`. -/
def surjection {n} (f d r : Fin n) : Formula n :=
  rename ![f, d, r]
    ((mapsTo 0 1 2).conj
      (Formula.all ((Formula.mem 3 2).imp (Formula.ex ((Formula.mem 4 1).conj (edge 0 4 3))))) : Formula 3)

/-- Internal set injection `f : d ↪ r`. -/
def injection {n} (f d r : Fin n) : Formula n :=
  rename ![f, d, r]
    ((mapsTo 0 1 2).conj
      (Formula.all (Formula.all (.all
        ((Formula.mem 3 1).imp ((Formula.mem 4 1).imp
          (((edge 0 3 5).conj (edge 0 4 5)).imp (Formula.equal 3 4))))))) : Formula 3)

/-- Transitivity of a set (not transitivity of the external structure). -/
def transitiveSet {n} (a : Fin n) : Formula n :=
  rename ![a]
    (Formula.all (Formula.all ((Formula.mem 1 0).imp ((Formula.mem 2 1).imp (Formula.mem 2 0)))) : Formula 1)

/-- Membership is an internal strict linear order on `a`. -/
def membershipLinear {n} (a : Fin n) : Formula n :=
  rename ![a]
    ((Formula.all ((Formula.mem 1 0).imp (Formula.mem 1 1).neg)).conj
      ((Formula.all (Formula.all (Formula.all ((Formula.mem 1 0).imp ((Formula.mem 2 0).imp ((Formula.mem 3 0).imp
        (((Formula.mem 1 2).conj (Formula.mem 2 3)).imp (Formula.mem 1 3)))))))).conj
        (Formula.all (Formula.all ((Formula.mem 1 0).imp ((Formula.mem 2 0).imp
          ((Formula.equal 1 2).disj ((Formula.mem 1 2).disj (Formula.mem 2 1)))))))) : Formula 1)

/-- Every nonempty internal subset of `a` has a membership-minimal element.
This does NOT assert external well-foundedness of the relation. -/
def membershipWellFounded {n} (a : Fin n) : Formula n :=
  rename ![a]
    (Formula.all (((subset 1 0).conj (nonempty 1)).imp
      (Formula.ex ((Formula.mem 2 1).conj (Formula.all ((Formula.mem 3 1).imp (Formula.mem 3 2).neg))))) : Formula 1)

/-- A von Neumann ordinal: a transitive set internally wellordered by membership. -/
def ordinal {n} (a : Fin n) : Formula n :=
  (transitiveSet a).conj ((membershipLinear a).conj (membershipWellFounded a))

/-- A choice function on the set `A` of nonempty sets. -/
def choiceOn {n} (c A : Fin n) : Formula n :=
  rename ![c, A]
    ((functionOn 0 1).conj
      (Formula.all ((Formula.mem 2 1).imp (Formula.ex ((edge 0 2 3).conj (Formula.mem 3 2))))) : Formula 2)
/-- Ordinary Choice for every set of nonempty sets. -/
def AC : Sentence :=
  Formula.all ((Formula.all ((Formula.mem 1 0).imp (nonempty 1))).imp (Formula.ex (choiceOn 1 0)))
/-! Full pure-set ZF, not a finite fragment and not ZFA. -/

def extensionality : Sentence :=
  Formula.all (Formula.all ((Formula.all ((Formula.mem 2 0).iff (Formula.mem 2 1))).imp (Formula.equal 0 1)))

def emptySet : Sentence := Formula.ex (empty 0)

def pairing : Sentence := Formula.all (Formula.all (Formula.ex (unorderedPair 2 0 1)))

def union : Sentence :=
  Formula.all (Formula.ex (Formula.all ((Formula.mem 2 1).iff (Formula.ex ((Formula.mem 3 0).conj (Formula.mem 2 3))))))

def powerSet : Sentence := Formula.all (Formula.ex (Formula.all ((Formula.mem 2 1).iff (subset 2 0))))

def infinity : Sentence :=
  Formula.ex ((Formula.ex ((Formula.mem 1 0).conj (empty 1))).conj
    (Formula.all ((Formula.mem 1 0).imp (Formula.ex ((Formula.mem 2 0).conj (successor 2 1))))))

def foundation : Sentence :=
  Formula.all ((nonempty 0).imp
    (Formula.ex ((Formula.mem 1 0).conj (Formula.all ((Formula.mem 2 1).imp (Formula.mem 2 0).neg)))))

/-- The instance of Separation for an entirely arbitrary formula `p(params,x)`.
All parameters are universally closed. Neither the quantifier complexity of
`p` nor the number of parameters is bounded. -/
def separation {n} (p : Formula (n + 1)) : Sentence :=
  let A : Fin (n + 3) := (Fin.last n).castSucc.castSucc
  let B : Fin (n + 3) := (Fin.last (n + 1)).castSucc
  let x : Fin (n + 3) := Fin.last (n + 2)
  let r : Fin (n + 1) → Fin (n + 3) :=
    Fin.lastCases x (fun i => i.castSucc.castSucc.castSucc)
  close (Formula.all (Formula.ex (Formula.all ((Formula.mem x B).iff ((Formula.mem x A).conj (rename r p))))))

/-- Substitution into a binary formula with `n` additional parameters. -/
def relation {n m} (p : Formula (n + 2)) (params : Fin n → Fin m) (x y : Fin m) :
    Formula m :=
  rename (Fin.lastCases y (Fin.lastCases x params)) p

/-- The instance of Replacement for an entirely arbitrary formula
`p(params,x,y)`: if it is single-valued and total on `A`, its image is a set.
As with Separation, the parameters are all universally closed. -/
def replacement {n} (p : Formula (n + 2)) : Sentence :=
  let unique : Formula (n + 3) :=
    Formula.all ((relation p (fun i => i.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (n + 1)).castSucc.castSucc (Fin.last (n + 3))).imp
      (Formula.equal (Fin.last (n + 3)) (Fin.last (n + 2)).castSucc))
  let totalFunctional : Formula (n + 1) :=
    Formula.all ((Formula.mem (Fin.last (n + 1)) (Fin.last n).castSucc).imp
      (Formula.ex ((relation p (fun i => i.castSucc.castSucc.castSucc)
        (Fin.last (n + 1)).castSucc (Fin.last (n + 2))).conj unique)))
  let image : Formula (n + 1) :=
    Formula.ex (Formula.all ((Formula.mem (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc).iff
      (Formula.ex ((Formula.mem (Fin.last (n + 3)) (Fin.last n).castSucc.castSucc.castSucc).conj
        (relation p (fun i => i.castSucc.castSucc.castSucc.castSucc)
          (Fin.last (n + 3)) (Fin.last (n + 2)).castSucc)))))
  close (Formula.all (totalFunctional.imp image))

/-- Exactly the axioms and all schema instances of pure first-order ZF. -/
inductive IsZFAxiom : Sentence → Prop where
  | extensionality : IsZFAxiom extensionality
  | emptySet : IsZFAxiom emptySet
  | pairing : IsZFAxiom pairing
  | union : IsZFAxiom union
  | powerSet : IsZFAxiom powerSet
  | infinity : IsZFAxiom infinity
  | foundation : IsZFAxiom foundation
  | separation {n} (p : Formula (n + 1)) : IsZFAxiom (separation p)
  | replacement {n} (p : Formula (n + 2)) : IsZFAxiom (replacement p)

/-- Zermelo–Fraenkel set theory, without Choice. -/
def ZF : Theory := {p | IsZFAxiom p}
end SetLanguage
end PartitionConsistency

end OAI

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

end Erdos1176.Sent

namespace Puente
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula OAI.PartitionConsistency.SetLanguage
open Erdos1176.Sent
/-- `p` is the power set of `x`. -/
def isPow {n : ℕ} (p x : Fin n) : Formula n :=
  rename ![p, x] (.all (((Formula.mem 2 0).imp (subset 2 1)).conj ((subset 2 1).imp (.mem 2 0))) : Formula 2)

/-- **GCH**: if `x` is infinite and `x ≲ y ≲ 𝒫(x)`, then `y ≲ x` or `𝒫(x) ≲ y`, where `≲` is the existence of an
injection. Variables: `0 = ω`, `1 = x`, `2 = 𝒫(x)`, `3 = y`. -/
def GCH : Sentence :=
  .all ((isOmega 0).imp (.all ((injects 0 1).imp (.all ((isPow 2 1).imp (.all ((injects 1 3).imp ((injects 3 2).imp
    ((injects 3 1).disj (injects 2 3))))))))))

end Puente
