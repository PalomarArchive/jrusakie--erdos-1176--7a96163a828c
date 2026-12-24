module

public import Mathlib

@[expose] public section

/-!
# Erdős 1176 — relative independence, even with GCH

Read the last three statements first. The first ties the membership sentence
to the graph question in Mathlib's universe of sets. The next two are about
finite derivations in an explicit classical first-order calculus. They assume
syntactic consistency of ZFC and do not assert either answer in Lean.

The syntax and axioms below are extracted from OpenAI's PartitionConsistency
library. The graph statement is adapted from Google DeepMind's Formal
Conjectures. See NOTICE for exact revisions and Apache 2.0 attribution.
This independent specification imports only Mathlib.
-/

namespace OAI.PartitionConsistency
/-- Pure first-order membership syntax with equality. `n` variables are in scope.
A quantifier binds the last variable in its body. There are no atoms/urelements,
function symbols, constants, semantic predicates, or mathematical assumptions
in this syntax. -/
inductive Formula : ℕ → Type where
  | bot {n} : Formula n
  | mem {n} (x y : Fin n) : Formula n
  | equal {n} (x y : Fin n) : Formula n
  | imp {n} (p q : Formula n) : Formula n
  | conj {n} (p q : Formula n) : Formula n
  | disj {n} (p q : Formula n) : Formula n
  | all {n} (p : Formula (n + 1)) : Formula n
  | ex {n} (p : Formula (n + 1)) : Formula n

namespace Formula

abbrev neg {n} (p : Formula n) : Formula n := p.imp .bot
abbrev iff {n} (p q : Formula n) : Formula n := (p.imp q).conj (q.imp p)

/-- Under a binder, a renaming leaves the newly bound variable bound. -/
def liftRen {n m} (r : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.lastCases (Fin.last m) (fun i => (r i).castSucc)

/-- Capture-avoiding renaming; in this relational language all terms are variables. -/
def rename {n m} (r : Fin n → Fin m) : Formula n → Formula m
  | .bot => .bot
  | .mem x y => .mem (r x) (r y)
  | .equal x y => .equal (r x) (r y)
  | .imp p q => .imp (rename r p) (rename r q)
  | .conj p q => .conj (rename r p) (rename r q)
  | .disj p q => .disj (rename r p) (rename r q)
  | .all p => .all (rename (liftRen r) p)
  | .ex p => .ex (rename (liftRen r) p)

abbrev raise {n} (p : Formula n) : Formula (n + 1) := rename Fin.castSucc p

/-- Substitution of a variable term for the variable just quantified. -/
def instantiate {n} (p : Formula (n + 1)) (x : Fin n) : Formula n :=
  rename (Fin.lastCases x id) p

/-- Universal closure of all the free variables. -/
def close : {n : ℕ} → Formula n → Formula 0
  | 0, p => p
  | _ + 1, p => close (.all p)

/-- Satisfaction in an arbitrary relational structure, not necessarily externally
well founded or transitive. In particular, `E` need not be Lean's membership. -/
def Realize {M : Type*} (E : M → M → Prop) {n} (v : Fin n → M) : Formula n → Prop
  | .bot => False
  | .mem x y => E (v x) (v y)
  | .equal x y => v x = v y
  | .imp p q => Realize E v p → Realize E v q
  | .conj p q => Realize E v p ∧ Realize E v q
  | .disj p q => Realize E v p ∨ Realize E v q
  | .all p => ∀ x : M, Realize E (Fin.snoc v x) p
  | .ex p => ∃ x : M, Realize E (Fin.snoc v x) p

end Formula

abbrev Sentence := Formula 0
abbrev Theory := Set Sentence

/-- Classical first-order natural deduction with equality. Hypotheses may be an
infinite theory, but a derivation is a finite inductive proof. The `allI` and
`exE` rules use a fresh last variable, and shift all assumptions to avoid
capture. We allow finitely many free variables in proofs of closed sentences. -/
inductive Derives : {n : ℕ} → Set (Formula n) → Formula n → Prop where
  | hyp {n} {Γ : Set (Formula n)} {p} : p ∈ Γ → Derives Γ p
  | weaken {n} {Γ Δ : Set (Formula n)} {p} :
      Γ ⊆ Δ → Derives Γ p → Derives Δ p
  | impI {n} {Γ : Set (Formula n)} {p q} :
      Derives (insert p Γ) q → Derives Γ (.imp p q)
  | impE {n} {Γ : Set (Formula n)} {p q} :
      Derives Γ (.imp p q) → Derives Γ p → Derives Γ q
  | botE {n} {Γ : Set (Formula n)} {p} : Derives Γ .bot → Derives Γ p
  | classical {n} {Γ : Set (Formula n)} {p} :
      Derives (insert p.neg Γ) .bot → Derives Γ p
  | conjI {n} {Γ : Set (Formula n)} {p q} :
      Derives Γ p → Derives Γ q → Derives Γ (.conj p q)
  | conjL {n} {Γ : Set (Formula n)} {p q} :
      Derives Γ (.conj p q) → Derives Γ p
  | conjR {n} {Γ : Set (Formula n)} {p q} :
      Derives Γ (.conj p q) → Derives Γ q
  | disjL {n} {Γ : Set (Formula n)} {p q} :
      Derives Γ p → Derives Γ (.disj p q)
  | disjR {n} {Γ : Set (Formula n)} {p q} :
      Derives Γ q → Derives Γ (.disj p q)
  | disjE {n} {Γ : Set (Formula n)} {p q r} :
      Derives Γ (.disj p q) → Derives (insert p Γ) r →
      Derives (insert q Γ) r → Derives Γ r
  | allI {n} {Γ : Set (Formula n)} {p : Formula (n + 1)} :
      Derives (Formula.raise '' Γ) p → Derives Γ (.all p)
  | allE {n} {Γ : Set (Formula n)} {p : Formula (n + 1)} (t : Fin n) :
      Derives Γ (.all p) → Derives Γ (p.instantiate t)
  | exI {n} {Γ : Set (Formula n)} {p : Formula (n + 1)} (t : Fin n) :
      Derives Γ (p.instantiate t) → Derives Γ (.ex p)
  | exE {n} {Γ : Set (Formula n)} {p : Formula (n + 1)} {q : Formula n} :
      Derives Γ (.ex p) → Derives (insert p (Formula.raise '' Γ)) q.raise →
      Derives Γ q
  | eqRefl {n} {Γ : Set (Formula n)} (t : Fin n) : Derives Γ (.equal t t)
  | eqSubst {n} {Γ : Set (Formula n)} {s t : Fin n} (p : Formula (n + 1)) :
      Derives Γ (.equal s t) → Derives Γ (p.instantiate s) →
      Derives Γ (p.instantiate t)
  | rename {n m} {Γ : Set (Formula n)} {p : Formula n} (r : Fin n → Fin m) :
      Derives Γ p → Derives (Formula.rename r '' Γ) (Formula.rename r p)

/-- Sentences are usable as open hypotheses with any finite supply of variables. -/
def Theory.at (T : Theory) (n : ℕ) : Set (Formula n) :=
  Formula.rename Fin.elim0 '' T

/-- Ordinary syntactic consistency: there is no finite natural-deduction proof
of falsity from the theory, with any finite supply of free variables. -/
def Consistent (T : Theory) : Prop := ∀ n, ¬ Derives (T.at n) .bot

end OAI.PartitionConsistency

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

namespace SimpleGraph

/-- The chromatic cardinal is the minimal number of colors need to color it. In contrast to
`chromaticNumber`, which assigns `⊤ : ℕ∞` to all non-finitely colorable graphs, this definition
returns a `Cardinal` and can therefore distinguish between different infinite chromatic numbers. -/
noncomputable def chromaticCardinal.{u} {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}

end SimpleGraph

open Cardinal

namespace Erdos1176

/--
Let $G$ be a graph with chromatic number $\aleph_1$. Is it true that there is a colouring of the
edges with $\aleph_1$ many colours such that, in any countable colouring of the vertices, there
exists a vertex colour containing all edge colours?

A problem of Erdős, Galvin, and Hajnal. The consistency of this was proved by Hajnal and Komjáth.
-/
def erdos_1176 : Prop :=
    ∀ {V : Type*} (G : SimpleGraph V), G.chromaticCardinal = aleph 1 →
      ∃ (EColor : Type) (_ : mk EColor = aleph 1) (c_edge : G.edgeSet → EColor),
        ∀ (VColor : Type) (_ : mk VColor ≤ aleph 0) (c_vert : V → VColor),
          ∃ (vc : VColor),
            ∀ (ec : EColor), ∃ (u v : V) (h : G.Adj u v),
              c_vert u = vc ∧ c_vert v = vc ∧ c_edge ⟨s(u, v), h⟩ = ec

end Erdos1176

namespace Erdos1176Registry
open OAI.PartitionConsistency Erdos1176.Sent Puente
universe u

/-- The first-order sentence, interpreted with actual membership in ZFSet,
is equivalent to the simultaneous edge-colouring question. -/
theorem faithful :
    Formula.Realize (fun x y : ZFSet.{u} => x ∈ y) Fin.elim0 Q ↔ Erdos1176.erdos_1176.{u} :=
  by sorry

/-- Assuming ZFC is consistent, each of the two opposite extensions
with GCH is consistent separately. -/
theorem both (h : Consistent ZFC) :
    Consistent (ZFC ∪ {GCH, Q}) ∧ Consistent (ZFC ∪ {GCH, Q.neg}) :=
  by sorry

/-- Neither ZFC nor ZFC with GCH derives either answer under this same hypothesis. -/
theorem independence (h : Consistent ZFC) :
    (¬ Derives ZFC Q) ∧ (¬ Derives ZFC Q.neg) ∧
    (¬ Derives (ZFC ∪ {GCH}) Q) ∧ (¬ Derives (ZFC ∪ {GCH}) Q.neg) :=
  by sorry

end Erdos1176Registry
