module
-- Modified for the Lean 4.36 module system. See NOTICE for upstream sources.

public import Mathlib

@[expose] public section


/-!
# Erdős Problem 1176: the statement

The definition `SimpleGraph.chromaticCardinal` and the statement `erdos_1176` are copied from
google-deepmind/formal-conjectures (Apache License 2.0), files
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean` and
`FormalConjectures/ErdosProblems/1176.lean`. The only change is that the statement is a
definition of a `Prop` with its proof obligation removed.

Universe levels: the vertex type `V` lives in an arbitrary universe, while `EColor` and `VColor`
live in `Type`.
-/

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

/-- The conclusion of `erdos_1176` for one graph. -/
def Conclusion {V : Type*} (G : SimpleGraph V) : Prop :=
      ∃ (EColor : Type) (_ : mk EColor = aleph 1) (c_edge : G.edgeSet → EColor),
        ∀ (VColor : Type) (_ : mk VColor ≤ aleph 0) (c_vert : V → VColor),
          ∃ (vc : VColor),
            ∀ (ec : EColor), ∃ (u v : V) (h : G.Adj u v),
              c_vert u = vc ∧ c_vert v = vc ∧ c_edge ⟨s(u, v), h⟩ = ec

/-- `Conclusion` is literally the conclusion of `erdos_1176`. -/
theorem erdos_1176_iff_conclusion.{u} :
    erdos_1176.{u} ↔ ∀ {V : Type u} (G : SimpleGraph V),
      G.chromaticCardinal = aleph 1 → Conclusion G :=
  Iff.rfl

end Erdos1176
