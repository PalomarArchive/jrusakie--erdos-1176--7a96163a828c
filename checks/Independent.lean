import Erdos1176
-- Adapted from Formal Conjectures, Apache 2.0. See NOTICE.
open Cardinal OAI.PartitionConsistency OAI.PartitionConsistency.Formula
namespace Audit1176
noncomputable def fcCard.{u} {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}
def fc : Prop :=
    ∀ {V : Type*} (G : SimpleGraph V), fcCard G = aleph 1 →
      ∃ (EColor : Type) (_ : mk EColor = aleph 1) (c_edge : G.edgeSet → EColor),
        ∀ (VColor : Type) (_ : mk VColor ≤ aleph 0) (c_vert : V → VColor),
          ∃ (vc : VColor),
            ∀ (ec : EColor), ∃ (u v : V) (h : G.Adj u v),
              c_vert u = vc ∧ c_vert v = vc ∧ c_edge ⟨s(u, v), h⟩ = ec
theorem independent.{u} :
    Realize ZFUniverse.E.{u} Fin.elim0 Erdos1176.Sent.Q ↔ fc.{u} :=
  Erdos1176.Main.faithful.trans Iff.rfl
#print axioms independent
end Audit1176
