module

public import Conjunta
public import Erdos1176.Proof.Bridge

public section

namespace Erdos1176Registry
open OAI.PartitionConsistency Erdos1176.Sent Puente
universe u

/-- The first-order sentence, interpreted with actual membership in ZFSet,
is equivalent to the simultaneous edge-colouring question. -/
theorem faithful :
    Formula.Realize (fun x y : ZFSet.{u} => x ∈ y) Fin.elim0 Q ↔ Erdos1176.erdos_1176.{u} :=
  Erdos1176.realize_Q_iff_erdos_1176

/-- Assuming ZFC is consistent, each of the two opposite extensions
with GCH is consistent separately. -/
theorem both (h : Consistent ZFC) :
    Consistent (ZFC ∪ {GCH, Q}) ∧ Consistent (ZFC ∪ {GCH, Q.neg}) :=
  Auditoria1176.same_sentences h

/-- Neither ZFC nor ZFC with GCH derives either answer under this same hypothesis. -/
theorem independence (h : Consistent ZFC) :
    (¬ Derives ZFC Q) ∧ (¬ Derives ZFC Q.neg) ∧
    (¬ Derives (ZFC ∪ {GCH}) Q) ∧ (¬ Derives (ZFC ∪ {GCH}) Q.neg) :=
  ⟨(Auditoria1176.independence_base h).1, (Auditoria1176.independence_base h).2,
    (Auditoria1176.integrated h).2.2⟩

end Erdos1176Registry
