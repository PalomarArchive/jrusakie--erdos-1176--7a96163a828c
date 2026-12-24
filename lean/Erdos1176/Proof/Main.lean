module

public import Erdos1176.Proof.Final
public import Erdos1176.Proof.Bridge

@[expose] public section


/-!
# Problem 1176 is not provable in ZFC: summary

What has to be read to trust the result: the definitions `Formula`, `Realize`, `Derives` (`OAI/.../Logic/Proofs.lean`),
`SetLanguage.ZF`, `SetLanguage.AC` and the formulas for pairs and functions (`OAI/.../Logic/SetLanguage.lean`), and the sentence `Q`
(`Sentence.lean`). The second theorem is a check of `Q`: in Lean's universe of sets it is equivalent to the statement `erdos_1176` of
`google-deepmind/formal-conjectures` (`Erdos1176/Statement.lean`). The proof goes through `realize_Q` (`Reading.lean`), which reads `Q` clause by clause.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.Formula

namespace Erdos1176.Main
open Erdos1176.Sent

universe u

/-- 1. No first-order proof from the axioms of ZFC has the conclusion `Q`. -/
theorem not_provable : ¬ Derives (SetLanguage.ZF ∪ {SetLanguage.AC}) Q := Final.not_provable_Q

/-- 2. `Q` is Problem 1176: read in Lean's universe of sets, `Q` is the statement of `google-deepmind/formal-conjectures`. -/
theorem faithful : Realize ZFUniverse.E.{u} Fin.elim0 Q ↔ erdos_1176.{u} := realize_Q_iff_erdos_1176

/-- 3. The same without a proof calculus: there is a countable structure in which all axioms of ZFC hold and `Q` fails. -/
theorem exists_model : ∃ (M : Type) (_ : Nonempty M) (_ : Countable M) (E : M → M → Prop),
    (∀ φ ∈ SetLanguage.ZF ∪ {SetLanguage.AC}, Realize E Fin.elim0 φ) ∧ ¬ Realize E Fin.elim0 Q := by
  obtain ⟨M, hne, hM, E, hE⟩ := (Completeness.consistent_iff_has_countable_model _).mp Final.consistent_not_Q
  exact ⟨M, hne, hM, E, fun φ hφ => hE φ (Or.inl hφ), hE Q.neg (Or.inr rfl)⟩

end Erdos1176.Main

#print axioms Erdos1176.Main.not_provable
#print axioms Erdos1176.Main.faithful
#print axioms Erdos1176.Main.exists_model
