module

public import Erdos1176.Proof.NotQ
public import OAI.SetTheory.PartitionConsistency.Logic.Completeness

@[expose] public section


/-!
# Problem 1176 is not provable in ZFC

`Sent.Q` is the statement of Problem 1176 as a sentence of first-order set theory, `Sent.ZFC` is the usual axiom system.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames

namespace Erdos1176.Final
open Erdos1176.Sent Erdos1176.Flat Erdos1176.Force

/-- **ZFC together with the negation of the statement of Problem 1176 is consistent.** -/
theorem consistent_not_Q : Consistent (ZFC ∪ {Q.neg}) := by
  obtain ⟨N, hN⟩ := exists_universal' (W := W)
  refine (sys (Poset N)).consistent_of_forces ⊤ ?_
  rintro φ (h | h)
  · exact forces_ZFC ⊤ φ h
  · rw [Set.mem_singleton_iff.1 h]; exact forces_not_Q hN ⊤

/-- **The statement of Problem 1176 is not provable in ZFC.** -/
theorem not_provable_Q : ¬ Derives ZFC Q := by
  intro h
  refine consistent_not_Q 0 ?_
  have hid : ∀ T : Theory, T.at 0 = T := fun T => by
    have : (Fin.elim0 : Fin 0 → Fin 0) = id := funext fun i => i.elim0
    simp only [Theory.at, this]
    ext φ; simp [Formula.rename_id]
  rw [hid]
  exact .impE (.hyp (Or.inr rfl)) (.weaken Set.subset_union_left h)

end Erdos1176.Final

#print axioms Erdos1176.Final.consistent_not_Q
#print axioms Erdos1176.Final.not_provable_Q
