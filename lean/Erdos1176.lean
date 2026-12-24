module

public import Erdos1176.Proof.Main

@[expose] public section


/-!
# An explicit set forcing for Erdős problem 1176

The witness below is in Type 0. Its stages are an initial ordinal of
cardinality 2^(2^(2^ℵ₁)). No cardinal arithmetic hypothesis is used.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open Erdos1176.Sent Erdos1176.Flat Erdos1176.Force

namespace Erdos1176.Main

/-- A set forcing with a top element which forces ZFC and the negation of Q. -/
theorem small_forcing : ∃ (P : Type) (_ : PartialOrder P) (_ : OrderTop P),
    ∀ φ ∈ ZFC ∪ {Q.neg}, (sys P).Forces Fin.elim0 ⊤ φ := by
  obtain ⟨N, hN⟩ := exists_universal' (W := W)
  refine ⟨Poset N, inferInstance, inferInstance, ?_⟩
  rintro φ (h|h)
  · exact forces_ZFC ⊤ φ h
  · rw [Set.mem_singleton_iff.mp h]
    exact forces_not_Q hN ⊤

end Erdos1176.Main

#print axioms Erdos1176.Main.small_forcing
