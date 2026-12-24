import Puente.Lectura

/- Independent interface for the axiom inventory and the meaning of the two
   unbounded schemes. OpenAI Codex. No hypothesis that E models set theory. -/
namespace Auditoria1176
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula
open OAI.PartitionConsistency.SetLanguage Erdos1176.Sent

def listZFC (p : Sentence) : Prop :=
  p = extensionality ∨ p = emptySet ∨ p = pairing ∨ p = SetLanguage.union ∨
  p = powerSet ∨ p = infinity ∨ p = foundation ∨ p = AC ∨
  (∃ (n : ℕ) (f : Formula (n+1)), p = separation f) ∨
  (∃ (n : ℕ) (f : Formula (n+2)), p = replacement f)

theorem inventory (p : Sentence) : p ∈ ZFC ↔ listZFC p := by
  constructor
  · rintro (hz | rfl)
    · change IsZFAxiom p at hz
      cases hz <;> unfold listZFC <;> solve_by_elim (maxDepth := 15) [Or.inl, Or.inr, Exists.intro, rfl]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨_,f,rfl⟩ | ⟨_,f,rfl⟩)
    · exact Or.inl .extensionality
    · exact Or.inl .emptySet
    · exact Or.inl .pairing
    · exact Or.inl .union
    · exact Or.inl .powerSet
    · exact Or.inl .infinity
    · exact Or.inl .foundation
    · exact Or.inr rfl
    · exact Or.inl (.separation f)
    · exact Or.inl (.replacement f)

variable {M : Type*} (E : M → M → Prop) {n : ℕ}
theorem separation_check (f : Formula (n+1)) :
    Realize E Fin.elim0 (separation f) ↔
      ∀ v : Fin n → M, ∀ A, ∃ B, ∀ x, E x B ↔ E x A ∧ Realize E (Fin.snoc v x) f :=
  realize_separation E f

theorem replacement_check (f : Formula (n+2)) :
    Realize E Fin.elim0 (replacement f) ↔
      ∀ v : Fin n → M, ∀ A,
        (∀ x, E x A → ∃! y, Realize E (Fin.snoc (Fin.snoc v x) y) f) →
        ∃ B, ∀ y, E y B ↔ ∃ x, E x A ∧ Realize E (Fin.snoc (Fin.snoc v x) y) f :=
  realize_replacement E f

#print axioms inventory
#print axioms separation_check
#print axioms replacement_check
end Auditoria1176
