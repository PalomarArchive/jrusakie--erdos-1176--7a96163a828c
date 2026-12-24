module

public import Puente.Godel

@[expose] public section


/- OpenAI Codex. Audit check. Only the negative branch is supplied
   by this file. The last theorem is a conditional interface test. -/
namespace Auditoria1176
open Puente Erdos1176.Sent OAI.PartitionConsistency OAI.PartitionConsistency.Formula

/-- Replace two new premises by their conjunction in the object calculus. -/
theorem pack {T : Theory} {A B φ : Sentence} (d : Derives (T ∪ {A, B}) φ) :
    Derives (T ∪ {A.conj B}) φ := by
  have hc : Derives (T ∪ {A.conj B}) (A.conj B) := .hyp (Or.inr rfl)
  have f : Derives (insert A (insert B T)) φ := by
    refine d.weaken ?_
    rintro p (hp | rfl | rfl)
    · exact Or.inr (Or.inr hp)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have g : Derives T (B.imp (A.imp φ)) := f.impI.impI
  exact ((g.weaken Set.subset_union_left).impE hc.conjR).impE hc.conjL

/-- This is the two-premise statement in the manuscript for arbitrary sentences. -/
theorem translate_separate {φ : Sentence} (d : Derives (ZFC ∪ {GCH, Q.neg}) φ) :
    Derives ZFC (itp (star (GCH.conj Q.neg) φ)) :=
  derives_translation (pack d)

/-- The positive input remains explicit. Do not cite this lemma as a proof of that input. -/
theorem both_if (pos : Consistent (SetLanguage.ZF ∪ {SetLanguage.AC}) →
    Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Puente.GCH, Erdos1176.Sent.Q}))
    (h : Consistent ZFC) :
    Consistent (ZFC ∪ {GCH, Q}) ∧ Consistent (ZFC ∪ {GCH, Q.neg}) ∧
    (¬ Derives (ZFC ∪ {GCH}) Q) ∧ (¬ Derives (ZFC ∪ {GCH}) Q.neg) := by
  have hp := pos h
  have hn := main_relative_consistency h
  refine ⟨hp, hn, ?_, ?_⟩
  · intro d
    have dn : Derives (ZFC ∪ {GCH, Q.neg}) Q.neg := .hyp (Or.inr (Or.inr rfl))
    apply hn 0
    rw [at_zero]
    refine dn.impE (d.weaken ?_)
    rintro p (hp' | rfl)
    · exact Or.inl hp'
    · exact Or.inr (Or.inl rfl)
  · intro d
    have dq : Derives (ZFC ∪ {GCH, Q}) Q := .hyp (Or.inr (Or.inr rfl))
    apply hp 0
    rw [at_zero]
    refine (d.weaken ?_).impE dq
    rintro p (hp' | rfl)
    · exact Or.inl hp'
    · exact Or.inr (Or.inl rfl)

#print axioms pack
#print axioms translate_separate
#print axioms both_if
end Auditoria1176
