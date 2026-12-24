module

public import Interfaz
public import Positiva.Final

@[expose] public section


/- Audit by OpenAI Codex. The common theory and both signs are
   specified here independently of the bundled theorem in Positiva.Final. -/
namespace Auditoria1176
open OAI.PartitionConsistency Erdos1176.Sent Puente

theorem same_sentences :
    Consistent (SetLanguage.ZF ∪ {SetLanguage.AC}) →
    Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Puente.GCH, Erdos1176.Sent.Q}) ∧
    Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Puente.GCH, Erdos1176.Sent.Q.neg}) :=
  Positiva.both_relative_consistencies

/-- Eliminate the positive premise of the previously specified interface. -/
theorem integrated (h : Consistent ZFC) :
    Consistent (ZFC ∪ {GCH, Q}) ∧ Consistent (ZFC ∪ {GCH, Q.neg}) ∧
    (¬ Derives (ZFC ∪ {GCH}) Q) ∧ (¬ Derives (ZFC ∪ {GCH}) Q.neg) :=
  both_if Positiva.positive_relative_consistency h

/-- Both consistency implications for closed derivations. Use only the
    two translations and the two refutations at the last logical step. -/
theorem by_translations (h : ¬ Derives ZFC .bot) :
    (¬ Derives (ZFC ∪ {GCH, Q}) .bot) ∧ (¬ Derives (ZFC ∪ {GCH, Q.neg}) .bot) := by
  constructor
  · intro d
    exact h (Positiva.refutes_translation_Q.impE (Positiva.derives_translation_Q (pack d)))
  · intro d
    exact h (refutes_translation.impE (translate_separate d))

theorem independence_base (h : Consistent ZFC) :
    (¬ Derives ZFC Q) ∧ (¬ Derives ZFC Q.neg) := by
  have hi := (integrated h).2.2
  exact ⟨fun d => hi.1 (d.weaken Set.subset_union_left),
         fun d => hi.2 (d.weaken Set.subset_union_left)⟩

#print axioms same_sentences
#print axioms integrated
#print axioms by_translations
#print axioms independence_base
end Auditoria1176
