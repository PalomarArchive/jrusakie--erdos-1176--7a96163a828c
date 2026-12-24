import Especificacion
import Calculo
/- C3 #1176. El resultado conjunto, sin el cálculo ni las sentencias del kit en el enunciado. -/

namespace C3
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula Erdos1176.Sent
universe u
/-- Las dos ramas, sin mencionar el cálculo ni las sentencias del kit. -/
theorem semantica_final :
    (∃ (M : Type) (_ : Nonempty M) (E : M → M → Prop), MiZFC E) →
    (∃ (N : Type) (_ : Nonempty N) (F : N → N → Prop), MiZFC F ∧ MiGCH F ∧ MiQ F) ∧
    (∃ (N : Type) (_ : Nonempty N) (F : N → N → Prop), MiZFC F ∧ MiGCH F ∧ ¬ MiQ F) := by
  rintro ⟨M, _, E, h⟩
  have hc : Consistent Erdos1176.Sent.ZFC := consistent_of_model E ((ZFC_lit E).2 h)
  obtain ⟨h1, h2⟩ := Auditoria1176.same_sentences hc
  obtain ⟨N, i, _, F, hF⟩ := (consistente_iff _).1 h1
  obtain ⟨N', i', _, F', hF'⟩ := (consistente_iff _).1 h2
  exact ⟨⟨N, i, F, (ZFC_lit F).1 fun φ k => hF φ (Or.inl k), GCH_lit F ▸ hF _ (Or.inr (Or.inl rfl)), Q_lit F ▸ hF _ (Or.inr (Or.inr rfl))⟩,
    ⟨N', i', F', (ZFC_lit F').1 fun φ k => hF' φ (Or.inl k), GCH_lit F' ▸ hF' _ (Or.inr (Or.inl rfl)), noQ_lit F' ▸ hF' _ (Or.inr (Or.inr rfl))⟩⟩

#print axioms semantica_final
end C3
