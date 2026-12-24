import Puente.Godel
open OAI.PartitionConsistency Erdos1176.Sent
example : Consistent (SetLanguage.ZF ∪ {SetLanguage.AC}) →
    Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Puente.GCH, Q.neg}) :=
  Puente.main_relative_consistency
#print axioms Puente.main_relative_consistency
#print axioms Puente.derives_translation
#print axioms Puente.refutes_translation
