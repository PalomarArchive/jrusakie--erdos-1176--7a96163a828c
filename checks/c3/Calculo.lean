import Conjunta
import Semantica
/- C3 #1176. Adecuación del cálculo y límites de los controles. -/

namespace C3
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula Erdos1176.Sent
universe u
/-! ### El cálculo: basta creer la satisfacción de Tarski -/

/-- Consistencia sintáctica es tener un modelo no vacío, para cualquier teoría. -/
theorem consistente_iff (T : Theory) : Consistent T ↔
    ∃ (M : Type) (_ : Nonempty M) (_ : Countable M) (E : M → M → Prop), Models E T :=
  ⟨fun h => by
    obtain ⟨M, i, c, E, hE⟩ := Completeness.exists_countable_model h
    exact ⟨M, i, c, E, hE⟩, fun ⟨_, _, _, E, h⟩ => consistent_of_model E h⟩

/-- Derivar cerradamente desde una extensión de ZFC es ser verdad en todos los modelos no vacíos. -/
theorem deriva_iff {T : Theory} (hT : Erdos1176.Sent.ZFC ⊆ T) (φ : Sentence) : Derives T φ ↔
    ∀ (M : Type) [Nonempty M] (E : M → M → Prop), Models E T → Realize E Fin.elim0 φ :=
  ⟨fun d _ _ E h => d.sound E _ h, fun h => Puente.derives_of_models (hT Puente.emptySet_mem) fun M _ _ E => h M E⟩

/-! ### Límites -/

/-- A aridad cero el cálculo es lógica libre: no prueba que haya algún objeto. -/
theorem libre : ¬ Derives (∅ : Theory) (.ex (.equal 0 0)) := fun d => by
  obtain ⟨x, _⟩ := d.sound (M := PEmpty.{1}) (fun _ _ => False) Fin.elim0 (by simp)
  exact x.elim
/-- Sin axioma de existencia, «consistente» y «sin derivación cerrada de absurdo» difieren. Con ZFC no. -/
theorem separa : ¬ Derives ({.all .bot} : Theory) .bot ∧ ¬ Consistent ({.all .bot} : Theory) := by
  refine ⟨fun d => d.sound (M := PEmpty.{1}) (fun _ _ => False) Fin.elim0 ?_, fun h => ?_⟩
  · rintro _ rfl x; exact x.elim
  · obtain ⟨M, ⟨x⟩, _, E, hE⟩ := (consistente_iff _).1 h
    exact hE _ rfl x
/-- La equivalencia con Formal Conjectures en ZFSet no fija la sentencia: tampoco distingue `Q` de `Q ∧ X` si `X` es
    verdad en ZFSet, aunque ZFC no la pruebe. Por eso hacen falta `Q_lit` y `GCH_lit`, que valen en toda estructura. -/
theorem ciego (X : Sentence) (h : Realize ZFUniverse.E.{u} Fin.elim0 X) :
    Realize ZFUniverse.E.{u} Fin.elim0 (Q.conj X) ↔ Erdos1176.erdos_1176.{u} :=
  ⟨fun k => Erdos1176.realize_Q_iff_erdos_1176.1 k.1, fun k => ⟨Erdos1176.realize_Q_iff_erdos_1176.2 k, h⟩⟩

#print axioms consistente_iff
#print axioms deriva_iff
#print axioms libre
#print axioms separa
#print axioms ciego
end C3
