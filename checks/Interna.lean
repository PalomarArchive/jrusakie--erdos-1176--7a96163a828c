import Puente.Godel

/- Audit #1176, OpenAI Codex. These checks do not import the
   unconditional exists_model or not_provable from the public solution. -/
namespace Auditoria1176
open Puente Erdos1176.Sent OAI.PartitionConsistency OAI.PartitionConsistency.Formula

section
variable {M : Type} [SetModel M]
attribute [local instance] Hart.cT Hart.sT Hart.lT Hart.iT

/-- Viewed in an arbitrary membership model, the internal power set
is the least strictly larger cardinal, in the order by internal injections.
No comparison of the external cardinalities of the represented sets is used. -/
theorem gch_successor : Realize (SetModel.E (M := M)) Fin.elim0 GCH ↔
    ∀ (X : Type) [Cod M X] [Small M X], Emb M (Om M) X →
      Emb M X (Fn M X Prop) ∧ ¬ Emb M (Fn M X Prop) X ∧
      ∀ (Y : Type) [Cod M Y] [Small M Y], Emb M X Y → ¬ Emb M Y X →
        Emb M (Fn M X Prop) Y := by
  rw [gch_iff]
  constructor
  · intro h X _ _ inf
    obtain ⟨H⟩ := exists_hart (Sq.of_inf inf)
    refine ⟨(H.le (inf.choose Om.zero)).trans H.emb,
      fun i => H.not_le (H.emb.trans i), ?_⟩
    intro Y _ _ xy nyx
    rcases cmp (IWO.wo (M := M) (α := H.T)) (xy.choose (inf.choose Om.zero)) with hT | ⟨a,g,hg,hi,ha⟩
    · exact (H.pow_le h inf).trans hT
    · exact (nyx (H.of_seg (a := a) hg hi (fun y => (ha y).le))).elim
  · intro h X Y _ _ _ _ inf xy _
    by_cases yx : Emb M Y X
    · exact Or.inl yx
    · exact Or.inr ((h X inf).2.2 Y xy yx)
end

/-- Replay the contradiction argument specifically through the two
public translation interfaces. Convert two premises to their conjunction
by natural deduction rather than by another appeal to completeness. -/
theorem via_translation :
    (¬ Derives ZFC .bot) → ¬ Derives (ZFC ∪ {GCH, Q.neg}) .bot := by
  intro hc h
  let B := ZFC ∪ {GCH.conj Q.neg}
  have pair : Derives B (GCH.conj Q.neg) := .hyp (Or.inr rfl)
  have d : Derives (insert GCH (insert Q.neg ZFC)) .bot := by
    refine h.weaken ?_
    rintro p (hp | rfl | rfl)
    · exact Or.inr (Or.inr hp)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have curried : Derives ZFC (Q.neg.imp (GCH.imp .bot)) := d.impI.impI
  have contra : Derives B .bot :=
    ((curried.weaken Set.subset_union_left).impE pair.conjR).impE pair.conjL
  exact hc (refutes_translation.impE (derives_translation contra))

/-- The non-provability direction even with GCH in the ground theory. -/
theorem with_GCH (h : Consistent ZFC) : ¬ Derives (ZFC ∪ {GCH}) Q := by
  intro d
  apply via_translation (fun bad => h 0 (by rw [at_zero]; exact bad))
  have dn : Derives (ZFC ∪ {GCH, Q.neg}) Q.neg := .hyp (Or.inr (Or.inr rfl))
  refine dn.impE (d.weaken ?_)
  rintro p (hp | rfl)
  · exact Or.inl hp
  · exact Or.inr (Or.inl rfl)

#print axioms gch_successor
#print axioms via_translation
#print axioms with_GCH
end Auditoria1176
