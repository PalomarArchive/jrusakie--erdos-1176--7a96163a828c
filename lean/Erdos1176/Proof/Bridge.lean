module

public import Erdos1176.Proof.Reading
public import Erdos1176.Basic

@[expose] public section


/-!
# The sentence `Q` says what `erdos_1176` says (module G, part 2)

`erdos_1176` is the statement of `google-deepmind/formal-conjectures`, copied in `Erdos1176/Statement.lean`.
-/

open OAI.PartitionConsistency Formula ZFUniverse Cardinal

namespace Erdos1176

universe u w

noncomputable section

/-- Converse of `exists_proper_of_chromaticCardinal_le`. -/
theorem chromaticCardinal_le_of_proper {V : Type u} {G : SimpleGraph V} {C : Type w} (l : V → C)
    (hl : ∀ u v, G.Adj u v → l u ≠ l v) : lift.{w} G.chromaticCardinal ≤ lift.{u} #C := by
  have h1 : G.chromaticCardinal ≤ #(Shrink.{u} (Set.range l)) :=
    csInf_le (OrderBot.bddBelow _) ⟨Shrink.{u} (Set.range l), rfl,
      ⟨SimpleGraph.Coloring.mk (fun v => equivShrink _ ⟨l v, v, rfl⟩) fun {a b} h he => hl a b h (congrArg Subtype.val ((equivShrink _).injective he))⟩⟩
  calc lift.{w} G.chromaticCardinal ≤ lift.{w} #(Shrink.{u} (Set.range l)) := lift_le.2 h1
    _ = lift.{u} #(Set.range l) := lift_mk_eq'.2 ⟨(equivShrink _).symm⟩
    _ ≤ lift.{u} #C := lift_le.2 (mk_set_le _)

open Sent

theorem zpair_comm (a b : ZFSet.{u}) : ({a, b} : ZFSet) = {b, a} := by
  ext x; simp [or_comm]

theorem zpair_cases {a b c d : ZFSet.{u}} (h : ({a, b} : ZFSet) = {c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h1 : a = c ∨ a = d := by rw [← ZFSet.mem_pair, ← h]; simp
  have h2 : b = c ∨ b = d := by rw [← ZFSet.mem_pair, ← h]; simp
  have h3 : c = a ∨ c = b := by rw [← ZFSet.mem_pair, h]; simp
  have h4 : d = a ∨ d = b := by rw [← ZFSet.mem_pair, h]; simp
  grind

theorem mk_om : #(om.{u}) = ℵ₀ := by
  rw [om, mk_toZFSet, Ordinal.card_omega0, lift_aleph0]

theorem mk_om1 : #(om1.{u}) = ℵ_ 1 := by
  rw [om1, mk_toZFSet, ← ord_aleph, card_ord, lift_aleph, Ordinal.lift_one]

/-- A set graph `(X, F)` that is a copy of the graph `G`. -/
structure Copy {V : Type u} (G : SimpleGraph V) (X F : ZFSet.{u}) where
  j : V ≃ X
  adj : ∀ s t, G.Adj s t ↔ ({(j s).1, (j t).1} : ZFSet) ∈ F
  edge : ∀ p ∈ F, ∃ s t, p = {(j s).1, (j t).1}

namespace Copy
variable {V : Type u} {G : SimpleGraph V} {X F : ZFSet.{u}} (e : Copy G X F)
include e

theorem col_iff (C : ZFSet.{u}) : Col X C F ↔ lift.{u + 1, u} G.chromaticCardinal ≤ lift.{u, u + 1} #C := by
  constructor
  · rintro ⟨g, hg⟩
    exact chromaticCardinal_le_of_proper (fun v => g (e.j v)) fun s t h => hg _ _ ((e.adj s t).1 h)
  · intro h
    obtain ⟨l, hl⟩ := exists_proper_of_chromaticCardinal_le h
    refine ⟨fun x => l (e.j.symm x), fun x y h => hl _ _ ((e.adj _ _).2 ?_)⟩
    simpa using h

theorem chromatic_iff : G.chromaticCardinal = ℵ_ 1 ↔ Col X om1 F ∧ ¬ Col X om F := by
  rw [e.col_iff, e.col_iff, mk_om, mk_om1]
  have h1 : lift.{u + 1, u} G.chromaticCardinal ≤ lift.{u, u + 1} (ℵ_ 1) ↔ G.chromaticCardinal ≤ ℵ_ 1 := by
    rw [show lift.{u, u + 1} (ℵ_ 1) = lift.{u + 1, u} (ℵ_ 1) by simp, lift_le]
  have h2 : lift.{u + 1, u} G.chromaticCardinal ≤ lift.{u, u + 1} ℵ₀ ↔ G.chromaticCardinal ≤ ℵ₀ := by
    rw [show lift.{u, u + 1} ℵ₀ = lift.{u + 1, u} ℵ₀ by simp, lift_le]
  rw [h1, h2, not_le, ← succ_aleph0, ← Order.succ_le_iff, le_antisymm_iff]

/-- The member of `F` given by an edge. -/
def ed (s t : V) (h : G.Adj s t) : F := ⟨{(e.j s).1, (e.j t).1}, (e.adj s t).1 h⟩

theorem ed_unique {s t s' t' : V} (h : ({(e.j s).1, (e.j t).1} : ZFSet) = {(e.j s').1, (e.j t').1}) : s(s, t) = s(s', t') := by
  have hinj : ∀ {a b : V}, (e.j a).1 = (e.j b).1 → a = b := fun h => e.j.injective (Subtype.ext h)
  rw [Sym2.eq_iff]
  exact (zpair_cases h).imp (fun h => ⟨hinj h.1, hinj h.2⟩) (fun h => ⟨hinj h.1, hinj h.2⟩)

theorem conclusion_iff : Conclusion G ↔ GoodZ X F := by
  have hK : ∀ (K : Type), #K = ℵ_ 1 → Nonempty (K ≃ om1.{u}) := fun K hK =>
    lift_mk_eq'.1 (by rw [hK, mk_om1]; simp)
  obtain ⟨ν⟩ : Nonempty (ℕ ≃ om.{u}) := lift_mk_eq'.1 (by rw [mk_om]; simp)
  rw [conclusion_iff_exists_good]
  constructor
  · rintro ⟨K, hK', c, hc⟩
    obtain ⟨κ⟩ := hK K hK'
    -- the edge of `G` given by a member of `F`
    have hF : ∀ z : F, ∃ q : G.edgeSet, ∃ s t, q.1 = s(s, t) ∧ z.1 = {(e.j s).1, (e.j t).1} := by
      intro z
      obtain ⟨s, t, hz⟩ := e.edge z.1 z.2
      exact ⟨⟨s(s, t), (e.adj s t).2 (hz ▸ z.2)⟩, s, t, rfl, hz⟩
    choose q hq using hF
    refine ⟨fun z => κ (c (q z)), fun f => ?_⟩
    obtain ⟨n, hn⟩ := hc fun v => ν.symm (f (e.j v))
    refine ⟨ν n, fun a => ?_⟩
    obtain ⟨s, t, h, hs, ht, hst⟩ := hn (κ.symm a)
    refine ⟨e.j s, e.j t, e.ed s t h, rfl, by rw [← hs]; simp, by rw [← ht]; simp, ?_⟩
    obtain ⟨s', t', h1, h2⟩ := hq (e.ed s t h)
    have h3 : q (e.ed s t h) = ⟨s(s, t), h⟩ := Subtype.ext (h1.trans (e.ed_unique h2).symm)
    simp only [h3, hst, Equiv.apply_symm_apply]
  · rintro ⟨c, hc⟩
    obtain ⟨κ⟩ := hK (ℵ_ 1).out (mk_out _)
    have hF : ∀ q : G.edgeSet, ∃ z : F, ∃ s t, q.1 = s(s, t) ∧ z.1 = {(e.j s).1, (e.j t).1} := by
      rintro ⟨q, hq⟩
      induction q with | _ s t => exact ⟨e.ed s t hq, s, t, rfl, rfl⟩
    choose z hz using hF
    refine ⟨(ℵ_ 1).out, mk_out _, fun q => κ.symm (c (z q)), fun f => ?_⟩
    obtain ⟨n, hn⟩ := hc fun x => ν (f (e.j.symm x))
    refine ⟨ν.symm n, fun k => ?_⟩
    obtain ⟨x, y, w, hw, hx, hy, hc'⟩ := hn (κ k)
    have hadj : G.Adj (e.j.symm x) (e.j.symm y) := (e.adj _ _).2 (by simp [← hw])
    refine ⟨e.j.symm x, e.j.symm y, hadj, by simp [← hx], by simp [← hy], ?_⟩
    obtain ⟨s, t, h1, h2⟩ := hz ⟨s(e.j.symm x, e.j.symm y), hadj⟩
    have h3 : z ⟨s(e.j.symm x, e.j.symm y), hadj⟩ = w := by
      refine Subtype.ext (h2.trans ?_)
      rw [hw]
      have h1 : s(e.j.symm x, e.j.symm y) = s(s, t) := h1
      rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simpa using zpair_comm _ _
    simp only [h3, hc', Equiv.symm_apply_apply]

end Copy

/-- Every graph has a copy that is a set. -/
theorem exists_copy {V : Type u} (G : SimpleGraph V) : ∃ X F : ZFSet.{u}, (∀ p ∈ F, ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ p = {x, y}) ∧
    Nonempty (Copy G X F) := by
  let r : V → ZFSet.{u} := fun v => (Ordinal.typein (WellOrderingRel (α := V)) v).toZFSet
  have hr : Function.Injective r := Ordinal.toZFSet_injective.comp (Ordinal.typein_injective _)
  let X := ZFSet.range r
  let F := ZFSet.range fun q : {q : V × V // G.Adj q.1 q.2} => ({r q.1.1, r q.1.2} : ZFSet)
  let j : V ≃ X := Equiv.ofBijective (fun v => ⟨r v, ZFSet.mem_range_self v⟩)
    ⟨fun a b h => hr (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨v, rfl⟩ := ZFSet.mem_range.mp hx
      exact ⟨v, rfl⟩⟩
  have hpair : ∀ {a b c d : V}, ({r a, r b} : ZFSet) = {r c, r d} → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := fun h =>
    (zpair_cases h).imp (fun h => ⟨hr h.1, hr h.2⟩) (fun h => ⟨hr h.1, hr h.2⟩)
  refine ⟨X, F, ?_, ⟨⟨j, fun s t => ⟨fun h => ZFSet.mem_range.mpr ⟨⟨(s, t), h⟩, rfl⟩, fun h => ?_⟩, ?_⟩⟩⟩
  · intro p hp
    obtain ⟨⟨⟨s, t⟩, h⟩, rfl⟩ := ZFSet.mem_range.mp hp
    exact ⟨r s, ZFSet.mem_range_self s, r t, ZFSet.mem_range_self t, fun he => h.ne (hr he), rfl⟩
  · obtain ⟨⟨⟨s', t'⟩, h'⟩, he⟩ := ZFSet.mem_range.mp h
    rcases hpair he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h', h'.symm]
  · intro p hp
    obtain ⟨⟨⟨s, t⟩, h⟩, rfl⟩ := ZFSet.mem_range.mp hp
    exact ⟨s, t, rfl⟩

/-- Every set graph is a copy of a graph. -/
theorem exists_graph (X F : ZFSet.{u}) (hF : ∀ p ∈ F, ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ p = {x, y}) :
    ∃ (V : Type u) (G : SimpleGraph V), Nonempty (Copy G X F) := by
  let j : Shrink.{u} X ≃ X := (equivShrink X).symm
  refine ⟨Shrink.{u} X, ⟨fun s t => ({(j s).1, (j t).1} : ZFSet) ∈ F, ⟨fun s t h => ?_⟩, ⟨fun s h => ?_⟩⟩, ⟨⟨j, fun s t => Iff.rfl, ?_⟩⟩⟩
  · rwa [zpair_comm]
  · obtain ⟨x, -, y, -, hne, he⟩ := hF _ h
    have hx : x = (j s).1 := by
      have : x ∈ ({(j s).1, (j s).1} : ZFSet) := by rw [he]; simp
      simpa using this
    have hy : y = (j s).1 := by
      have : y ∈ ({(j s).1, (j s).1} : ZFSet) := by rw [he]; simp
      simpa using this
    exact hne (hx.trans hy.symm)
  · intro p hp
    obtain ⟨x, hx, y, hy, -, rfl⟩ := hF p hp
    exact ⟨j.symm ⟨x, hx⟩, j.symm ⟨y, hy⟩, by simp⟩

/-- **Faithfulness.** The first-order sentence `Q`, read in the universe of sets, is the statement `erdos_1176` of
`google-deepmind/formal-conjectures`. -/
theorem realize_Q_iff_erdos_1176 : Realize E.{u} Fin.elim0 Q ↔ erdos_1176.{u} := by
  rw [realize_Q, erdos_1176_iff_conclusion]
  constructor
  · intro h V G hG
    obtain ⟨X, F, hF, ⟨e⟩⟩ := exists_copy G
    obtain ⟨h1, h2⟩ := e.chromatic_iff.1 hG
    exact e.conclusion_iff.2 (h X F hF h1 h2)
  · intro h X F hF h1 h2
    obtain ⟨V, G, ⟨e⟩⟩ := exists_graph X F hF
    exact e.conclusion_iff.1 (h G (e.chromatic_iff.2 ⟨h1, h2⟩))

end

end Erdos1176

#print axioms Erdos1176.realize_Q_iff_erdos_1176
