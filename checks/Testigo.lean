import Puente.Godel

/- OpenAI Codex. Audit supplement adapted from Claude Opus 5.6's
   Puente.LecturaQ.not_Q_of and Puente.NoQ.not_Q_N. Exposes the intermediate
   assertions about one graph as a tuple, independently of refuting Q. -/
namespace Auditoria1176
open Puente OAI.PartitionConsistency OAI.PartitionConsistency.Formula
open OAI.PartitionConsistency.ForcingQuotient Erdos1176.Sent

def GraphFacts {N : Type} [SetModel N] (A Eg : N) : Prop :=
  let v : Fin 3 → N := ![omega N, A, Eg]
  Realize SetModel.E v (isOmegaOne 1 0) ∧
  Realize SetModel.E v (isGraph 1 2) ∧
  Realize SetModel.E v (colorable 1 1 2) ∧
  ¬ Realize SetModel.E v (colorable 1 0 2)

variable {N : Type} [SetModel N]

theorem graphFacts_of (A Eg : N) (htr : ∀ x y, x ε A → y ε x → y ε A)
    (hlin : ∀ x y, x ε A → y ε A → x = y ∨ x ε y ∨ y ε x) (htr' : ∀ x y z, z ε A → x ε y → y ε z → x ε z)
    (hctb : ∀ x, x ε A → Inj x (omega N))
    (hgr : ∀ p, p ε Eg → ∃ x, x ε A ∧ ∃ y, y ε A ∧ x ≠ y ∧ p = upair x y)
    (hnc : ∀ f, IsMap f A (omega N) → ∃ x, x ε A ∧ ∃ y, y ε A ∧ upair x y ε Eg ∧ ∃ z, pr x z ε f ∧ pr y z ε f)
    : GraphFacts A Eg := by
  have hne : ∀ x y, upair x y ε Eg → x ≠ y := by
    rintro x y h rfl
    obtain ⟨x', _, y', _, hxy, e⟩ := hgr _ h
    have h1 := (eq_upair_iff.1 e x').2 (Or.inl rfl)
    have h2 := (eq_upair_iff.1 e y').2 (Or.inr rfl)
    rw [mem_upair, or_self] at h1 h2
    exact hxy (h1.trans h2.symm)
  let v : Fin 3 → N := ![omega N, A, Eg]
  refine ⟨(rd_isOmegaOne v 1 0).2 ⟨?_, ?_, hctb⟩, (rd_isGraph v 1 2).2 hgr,
    (rd_colorable v 1 1 2).2 ?_, fun h => ?_⟩
  · refine ⟨(rd_transitiveSet _ _).2 htr, (rd_membershipLinear _ _).2 ⟨fun x _ => mem_irrefl x,
      fun x y z _ _ hz => htr' x y z hz, hlin⟩, (rd_membershipWellFounded _ _).2 fun s _ hs =>
        (foundation' hs).imp fun x hx => ⟨hx.1, fun y hy h => hx.2 y h hy⟩⟩
  · rintro ⟨f, hf, hinj⟩
    obtain ⟨x, hx, y, hy, hxy, z, h1, h2⟩ := hnc f hf
    exact hne x y hxy (hinj x y z hx hy h1 h2)
  · obtain ⟨F, hF⟩ := image_ex (M := N) (α := El A) (f := fun x => pr x.1 x.1) (by fun_prop)
    have hF' : ∀ x y, pr x y ε F ↔ x ε A ∧ x = y := fun x y => by
      rw [hF]
      constructor
      · rintro ⟨p, e, a, rfl⟩
        have := pr_inj.1 e
        exact ⟨this.1 ▸ a.2, this.1.trans this.2.symm⟩
      · rintro ⟨h, rfl⟩; exact ⟨_, rfl, ⟨x, h⟩, rfl⟩
    refine ⟨F, ⟨fun p hp => ?_, fun x hx => ⟨x, (hF' _ _).2 ⟨hx, rfl⟩, fun z hz => ((hF' _ _).1 hz).2.symm⟩,
      fun x y hx h => ((hF' _ _).1 h).2 ▸ hx⟩, ?_⟩
    · obtain ⟨_, rfl, a, rfl⟩ := (hF p).1 hp; exact ⟨a.1, a.1, a.2, rfl⟩
    · rintro x _ y _ h ⟨z, h1, h2⟩
      exact hne x y h (((hF' _ _).1 h1).2.trans ((hF' _ _).1 h2).2.symm)
  · obtain ⟨f, hf, h⟩ := (rd_colorable v 1 0 2).1 h
    obtain ⟨x, hx, y, hy, h1, h2⟩ := hnc f hf
    exact h x hx y hy h1 h2

section
variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
variable {W : Type} [Cod M W] [Small M W] [LinearOrder W] [hW : IWO M W]
variable {G : GenericFilter P} [hG : Fact (Gen M G)]
variable {ed : P → W → W → Prop}

theorem graph_in_extension [Countable M] (h : Core M W P ed) :
    GraphFacts (vl G (wN M P W)) (vl G (edN M ed)) := by
  refine graphFacts_of (N := Ext M G) (vl G (wN M P W)) (vl G (edN M ed)) ?_ ?_ ?_ ?_ ?_ (no_coloring h)
  · rintro x y hx hy
    obtain ⟨a, rfl⟩ := mem_wN.1 hx
    obtain ⟨b, _, rfl⟩ := mem_chk.1 hy
    exact mem_wN.2 ⟨b, rfl⟩
  · rintro x y hx hy
    obtain ⟨a, rfl⟩ := mem_wN.1 hx
    obtain ⟨b, rfl⟩ := mem_wN.1 hy
    rcases lt_trichotomy a b with h1 | rfl | h1
    · exact Or.inr (Or.inl (mem_chk.2 ⟨a, h1, rfl⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (mem_chk.2 ⟨b, h1, rfl⟩))
  · rintro x y z hz hx hy
    obtain ⟨a, rfl⟩ := mem_wN.1 hz
    obtain ⟨b, hb, rfl⟩ := mem_chk.1 hy
    obtain ⟨d, hd, rfl⟩ := mem_chk.1 hx
    exact mem_chk.2 ⟨d, hd.trans hb, rfl⟩
  · rintro x hx
    obtain ⟨a, rfl⟩ := mem_wN.1 hx
    exact chk_ctb (h.ctb a)
  · rintro p hp
    obtain ⟨u, v, q, _, h1, rfl⟩ := (mem_edN h.df).1 hp
    exact ⟨_, mem_wN.2 ⟨u, rfl⟩, _, mem_wN.2 ⟨v, rfl⟩, fun e => (h.lt h1).ne (vl_chk_inj e), rfl⟩

end
#print axioms graphFacts_of
#print axioms graph_in_extension
end Auditoria1176
