module

public import Puente.NoQ

@[expose] public section


/-!
# The relative consistency reduced to a combinatorial statement inside one model

Audit development (Claude Opus 5.6). `CoreIn M` packs the types and the relation of `Core`. If every model of
ZFC has a core, then ZFC derives that some preordered set forces the negation of Problem 1176.
-/

namespace Puente
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula OAI.PartitionConsistency.ForcingQuotient
open Erdos1176.Sent

/-- A core in the model `M`. -/
structure CoreIn (M : Type) [SetModel M] where
  /-- the vertices -/
  W : Type
  /-- the conditions -/
  P : Type
  [cW : Cod M W]
  [sW : Small M W]
  [lW : LinearOrder W]
  [iW : IWO M W]
  [cP : Cod M P]
  [sP : Small M P]
  [oP : Preorder P]
  [dP : DfOrder M P]
  /-- the edges -/
  ed : P → W → W → Prop
  core : Core M W P ed

section
variable {M : Type} [SetModel M] {W P P' : Type} [Cod M W] [Small M W] [LinearOrder W] [IWO M W]
    [Cod M P] [Small M P] [Preorder P] [DfOrder M P] [Cod M P'] [Small M P'] [Preorder P'] [DfOrder M P']

/-- A core can be moved along an isomorphism of the model. -/
theorem Core.transport {ed : P → W → W → Prop} (h : Core M W P ed) {i : P → P'} {j : P' → P} (hi : Df M i) (hj : Df M j)
    (hij : ∀ x, i (j x) = x) (hji : ∀ p, j (i p) = p) (hle : ∀ p q, i p ≤ i q ↔ p ≤ q) :
    Core M W P' (fun x => ed (j x)) := by
  have hle' : ∀ {x y : P'}, x ≤ y ↔ j x ≤ j y := fun {x y} => by rw [← hle, hij, hij]
  have hle1 : ∀ {x : P'} {p : P}, i p ≤ x ↔ p ≤ j x := fun {x p} => by rw [← hle, hij]
  have hed := h.df
  refine ⟨h.ne.map i, h.ctb, h.two, ?_, h.lt, fun hq => h.mono (hle'.1 hq), ?_, ?_⟩
  · exact hed.comp (f := fun z : P' × W × W => (j z.1, z.2.1, z.2.2)) (by fun_prop)
  · intro F hF hm p hp
    obtain ⟨q, hq, u, v, n, h1, h2, h3⟩ := h.mono_edge (fun p => F (i p))
      (hF.comp (f := fun z : P × W × Om M => (i z.1, z.2.1, z.2.2)) (by fun_prop)) (fun hq => hm ((hle _ _).2 hq)) (j p)
      fun q hq v => by
        obtain ⟨r, hr, n, hn⟩ := hp (i q) (hle1.2 hq) v
        exact ⟨j r, by rwa [← hle, hij], n, by rwa [hij]⟩
    exact ⟨i q, hle1.2 hq, u, v, n, by rwa [hji], h2, h3⟩
  · intro Z hZ hm
    obtain ⟨col, bit, h1, h2, h3, h4, h5⟩ := h.column (fun p => Z (i p))
      (hZ.comp (f := fun z : P × W × W => (i z.1, z.2.1, z.2.2)) (by fun_prop)) (fun hq => hm ((hle _ _).2 hq))
    refine ⟨fun x => col (j x), bit, h1.comp (f := fun z : P' × W × Om M => (j z.1, z.2.1, z.2.2)) (by fun_prop),
      fun hq => h2 (hle'.1 hq), h3, fun x v => ?_, fun {x u v n} hx hu hv => ?_⟩
    · obtain ⟨q, hq, n, hn⟩ := h4 (j x) v
      exact ⟨i q, hle1.2 hq, n, by change col (j (i q)) v n; rwa [hji]⟩
    · obtain ⟨h6, h7⟩ := h5 hx hu hv
      refine ⟨fun hb y hy => ?_, fun hb y hy hz => h7 hb (j y) (hle'.1 hy) (by rwa [hij])⟩
      obtain ⟨r, hr, h8⟩ := h6 hb (j y) (hle'.1 hy)
      exact ⟨i r, hle1.2 hr, h8⟩

end

/-- A forcing notion of the model is isomorphic, in the model, to a preordered set. -/
theorem exists_copy {M : Type} [SetModel M] (P : Type) [Cod M P] [Small M P] [Preorder P] [DfOrder M P] (hne : Nonempty P) :
    ∃ (P₀ R : M) (h : IsOrd P₀ R) (i : P → El P₀) (j : El P₀ → P), Df M i ∧ Df M j ∧ (∀ x, i (j x) = x) ∧
      (∀ p, j (i p) = p) ∧ ∀ p q, (ordOf h).le (i p) (i q) ↔ p ≤ q := by
  have h1 : Df M (fun z : P × P => z.1 ≤ z.2) := DfOrder.le'
  have hR : ∀ p q : P, pr (cd p : M) (cd q) ε compr (fun z : P × P => z.1 ≤ z.2) ↔ p ≤ q := fun p q =>
    cd_mem_compr h1 (a := (p, q))
  have ho : IsOrd (all M P) (compr (fun z : P × P => z.1 ≤ z.2)) := by
    refine ⟨hne.elim fun p => ⟨cd p, mem_all p⟩, fun x hx => ?_, fun x hx y hy z hz h2 h3 => ?_⟩
    · obtain ⟨p, rfl⟩ := of_mem_all hx
      exact (hR p p).2 le_rfl
    · obtain ⟨p, rfl⟩ := of_mem_all hx
      obtain ⟨q, rfl⟩ := of_mem_all hy
      obtain ⟨r, rfl⟩ := of_mem_all hz
      exact (hR p r).2 (((hR p q).1 h2).trans ((hR q r).1 h3))
  let i : P → El (all M P) := fun p => ⟨cd p, mem_all p⟩
  have hi : Df M i := by simp only [i]; fun_prop
  choose j hj using fun x : El (all M P) => of_mem_all x.2
  have hij : ∀ x, i (j x) = x := fun x => Subtype.ext (hj x).symm
  have hii : Function.Injective i := fun p q e => cd_inj.1 (congrArg Subtype.val e)
  have hjd : Df M j := Df.of_unique (p := fun x p => x = i p) (by fun_prop) fun x p =>
    ⟨fun e => hii (by rw [hij, ← e]), fun e => by rw [e, hij]⟩
  exact ⟨_, _, ho, i, j, hi, hjd, hij, fun p => hii (hij _), fun p q => hR p q⟩

/-- A core of `M` gives, in the sense of `M`, a preordered set of `M` that forces the negation of Problem 1176. -/
theorem forced_of_core {M : Type} [SetModel M] [Countable M] (H : CoreIn M) :
    ∃ (P₀ R : M) (h : IsOrd P₀ R), Forced h Q.neg := by
  obtain ⟨W, P, ed, h⟩ := H
  obtain ⟨P₀, R, ho, i, j, hi, hj, hij, hji, hle⟩ := exists_copy (M := M) P h.ne
  let _ := ordOf ho
  have := dfOrder_ordOf ho
  exact ⟨P₀, R, ho, fun p => forces_not_Q (h.transport hi hj hij hji hle) p⟩

/-- **Reduction to the combinatorial core.** -/
theorem derives_forceable (H : ∀ (M : Type) [SetModel M], Nonempty (CoreIn M)) : Derives ZFC (forceable Q.neg) := by
  refine derives_of_models emptySet_mem fun M _ _ E hE => ?_
  let _ : SetModel M := ⟨E, hE⟩
  exact (rd_forceable (M := M) Q.neg).2 (forced_of_core (H M).some)

#print axioms derives_forceable
#print axioms forces_not_Q

end Puente
