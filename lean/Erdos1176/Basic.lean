module

public import Erdos1176.Statement

@[expose] public section


/-!
# Countably chromatic sets and good edge colourings

Working definitions, and their translation to the formulation of `erdos_1176`.
-/

open Cardinal Set

namespace Erdos1176

universe u w

variable {V : Type u} {G : SimpleGraph V} {K : Type*}

/-! ### Countable chromatic number -/

/-- `G` has a proper colouring with natural numbers. -/
def CtbleChromatic (G : SimpleGraph V) : Prop :=
  ∃ f : V → ℕ, ∀ u v, G.Adj u v → f u ≠ f v

/-- If the chromatic cardinal is at most `κ`, there is a proper colouring in any type of
cardinality at least `κ`, in any universe. -/
theorem exists_proper_of_chromaticCardinal_le {W : Type w}
    (h : lift.{w} G.chromaticCardinal ≤ lift.{u} #W) :
    ∃ l : V → W, ∀ u v, G.Adj u v → l u ≠ l v := by
  have hne : {κ : Cardinal | ∃ (C : Type u) (_ : #C = κ), Nonempty (G.Coloring C)}.Nonempty :=
    ⟨#V, V, rfl, ⟨SimpleGraph.Coloring.mk id fun h => G.ne_of_adj h⟩⟩
  obtain ⟨C, hC, ⟨c⟩⟩ := csInf_mem hne
  have h' : lift.{w} #C ≤ lift.{u} #W := by rw [hC]; exact h
  obtain ⟨e⟩ := lift_mk_le'.1 h'
  exact ⟨fun v => e (c v), fun u v huv he => c.valid huv (e.injective he)⟩

/-- `CtbleChromatic` agrees with `chromaticCardinal ≤ ℵ₀`. -/
theorem ctbleChromatic_iff : CtbleChromatic G ↔ G.chromaticCardinal ≤ ℵ₀ := by
  constructor
  · rintro ⟨f, hf⟩
    have hmem : #(ULift.{u} ℕ) ∈
        {κ : Cardinal | ∃ (C : Type u) (_ : #C = κ), Nonempty (G.Coloring C)} :=
      ⟨ULift.{u} ℕ, rfl, ⟨SimpleGraph.Coloring.mk (fun v => ULift.up (f v))
        fun {a b} h he => hf a b h (congrArg ULift.down he)⟩⟩
    exact (csInf_le (OrderBot.bddBelow _) hmem).trans (by simp)
  · intro h
    exact exists_proper_of_chromaticCardinal_le (W := ℕ) (by simpa using h)

theorem not_ctbleChromatic_of_eq_aleph_one (h : G.chromaticCardinal = aleph 1) :
    ¬ CtbleChromatic G := by
  rw [ctbleChromatic_iff, h, not_le]
  exact aleph0_lt_aleph_one

/-! ### Good edge colourings -/

/-- `c` is good: for every colouring of the vertices by natural numbers, some class spans edges of
all the colours in `K`. -/
def Good (G : SimpleGraph V) (c : G.edgeSet → K) : Prop :=
  ∀ f : V → ℕ, ∃ n, ∀ k, ∃ (u v : V) (h : G.Adj u v), f u = n ∧ f v = n ∧ c ⟨s(u, v), h⟩ = k

/-- `Good` may be tested on any nonempty countable type of vertex colours. -/
theorem Good.exists_class [Nonempty K] {c : G.edgeSet → K} (hc : Good G c) {ι : Type*}
    [Countable ι] (f : V → ι) :
    ∃ i, ∀ k, ∃ (u v : V) (h : G.Adj u v), f u = i ∧ f v = i ∧ c ⟨s(u, v), h⟩ = k := by
  obtain ⟨e, he⟩ := exists_injective_nat ι
  obtain ⟨n, hn⟩ := hc fun v => e (f v)
  obtain ⟨u₀, -, -, hu₀, -, -⟩ := hn (Classical.arbitrary K)
  refine ⟨f u₀, fun k => ?_⟩
  obtain ⟨u, v, h, hu, hv, hk⟩ := hn k
  exact ⟨u, v, h, he (hu.trans hu₀.symm), he (hv.trans hu₀.symm), hk⟩

/-- The conclusion of `erdos_1176` for `G`, in terms of `Good`. -/
theorem conclusion_iff_exists_good :
    Conclusion G ↔ ∃ (K : Type) (_ : #K = aleph 1) (c : G.edgeSet → K), Good G c := by
  constructor
  · rintro ⟨K, hK, c, hc⟩
    exact ⟨K, hK, c, fun f => hc ℕ (by simp) f⟩
  · rintro ⟨K, hK, c, hc⟩
    refine ⟨K, hK, c, fun ι hι f => ?_⟩
    have : Countable ι := mk_le_aleph0_iff.1 (by simpa using hι)
    have : Nonempty K := mk_ne_zero_iff.1 (by rw [hK]; exact (aleph_pos 1).ne')
    exact hc.exists_class f

/-- Composing with a surjection keeps a colouring good. -/
theorem Good.comp {L : Type*} {c : G.edgeSet → K} (hc : Good G c) {p : K → L}
    (hp : Function.Surjective p) : Good G (p ∘ c) := by
  intro f
  obtain ⟨n, hn⟩ := hc f
  refine ⟨n, fun l => ?_⟩
  obtain ⟨k, rfl⟩ := hp l
  obtain ⟨u, v, h, hu, hv, hk⟩ := hn k
  exact ⟨u, v, h, hu, hv, congrArg p hk⟩

/-- A graph with a good colouring (with at least one colour) is not countably chromatic. -/
theorem Good.not_ctbleChromatic [Nonempty K] {c : G.edgeSet → K} (hc : Good G c) :
    ¬ CtbleChromatic G := by
  rintro ⟨f, hf⟩
  obtain ⟨n, hn⟩ := hc f
  obtain ⟨u, v, h, hu, hv, -⟩ := hn (Classical.arbitrary K)
  exact hf u v h (hu.trans hv.symm)

end Erdos1176
