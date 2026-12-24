module

public import Positiva.Cohen
public import Puente.Conservacion

@[expose] public section


/-!
# The enumeration of the initial segments of `ω₁`, and a greedy colouring

Research development (Claude Opus 5.6). In the model: `e (b, ·)` enumerates the initial segment of `b`, and
`j (b, a)` is a place of `a` in it. For every `m`, the graph that joins `a < b` if `j (b, a) < m` has countable
chromatic number.
-/

namespace Positiva
open Puente OAI.PartitionConsistency

section
variable {M : Type} [SetModel M]

/-- A graph in which every point has finitely many smaller neighbours has a colouring with the natural numbers. -/
theorem greedy {T : Type} [Cod M T] [Small M T] [LinearOrder T] [IWO M T] (N : Fn M (T × T) Prop)
    (hfin : ∀ b, Fnt M (fun a => N (b, a))) : ∃ k : Fn M T (Om M), ∀ a b, a < b → N (b, a) → k a ≠ k b := by
  have hw := IWO.wo (M := M) (α := T)
  obtain ⟨H, hH, hH'⟩ := choice (M := M) (α := T × Fn M T (Om M)) (β := Om M)
    (R := fun z n => ∀ a, N (z.1, a) → ¬ z.2 a = n) (by fun_prop) fun z => by
      obtain ⟨n, hn⟩ := Fnt.exists_not (s := fun n => ∃ a, N (z.1, a) ∧ n = z.2 a) (by fun_prop)
        ((hfin z.1).image (f := fun a => z.2 a) (by fun_prop))
      exact ⟨n, fun a ha h => hn ⟨a, ha, h.symm⟩⟩
  obtain ⟨f, hf, h⟩ := hw.rec_ex Om.zero (H := fun a F => H (a, F)) (by fun_prop)
  refine ⟨⟨f, hf⟩, fun a b hab hN => ?_⟩
  obtain ⟨hc, e⟩ := h b
  have h1 := hH' (b, ⟨cut (fun a b : T => a < b) Om.zero b f, hc⟩) a hN
  have h1 : cut (fun a b : T => a < b) Om.zero b f a ≠ H (b, ⟨cut (fun a b : T => a < b) Om.zero b f, hc⟩) := h1
  have h2 : cut (fun a b : T => a < b) Om.zero b f a = f a := by unfold cut; simp [hab]
  rw [h2, ← e] at h1
  exact h1

/-- The enumerations of the initial segments, and the places. -/
theorem exists_enum (W : Hart M (Om M)) : ∃ (e : Fn M (W.T × Om M) W.T) (j : Fn M (W.T × W.T) (Om M)),
    (∀ a b, a ≤ b → e (b, j (b, a)) = a) ∧
    ∀ m, ∃ k : Fn M W.T (Om M), ∀ a b, a < b → j (b, a) < m → k a ≠ k b := by
  obtain ⟨E, hE, hE'⟩ := choice (M := M) (α := W.T) (β := Fn M (Om M) W.T)
    (R := fun b e => ∀ c, c ≤ b → ∃ n, e n = c) (by fun_prop) W.cov
  obtain ⟨j, hj, hj'⟩ := choice (M := M) (α := W.T × W.T) (β := Om M)
    (R := fun z n => z.2 ≤ z.1 → E z.1 n = z.2) (by fun_prop) fun z => by
      by_cases h : z.2 ≤ z.1
      · exact (hE' _ _ h).imp fun n hn _ => hn
      · exact ⟨Om.zero, fun h' => (h h').elim⟩
  refine ⟨⟨fun z => E z.1 z.2, by fun_prop⟩, ⟨j, hj⟩, fun a b h => hj' (b, a) h, fun m => ?_⟩
  obtain ⟨k, hk⟩ := greedy (M := M) (T := W.T) ⟨fun z => z.2 < z.1 ∧ j z < m, by fun_prop⟩ fun b =>
    ⟨m, E b, fun a (ha : a < b ∧ j (b, a) < m) => ⟨_, ha.2, hj' (b, a) ha.1.le⟩⟩
  exact ⟨k, fun a b hab h => hk a b hab ⟨hab, h⟩⟩

end
end Positiva
