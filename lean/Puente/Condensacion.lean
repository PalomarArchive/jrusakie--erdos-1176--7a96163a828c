module

public import Puente.Envolvente

@[expose] public section


/-!
# Condensation

Audit development (Claude Opus 5.6). `T` is a small well-order of the model with a relation `E` given by the
rule `Phi`. If all the members of `σ` are less than `m`, and there are infinitely many ordinals below `m`, then there are
not more ordinals below `σ` than below `m`. The proof takes a Skolem hull for one formula and collapses it.
-/

namespace Puente
open OAI.PartitionConsistency

section
variable {M : Type} [SetModel M] {T : Type} [Cod M T] [Small M T] [LinearOrder T] [IWO M T]
variable {E : T → T → Prop} (hE : Df M (fun z : T × T => E z.1 z.2))
include hE

theorem condensation (spec : ∀ x y : T, E x y ↔ x < y ∧ Phi (fun z => z < y) (fun a b => a < b) E x)
    (ext : ∀ x y : T, (∀ z, E z x ↔ E z y) → x = y) {m σ : T} (hinf : Emb M (Om M) {x : T // x < m})
    (hσ : ∀ x, E x σ → x < m) : Emb M {x : T // x < σ} {x : T // x < m} := by
  obtain ⟨φ, hφ⟩ := Uni.bd (n := 2) (f := fun A v => v.1.2) (by isv) (Uni.phi (n := 2) (f := fun A v => v.2) (by isv))
  have hI := Sq.of_inf hinf
  obtain ⟨H, hH, h1, h2, h3⟩ := exists_sk_hull (I := {x : T // x < m}) hE hinf hI (S := fun x => x < m ∨ x = σ) (by fun_prop)
    (Cv.or hI ⟨fun x => x.1, by fun_prop, fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩ ⟨fun _ => σ, by fun_prop, fun x hx => by
      obtain ⟨i⟩ := hI.ne; exact ⟨i, hx.symm⟩⟩) φ
  have hHσ : H σ := h1 σ (Or.inr rfl)
  have hHm : ∀ x, x < m → H x := fun x hx => h1 x (Or.inl hx)
  -- the rule reflects
  have refl : ∀ x y, H x → H y → (E x y ↔ x < y ∧ Phi (fun z => H z ∧ z < y) (fun a b => a < b) E x) := fun x y hx hy => by
    rw [spec]
    refine and_congr_right fun _ => ?_
    have a1 := hφ T (fun _ => True) (fun a b => a < b) E (((), y), x)
    have a2 := hφ T H (fun a b => a < b) E (((), y), x)
    have a3 := Sat.hull h3 (((), y), x) ⟨⟨trivial, hy⟩, hx⟩
    simp only [true_and] at a1
    exact a1.trans (a3.symm.trans a2.symm)
  obtain ⟨j, hj, hle, hlt, him⟩ := exists_collapse hH σ
  have hlt' : ∀ x y, H x → H y → (x < y ↔ j x < j y) := fun x y hx hy =>
    ⟨hlt x y hx, fun h => by
      rcases lt_trichotomy x y with h1 | rfl | h1
      · exact h1
      · exact (lt_irrefl _ h).elim
      · exact (lt_asymm h (hlt y x hy h1)).elim⟩
  have hinj : ∀ x y, H x → H y → j x = j y → x = y := fun x y hx hy h => by
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact absurd h (hlt x y hx h1).ne
    · exact h1
    · exact absurd h (hlt y x hy h1).ne'
  -- the collapse preserves the relation
  have hEj : ∀ y, H y → ∀ x, H x → (E x y ↔ E (j x) (j y)) := by
    refine IWO.ind (M := M) (p := fun y => H y → ∀ x, H x → (E x y ↔ E (j x) (j y))) (by
      have h4 : Df M (fun z : T × T => E z.2 z.1) := hE.comp (f := fun z : T × T => (z.2, z.1)) (by fun_prop)
      have h5 : Df M (fun z : T × T => E (j z.2) (j z.1)) := hE.comp (f := fun z : T × T => (j z.2, j z.1)) (by fun_prop)
      fun_prop) fun y ih hy x hx => ?_
    rw [refl x y hx hy, spec (j x) (j y), ← hlt' x y hx hy]
    refine and_congr_right fun hxy => ?_
    refine Phi.map (U := fun z => H z ∧ z < y) (U' := fun z => z < j y) (lt := fun a b => a < b) (lt' := fun a b => a < b)
      (E := E) (E' := E) j (fun z hz => (hlt' z y hz.1 hy).1 hz.2) (fun z hz => ?_) (fun u w hu hw => hinj u w hu.1 hw.1)
      (fun u w hu hw => hlt' u w hu.1 hw.1) (fun u w hu hw => ih w hw.2 hw.1 u hu.1) ⟨hx, hxy⟩
    obtain ⟨w, h4, h5, h6⟩ := him y z hz
    exact ⟨w, ⟨h4, h5⟩, h6⟩
  -- the collapse fixes the ordinals below `m`
  have hfix : ∀ x, x < m → j x = x := by
    refine IWO.ind (M := M) (p := fun x => x < m → j x = x) (by fun_prop) fun x ih hx => ?_
    refine le_antisymm (hle x) (not_lt.1 fun h => ?_)
    have h4 := hlt (j x) x (hHm _ (h.trans hx)) h
    rw [ih _ h (h.trans hx)] at h4
    exact lt_irrefl _ h4
  have hjσ : j σ = σ := by
    refine ext _ _ fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨x, hx, _, rfl⟩ := him σ z ((spec _ _).1 hz).1
      have h4 : E x σ := (hEj σ hHσ x hx).2 hz
      rwa [hfix x (hσ x h4)]
    · have h4 := (hEj σ hHσ z (hHm z (hσ z hz))).1 hz
      rwa [hfix z (hσ z hz)] at h4
  -- the ordinals below `σ` come from the hull
  have : Fact (Df M H) := ⟨hH⟩
  refine Emb.trans ?_ h2.emb
  obtain ⟨g, hg, hg'⟩ := choice (M := M) (α := {x : T // x < σ}) (β := {x // H x}) (R := fun x y => j y.1 = x.1)
    (by fun_prop) fun x => by
      obtain ⟨y, h4, _, h5⟩ := him σ x.1 (by rw [hjσ]; exact x.2)
      exact ⟨⟨y, h4⟩, h5⟩
  exact ⟨g, hg, fun x y h => Subtype.ext (by rw [← hg' x, h, hg' y])⟩

end
end Puente
