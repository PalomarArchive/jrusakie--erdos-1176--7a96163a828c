module

public import OAI.SetTheory.PartitionConsistency.Logic.GroundModels

@[expose] public section


/-!
# Del lado semántico al sintáctico

Audit development (Claude Opus 5.6). If a sentence holds in every countable model of a
theory `B`, which may be ill founded, then the calculus derives it from `B`. The derivation is at
level zero, that is, without spare free variables. One existential axiom is needed for that,
since the calculus at level zero does not prove that the domain is nonempty.
-/

namespace Puente
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula

theorem at_zero (T : Theory) : T.at 0 = T := by
  have h : (Fin.elim0 : Fin 0 → Fin 0) = id := Subsingleton.elim _ _
  simp only [Theory.at, h]
  ext p
  simp [Set.mem_image]

theorem raise_image (T : Theory) : Formula.raise '' T = T.at 1 := by
  have h : (Fin.castSucc : Fin 0 → Fin 1) = Fin.elim0 := Subsingleton.elim _ _
  simp only [Theory.at, Formula.raise, h]

theorem rename_at (T : Theory) {n m : ℕ} (r : Fin n → Fin m) :
    Formula.rename r '' T.at n = T.at m := by
  have h : r ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 := Subsingleton.elim _ _
  simp only [Theory.at, Set.image_image, Formula.rename_comp, h]

/-- A contradiction using spare variables gives one without them. -/
theorem derives_bot_zero {T : Theory} {p : Formula 1} (hp : Formula.ex p ∈ T) {n : ℕ}
    (h : Derives (T.at n) .bot) : Derives T .bot := by
  have h1 : Derives (T.at 1) .bot := by
    have h' := h.rename (fun _ => (0 : Fin 1))
    rwa [rename_at] at h'
  refine Derives.exE (p := p) (q := .bot) (Derives.hyp hp) ?_
  refine Derives.weaken ?_ h1
  rw [raise_image]
  exact Set.subset_insert _ _

/-- Strong completeness at level zero, with countable models. -/
theorem derives_of_models {B : Theory} {p : Formula 1} (hp : Formula.ex p ∈ B) {φ : Sentence}
    (h : ∀ (M : Type) [Nonempty M] [Countable M] (E : M → M → Prop), Models E B →
      Realize E Fin.elim0 φ) : Derives B φ := by
  by_contra hn
  have hc : Consistent (insert φ.neg B) := by
    intro n hd
    exact hn (Derives.classical (derives_bot_zero (Set.mem_insert_of_mem _ hp) hd))
  obtain ⟨M, hne, hct, E, hE⟩ := Completeness.exists_countable_model hc
  exact hE φ.neg (Set.mem_insert _ _) (h M E fun q hq => hE q (Set.mem_insert_of_mem _ hq))

/-- Soundness in the form used below. -/
theorem models_of_derives {B : Theory} {φ : Sentence} (h : Derives B φ) {M : Type*}
    (E : M → M → Prop) (hE : Models E B) : Realize E Fin.elim0 φ :=
  h.sound E Fin.elim0 hE

end Puente
