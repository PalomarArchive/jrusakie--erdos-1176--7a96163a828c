module

public import Puente.Crudo
public import Erdos1176.Proof.Sentence

@[expose] public section


/-!
# Reading the formulas of set theory in an arbitrary structure

Audit development (Claude Opus 5.6). The abbreviations of `SetLanguage` are read in a
structure `(M, E)` which need not be well founded, extensional, or a model of any axiom.
-/

namespace Puente
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula OAI.PartitionConsistency.SetLanguage

section
variable {M : Type} {E : M → M → Prop} {n : ℕ} (v : Fin n → M)

theorem rd_subset (a b : Fin n) :
    Realize E v (subset a b) ↔ ∀ x, E x (v a) → E x (v b) := by
  simp [subset, Realize, Fin.snoc, Fin.castPred, Fin.castLT]

theorem rd_empty (a : Fin n) : Realize E v (empty a) ↔ ∀ x, ¬ E x (v a) := by
  simp [empty, Realize, Fin.snoc, Fin.castPred, Fin.castLT]

theorem rd_nonempty (a : Fin n) : Realize E v (SetLanguage.nonempty a) ↔ ∃ x, E x (v a) := by
  simp [SetLanguage.nonempty, Realize, Fin.snoc, Fin.castPred, Fin.castLT]

theorem rd_unorderedPair (p x y : Fin n) :
    Realize E v (unorderedPair p x y) ↔ ∀ z, E z (v p) ↔ z = v x ∨ z = v y := by
  simp [unorderedPair, Realize, Fin.snoc, Fin.castPred, Fin.castLT, iff_def]

theorem rd_successor (b a : Fin n) :
    Realize E v (successor b a) ↔ ∀ z, E z (v b) ↔ E z (v a) ∨ z = v a := by
  simp [successor, Realize, Fin.snoc, Fin.castPred, Fin.castLT, iff_def]

/-- `p` is the Kuratowski pair of `x` and `y`. -/
def IsPr (E : M → M → Prop) (p x y : M) : Prop :=
  ∃ a b, (∀ z, E z a ↔ z = x) ∧ (∀ z, E z b ↔ z = x ∨ z = y) ∧ ∀ z, E z p ↔ z = a ∨ z = b

theorem rd_orderedPair (p x y : Fin n) :
    Realize E v (orderedPair p x y) ↔ IsPr E (v p) (v x) (v y) := by
  simp [orderedPair, Realize, rd_unorderedPair, Fin.snoc, Fin.castPred, Fin.castLT, IsPr]

theorem rd_edge (f x y : Fin n) :
    Realize E v (edge f x y) ↔ ∃ p, E p (v f) ∧ IsPr E p (v x) (v y) := by
  simp [edge, Realize, rd_orderedPair, Fin.snoc, Fin.castPred, Fin.castLT]

theorem rd_functionOn (f d : Fin n) :
    Realize E v (functionOn f d) ↔ (∀ p, E p (v f) → ∃ x y, E x (v d) ∧ IsPr E p x y) ∧
      ∀ x, E x (v d) → ∃ y, (∃ p, E p (v f) ∧ IsPr E p x y) ∧
        ∀ z, (∃ p, E p (v f) ∧ IsPr E p x z) → z = y := by
  simp [functionOn, Realize, rd_orderedPair, rd_edge, Fin.snoc, Fin.castPred, Fin.castLT]

theorem rd_mapsTo (f d r : Fin n) :
    Realize E v (mapsTo f d r) ↔ Realize E v (functionOn f d) ∧
      ∀ x y, E x (v d) → (∃ p, E p (v f) ∧ IsPr E p x y) → E y (v r) := by
  simp [mapsTo, Realize, rd_functionOn, rd_edge, Fin.snoc, Fin.castPred, Fin.castLT]

theorem rd_injection (f d r : Fin n) :
    Realize E v (injection f d r) ↔ Realize E v (mapsTo f d r) ∧
      ∀ x y z, E x (v d) → E y (v d) → (∃ p, E p (v f) ∧ IsPr E p x z) →
        (∃ p, E p (v f) ∧ IsPr E p y z) → x = y := by
  simp [injection, Realize, rd_mapsTo, rd_functionOn, rd_edge, Fin.snoc, Fin.castPred, Fin.castLT]

theorem rd_transitiveSet (a : Fin n) :
    Realize E v (transitiveSet a) ↔ ∀ x y, E x (v a) → E y x → E y (v a) := by
  simp [transitiveSet, Realize, Fin.snoc, Fin.castPred, Fin.castLT]

theorem rd_membershipLinear (a : Fin n) :
    Realize E v (membershipLinear a) ↔ (∀ x, E x (v a) → ¬ E x x) ∧
      (∀ x y z, E x (v a) → E y (v a) → E z (v a) → E x y → E y z → E x z) ∧
      ∀ x y, E x (v a) → E y (v a) → x = y ∨ E x y ∨ E y x := by
  simp [membershipLinear, Realize, Fin.snoc, Fin.castPred, Fin.castLT]

theorem rd_membershipWellFounded (a : Fin n) :
    Realize E v (membershipWellFounded a) ↔ ∀ s, (∀ x, E x s → E x (v a)) → (∃ x, E x s) →
      ∃ x, E x s ∧ ∀ y, E y s → ¬ E y x := by
  simp [membershipWellFounded, Realize, rd_subset, rd_nonempty, Fin.snoc, Fin.castPred, Fin.castLT]

theorem rd_choiceOn (c A : Fin n) :
    Realize E v (choiceOn c A) ↔ Realize E v (functionOn c A) ∧
      ∀ x, E x (v A) → ∃ y, (∃ p, E p (v c) ∧ IsPr E p x y) ∧ E y x := by
  simp [choiceOn, Realize, rd_functionOn, rd_edge, Fin.snoc, Fin.castPred, Fin.castLT]

end

/-! ## Models of ZFC -/

/-- A model of ZFC with a countable or uncountable universe, possibly ill founded. -/
class SetModel (M : Type) where
  /-- the membership relation -/
  E : M → M → Prop
  ax : Models E Erdos1176.Sent.ZFC

@[inherit_doc] infix:50 " ε " => SetModel.E

section
variable {M : Type} [SetModel M]

/-- Definability over the given model. -/
abbrev Dt {n : ℕ} (R : (Fin n → M) → Prop) : Prop := DefT (SetModel.E (M := M)) R

theorem zf {φ : Sentence} (h : IsZFAxiom φ) : Realize (SetModel.E (M := M)) Fin.elim0 φ :=
  SetModel.ax _ (Or.inl h)

theorem set_ext {x y : M} (h : ∀ z, z ε x ↔ z ε y) : x = y := by
  have := zf (M := M) .extensionality
  simp [extensionality, Realize, Fin.snoc, Fin.castPred, Fin.castLT] at this
  exact this x y fun z => iff_def.1 (h z)

theorem exists_empty : ∃ x : M, ∀ z, ¬ z ε x := by
  have := zf (M := M) .emptySet
  simpa [emptySet, Realize, rd_empty, Fin.snoc] using this

theorem exists_pairing (x y : M) : ∃ p : M, ∀ z, z ε p ↔ z = x ∨ z = y := by
  have := zf (M := M) .pairing
  simp only [pairing, Realize, rd_unorderedPair] at this
  simpa [Fin.snoc, Fin.castPred, Fin.castLT] using this x y

theorem exists_union (x : M) : ∃ u : M, ∀ z, z ε u ↔ ∃ y, y ε x ∧ z ε y := by
  have := zf (M := M) .union
  simp only [union, Realize] at this
  simpa [Fin.snoc, Fin.castPred, Fin.castLT, iff_def] using this x

theorem exists_power (x : M) : ∃ u : M, ∀ z, z ε u ↔ ∀ y, y ε z → y ε x := by
  have := zf (M := M) .powerSet
  simp only [powerSet, Realize, rd_subset] at this
  simpa [Fin.snoc, Fin.castPred, Fin.castLT, iff_def] using this x

theorem exists_infinite : ∃ w : M, (∃ z, z ε w ∧ ∀ x, ¬ x ε z) ∧
    ∀ x, x ε w → ∃ y, y ε w ∧ ∀ z, z ε y ↔ z ε x ∨ z = x := by
  have := zf (M := M) .infinity
  simp only [infinity, Realize, rd_empty, rd_successor] at this
  simpa [Fin.snoc, Fin.castPred, Fin.castLT, iff_def] using this

theorem foundation' {x : M} (h : ∃ y, y ε x) : ∃ y, y ε x ∧ ∀ z, z ε y → ¬ z ε x := by
  have := zf (M := M) .foundation
  simp only [foundation, Realize, rd_nonempty] at this
  simpa [Fin.snoc, Fin.castPred, Fin.castLT] using this x (by simpa [Fin.snoc] using h)

theorem choice_ax (A : M) (h : ∀ x, x ε A → ∃ y, y ε x) :
    ∃ c : M, ((∀ p, p ε c → ∃ x y, x ε A ∧ IsPr SetModel.E p x y) ∧
      ∀ x, x ε A → ∃ y, (∃ p, p ε c ∧ IsPr SetModel.E p x y) ∧
        ∀ z, (∃ p, p ε c ∧ IsPr SetModel.E p x z) → z = y) ∧
      ∀ x, x ε A → ∃ y, (∃ p, p ε c ∧ IsPr SetModel.E p x y) ∧ y ε x := by
  have := SetModel.ax (M := M) AC (Or.inr rfl)
  simp only [AC, Realize, rd_nonempty, rd_choiceOn, rd_functionOn] at this
  simpa [Fin.snoc, Fin.castPred, Fin.castLT] using this A (by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using h)

theorem exists_sep {R : M → Prop} (h : Dt (fun v : Fin 1 → M => R (v 0))) (A : M) :
    ∃ B : M, ∀ x, x ε B ↔ x ε A ∧ R x := by
  obtain ⟨m, p, w, hp⟩ := h
  have := (realize_separation (SetModel.E (M := M)) p).1 (zf (.separation p)) w A
  obtain ⟨B, hB⟩ := this
  refine ⟨B, fun x => (hB x).trans (and_congr_right fun _ => ?_)⟩
  have e : (Fin.snoc w x : Fin (m + 1) → M) = Fin.append w (fun _ : Fin 1 => x) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]; exact (Fin.append_right w (fun _ : Fin 1 => x) 0).symm
    · rw [Fin.snoc_castSucc]; exact (Fin.append_left w (fun _ : Fin 1 => x) j).symm
  rw [e]; exact (hp _).symm

theorem exists_repl {R : M → M → Prop} (h : Dt (fun v : Fin 2 → M => R (v 0) (v 1))) (A : M)
    (hR : ∀ x, x ε A → ∃! y, R x y) : ∃ B : M, ∀ y, y ε B ↔ ∃ x, x ε A ∧ R x y := by
  obtain ⟨m, p, w, hp⟩ := h
  have e : ∀ x y, (Fin.snoc (Fin.snoc w x : Fin (m + 1) → M) y : Fin (m + 2) → M) =
      Fin.append w ![x, y] := by
    intro x y
    have h1 : (Fin.snoc w x : Fin (m + 1) → M) = Fin.append w (fun _ : Fin 1 => x) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]; exact (Fin.append_right w (fun _ : Fin 1 => x) 0).symm
      · rw [Fin.snoc_castSucc]; exact (Fin.append_left w (fun _ : Fin 1 => x) j).symm
    rw [h1, snoc_append]
    congr 1
    funext i; fin_cases i <;> simp [Fin.snoc]
  have hp' : ∀ x y, Realize SetModel.E (Fin.snoc (Fin.snoc w x : Fin (m + 1) → M) y : Fin (m + 2) → M) p
      ↔ R x y := fun x y => by rw [e]; exact (hp ![x, y]).symm
  have := (realize_replacement (SetModel.E (M := M)) p).1 (zf (.replacement p)) w A
  simp only [hp'] at this
  exact this fun x hx => (hR x hx).imp fun y hy => ⟨hy.1, fun z hz => hy.2 z hz⟩

end
end Puente
