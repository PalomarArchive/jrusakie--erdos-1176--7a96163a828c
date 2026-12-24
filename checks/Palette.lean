import Mathlib

/- Remark 12, for a graph presented by its oriented edges.
   The edge predicate is used only on the chosen orientation. -/
namespace Audit1176.Palette
open Set
variable {V C : Type*} (E : V → V → Prop)

/-- Each class has at most one colour on its edges, allowing edgeless parts. -/
def Parts (c : V → V → C) : Prop :=
  ∃ f : V → ℕ, ∀ x y u v, E x y → E u v → f x = f y → f u = f v →
    f x = f u → c x y = c u v

/-- Refine the partitions for the singleton tests of all colours. -/
theorem finite [Finite C] (hb : ∀ b : V → V → Bool, Parts E b)
    (c : V → V → C) : Parts E c := by
  classical
  have H := fun i : C => hb (fun x y => decide (c x y = i))
  unfold Parts at H
  choose f hf using H
  obtain ⟨j,hj⟩ := exists_injective_nat (C → ℕ)
  refine ⟨fun x => j (fun i => f i x), ?_⟩
  intro x y u v hxy huv ex ey ez
  have h := hf (c x y) x y u v hxy huv
    (congrFun (hj ex) _) (congrFun (hj ey) _) (congrFun (hj ez) _)
  simpa [eq_comm] using h

variable [LinearOrder V] [WellFoundedLT V]

/-- At most one predecessor per vertex permits a two-colouring. -/
theorem two (down : ∀ x y, E x y → x < y)
    (one : ∀ x z y, E x y → E z y → x = z) :
    ∃ b : V → Bool, ∀ x y, E x y → b x ≠ b y := by
  classical
  let step := fun (y : V) (recF : ∀ x : V, x < y → Bool) =>
    if h : ∃ x, E x y then !(recF h.choose (down _ _ h.choose_spec)) else false
  let b := wellFounded_lt.fix (C := fun _ : V => Bool) step
  have eq (y : V) : b y = step y (fun x _ => b x) := WellFounded.fix_eq _ _ _
  refine ⟨b, ?_⟩
  intro x y hxy
  have h : ∃ z, E z y := ⟨x,hxy⟩
  rw [eq y]
  unfold step
  rw [dite_eq_left h]
  change b x ≠ !(b h.choose)
  rw [one h.choose x y h.choose_spec hxy]
  cases b x <;> decide

/-- A natural-valued rank of an edge at its upper endpoint. -/
noncomputable def rank (x y : V) := {u | E u y ∧ u ≤ x}.ncard

theorem sharp (down : ∀ x y, E x y → x < y)
    (loc : ∀ y x, x < y → {u | E u y ∧ u ≤ x}.Finite)
    (unc : ∀ f : V → ℕ, ∃ x y, E x y ∧ f x = f y) :
    ¬ Parts E (rank E) := by
  rintro ⟨f,hf⟩
  let R := fun x y => E x y ∧ f x = f y
  have inc : ∀ x z y, x < z → E z y → rank E x y < rank E z y := by
    intro x z y hx hz
    refine Set.ncard_lt_ncard ?_ (loc y z (down z y hz))
    exact ⟨fun u hu => ⟨hu.1,hu.2.trans hx.le⟩, fun h => hx.not_ge (h ⟨hz,le_rfl⟩).2⟩
  have one : ∀ x z y, R x y → R z y → x = z := by
    rintro x z y ⟨hx,ex⟩ ⟨hz,ez⟩
    have e := hf x y z y hx hz ex ez (ex.trans ez.symm)
    exact le_antisymm (le_of_not_gt (fun h => (inc z x y h hx).ne e.symm))
      (le_of_not_gt (fun h => (inc x z y h hz).ne e))
  obtain ⟨b,hb⟩ := two R (fun x y h => down x y h.1) one
  obtain ⟨j,hj⟩ := exists_injective_nat (ℕ × Bool)
  obtain ⟨x,y,hxy,he⟩ := unc (fun x => j (f x,b x))
  exact hb x y ⟨hxy,congrArg Prod.fst (hj he)⟩ (congrArg Prod.snd (hj he))

/-- The ground-model obstruction used in the Cohen corollary, even for
    countably many linked classes. D p x n reads as a decision below a fixed
    condition. Only incompatible decisions can assign an edge the same colour. -/
theorem linked_obstruction {X P : Type*} (R : X → X → Prop)
    (unc : ∀ f : X → ℕ, ∃ x y, R x y ∧ f x = f y)
    (D : P → X → ℕ → Prop) (total : ∀ x, ∃ p n, D p x n)
    (k : P → ℕ) (compatible : P → P → Prop)
    (linked : ∀ p q, k p = k q → compatible p q) :
    ∃ p q x y n, compatible p q ∧ R x y ∧ D p x n ∧ D q y n := by
  choose p n hd using total
  obtain ⟨j,hj⟩ := exists_injective_nat (ℕ × ℕ)
  obtain ⟨x,y,hxy,he⟩ := unc (fun x => j (k (p x),n x))
  have hk : k (p x) = k (p y) := congrArg Prod.fst (hj he)
  have hn : n x = n y := congrArg Prod.snd (hj he)
  exact ⟨p x,p y,x,y,n x,linked _ _ hk,hxy,hd x,hn.symm ▸ hd y⟩

#print axioms linked_obstruction
#print axioms finite
#print axioms sharp
end Audit1176.Palette
