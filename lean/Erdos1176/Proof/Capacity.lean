module

public import Erdos1176.Proof.Stage

@[expose] public section


/-!
# Cardinal estimates for the set-sized forcing

There are at most λ keys. A key and a countable support determine a precondition.
Tables of at most λ preconditions therefore have at most κ possibilities.
-/

open Cardinal Set
set_option linter.unusedSectionVars false

namespace Erdos1176.Flat
noncomputable section

variable {W : Type} [LinearOrder W] [OmegaOne W]
local instance : Uncountable W := OmegaOne.uncountable

private theorem product_bound {X Y : Type} {c : Cardinal} (hc : ℵ₀ ≤ c)
    (hx : #X ≤ c) (hy : #Y ≤ c) : #(X × Y) ≤ c := by
  rw [mk_prod, lift_id, lift_id]
  exact (mul_le_mul' hx hy).trans (mul_eq_self hc).le

private theorem function_bound {X Y : Type} {c : Cardinal} (hc : ℵ₀ ≤ c)
    (hx : #X ≤ c) (hy : #Y ≤ 2 ^ c) : #(X → Y) ≤ 2 ^ c := by
  rw [mk_arrow, lift_id, lift_id]
  refine (power_le_power_right hy).trans ?_
  refine (power_le_power_left (power_ne_zero _ two_ne_zero) hx).trans ?_
  rw [← power_mul, mul_eq_self hc]

theorem key_bound : #(CoverKey W) ≤ #(Tags W) := by
  have hw := aleph0_le_mk W
  have hs : ℵ₀ ≤ #(Set W) := hw.trans mem_bound
  have hn : #ℕ ≤ #W := by rw [mk_nat]; exact hw
  have h1 : #(W → Set W) ≤ #(Set W) := by
    rw [mk_set]
    exact function_bound hw le_rfl (mk_set (α := W)).le
  have h2 : #(ℕ → Tags W) ≤ #(Tags W) := by
    rw [show #(Tags W) = 2 ^ #(Set W) from mk_set]
    exact function_bound hs (hn.trans mem_bound) (mk_set (α := Set W)).le
  have h3 : #(Set ℕ) ≤ #(Set W) := by
    rw [mk_set, mk_set]
    exact power_le_power_left two_ne_zero hn
  have h4 : #(W → Bool × ℕ) ≤ #(Set W) := by
    rw [mk_set]
    exact function_bound hw le_rfl
      (((mk_le_aleph0 (α := Bool × ℕ)).trans hw).trans (cantor _).le)
  have h5 : #(Set (Set ℕ × (W → Bool × ℕ))) ≤ #(Tags W) := by
    rw [mk_set, show #(Tags W) = 2 ^ #(Set W) from mk_set]
    exact power_le_power_left two_ne_zero (product_bound hs h3 h4)
  exact product_bound tags_inf (mem_bound.trans tags_bound)
    (product_bound tags_inf (h1.trans tags_bound) (product_bound tags_inf h2 h5))

abbrev Supports (W : Type) := {s : Set (Stage W) // s.Countable}

theorem supports_bound : #(Supports W) ≤ #(Stage W) := by
  have : Nonempty (Stage W) := stage_nonempty
  let f : Option (ℕ → Stage W) → Supports W
    | none => ⟨∅, countable_empty⟩
    | some g => ⟨range g, countable_range g⟩
  have hf : Function.Surjective f := by
    rintro ⟨s, hs⟩
    rcases s.eq_empty_or_nonempty with h | h
    · subst s; exact ⟨none, rfl⟩
    obtain ⟨g, rfl⟩ := hs.exists_eq_range h
    exact ⟨some g, rfl⟩
  have hℕ : #ℕ ≤ #(Tags W) := by rw [mk_nat]; exact tags_inf
  have h : #(ℕ → Stage W) ≤ #(Stage W) := by
    rw [stage_size]
    exact function_bound tags_inf hℕ stage_size.le
  refine (mk_le_of_surjective hf).trans ?_
  rw [mk_option]
  exact (add_le_add_left h 1).trans (add_eq_left stage_inf (one_le_aleph0.trans stage_inf)).le

theorem pre_bound : #(Pre W (Stage W)) ≤ #(Stage W) := by
  let f : Pre W (Stage W) → CoverKey W × Supports W := fun p => (coverKey p, ⟨p.supp, p.supp_ctbl⟩)
  have hf : Function.Injective f := by
    intro p q he
    have hk : coverKey p = coverKey q := congrArg Prod.fst he
    have hs : p.supp = q.supp := congrArg (fun x : CoverKey W × Supports W => x.2.1) he
    obtain ⟨hht, hlad, hc⟩ := key_spec hk
    refine Pre.ext hht hlad hs (funext fun a => ?_)
    by_cases ha : a ∈ p.supp
    · exact hc a ha (hs ▸ ha)
    funext v
    rw [p.col_out a v (Or.inl ha), q.col_out a v (Or.inl (hs ▸ ha))]
  exact (mk_le_of_injective hf).trans
    (product_bound stage_inf (key_bound.trans stage_bound) supports_bound)

abbrev Index (W : Type) := CoverKey W × W × W
abbrev Table (W : Type) [LinearOrder W] := Index W → Option (Pre W (Stage W))

theorem index_bound : #(Index W) ≤ #(Tags W) :=
  product_bound tags_inf key_bound
    (product_bound tags_inf (mem_bound.trans tags_bound) (mem_bound.trans tags_bound))

theorem table_bound : #(Table W × Stage W) ≤ #(Stage W) := by
  apply product_bound stage_inf _ le_rfl
  rw [stage_size]
  apply function_bound tags_inf index_bound
  rw [mk_option, ← stage_size]
  exact (add_le_add_left pre_bound 1).trans (add_eq_left stage_inf (one_le_aleph0.trans stage_inf)).le

/-- All entries are supported below some common stage. -/
theorem bound_supp (D : Table W) :
    ∃ b : Stage W, ∀ i d, D i = some d → d.Below b := by
  let S : Index W → Set (Stage W) := fun i =>
    match D i with
    | some d => d.supp
    | none => ∅
  have hs : ∀ i, #(S i) ≤ ℵ₀ := by
    intro i
    apply le_aleph0_iff_set_countable.mpr
    dsimp [S]
    split
    · exact Pre.supp_ctbl _
    · exact countable_empty
  have ht : #(⋃ i, S i) ≤ #(Tags W) :=
    (mk_iUnion_le S).trans ((mul_le_mul' index_bound ((ciSup_le' hs).trans tags_inf)).trans
      (mul_eq_self tags_inf).le)
  have hn : ¬ IsCofinal (⋃ i, S i) := fun h =>
    stage_cof.not_ge ((Order.cof_le h).trans ht)
  obtain ⟨b, hb⟩ := not_isCofinal_iff.mp hn
  refine ⟨b, fun i d he a ha => WithTop.coe_lt_coe.mpr (hb a (mem_iUnion.mpr ⟨i, ?_⟩))⟩
  simpa [S, he] using ha

end
end Erdos1176.Flat
