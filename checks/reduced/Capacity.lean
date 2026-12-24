import Erdos1176.Proof.Stage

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

private theorem cs_bound {X : Type} (hx : #X ≤ 𝔠) : #(CS X) ≤ 𝔠 := by
  let f : Option (ℕ → X) → CS X
    | none => ⟨∅, countable_empty⟩
    | some g => ⟨range g, countable_range g⟩
  have hf : Function.Surjective f := by
    rintro ⟨s, hs⟩
    rcases s.eq_empty_or_nonempty with h | h
    · subst s; exact ⟨none, rfl⟩
    obtain ⟨g, rfl⟩ := hs.exists_eq_range h
    exact ⟨some g, rfl⟩
  refine (mk_le_of_surjective hf).trans ?_
  rw [mk_option]
  have h : #(ℕ → X) ≤ 𝔠 := function_bound le_rfl (mk_nat.le) hx
  exact (add_le_add_left h 1).trans
    (add_eq_left aleph0_le_continuum (one_le_aleph0.trans aleph0_le_continuum)).le

theorem key_bound : #(CoverKey W) ≤ #(Tags W) := by
  rw [tags_eq]
  have hw : #W ≤ 𝔠 := tags_bound.trans_eq tags_eq
  have ht : #(ℕ → Tags W) ≤ 𝔠 := function_bound le_rfl mk_nat.le tags_eq.le
  have hn : #(Set ℕ) ≤ 𝔠 := by rw [mk_set, mk_nat]; exact le_rfl
  have hc : #(Bool × ℕ) ≤ 𝔠 := mk_le_aleph0.trans aleph0_le_continuum
  exact product_bound aleph0_le_continuum hw
    (product_bound aleph0_le_continuum (cs_bound (product_bound aleph0_le_continuum hw hw))
      (product_bound aleph0_le_continuum ht (cs_bound (product_bound aleph0_le_continuum hn
        (cs_bound (product_bound aleph0_le_continuum hw hc))))))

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
    (product_bound tags_inf tags_bound tags_bound)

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
