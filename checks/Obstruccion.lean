import Init
/- A local obstruction to adding the last row after the old column has
   been chosen. OpenAI Codex, #1176. This is not a counterexample to Lemma 7. -/
namespace LateFill
abbrev Label := Bool × Nat
def legal (old : Label → Label) (test : Label → Bool) (atTop : Label) : Prop :=
  ∀ u, old u = atTop → test u = atTop.1
theorem finite_stage (n : Nat) :
    ∃ z : Label, ∀ u : Label, u.2 < n → u = z → (!u.1) = z.1 := by
  refine ⟨(false,n), ?_⟩
  rintro _ h rfl
  exact False.elim (Nat.lt_irrefl n h)
theorem impossible : ¬ ∃ z, legal id (fun u => !u.1) z := by
  rintro ⟨⟨b,n⟩,h⟩
  have hh := h (b,n) rfl
  cases b <;> contradiction
#print axioms finite_stage
#print axioms impossible
end LateFill
