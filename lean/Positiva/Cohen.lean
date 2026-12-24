module

public import Puente.Conservacion

@[expose] public section


/-!
# The order of the finite sequences of natural numbers of a model

Research development (Claude Opus 5.6). `Arb M P` lists what is used of the forcing notion: a length, one more
value, two compatible conditions are comparable, and countability. The finite sequences of an arbitrary model of ZFC,
with internal, possibly nonstandard, natural numbers, have this structure.
-/

namespace Positiva
open Puente OAI.PartitionConsistency

/-- What is used of the order of the finite sequences. -/
structure Arb (M P : Type) [SetModel M] [Cod M P] [Small M P] [Preorder P] where
  /-- the length -/
  len : P → Om M
  /-- one more value -/
  ap : P → Om M → P
  len_df : Df M len
  ap_df : Df M (fun z : P × Om M => ap z.1 z.2)
  ap_le : ∀ p n, ap p n ≤ p
  len_ap : ∀ p n, len (ap p n) = Om.succ (len p)
  len_mono : ∀ {p q : P}, q ≤ p → len p ≤ len q
  comp : ∀ {p q r : P}, r ≤ p → r ≤ q → len p ≤ len q → q ≤ p
  ap_inj : ∀ {p q : P} {n m : Om M}, ap p n ≤ ap q m → len p = len q → n = m
  ctb : Emb M P (Om M)
  ne : Nonempty P

section
variable {M : Type} [SetModel M]

/-- The lengths are unbounded below every condition. -/
theorem Arb.long {P : Type} [Cod M P] [Small M P] [Preorder P] [DfOrder M P] (A : Arb M P) (p : P) (m : Om M) :
    ∃ q, q ≤ p ∧ m ≤ A.len q := by
  have h1 := A.len_df
  refine Om.ind (p := fun m => ∃ q, q ≤ p ∧ m ≤ A.len q) (by fun_prop) ⟨p, le_rfl, Om.zero_le _⟩ ?_ m
  rintro m ⟨q, hq, hm⟩
  exact ⟨A.ap q Om.zero, (A.ap_le _ _).trans hq, by rw [A.len_ap]; exact Om.succ_le.2 (Om.lt_succ.2 hm)⟩

/-- The structure can be moved along an isomorphism of the model. -/
def Arb.transport {P P' : Type} [Cod M P] [Small M P] [Preorder P] [Cod M P'] [Small M P'] [Preorder P'] (A : Arb M P)
    {i : P → P'} {j : P' → P} (hi : Df M i) (hj : Df M j) (hij : ∀ x, i (j x) = x) (hji : ∀ p, j (i p) = p)
    (hle : ∀ p q, i p ≤ i q ↔ p ≤ q) : Arb M P' :=
  have hle' : ∀ {x y : P'}, x ≤ y ↔ j x ≤ j y := fun {x y} => by rw [← hle, hij, hij]
  { len := fun x => A.len (j x)
    ap := fun x n => i (A.ap (j x) n)
    len_df := A.len_df.comp hj
    ap_df := hi.comp (A.ap_df.comp (f := fun z : P' × Om M => (j z.1, z.2)) (by fun_prop))
    ap_le := fun x n => by rw [hle', hji]; exact A.ap_le _ _
    len_ap := fun x n => by rw [hji]; exact A.len_ap _ _
    len_mono := fun h => A.len_mono (hle'.1 h)
    comp := fun h1 h2 h3 => hle'.2 (A.comp (hle'.1 h1) (hle'.1 h2) h3)
    ap_inj := fun h1 h2 => A.ap_inj ((hle _ _).1 h1) h2
    ctb := Emb.trans ⟨j, hj, fun x y e => by rw [← hij x, e, hij]⟩ A.ctb
    ne := A.ne.map i }

/-! ## The finite sequences -/

variable (M) in
/-- The finite sequences of natural numbers of the model: a length, and a sequence which vanishes from there on. -/
abbrev Suc : Type := {p : Om M × Fn M (Om M) (Om M) // ∀ k, p.1 ≤ k → p.2 k = Om.zero}

instance : Fact (Df M (fun p : Om M × Fn M (Om M) (Om M) => ∀ k, p.1 ≤ k → p.2 k = Om.zero)) := ⟨by fun_prop⟩

/-- `q ≤ p` if `q` prolongs `p`. -/
instance : Preorder (Suc M) where
  le q p := p.1.1 ≤ q.1.1 ∧ ∀ k, k < p.1.1 → q.1.2 k = p.1.2 k
  le_refl p := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans p q r h1 h2 := ⟨h2.1.trans h1.1, fun k hk => (h1.2 k (hk.trans_le h2.1)).trans (h2.2 k hk)⟩

theorem suc_le {p q : Suc M} : q ≤ p ↔ p.1.1 ≤ q.1.1 ∧ ∀ k, k < p.1.1 → q.1.2 k = p.1.2 k := Iff.rfl

instance : DfOrder M (Suc M) where
  le' := by simp only [suc_le]; fun_prop

/-- One more value. -/
noncomputable def sap (p : Suc M) (n : Om M) : Suc M :=
  ⟨(Om.succ p.1.1, ⟨fun k => if k = p.1.1 then n else p.1.2 k, by fun_prop⟩), fun k hk => by
    have h1 : p.1.1 < k := Om.succ_le.1 hk
    change (if k = p.1.1 then n else p.1.2 k) = _
    rw [ite_eq_right h1.ne']; exact p.2 k h1.le⟩

theorem sap_len (p : Suc M) (n : Om M) : (sap p n).1.1 = Om.succ p.1.1 := rfl
theorem sap_last (p : Suc M) (n : Om M) : (sap p n).1.2 p.1.1 = n := ite_eq_left rfl
theorem sap_lt (p : Suc M) (n : Om M) {k : Om M} (hk : k < p.1.1) : (sap p n).1.2 k = p.1.2 k := ite_eq_right hk.ne

theorem sap_df : Df M (fun z : Suc M × Om M => sap z.1 z.2) := by
  refine Df.subMk (Df.pair (by fun_prop) (Df.lam ?_ _)) _
  fun_prop

/-- There are countably many finite sequences. -/
theorem suc_ctb : Emb M (Suc M) (Om M) := by
  obtain ⟨π, hπ, hπ'⟩ := (Sq.om (M := M)).emb
  obtain ⟨g, hg, _, gs⟩ := Om.rec_ex (M := M) (γ := Fn M (Om M) (Om M)) (α := Om M) (x₀ := fun _ => Om.zero)
    (F := fun s n a => π (a, s n)) (by fun_prop) (by fun_prop)
  have key : ∀ n, ∀ s s' : Fn M (Om M) (Om M), g s n = g s' n → ∀ k, k < n → s k = s' k := by
    refine Om.ind (p := fun n => ∀ s s' : Fn M (Om M) (Om M), g s n = g s' n → ∀ k, k < n → s k = s' k) ?_ ?_ ?_
    · have h1 : Df M (fun z : (Om M × Fn M (Om M) (Om M)) × Fn M (Om M) (Om M) => g z.1.2 z.1.1) :=
        hg.comp (f := fun z : (Om M × Fn M (Om M) (Om M)) × Fn M (Om M) (Om M) => (z.1.2, z.1.1)) (by fun_prop)
      have h2 : Df M (fun z : (Om M × Fn M (Om M) (Om M)) × Fn M (Om M) (Om M) => g z.2 z.1.1) :=
        hg.comp (f := fun z : (Om M × Fn M (Om M) (Om M)) × Fn M (Om M) (Om M) => (z.2, z.1.1)) (by fun_prop)
      fun_prop
    · intro s s' _ k hk; exact (Om.not_lt_zero k hk).elim
    · intro n ih s s' h k hk
      rw [gs, gs] at h
      have h := hπ' h
      rcases le_iff_lt_or_eq.1 (Om.lt_succ.1 hk) with hk | rfl
      · exact ih s s' (congrArg Prod.fst h) k hk
      · exact congrArg Prod.snd h
  refine ⟨fun p => π (p.1.1, g p.1.2 p.1.1), ?_, fun p q h => ?_⟩
  · have h1 : Df M (fun p : Suc M => g p.1.2 p.1.1) := hg.comp (f := fun p : Suc M => (p.1.2, p.1.1)) (by fun_prop)
    fun_prop
  · have h := hπ' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← h1] at h2
    refine Subtype.ext (Prod.ext h1 (Fn.ext' fun k => ?_))
    by_cases hk : k < p.1.1
    · exact key _ _ _ h2 k hk
    · rw [p.2 k (not_lt.1 hk), q.2 k (h1 ▸ not_lt.1 hk)]

variable (M) in
/-- **Cohen forcing** of the model. -/
noncomputable def cohen : Arb M (Suc M) where
  len p := p.1.1
  ap := sap
  len_df := by fun_prop
  ap_df := sap_df
  ap_le p n := ⟨(Om.lt_succ_self _).le, fun _ hk => sap_lt p n hk⟩
  len_ap := sap_len
  len_mono h := h.1
  comp h1 h2 h3 := ⟨h3, fun k hk => (h2.2 k (hk.trans_le h3)).symm.trans (h1.2 k hk)⟩
  ap_inj := fun {p q n m} h1 h2 => by
    have h2 : p.1.1 = q.1.1 := h2
    have h3 := h1.2 q.1.1 (Om.lt_succ_self _)
    rw [sap_last, ← h2, sap_last] at h3
    exact h3
  ctb := suc_ctb
  ne := ⟨⟨(Om.zero, ⟨fun _ => Om.zero, by fun_prop⟩), fun _ _ => rfl⟩⟩

end
end Positiva
