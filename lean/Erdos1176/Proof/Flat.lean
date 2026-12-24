module

public import Mathlib

@[expose] public section


/-!
# the flat forcing for Problem 1176

See the accompanying proof guide.
`W` plays the role of `ω₁`, `K` is the (well-ordered) index set of the iteration.
-/

open Set
set_option linter.unusedSectionVars false

namespace Erdos1176.Flat

universe u v

/-! ## The countable ordinals -/

/-- `W` is a copy of `ω₁`: an uncountable well-order with countable initial segments. -/
class OmegaOne (W : Type u) [LinearOrder W] : Prop where
  wf : WellFoundedLT W
  countable_Iic : ∀ v : W, (Iic v).Countable
  uncountable : Uncountable W

attribute [instance] OmegaOne.wf

section OmegaOne
variable {W : Type u} [LinearOrder W] [OmegaOne W]

theorem exists_gt_of_countable {s : Set W} (hs : s.Countable) : ∃ v, ∀ w ∈ s, w < v := by
  by_contra h
  push Not at h
  have huniv : (univ : Set W) ⊆ ⋃ w ∈ s, Iic w := fun v _ => by
    obtain ⟨w, hw, hvw⟩ := h v
    exact mem_biUnion hw hvw
  have hc : (univ : Set W).Countable :=
    (hs.biUnion fun w _ => OmegaOne.countable_Iic w).mono huniv
  have := OmegaOne.uncountable (W := W)
  exact not_countable_univ hc

/-- The strict supremum of a sequence. -/
theorem exists_sup (h : ℕ → W) : ∃ d, (∀ n, h n < d) ∧ ∀ e < d, ∃ n, e ≤ h n := by
  have hne : {d | ∀ n, h n < d}.Nonempty := by
    obtain ⟨v, hv⟩ := exists_gt_of_countable (countable_range h)
    exact ⟨v, fun n => hv _ (mem_range_self n)⟩
  refine ⟨wellFounded_lt.min _ hne, wellFounded_lt.min_mem _ hne, fun e he => ?_⟩
  by_contra hn
  push Not at hn
  exact wellFounded_lt.not_lt_min _ (show e ∈ {d | ∀ n, h n < d} from hn) he

end OmegaOne

/-! ## Preconditions -/

/-- A flat precondition: a countable ladder system together with countably many countable partial
functions into `Bool × ℕ`. -/
@[ext] structure Pre (W : Type u) (K : Type v) [LinearOrder W] where
  /-- the height -/
  ht : W
  /-- the ladders; `u ∈ lad v` means that `uv` is an edge of the graph, and `u < v` -/
  lad : W → Set W
  /-- the support -/
  supp : Set K
  /-- the partial partitions -/
  col : K → W → Bool × ℕ
  lad_lt : ∀ v, lad v ⊆ Iio v
  lad_fin : ∀ v, ∀ e < v, (lad v ∩ Iic e).Finite
  lad_out : ∀ v, ht < v → lad v = ∅
  supp_ctbl : supp.Countable
  col_out : ∀ a v, (a ∉ supp ∨ ht < v) → col a v = default

variable {W : Type u} {K : Type v} [LinearOrder W] [LinearOrder K]

namespace Pre

/-- `q ≤ p`: `q` extends `p`. -/
instance : PartialOrder (Pre W K) where
  le q p := p.ht ≤ q.ht ∧ (∀ v ≤ p.ht, q.lad v = p.lad v) ∧ p.supp ⊆ q.supp ∧
    ∀ a ∈ p.supp, ∀ v ≤ p.ht, q.col a v = p.col a v
  le_refl p := ⟨le_rfl, fun _ _ => rfl, Subset.rfl, fun _ _ _ _ => rfl⟩
  le_trans r q p h h' := ⟨h'.1.trans h.1, fun v hv => (h.2.1 v (hv.trans h'.1)).trans (h'.2.1 v hv),
    h'.2.2.1.trans h.2.2.1,
    fun a ha v hv => (h.2.2.2 a (h'.2.2.1 ha) v (hv.trans h'.1)).trans (h'.2.2.2 a ha v hv)⟩
  le_antisymm p q h h' := by
    have hht : p.ht = q.ht := le_antisymm h'.1 h.1
    have hs : p.supp = q.supp := Subset.antisymm h'.2.2.1 h.2.2.1
    refine Pre.ext hht (funext fun v => ?_) hs (funext₂ fun a v => ?_)
    · rcases le_or_gt v q.ht with hv | hv
      · exact h.2.1 v hv
      · rw [q.lad_out v hv, p.lad_out v (hht ▸ hv)]
    · by_cases hc : a ∈ q.supp ∧ v ≤ q.ht
      · exact h.2.2.2 a hc.1 v hc.2
      · have hc' : a ∉ q.supp ∨ q.ht < v := by
          rcases not_and_or.1 hc with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (not_le.1 h1)
        rw [q.col_out a v hc', p.col_out a v (by rwa [hs, hht])]

theorem le_def {q p : Pre W K} : q ≤ p ↔ p.ht ≤ q.ht ∧ (∀ v ≤ p.ht, q.lad v = p.lad v) ∧
    p.supp ⊆ q.supp ∧ ∀ a ∈ p.supp, ∀ v ≤ p.ht, q.col a v = p.col a v := Iff.rfl

/-- All coordinates of `p` are below the level `b`. -/
def Below (p : Pre W K) (b : WithTop K) : Prop := ∀ a ∈ p.supp, (a : WithTop K) < b

open Classical in
/-- The restriction `p|b`. -/
noncomputable def res (p : Pre W K) (b : WithTop K) : Pre W K where
  ht := p.ht
  lad := p.lad
  supp := {a ∈ p.supp | (a : WithTop K) < b}
  col a v := if (a : WithTop K) < b then p.col a v else default
  lad_lt := p.lad_lt
  lad_fin := p.lad_fin
  lad_out := p.lad_out
  supp_ctbl := p.supp_ctbl.mono (sep_subset _ _)
  col_out a v h := by
    split_ifs with hab
    · exact p.col_out a v (h.imp_left fun h1 h2 => h1 ⟨h2, hab⟩)
    · rfl

theorem res_col {p : Pre W K} {b : WithTop K} {a : K} (h : (a : WithTop K) < b) :
    (p.res b).col a = p.col a := by
  funext v; simp [res, h]

theorem mem_supp_res {p : Pre W K} {b : WithTop K} {a : K} :
    a ∈ (p.res b).supp ↔ a ∈ p.supp ∧ (a : WithTop K) < b := Iff.rfl

theorem below_res (p : Pre W K) (b : WithTop K) : (p.res b).Below b := fun _ h => h.2

theorem Below.mono {p : Pre W K} {b c : WithTop K} (h : p.Below b) (hbc : b ≤ c) : p.Below c :=
  fun a ha => (h a ha).trans_le hbc

theorem below_top (p : Pre W K) : p.Below ⊤ := fun a _ => WithTop.coe_lt_top a

theorem le_res (p : Pre W K) (b : WithTop K) : p ≤ p.res b :=
  ⟨le_rfl, fun _ _ => rfl, sep_subset _ _, fun a ha v _ => by rw [res_col ha.2]⟩

theorem res_eq_self {p : Pre W K} {b : WithTop K} (h : p.Below b) : p.res b = p := by
  refine Pre.ext rfl rfl (Subset.antisymm (sep_subset _ _) fun a ha => ⟨ha, h a ha⟩)
    (funext₂ fun a v => ?_)
  by_cases hab : (a : WithTop K) < b
  · rw [res_col hab]
  · have ha : a ∉ p.supp := fun ha => hab (h a ha)
    rw [p.col_out a v (Or.inl ha), (p.res b).col_out a v (Or.inl fun h => ha h.1)]

theorem res_mono {q p : Pre W K} (h : q ≤ p) (b : WithTop K) : q.res b ≤ p.res b :=
  ⟨h.1, h.2.1, fun _ ha => ⟨h.2.2.1 ha.1, ha.2⟩, fun a ha v hv => by
    rw [res_col ha.2, res_col ha.2]; exact h.2.2.2 a ha.1 v hv⟩

theorem res_res (p : Pre W K) {b c : WithTop K} (h : b ≤ c) : (p.res c).res b = p.res b := by
  refine Pre.ext rfl rfl (Set.ext fun a => ?_) (funext fun a => ?_)
  · simp only [mem_supp_res]
    exact ⟨fun h1 => ⟨h1.1.1, h1.2⟩, fun h1 => ⟨⟨h1.1, h1.2.trans_le h⟩, h1.2⟩⟩
  · by_cases hab : (a : WithTop K) < b
    · rw [res_col hab, res_col hab, res_col (hab.trans_le h)]
    · funext v
      rw [((p.res c).res b).col_out a v (Or.inl fun h => hab h.2),
        (p.res b).col_out a v (Or.inl fun h => hab h.2)]

theorem le_res_iff {q p : Pre W K} {b : WithTop K} (hp : p.Below b) : q.res b ≤ p ↔ q ≤ p := by
  constructor
  · exact fun h => (q.le_res b).trans h
  · intro h
    have := res_mono h b
    rwa [res_eq_self hp] at this

end Pre

/-! ## Forcing about names of pairs, and legality -/

/-- Two order tests on the cone of p. True means R is dense below p.
False means no extension of p in C satisfies R. For R closed under
strengthening these express that the generic filter meets R or avoids R,
respectively. The order tests themselves require no closure of R. -/
def Frc (C : Set (Pre W K)) (R : Pre W K → Prop) (p : Pre W K) : Bool → Prop
  | false => ∀ r ∈ C, r ≤ p → ¬ R r
  | true => ∀ r ∈ C, r ≤ p → ∃ r' ∈ C, r' ≤ r ∧ R r'

theorem Frc.mono {C : Set (Pre W K)} {R : Pre W K → Prop} {p q : Pre W K} {i : Bool}
    (h : Frc C R p i) (hq : q ≤ p) : Frc C R q i := by
  cases i
  · exact fun r hr hrq => h r hr (hrq.trans hq)
  · exact fun r hr hrq => h r hr (hrq.trans hq)

theorem Frc.dense (C : Set (Pre W K)) (R : Pre W K → Prop) {p : Pre W K} (hp : p ∈ C) :
    ∃ q ∈ C, q ≤ p ∧ ∃ i, Frc C R q i := by
  by_cases h : Frc C R p true
  · exact ⟨p, hp, le_rfl, true, h⟩
  · simp only [Frc] at h
    push Not at h
    obtain ⟨r, hr, hrp, h⟩ := h
    exact ⟨r, hr, hrp, false, fun r' hr' hle hR => h r' hr' hle hR⟩

theorem Frc.unique {C : Set (Pre W K)} {R : Pre W K → Prop} {p : Pre W K} (hp : p ∈ C) {i j : Bool}
    (hi : Frc C R p i) (hj : Frc C R p j) : i = j := by
  cases i <;> cases j <;> try rfl
  · obtain ⟨r, hr, hle, hR⟩ := hj p hp le_rfl
    exact absurd hR (hi r hr hle)
  · obtain ⟨r, hr, hle, hR⟩ := hi p hp le_rfl
    exact absurd hR (hj r hr hle)

/-- `N a r u v` is read: `r` puts the pair `(u,v)` into the set `Z_a`. An arbitrary relation. -/
abbrev Names (W : Type u) (K : Type v) [LinearOrder W] := K → Pre W K → W → W → Prop

/-- The coordinate `a` of `p` is a legal partial partition: inside a piece with first index `i`
every edge `uv` passes the order test `Frc` for `N a · u v` at `p|a` with bit `i`.
For arbitrary N this is just the displayed order test. The recursion is on `a`; the conditions of `P_a` are those with support below
`a` that are legal at all their coordinates. -/
def LegalAt [WellFoundedLT K] (N : Names W K) (a : K) (p : Pre W K) : Prop :=
  ∀ v ≤ p.ht, ∀ u ∈ p.lad v, p.col a u = p.col a v →
    Frc {r | r.Below a ∧ ∀ a' (_ : a' < a), a' ∈ r.supp → LegalAt N a' r}
      (fun r => N a r u v) (p.res a) (p.col a v).1
termination_by (wellFounded_lt (α := K)).wrap a
decreasing_by assumption

variable [WellFoundedLT K]

/-- The forcing notion `P_b`. -/
def Pos (N : Names W K) (b : WithTop K) : Set (Pre W K) :=
  {r | r.Below b ∧ ∀ a ∈ r.supp, LegalAt N a r}

theorem legalAt_iff {N : Names W K} {a : K} {p : Pre W K} :
    LegalAt N a p ↔ ∀ v ≤ p.ht, ∀ u ∈ p.lad v, p.col a u = p.col a v →
      Frc (Pos N a) (fun r => N a r u v) (p.res a) (p.col a v).1 := by
  have : {r : Pre W K | r.Below a ∧ ∀ a' (_ : a' < a), a' ∈ r.supp → LegalAt N a' r} = Pos N a := by
    ext r
    exact ⟨fun h => ⟨h.1, fun a' ha' => h.2 a' (WithTop.coe_lt_coe.1 (h.1 a' ha')) ha'⟩,
      fun h => ⟨h.1, fun a' _ ha' => h.2 a' ha'⟩⟩
  rw [LegalAt, this]

variable {N : Names W K}

theorem legalAt_congr {a : K} {p q : Pre W K} (h1 : p.ht = q.ht) (h2 : p.lad = q.lad)
    (h3 : p.col a = q.col a) (h4 : p.res a = q.res a) : LegalAt N a p ↔ LegalAt N a q := by
  rw [legalAt_iff, legalAt_iff, h1, h2, h3, h4]

theorem Pos.mono {b c : WithTop K} (h : b ≤ c) : Pos N b ⊆ Pos N c :=
  fun _ hp => ⟨hp.1.mono h, hp.2⟩

/-- L1. -/
theorem Pos.res {p : Pre W K} {c : WithTop K} (hp : p ∈ Pos N c) (b : WithTop K) :
    p.res b ∈ Pos N b := by
  refine ⟨p.below_res b, fun a ha => ?_⟩
  refine (legalAt_congr (p := p.res b) (q := p) rfl rfl (Pre.res_col ha.2) ?_).2 (hp.2 a ha.1)
  exact p.res_res ha.2.le

end Erdos1176.Flat
