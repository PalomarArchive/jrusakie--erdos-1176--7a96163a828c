module

public import Erdos1176.Proof.Fusion

@[expose] public section


/-!
# The closed families and the preserved property `Good`

The three steps of the iteration theorem are in `Succ.lean` and `Steps.lean`, the existence of closed families and Fact 1 in
`Closed.lean`.
-/

open Set
set_option linter.unusedSectionVars false

namespace Erdos1176.Flat

universe u v
variable {W : Type u} {K : Type v} [LinearOrder W] [LinearOrder K] [OmegaOne W] [WellFoundedLT K]

/-! ## Density, heights, countably many decisions (L4) -/

section dense
variable {N : Names W K}

theorem exists_ht_lt {b : WithTop K} {q : Pre W K} (hq : q ∈ Pos N b) (e : W) :
    ∃ r ∈ Pos N b, r ≤ q ∧ e < r.ht := by
  -- raise the ladder part with empty ladders, then amalgamate
  obtain ⟨d, hd⟩ := exists_gt_of_countable (W := W) (s := {e, q.ht}) (by simp)
  have he : e < d := hd e (by simp)
  have hqd : q.ht < d := hd q.ht (by simp)
  let l : Pre W K :=
    { ht := d, lad := q.lad, supp := ∅, col := fun _ _ => default, lad_lt := q.lad_lt, lad_fin := q.lad_fin
      lad_out := fun v hv => q.lad_out v (hqd.trans hv), supp_ctbl := countable_empty, col_out := fun _ _ _ => rfl }
  have hS : q.supp.Countable := q.supp_ctbl
  let t := ext l q.supp hS q.ht q.col (fun _ => default)
  have hres : ∀ a : K, t.res a ≤ q.res a := by
    intro a
    refine ⟨hqd.le, fun _ _ => rfl, fun a' ha' => ⟨Or.inr ha'.1, ha'.2⟩, fun a' ha' v hv => ?_⟩
    rw [Pre.res_col ha'.2, Pre.res_col ha'.2]
    exact ext_col_low ha'.1 hqd.le hv
  have hle : t ≤ q := ⟨hqd.le, fun _ _ => rfl, fun a ha => Or.inr ha,
    fun a ha v hv => ext_col_low ha hqd.le hv⟩
  refine ⟨t, ⟨fun a ha => hq.1 a (ha.resolve_left (notMem_empty a)), fun a ha => ?_⟩, hle, he⟩
  have ha' : a ∈ q.supp := ha.resolve_left (notMem_empty a)
  have hq' := legalAt_iff.1 (hq.2 a ha')
  rw [legalAt_iff]
  intro v hv u hu huv
  have hv : v ≤ l.ht := hv
  have hu' : u < v := l.lad_lt v hu
  rcases le_or_gt v q.ht with hve | hve
  · rw [ext_col_low ha' hqd.le hve, ext_col_low ha' hqd.le (hu'.le.trans hve)] at huv
    rw [ext_col_low ha' hqd.le hve]
    exact (hq' v hve u hu huv).mono (hres a)
  · exact absurd (show u ∈ q.lad v from hu) (by rw [q.lad_out v hve]; exact notMem_empty u)

/-- L4. Countably many hereditary dense requirements can be met by one condition. -/
theorem exists_forall_of_dense {b : WithTop K} {q : Pre W K} (hq : q ∈ Pos N b)
    (D : ℕ → Set (Pre W K)) (hD : ∀ n, ∀ r ∈ D n, ∀ r' ∈ Pos N b, r' ≤ r → r' ∈ D n)
    (hd : ∀ n, ∀ r ∈ Pos N b, r ≤ q → ∃ r' ∈ Pos N b, r' ≤ r ∧ r' ∈ D n) :
    ∃ t ∈ Pos N b, t ≤ q ∧ ∀ n, t ∈ D n := by
  have step : ∀ (n : ℕ) (r : {r : Pre W K // r ∈ Pos N b ∧ r ≤ q}),
      ∃ r' : {r : Pre W K // r ∈ Pos N b ∧ r ≤ q}, r'.1 ≤ r.1 ∧ r.1.ht < r'.1.ht ∧ r'.1 ∈ D n := by
    intro n r
    obtain ⟨r1, h1, h1r, h1D⟩ := hd n r.1 r.2.1 r.2.2
    obtain ⟨r2, h2, h2r, h2h⟩ := exists_ht_lt h1 r1.ht
    exact ⟨⟨r2, h2, h2r.trans (h1r.trans r.2.2)⟩, h2r.trans h1r, h1r.1.trans_lt h2h, hD n r1 h1D r2 h2 h2r⟩
  choose f hf1 hf2 hf3 using step
  let s : ℕ → {r : Pre W K // r ∈ Pos N b ∧ r ≤ q} := fun n =>
    Nat.rec ⟨q, hq, le_rfl⟩ (fun n r => f n r) n
  have hs : ∀ n, s (n + 1) = f n (s n) := fun n => rfl
  obtain ⟨d, hd1, hd2⟩ := exists_sup fun n => (s n).1.ht
  obtain ⟨t, ht, -, -, htle, -⟩ := exists_fusion (N := N) (b := fun _ => b) (q := fun n => (s n).1)
    monotone_const (fun n => (s n).2.1)
    (fun n => (Pre.le_res_iff (s n).2.1.1).2 (by rw [hs]; exact hf1 n (s n))) hd1 hd2 ∅
    (empty_subset _) (by simp) (Or.inl rfl) (fun _ => le_rfl)
  refine ⟨t, ht, htle 0, fun n => hD n _ ?_ t ht (htle (n + 1))⟩
  rw [hs]; exact hf3 n (s n)

end dense

/-! ## The countable closed family `M` -/

/-- Relations between conditions and countable ordinals: "`A r v`" is read "`r` forces `v ∈ Ẏ`". -/
abbrev Rel (W : Type u) (K : Type v) [LinearOrder W] := Pre W K → W → Prop

/-- The constructors of relations used in the proof; `M` has to be closed under them. -/
inductive Ctor | sub | dec | both | above | amalg | addc | restr | high | hit | closed | pick | lim | limpick
  deriving DecidableEq

/-- `t` avoids the colour `z` at the points of `F`, at the coordinate `a`. -/
def Avoid (a : K) (z : Bool × ℕ) (F : Finset W) (t : Pre W K) : Prop := ∀ w ∈ F, w ≤ t.ht → t.col a w ≠ z

/-- Parameters: relations `A A'`, conditions `p s`, levels `b c` and a coordinate `a`, a colour `z`, a finite set `F` and a point `x`. -/
def Ctor.rel (N : Names W K) (A A' : Rel W K) (p s : Pre W K) (b c : WithTop K) (a : K) (z : Bool × ℕ) (F : Finset W) (x : W) :
    Ctor → Rel W K
  | sub => fun r v => r ∈ Pos N b ∧ r ≤ p ∧ A r v
  | dec => fun r _ => r ∈ Pos N b ∧ (r ≤ s ∨ ∀ r' ∈ Pos N b, r' ≤ r → ¬ r' ≤ s)
  | both => fun r v => r ∈ Pos N b ∧ (∃ t ∈ Pos N b, r ≤ t ∧ A t v) ∧ ∃ t ∈ Pos N b, r ≤ t ∧ A' t v
  | above => fun t v => t ∈ Pos N b ∧ s ≤ t ∧ A t v
  | amalg => fun t _ => t ∈ Pos N c ∧ t ≤ p ∧ t.res a = s ∧ t.ht = s.ht ∧ ∀ v, p.ht < v → v ≤ t.ht → t.col a v ≠ z
  | addc => fun t _ => t ∈ Pos N c ∧ t ≤ p ∧ a ∈ t.supp ∧ t.res a = p.res a
  | restr => fun t _ => t = p.res b
  | high => fun r _ => r ∈ Pos N b ∧ r ≤ p.res b ∧ x ≤ r.ht
  | hit => fun r v => r ∈ Pos N a ∧ ∀ F : Finset W, v ∉ F → (∀ w ∈ F, p.ht < w) → ∀ r' ∈ Pos N a, r' ≤ r →
      ∃ t ∈ Pos N c, t ≤ p ∧ t.res a ≤ r' ∧ Avoid a z F t ∧ A t v
  | closed => fun r _ => r ∈ Pos N a ∧ ∀ F : Finset W, x ∉ F → (∀ w ∈ F, p.ht < w ∧ w ≤ r.ht) →
      ∃ t ∈ Pos N c, t ≤ p ∧ r ≤ t.res a ∧ Avoid a z F t ∧ A t x
  | pick => fun t v => t ∈ Pos N c ∧ t ≤ p ∧ s ≤ t.res a ∧ Avoid a z F t ∧ A t v
  | lim => fun r v => r ∈ Pos N b ∧ ∃ t ∈ Pos N c, t ≤ p ∧ r ≤ t.res b ∧ A t v
  | limpick => fun t v => t ∈ Pos N c ∧ t ≤ p ∧ s ≤ t.res b ∧ A t v

/-- A countable family of conditions, coordinates and relations, with trace `d` on `W`. -/
structure Fam (W : Type u) (K : Type v) [LinearOrder W] where
  cond : Set (Pre W K)
  ord : Set K
  rel : Set (Rel W K)
  d : W

/-- The levels of `M`. -/
def Fam.lev (M : Fam W K) : Set (WithTop K) := insert ⊤ ((↑) '' M.ord)

/-- `M` is closed: this replaces "countable elementary submodel of `H(θ)`". -/
structure Fam.Closed [SuccOrder K] (N : Names W K) (M : Fam W K) : Prop where
  rel_ctbl : M.rel.Countable
  rel_ne : M.rel.Nonempty
  ord_ne : M.ord.Nonempty
  ord_ctbl : M.ord.Countable
  cond_ctbl : M.cond.Countable
  /-- `d` is a limit of countable cofinality -/
  cof : ∃ e : ℕ → W, (∀ n, e n < M.d) ∧ ∀ x < M.d, ∃ n, x < e n
  ht_lt : ∀ p ∈ M.cond, p.ht < M.d
  supp_sub : ∀ p ∈ M.cond, p.supp ⊆ M.ord
  succ_mem : ∀ a ∈ M.ord, Order.succ a ∈ M.ord
  pred_mem : ∀ a, Order.succ a ∈ M.ord → a ∈ M.ord
  bot_mem : ∀ a, (∀ b, a ≤ b) → a ∈ M.ord
  /-- witnesses can be found in `M` -/
  wit : ∀ A ∈ M.rel, ∀ v < M.d, (∃ r, A r v) → ∃ r ∈ M.cond, A r v
  /-- reflection at `d` -/
  refl : ∀ A ∈ M.rel, (∃ r, A r M.d) → ∀ e < M.d, ∃ u, e < u ∧ u < M.d ∧ ∃ r ∈ M.cond, A r u
  ctor : ∀ k : Ctor, ∀ A ∈ M.rel, ∀ A' ∈ M.rel, ∀ p ∈ M.cond, ∀ s ∈ M.cond, ∀ b ∈ M.lev, ∀ c ∈ M.lev, ∀ a ∈ M.ord, ∀ z,
    ∀ F : Finset W, ↑F ⊆ Iio M.d → ∀ x < M.d, k.rel N A A' p s b c a z F x ∈ M.rel

/-! ## The preserved property -/

/-- The property that is preserved. It contains the genericity of `q` over `M`, and says that the
ladder at `d` meets every set of `M[G_b]` that contains `d`. -/
def Good (N : Names W K) (M : Fam W K) (b : WithTop K) (q : Pre W K) : Prop :=
  q ∈ Pos N b ∧ M.d ≤ q.ht ∧ ∀ A ∈ M.rel, (∃ r ∈ Pos N b, r ≤ q ∧ A r M.d) →
    ∃ u ∈ q.lad M.d, ∃ s ∈ M.cond, s ∈ Pos N b ∧ q ≤ s ∧ A s u

section good
variable [SuccOrder K] {N : Names W K} {M : Fam W K} {b : WithTop K} {q : Pre W K}

theorem Good.mono (h : Good N M b q) {r : Pre W K} (hr : r ∈ Pos N b) (hrq : r ≤ q) : Good N M b r := by
  refine ⟨hr, h.2.1.trans hrq.1, fun A hA ⟨r', hr', hle, hAr⟩ => ?_⟩
  obtain ⟨u, hu, s, hs, hsb, hqs, hAs⟩ := h.2.2 A hA ⟨r', hr', hle.trans hrq, hAr⟩
  exact ⟨u, by rwa [hrq.2.1 M.d h.2.1], s, hs, hsb, hrq.trans hqs, hAs⟩

/-- A good condition decides every condition of `M`. -/
theorem Good.le_of_le (h : Good N M b q) (hM : M.Closed N) (hb : b ∈ M.lev) (hA : M.rel.Nonempty) (ho : M.ord.Nonempty)
    {s : Pre W K} (hs : s ∈ M.cond) {r : Pre W K} (hr : r ∈ Pos N b) (hrq : r ≤ q) (hrs : r ≤ s) : q ≤ s := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨a, ha⟩ := ho
  obtain ⟨e, he, -⟩ := hM.cof
  have hR := hM.ctor .dec A hA A hA s hs s hs b hb b hb a ha default ∅ (by simp) (e 0) (he 0)
  obtain ⟨u, -, t, -, -, hqt, ht, h1 | h1⟩ := h.2.2 _ hR ⟨r, hr, hrq, hr, Or.inl hrs⟩
  · exact hqt.trans h1
  · exact absurd hrs (h1 r hr (hrq.trans hqt))

/-- Step (b) of the main lemma: the choice of the index `i`. `c u` is the truth value of `(u,d) ∈ Z_a`. -/
theorem Good.exists_index (h : Good N M b q) (hM : M.Closed N) (hb : b ∈ M.lev) (hne : M.rel.Nonempty) (ho : M.ord.Nonempty)
    (c : W → Bool) : ∃ q' ∈ Pos N b, q' ≤ q ∧ ∃ i : Bool, ∀ A ∈ M.rel, ∀ r ∈ Pos N b, r ≤ q' → A r M.d →
      ∃ u ∈ q.lad M.d, c u = i ∧ ∃ s ∈ M.cond, s ∈ Pos N b ∧ r ≤ s ∧ A s u := by
  by_contra hcon
  push Not at hcon
  obtain ⟨A₀, hA₀, r₀, hr₀, hr₀q, hA₀r, h₀⟩ := hcon q h.1 le_rfl false
  obtain ⟨A₁, hA₁, r₁, hr₁, hr₁r₀, hA₁r, h₁⟩ := hcon r₀ hr₀ hr₀q true
  obtain ⟨a, ha⟩ := ho
  obtain ⟨e, he, -⟩ := hM.cof
  have hg₀ := h.mono hr₀ hr₀q
  have hg₁ := h.mono hr₁ (hr₁r₀.trans hr₀q)
  obtain ⟨A, hA⟩ := hne
  by_cases hp : M.cond.Nonempty
  · obtain ⟨p, hp⟩ := hp
    have hR := hM.ctor .both A₀ hA₀ A₁ hA₁ p hp p hp b hb b hb a ha default ∅ (by simp) (e 0) (he 0)
    obtain ⟨u, hu, s, hs, hsb, hrs, -, ⟨s₀, hs₀, hss₀, hAs₀⟩, s₁, hs₁, hss₁, hAs₁⟩ :=
      hg₁.2.2 _ hR ⟨r₁, hr₁, le_rfl, hr₁, ⟨r₀, hr₀, hr₁r₀, hA₀r⟩, r₁, hr₁, le_rfl, hA₁r⟩
    have hlad : r₁.lad M.d = q.lad M.d := (hr₁r₀.trans hr₀q).2.1 M.d h.2.1
    rw [hlad] at hu
    have hud : u < M.d := q.lad_lt M.d hu
    have hR₀ := hM.ctor .above A₀ hA₀ A₀ hA₀ p hp s hs b hb b hb a ha default ∅ (by simp) (e 0) (he 0)
    have hR₁ := hM.ctor .above A₁ hA₁ A₁ hA₁ p hp s hs b hb b hb a ha default ∅ (by simp) (e 0) (he 0)
    obtain ⟨t₀, ht₀, ht₀b, hst₀, hAt₀⟩ := hM.wit _ hR₀ u hud ⟨s₀, hs₀, hss₀, hAs₀⟩
    obtain ⟨t₁, ht₁, ht₁b, hst₁, hAt₁⟩ := hM.wit _ hR₁ u hud ⟨s₁, hs₁, hss₁, hAs₁⟩
    cases hcu : c u with
    | false =>
      exact h₀ u hu hcu t₀ ht₀ ht₀b
        (hg₀.le_of_le hM hb ⟨A, hA⟩ ⟨a, ha⟩ ht₀ hr₁ hr₁r₀ (hrs.trans hst₀)) hAt₀
    | true => exact h₁ u hu hcu t₁ ht₁ ht₁b (hrs.trans hst₁) hAt₁
  · obtain ⟨u, -, s, hs, -⟩ := h.2.2 A₀ hA₀ ⟨r₀, hr₀, hr₀q, hA₀r⟩
    exact hp ⟨s, hs⟩

end good

end Erdos1176.Flat
