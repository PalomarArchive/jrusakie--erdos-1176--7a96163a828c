module

public import Erdos1176.Proof.Succ

@[expose] public section


/-!
# step 0, the limit step, and the iteration theorem
-/

open Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos1176.Flat

universe u v
variable {W : Type u} {K : Type v} [LinearOrder W] [LinearOrder K] [OmegaOne W] [WellFoundedLT K]
  [SuccOrder K] [NoMaxOrder K] {N : Names W K} {M : Fam W K}

theorem exists_rel_seq (hM : M.Closed N) : ∃ R : ℕ → Rel W K, M.rel = range R := hM.rel_ctbl.exists_eq_range hM.rel_ne

/-- Restrictions stay in `M`. -/
theorem res_mem (hM : M.Closed N) {p : Pre W K} (hp : p ∈ M.cond) {b : WithTop K} (hb : b ∈ M.lev) : p.res b ∈ M.cond := by
  obtain ⟨A, hA⟩ := hM.rel_ne
  obtain ⟨a, ha⟩ := hM.ord_ne
  obtain ⟨e, he, -⟩ := hM.cof
  have hR := hM.ctor .restr A hA A hA p hp p hp b hb b hb a ha default ∅ (by simp) (e 0) (he 0)
  obtain ⟨r, hr, h⟩ := hM.wit _ hR (e 0) (he 0) ⟨_, rfl⟩
  exact h ▸ hr

/-- Step 0: the generic ladder at `d`. -/
theorem good_zero' (hM : M.Closed N) {o : K} (ho : ∀ a, o ≤ a) {p : Pre W K} (hp : p ∈ M.cond) (hp0 : p ∈ Pos N o) :
    ∃ q, Good N M o q ∧ q ≤ p := by
  have hoM := hM.bot_mem o ho
  have hlo := Fam.coe_mem_lev hoM
  have hempty : ∀ {r : Pre W K}, r ∈ Pos N o → r.supp = ∅ := fun {r} hr =>
    eq_empty_of_forall_notMem fun a ha => absurd (WithTop.coe_lt_coe.1 (hr.1 a ha)) (not_lt.2 (ho a))
  obtain ⟨R, hR⟩ := exists_rel_seq hM
  have hRm : ∀ n, R n ∈ M.rel := fun n => hR ▸ mem_range_self n
  obtain ⟨e, he, hcof⟩ := hM.cof
  let St := {y : Pre W K × W // y.1 ∈ M.cond ∧ y.1 ∈ Pos N o ∧ y.2 < M.d}
  -- `y.2` bounds the earlier points of the ladder; the new point is `u`
  have step : ∀ (n : ℕ) (y : St), ∃ (y' : St) (u : W), y'.1.1 ≤ y.1.1 ∧ y.1.2 < u ∧ u ≤ y'.1.2 ∧ e n ≤ y'.1.2 ∧ e n ≤ y'.1.1.ht ∧
      ((∃ r ∈ Pos N o, r ≤ y.1.1 ∧ R n r M.d) → ∃ s ∈ M.cond, s ∈ Pos N o ∧ y'.1.1 ≤ s ∧ R n s u) := by
    rintro n ⟨⟨x, m⟩, hx, hxp, hm⟩
    have key : ∃ u, m < u ∧ u < M.d ∧ ∃ x' ∈ M.cond, x' ∈ Pos N o ∧ x' ≤ x ∧
        ((∃ r ∈ Pos N o, r ≤ x ∧ R n r M.d) → R n x' u) := by
      by_cases h : ∃ r ∈ Pos N o, r ≤ x ∧ R n r M.d
      · have hS := hM.ctor .sub (R n) (hRm n) (R n) (hRm n) x hx x hx _ hlo _ hlo o hoM default ∅ (by simp) (e 0) (he 0)
        obtain ⟨r, hr⟩ := h
        obtain ⟨u, hmu, hud, x', hx', h1, h2, h3⟩ := hM.refl _ hS ⟨r, hr⟩ m hm
        exact ⟨u, hmu, hud, x', hx', h1, h2, fun _ => h3⟩
      · obtain ⟨k, hk⟩ := hcof m hm
        exact ⟨e k, hk, he k, x, hx, hxp, le_rfl, fun h' => absurd h' h⟩
    obtain ⟨u, hmu, hud, x', hx', hxp', hxx, hhit⟩ := key
    have hH := hM.ctor .high (R n) (hRm n) (R n) (hRm n) x' hx' x' hx' _ hlo _ hlo o hoM default ∅ (by simp) (e n) (he n)
    obtain ⟨x₂, h1, h2, h3⟩ := exists_ht_lt hxp' (e n)
    obtain ⟨x'', hx'', h4, h5, h6⟩ := hM.wit _ hH _ (he n) ⟨x₂, h1, h2.trans (x'.le_res _), h3.le⟩
    rw [Pre.res_eq_self hxp'.1] at h5
    exact ⟨⟨(x'', max u (e n)), hx'', h4, max_lt hud (he n)⟩, u, h5.trans hxx, hmu, le_max_left _ _, le_max_right _ _, h6,
      fun h => ⟨x', hx', hxp', h5, hhit h⟩⟩
  choose f u hf1 hf2 hf3 hf4 hf5 hf6 using step
  obtain ⟨m₀, hm₀⟩ : ∃ m, m < M.d := ⟨e 0, he 0⟩
  let y : ℕ → St := fun n => Nat.rec ⟨(p, m₀), hp, hp0, hm₀⟩ (fun n y => f n y) n
  have hy : ∀ n, y (n + 1) = f n (y n) := fun n => rfl
  have hmono : Monotone fun n => (y n).1.2 := monotone_nat_of_le_succ fun n => by
    rw [hy]; exact (hf2 n (y n)).le.trans (hf3 n (y n))
  let w : ℕ → W := fun n => u n (y n)
  have hwd : ∀ n, w n < M.d := fun n => (hf3 n (y n)).trans_lt (f n (y n)).2.2.2
  have hfin : ∀ x < M.d, (range w ∩ Iic x).Finite := by
    intro x hx
    obtain ⟨k, hk⟩ := hcof x hx
    refine ((finite_Iic k).image w).subset ?_
    rintro _ ⟨⟨n, rfl⟩, hn⟩
    refine ⟨n, ?_, rfl⟩
    by_contra hnk
    have h1 : k + 1 ≤ n := Nat.succ_le_of_lt (not_le.1 hnk)
    have h2 : e k ≤ (y (k + 1)).1.2 := by rw [hy]; exact hf4 k (y k)
    exact absurd (hk.trans_le (h2.trans (hmono h1))) (not_lt.2 ((hf2 n (y n)).le.trans hn))
  obtain ⟨t, ht, hth, htl, htle, -⟩ := exists_fusion (N := N) (b := fun _ => (o : WithTop K)) (q := fun n => (y n).1.1)
    monotone_const (fun n => (y n).2.2.1) (fun n => (Pre.le_res_iff (y n).2.2.1.1).2 (by rw [hy]; exact hf1 n (y n)))
    (fun n => hM.ht_lt _ (y n).2.1)
    (fun x hx => by
      obtain ⟨k, hk⟩ := hcof x hx
      exact ⟨k + 1, hk.le.trans (by rw [hy]; exact hf5 k (y k))⟩)
    (range w) (by rintro _ ⟨n, rfl⟩; exact hwd n) hfin (Or.inr fun n => hempty (y n).2.2.1) (fun _ => le_rfl)
  refine ⟨t, ⟨ht, hth.ge, fun A hA ⟨r, hr, hrt, hAr⟩ => ?_⟩, htle 0⟩
  obtain ⟨n, rfl⟩ : A ∈ range R := hR ▸ hA
  obtain ⟨s, hs, hsp, hys, hAs⟩ := hf6 n (y n) ⟨r, hr, hrt.trans (htle n), hAr⟩
  exact ⟨w n, by rw [htl]; exact mem_range_self n, s, hs, hsp, (htle (n + 1)).trans (by rw [hy]; exact hys), hAs⟩

/-- What is proved by induction on the level `b`. -/
def Ext (N : Names W K) (M : Fam W K) (b : WithTop K) : Prop :=
  ∀ a ∈ M.ord, (a : WithTop K) ≤ b → ∀ q p, Good N M a q → p ∈ M.cond → p ∈ Pos N b → q ≤ p.res a →
    ∃ t, Good N M b t ∧ t.res a ≤ q ∧ t ≤ p

/-- A cofinal sequence in `M ∩ b`. -/
theorem exists_cofinal (hM : M.Closed N) {b : WithTop K} (hlim : ∀ a : K, (a : WithTop K) < b → ((Order.succ a : K) : WithTop K) < b)
    {a : K} (ha : a ∈ M.ord) (hab : (a : WithTop K) < b) : ∃ α : ℕ → K, α 0 = a ∧ Monotone α ∧ (∀ n, α n ∈ M.ord) ∧
      (∀ n, WithTop.some (α n) < b) ∧ ∀ a' ∈ M.ord, (a' : WithTop K) < b → ∃ n, a' < α n := by
  have hT : ({a' ∈ M.ord | (a' : WithTop K) < b}).Countable := hM.ord_ctbl.mono (sep_subset _ _)
  obtain ⟨g, hg⟩ := hT.exists_eq_range ⟨a, ha, hab⟩
  have hgT : ∀ n, g n ∈ M.ord ∧ (g n : WithTop K) < b := fun n => by
    have : g n ∈ {a' ∈ M.ord | (a' : WithTop K) < b} := hg ▸ mem_range_self n
    exact this
  let α : ℕ → K := fun n => Nat.rec a (fun n x => Order.succ (max x (g n))) n
  have hα : ∀ n, α (n + 1) = Order.succ (max (α n) (g n)) := fun n => rfl
  have hαT : ∀ n, α n ∈ M.ord ∧ WithTop.some (α n) < b := by
    intro n
    induction n with
    | zero => exact ⟨ha, hab⟩
    | succ n ih =>
      rw [hα]
      rcases max_choice (α n) (g n) with h | h <;> rw [h]
      · exact ⟨hM.succ_mem _ ih.1, hlim _ ih.2⟩
      · exact ⟨hM.succ_mem _ (hgT n).1, hlim _ (hgT n).2⟩
  refine ⟨α, rfl, monotone_nat_of_le_succ fun n => ?_, fun n => (hαT n).1, fun n => (hαT n).2, fun a' ha' hab' => ?_⟩
  · rw [hα]; exact (le_max_left _ _).trans (Order.le_succ _)
  · have : a' ∈ range g := hg ▸ ⟨ha', hab'⟩
    obtain ⟨n, rfl⟩ := this
    exact ⟨n + 1, by rw [hα]; exact (le_max_right _ _).trans_lt (Order.lt_succ _)⟩

/-- Limit step; `b = ⊤` is allowed. -/
theorem good_limit' (hM : M.Closed N) {b : WithTop K} (hb : b ∈ M.lev)
    (hlim : ∀ a : K, (a : WithTop K) < b → ((Order.succ a : K) : WithTop K) < b)
    (ih : ∀ a' ∈ M.ord, (a' : WithTop K) < b → Ext N M a')
    {a : K} (ha : a ∈ M.ord) (hab : (a : WithTop K) < b) {q p : Pre W K} (hq : Good N M a q)
    (hp : p ∈ M.cond) (hpb : p ∈ Pos N b) (hqp : q ≤ p.res a) :
    ∃ t, Good N M b t ∧ t.res a ≤ q ∧ t ≤ p := by
  obtain ⟨α, hα0, hαm, hαM, hαb, hαc⟩ := exists_cofinal hM hlim ha hab
  have hlα := fun n => Fam.coe_mem_lev (hαM n)
  obtain ⟨R, hR⟩ := exists_rel_seq hM
  have hRm : ∀ n, R n ∈ M.rel := fun n => hR ▸ mem_range_self n
  obtain ⟨e, he, -⟩ := hM.cof
  let St : ℕ → Type _ := fun n => {y : Pre W K × Pre W K // Good N M (α n) y.1 ∧ y.2 ∈ M.cond ∧ y.2 ∈ Pos N b ∧ y.1 ≤ y.2.res (α n)}
  have step : ∀ (n : ℕ) (y : St n), ∃ y' : St (n + 1), y'.1.1.res (α n) ≤ y.1.1 ∧ y.1.1.ht < y'.1.1.ht ∧ y'.1.2 ≤ y.1.2 ∧
      ((∃ t ∈ Pos N b, t ≤ y.1.2 ∧ t.res (α n) ≤ y.1.1 ∧ R n t M.d) →
        ∃ u ∈ y.1.1.lad M.d, ∃ s ∈ M.cond, s ∈ Pos N b ∧ y'.1.2 ≤ s ∧ R n s u) := by
    rintro n ⟨⟨g, x⟩, hg, hx, hxp, hgx⟩
    have key : ∃ x' ∈ M.cond, x' ∈ Pos N b ∧ x' ≤ x ∧ g ≤ x'.res (α n) ∧
        ((∃ t ∈ Pos N b, t ≤ x ∧ t.res (α n) ≤ g ∧ R n t M.d) → ∃ u ∈ g.lad M.d, R n x' u) := by
      by_cases h : ∃ t ∈ Pos N b, t ≤ x ∧ t.res (α n) ≤ g ∧ R n t M.d
      · obtain ⟨t, ht, htx, htg, hAt⟩ := h
        have hL := hM.ctor .lim (R n) (hRm n) (R n) (hRm n) x hx x hx _ (hlα n) _ hb a ha default ∅ (by simp) (e 0) (he 0)
        obtain ⟨u, hu, s, hs, -, hgs, -, t', ht', htx', hst', hAt'⟩ :=
          hg.2.2 _ hL ⟨t.res (α n), Pos.res ht _, htg, Pos.res ht _, t, ht, htx, le_rfl, hAt⟩
        have hud : u < M.d := g.lad_lt _ hu
        have hP := hM.ctor .limpick (R n) (hRm n) (R n) (hRm n) x hx s hs _ (hlα n) _ hb a ha default ∅ (by simp) (e 0) (he 0)
        obtain ⟨x', hx', h1, h2, h3, h4⟩ := hM.wit _ hP u hud ⟨t', ht', htx', hst', hAt'⟩
        exact ⟨x', hx', h1, h2, hgs.trans h3, fun _ => ⟨u, hu, h4⟩⟩
      · exact ⟨x, hx, hxp, le_rfl, hgx, fun h' => absurd h' h⟩
    obtain ⟨x', hx', hxp', hxx, hgx', hhit⟩ := key
    have hle : (α n : WithTop K) ≤ α (n + 1) := WithTop.coe_le_coe.2 (hαm n.le_succ)
    obtain ⟨g₁, hg₁, hg₁g, hg₁x⟩ := ih (α (n + 1)) (hαM _) (hαb _) (α n) (hαM n) hle g (x'.res (α (n + 1))) hg
      (res_mem hM hx' (hlα _)) (Pos.res hxp' _) (by rw [Pre.res_res _ hle]; exact hgx')
    obtain ⟨g₂, hg₂, hg₂g, hg₂h⟩ := exists_ht_lt hg₁.1 g.ht
    refine ⟨⟨(g₂, x'), hg₁.mono hg₂ hg₂g, hx', hxp', hg₂g.trans hg₁x⟩, (Pre.res_mono hg₂g _).trans hg₁g, hg₂h, hxx, fun h => ?_⟩
    obtain ⟨u, hu, hAu⟩ := hhit h
    exact ⟨u, hu, x', hx', hxp', le_rfl, hAu⟩
  choose f hf1 hf2 hf3 hf4 using step
  let y : ∀ n, St n := fun n => Nat.rec (motive := St) ⟨(q, p), by rw [hα0]; exact hq, hp, hpb, by rw [hα0]; exact hqp⟩ (fun n y => f n y) n
  have hy : ∀ n, y (n + 1) = f n (y n) := fun n => rfl
  have hbel : ∀ n, (y n).1.1 ∈ Pos N (α n) := fun n => (y n).2.1.1
  have hres : ∀ n, (y (n + 1)).1.1.res (α n) ≤ (y n).1.1 := fun n => by rw [hy]; exact hf1 n (y n)
  have hgmono : ∀ {n k : ℕ}, n ≤ k → (y k).1.1 ≤ (y n).1.1 :=
    fun h => seq_res_le (b := fun n => (α n : WithTop K)) (q := fun n => (y n).1.1) (fun n => (hbel n).1) hres h
  have hxmono : ∀ {n k : ℕ}, n ≤ k → (y k).1.2 ≤ (y n).1.2 := by
    intro n k h
    induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => rw [hy]; exact (hf3 k (y k)).trans ih
  obtain ⟨δ, hδ1, hδ2⟩ := exists_sup fun n => (y n).1.1.ht
  obtain ⟨t, ht, hth, -, htle, htsupp⟩ := exists_fusion (N := N) (b := fun n => (α n : WithTop K)) (q := fun n => (y n).1.1)
    (fun n k h => WithTop.coe_le_coe.2 (hαm h)) hbel hres
    hδ1 hδ2 ∅ (empty_subset _) (by simp) (Or.inl rfl) (fun n => (hαb n).le)
  have hq0 : t ≤ q := htle 0
  have htx : ∀ n, t ≤ (y n).1.2 := by
    intro n
    have hgx := fun k => (y k).2.2.2.2
    have key : ∀ a' ∈ (y n).1.2.supp, ∃ k, n ≤ k ∧ (a' : WithTop K) < α k ∧ a' ∈ (y k).1.2.supp := by
      intro a' ha'
      obtain ⟨k, hk⟩ := hαc a' (hM.supp_sub _ (y n).2.2.1 ha') ((y n).2.2.2.1.1 a' ha')
      exact ⟨max n k, le_max_left _ _, WithTop.coe_lt_coe.2 (hk.trans_le (hαm (le_max_right n k))),
        (hxmono (le_max_left n k)).2.2.1 ha'⟩
    have h0 := (htle n).trans (hgx n)
    refine ⟨h0.1, h0.2.1, fun a' ha' => ?_, fun a' ha' v hv => ?_⟩
    · obtain ⟨k, -, hk, hk'⟩ := key a' ha'
      exact ((htle k).trans (hgx k)).2.2.1 ⟨hk', hk⟩
    · obtain ⟨k, hnk, hk, hk'⟩ := key a' ha'
      have hv' : v ≤ (y k).1.2.ht := hv.trans (hxmono hnk).1
      rw [((htle k).trans (hgx k)).2.2.2 a' ⟨hk', hk⟩ v hv', Pre.res_col hk]
      exact (hxmono hnk).2.2.2 a' ha' v hv
  refine ⟨t, ⟨ht, hq.2.1.trans hq0.1, fun A hA ⟨r, hr, hrt, hAr⟩ => ?_⟩, (Pre.le_res_iff hq.1.1).2 hq0, htx 0⟩
  obtain ⟨n, rfl⟩ : A ∈ range R := hR ▸ hA
  obtain ⟨u, hu, s, hs, hsp, hxs, hAs⟩ := hf4 n (y n)
    ⟨r, hr, hrt.trans (htx n), (Pre.le_res_iff (hbel n).1).2 (hrt.trans (htle n)), hAr⟩
  refine ⟨u, ?_, s, hs, hsp, (htx (n + 1)).trans (by rw [hy]; exact hxs), hAs⟩
  rw [(htle n).2.1 M.d (y n).2.1.2.1]; exact hu

/-- The iteration theorem, by induction on the level. -/
theorem ext_all (hM : M.Closed N) (b : WithTop K) : b ∈ M.lev → Ext N M b := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
  intro hb a ha hab q p hq hp hpb hqp
  rcases lt_or_eq_of_le hab with hlt | rfl
  swap
  · refine ⟨q, hq, ?_, ?_⟩
    · rw [Pre.res_eq_self hq.1.1]
    · rwa [Pre.res_eq_self hpb.1] at hqp
  have ih' : ∀ a' ∈ M.ord, (a' : WithTop K) < b → Ext N M a' := fun a' ha' h => ih _ h (Fam.coe_mem_lev ha')
  by_cases hs : ∃ k : K, b = ((Order.succ k : K) : WithTop K)
  · obtain ⟨k, rfl⟩ := hs
    have hkM : Order.succ k ∈ M.ord := by
      rcases hb with h | ⟨k', hk', h⟩
      · exact absurd h WithTop.coe_ne_top
      · exact WithTop.coe_injective h ▸ hk'
    have hk := hM.pred_mem k hkM
    have hak : (a : WithTop K) ≤ k := WithTop.coe_le_coe.2 (Order.lt_succ_iff.1 (WithTop.coe_lt_coe.1 hlt))
    obtain ⟨t₁, h1, h2, h3⟩ := ih' k hk (coe_lt_succ k) a ha hak q (p.res k) hq (res_mem hM hp (Fam.coe_mem_lev hk)) (Pos.res hpb _)
      (by rw [Pre.res_res _ hak]; exact hqp)
    obtain ⟨t, h4, h5, h6⟩ := good_succ' hM hk h1 hp hpb h3
    refine ⟨t, h4, ?_, h6⟩
    have := Pre.res_mono h5 a
    rw [Pre.res_res _ hak] at this
    exact this.trans h2
  · refine good_limit' hM hb (fun a' ha' => ?_) ih' ha hlt hq hp hpb hqp
    refine lt_of_le_of_ne ?_ fun h => hs ⟨a', h.symm⟩
    cases b with
    | top => exact le_top
    | coe b => exact WithTop.coe_le_coe.2 (Order.succ_le_of_lt (WithTop.coe_lt_coe.1 ha'))

/-- Below every condition of `M` there is a good condition. -/
theorem good_top' (hM : M.Closed N) {o : K} (ho : ∀ a, o ≤ a) {p : Pre W K} (hp : p ∈ M.cond) (hpt : p ∈ Pos N ⊤) :
    ∃ q, Good N M ⊤ q ∧ q ≤ p := by
  have hoM := hM.bot_mem o ho
  obtain ⟨q, hq, hqp⟩ := good_zero' hM ho (res_mem hM hp (Fam.coe_mem_lev hoM)) (Pos.res hpt _)
  obtain ⟨t, ht, -, htp⟩ := ext_all hM ⊤ (Or.inl rfl) o hoM le_top q p hq hp hpt hqp
  exact ⟨t, ht, htp⟩

end Erdos1176.Flat
