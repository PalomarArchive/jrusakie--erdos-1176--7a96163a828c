module

public import Erdos1176.Proof.Good

@[expose] public section


/-!
# the successor step, i.e. the Main Lemma
-/

open Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos1176.Flat

universe u v
variable {W : Type u} {K : Type v} [LinearOrder W] [LinearOrder K] [OmegaOne W] [WellFoundedLT K]
  [SuccOrder K] [NoMaxOrder K] {N : Names W K} {M : Fam W K}

theorem Fam.coe_mem_lev {a : K} (ha : a ∈ M.ord) : (a : WithTop K) ∈ M.lev := Or.inr ⟨a, ha, rfl⟩

theorem coe_lt_succ (a : K) : (a : WithTop K) < ((Order.succ a : K) : WithTop K) :=
  WithTop.coe_lt_coe.2 (Order.lt_succ a)

theorem countable_finset_Iic (e : W) : {F : Finset W | ↑F ⊆ Iic e}.Countable := by
  have h : (Iic e).Countable := OmegaOne.countable_Iic e
  have h2 := Set.countable_ofPred_finite_subset h
  refine (h2.preimage (f := fun F : Finset W => (F : Set W)) Finset.coe_injective).mono ?_
  intro F hF
  exact ⟨F.finite_toSet, hF⟩

/-- Densely many conditions are closed with respect to a hit. -/
theorem exists_isClosed {A A' : Rel W K} {x s₀ : Pre W K} {b₀ : WithTop K} {a : K} {z : Bool × ℕ} {F₀ : Finset W} {x₀ : W}
    {s : Pre W K} {u : W} (hs : Ctor.rel N A A' x s₀ b₀ (Order.succ a : K) a z F₀ x₀ .hit s u) {g : Pre W K} (hg : g ∈ Pos N a) (hgs : g ≤ s) :
    ∃ r ∈ Pos N a, r ≤ g ∧ ∀ F : Finset W, u ∉ F → (∀ w ∈ F, x.ht < w ∧ w ≤ r.ht) →
      ∃ t ∈ Pos N (Order.succ a : K), t ≤ x ∧ r ≤ t.res a ∧ Avoid a z F t ∧ A t u := by
  have step : ∀ r : {r : Pre W K // r ∈ Pos N a ∧ r ≤ g}, ∃ r' : {r : Pre W K // r ∈ Pos N a ∧ r ≤ g},
      r'.1 ≤ r.1 ∧ r.1.ht < r'.1.ht ∧ ∀ F : Finset W, ↑F ⊆ Iic r.1.ht → u ∉ F → (∀ w ∈ F, x.ht < w) →
        ∃ t ∈ Pos N (Order.succ a : K), t ≤ x ∧ r'.1 ≤ t.res a ∧ Avoid a z F t ∧ A t u := by
    rintro ⟨r, hr, hrg⟩
    obtain ⟨E, hE⟩ := (countable_finset_Iic r.ht).exists_eq_range ⟨∅, by simp⟩
    obtain ⟨r1, h1, h1r, h1D⟩ := exists_forall_of_dense hr
      (fun n => {r' | u ∉ E n → (∀ w ∈ E n, x.ht < w) → ∃ t ∈ Pos N (Order.succ a : K), t ≤ x ∧ r' ≤ t.res a ∧
        Avoid a z (E n) t ∧ A t u})
      (fun n r' h r'' _ hle h3 h4 => by
        obtain ⟨t, ht, htx, hrt, hav, hA⟩ := h h3 h4
        exact ⟨t, ht, htx, hle.trans hrt, hav, hA⟩)
      (fun n r' hr' hle => by
        by_cases h3 : u ∉ E n ∧ ∀ w ∈ E n, x.ht < w
        · obtain ⟨t, ht, htx, htr, hav, hA⟩ := hs.2 (E n) h3.1 h3.2 r' hr' (hle.trans (hrg.trans hgs))
          exact ⟨t.res a, Pos.res ht a, htr, fun _ _ => ⟨t, ht, htx, le_rfl, hav, hA⟩⟩
        · exact ⟨r', hr', le_rfl, fun h4 h5 => absurd ⟨h4, h5⟩ h3⟩)
    obtain ⟨r2, h2, h2r, h2h⟩ := exists_ht_lt h1 r1.ht
    refine ⟨⟨r2, h2, h2r.trans (h1r.trans hrg)⟩, h2r.trans h1r, h1r.1.trans_lt h2h, fun F hF huF hxF => ?_⟩
    have hF' : F ∈ range E := hE ▸ hF
    obtain ⟨n, rfl⟩ := hF'
    obtain ⟨t, ht, htx, hrt, hav, hA⟩ := h1D n huF hxF
    exact ⟨t, ht, htx, h2r.trans hrt, hav, hA⟩
  choose f hf1 hf2 hf3 using step
  let r : ℕ → {r : Pre W K // r ∈ Pos N a ∧ r ≤ g} := fun n => Nat.rec ⟨g, hg, le_rfl⟩ (fun _ r => f r) n
  have hr : ∀ n, r (n + 1) = f (r n) := fun n => rfl
  obtain ⟨d, hd1, hd2⟩ := exists_sup fun n => (r n).1.ht
  obtain ⟨t, ht, hth, -, htle, -⟩ := exists_fusion (N := N) (b := fun _ => (a : WithTop K)) (q := fun n => (r n).1)
    monotone_const (fun n => (r n).2.1)
    (fun n => (Pre.le_res_iff (r n).2.1.1).2 (by rw [hr]; exact hf1 (r n))) hd1 hd2 ∅
    (empty_subset _) (by simp) (Or.inl rfl) (fun _ => le_rfl)
  refine ⟨t, ht, (htle 0).trans (r 0).2.2, fun F huF hxF => ?_⟩
  have hmono : Monotone fun n => (r n).1.ht := monotone_nat_of_le_succ fun n => by rw [hr]; exact (hf2 (r n)).le
  have hex : ∃ n, ∀ w ∈ F.erase d, w ≤ (r n).1.ht := by
    have : ∀ G : Finset W, (∀ w ∈ G, w < d) → ∃ n, ∀ w ∈ G, w ≤ (r n).1.ht := by
      intro G
      induction G using Finset.induction_on with
      | empty => exact fun _ => ⟨0, by simp⟩
      | insert y G _ ih =>
        intro h
        obtain ⟨n, hn⟩ := ih fun w hw => h w (Finset.mem_insert_of_mem hw)
        obtain ⟨m, hm⟩ := hd2 y (h y (Finset.mem_insert_self _ _))
        refine ⟨max n m, fun w hw => ?_⟩
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact hm.trans (hmono (le_max_right n m))
        · exact (hn w hw).trans (hmono (le_max_left n m))
    refine this _ fun w hw => ?_
    have h := (hxF w (Finset.mem_of_mem_erase hw)).2
    rw [hth] at h
    exact lt_of_le_of_ne h (Finset.ne_of_mem_erase hw)
  obtain ⟨n, hn⟩ := hex
  obtain ⟨t', ht', htx, hrt, hav, hA⟩ := hf3 (r n) (F.erase d) (fun w hw => hn w hw)
    (fun h => huF (Finset.mem_of_mem_erase h)) (fun w hw => (hxF w (Finset.mem_of_mem_erase hw)).1)
  refine ⟨t', ht', htx, ((htle (n + 1)).trans (by rw [hr])).trans hrt, fun w hw hwt => ?_, hA⟩
  refine hav w (Finset.mem_erase.2 ⟨?_, hw⟩) hwt
  rintro rfl
  have h1 : t'.ht ≤ (r (n + 1)).1.ht := by rw [hr]; exact hrt.1
  exact absurd (hwt.trans h1) (not_le.2 (hd1 (n + 1)))

section step
variable (hM : M.Closed N) {a : K} (ha : a ∈ M.ord)
include hM ha

/-- Heights can be raised inside `M`, along a good condition, avoiding a colour. -/
theorem raise_in_M {g x : Pre W K} (hg : Good N M a g) (hx : x ∈ M.cond) (hxp : x ∈ Pos N (Order.succ a : K))
    (hax : a ∈ x.supp) (hgx : g ≤ x.res a) {e : W} (he : e < M.d) (z : Bool × ℕ) :
    ∃ t ∈ M.cond, t ∈ Pos N (Order.succ a : K) ∧ t ≤ x ∧ g ≤ t.res a ∧ e ≤ t.ht ∧
      ∀ v, x.ht < v → v ≤ t.ht → t.col a v ≠ z := by
  obtain ⟨A, hA⟩ := hM.rel_ne
  have hla := Fam.coe_mem_lev ha
  have hls := Fam.coe_mem_lev (hM.succ_mem a ha)
  have hR := hM.ctor .high A hA A hA x hx x hx _ hla _ hls a ha z ∅ (by simp) e he
  obtain ⟨u, -, s, hs, -, hgs, hsp, hsx, hes⟩ := hg.2.2 _ hR ⟨g, hg.1, le_rfl, hg.1, hgx, he.le.trans hg.2.1⟩
  have hR' := hM.ctor .amalg A hA A hA x hx s hs _ hla _ hls a ha z ∅ (by simp) e he
  obtain ⟨t, ht, htx, hts, hth, hav⟩ := exists_amalgam (coe_lt_succ a).le hxp hsp hsx (fun _ => z)
  obtain ⟨t', ht', h1, h2, h3, h4, h5⟩ := hM.wit _ hR' e he
    ⟨t, ht, htx, hts, hth, fun v hv hv' => hav a hax le_rfl v hv (hth ▸ hv')⟩
  exact ⟨t', ht', h1, h2, by rw [h3]; exact hgs, by rw [h4]; exact hes, h5⟩

/-- Case 1 of the main construction. -/
theorem step_hit {g x : Pre W K} (hg : Good N M a g) (hx : x ∈ M.cond)
    (hgx : g ≤ x.res a) {A : Rel W K} (hA : A ∈ M.rel) {z : Bool × ℕ} {u : W} (hu : u < M.d)
    {s s₀ : Pre W K} {b₀ : WithTop K} {F₀ : Finset W} {x₀ : W} {A' : Rel W K}
    (hgs : g ≤ s) (hs : Ctor.rel N A A' x s₀ b₀ (Order.succ a : K) a z F₀ x₀ .hit s u)
    {Bad : Set W} (hBad : ∀ e < M.d, (Bad ∩ Iic e).Finite) (huB : u ∉ Bad)
    (hav : ∀ w ∈ Bad, w ≤ x.ht → x.col a w ≠ z) (hax : a ∈ x.supp) :
    ∃ t ∈ M.cond, t ∈ Pos N (Order.succ a : K) ∧ t ≤ x ∧ g ≤ t.res a ∧ A t u ∧ ∀ w ∈ Bad, w ≤ t.ht → t.col a w ≠ z := by
  have hla := Fam.coe_mem_lev ha
  have hls := Fam.coe_mem_lev (hM.succ_mem a ha)
  obtain ⟨r, hr, hrg, hrc⟩ := exists_isClosed hs hg.1 hgs
  have hR := hM.ctor .closed A hA A hA x hx x hx _ hla _ hls a ha z ∅ (by simp) u hu
  obtain ⟨-, -, s', hs', -, hgs', -, hsc⟩ := hg.2.2 _ hR ⟨r, hr, hrg, hr, hrc⟩
  have hfin : ((Bad ∩ Iic s'.ht) \ Iic x.ht).Finite := (hBad _ (hM.ht_lt s' hs')).sdiff
  let F : Finset W := hfin.toFinset
  have hF : ∀ w, w ∈ F ↔ (w ∈ Bad ∧ w ≤ s'.ht) ∧ x.ht < w := fun w => by simp [F]
  have hFd : (F : Set W) ⊆ Iio M.d := fun w hw => ((hF w).1 hw).1.2.trans_lt (hM.ht_lt s' hs')
  obtain ⟨t, ht, htx, hst, hAv, hAt⟩ := hsc F (fun h => huB ((hF u).1 h).1.1) fun w hw => ⟨((hF w).1 hw).2, ((hF w).1 hw).1.2⟩
  have hR' := hM.ctor .pick A hA A hA x hx s' hs' _ hla _ hls a ha z F hFd u hu
  obtain ⟨t', ht', h1, h2, h3, h4, h5⟩ := hM.wit _ hR' u hu ⟨t, ht, htx, hst, hAv, hAt⟩
  refine ⟨t', ht', h1, h2, hgs'.trans h3, h5, fun w hw hwt => ?_⟩
  rcases le_or_gt w x.ht with hwx | hwx
  · rw [h2.2.2.2 a hax w hwx]; exact hav w hw hwx
  · exact h4 w ((hF w).2 ⟨⟨hw, hwt.trans h3.1⟩, hwx⟩) hwt

/-- One step of the main construction, for the relation `A`. `L` is the ladder at `d`. -/
theorem main_step {q₂ : Pre W K} (hq₂ : Good N M a q₂) {L Bad : Set W} {z : Bool × ℕ} (hLd : L ⊆ Iio M.d)
    (hBad : ∀ e < M.d, (Bad ∩ Iic e).Finite)
    (hidx : ∀ A ∈ M.rel, ∀ r ∈ Pos N a, r ≤ q₂ → A r M.d → ∃ u ∈ L, u ∉ Bad ∧ ∃ s ∈ M.cond, s ∈ Pos N a ∧ r ≤ s ∧ A s u)
    {A : Rel W K} (hA : A ∈ M.rel) {e : W} (he : e < M.d) {g x : Pre W K} (hg : g ∈ Pos N a) (hgq : g ≤ q₂)
    (hx : x ∈ M.cond) (hxp : x ∈ Pos N (Order.succ a : K)) (hax : a ∈ x.supp) (hgx : g ≤ x.res a)
    (hav : ∀ w ∈ Bad, w ≤ x.ht → x.col a w ≠ z) :
    ∃ g' x', g' ∈ Pos N a ∧ g' ≤ g ∧ g.ht < g'.ht ∧ x' ∈ M.cond ∧ x' ∈ Pos N (Order.succ a : K) ∧ x' ≤ x ∧ g' ≤ x'.res a ∧
      (∀ w ∈ Bad, w ≤ x'.ht → x'.col a w ≠ z) ∧ e ≤ x'.ht ∧
      ((∃ u ∈ L, ∃ s ∈ M.cond, s ∈ Pos N (Order.succ a : K) ∧ x' ≤ s ∧ A s u) ∨
        ∃ F : Finset W, M.d ∉ F ∧ (∀ w ∈ F, x.ht < w ∧ w ≤ g'.ht) ∧ (∀ w ∈ F, w < M.d → w ≤ x'.ht ∧ x'.col a w ≠ z) ∧
          ∀ t ∈ Pos N (Order.succ a : K), t ≤ x → t.res a ≤ g' → Avoid a z F t → ¬ A t M.d) := by
  have hla := Fam.coe_mem_lev ha
  have hls := Fam.coe_mem_lev (hM.succ_mem a ha)
  have hR := hM.ctor .hit A hA A hA x hx x hx _ hla _ hls a ha z ∅ (by simp) e he
  by_cases hhit : ∃ r ∈ Pos N a, r ≤ g ∧ Ctor.rel N A A x x (a : WithTop K) (Order.succ a : K) a z ∅ e .hit r M.d
  · obtain ⟨r, hr, hrg, hrh⟩ := hhit
    obtain ⟨u, huL, huB, s, hs, -, hrs, hsu⟩ := hidx _ hR r hr (hrg.trans hgq) hrh
    have hrG : Good N M a r := hq₂.mono hr (hrg.trans hgq)
    obtain ⟨t, ht, htp, htx, hrt, hAt, htav⟩ :=
      step_hit hM ha hrG hx (hrg.trans hgx) hA (hLd huL) hrs hsu hBad huB hav hax
    have hat : a ∈ t.supp := htx.2.2.1 hax
    obtain ⟨x', hx', hxp', hxt, hrx, hex, hxav⟩ := raise_in_M hM ha hrG ht htp hat hrt he z
    obtain ⟨g', hg', hgr, hgh⟩ := exists_ht_lt hr r.ht
    refine ⟨g', x', hg', hgr.trans hrg, hrg.1.trans_lt hgh, hx', hxp', hxt.trans htx, hgr.trans hrx, fun w hw hwx => ?_, hex,
      Or.inl ⟨u, huL, t, ht, htp, hxt, hAt⟩⟩
    rcases le_or_gt w t.ht with hwt | hwt
    · rw [hxt.2.2.2 a hat w hwt]; exact htav w hw hwt
    · exact hxav w hwt hwx
  · have h1 : ¬ Ctor.rel N A A x x (a : WithTop K) (Order.succ a : K) a z ∅ e .hit g M.d := fun h => hhit ⟨g, hg, le_rfl, h⟩
    simp only [Ctor.rel, not_and] at h1
    have h2 := h1 hg
    push Not at h2
    obtain ⟨F, hdF, hxF, r', hr', hrg', hno⟩ := h2
    obtain ⟨m, hm⟩ := exists_gt_of_countable (W := W) (F.finite_toSet.countable.insert g.ht)
    obtain ⟨g', hg', hgr, hgh⟩ := exists_ht_lt hr' m
    have hgG : Good N M a g' := hq₂.mono hg' (hgr.trans (hrg'.trans hgq))
    -- a point below `d` above `F ∩ [0,d)` and `e`
    have hex : ∃ e' < M.d, e ≤ e' ∧ ∀ w ∈ F, w < M.d → w ≤ e' := by
      by_cases hne : (insert e (F.filter (· < M.d))).Nonempty
      · refine ⟨(insert e (F.filter (· < M.d))).max' hne, ?_, ?_, fun w hw hwd => ?_⟩
        · rw [Finset.max'_lt_iff]
          intro y hy
          rcases Finset.mem_insert.1 hy with rfl | hy
          · exact he
          · exact (Finset.mem_filter.1 hy).2
        · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
        · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hw, hwd⟩))
      · exact absurd ⟨e, Finset.mem_insert_self _ _⟩ hne
    obtain ⟨e', he', hee, hFe⟩ := hex
    have hgx' : g' ≤ x.res a := hgr.trans (hrg'.trans hgx)
    obtain ⟨x', hx', hxp', hxt, hrx, hex, hxav⟩ := raise_in_M hM ha hgG hx hxp hax hgx' he' z
    refine ⟨g', x', hg', hgr.trans hrg', (hm g.ht (mem_insert _ _)).trans hgh, hx', hxp', hxt, hrx, fun w hw hwx => ?_, hee.trans hex,
      Or.inr ⟨F, hdF, fun w hw => ⟨hxF w hw, (hm w (mem_insert_of_mem _ hw)).le.trans hgh.le⟩,
        fun w hw hwd => ⟨(hFe w hw hwd).trans hex, hxav w (hxF w hw) ((hFe w hw hwd).trans hex)⟩,
        fun t ht htx htg hAv => hno t ht htx (htg.trans hgr) hAv⟩⟩
    rcases le_or_gt w x.ht with hwt | hwt
    · rw [hxt.2.2.2 a hax w hwt]; exact hav w hw hwt
    · exact hxav w hwt hwx

/-- The coordinate `a` can be added to the support inside `M`. -/
theorem add_coord {p : Pre W K} (hp : p ∈ M.cond) (hpa : p ∈ Pos N (Order.succ a : K)) :
    ∃ x ∈ M.cond, x ∈ Pos N (Order.succ a : K) ∧ x ≤ p ∧ a ∈ x.supp ∧ x.res a = p.res a := by
  obtain ⟨A, hA⟩ := hM.rel_ne
  obtain ⟨e, he, -⟩ := hM.cof
  have hR := hM.ctor .addc A hA A hA p hp p hp _ (Fam.coe_mem_lev ha) _ (Fam.coe_mem_lev (hM.succ_mem a ha)) a ha default ∅
    (by simp) (e 0) (he 0)
  refine hM.wit _ hR (e 0) (he 0) ?_
  by_cases hap : a ∈ p.supp
  · exact ⟨p, hpa, le_rfl, hap, rfl⟩
  have hb : p.Below a := fun a' ha' => by
    have h1 := Order.lt_succ_iff.1 (WithTop.coe_lt_coe.1 (hpa.1 a' ha'))
    exact WithTop.coe_lt_coe.2 (lt_of_le_of_ne h1 fun h => hap (h ▸ ha'))
  have hpp : p ∈ Pos N a := ⟨hb, hpa.2⟩
  have hne : (univ : Set W).Nonempty := ⟨p.ht, trivial⟩
  let m := wellFounded_lt.min (univ : Set W) hne
  have hm : ∀ v, m ≤ v := fun v => not_lt.1 (wellFounded_lt.not_lt_min _ (mem_univ v))
  have hSb : ∀ a' ∈ ({a} : Set K), (a : WithTop K) ≤ a' := fun a' h => by rw [mem_singleton_iff.1 h]
  have hres := ext_res (q := p) (S := {a}) (hS := countable_singleton a) (e := m) (f := fun _ _ => default)
    (z := fun _ => default) hb hSb
  refine ⟨ext p {a} (countable_singleton a) m (fun _ _ => default) (fun _ => default), ?_, ?_, Or.inr rfl, ?_⟩
  · refine ext_mem hpp (coe_lt_succ a).le hSb (fun a' h => by rw [mem_singleton_iff.1 h]; exact coe_lt_succ a) (hm _) ?_
    intro a' _ v hv u hu _
    exact absurd (p.lad_lt v hu) (not_lt.2 (hv.trans (hm u)))
  · refine ⟨le_rfl, fun _ _ => rfl, fun _ h => Or.inl h, fun a' ha' v _ => ?_⟩
    have hne : a' ∉ ({a} : Set K) := fun h => hap (by rw [← mem_singleton_iff.1 h]; exact ha')
    rw [ext_col_old hne]
  · rw [hres, Pre.res_eq_self hb]

/-- **The Main Lemma** (successor step). -/
theorem good_succ' {q p : Pre W K} (hq : Good N M a q) (hp : p ∈ M.cond) (hpa : p ∈ Pos N (Order.succ a : K))
    (hqp : q ≤ p.res a) : ∃ t, Good N M (Order.succ a : K) t ∧ t.res a ≤ q ∧ t ≤ p := by
  have hla := Fam.coe_mem_lev ha
  -- (a) decide the pairs `(u,d)`
  obtain ⟨E, hE⟩ := (OmegaOne.countable_Iic M.d).exists_eq_range ⟨M.d, le_rfl⟩
  obtain ⟨q₁, hq₁, hq₁q, hdec⟩ := exists_forall_of_dense hq.1 (fun n => {r | ∃ i, Frc (Pos N a) (fun r => N a r (E n) M.d) r i})
    (fun n r ⟨i, hi⟩ r' _ hle => ⟨i, hi.mono hle⟩)
    (fun n r hr _ => by
      obtain ⟨r', hr', hle, h⟩ := Frc.dense (Pos N a) (fun r => N a r (E n) M.d) hr
      exact ⟨r', hr', hle, h⟩)
  have hdec' : ∀ u : W, ∃ i, u ≤ M.d → Frc (Pos N a) (fun r => N a r u M.d) q₁ i := by
    intro u
    by_cases hu : u ≤ M.d
    · have : u ∈ range E := hE ▸ hu
      obtain ⟨n, rfl⟩ := this
      obtain ⟨i, hi⟩ := hdec n
      exact ⟨i, fun _ => hi⟩
    · exact ⟨true, fun h => absurd h hu⟩
  choose c hc using hdec'
  have hq₁G := hq.mono hq₁ hq₁q
  -- (b) choose the index
  obtain ⟨q₂, hq₂, hq₂q, i, hidx⟩ := hq₁G.exists_index hM hla hM.rel_ne ⟨a, ha⟩ c
  have hq₂G := hq₁G.mono hq₂ hq₂q
  set L := q.lad M.d with hL
  have hL₁ : q₁.lad M.d = L := hq₁q.2.1 M.d hq.2.1
  have hL₂ : q₂.lad M.d = L := (hq₂q.2.1 M.d hq₁G.2.1).trans hL₁
  have hLd : L ⊆ Iio M.d := q.lad_lt M.d
  set Bad : Set W := {u ∈ L | c u ≠ i} with hBaddef
  have hBad : ∀ e < M.d, (Bad ∩ Iic e).Finite := fun e he =>
    (q.lad_fin M.d e he).subset (inter_subset_inter_left _ (sep_subset _ _))
  -- the coordinate `a`, and (c) the choice of `m`
  obtain ⟨x₀, hx₀, hx₀p, hx₀le, hax₀, hx₀r⟩ := add_coord hM ha hp hpa
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ w ∈ Bad, w ≤ x₀.ht → x₀.col a w ≠ (i, m) := by
    have hfin : ((fun w => (x₀.col a w).2) '' (Bad ∩ Iic x₀.ht)).Finite := (hBad _ (hM.ht_lt x₀ hx₀)).image _
    obtain ⟨m, hm⟩ := hfin.exists_notMem
    exact ⟨m, fun w hw hwx h => hm ⟨w, ⟨hw, hwx⟩, congrArg Prod.snd h⟩⟩
  set z : Bool × ℕ := (i, m) with hz
  -- (d) the construction
  obtain ⟨R, hR⟩ := hM.rel_ctbl.exists_eq_range hM.rel_ne
  have hRm : ∀ n, R n ∈ M.rel := fun n => hR ▸ mem_range_self n
  obtain ⟨e, he, hcof⟩ := hM.cof
  let St := {y : Pre W K × Pre W K // y.1 ∈ Pos N a ∧ y.1 ≤ q₂ ∧ y.2 ∈ M.cond ∧ y.2 ∈ Pos N (Order.succ a : K) ∧ a ∈ y.2.supp ∧
    y.1 ≤ y.2.res a ∧ ∀ w ∈ Bad, w ≤ y.2.ht → y.2.col a w ≠ z}
  have step : ∀ (n : ℕ) (y : St), ∃ y' : St, y'.1.1 ≤ y.1.1 ∧ y.1.1.ht < y'.1.1.ht ∧ y'.1.2 ≤ y.1.2 ∧ e n ≤ y'.1.2.ht ∧
      ((∃ u ∈ L, ∃ s ∈ M.cond, s ∈ Pos N (Order.succ a : K) ∧ y'.1.2 ≤ s ∧ R n s u) ∨
        ∃ F : Finset W, M.d ∉ F ∧ (∀ w ∈ F, y.1.2.ht < w ∧ w ≤ y'.1.1.ht) ∧
          (∀ w ∈ F, w < M.d → w ≤ y'.1.2.ht ∧ y'.1.2.col a w ≠ z) ∧
          ∀ t ∈ Pos N (Order.succ a : K), t ≤ y.1.2 → t.res a ≤ y'.1.1 → Avoid a z F t → ¬ R n t M.d) := by
    rintro n ⟨⟨g, x⟩, hg, hgq, hx, hxp, hax, hgx, hav⟩
    obtain ⟨g', x', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := main_step hM ha hq₂G hLd hBad
      (fun A hA r hr hrq hAr => by
        obtain ⟨u, hu, hcu, s, hs⟩ := hidx A hA r hr hrq hAr
        rw [hL₁] at hu
        exact ⟨u, hu, fun h => h.2 hcu, s, hs⟩)
      (hRm n) (he n) hg hgq hx hxp hax hgx hav
    exact ⟨⟨(g', x'), h1, h2.trans hgq, h4, h5, h6.2.2.1 hax, h7, h8⟩, h2, h3, h6, h9, h10⟩
  choose f hf1 hf2 hf3 hf4 hf5 using step
  let y : ℕ → St := fun n => Nat.rec ⟨(q₂, x₀), hq₂, le_rfl, hx₀, hx₀p, hax₀,
    by rw [hx₀r]; exact hq₂q.trans (hq₁q.trans hqp), hm⟩ (fun n y => f n y) n
  have hy : ∀ n, y (n + 1) = f n (y n) := fun n => rfl
  have hxmono : ∀ {n k : ℕ}, n ≤ k → (y k).1.2 ≤ (y n).1.2 := by
    intro n k h
    induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => rw [hy]; exact (hf3 k (y k)).trans ih
  -- (e) the limit
  obtain ⟨δ, hδ1, hδ2⟩ := exists_sup fun n => (y n).1.1.ht
  obtain ⟨g, hg, hgh, -, hgle, -⟩ := exists_fusion (N := N) (b := fun _ => (a : WithTop K)) (q := fun n => (y n).1.1)
    monotone_const (fun n => (y n).2.1) (fun n => (Pre.le_res_iff (y n).2.1.1).2 (by rw [hy]; exact hf1 n (y n)))
    hδ1 hδ2 ∅ (empty_subset _) (by simp) (Or.inl rfl) (fun _ => le_rfl)
  have hgx : ∀ n, g ≤ (y n).1.2.res a := fun n => (hgle n).trans (y n).2.2.2.2.2.2.1
  have hgq₂ : g ≤ q₂ := hgle 0
  have hgd : M.d ≤ g.ht := hq₂G.2.1.trans hgq₂.1
  have hgL : g.lad M.d = L := (hgq₂.2.1 M.d hq₂G.2.1).trans hL₂
  have hxd : ∀ n, (y n).1.2.ht < M.d := fun n => hM.ht_lt _ (y n).2.2.2.1
  have hxcof : ∀ v < M.d, ∃ n, v ≤ (y n).1.2.ht := fun v hv => by
    obtain ⟨n, hn⟩ := hcof v hv
    exact ⟨n + 1, hn.le.trans (by rw [hy]; exact hf4 n (y n))⟩
  classical
  let φ : W → Bool × ℕ := fun v => if h : ∃ n, v ≤ (y n).1.2.ht then (y h.choose).1.2.col a v else z
  have hφ : ∀ n, ∀ v ≤ (y n).1.2.ht, φ v = (y n).1.2.col a v := by
    intro n v hv
    have h : ∃ n, v ≤ (y n).1.2.ht := ⟨n, hv⟩
    have h1 : φ v = (y h.choose).1.2.col a v := by simp only [φ, dite_eq_left h]
    rw [h1]
    rcases le_total n h.choose with h2 | h2
    · exact (hxmono h2).2.2.2 a (y n).2.2.2.2.2.1 v hv
    · exact ((hxmono h2).2.2.2 a (y _).2.2.2.2.2.1 v h.choose_spec).symm
  have hφd : φ M.d = z := by
    have h : ¬ ∃ n, M.d ≤ (y n).1.2.ht := by
      rintro ⟨n, hn⟩; exact absurd (hxd n) (not_lt.2 hn)
    simp only [φ, dite_eq_right h]
  have hSb : ∀ a' ∈ ({a} : Set K), (a : WithTop K) ≤ a' := fun a' h => by rw [mem_singleton_iff.1 h]
  set t := ext g {a} (countable_singleton a) M.d (fun _ => φ) (fun _ => z) with ht
  have htres : t.res a = g := ext_res hg.1 hSb
  have hta : ∀ v ≤ M.d, t.col a v = φ v := fun v hv => ext_col_low (mem_singleton a) hgd hv
  have htp : t ∈ Pos N (Order.succ a : K) := by
    refine ext_mem hg (coe_lt_succ a).le hSb (fun a' h => by rw [mem_singleton_iff.1 h]; exact coe_lt_succ a) hgd ?_
    intro a' ha' v hv u hu huv
    obtain rfl : a' = a := mem_singleton_iff.1 ha'
    rw [htres]
    rcases lt_or_eq_of_le hv with hvd | rfl
    · obtain ⟨n, hn⟩ := hxcof v hvd
      have hun : u ≤ (y n).1.2.ht := (g.lad_lt v hu).le.trans hn
      rw [hφ n u hun, hφ n v hn] at huv
      rw [hφ n v hn]
      have hu' : u ∈ (y n).1.2.lad v := by
        have h := (hgx n).2.1 v hn
        rw [h] at hu; exact hu
      exact (legalAt_iff.1 ((y n).2.2.2.2.1.2 a' (y n).2.2.2.2.2.1) v hn u hu' huv).mono (hgx n)
    · rw [hgL] at hu
      have hud : u < M.d := hLd hu
      rw [hφd] at huv ⊢
      have hcu : c u = i := by
        by_contra hne
        obtain ⟨n, hn⟩ := hxcof u hud
        rw [hφ n u hn] at huv
        exact (y n).2.2.2.2.2.2.2 u ⟨hu, hne⟩ hn huv
      have := (hc u hud.le).mono (hgq₂.trans hq₂q)
      rw [hcu] at this
      exact this
  have htx : ∀ n, t ≤ (y n).1.2 := by
    intro n
    refine ⟨(hgx n).1, (hgx n).2.1, fun a' ha' => ?_, fun a' ha' v hv => ?_⟩
    · have h1 := Order.lt_succ_iff.1 (WithTop.coe_lt_coe.1 ((y n).2.2.2.2.1.1 a' ha'))
      rcases lt_or_eq_of_le h1 with h1 | h1
      · exact Or.inl ((hgx n).2.2.1 ⟨ha', WithTop.coe_lt_coe.2 h1⟩)
      · exact Or.inr h1
    · have h1 := Order.lt_succ_iff.1 (WithTop.coe_lt_coe.1 ((y n).2.2.2.2.1.1 a' ha'))
      rcases lt_or_eq_of_le h1 with h1 | rfl
      · rw [ext_col_old fun h => h1.ne (mem_singleton_iff.1 h), (hgx n).2.2.2 a' ⟨ha', WithTop.coe_lt_coe.2 h1⟩ v hv,
          Pre.res_col (WithTop.coe_lt_coe.2 h1)]
      · rw [hta v (hv.trans (hxd n).le), hφ n v hv]
  refine ⟨t, ⟨htp, hgd, fun A hA ⟨r, hr, hrt, hAr⟩ => ?_⟩, by rw [htres]; exact hgq₂.trans (hq₂q.trans hq₁q),
    (htx 0).trans hx₀le⟩
  obtain ⟨n, rfl⟩ : A ∈ range R := hR ▸ hA
  rcases hf5 n (y n) with ⟨u, hu, s, hs, hsp, hxs, hAs⟩ | ⟨F, hdF, hF1, hF2, hno⟩
  · refine ⟨u, ?_, s, hs, hsp, (htx (n + 1)).trans (by rw [hy]; exact hxs), hAs⟩
    change u ∈ g.lad M.d
    rw [hgL]; exact hu
  · exfalso
    refine hno r hr (hrt.trans (htx n)) ?_ (fun w hw hwr => ?_) hAr
    · have := Pre.res_mono hrt a
      rw [htres] at this
      exact this.trans ((hgle (n + 1)).trans (by rw [hy]))
    · rcases lt_or_gt_of_ne (fun h : w = M.d => hdF (h ▸ hw)) with hwd | hwd
      · obtain ⟨h1, h2⟩ := hF2 w hw hwd
        have h3 := (hrt.trans (htx (n + 1)))
        rw [hy] at h3
        rw [h3.2.2.2 a (f n (y n)).2.2.2.2.2.1 w h1]; exact h2
      · have h1 : w ≤ g.ht := (hF1 w hw).2.trans (by have := (hgle (n + 1)).1; rw [hy] at this; exact this)
        rw [hrt.2.2.2 a (Or.inr rfl) w h1]
        exact ext_col_ne (mem_singleton a) hwd h1

end step

end Erdos1176.Flat
