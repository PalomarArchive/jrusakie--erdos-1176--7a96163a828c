module

public import Puente.Sucesor

@[expose] public section


/-!
# Step 0, the limit step and the iteration theorem, internally

Audit development (Claude Opus 5.6). It follows `Erdos1176/Proof/Steps.lean` of the audited development.
-/

namespace Puente
open OAI.PartitionConsistency

section
variable {M : Type} [SetModel M] {W L γ : Type} [Cod M W] [Small M W] [LinearOrder W] [IWO M W] [Om1 M W]
  [Cod M L] [Small M L] [LinearOrder L] [IWO M L] [Cod M γ] {N : Names M W L} {H : M} {d : W}

/-- Restrictions stay in the family. -/
theorem res_mem (hM : Closed N H d) {p : Pre M W L} (hp : (cd p : M) ε H) {b : L} (hb : (cd b : M) ε H) :
    (cd (p.res b) : M) ε H := by
  obtain ⟨A, hA⟩ := hM.rel_ne
  obtain ⟨e, he⟩ := hM.lt_ne
  have hR := hM.ctor₀ .restr hA hA hp hp hb hb hb dflt he
  obtain ⟨r, hr, h⟩ := hM.wit _ hR e he ⟨_, rfl⟩
  have h : r = p.res b := h
  exact h ▸ hr

/-- Step 0: the generic ladder at `d`. -/
theorem good_zero (hM : Closed N H d) {o : L} (ho : ∀ a, o ≤ a) {p : Pre M W L} (hp : (cd p : M) ε H) (hp0 : Pos N o p) :
    ∃ q, Good N H d o q ∧ q ≤ p := by
  have hoM := hM.bot_mem o ho
  have hempty : ∀ {r : Pre M W L}, Pos N o r → ∀ a, ¬ r.supp a := fun {r} hr a ha =>
    absurd (hr.1 a ha) (not_lt.2 (ho a))
  obtain ⟨R, hRd, hRm, hR⟩ := hM.rels
  obtain ⟨e, hed, he, hcof⟩ := hM.cof
  -- a state is a condition, a bound of the earlier points of the ladder, and the last point
  obtain ⟨y, hyd, y0, hy⟩ := dc (M := M) (α := Pre M W L × W × W)
    (I := fun _ y => (cd y.1 : M) ε H ∧ Pos N o y.1 ∧ y.2.1 < d)
    (R := fun n y y' => y'.1 ≤ y.1 ∧ y.2.1 < y'.2.2 ∧ y'.2.2 ≤ y'.2.1 ∧ e n ≤ y'.2.1 ∧ e n ≤ y'.1.ht ∧
      ((∃ r, Pos N o r ∧ r ≤ y.1 ∧ R n (r, d)) →
        ∃ s : Pre M W L, (cd s : M) ε H ∧ Pos N o s ∧ y'.1 ≤ s ∧ R n (s, y'.2.2)))
    (by fun_prop) (by fun_prop) (x₀ := (p, e Om.zero, e Om.zero)) ⟨hp, hp0, he _⟩ (by
      rintro n ⟨x, m, u₀⟩ ⟨hx, hxp, hm⟩
      have key : ∃ u, m < u ∧ u < d ∧ ∃ x' : Pre M W L, (cd x' : M) ε H ∧ Pos N o x' ∧ x' ≤ x ∧
          ((∃ r, Pos N o r ∧ r ≤ x ∧ R n (r, d)) → R n (x', u)) := by
        by_cases h : ∃ r, Pos N o r ∧ r ≤ x ∧ R n (r, d)
        · have hS := hM.ctor₀ .sub (hRm n) (hRm n) hx hx hoM hoM hoM dflt (he Om.zero)
          obtain ⟨r, hr⟩ := h
          obtain ⟨u, hmu, hud, x', hx', h1, h2, h3⟩ := hM.refl _ hS ⟨r, hr⟩ m hm
          exact ⟨u, hmu, hud, x', hx', h1, h2, fun _ => h3⟩
        · obtain ⟨k, hk⟩ := hcof m hm
          exact ⟨e k, hk, he k, x, hx, hxp, le_rfl, fun h' => absurd h' h⟩
      obtain ⟨u, hmu, hud, x', hx', hxp', hxx, hhit⟩ := key
      have hH := hM.ctor₀ .high (hRm n) (hRm n) hx' hx' hoM hoM hoM dflt (he n)
      obtain ⟨x₂, h1, h2, h3⟩ := exists_ht_lt hxp' (e n)
      obtain ⟨x'', hx'', h4, h5, h6⟩ := hM.wit _ hH _ (he n) ⟨x₂, h1, h2.trans (x'.le_res _), h3.le⟩
      have h5 : x'' ≤ x'.res o := h5
      rw [Pre.res_eq_self hxp'.1] at h5
      exact ⟨(x'', max u (e n), u), ⟨hx'', h4, max_lt hud (he n)⟩, h5.trans hxx, hmu, le_max_left _ _, le_max_right _ _,
        h6, fun h => ⟨x', hx', hxp', h5, hhit h⟩⟩)
  have hmono : ∀ {n k : Om M}, n ≤ k → (y n).2.1 ≤ (y k).2.1 := fun h =>
    Om.mono_of_succ (r := fun a b : W => a ≤ b) (f := fun n => (y n).2.1) (by fun_prop) (by fun_prop) (fun _ => le_rfl)
      (fun h1 h2 => h1.trans h2) (fun n => (hy n).2.2.1.le.trans (hy n).2.2.2.1) h
  let w : Om M → W := fun n => (y (Om.succ n)).2.2
  have hwd : ∀ n, w n < d := fun n => (hy n).2.2.2.1.trans_lt (hy (Om.succ n)).1.2.2
  have hwm : ∀ n, (y n).2.1 < w n := fun n => (hy n).2.2.1
  have hfin : ∀ x, x < d → Fnt M (fun u => (∃ n, w n = u) ∧ u ≤ x) := by
    intro x hx
    obtain ⟨k, hk⟩ := hcof x hx
    refine ((Fnt.lt_om k).image (f := w) (by simp only [w]; fun_prop)).mono ?_
    rintro _ ⟨⟨n, rfl⟩, hn⟩
    refine ⟨n, ?_, rfl⟩
    by_contra hnk
    have h1 : Om.succ k ≤ n := Om.succ_le.2 (not_le.1 hnk)
    have h2 : e k ≤ (y (Om.succ k)).2.1 := (hy k).2.2.2.2.1
    exact absurd (hk.trans_le (h2.trans (hmono h1))) (not_lt.2 ((hwm n).le.trans hn))
  obtain ⟨t, ht, hth, htl, htle, -⟩ := exists_fusion (b := fun _ => o) (q := fun n => (y n).1) (by fun_prop)
    (fun n => (hy n).1.2.1) (fun n => (Pre.le_res_iff (hy n).1.2.1.1).2 (hy n).2.1) (fun n => hM.ht_lt _ (hy n).1.1)
    (fun x hx => by
      obtain ⟨k, hk⟩ := hcof x hx
      exact ⟨Om.succ k, hk.le.trans (hy k).2.2.2.2.2.1⟩)
    (D := fun u => ∃ n, w n = u) (by simp only [w]; fun_prop) (by rintro _ ⟨n, rfl⟩; exact hwd n) hfin
    (Or.inr fun n => hempty (hy n).1.2.1) (fun _ => le_rfl)
  have ht0 : t ≤ p := by have := htle Om.zero; rwa [y0] at this
  refine ⟨t, ⟨ht, hth.ge, fun A hA ⟨r, hr, hrt, hAr⟩ => ?_⟩, ht0⟩
  obtain ⟨n, rfl⟩ := hR A hA
  obtain ⟨s, hs, hsp, hys, hAs⟩ := (hy n).2.2.2.2.2.2 ⟨r, hr, hrt.trans (htle n), hAr⟩
  exact ⟨w n, (htl _).2 ⟨n, rfl⟩, s, hs, hsp, (htle (Om.succ n)).trans hys, hAs⟩

/-- What is proved by induction on the level `b`. -/
def ExtP (N : Names M W L) (H : M) (d : W) (b : L) : Prop :=
  ∀ a : L, (cd a : M) ε H → a ≤ b → ∀ q p : Pre M W L, Good N H d a q → (cd p : M) ε H → Pos N b p → q ≤ p.res a →
    ∃ t, Good N H d b t ∧ t.res a ≤ q ∧ t ≤ p

theorem ExtP.df : Df M (ExtP N H d) := by unfold ExtP; fun_prop

theorem exists_succ (M : Type) [SetModel M] {L : Type} [Cod M L] [Small M L] [LinearOrder L] [IWO M L] {a b : L} (h : a < b) :
    ∃ s, IsSucc a s ∧ s ≤ b := by
  obtain ⟨s, hs, hs'⟩ := (inferInstance : IWO M L).min (p := fun x => a < x) (by fun_prop) ⟨b, h⟩
  exact ⟨s, ⟨hs, hs'⟩, hs' b h⟩

/-- A cofinal sequence in the trace of the family on a limit level. -/
theorem exists_cofinal (hM : Closed N H d) {b : L} (hlim : ∀ a s : L, a < b → IsSucc a s → s < b) {a : L}
    (ha : (cd a : M) ε H) (hab : a < b) : ∃ α : Om M → L, Df M α ∧ α Om.zero = a ∧ (∀ {n k}, n ≤ k → α n ≤ α k) ∧
      (∀ n, (cd (α n) : M) ε H) ∧ (∀ n, α n < b) ∧ ∀ a' : L, (cd a' : M) ε H → a' < b → ∃ n, a' < α n := by
  obtain ⟨g, hg⟩ := hM.ords
  obtain ⟨α, hα, h0, h⟩ := dc (M := M) (α := L) (I := fun _ x => (cd x : M) ε H ∧ x < b)
    (R := fun n x x' => x ≤ x' ∧ ((cd (g n) : M) ε H → g n < b → g n < x')) (by fun_prop) (by fun_prop) (x₀ := a) ⟨ha, hab⟩ (by
      rintro n x ⟨hx, hxb⟩
      have key : ∃ y : L, (cd y : M) ε H ∧ y < b ∧ x ≤ y ∧ ((cd (g n) : M) ε H → g n < b → g n ≤ y) := by
        by_cases h : (cd (g n) : M) ε H ∧ g n < b
        · rcases le_total x (g n) with h1 | h1
          · exact ⟨g n, h.1, h.2, h1, fun _ _ => le_rfl⟩
          · exact ⟨x, hx, hxb, le_rfl, fun _ _ => h1⟩
        · exact ⟨x, hx, hxb, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
      obtain ⟨y, hy, hyb, hxy, h⟩ := key
      obtain ⟨s, hs, -⟩ := exists_succ M hyb
      exact ⟨s, ⟨hM.succ_mem y s hs hy, hlim y s hyb hs⟩, hxy.trans hs.1.le, fun h1 h2 => (h h1 h2).trans_lt hs.1⟩)
  refine ⟨α, hα, h0, fun h' => Om.mono_of_succ (r := fun a b : L => a ≤ b) hα (by fun_prop) (fun _ => le_rfl)
    (fun h1 h2 => h1.trans h2) (fun n => (h n).2.1) h', fun n => (h n).1.1, fun n => (h n).1.2, fun a' ha' hab' => ?_⟩
  obtain ⟨n, rfl⟩ := hg a' ha'
  exact ⟨Om.succ n, (h n).2.2 ha' hab'⟩

/-- Limit step; the greatest level is allowed. -/
theorem good_limit (hM : Closed N H d) {b : L} (hb : (cd b : M) ε H) (hlim : ∀ a s : L, a < b → IsSucc a s → s < b)
    (ih : ∀ a' : L, (cd a' : M) ε H → a' < b → ExtP N H d a') {a : L} (ha : (cd a : M) ε H) (hab : a < b)
    {q p : Pre M W L} (hq : Good N H d a q) (hp : (cd p : M) ε H) (hpb : Pos N b p) (hqp : q ≤ p.res a) :
    ∃ t, Good N H d b t ∧ t.res a ≤ q ∧ t ≤ p := by
  obtain ⟨α, hαd, hα0, hαm, hαM, hαb, hαc⟩ := exists_cofinal hM hlim ha hab
  obtain ⟨R, hRd, hRm, hR⟩ := hM.rels
  obtain ⟨e, he⟩ := hM.lt_ne
  obtain ⟨y, hyd, y0, hy⟩ := dc (M := M) (α := Pre M W L × Pre M W L)
    (I := fun n y => Good N H d (α n) y.1 ∧ (cd y.2 : M) ε H ∧ Pos N b y.2 ∧ y.1 ≤ y.2.res (α n))
    (R := fun n y y' => y'.1.res (α n) ≤ y.1 ∧ y.1.ht < y'.1.ht ∧ y'.2 ≤ y.2 ∧
      ((∃ t, Pos N b t ∧ t ≤ y.2 ∧ t.res (α n) ≤ y.1 ∧ R n (t, d)) →
        ∃ u, y.1.lad d u ∧ ∃ s : Pre M W L, (cd s : M) ε H ∧ Pos N b s ∧ y'.2 ≤ s ∧ R n (s, u)))
    (by fun_prop) (by fun_prop) (x₀ := (q, p)) ⟨by rw [hα0]; exact hq, hp, hpb, by rw [hα0]; exact hqp⟩ (by
      rintro n ⟨g, x⟩ ⟨hg, hx, hxp, hgx⟩
      have key : ∃ x' : Pre M W L, (cd x' : M) ε H ∧ Pos N b x' ∧ x' ≤ x ∧ g ≤ x'.res (α n) ∧
          ((∃ t, Pos N b t ∧ t ≤ x ∧ t.res (α n) ≤ g ∧ R n (t, d)) → ∃ u, g.lad d u ∧ R n (x', u)) := by
        by_cases h : ∃ t, Pos N b t ∧ t ≤ x ∧ t.res (α n) ≤ g ∧ R n (t, d)
        · obtain ⟨t, ht, htx, htg, hAt⟩ := h
          have hL := hM.ctor₀ .lim (hRm n) (hRm n) hx hx (hαM n) hb ha dflt he
          obtain ⟨u, hu, s, hs, -, hgs, -, t', ht', htx', hst', hAt'⟩ :=
            hg.2.2 _ hL ⟨t.res (α n), ht.res _, htg, ht.res _, t, ht, htx, le_rfl, hAt⟩
          have hud : u < d := g.lad_lt hu
          have hP := hM.ctor₀ .limpick (hRm n) (hRm n) hx hs (hαM n) hb ha dflt he
          obtain ⟨x', hx', h1, h2, h3, h4⟩ := hM.wit _ hP u hud ⟨t', ht', htx', hst', hAt'⟩
          exact ⟨x', hx', h1, h2, hgs.trans h3, fun _ => ⟨u, hu, h4⟩⟩
        · exact ⟨x, hx, hxp, le_rfl, hgx, fun h' => absurd h' h⟩
      obtain ⟨x', hx', hxp', hxx, hgx', hhit⟩ := key
      have hle : α n ≤ α (Om.succ n) := hαm (Om.lt_succ_self n).le
      obtain ⟨g₁, hg₁, hg₁g, hg₁x⟩ := ih (α (Om.succ n)) (hαM _) (hαb _) (α n) (hαM n) hle g (x'.res (α (Om.succ n))) hg
        (res_mem hM hx' (hαM _)) (hxp'.res _) (by rw [Pre.res_res _ hle]; exact hgx')
      obtain ⟨g₂, hg₂, hg₂g, hg₂h⟩ := exists_ht_lt hg₁.1 g.ht
      refine ⟨(g₂, x'), ⟨hg₁.mono hg₂ hg₂g, hx', hxp', hg₂g.trans hg₁x⟩, (Pre.res_mono hg₂g _).trans hg₁g, hg₂h, hxx,
        fun h => ?_⟩
      obtain ⟨u, hu, hAu⟩ := hhit h
      exact ⟨u, hu, x', hx', hxp', le_rfl, hAu⟩)
  have hbel : ∀ n, Pos N (α n) (y n).1 := fun n => (hy n).1.1.1
  have hres : ∀ n, (y (Om.succ n)).1.res (α n) ≤ (y n).1 := fun n => (hy n).2.1
  have hxmono : ∀ {n k : Om M}, n ≤ k → (y k).2 ≤ (y n).2 := fun h =>
    Om.mono_of_succ (r := fun a b : Pre M W L => b ≤ a) (f := fun n => (y n).2) (by fun_prop) (by fun_prop)
      (fun _ => le_rfl) (fun h1 h2 => h2.trans h1) (fun n => (hy n).2.2.2.1) h
  obtain ⟨δ, hδ1, hδ2⟩ := exists_sup (h := fun n => (y n).1.ht) (by fun_prop)
  obtain ⟨t, ht, hth, -, htle, htsupp⟩ := exists_fusion (b := α) (q := fun n => (y n).1) (by fun_prop) hbel hres hδ1 hδ2
    (D := fun _ => False) (by fun_prop) (fun _ h => h.elim)
    (fun _ _ => (Fnt.empty (hne := ⟨δ⟩)).mono fun _ h => h.1.elim) (Or.inl fun _ => id) (fun n => (hαb n).le)
  have hq0 : t ≤ q := by have := htle Om.zero; rwa [y0] at this
  have htx : ∀ n, t ≤ (y n).2 := by
    intro n
    have hgx := fun k => (hy k).1.2.2.2
    have key : ∀ a', (y n).2.supp a' → ∃ k, n ≤ k ∧ a' < α k ∧ (y k).2.supp a' := by
      intro a' ha'
      obtain ⟨k, hk⟩ := hαc a' (hM.supp_sub _ (hy n).1.2.1 a' ha') ((hy n).1.2.2.1.1 a' ha')
      exact ⟨max n k, le_max_left _ _, hk.trans_le (hαm (le_max_right n k)), (hxmono (le_max_left n k)).2.2.1 a' ha'⟩
    have h0 := (htle n).trans (hgx n)
    refine ⟨h0.1, h0.2.1, fun a' ha' => ?_, fun a' ha' v hv => ?_⟩
    · obtain ⟨k, -, hk, hk'⟩ := key a' ha'
      exact ((htle k).trans (hgx k)).2.2.1 a' ⟨hk', hk⟩
    · obtain ⟨k, hnk, hk, hk'⟩ := key a' ha'
      have hv' : v ≤ (y k).2.ht := hv.trans (hxmono hnk).1
      rw [((htle k).trans (hgx k)).2.2.2 a' ⟨hk', hk⟩ v hv', Pre.res_col hk]
      exact (hxmono hnk).2.2.2 a' ha' v hv
  have htx0 : t ≤ p := by have := htx Om.zero; rwa [y0] at this
  refine ⟨t, ⟨ht, hq.2.1.trans hq0.1, fun A hA ⟨r, hr, hrt, hAr⟩ => ?_⟩, (Pre.le_res_iff hq.1.1).2 hq0, htx0⟩
  obtain ⟨n, rfl⟩ := hR A hA
  obtain ⟨u, hu, s, hs, hsp, hxs, hAs⟩ := (hy n).2.2.2.2
    ⟨r, hr, hrt.trans (htx n), (Pre.le_res_iff (hbel n).1).2 (hrt.trans (htle n)), hAr⟩
  exact ⟨u, ((htle n).2.1 d (hy n).1.1.2.1 u).2 hu, s, hs, hsp, (htx (Om.succ n)).trans hxs, hAs⟩

/-- The iteration theorem, by induction on the level. -/
theorem ext_all (hM : Closed N H d) (b : L) : (cd b : M) ε H → ExtP N H d b := by
  have hdf := ExtP.df (N := N) (H := H) (d := d)
  refine IWO.ind (M := M) (p := fun b => (cd b : M) ε H → ExtP N H d b) (by fun_prop) (fun b ih => ?_) b
  intro hb a ha hab q p hq hp hpb hqp
  rcases lt_or_eq_of_le hab with hlt | rfl
  swap
  · refine ⟨q, hq, ?_, ?_⟩
    · rw [Pre.res_eq_self hq.1.1]
    · rwa [Pre.res_eq_self hpb.1] at hqp
  by_cases hs : ∃ k, IsSucc k b
  · obtain ⟨k, hkb⟩ := hs
    have hk := hM.pred_mem k b hkb hb
    have hak : a ≤ k := hkb.le_of_lt hlt
    obtain ⟨t₁, h1, h2, h3⟩ := ih k hkb.1 hk a ha hak q (p.res k) hq (res_mem hM hp hk) (hpb.res _)
      (by rw [Pre.res_res _ hak]; exact hqp)
    obtain ⟨t, h4, h5, h6⟩ := good_succ hM hk hkb h1 hp hpb h3
    refine ⟨t, h4, ?_, h6⟩
    have := Pre.res_mono h5 a
    rw [Pre.res_res _ hak] at this
    exact this.trans h2
  · refine good_limit hM hb (fun a' s ha' hs' => ?_) (fun a' ha' h => ih a' h ha') ha hlt hq hp hpb hqp
    exact lt_of_le_of_ne (hs'.2 b ha') fun h => hs ⟨a', h ▸ hs'⟩

/-- Below every condition of the family there is a good condition. -/
theorem good_ex (hM : Closed N H d) {b : L} (hb : (cd b : M) ε H) {p : Pre M W L} (hp : (cd p : M) ε H) (hpb : Pos N b p) :
    ∃ q, Good N H d b q ∧ q ≤ p := by
  obtain ⟨o, -, ho⟩ := (inferInstance : IWO M L).min (p := fun _ => True) (by fun_prop) ⟨b, trivial⟩
  have ho : ∀ a, o ≤ a := fun a => ho a trivial
  have hoM := hM.bot_mem o ho
  obtain ⟨q, hq, hqp⟩ := good_zero hM ho (res_mem hM hp hoM) (hpb.res _)
  obtain ⟨t, ht, -, htp⟩ := ext_all hM b hb o hoM (ho b) q p hq hp hpb hqp
  exact ⟨t, ht, htp⟩

end

#print axioms good_ex

end Puente
