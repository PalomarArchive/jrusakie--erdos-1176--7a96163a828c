module

public import Puente.Bueno

@[expose] public section


/-!
# The successor step, internally

Audit development (Claude Opus 5.6). It follows `Erdos1176/Proof/Succ.lean` of the audited development. This
is the Main Lemma, Lemma 7 of the paper.
-/

namespace Puente
open OAI.PartitionConsistency

attribute [fun_prop] Df.ne

section
variable {M : Type} [SetModel M] {W L γ : Type} [Cod M W] [Small M W] [LinearOrder W] [IWO M W] [Om1 M W]
  [Cod M L] [Small M L] [LinearOrder L] [IWO M L] [Cod M γ] {N : Names M W L}

/-- Densely many conditions are closed with respect to a hit. -/
theorem exists_isClosed {A : Rel M W L} {x s : Pre M W L} {a σ : L} {z : Col M} {u : W}
    (hs : ∀ F : Fn M W Prop, Fnt M F → ¬ F u → (∀ w, F w → x.ht < w) → ∀ r', Pos N a r' → r' ≤ s →
      ∃ t, Pos N σ t ∧ t ≤ x ∧ t.res a ≤ r' ∧ Avoid a z F t ∧ A (t, u))
    {g : Pre M W L} (hg : Pos N a g) (hgs : g ≤ s) :
    ∃ r, Pos N a r ∧ r ≤ g ∧ ∀ F : Fn M W Prop, Fnt M F → ¬ F u → (∀ w, F w → x.ht < w ∧ w ≤ r.ht) →
      ∃ t, Pos N σ t ∧ t ≤ x ∧ r ≤ t.res a ∧ Avoid a z F t ∧ A (t, u) := by
  obtain ⟨r, hr, r0, h⟩ := dc (M := M) (I := fun _ r => Pos N a r ∧ r ≤ g)
    (R := fun _ r r' => r' ≤ r ∧ r.ht < r'.ht ∧ ∀ F : Fn M W Prop, Fnt M F → (∀ w, F w → w ≤ r.ht) → ¬ F u →
      (∀ w, F w → x.ht < w) → ∃ t, Pos N σ t ∧ t ≤ x ∧ r' ≤ t.res a ∧ Avoid a z F t ∧ A (t, u))
    (by fun_prop) (by fun_prop) (x₀ := g) ⟨hg, le_rfl⟩ (by
      rintro - r ⟨hr, hrg⟩
      obtain ⟨E, hE⟩ := Fnt.ctb_subsets (V := fun w => w ≤ r.ht) (by fun_prop) (Om1.seg (M := M) r.ht)
      obtain ⟨r1, h1, h1r, h1D⟩ := exists_forall_of_dense hr
        (D := fun n r' => Fnt M (E n) → ¬ E n u → (∀ w, E n w → x.ht < w) →
          ∃ t, Pos N σ t ∧ t ≤ x ∧ r' ≤ t.res a ∧ Avoid a z (E n) t ∧ A (t, u)) (by fun_prop)
        (fun n r' h r'' _ hle h2 h3 h4 => by
          obtain ⟨t, ht, htx, hrt, hav, hA⟩ := h h2 h3 h4
          exact ⟨t, ht, htx, hle.trans hrt, hav, hA⟩)
        (fun n r' hr' hle => by
          by_cases h3 : Fnt M (E n) ∧ ¬ E n u ∧ ∀ w, E n w → x.ht < w
          · obtain ⟨t, ht, htx, htr, hav, hA⟩ := hs (E n) h3.1 h3.2.1 h3.2.2 r' hr' (hle.trans (hrg.trans hgs))
            exact ⟨t.res a, ht.res a, htr, fun _ _ _ => ⟨t, ht, htx, le_rfl, hav, hA⟩⟩
          · exact ⟨r', hr', le_rfl, fun h4 h5 h6 => absurd ⟨h4, h5, h6⟩ h3⟩)
      obtain ⟨r2, h2, h2r, h2h⟩ := exists_ht_lt h1 r1.ht
      refine ⟨r2, ⟨h2, h2r.trans (h1r.trans hrg)⟩, h2r.trans h1r, h1r.1.trans_lt h2h, fun F hF hFr huF hxF => ?_⟩
      obtain ⟨n, rfl⟩ := hE F ⟨hF, hFr⟩
      obtain ⟨t, ht, htx, hrt, hav, hA⟩ := h1D n hF huF hxF
      exact ⟨t, ht, htx, h2r.trans hrt, hav, hA⟩)
  obtain ⟨δ, hd1, hd2⟩ := exists_sup (h := fun n => (r n).ht) (by fun_prop)
  obtain ⟨t, ht, hth, -, htle, -⟩ := exists_fusion (b := fun _ => a) hr (fun n => (h n).1.1)
    (fun n => (Pre.le_res_iff (h n).1.1.1).2 (h n).2.1) hd1 hd2 (D := fun _ => False) (by fun_prop) (fun _ h => h.elim)
    (fun _ _ => (Fnt.empty (hne := ⟨δ⟩)).mono fun _ h => h.1.elim) (Or.inl fun _ => id) (fun _ => le_rfl)
  refine ⟨t, ht, r0 ▸ htle Om.zero, fun F hFf huF hxF => ?_⟩
  -- the point `δ` is not a point of the witness
  let F' : Fn M W Prop := ⟨fun w => F w ∧ ¬ w = δ, by fun_prop⟩
  have hF'f : Fnt M F' := hFf.mono fun _ h => h.1
  obtain ⟨b, hb, -, hb'⟩ := hF'f.bdd F'.df (hd1 Om.zero) fun w hw =>
    lt_of_le_of_ne (hth ▸ (hxF w hw.1).2) hw.2
  obtain ⟨n, hn⟩ := hd2 b hb
  obtain ⟨t', ht', htx, hrt, hav, hA⟩ := (h n).2.2.2 F' hF'f (fun w hw => (hb' w hw).trans hn) (fun h => huF h.1)
    fun w hw => (hxF w hw.1).1
  refine ⟨t', ht', htx, (htle (Om.succ n)).trans hrt, fun w hw hwt => ?_, hA⟩
  refine hav w ⟨hw, ?_⟩ hwt
  rintro rfl
  exact absurd (hwt.trans hrt.1) (not_le.2 (hd1 (Om.succ n)))

section step
variable {H : M} {d : W} (hM : Closed N H d) {a σ : L} (ha : (cd a : M) ε H) (hσ : IsSucc a σ)
include hM ha hσ

/-- Heights can be raised inside the family, along a good condition, avoiding a colour. -/
theorem raise_in_M {g x : Pre M W L} (hg : Good N H d a g) (hx : (cd x : M) ε H) (hxp : Pos N σ x) (hax : x.supp a)
    (hgx : g ≤ x.res a) {e : W} (he : e < d) (z : Col M) :
    ∃ t : Pre M W L, (cd t : M) ε H ∧ Pos N σ t ∧ t ≤ x ∧ g ≤ t.res a ∧ e ≤ t.ht ∧
      ∀ v, x.ht < v → v ≤ t.ht → t.col a v ≠ z := by
  obtain ⟨A, hA⟩ := hM.rel_ne
  have hls := hM.succ_mem a σ hσ ha
  have hR := hM.ctor₀ .high hA hA hx hx ha hls ha z he
  obtain ⟨u, -, s, hs, -, hgs, hsp, hsx, hes⟩ := hg.2.2 _ hR ⟨g, hg.1, le_rfl, hg.1, hgx, he.le.trans hg.2.1⟩
  have hR' := hM.ctor₀ .amalg hA hA hx hs ha hls ha z he
  obtain ⟨t, ht, htx, hts, hth, hav⟩ := exists_amalgam hσ.1.le hxp hsp hsx (z := fun _ => z) (by fun_prop)
  obtain ⟨t', ht', h1, h2, h3, h4, h5⟩ := hM.wit _ hR' e he
    ⟨t, ht, htx, hts, hth, fun v hv hv' => hav a hax le_rfl v hv (hth ▸ hv')⟩
  have h3 : t'.res a = s := h3
  have h4 : t'.ht = s.ht := h4
  exact ⟨t', ht', h1, h2, by rw [h3]; exact hgs, by rw [h4]; exact hes, h5⟩

/-- Case 1 of the main construction. -/
theorem step_hit {g x : Pre M W L} (hg : Good N H d a g) (hx : (cd x : M) ε H) {A : Rel M W L} (hA : (cd A : M) ε H)
    {z : Col M} {u : W} (hu : u < d) {s : Pre M W L} (hgs : g ≤ s)
    (hs : ∀ F : Fn M W Prop, Fnt M F → ¬ F u → (∀ w, F w → x.ht < w) → ∀ r', Pos N a r' → r' ≤ s →
      ∃ t, Pos N σ t ∧ t ≤ x ∧ t.res a ≤ r' ∧ Avoid a z F t ∧ A (t, u))
    {Bad : W → Prop} (hBd : Df M Bad) (hBad : ∀ e, e < d → Fnt M (fun w => Bad w ∧ w ≤ e)) (huB : ¬ Bad u)
    (hav : ∀ w, Bad w → w ≤ x.ht → x.col a w ≠ z) (hax : x.supp a) :
    ∃ t : Pre M W L, (cd t : M) ε H ∧ Pos N σ t ∧ t ≤ x ∧ g ≤ t.res a ∧ A (t, u) ∧
      ∀ w, Bad w → w ≤ t.ht → t.col a w ≠ z := by
  have hls := hM.succ_mem a σ hσ ha
  obtain ⟨r, hr, hrg, hrc⟩ := exists_isClosed hs hg.1 hgs
  have hR := hM.ctor₀ .closed hA hA hx hx ha hls ha z hu
  obtain ⟨_, -, s', hs', -, hgs', -, hsc⟩ := hg.2.2 _ hR ⟨r, hr, hrg, hr, hrc⟩
  let F : Fn M W Prop := ⟨fun w => (Bad w ∧ w ≤ s'.ht) ∧ x.ht < w, by fun_prop⟩
  have hFf : Fnt M F := (hBad _ (hM.ht_lt s' hs')).mono fun _ h => h.1
  have hFd : ∀ w, F w → w < d := fun w hw => hw.1.2.trans_lt (hM.ht_lt s' hs')
  obtain ⟨t, ht, htx, hst, hAv, hAt⟩ := hsc F hFf (fun h => huB h.1.1) fun w hw => ⟨hw.2, hw.1.2⟩
  have hR' := hM.ctor .pick hA hA hx hs' ha hls ha z hFf hFd hu
  obtain ⟨t', ht', h1, h2, h3, h4, h5⟩ := hM.wit _ hR' u hu ⟨t, ht, htx, hst, hAv, hAt⟩
  have h2 : t' ≤ x := h2
  have h3 : s' ≤ t'.res a := h3
  have h4 : Avoid a z F t' := h4
  refine ⟨t', ht', h1, h2, hgs'.trans h3, h5, fun w hw hwt => ?_⟩
  rcases le_or_gt w x.ht with hwx | hwx
  · rw [h2.2.2.2 a hax w hwx]; exact hav w hw hwx
  · exact h4 w ⟨⟨hw, hwt.trans h3.1⟩, hwx⟩ hwt

/-- One step of the main construction, for the relation `A`. `Ld` is the ladder at `d`. -/
theorem main_step {q₂ : Pre M W L} (hq₂ : Good N H d a q₂) {Ld Bad : W → Prop} (hBd : Df M Bad) {z : Col M}
    (hLd : ∀ u, Ld u → u < d) (hBad : ∀ e, e < d → Fnt M (fun w => Bad w ∧ w ≤ e))
    (hidx : ∀ A : Rel M W L, (cd A : M) ε H → ∀ r, Pos N a r → r ≤ q₂ → A (r, d) →
      ∃ u, Ld u ∧ ¬ Bad u ∧ ∃ s : Pre M W L, (cd s : M) ε H ∧ Pos N a s ∧ r ≤ s ∧ A (s, u))
    {A : Rel M W L} (hA : (cd A : M) ε H) {e : W} (he : e < d) {g x : Pre M W L} (hg : Pos N a g) (hgq : g ≤ q₂)
    (hx : (cd x : M) ε H) (hxp : Pos N σ x) (hax : x.supp a) (hgx : g ≤ x.res a)
    (hav : ∀ w, Bad w → w ≤ x.ht → x.col a w ≠ z) :
    ∃ g' x' : Pre M W L, Pos N a g' ∧ g' ≤ g ∧ g.ht < g'.ht ∧ (cd x' : M) ε H ∧ Pos N σ x' ∧ x' ≤ x ∧ g' ≤ x'.res a ∧
      (∀ w, Bad w → w ≤ x'.ht → x'.col a w ≠ z) ∧ e ≤ x'.ht ∧
      ((∃ u, Ld u ∧ ∃ s : Pre M W L, (cd s : M) ε H ∧ Pos N σ s ∧ x' ≤ s ∧ A (s, u)) ∨
        ∃ F : Fn M W Prop, Fnt M F ∧ ¬ F d ∧ (∀ w, F w → x.ht < w ∧ w ≤ g'.ht) ∧
          (∀ w, F w → w < d → w ≤ x'.ht ∧ x'.col a w ≠ z) ∧
          ∀ t, Pos N σ t → t ≤ x → t.res a ≤ g' → Avoid a z F t → ¬ A (t, d)) := by
  have hls := hM.succ_mem a σ hσ ha
  have hR := hM.ctor₀ .hit hA hA hx hx ha hls ha z he
  by_cases hhit : ∃ r, Pos N a r ∧ r ≤ g ∧ Ctor.hit.prop N A A x x a σ a z (nof M W) e r d
  · obtain ⟨r, hr, hrg, hrh⟩ := hhit
    obtain ⟨u, huL, huB, s, hs, -, hrs, -, hsu⟩ := hidx _ hR r hr (hrg.trans hgq) hrh
    have hrG : Good N H d a r := hq₂.mono hr (hrg.trans hgq)
    obtain ⟨t, ht, htp, htx, hrt, hAt, htav⟩ :=
      step_hit hM ha hσ hrG hx hA (hLd u huL) hrs hsu hBd hBad huB hav hax
    have hat : t.supp a := htx.2.2.1 a hax
    obtain ⟨x', hx', hxp', hxt, hrx, hex, hxav⟩ := raise_in_M hM ha hσ hrG ht htp hat hrt he z
    obtain ⟨g', hg', hgr, hgh⟩ := exists_ht_lt hr r.ht
    refine ⟨g', x', hg', hgr.trans hrg, hrg.1.trans_lt hgh, hx', hxp', hxt.trans htx, hgr.trans hrx, fun w hw hwx => ?_, hex,
      Or.inl ⟨u, huL, t, ht, htp, hxt, hAt⟩⟩
    rcases le_or_gt w t.ht with hwt | hwt
    · rw [hxt.2.2.2 a hat w hwt]; exact htav w hw hwt
    · exact hxav w hwt hwx
  · have h1 : ¬ Ctor.hit.prop N A A x x a σ a z (nof M W) e g d := fun h => hhit ⟨g, hg, le_rfl, h⟩
    simp only [Ctor.prop, not_and] at h1
    have h2 := h1 hg
    push Not at h2
    obtain ⟨F, hFf, hdF, hxF, r', hr', hrg', hno⟩ := h2
    obtain ⟨m, hm⟩ := Om1.bdd (M := M) (fun w => F w ∨ w = g.ht) (hFf.ctb.union (Ctb.single _))
    obtain ⟨g', hg', hgr, hgh⟩ := exists_ht_lt hr' m
    have hgG : Good N H d a g' := hq₂.mono hg' (hgr.trans (hrg'.trans hgq))
    -- a point below `d` above `F ∩ [0,d)` and `e`
    obtain ⟨e', he', hee, hFe⟩ := (hFf.mono (t := fun w => F w ∧ w < d) fun _ h => h.1).bdd (by fun_prop) he
      fun w hw => hw.2
    have hgx' : g' ≤ x.res a := hgr.trans (hrg'.trans hgx)
    obtain ⟨x', hx', hxp', hxt, hrx, hex, hxav⟩ := raise_in_M hM ha hσ hgG hx hxp hax hgx' he' z
    refine ⟨g', x', hg', hgr.trans hrg', (hm g.ht (Or.inr rfl)).trans hgh, hx', hxp', hxt, hrx, fun w hw hwx => ?_,
      hee.trans hex, Or.inr ⟨F, hFf, hdF, fun w hw => ⟨hxF w hw, (hm w (Or.inl hw)).le.trans hgh.le⟩,
        fun w hw hwd => ⟨(hFe w ⟨hw, hwd⟩).trans hex, hxav w (hxF w hw) ((hFe w ⟨hw, hwd⟩).trans hex)⟩,
        fun t ht htx htg hAv => hno t ht htx (htg.trans hgr) hAv⟩⟩
    rcases le_or_gt w x.ht with hwt | hwt
    · rw [hxt.2.2.2 a hax w hwt]; exact hav w hw hwt
    · exact hxav w hwt hwx

omit hM ha in
/-- The coordinate `a` can be added to the support. -/
theorem add_coord' {p : Pre M W L} (hpa : Pos N σ p) : ∃ x, Pos N σ x ∧ x ≤ p ∧ x.supp a ∧ x.res a = p.res a := by
  by_cases hap : p.supp a
  · exact ⟨p, hpa, le_rfl, hap, rfl⟩
  have hb : p.Below a := fun a' ha' => lt_of_le_of_ne (hσ.le_of_lt (hpa.1 a' ha')) fun h => hap (h ▸ ha')
  have hpp : Pos N a p := ⟨hb, hpa.2⟩
  obtain ⟨m, -, hm⟩ := (inferInstance : IWO M W).min (p := fun _ => True) (by fun_prop) ⟨p.ht, trivial⟩
  have hSb : ∀ a', a' = a → a ≤ a' := fun a' h => h.ge
  obtain ⟨t, h1, h2, h3, h4, h5, h6, h7⟩ := exists_ext p (S := fun a' => a' = a) (by fun_prop) (Ctb.single a) m
    (f := fun _ _ => dflt) (by fun_prop) (z := fun _ => dflt) (by fun_prop) (hm _ trivial)
  have hres := ext_res hb hSb h1 h2 h3 h4
  refine ⟨t, ?_, ?_, (h3 a).2 (Or.inr rfl), ?_⟩
  · refine ext_mem (e := m) hpp hσ.1.le hSb (fun a' h => h ▸ hσ.1) h1 h2 h3 h4 h7 ?_
    intro a' _ v hv u hu _
    exact absurd (p.lad_lt hu) (not_lt.2 (hv.trans (hm u trivial)))
  · refine ⟨h1.ge, fun v _ u => by rw [h2], fun a' h => (h3 a').2 (Or.inl h), fun a' ha' v _ => ?_⟩
    exact h4 a' (fun h => hap (h ▸ ha')) v
  · rw [hres, Pre.res_eq_self hb]

/-- The coordinate `a` can be added to the support inside the family. -/
theorem add_coord {p : Pre M W L} (hp : (cd p : M) ε H) (hpa : Pos N σ p) :
    ∃ x : Pre M W L, (cd x : M) ε H ∧ Pos N σ x ∧ x ≤ p ∧ x.supp a ∧ x.res a = p.res a := by
  obtain ⟨A, hA⟩ := hM.rel_ne
  obtain ⟨e, he⟩ := hM.lt_ne
  have hR := hM.ctor₀ .addc hA hA hp hp ha (hM.succ_mem a σ hσ ha) ha dflt he
  exact hM.wit _ hR e he (add_coord' hσ hpa)

/-- **The Main Lemma** (successor step). -/
theorem good_succ {q p : Pre M W L} (hq : Good N H d a q) (hp : (cd p : M) ε H) (hpa : Pos N σ p) (hqp : q ≤ p.res a) :
    ∃ t, Good N H d σ t ∧ t.res a ≤ q ∧ t ≤ p := by
  -- (a) decide the pairs `(u,d)`
  obtain ⟨E, hE⟩ := Om1.seg (M := M) d
  obtain ⟨q₁, hq₁, hq₁q, hdec⟩ := exists_forall_of_dense hq.1
    (D := fun n r => ∃ i, Frc (Pos N a) (fun r => N (a, r, E n, d)) r i) (by unfold Frc; fun_prop)
    (fun n r ⟨i, hi⟩ r' _ hle => ⟨i, hi.mono hle⟩)
    (fun n r hr _ => by
      obtain ⟨r', hr', hle, h⟩ := Frc.dense (Pos N a) (fun r => N (a, r, E n, d)) hr
      exact ⟨r', hr', hle, h⟩)
  let c : W → Prop := fun u => ∀ r, Pos N a r → r ≤ q₁ → ∃ r', Pos N a r' ∧ r' ≤ r ∧ N (a, r', u, d)
  have hcd : Df M c := by simp only [c]; fun_prop
  have hc : ∀ u, u ≤ d → Frc (Pos N a) (fun r => N (a, r, u, d)) q₁ (c u) := by
    intro u hu
    obtain ⟨n, rfl⟩ := hE u hu
    obtain ⟨i, hi⟩ := hdec n
    by_cases h : i
    · exact ⟨fun h' => (h' (hi.2 h)).elim, fun _ => hi.2 h⟩
    · refine ⟨fun _ => hi.1 h, fun h' => ?_⟩
      obtain ⟨r', hr', hle, h''⟩ := h' q₁ hq₁ le_rfl
      exact (hi.1 h r' hr' hle h'').elim
  have hq₁G := hq.mono hq₁ hq₁q
  -- (b) choose the index
  obtain ⟨q₂, hq₂, hq₂q, i, hidx⟩ := hq₁G.exists_index hM ha c
  have hq₂G := hq₁G.mono hq₂ hq₂q
  let Ld : W → Prop := fun u => q.lad d u
  have hL₁ : ∀ u, q₁.lad d u ↔ Ld u := hq₁q.2.1 d hq.2.1
  have hL₂ : ∀ u, q₂.lad d u ↔ Ld u := fun u => (hq₂q.2.1 d hq₁G.2.1 u).trans (hL₁ u)
  have hLd : ∀ u, Ld u → u < d := fun _ => q.lad_lt
  let Bad : W → Prop := fun u => Ld u ∧ ¬ (c u ↔ i)
  have hBd : Df M Bad := by simp only [Bad, Ld]; fun_prop
  have hBad : ∀ e, e < d → Fnt M (fun w => Bad w ∧ w ≤ e) := fun e he => (q.lad_fin he).mono fun _ h => ⟨h.1.1, h.2⟩
  -- the coordinate `a`, and (c) the choice of `m`
  obtain ⟨x₀, hx₀, hx₀p, hx₀le, hax₀, hx₀r⟩ := add_coord hM ha hσ hp hpa
  obtain ⟨m, hm⟩ : ∃ m : Om M, ∀ w, Bad w → w ≤ x₀.ht → x₀.col a w ≠ (i, m) := by
    obtain ⟨m, hm⟩ := ((hBad _ (hM.ht_lt x₀ hx₀)).image (f := fun w => (x₀.col a w).2) (by fun_prop)).exists_not
      (by fun_prop)
    exact ⟨m, fun w hw hwx h => hm ⟨w, ⟨hw, hwx⟩, (congrArg Prod.snd h).symm⟩⟩
  let z : Col M := (i, m)
  -- (d) the construction
  obtain ⟨R, hRd, hRm, hR⟩ := hM.rels
  obtain ⟨e, hed, he, hcof⟩ := hM.cof
  obtain ⟨y, hyd, y0, hy⟩ := dc (M := M) (α := Pre M W L × Pre M W L)
    (I := fun _ y => Pos N a y.1 ∧ y.1 ≤ q₂ ∧ (cd y.2 : M) ε H ∧ Pos N σ y.2 ∧ y.2.supp a ∧ y.1 ≤ y.2.res a ∧
      ∀ w, Bad w → w ≤ y.2.ht → y.2.col a w ≠ z)
    (R := fun n y y' => y'.1 ≤ y.1 ∧ y.1.ht < y'.1.ht ∧ y'.2 ≤ y.2 ∧ e n ≤ y'.2.ht ∧
      ((∃ u, Ld u ∧ ∃ s : Pre M W L, (cd s : M) ε H ∧ Pos N σ s ∧ y'.2 ≤ s ∧ R n (s, u)) ∨
        ∃ F : Fn M W Prop, Fnt M F ∧ ¬ F d ∧ (∀ w, F w → y.2.ht < w ∧ w ≤ y'.1.ht) ∧
          (∀ w, F w → w < d → w ≤ y'.2.ht ∧ y'.2.col a w ≠ z) ∧
          ∀ t, Pos N σ t → t ≤ y.2 → t.res a ≤ y'.1 → Avoid a z F t → ¬ R n (t, d)))
    (by fun_prop) (by simp only [Ld]; fun_prop) (x₀ := (q₂, x₀))
    ⟨hq₂, le_rfl, hx₀, hx₀p, hax₀, by rw [hx₀r]; exact hq₂q.trans (hq₁q.trans hqp), hm⟩ (by
      rintro n ⟨g, x⟩ ⟨hg, hgq, hx, hxp, hax, hgx, hav⟩
      obtain ⟨g', x', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := main_step hM ha hσ hq₂G hBd hLd hBad
        (fun A hA r hr hrq hAr => by
          obtain ⟨u, hu, hcu, s, hs⟩ := hidx A hA r hr hrq hAr
          exact ⟨u, (hL₁ u).1 hu, fun h => h.2 hcu, s, hs⟩)
        (hRm n) (he n) hg hgq hx hxp hax hgx hav
      exact ⟨(g', x'), ⟨h1, h2.trans hgq, h4, h5, h6.2.2.1 a hax, h7, h8⟩, h2, h3, h6, h9, h10⟩)
  have hxmono : ∀ {n k : Om M}, n ≤ k → (y k).2 ≤ (y n).2 := fun h =>
    Om.mono_of_succ (r := fun a b : Pre M W L => b ≤ a) (f := fun n => (y n).2) (by fun_prop) (by fun_prop)
      (fun _ => le_rfl) (fun h1 h2 => h2.trans h1) (fun n => (hy n).2.2.2.1) h
  -- (e) the limit
  obtain ⟨δ, hδ1, hδ2⟩ := exists_sup (h := fun n => (y n).1.ht) (by fun_prop)
  obtain ⟨g, hg, hgh, -, hgle, -⟩ := exists_fusion (b := fun _ => a) (q := fun n => (y n).1) (by fun_prop)
    (fun n => (hy n).1.1) (fun n => (Pre.le_res_iff (hy n).1.1.1).2 (hy n).2.1) hδ1 hδ2 (D := fun _ => False) (by fun_prop)
    (fun _ h => h.elim) (fun _ _ => (Fnt.empty (hne := ⟨δ⟩)).mono fun _ h => h.1.elim) (Or.inl fun _ => id) (fun _ => le_rfl)
  have hgx : ∀ n, g ≤ (y n).2.res a := fun n => (hgle n).trans (hy n).1.2.2.2.2.2.1
  have hgq₂ : g ≤ q₂ := by have := hgle Om.zero; rwa [y0] at this
  have hgd : d ≤ g.ht := hq₂G.2.1.trans hgq₂.1
  have hgL : ∀ u, g.lad d u ↔ Ld u := fun u => (hgq₂.2.1 d hq₂G.2.1 u).trans (hL₂ u)
  have hxd : ∀ n, (y n).2.ht < d := fun n => hM.ht_lt _ (hy n).1.2.2.1
  have hxcof : ∀ v, v < d → ∃ n, v ≤ (y n).2.ht := fun v hv => by
    obtain ⟨n, hn⟩ := hcof v hv
    exact ⟨Om.succ n, hn.le.trans (hy n).2.2.2.2.1⟩
  have hsa : ∀ n, (y n).2.supp a := fun n => (hy n).1.2.2.2.2.1
  obtain ⟨φ, hφd, hφ'⟩ := choice (M := M) (α := W) (β := Col M)
    (R := fun v w => (∀ n, v ≤ (y n).2.ht → w = (y n).2.col a v) ∧ ((¬ ∃ n, v ≤ (y n).2.ht) → w = z)) (by fun_prop) fun v => by
      by_cases h : ∃ n, v ≤ (y n).2.ht
      · obtain ⟨n, hn⟩ := h
        refine ⟨(y n).2.col a v, fun k hk => ?_, fun h => (h ⟨n, hn⟩).elim⟩
        rcases le_total n k with h2 | h2
        · exact ((hxmono h2).2.2.2 a (hsa n) v hn).symm
        · exact (hxmono h2).2.2.2 a (hsa k) v hk
      · exact ⟨z, fun n hn => (h ⟨n, hn⟩).elim, fun _ => rfl⟩
  have hφ : ∀ n v, v ≤ (y n).2.ht → φ v = (y n).2.col a v := fun n v hv => (hφ' v).1 n hv
  have hφz : φ d = z := (hφ' d).2 fun ⟨n, hn⟩ => absurd (hxd n) (not_lt.2 hn)
  have hSb : ∀ a', a' = a → a ≤ a' := fun a' h => h.ge
  obtain ⟨t, h1, h2, h3, h4, h5, h6, h7⟩ := exists_ext g (S := fun a' => a' = a) (by fun_prop) (Ctb.single a) d
    (f := fun _ => φ) (by fun_prop) (z := fun _ => z) (by fun_prop) hgd
  have htres : t.res a = g := ext_res hg.1 hSb h1 h2 h3 h4
  have hta : ∀ v, v ≤ d → t.col a v = φ v := fun v hv => h5 a rfl v hv
  have htp : Pos N σ t := by
    refine ext_mem (e := d) hg hσ.1.le hSb (fun a' h => h ▸ hσ.1) h1 h2 h3 h4 h7 ?_
    rintro a' rfl v hv u hu huv
    rw [htres]
    have huv' := g.lad_lt hu
    rw [hta v hv, hta u (huv'.le.trans hv)] at huv
    rw [hta v hv]
    rcases lt_or_eq_of_le hv with hvd | rfl
    · obtain ⟨n, hn⟩ := hxcof v hvd
      have hun : u ≤ (y n).2.ht := huv'.le.trans hn
      rw [hφ n u hun, hφ n v hn] at huv
      rw [hφ n v hn]
      have hu' : (y n).2.lad v u := ((hgx n).2.1 v hn u).1 hu
      exact (legal_iff.1 ((hy n).1.2.2.2.1.2 a' (hsa n)) v hn u hu' huv).mono (hgx n)
    · have hu := (hgL u).1 hu
      have hud : u < v := hLd u hu
      rw [hφz] at huv ⊢
      have hcu : c u ↔ i := by
        by_contra hne
        obtain ⟨n, hn⟩ := hxcof u hud
        rw [hφ n u hn] at huv
        exact (hy n).1.2.2.2.2.2.2 u ⟨hu, hne⟩ hn huv
      have := (hc u hud.le).mono (hgq₂.trans hq₂q)
      rwa [propext hcu] at this
  have htx : ∀ n, t ≤ (y n).2 := by
    intro n
    refine ⟨h1 ▸ (hgx n).1, fun v hv u => by rw [h2]; exact (hgx n).2.1 v hv u, fun a' ha' => ?_, fun a' ha' v hv => ?_⟩
    · rcases lt_or_eq_of_le (hσ.le_of_lt ((hy n).1.2.2.2.1.1 a' ha')) with h | h
      · exact (h3 a').2 (Or.inl ((hgx n).2.2.1 a' ⟨ha', h⟩))
      · exact (h3 a').2 (Or.inr h)
    · rcases lt_or_eq_of_le (hσ.le_of_lt ((hy n).1.2.2.2.1.1 a' ha')) with h | rfl
      · rw [h4 a' h.ne, (hgx n).2.2.2 a' ⟨ha', h⟩ v hv, Pre.res_col h]
      · rw [hta v (hv.trans (hxd n).le), hφ n v hv]
  have htx0 : t ≤ x₀ := by have := htx Om.zero; rwa [y0] at this
  refine ⟨t, ⟨htp, h1 ▸ hgd, fun A hA ⟨r, hr, hrt, hAr⟩ => ?_⟩, by rw [htres]; exact hgq₂.trans (hq₂q.trans hq₁q),
    htx0.trans hx₀le⟩
  obtain ⟨n, rfl⟩ := hR A hA
  rcases (hy n).2.2.2.2.2 with ⟨u, hu, s, hs, hsp, hxs, hAs⟩ | ⟨F, _, hdF, hF1, hF2, hno⟩
  · exact ⟨u, by rw [h2]; exact (hgL u).2 hu, s, hs, hsp, (htx (Om.succ n)).trans hxs, hAs⟩
  · exfalso
    refine hno r hr (hrt.trans (htx n)) ?_ (fun w hw hwr => ?_) hAr
    · have := Pre.res_mono hrt a
      rw [htres] at this
      exact this.trans (hgle (Om.succ n))
    · rcases lt_or_gt_of_ne (fun h : w = d => hdF (h ▸ hw)) with hwd | hwd
      · obtain ⟨k1, k2⟩ := hF2 w hw hwd
        rw [(hrt.trans (htx (Om.succ n))).2.2.2 a (hsa _) w k1]; exact k2
      · have k1 : w ≤ g.ht := (hF1 w hw).2.trans (hgle (Om.succ n)).1
        rw [hrt.2.2.2 a ((h3 a).2 (Or.inr rfl)) w (h1 ▸ k1)]
        exact h6 a rfl w hwd k1

end step

end

#print axioms good_succ

end Puente
