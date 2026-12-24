module

public import Puente.Fusion

@[expose] public section


/-!
# Density, closed families and the preserved property `Good`, internally

Audit development (Claude Opus 5.6). It follows `Erdos1176/Proof/Good.lean` of the audited development. The
countable closed family is the set `H` of the model, with trace `d` on `W`.
-/

namespace Puente
open OAI.PartitionConsistency

section
variable {M : Type} [SetModel M] {W L γ : Type} [Cod M W] [Small M W] [LinearOrder W] [IWO M W] [Om1 M W]
  [Cod M L] [Small M L] [LinearOrder L] [IWO M L] [Cod M γ] {N : Names M W L}

/-! ## Density, heights, countably many decisions (L4) -/

/-- The strict supremum of a sequence. -/
theorem exists_sup {h : Om M → W} (hh : Df M h) : ∃ d, (∀ n, h n < d) ∧ ∀ e, e < d → ∃ n, e ≤ h n := by
  have hne : ∃ d, ∀ n, h n < d := by
    obtain ⟨v, hv⟩ := Om1.bdd (M := M) (fun w => ∃ n, h n = w) (Ctb.mk' hh fun _ ha => ha)
    exact ⟨v, fun n => hv _ ⟨n, rfl⟩⟩
  obtain ⟨d, hd, hd'⟩ := (inferInstance : IWO M W).min (p := fun d => ∀ n, h n < d) (by fun_prop) hne
  refine ⟨d, hd, fun e he => ?_⟩
  by_contra hn
  push Not at hn
  exact absurd (hd' e hn) (not_le.2 he)

theorem exists_gt2 (M : Type) [SetModel M] {W : Type} [Cod M W] [LinearOrder W] [Om1 M W] (e e' : W) : ∃ d, e < d ∧ e' < d := by
  obtain ⟨d, hd⟩ := Om1.bdd (M := M) (fun w => w = e ∨ w = e') ((Ctb.single e).union (Ctb.single e'))
  exact ⟨d, hd _ (Or.inl rfl), hd _ (Or.inr rfl)⟩

theorem exists_ht_lt {b : L} {q : Pre M W L} (hq : Pos N b q) (e : W) : ∃ r, Pos N b r ∧ r ≤ q ∧ e < r.ht := by
  -- raise the ladder part with empty ladders, then add the coordinates of `q`
  obtain ⟨d, he, hqd⟩ := exists_gt2 M e q.ht
  have hLne : Nonempty L := ⟨b⟩
  let l : Pre M W L := Pre.mk d q.lad (fun _ => False) (fun _ _ => dflt) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ _ => q.lad_lt) (fun _ _ => q.lad_fin) (fun v hv => q.lad_out (hqd.trans hv)) Fnt.empty.ctb (fun _ _ _ => rfl)
  obtain ⟨t, h1, h2, h3, h4, h5, -, -⟩ := exists_ext l (S := q.supp) (by fun_prop) q.supp_ctbl q.ht (f := q.col)
    (by fun_prop) (z := fun _ => dflt) (by fun_prop) hqd.le
  have h1 : t.ht = d := h1
  have h2 : t.lad = q.lad := h2
  have h3 : ∀ a, t.supp a ↔ q.supp a := fun a => (h3 a).trans ⟨fun h => h.resolve_left id, Or.inr⟩
  have hle : t ≤ q := ⟨h1 ▸ hqd.le, fun v _ u => by rw [h2], fun a ha => (h3 a).2 ha, fun a ha v hv => h5 a ha v hv⟩
  refine ⟨t, ⟨fun a ha => hq.1 a ((h3 a).1 ha), fun a ha => ?_⟩, hle, h1 ▸ he⟩
  have ha' := (h3 a).1 ha
  rw [legal_iff]
  intro v _ u hu huv
  rw [h2] at hu
  have hve : v ≤ q.ht := by
    by_contra h; exact q.lad_out (not_le.1 h) u hu
  rw [h5 a ha' v hve, h5 a ha' u ((q.lad_lt hu).le.trans hve)] at huv
  rw [h5 a ha' v hve]
  exact (legal_iff.1 (hq.2 a ha') v hve u hu huv).mono (Pre.res_mono hle a)

/-- Countably many decisions can be made below a condition. -/
theorem exists_forall_of_dense {b : L} {q : Pre M W L} (hq : Pos N b q) {D : Om M → Pre M W L → Prop}
    (hDd : Df M (fun z : Om M × Pre M W L => D z.1 z.2)) (hD : ∀ n r, D n r → ∀ r', Pos N b r' → r' ≤ r → D n r')
    (hd : ∀ n r, Pos N b r → r ≤ q → ∃ r', Pos N b r' ∧ r' ≤ r ∧ D n r') :
    ∃ t, Pos N b t ∧ t ≤ q ∧ ∀ n, D n t := by
  have hDd' : Df M (fun z : Om M × Pre M W L × Pre M W L => D z.1 z.2.2) :=
    hDd.comp (f := fun z : Om M × Pre M W L × Pre M W L => (z.1, z.2.2)) (by fun_prop)
  obtain ⟨s, hs, s0, h⟩ := dc (M := M) (I := fun _ r => Pos N b r ∧ r ≤ q)
    (R := fun n r r' => r' ≤ r ∧ r.ht < r'.ht ∧ D n r') (by fun_prop) (by fun_prop) (x₀ := q) ⟨hq, le_rfl⟩ (by
      rintro n r ⟨hr, hrq⟩
      obtain ⟨r1, h1, h1r, h1D⟩ := hd n r hr hrq
      obtain ⟨r2, h2, h2r, h2h⟩ := exists_ht_lt h1 r1.ht
      exact ⟨r2, ⟨h2, h2r.trans (h1r.trans hrq)⟩, h2r.trans h1r, h1r.1.trans_lt h2h, hD n r1 h1D r2 h2 h2r⟩)
  obtain ⟨d, hd1, hd2⟩ := exists_sup (h := fun n => (s n).ht) (by fun_prop)
  obtain ⟨t, ht, -, -, htle, -⟩ := exists_fusion (b := fun _ => b) hs (fun n => (h n).1.1)
    (fun n => (Pre.le_res_iff (h n).1.1.1).2 (h n).2.1) hd1 hd2 (D := fun _ => False) (by fun_prop) (fun _ h => h.elim)
    (fun _ _ => (Fnt.empty (hne := ⟨d⟩)).mono fun _ h => h.1.elim) (Or.inl fun _ => id) (fun _ => le_rfl)
  exact ⟨t, ht, s0 ▸ htle Om.zero, fun n => hD n _ (h n).2.2.2 t ht (htle (Om.succ n))⟩

/-! ## The countable closed family -/

variable (M W L) in
/-- Relations between conditions and members of `W`: "`A (r, v)`" is read "`r` forces `v ∈ Ẏ`". -/
abbrev Rel : Type := Fn M (Pre M W L × W) Prop

/-- The constructors of relations used in the proof; the family has to be closed under them. -/
inductive Ctor | sub | dec | both | above | amalg | addc | restr | high | hit | closed | pick | lim | limpick

/-- `t` avoids the colour `z` at the points of `F`, at the coordinate `a`. -/
def Avoid (a : L) (z : Col M) (F : Fn M W Prop) (t : Pre M W L) : Prop := ∀ w, F w → w ≤ t.ht → t.col a w ≠ z

@[fun_prop] theorem Df.avoid {f : γ → L} {g : γ → Col M} {h : γ → Fn M W Prop} {i : γ → Pre M W L} (hf : Df M f)
    (hg : Df M g) (hh : Df M h) (hi : Df M i) : Df M (fun c => Avoid (f c) (g c) (h c) (i c)) := by
  simp only [Avoid, ne_eq]; fun_prop

/-- Parameters: relations `A A'`, conditions `p s`, levels `b c` and a coordinate `a`, a colour `z`, a finite set `F`
and a point `x`. -/
def Ctor.prop (N : Names M W L) (A A' : Rel M W L) (p s : Pre M W L) (b c a : L) (z : Col M) (F : Fn M W Prop) (x : W) :
    Ctor → Pre M W L → W → Prop
  | sub => fun r v => Pos N b r ∧ r ≤ p ∧ A (r, v)
  | dec => fun r _ => Pos N b r ∧ (r ≤ s ∨ ∀ r', Pos N b r' → r' ≤ r → ¬ r' ≤ s)
  | both => fun r v => Pos N b r ∧ (∃ t, Pos N b t ∧ r ≤ t ∧ A (t, v)) ∧ ∃ t, Pos N b t ∧ r ≤ t ∧ A' (t, v)
  | above => fun t v => Pos N b t ∧ s ≤ t ∧ A (t, v)
  | amalg => fun t _ => Pos N c t ∧ t ≤ p ∧ t.res a = s ∧ t.ht = s.ht ∧ ∀ v, p.ht < v → v ≤ t.ht → ¬ t.col a v = z
  | addc => fun t _ => Pos N c t ∧ t ≤ p ∧ t.supp a ∧ t.res a = p.res a
  | restr => fun t _ => t = p.res b
  | high => fun r _ => Pos N b r ∧ r ≤ p.res b ∧ x ≤ r.ht
  | hit => fun r v => Pos N a r ∧ ∀ F : Fn M W Prop, Fnt M F → ¬ F v → (∀ w, F w → p.ht < w) → ∀ r', Pos N a r' → r' ≤ r →
      ∃ t, Pos N c t ∧ t ≤ p ∧ t.res a ≤ r' ∧ Avoid a z F t ∧ A (t, v)
  | closed => fun r _ => Pos N a r ∧ ∀ F : Fn M W Prop, Fnt M F → ¬ F x → (∀ w, F w → p.ht < w ∧ w ≤ r.ht) →
      ∃ t, Pos N c t ∧ t ≤ p ∧ r ≤ t.res a ∧ Avoid a z F t ∧ A (t, x)
  | pick => fun t v => Pos N c t ∧ t ≤ p ∧ s ≤ t.res a ∧ Avoid a z F t ∧ A (t, v)
  | lim => fun r v => Pos N b r ∧ ∃ t, Pos N c t ∧ t ≤ p ∧ r ≤ t.res b ∧ A (t, v)
  | limpick => fun t v => Pos N c t ∧ t ≤ p ∧ s ≤ t.res b ∧ A (t, v)

variable (M W L) in
/-- The parameters of the constructors. -/
abbrev Par : Type := Rel M W L × Rel M W L × Pre M W L × Pre M W L × L × L × L × Col M × Fn M W Prop × W

/-- The constructor `k`, with its parameters in a tuple. -/
def Ctor.pr' (N : Names M W L) (k : Ctor) (t : Par M W L) : Pre M W L → W → Prop :=
  k.prop N t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.1
    t.2.2.2.2.2.2.2.2.2

theorem Ctor.df_prop (N : Names M W L) (k : Ctor) : Df M (fun y : Par M W L × Pre M W L × W => k.pr' N y.1 y.2.1 y.2.2) := by
  cases k <;> simp only [Ctor.pr', Ctor.prop] <;> fun_prop

theorem Ctor.df_sec (N : Names M W L) (k : Ctor) (t : Par M W L) : Df M (fun y : Pre M W L × W => k.pr' N t y.1 y.2) :=
  (k.df_prop N).comp (f := fun y : Pre M W L × W => (t, y)) (by fun_prop)

/-- The relation given by a constructor. -/
def Ctor.rel (N : Names M W L) (k : Ctor) (t : Par M W L) : Rel M W L := ⟨fun y => k.pr' N t y.1 y.2, k.df_sec N t⟩

theorem Ctor.df_rel (N : Names M W L) (k : Ctor) : Df M (k.rel N) := Df.lam (k.df_prop N) _

/-- `s` is the successor of the level `a`. -/
def IsSucc (a s : L) : Prop := a < s ∧ ∀ b, a < b → s ≤ b

theorem IsSucc.le_of_lt {a s b : L} (h : IsSucc a s) (hb : b < s) : b ≤ a := by
  by_contra h'; exact absurd (h.2 b (not_le.1 h')) (not_le.2 hb)

/-- The set `H` is closed: this replaces "countable elementary submodel of `H(θ)`". -/
structure Closed (N : Names M W L) (H : M) (d : W) : Prop where
  pair : ∀ x y : M, x ε H → y ε H → pr x y ε H
  mem_d : ∀ x : W, (cd x : M) ε H ↔ x < d
  /-- `d` is a limit of countable cofinality -/
  cof : ∃ e : Om M → W, Df M e ∧ (∀ n, e n < d) ∧ ∀ x, x < d → ∃ n, x < e n
  rels : ∃ R : Om M → Rel M W L, Df M R ∧ (∀ n, (cd (R n) : M) ε H) ∧ ∀ A : Rel M W L, (cd A : M) ε H → ∃ n, R n = A
  ords : Ctb M (fun a : L => (cd a : M) ε H)
  ht_lt : ∀ p : Pre M W L, (cd p : M) ε H → p.ht < d
  supp_sub : ∀ p : Pre M W L, (cd p : M) ε H → ∀ a, p.supp a → (cd a : M) ε H
  succ_mem : ∀ a s : L, IsSucc a s → (cd a : M) ε H → (cd s : M) ε H
  pred_mem : ∀ a s : L, IsSucc a s → (cd s : M) ε H → (cd a : M) ε H
  bot_mem : ∀ a : L, (∀ b, a ≤ b) → (cd a : M) ε H
  top_mem : ∀ a : L, (∀ b, b ≤ a) → (cd a : M) ε H
  col_mem : ∀ z : Col M, (cd z : M) ε H
  fin_mem : ∀ F : Fn M W Prop, Fnt M F → (∀ w, F w → w < d) → (cd F : M) ε H
  /-- witnesses can be found in the family -/
  wit : ∀ A : Rel M W L, (cd A : M) ε H → ∀ v, v < d → (∃ r, A (r, v)) → ∃ r : Pre M W L, (cd r : M) ε H ∧ A (r, v)
  /-- reflection at `d` -/
  refl : ∀ A : Rel M W L, (cd A : M) ε H → (∃ r, A (r, d)) → ∀ e, e < d →
    ∃ u, e < u ∧ u < d ∧ ∃ r : Pre M W L, (cd r : M) ε H ∧ A (r, u)
  ctor' : ∀ (k : Ctor) (t : Par M W L), (cd t : M) ε H → (cd (k.rel N t) : M) ε H

variable (M W) in
/-- The empty finite set. -/
def nof : Fn M W Prop := ⟨fun _ => False, by fun_prop⟩

variable {H : M} {d : W}

theorem Closed.ctor (hM : Closed N H d) (k : Ctor) {A A' : Rel M W L} (hA : (cd A : M) ε H) (hA' : (cd A' : M) ε H)
    {p s : Pre M W L} (hp : (cd p : M) ε H) (hs : (cd s : M) ε H) {b c a : L} (hb : (cd b : M) ε H) (hc : (cd c : M) ε H)
    (ha : (cd a : M) ε H) (z : Col M) {F : Fn M W Prop} (hF : Fnt M F) (hFd : ∀ w, F w → w < d) {x : W} (hx : x < d) :
    (cd (k.rel N (A, A', p, s, b, c, a, z, F, x)) : M) ε H := by
  refine hM.ctor' k _ ?_
  simp only [cd_pair]
  exact hM.pair _ _ hA (hM.pair _ _ hA' (hM.pair _ _ hp (hM.pair _ _ hs (hM.pair _ _ hb (hM.pair _ _ hc (hM.pair _ _ ha
    (hM.pair _ _ (hM.col_mem z) (hM.pair _ _ (hM.fin_mem F hF hFd) ((hM.mem_d x).2 hx)))))))))

/-- The same without a finite set and a point. -/
theorem Closed.ctor₀ (hM : Closed N H d) (k : Ctor) {A A' : Rel M W L} (hA : (cd A : M) ε H) (hA' : (cd A' : M) ε H)
    {p s : Pre M W L} (hp : (cd p : M) ε H) (hs : (cd s : M) ε H) {b c a : L} (hb : (cd b : M) ε H) (hc : (cd c : M) ε H)
    (ha : (cd a : M) ε H) (z : Col M) {x : W} (hx : x < d) :
    (cd (k.rel N (A, A', p, s, b, c, a, z, nof M W, x)) : M) ε H :=
  hM.ctor k hA hA' hp hs hb hc ha z ((Fnt.empty (M := M) (α := W) (hne := ⟨d⟩)).mono fun _ h => h)
    (fun _ h => (show False from h).elim) hx

theorem Closed.rel_ne (hM : Closed N H d) : ∃ A : Rel M W L, (cd A : M) ε H := by
  obtain ⟨R, _, h, _⟩ := hM.rels; exact ⟨R Om.zero, h _⟩

theorem Closed.lt_ne (hM : Closed N H d) : ∃ x : W, x < d := by
  obtain ⟨e, _, h, _⟩ := hM.cof; exact ⟨e Om.zero, h _⟩

/-! ## The preserved property -/

/-- The property that is preserved. It contains the genericity of `q` over the family, and says that the ladder at `d`
meets every set of the extension of the family that contains `d`. -/
def Good (N : Names M W L) (H : M) (d : W) (b : L) (q : Pre M W L) : Prop :=
  Pos N b q ∧ d ≤ q.ht ∧ ∀ A : Rel M W L, (cd A : M) ε H → (∃ r, Pos N b r ∧ r ≤ q ∧ A (r, d)) →
    ∃ u, q.lad d u ∧ ∃ s : Pre M W L, (cd s : M) ε H ∧ Pos N b s ∧ q ≤ s ∧ A (s, u)

@[fun_prop] theorem Df.good {f : γ → L} {g : γ → Pre M W L} (hf : Df M f) (hg : Df M g) :
    Df M (fun c => Good N H d (f c) (g c)) := by unfold Good; fun_prop

variable {b : L} {q : Pre M W L}

theorem Good.mono (h : Good N H d b q) {r : Pre M W L} (hr : Pos N b r) (hrq : r ≤ q) : Good N H d b r := by
  refine ⟨hr, h.2.1.trans hrq.1, fun A hA ⟨r', hr', hle, hAr⟩ => ?_⟩
  obtain ⟨u, hu, s, hs, hsb, hqs, hAs⟩ := h.2.2 A hA ⟨r', hr', hle.trans hrq, hAr⟩
  exact ⟨u, (hrq.2.1 d h.2.1 u).2 hu, s, hs, hsb, hrq.trans hqs, hAs⟩

/-- A good condition decides every condition of the family. -/
theorem Good.le_of_le (h : Good N H d b q) (hM : Closed N H d) (hb : (cd b : M) ε H) {s : Pre M W L} (hs : (cd s : M) ε H)
    {r : Pre M W L} (hr : Pos N b r) (hrq : r ≤ q) (hrs : r ≤ s) : q ≤ s := by
  obtain ⟨A, hA⟩ := hM.rel_ne
  obtain ⟨e, he⟩ := hM.lt_ne
  have hR := hM.ctor₀ .dec hA hA hs hs hb hb hb dflt he
  obtain ⟨u, -, t, -, -, hqt, ht, h1 | h1⟩ := h.2.2 _ hR ⟨r, hr, hrq, hr, Or.inl hrs⟩
  · exact hqt.trans h1
  · exact absurd hrs (h1 r hr (hrq.trans hqt))

/-- Step (b) of the main lemma: the choice of the index `i`. `c u` is the truth value of `(u,d) ∈ Z_a`. -/
theorem Good.exists_index (h : Good N H d b q) (hM : Closed N H d) (hb : (cd b : M) ε H) (c : W → Prop) :
    ∃ q', Pos N b q' ∧ q' ≤ q ∧ ∃ i : Prop, ∀ A : Rel M W L, (cd A : M) ε H → ∀ r, Pos N b r → r ≤ q' → A (r, d) →
      ∃ u, q.lad d u ∧ (c u ↔ i) ∧ ∃ s : Pre M W L, (cd s : M) ε H ∧ Pos N b s ∧ r ≤ s ∧ A (s, u) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨A₀, hA₀, r₀, hr₀, hr₀q, hA₀r, h₀⟩ := hcon q h.1 le_rfl False
  obtain ⟨A₁, hA₁, r₁, hr₁, hr₁r₀, hA₁r, h₁⟩ := hcon r₀ hr₀ hr₀q True
  obtain ⟨e, he⟩ := hM.lt_ne
  have hg₀ := h.mono hr₀ hr₀q
  have hg₁ := h.mono hr₁ (hr₁r₀.trans hr₀q)
  obtain ⟨-, -, p, hp, -⟩ := h.2.2 A₀ hA₀ ⟨r₀, hr₀, hr₀q, hA₀r⟩
  have hR := hM.ctor₀ .both hA₀ hA₁ hp hp hb hb hb dflt he
  obtain ⟨u, hu, s, hs, hsb, hrs, -, ⟨s₀, hs₀, hss₀, hAs₀⟩, s₁, hs₁, hss₁, hAs₁⟩ :=
    hg₁.2.2 _ hR ⟨r₁, hr₁, le_rfl, hr₁, ⟨r₀, hr₀, hr₁r₀, hA₀r⟩, r₁, hr₁, le_rfl, hA₁r⟩
  have hu := ((hr₁r₀.trans hr₀q).2.1 d h.2.1 u).1 hu
  have hud : u < d := q.lad_lt hu
  have hR₀ := hM.ctor₀ .above hA₀ hA₀ hp hs hb hb hb dflt he
  have hR₁ := hM.ctor₀ .above hA₁ hA₁ hp hs hb hb hb dflt he
  obtain ⟨t₀, ht₀, ht₀b, hst₀, hAt₀⟩ := hM.wit _ hR₀ u hud ⟨s₀, hs₀, hss₀, hAs₀⟩
  obtain ⟨t₁, ht₁, ht₁b, hst₁, hAt₁⟩ := hM.wit _ hR₁ u hud ⟨s₁, hs₁, hss₁, hAs₁⟩
  by_cases hcu : c u
  · exact h₁ u hu (iff_true_intro hcu) t₁ ht₁ ht₁b (hrs.trans hst₁) hAt₁
  · exact h₀ u hu (iff_false_intro hcu) t₀ ht₀ ht₀b (hg₀.le_of_le hM hb ht₀ hr₁ hr₁r₀ (hrs.trans hst₀)) hAt₀

end
end Puente
