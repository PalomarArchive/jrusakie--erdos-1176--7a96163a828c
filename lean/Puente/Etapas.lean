module

public import Puente.Cerrada
public import Puente.NoQ
public import Puente.Comparacion

@[expose] public section


/-!
# Every set of pairs is treated at some level, internally

Audit development (Claude Opus 5.6). It follows `Erdos1176/Proof/Stage.lean`, `Capacity.lean` and `Coord.lean`
of the audited development. The cardinal arithmetic is replaced by injections that belong to the model; what is needed
of the levels is listed in the structure `Stg`.
-/

namespace Puente
open OAI.PartitionConsistency

/-- What is required of the levels `L` with greatest level `t`, of the type `T` of the tags, and of the codes `c`. The
tag of a condition decides its height, its ladders and, together with a coordinate, the column of that coordinate. -/
structure Stg (M W T L : Type) [SetModel M] [Cod M W] [Small M W] [LinearOrder W] [IWO M W] [Cod M T] [Small M T]
    [Cod M L] [Small M L] [LinearOrder L] [IWO M L] (t : L) (c : L → Fn M T Prop) : Prop where
  top : ∀ a, a ≤ t
  sq : Sq M T
  key : ∃ ky : Pre M W L → T, Df M ky ∧
    ∀ p q, ky p = ky q → p.ht = q.ht ∧ p.lad = q.lad ∧ ∀ a, p.supp a → q.supp a → ∀ v, p.col a v = q.col a v
  wT : Emb M W T
  om : Emb M (Om M) T
  lev : Emb M L (Fn M T Prop)
  bdd : ∀ f : T → L, Df M f → (∀ x, f x < t) → ∃ b, b < t ∧ ∀ x, f x < b
  dfc : Df M c
  cof : ∀ (X : Fn M T Prop) (b : L), b < t → ∃ a, b ≤ a ∧ a < t ∧ c a = X
  lt : ∃ a, a < t

section
variable {M : Type} [SetModel M] {W T L γ : Type} [Cod M W] [Small M W] [LinearOrder W] [IWO M W] [Om1 M W]
  [Cod M T] [Small M T] [Cod M L] [Small M L] [LinearOrder L] [IWO M L] [Cod M γ]

/-! ## Compatibility is decided by few data -/

/-- **The tags can be sets of natural numbers.** A condition is determined, up to the coordinates that are not common, by
its height, its ladders and columns read through an enumeration of the vertices up to its height, and countably many
tests that tell the coordinates of its support apart. -/
theorem exists_key (hW : Emb M W (Fn M (Om M) Prop)) (hL : Emb M L (Fn M (Fn M (Om M) Prop) Prop)) :
    ∃ ky : Pre M W L → Fn M (Om M) Prop, Df M ky ∧
      ∀ p q, ky p = ky q → p.ht = q.ht ∧ p.lad = q.lad ∧ ∀ a, p.supp a → q.supp a → ∀ v, p.col a v = q.col a v := by
  have hO := Sq.om (M := M)
  have hA := hO.pow
  obtain ⟨en, hen, hen'⟩ := hL
  -- tests that separate two levels
  obtain ⟨g, hg, hg'⟩ := choice (M := M) (α := L × L) (β := Fn M (Om M) Prop)
    (R := fun x s => (en x.1 s ↔ en x.2 s) → x.1 = x.2) (by fun_prop) (fun x => by
      by_contra hn
      push Not at hn
      exact (hn ⟨fun _ => True, by fun_prop⟩).2 (hen' (Fn.ext' fun s => propext (hn s).1)))
  let mask : Fn M (Om M) (Fn M (Om M) Prop) → L → Fn M (Om M) Prop := fun τ a => ⟨fun n => en a (τ n), by fun_prop⟩
  have hmask : Df M (fun z : Fn M (Om M) (Fn M (Om M) Prop) × L => mask z.1 z.2) := Df.lam (by fun_prop) _
  obtain ⟨ts, hts, hts'⟩ := choice (M := M) (α := Pre M W L) (β := Fn M (Om M) (Fn M (Om M) Prop))
    (R := fun p τ => ∀ a b, p.supp a → p.supp b → mask τ a = mask τ b → a = b) (by
      have h1 : Df M (fun z : ((Pre M W L × Fn M (Om M) (Fn M (Om M) Prop)) × L) × L => mask z.1.1.2 z.1.2) :=
        hmask.comp (f := fun z : ((Pre M W L × Fn M (Om M) (Fn M (Om M) Prop)) × L) × L => (z.1.1.2, z.1.2)) (by fun_prop)
      have h2 : Df M (fun z : ((Pre M W L × Fn M (Om M) (Fn M (Om M) Prop)) × L) × L => mask z.1.1.2 z.2) :=
        hmask.comp (f := fun z : ((Pre M W L × Fn M (Om M) (Fn M (Om M) Prop)) × L) × L => (z.1.1.2, z.2)) (by fun_prop)
      fun_prop) (fun p => by
      obtain ⟨e, he⟩ := p.supp_ctbl
      obtain ⟨z, hz, hz'⟩ := Om.exists_unpair (M := M)
      refine ⟨⟨fun n => g (e (z n).1, e (z n).2), by fun_prop⟩, fun a b ha hb h => ?_⟩
      obtain ⟨n, hn⟩ := he a ha
      obtain ⟨m, hm⟩ := he b hb
      obtain ⟨k, hk⟩ := hz' (n, m)
      have h1 : en a (g (e (z k).1, e (z k).2)) = en b (g (e (z k).1, e (z k).2)) := congrFun (congrArg Fn.toFun h) k
      rw [hk] at h1
      simp only [hn, hm] at h1
      exact hg' (a, b) (iff_of_eq h1))
  -- enumerations of the supports and of the initial segments
  obtain ⟨sp, hsp, hsp'⟩ := choice (M := M) (α := Pre M W L) (β := Fn M (Om M) L)
    (R := fun r e => ∀ a, r.supp a → ∃ n, e n = a) (by fun_prop) (fun r => r.supp_ctbl)
  obtain ⟨E, hE, hE'⟩ := choice (M := M) (α := W) (β := Fn M (Om M) W)
    (R := fun v e => ∀ w, w ≤ v → ∃ n, e n = w) (by fun_prop) (fun v => Om1.seg v)
  let k1 : Pre M W L → Fn M (Om M × Om M) Prop := fun p => ⟨fun z => p.lad (E p.ht z.1) (E p.ht z.2), by fun_prop⟩
  have hk1 : Df M k1 := Df.lam (by fun_prop) _
  let k2 : Pre M W L × Om M → Fn M (Om M) (Col M) := fun x => ⟨fun m => x.1.col (sp x.1 x.2) (E x.1.ht m), by fun_prop⟩
  have hk2 : Df M k2 := Df.lam (by fun_prop) _
  have hm2 : Df M (fun z : Pre M W L × Om M => mask (ts z.1) (sp z.1 z.2)) :=
    hmask.comp (f := fun z : Pre M W L × Om M => (ts z.1, sp z.1 z.2)) (by fun_prop)
  let k3 : Pre M W L → Fn M (Om M) (Prop × Fn M (Om M) Prop × Fn M (Om M) (Col M)) := fun p =>
    ⟨fun n => (p.supp (sp p n), mask (ts p) (sp p n), k2 (p, n)), by
      have : Df M (fun n => mask (ts p) (sp p n)) := hm2.comp (f := fun n : Om M => (p, n)) (by fun_prop)
      fun_prop⟩
  have hk3 : Df M k3 := Df.lam (by fun_prop) _
  -- the data are coded by a set of natural numbers
  have hC : Emb M (Col M) (Fn M (Om M) Prop) := (hO.le_prod hO.prop_le (Emb.refl _)).trans Emb.sng
  have hcode : Emb M (W × Fn M (Om M × Om M) Prop × Fn M (Om M) (Fn M (Om M) Prop) ×
      Fn M (Om M) (Prop × Fn M (Om M) Prop × Fn M (Om M) (Col M))) (Fn M (Om M) Prop) :=
    hA.le_prod hW (hA.le_prod hO.emb.pow (hA.le_prod (Emb.fn hO (Emb.refl _) (Emb.refl _))
      (Emb.fn hO (Emb.refl _) (hA.le_prod hA.prop_le (hA.le_prod (Emb.refl _) (Emb.fn hO (Emb.refl _) hC))))))
  obtain ⟨cq, hcq, hcq'⟩ := hcode
  refine ⟨fun p => cq (p.ht, k1 p, ts p, k3 p), by fun_prop, fun p q he => ?_⟩
  have he := hcq' he
  have e1 : p.ht = q.ht := congrArg (fun k => k.1) he
  have e2 : k1 p = k1 q := congrArg (fun k => k.2.1) he
  have e3 : ts p = ts q := congrArg (fun k => k.2.2.1) he
  have e4 : k3 p = k3 q := congrArg (fun k => k.2.2.2) he
  have ladle : ∀ p q : Pre M W L, p.ht = q.ht → k1 p = k1 q → ∀ v u, p.lad v u → q.lad v u := by
    intro p q e1 e2 v u h
    have hv : v ≤ p.ht := by
      by_contra hv; exact p.lad_out (not_le.1 hv) u h
    obtain ⟨n, hn⟩ := hE' p.ht v hv
    obtain ⟨m, hm⟩ := hE' p.ht u ((p.lad_lt h).le.trans hv)
    have h1 : p.lad (E p.ht n) (E p.ht m) = q.lad (E q.ht n) (E q.ht m) := congrFun (congrArg Fn.toFun e2) (n, m)
    rw [← e1, hn, hm] at h1
    exact h1.mp h
  refine ⟨e1, ?_, fun a ha hb v => ?_⟩
  · funext v u
    exact propext ⟨ladle p q e1 e2 v u, ladle q p e1.symm e2.symm v u⟩
  · rcases le_or_gt v p.ht with hv | hv
    · obtain ⟨n, hn⟩ := hsp' p a ha
      obtain ⟨m, hm⟩ := hE' p.ht v hv
      have h1 : ((p.supp (sp p n), mask (ts p) (sp p n), k2 (p, n)) : Prop × Fn M (Om M) Prop × Fn M (Om M) (Col M)) =
          (q.supp (sp q n), mask (ts q) (sp q n), k2 (q, n)) := congrFun (congrArg Fn.toFun e4) n
      have h2 : p.supp (sp p n) = q.supp (sp q n) := congrArg (fun k => k.1) h1
      have h3 : mask (ts p) (sp p n) = mask (ts q) (sp q n) := congrArg (fun k => k.2.1) h1
      have h4 : k2 (p, n) = k2 (q, n) := congrArg (fun k => k.2.2) h1
      rw [hn] at h2 h3
      rw [e3] at h3
      have h5 : a = sp q n := hts' q a _ hb (h2.mp ha) h3
      have h6 : p.col (sp p n) (E p.ht m) = q.col (sp q n) (E q.ht m) := congrFun (congrArg Fn.toFun h4) m
      rwa [hn, ← h5, ← e1, hm] at h6
    · rw [p.col_out (Or.inr hv), q.col_out (Or.inr (e1 ▸ hv))]

/-- Legality is inherited when the ladders and the column are unchanged. -/
theorem legal_merge {N : Names M W L} {p r : Pre M W L} {a : L} (hp : Lgl N (a, p)) (h : r ≤ p) (h1 : r.ht = p.ht)
    (h2 : r.lad = p.lad) (h3 : ∀ v, r.col a v = p.col a v) : Lgl N (a, r) := by
  rw [legal_iff]
  intro v hv u hu huv
  rw [h1] at hv
  rw [h2] at hu
  rw [h3, h3] at huv
  rw [h3]
  exact (legal_iff.1 hp v hv u hu huv).mono (Pre.res_mono h a)

/-- Conditions with the same data are compatible, for every choice of the names. -/
theorem key_linked {N : Names M W L} {t : L} {p q : Pre M W L} (hp : Pos N t p) (hq : Pos N t q) (h1 : p.ht = q.ht)
    (h2 : p.lad = q.lad) (h3 : ∀ a, p.supp a → q.supp a → ∀ v, p.col a v = q.col a v) :
    ∃ r, Pos N t r ∧ r ≤ p ∧ r ≤ q := by
  classical
  let r : Pre M W L := Pre.mk p.ht p.lad (fun a => p.supp a ∨ q.supp a)
    (fun a v => if p.supp a then p.col a v else q.col a v) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ _ => p.lad_lt) (fun _ _ => p.lad_fin) (fun _ => p.lad_out) (p.supp_ctbl.union q.supp_ctbl) (fun a v h => by
      split_ifs with ha
      · exact p.col_out (h.imp_left fun h1 _ => h1 (Or.inl ha))
      · exact q.col_out (h.imp (fun h1 h2 => h1 (Or.inr h2)) fun h' => h1 ▸ h'))
  have cp : ∀ a, p.supp a → ∀ v, r.col a v = p.col a v := fun a ha v => ite_eq_left ha
  have cq : ∀ a, q.supp a → ∀ v, r.col a v = q.col a v := fun a ha v => by
    by_cases hb : p.supp a
    · exact (cp a hb v).trans (h3 a hb ha v)
    · exact ite_eq_right hb
  have rp : r ≤ p := ⟨le_rfl, fun _ _ _ => Iff.rfl, fun _ => Or.inl, fun a ha v _ => cp a ha v⟩
  have rq : r ≤ q := ⟨h1.ge, fun v _ u => by change p.lad v u ↔ _; rw [h2], fun _ => Or.inr, fun a ha v _ => cq a ha v⟩
  refine ⟨r, ⟨fun a ha => ha.elim (hp.1 a) (hq.1 a), fun a ha => ?_⟩, rp, rq⟩
  rcases ha with ha | ha
  · exact legal_merge (hp.2 a ha) rp rfl rfl (cp a ha)
  · exact legal_merge (hq.2 a ha) rq h1 h2 (cq a ha)

/-! ## Supports and heights can be increased -/

theorem exists_mem_supp {N : Names M W L} {t : L} {p : Pre M W L} (hp : Pos N t p) {a : L} (ha : a < t) (e : W) :
    ∃ q, Pos N t q ∧ q ≤ p ∧ q.supp a ∧ e < q.ht := by
  have key : ∃ q, Pos N t q ∧ q ≤ p ∧ q.supp a := by
    by_cases hap : p.supp a
    · exact ⟨p, hp, le_rfl, hap⟩
    obtain ⟨m, -, hm⟩ := (inferInstance : IWO M W).min (p := fun _ => True) (by fun_prop) ⟨p.ht, trivial⟩
    have hm : ∀ v, m ≤ v := fun v => hm v trivial
    obtain ⟨b, hab, hbt⟩ := exists_succ M ha
    have hpb : Pos N b (p.res b) := hp.res b
    have hpa : Pos N a (p.res b) :=
      ⟨fun a' ha' => lt_of_le_of_ne (hab.le_of_lt ha'.2) fun h => hap (h ▸ ha'.1), hpb.2⟩
    obtain ⟨r, h1, h2, h3, h4, -, -, h7⟩ := exists_ext (p.res b) (S := fun a' => a' = a) (by fun_prop) (Ctb.single a) m
      (f := fun _ _ => dflt) (by fun_prop) (z := fun _ => dflt) (by fun_prop) (hm _)
    have hr : Pos N b r := ext_mem hpa hab.1.le (fun a' (h : a' = a) => h.ge) (fun a' (h : a' = a) => h ▸ hab.1) h1 h2 h3 h4 h7
      (fun a' _ v hv u hu _ => absurd ((p.res b).lad_lt hu) (not_lt.2 (hv.trans (hm u))))
    have hrp : r ≤ p.res b := ⟨h1.ge, fun v _ u => by rw [h2], fun a' h => (h3 a').2 (Or.inl h),
      fun a' ha' v _ => h4 a' (fun h => hap (h ▸ ha'.1)) v⟩
    obtain ⟨q, hq, hqp, hqr, -, -⟩ := exists_amalgam hbt hp hr hrp (z := fun _ => dflt) (by fun_prop)
    refine ⟨q, hq, hqp, ?_⟩
    have : (q.res b).supp a := by rw [hqr]; exact (h3 a).2 (Or.inr rfl)
    exact this.1
  obtain ⟨q, hq, hqp, haq⟩ := key
  obtain ⟨r, hr, hrq, he⟩ := exists_ht_lt hq e
  exact ⟨r, hr, hrq.trans hqp, hrq.2.2.1 a haq, he⟩

theorem exists_pos (N : Names M W L) (t : L) (v : W) : ∃ p, Pos N t p := by
  have : Nonempty W := ⟨v⟩
  have : Nonempty L := ⟨t⟩
  exact ⟨Pre.mk v (fun _ _ => False) (fun _ => False) (fun _ _ => dflt) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ _ h => h.elim) (fun _ _ _ => Fnt.empty.mono fun _ h => h.1) (fun _ _ _ h => h) Fnt.empty.ctb (fun _ _ _ => rfl),
    fun _ h => (show False from h).elim, fun _ h => (show False from h).elim⟩

/-! ## Tables and names -/

variable {t : L} {c : L → Fn M T Prop}

variable (M W T L) in
/-- The tables: partial functions from the tags and the pairs of vertices to the preconditions. -/
abbrev Tab : Type := Fn M (T × W × W) (Prop × Pre M W L)

theorem pre_emb (hS : Stg M W T L t c) : Emb M (Pre M W L) (Fn M T Prop) := by
  obtain ⟨ky, hky, hky'⟩ := hS.key
  obtain ⟨sp, hsp, hsp'⟩ := choice (M := M) (α := Pre M W L) (β := Fn M (Om M) L)
    (R := fun r e => ∀ a, r.supp a → ∃ n, e n = a) (by fun_prop) (fun r => r.supp_ctbl)
  have hP := hS.sq.pow
  have h1 : Emb M (T × Fn M (Om M) L × Fn M (Om M) Prop) (Fn M T Prop) :=
    hP.le_prod Emb.sng (hP.le_prod (Emb.fn hS.sq hS.om hS.lev) hS.om.pow)
  refine Emb.trans ⟨fun p => (ky p, sp p, ⟨fun n => p.supp (sp p n), by fun_prop⟩), ?_, fun p q h => ?_⟩ h1
  · have h2 : Df M (fun p : Pre M W L => (⟨fun n => p.supp (sp p n), by fun_prop⟩ : Fn M (Om M) Prop)) :=
      Df.lam (by fun_prop) _
    exact hky.pair (hsp.pair h2)
  · have e1 : ky p = ky q := congrArg Prod.fst h
    have e2 : sp p = sp q := congrArg (fun z : T × Fn M (Om M) L × Fn M (Om M) Prop => z.2.1) h
    have e3 := congrArg (fun z : T × Fn M (Om M) L × Fn M (Om M) Prop => z.2.2) h
    obtain ⟨k1, k2, k3⟩ := hky' p q e1
    have e3' : ∀ n, p.supp (sp p n) ↔ q.supp (sp q n) := fun n => iff_of_eq (congrFun (congrArg Fn.toFun e3) n)
    have hs : ∀ a, p.supp a ↔ q.supp a := fun a => ⟨fun ha => by
      obtain ⟨n, hn⟩ := hsp' p a ha
      have := (e3' n).1 (by rwa [hn])
      rwa [← e2, hn] at this, fun ha => by
      obtain ⟨n, hn⟩ := hsp' q a ha
      have := (e3' n).2 (by rwa [hn])
      rwa [e2, hn] at this⟩
    refine Pre.ext' k1 (fun v u => by rw [k2]) hs fun a v => ?_
    by_cases ha : p.supp a
    · exact k3 a ha ((hs a).1 ha) v
    · rw [p.col_out (Or.inl ha), q.col_out (Or.inl fun h => ha ((hs a).2 h))]

theorem index_emb (hS : Stg M W T L t c) : Emb M (T × W × W) T :=
  hS.sq.le_prod (Emb.refl _) (hS.sq.le_prod hS.wT hS.wT)

theorem tab_surj [hne : Nonempty (Pre M W L)] (hS : Stg M W T L t c) :
    ∃ σ : Fn M T Prop → Tab M W T L, Df M σ ∧ Function.Surjective σ := by
  have : Nonempty (Tab M W T L) := ⟨⟨fun _ => (False, hne.some), by fun_prop⟩⟩
  exact Emb.surj (Emb.fn hS.sq (index_emb hS) (hS.sq.pow.le_prod hS.sq.pow.prop_le (pre_emb hS)))

/-- The names treat every table at cofinally many levels. -/
def Univ (T : Type) [Cod M T] (N : Names M W L) (t : L) : Prop :=
  ∀ (D : Tab M W T L) (b : L), b < t → ∃ a, b ≤ a ∧ a < t ∧
    ∀ r u v, N (a, r, u, v) ↔ ∃ k d, D (k, u, v) = (True, d) ∧ r ≤ d

theorem exists_names [Nonempty (Pre M W L)] (hS : Stg M W T L t c) : ∃ N : Names M W L, Univ T N t := by
  obtain ⟨σ, hσ, hσ'⟩ := tab_surj hS
  have := hS.dfc
  refine ⟨⟨fun z => ∃ k d, σ (c z.1) (k, z.2.2.1, z.2.2.2) = (True, d) ∧ z.2.1 ≤ d, by fun_prop⟩, fun D b hb => ?_⟩
  obtain ⟨X, hX⟩ := hσ' D
  obtain ⟨a, hba, hat, ha⟩ := hS.cof X b hb
  refine ⟨a, hba, hat, fun r u v => ?_⟩
  change (∃ k d, σ (c a) (k, u, v) = (True, d) ∧ r ≤ d) ↔ _
  rw [ha, hX]

/-- The supports of the entries of a table have a common bound below the greatest level. -/
theorem bound_supp (hS : Stg M W T L t c) (i₀ : T × W × W) {D : T × W × W → Prop × Pre M W L}
    (hD : Df M D) (hDt : ∀ i, (D i).1 → (D i).2.Below t) : ∃ b, b < t ∧ ∀ i, (D i).1 → (D i).2.Below b := by
  classical
  obtain ⟨a₀, ha₀⟩ := hS.lt
  obtain ⟨sp, hsp, hsp'⟩ := choice (M := M) (α := Pre M W L) (β := Fn M (Om M) L)
    (R := fun r e => ∀ a, r.supp a → ∃ n, e n = a) (by fun_prop) (fun r => r.supp_ctbl)
  have : Nonempty ((T × W × W) × Om M) := ⟨(i₀, Om.zero)⟩
  obtain ⟨g, hg, hg'⟩ := Emb.surj (hS.sq.le_prod (index_emb hS) hS.om)
  let f : T → L := fun x => if (D (g x).1).1 ∧ sp (D (g x).1).2 (g x).2 < t then sp (D (g x).1).2 (g x).2 else a₀
  obtain ⟨b, hb, hb'⟩ := hS.bdd f (by simp only [f]; fun_prop) (fun x => by
    simp only [f]; split_ifs with h
    · exact h.2
    · exact ha₀)
  refine ⟨b, hb, fun i hi a ha => ?_⟩
  obtain ⟨n, hn⟩ := hsp' _ a ha
  obtain ⟨x, hx⟩ := hg' (i, n)
  have := hb' x
  simp only [f, hx, hn, hi, hDt i hi a ha, and_self, ite_true] at this
  exact this

/-- Every name of a set of pairs is reflected by one level, for all the pairs at once. -/
theorem exists_coordinate (hS : Stg M W T L t c) {N : Names M W L} (hN : Univ T N t) (v₀ : W)
    (Z : Fn M (Pre M W L × W × W) Prop) (hm : ∀ {p q u v}, q ≤ p → Z (p, u, v) → Z (q, u, v)) :
    ∃ a, a < t ∧ ∀ p, Pos N t p → p.supp a → ∀ v, v ≤ p.ht → ∀ u, p.lad v u → p.col a u = p.col a v →
      Frc (Pos N t) (fun r => Z (r, u, v)) p (p.col a v).1 := by
  obtain ⟨ky, hky, hky'⟩ := hS.key
  obtain ⟨p₀, -⟩ := exists_pos N t v₀
  -- the table of the witnesses
  obtain ⟨D, hD, hD'⟩ := choice (M := M) (α := T × W × W) (β := Prop × Pre M W L)
    (R := fun i y => (y.1 → Pos N t y.2 ∧ ky y.2 = i.1 ∧ Z (y.2, i.2.1, i.2.2)) ∧
      ((∃ d, Pos N t d ∧ ky d = i.1 ∧ Z (d, i.2.1, i.2.2)) → y.1)) (by fun_prop) (fun i => by
      by_cases h : ∃ d, Pos N t d ∧ ky d = i.1 ∧ Z (d, i.2.1, i.2.2)
      · obtain ⟨d, hd⟩ := h
        exact ⟨(True, d), fun _ => hd, fun _ => trivial⟩
      · exact ⟨(False, p₀), fun h => h.elim, fun h' => (h h').elim⟩)
  obtain ⟨b, hb, hb'⟩ := bound_supp hS (ky p₀, v₀, v₀) hD fun i hi => ((hD' i).1 hi).1.1
  obtain ⟨a, hba, hat, ha⟩ := hN ⟨D, hD⟩ b hb
  refine ⟨a, hat, fun p hp hap v hv u hu huv => ?_⟩
  obtain ⟨h1, h2⟩ := legal_iff.1 (hp.2 a hap) v hv u hu huv
  refine ⟨fun hi r hr hrp hZ => ?_, fun hi r hr hrp => ?_⟩
  · -- a member would be compatible with its witness
    have hs := (hD' (ky r, u, v)).2 ⟨r, hr, rfl, hZ⟩
    obtain ⟨hdp, hdk, -⟩ := (hD' (ky r, u, v)).1 hs
    obtain ⟨k1, k2, k3⟩ := hky' r _ hdk.symm
    obtain ⟨s, hsp, hsr, hsd⟩ := key_linked hr hdp k1 k2 k3
    have hda : (D (ky r, u, v)).2.Below a := (hb' _ hs).mono hba
    refine h1 hi (s.res a) (hsp.res a) (Pre.res_mono (hsr.trans hrp) a) ?_
    exact (ha _ _ _).2 ⟨ky r, (D (ky r, u, v)).2, Prod.ext (propext ⟨fun _ => trivial, fun _ => hs⟩) rfl,
      (Pre.le_res_iff hda).2 hsd⟩
  · obtain ⟨s, hs, hsr, hsN⟩ := h2 hi (r.res a) (hr.res a) (Pre.res_mono hrp a)
    obtain ⟨k, d, hd, hsd⟩ := (ha s u v).1 hsN
    obtain ⟨q, hq, hqr, hqs, -, -⟩ := exists_amalgam hat.le hr hs hsr (z := fun _ => dflt) (by fun_prop)
    have hqs' : q ≤ s := hqs ▸ q.le_res a
    have hd : D (k, u, v) = (True, d) := hd
    have h := (hD' (k, u, v)).1 (by rw [hd]; trivial)
    rw [hd] at h
    exact ⟨q, hq, hqr, hm (hqs'.trans hsd) h.2.2⟩

/-! ## The core -/

instance {N : Names M W L} {t : L} : Fact (Df M (Pos N t)) := ⟨Df.pos (Df.const t) Df.id⟩

instance {N : Names M W L} {t : L} : DfOrder M {p : Pre M W L // Pos N t p} where
  le' := (DfOrder.le' (M := M) (P := Pre M W L)).comp
    (f := fun z : {p : Pre M W L // Pos N t p} × {p : Pre M W L // Pos N t p} => (z.1.1, z.2.1)) (by fun_prop)

/-- The forcing notion and its graph satisfy all that is needed for the negation of Problem 1176. -/
theorem exists_core (hS : Stg M W T L t c) (v₀ : W) : ∃ N : Names M W L,
    Core M W {p : Pre M W L // Pos N t p} (fun p u v => v ≤ p.1.ht ∧ p.1.lad v u) := by
  have : Nonempty (Pre M W L) := by
    obtain ⟨p, -⟩ := exists_pos (M := M) (W := W) ⟨fun _ => False, by fun_prop⟩ t v₀
    exact ⟨p⟩
  obtain ⟨N, hN⟩ := exists_names hS
  refine ⟨N, ?_⟩
  exact {
    ne := by
      obtain ⟨p, hp⟩ := exists_pos N t v₀
      exact ⟨⟨p, hp⟩⟩
    ctb := fun a => (Om1.seg a).mono fun b hb => hb.le
    two := by
      obtain ⟨d, hd, -⟩ := exists_gt2 M v₀ v₀
      exact ⟨v₀, d, hd.ne⟩
    df := by fun_prop
    lt := fun {p _ _} h => p.1.lad_lt h.2
    mono := fun {p q u v} hq h => ⟨h.1.trans hq.1, (hq.2.1 v h.1 u).2 h.2⟩
    mono_edge := by
      intro F hF hm p hp
      let F' : Fn M ({p : Pre M W L // Pos N t p} × W × Om M) Prop := ⟨_, hF⟩
      obtain ⟨q, hq, hqp, v, hv, u, hu, n, ⟨x, hx, h1⟩, y, hy, h2⟩ := exists_monochromatic_edge N hS.top
        (F := fun r v n => ∃ x : {p : Pre M W L // Pos N t p}, r ≤ x.1 ∧ F' (x, v, n)) (by fun_prop)
        (by rintro p q v n hq ⟨x, hx, h⟩; exact ⟨x, hq.trans hx, h⟩) p.2 (fun q hq hqp v => by
          obtain ⟨r, hr, n, hn⟩ := hp ⟨q, hq⟩ hqp v
          exact ⟨r.1, r.2, hr, n, r, le_rfl, hn⟩)
      exact ⟨⟨q, hq⟩, hqp, u, v, n, ⟨hv, hu⟩, hm (q := ⟨q, hq⟩) hx h1, hm (q := ⟨q, hq⟩) hy h2⟩
    column := by
      intro Z hZ hm
      let Z' : Fn M ({p : Pre M W L // Pos N t p} × W × W) Prop := ⟨_, hZ⟩
      obtain ⟨a, hat, ha⟩ := exists_coordinate hS hN v₀
        ⟨fun z => ∃ x : {p : Pre M W L // Pos N t p}, z.1 ≤ x.1 ∧ Z' (x, z.2.1, z.2.2), by fun_prop⟩
        (by rintro p q u v hq ⟨x, hx, h⟩; exact ⟨x, hq.trans hx, h⟩)
      obtain ⟨e, he, he'⟩ := (Sq.om (M := M)).le_prod Sq.om.prop_le (Emb.refl (Om M))
      refine ⟨fun q v n => v ≤ q.1.ht ∧ q.1.supp a ∧ e (q.1.col a v) = n, fun n => ∃ k : Col M, e k = n ∧ k.1,
        by fun_prop, ?_, ?_, ?_, ?_⟩
      · rintro p q v n hq ⟨h1, h2, h3⟩
        exact ⟨h1.trans hq.1, hq.2.2.1 a h2, by rw [hq.2.2.2 a h2 v h1]; exact h3⟩
      · rintro p v n m ⟨_, _, h⟩ ⟨_, _, h'⟩
        exact h.symm.trans h'
      · intro p v
        obtain ⟨q, hq, hqp, haq, hv⟩ := exists_mem_supp p.2 hat v
        exact ⟨⟨q, hq⟩, hqp, _, hv.le, haq, rfl⟩
      · rintro p u v n ⟨hv, hu⟩ ⟨_, hap, h1⟩ ⟨_, _, h2⟩
        have hc : p.1.col a u = p.1.col a v := he' (h1.trans h2.symm)
        obtain ⟨h3, h4⟩ := ha p.1 p.2 hap v hv u hu hc
        have hb : (∃ k : Col M, e k = n ∧ k.1) ↔ (p.1.col a v).1 :=
          ⟨fun ⟨k, hk, hk'⟩ => by rwa [← he' (hk.trans h2.symm)], fun h => ⟨_, h2, h⟩⟩
        refine ⟨fun hbit q hq => ?_, fun hbit q hq hz => ?_⟩
        · obtain ⟨r, hr, hrq, x, hx, hxZ⟩ := h4 (hb.1 hbit) q.1 q.2 hq
          exact ⟨⟨r, hr⟩, hrq, hm (q := ⟨r, hr⟩) hx hxZ⟩
        · exact h3 (fun h => hbit (hb.2 h)) q.1 q.2 hq ⟨q, le_rfl, hz⟩ }

end

#print axioms exists_core

end Puente
