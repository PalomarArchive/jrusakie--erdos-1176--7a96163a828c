module

public import Puente.Hartogs

@[expose] public section


/-!
# The flat forcing inside an arbitrary model of ZFC

Audit development (Claude Opus 5.6). This file and the next ones follow `Erdos1176/Proof/Flat.lean`,
`Fusion.lean`, `Good.lean`, `Succ.lean`, `Steps.lean`, `Closed.lean`, `Stage.lean`, `Capacity.lean` and `Coord.lean` of
the audited development (Apache 2.0, see its NOTICE). The statements are changed so that every object belongs to the
model `M`, which may be ill founded: "set", "countable", "finite", "well-ordered" and "function" are those of `M`.

`W` plays the role of `ω₁`, and `L` that of the levels of the iteration. The levels have a greatest member in the
application, and a coordinate is a level below another one, so no `WithTop` is needed.
-/

namespace Puente
open OAI.PartitionConsistency

/-- `W` is the `ω₁` of the model: initial segments are countable, and countable sets are bounded. -/
class Om1 (M : Type) [SetModel M] (W : Type) [Cod M W] [LinearOrder W] : Prop where
  seg : ∀ v : W, Ctb M (fun w => w ≤ v)
  bdd : ∀ s : W → Prop, Ctb M s → ∃ v, ∀ w, s w → w < v

/-- The colours: an index and a number. -/
abbrev Col (M : Type) [SetModel M] : Type := Prop × Om M

section
variable {M : Type} [SetModel M] {W L γ : Type} [Cod M W] [Small M W] [LinearOrder W] [IWO M W]
  [Cod M L] [Small M L] [LinearOrder L] [IWO M L] [Cod M γ]

/-- The colour used where nothing is prescribed. -/
noncomputable def dflt : Col M := (False, Om.zero)

variable (M W L) in
/-- The data of a precondition. -/
abbrev PreT : Type := W × Fn M (W × W) Prop × Fn M L Prop × Fn M (L × W) (Col M)

/-- The laws of a precondition. -/
structure PreT.Ok (p : PreT M W L) : Prop where
  lad_lt : ∀ v u, p.2.1 (v, u) → u < v
  lad_fin : ∀ v e, e < v → Fnt M (fun u => p.2.1 (v, u) ∧ u ≤ e)
  lad_out : ∀ v, p.1 < v → ∀ u, ¬ p.2.1 (v, u)
  supp_ctbl : Ctb M (fun a => p.2.2.1 a)
  col_out : ∀ a v, (¬ p.2.2.1 a ∨ p.1 < v) → p.2.2.2 (a, v) = dflt

theorem ok_df : Df M (PreT.Ok : PreT M W L → Prop) :=
  Df.congrP (p := fun p : PreT M W L => (∀ v u, p.2.1 (v, u) → u < v) ∧
    (∀ v e, e < v → Fnt M (fun u => p.2.1 (v, u) ∧ u ≤ e)) ∧ (∀ v, p.1 < v → ∀ u, ¬ p.2.1 (v, u)) ∧
      Ctb M (fun a => p.2.2.1 a) ∧ ∀ a v, (¬ p.2.2.1 a ∨ p.1 < v) → p.2.2.2 (a, v) = dflt) (by fun_prop)
    fun _ => ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

instance : Fact (Df M (PreT.Ok : PreT M W L → Prop)) := ⟨ok_df⟩

variable (M W L) in
/-- A flat precondition: a countable ladder system together with countably many countable partial functions into the
colours. -/
def Pre : Type := {p : PreT M W L // p.Ok}

noncomputable instance : Cod M (Pre M W L) := inferInstanceAs (Cod M {p : PreT M W L // p.Ok})
instance : Small M (Pre M W L) := inferInstanceAs (Small M {p : PreT M W L // p.Ok})

namespace Pre

/-- the height -/
def ht (p : Pre M W L) : W := p.1.1
/-- `p.lad v u` means that `uv` is an edge of the graph, and `u < v` -/
def lad (p : Pre M W L) (v u : W) : Prop := p.1.2.1 (v, u)
/-- the support -/
def supp (p : Pre M W L) (a : L) : Prop := p.1.2.2.1 a
/-- the partial partitions -/
def col (p : Pre M W L) (a : L) (v : W) : Col M := p.1.2.2.2 (a, v)

theorem df_val {f : γ → Pre M W L} (hf : Df M f) : Df M (fun c => (f c).1) := hf

variable (p : Pre M W L)
theorem lad_lt {v u : W} (h : p.lad v u) : u < v := p.2.lad_lt v u h
theorem lad_fin {v e : W} (h : e < v) : Fnt M (fun u => p.lad v u ∧ u ≤ e) := p.2.lad_fin v e h
theorem lad_out {v : W} (h : p.ht < v) (u : W) : ¬ p.lad v u := p.2.lad_out v h u
theorem supp_ctbl : Ctb M p.supp := p.2.supp_ctbl
theorem col_out {a : L} {v : W} (h : ¬ p.supp a ∨ p.ht < v) : p.col a v = dflt := p.2.col_out a v h

end Pre

@[fun_prop] theorem Df.ht {f : γ → Pre M W L} (hf : Df M f) : Df M (fun c => (f c).ht) := by
  have := Pre.df_val hf; unfold Pre.ht; fun_prop
@[fun_prop] theorem Df.lad {f : γ → Pre M W L} {g h : γ → W} (hf : Df M f) (hg : Df M g) (hh : Df M h) :
    Df M (fun c => (f c).lad (g c) (h c)) := by
  have := Pre.df_val hf; unfold Pre.lad; fun_prop
@[fun_prop] theorem Df.supp {f : γ → Pre M W L} {g : γ → L} (hf : Df M f) (hg : Df M g) :
    Df M (fun c => (f c).supp (g c)) := by
  have := Pre.df_val hf; unfold Pre.supp; fun_prop
@[fun_prop] theorem Df.col {f : γ → Pre M W L} {g : γ → L} {h : γ → W} (hf : Df M f) (hg : Df M g) (hh : Df M h) :
    Df M (fun c => (f c).col (g c) (h c)) := by
  have := Pre.df_val hf; unfold Pre.col; fun_prop

namespace Pre

/-- The constructor. -/
def mk (ht : W) (lad : W → W → Prop) (supp : L → Prop) (col : L → W → Col M) (hlad : Df M (fun z : W × W => lad z.1 z.2))
    (hsupp : Df M supp) (hcol : Df M (fun z : L × W => col z.1 z.2)) (h1 : ∀ v u, lad v u → u < v)
    (h2 : ∀ v e, e < v → Fnt M (fun u => lad v u ∧ u ≤ e)) (h3 : ∀ v, ht < v → ∀ u, ¬ lad v u) (h4 : Ctb M supp)
    (h5 : ∀ a v, (¬ supp a ∨ ht < v) → col a v = dflt) : Pre M W L :=
  ⟨(ht, ⟨_, hlad⟩, ⟨_, hsupp⟩, ⟨_, hcol⟩), ⟨h1, h2, h3, h4, h5⟩⟩

theorem ext' {p q : Pre M W L} (h1 : p.ht = q.ht) (h2 : ∀ v u, p.lad v u ↔ q.lad v u) (h3 : ∀ a, p.supp a ↔ q.supp a)
    (h4 : ∀ a v, p.col a v = q.col a v) : p = q :=
  Subtype.ext (Prod.ext h1 (Prod.ext (Fn.ext' fun z => propext (h2 z.1 z.2)) (Prod.ext (Fn.ext' fun a => propext (h3 a))
    (Fn.ext' fun z => h4 z.1 z.2))))

/-- `q ≤ p`: `q` extends `p`. -/
instance : PartialOrder (Pre M W L) where
  le q p := p.ht ≤ q.ht ∧ (∀ v, v ≤ p.ht → ∀ u, q.lad v u ↔ p.lad v u) ∧ (∀ a, p.supp a → q.supp a) ∧
    ∀ a, p.supp a → ∀ v, v ≤ p.ht → q.col a v = p.col a v
  le_refl p := ⟨le_rfl, fun _ _ _ => Iff.rfl, fun _ h => h, fun _ _ _ _ => rfl⟩
  le_trans r q p h h' := ⟨h'.1.trans h.1, fun v hv u => (h.2.1 v (hv.trans h'.1) u).trans (h'.2.1 v hv u),
    fun a ha => h.2.2.1 a (h'.2.2.1 a ha),
    fun a ha v hv => (h.2.2.2 a (h'.2.2.1 a ha) v (hv.trans h'.1)).trans (h'.2.2.2 a ha v hv)⟩
  le_antisymm p q h h' := by
    have hht : p.ht = q.ht := le_antisymm h'.1 h.1
    have hs : ∀ a, p.supp a ↔ q.supp a := fun a => ⟨h'.2.2.1 a, h.2.2.1 a⟩
    refine Pre.ext' hht (fun v u => ?_) hs (fun a v => ?_)
    · rcases le_or_gt v q.ht with hv | hv
      · exact h.2.1 v hv u
      · exact iff_of_false (p.lad_out (hht ▸ hv) u) (q.lad_out hv u)
    · by_cases hc : q.supp a ∧ v ≤ q.ht
      · exact h.2.2.2 a hc.1 v hc.2
      · have hc' : ¬ q.supp a ∨ q.ht < v := by
          rcases not_and_or.1 hc with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (not_le.1 h1)
        rw [q.col_out hc', p.col_out (by rwa [hs, hht])]

theorem le_def {q p : Pre M W L} : q ≤ p ↔ p.ht ≤ q.ht ∧ (∀ v, v ≤ p.ht → ∀ u, q.lad v u ↔ p.lad v u) ∧
    (∀ a, p.supp a → q.supp a) ∧ ∀ a, p.supp a → ∀ v, v ≤ p.ht → q.col a v = p.col a v := Iff.rfl

instance : DfOrder M (Pre M W L) where
  le' := by simp only [le_def]; fun_prop

/-- All coordinates of `p` are below the level `b`. -/
def Below (p : Pre M W L) (b : L) : Prop := ∀ a, p.supp a → a < b

open Classical in
/-- The restriction `p|b`. -/
noncomputable def res (p : Pre M W L) (b : L) : Pre M W L :=
  Pre.mk p.ht p.lad (fun a => p.supp a ∧ a < b) (fun a v => if a < b then p.col a v else dflt) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun _ _ => p.lad_lt) (fun _ _ => p.lad_fin) (fun _ => p.lad_out) (p.supp_ctbl.mono fun _ => And.left)
    (fun a v h => by
      split_ifs with hab
      · exact p.col_out (h.imp_left fun h1 h2 => h1 ⟨h2, hab⟩)
      · rfl)

theorem res_ht {p : Pre M W L} {b : L} : (p.res b).ht = p.ht := rfl
theorem res_lad {p : Pre M W L} {b : L} : (p.res b).lad = p.lad := rfl

theorem res_col {p : Pre M W L} {b a : L} (h : a < b) (v : W) : (p.res b).col a v = p.col a v := by
  classical
  change (if a < b then p.col a v else dflt) = _
  rw [ite_eq_left h]

theorem mem_supp_res {p : Pre M W L} {b a : L} : (p.res b).supp a ↔ p.supp a ∧ a < b := Iff.rfl

theorem below_res (p : Pre M W L) (b : L) : (p.res b).Below b := fun _ h => h.2

theorem Below.mono {p : Pre M W L} {b c : L} (h : p.Below b) (hbc : b ≤ c) : p.Below c :=
  fun a ha => (h a ha).trans_le hbc

theorem le_res (p : Pre M W L) (b : L) : p ≤ p.res b :=
  ⟨le_rfl, fun _ _ _ => Iff.rfl, fun _ h => h.1, fun a ha v _ => (res_col ha.2 v).symm⟩

theorem res_eq_self {p : Pre M W L} {b : L} (h : p.Below b) : p.res b = p := by
  refine Pre.ext' rfl (fun _ _ => Iff.rfl) (fun a => ⟨And.left, fun ha => ⟨ha, h a ha⟩⟩) (fun a v => ?_)
  by_cases hab : a < b
  · exact res_col hab v
  · have ha : ¬ p.supp a := fun ha => hab (h a ha)
    rw [p.col_out (Or.inl ha), (p.res b).col_out (Or.inl fun h => ha h.1)]

theorem res_mono {q p : Pre M W L} (h : q ≤ p) (b : L) : q.res b ≤ p.res b :=
  ⟨h.1, h.2.1, fun a ha => ⟨h.2.2.1 a ha.1, ha.2⟩, fun a ha v hv => by
    rw [res_col ha.2, res_col ha.2]; exact h.2.2.2 a ha.1 v hv⟩

theorem res_res (p : Pre M W L) {b c : L} (h : b ≤ c) : (p.res c).res b = p.res b := by
  refine Pre.ext' rfl (fun _ _ => Iff.rfl) (fun a => ?_) (fun a v => ?_)
  · simp only [mem_supp_res]
    exact ⟨fun h1 => ⟨h1.1.1, h1.2⟩, fun h1 => ⟨⟨h1.1, h1.2.trans_le h⟩, h1.2⟩⟩
  · by_cases hab : a < b
    · rw [res_col hab, res_col hab, res_col (hab.trans_le h)]
    · rw [((p.res c).res b).col_out (Or.inl fun h => hab h.2), (p.res b).col_out (Or.inl fun h => hab h.2)]

theorem le_res_iff {q p : Pre M W L} {b : L} (hp : p.Below b) : q.res b ≤ p ↔ q ≤ p := by
  constructor
  · exact fun h => (q.le_res b).trans h
  · intro h
    have := res_mono h b
    rwa [res_eq_self hp] at this

end Pre

@[fun_prop] theorem Df.below {f : γ → Pre M W L} {g : γ → L} (hf : Df M f) (hg : Df M g) :
    Df M (fun c => (f c).Below (g c)) := by unfold Pre.Below; fun_prop

theorem Df.res' : Df M (fun z : Pre M W L × L => z.1.res z.2) := by
  classical
  refine Df.of_unique (p := fun z q => q.ht = z.1.ht ∧ (∀ v u, q.lad v u ↔ z.1.lad v u) ∧
    (∀ a, q.supp a ↔ z.1.supp a ∧ a < z.2) ∧ ∀ a v, q.col a v = if a < z.2 then z.1.col a v else dflt) (by fun_prop)
    fun z q => ?_
  constructor
  · exact fun h => Pre.ext' h.1 h.2.1 h.2.2.1 h.2.2.2
  · rintro rfl
    refine ⟨rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl, fun a v => ?_⟩
    change (if a < z.2 then z.1.col a v else dflt) = _
    congr

@[fun_prop] theorem Df.res {f : γ → Pre M W L} {g : γ → L} (hf : Df M f) (hg : Df M g) :
    Df M (fun c => (f c).res (g c)) := Df.res'.comp (hf.pair hg)

/-! ## Forcing about names of pairs, and legality -/

/-- Two order tests on the cone below p. For i true, R is dense below p.
For i false, no extension of p in C satisfies R. If R persists under strengthening,
these express that the generic filter meets R or avoids R, respectively.
The tests themselves make sense for arbitrary R. -/
def Frc (C R : Pre M W L → Prop) (p : Pre M W L) (i : Prop) : Prop :=
  (¬ i → ∀ r, C r → r ≤ p → ¬ R r) ∧ (i → ∀ r, C r → r ≤ p → ∃ r', C r' ∧ r' ≤ r ∧ R r')

theorem Frc.mono {C R : Pre M W L → Prop} {p q : Pre M W L} {i : Prop} (h : Frc C R p i) (hq : q ≤ p) : Frc C R q i :=
  ⟨fun hi r hr hrq => h.1 hi r hr (hrq.trans hq), fun hi r hr hrq => h.2 hi r hr (hrq.trans hq)⟩

theorem Frc.dense (C R : Pre M W L → Prop) {p : Pre M W L} (hp : C p) : ∃ q, C q ∧ q ≤ p ∧ ∃ i, Frc C R q i := by
  by_cases h : ∀ r, C r → r ≤ p → ∃ r', C r' ∧ r' ≤ r ∧ R r'
  · exact ⟨p, hp, le_rfl, True, fun h => (h trivial).elim, fun _ => h⟩
  · push Not at h
    obtain ⟨r, hr, hrp, h⟩ := h
    exact ⟨r, hr, hrp, False, fun _ r' hr' hle hR => h r' hr' hle hR, fun h => h.elim⟩

variable (M W L) in
/-- `N (a, r, u, v)` is read: `r` puts the pair `(u,v)` into the set `Z_a`. An arbitrary relation of the model. -/
abbrev Names : Type := Fn M (L × Pre M W L × W × W) Prop

/-- Legal coordinates exist, by recursion along the levels. -/
theorem legal_ex (N : Names M W L) : ∃ lg : Fn M (L × Pre M W L) Prop, ∀ a p, lg (a, p) ↔
    ∀ v, v ≤ p.ht → ∀ u, p.lad v u → p.col a u = p.col a v →
      Frc (fun r => r.Below a ∧ ∀ a', r.supp a' → lg (a', r)) (fun r => N (a, r, u, v)) (p.res a) (p.col a v).1 := by
  let b₀ : Fn M (Pre M W L) Prop := ⟨fun _ => False, by fun_prop⟩
  let H : L → Fn M L (Fn M (Pre M W L) Prop) → Fn M (Pre M W L) Prop := fun a F => ⟨fun p =>
    ∀ v, v ≤ p.ht → ∀ u, p.lad v u → p.col a u = p.col a v →
      Frc (fun r => r.Below a ∧ ∀ a', r.supp a' → F a' r) (fun r => N (a, r, u, v)) (p.res a) (p.col a v).1, by
      unfold Frc; fun_prop⟩
  have hH : Df M (fun z : L × Fn M L (Fn M (Pre M W L) Prop) => H z.1 z.2) := Df.lam (by unfold Frc; fun_prop) _
  obtain ⟨f, hf, h⟩ := (IWO.wo (M := M) (α := L)).rec_ex b₀ hH
  refine ⟨⟨fun z => f z.1 z.2, by fun_prop⟩, fun a p => ?_⟩
  obtain ⟨hc, e⟩ := h a
  change f a p ↔ _
  rw [e]
  have h1 : (fun r : Pre M W L => r.Below a ∧ ∀ a', r.supp a' → cut (fun a b : L => a < b) b₀ a f a' r) =
      fun r => r.Below a ∧ ∀ a', r.supp a' → f a' r := by
    funext r
    refine propext (and_congr_right fun hr => forall₂_congr fun a' ha' => ?_)
    unfold cut; rw [ite_eq_left (hr a' ha')]
  change (∀ v, v ≤ p.ht → ∀ u, p.lad v u → p.col a u = p.col a v →
      Frc (fun r => r.Below a ∧ ∀ a', r.supp a' → cut (fun a b : L => a < b) b₀ a f a' r) (fun r => N (a, r, u, v))
        (p.res a) (p.col a v).1) ↔ _
  rw [h1]

/-- In a piece with first index i, each edge uv has to pass the order test
Frc for the corresponding predicate at the restriction of p to a. -/
noncomputable def Lgl (N : Names M W L) : Fn M (L × Pre M W L) Prop := (legal_ex N).choose

/-- The forcing notion `P_b`. -/
def Pos (N : Names M W L) (b : L) (r : Pre M W L) : Prop := r.Below b ∧ ∀ a, r.supp a → Lgl N (a, r)

@[fun_prop] theorem Df.pos {N : Names M W L} {f : γ → L} {g : γ → Pre M W L} (hf : Df M f) (hg : Df M g) :
    Df M (fun c => Pos N (f c) (g c)) := by unfold Pos; fun_prop

theorem legal_iff {N : Names M W L} {a : L} {p : Pre M W L} : Lgl N (a, p) ↔
    ∀ v, v ≤ p.ht → ∀ u, p.lad v u → p.col a u = p.col a v →
      Frc (Pos N a) (fun r => N (a, r, u, v)) (p.res a) (p.col a v).1 := (legal_ex N).choose_spec a p

variable {N : Names M W L}

theorem legal_congr {a : L} {p q : Pre M W L} (h1 : p.ht = q.ht) (h2 : p.lad = q.lad)
    (h3 : ∀ v, p.col a v = q.col a v) (h4 : p.res a = q.res a) : Lgl N (a, p) ↔ Lgl N (a, q) := by
  rw [legal_iff, legal_iff]; simp only [h1, h2, h3, h4]

theorem Pos.mono {b c : L} (h : b ≤ c) {p : Pre M W L} (hp : Pos N b p) : Pos N c p := ⟨hp.1.mono h, hp.2⟩

/-- L1. -/
theorem Pos.res {p : Pre M W L} {c : L} (hp : Pos N c p) (b : L) : Pos N b (p.res b) := by
  refine ⟨p.below_res b, fun a ha => ?_⟩
  exact (legal_congr (p := p.res b) (q := p) rfl rfl (Pre.res_col ha.2) (p.res_res ha.2.le)).2 (hp.2 a ha.1)

end
end Puente
