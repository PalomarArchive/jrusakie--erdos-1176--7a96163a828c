module

public import Erdos1176.Proof.Choice
public import Erdos1176.Proof.Omega1
public import Erdos1176.Proof.Closed
public import Erdos1176.Proof.Coord

@[expose] public section


/-!
# The generic graph refutes the statement of Problem 1176 (module F2, part 2)

Translation of the two facts about the flat forcing (`exists_monochromatic_edge'`, `exists_coordinate'`) into the forcing relation.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
set_option linter.unusedSectionVars false

namespace Erdos1176.Force

universe u

noncomputable section

/-! ## Semantic content of the formulas -/

section general
variable {P : Type u} [PartialOrder P] [OrderTop P]
open Tk Fn

theorem app_of_dense {p : P} {f x y : (sys P).Name} (h : ∀ q, q ≤ p → ∃ r, r ≤ q ∧ App r f x y) : App p f x y :=
  (sys P).atomic.forceFormula_of_dense (sys P).atomic_regular h

/-- The content of `mapsTo`. -/
def MapF (p : P) (f X Y : (sys P).Name) : Prop :=
  FunF p f X ∧ ∀ x y : (sys P).Name, ∀ q, q ≤ p → (sys P).atomic.MemF q x X → ∀ r, r ≤ q → App r f x y → (sys P).atomic.MemF r y Y

theorem forces_mapsTo_iff {n} (v : Fin n → (sys P).Name) (p : P) (f a b : Fin n) :
    (sys P).Forces v p (SetLanguage.mapsTo f a b) ↔ MapF p (v f) (v a) (v b) := by
  rw [forces_mapsTo, forces_functionOn_iff]; rfl

theorem funF_unique {p q : P} {f d x y y' : (sys P).Name} (h : FunF p f d) (hq : q ≤ p) (hx : (sys P).atomic.MemF q x d)
    (hy : App q f x y) (hy' : App q f x y') : (sys P).atomic.EqF q y y' := by
  apply eqF_of_dense
  intro r hr
  obtain ⟨s, hs, z, -, hz⟩ := h.2 x q hq hx r hr
  exact ⟨s, hs, (sys P).atomic.eq_trans (hz y s le_rfl (app_mono (hs.trans hr) hy))
    ((sys P).atomic.eq_symm (hz y' s le_rfl (app_mono (hs.trans hr) hy')))⟩

theorem app_of_mem_pair {p : P} {f x y w n : (sys P).Name} (hx : App p f x n) (hy : App p f y n)
    (hw : (sys P).atomic.MemF p w (x.pair y)) : App p f w n := by
  apply app_of_dense
  intro q hq
  obtain ⟨r, hr, h | h⟩ := ((sys P).mem_pair x y w p).mp hw q hq
  · exact ⟨r, hr, (app_congr ((sys P).atomic.eq_refl _ _) h ((sys P).atomic.eq_refl _ _)).mpr (app_mono (hr.trans hq) hx)⟩
  · exact ⟨r, hr, (app_congr ((sys P).atomic.eq_refl _ _) h ((sys P).atomic.eq_refl _ _)).mpr (app_mono (hr.trans hq) hy)⟩

/-- The content of `isGraph`. -/
theorem forces_isGraph {n} (v : Fin n → (sys P).Name) (p : P) (V E : Fin n)
    (h : ∀ z : (sys P).Name, ∀ q, q ≤ p → (sys P).atomic.MemF q z (v E) → ∃ r, r ≤ q ∧ ∃ x y : (sys P).Name,
      (sys P).atomic.MemF r x (v V) ∧ (sys P).atomic.MemF r y (v V) ∧ (∀ s, s ≤ r → ¬ (sys P).atomic.EqF s x y) ∧
      (sys P).atomic.EqF r z (x.pair y)) :
    (sys P).Forces v p (Sent.isGraph V E) := by
  simp only [Sent.isGraph, SymmetricSystem.Forces, (sys P).atomic.forceFormula_rename (sys P).atomic_regular]
  refine (forces_bAll _ _ _ _).mpr fun z q hq hz => (forces_bEx _ _ _ _).mpr fun q' hq' => ?_
  obtain ⟨r, hr, x, y, hx, hy, hne, he⟩ := h z q' (hq'.trans hq) ((sys P).atomic.mem_mono hq' hz)
  refine ⟨r, hr, x, hx, (forces_bEx _ _ _ _).mpr fun s hs => ⟨s, le_rfl, y, (sys P).atomic.mem_mono hs hy, ?_⟩⟩
  simp only [SymmetricSystem.Forces, ForcingQuotient.AtomicData.forceFormula_conj,
    (sys P).atomic.forceFormula_neg (sys P).atomic_regular, ForcingQuotient.AtomicData.forceFormula_equal,
    forces_unorderedPair]
  exact ⟨fun t ht => hne t (ht.trans hs), (sys P).atomic.eq_mono hs he⟩

/-- The content of `proper`. -/
def PropF (p : P) (f V C E : (sys P).Name) : Prop :=
  MapF p f V C ∧ ∀ x : (sys P).Name, ∀ q, q ≤ p → (sys P).atomic.MemF q x V → ∀ y : (sys P).Name, ∀ r, r ≤ q →
    (sys P).atomic.MemF r y V → ∀ s, s ≤ r → (sys P).atomic.MemF s (x.pair y) E → ∀ t, t ≤ s →
    ¬ ∀ q', q' ≤ t → ∃ r', r' ≤ q' ∧ ∃ z : (sys P).Name, App r' f x z ∧ App r' f y z

theorem forces_proper_iff {n} (v : Fin n → (sys P).Name) (p : P) (f V C E : Fin n) :
    (sys P).Forces v p (Sent.proper f V C E) ↔ PropF p (v f) (v V) (v C) (v E) := by
  simp only [Sent.proper, PropF, Sent.bAll, SymmetricSystem.Forces, (sys P).atomic.forceFormula_rename (sys P).atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj, (sys P).atomic.forceFormula_all (sys P).atomic_regular,
    (sys P).atomic.forceFormula_imp (sys P).atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_ex, ForcingQuotient.AtomicData.forceFormula_mem,
    forces_mapsTo_iff, forces_adj, forces_edge]
  rfl

theorem forces_colorable_iff {n} (v : Fin n → (sys P).Name) (p : P) (V C E : Fin n) :
    (sys P).Forces v p (Sent.colorable V C E) ↔ ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ f, PropF r f (v V) (v C) (v E) := by
  simp only [Sent.colorable, SymmetricSystem.Forces, (sys P).atomic.forceFormula_rename (sys P).atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_ex, forces_proper_iff]
  rfl

/-- The content of `spans`. -/
def SpansF (p : P) (V E c f n a : (sys P).Name) : Prop :=
  ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ x : (sys P).Name, (sys P).atomic.MemF r x V ∧
    ∀ q, q ≤ r → ∃ r, r ≤ q ∧ ∃ y : (sys P).Name, (sys P).atomic.MemF r y V ∧
      ∀ q, q ≤ r → ∃ r, r ≤ q ∧ ∃ z : (sys P).Name, (sys P).atomic.MemF r z E ∧
        (sys P).atomic.EqF r z (x.pair y) ∧ App r f x n ∧ App r f y n ∧ App r c z a

/-- The content of `good`. -/
theorem forces_good_iff (v : Fin 4 → (sys P).Name) (p : P) :
    (sys P).Forces v p Sent.good ↔ ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ c, MapF r c (v 3) (v 1) ∧
      ∀ f, ∀ s, s ≤ r → MapF s f (v 2) (v 0) → ∀ s', s' ≤ s → ∃ t, t ≤ s' ∧ ∃ n : (sys P).Name, (sys P).atomic.MemF t n (v 0) ∧
        ∀ a : (sys P).Name, ∀ t', t' ≤ t → (sys P).atomic.MemF t' a (v 1) → SpansF t' (v 2) (v 3) c f n a := by
  simp only [Sent.good, Sent.spans, SpansF, Sent.bAll, Sent.bEx, SymmetricSystem.Forces,
    (sys P).atomic.forceFormula_rename (sys P).atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj, (sys P).atomic.forceFormula_all (sys P).atomic_regular,
    (sys P).atomic.forceFormula_imp (sys P).atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_ex, ForcingQuotient.AtomicData.forceFormula_mem,
    forces_mapsTo_iff, forces_edge, forces_unorderedPair]
  rfl

end general

/-! ## The flat forcing as a poset in `Type 0` -/

open Flat Tk Fn
attribute [local instance] stage_noMax stage_nonempty

/-- The countable ordinals, as a type in `Type 0`. -/
abbrev W : Type := (Cardinal.aleph 1).ord.ToType

instance : OmegaOne W where
  wf := inferInstance
  countable_Iic a := by
    have h := Cardinal.mk_Iic_lt a (by simp) (by simp)
    rw [Cardinal.mk_ord_toType] at h
    exact Cardinal.le_aleph0_iff_set_countable.1 (Order.lt_succ_iff.1 (h.trans_eq Cardinal.succ_aleph0.symm))
  uncountable := by
    rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_ord_toType]
    exact Cardinal.aleph0_lt_aleph_one

/-- The flat forcing for a system of names; the stages and vertices both live in `Type 0`. -/
abbrev Poset (N : Names W (Stage W)) : Type 0 := {p : Pre W (Stage W) // p ∈ Pos N ⊤}

instance : Nonempty W := by
  have := OmegaOne.uncountable (W := W)
  exact Infinite.nonempty W

/-- The weakest condition. -/
def topPre : Pre W (Stage W) where
  ht := wellFounded_lt.min Set.univ Set.univ_nonempty
  lad _ := ∅
  supp := ∅
  col _ _ := default
  lad_lt _ := Set.empty_subset _
  lad_fin _ _ _ := by simp
  lad_out _ _ := rfl
  supp_ctbl := Set.countable_empty
  col_out _ _ _ := rfl

instance (N : Names W (Stage W)) : OrderTop (Poset N) where
  top := ⟨topPre, fun a ha => absurd ha (Set.notMem_empty a), fun a ha => absurd ha (Set.notMem_empty a)⟩
  le_top p := by
    have hmin : ∀ v : W, topPre.ht ≤ v := fun v => not_lt.1 (wellFounded_lt.not_lt_min _ (Set.mem_univ v))
    refine ⟨hmin _, fun v hv => ?_, Set.empty_subset _, fun a ha => absurd ha (Set.notMem_empty a)⟩
    refine Set.eq_empty_of_forall_notMem fun u hu => ?_
    exact absurd (p.1.lad_lt v hu) (not_lt.2 (hv.trans (hmin u)))

/-! ## Countable ordinals as vertices -/

/-- The ordinal of a vertex. -/
def rk (v : W) : Ordinal.{0} := Ordinal.typein (α := W) (· < ·) v

theorem type_W : Ordinal.type (α := W) (· < ·) = Ordinal.omega 1 := by
  rw [Ordinal.type_toType, Cardinal.ord_aleph]

theorem rk_lt (v : W) : rk v < Ordinal.omega 1 := by
  rw [← type_W, rk]
  exact Ordinal.typein_lt_type _ v

theorem rk_injective : Function.Injective rk := Ordinal.typein_injective _

theorem exists_rk {a : Ordinal.{0}} (h : a < Ordinal.omega 1) : ∃ v, rk v = a := by
  rw [← type_W] at h
  exact Ordinal.typein_surj _ h

variable {N : Names W (Stage W)}

/-- The name of a vertex. -/
def vN (v : W) : (sys (Poset N)).Name := ordN (rk v)

/-- The name of the vertex set `ω₁`. -/
def Vn : (sys (Poset N)).Name := ordN (Ordinal.omega 1)

theorem vN_mem (v : W) (p : Poset N) : (sys (Poset N)).atomic.MemF p (vN v) Vn := memF_ordN_ordN_iff.mpr (rk_lt v)

theorem eqF_vN {u v : W} {p : Poset N} (h : (sys (Poset N)).atomic.EqF p (vN u) (vN v)) : u = v :=
  rk_injective (eqF_ordN_iff.mp h)

theorem mem_Vn {p : Poset N} {x : (sys (Poset N)).Name} (h : (sys (Poset N)).atomic.MemF p x Vn) :
    ∃ r, r ≤ p ∧ ∃ v, (sys (Poset N)).atomic.EqF r x (vN v) := by
  obtain ⟨r, hr, a, ha, he⟩ := memF_ordN.mp h p le_rfl
  obtain ⟨v, rfl⟩ := exists_rk ha
  exact ⟨r, hr, v, he⟩

/-! ## The edge set of the generic graph -/

/-- The name of the edge set. -/
def En : (sys (Poset N)).Name :=
  coll (fun i : ULift.{1} (W × W) => (vN i.down.1).pair (vN i.down.2))
    (fun i c => i.down.2 ≤ c.1.ht ∧ i.down.1 ∈ c.1.lad i.down.2)

theorem mem_En {p : Poset N} {z : (sys (Poset N)).Name} : (sys (Poset N)).atomic.MemF p z En ↔
    ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ u v, v ≤ r.1.ht ∧ u ∈ r.1.lad v ∧
      (sys (Poset N)).atomic.EqF r z ((vN u).pair (vN v)) := by
  rw [En, mem_coll_of_down _ _ (fun i a b h hba => ⟨h.1.trans hba.1, by rw [hba.2.1 _ h.1]; exact h.2⟩)]
  constructor
  · intro h q hq
    obtain ⟨r, hr, i, h1, h2⟩ := h q hq
    exact ⟨r, hr, i.down.1, i.down.2, h1.1, h1.2, h2⟩
  · intro h q hq
    obtain ⟨r, hr, u, v, h1, h2, h3⟩ := h q hq
    exact ⟨r, hr, ⟨(u, v)⟩, ⟨h1, h2⟩, h3⟩

theorem edge_mem_En {p : Poset N} {u v : W} (hv : v ≤ p.1.ht) (hu : u ∈ p.1.lad v) :
    (sys (Poset N)).atomic.MemF p ((vN u).pair (vN v)) En :=
  mem_En.mpr fun q hq => ⟨q, le_rfl, u, v, hv.trans hq.1, by rw [hq.2.1 v hv]; exact hu, (sys (Poset N)).atomic.eq_refl _ _⟩

theorem forces_graph {n} (v : Fin n → (sys (Poset N)).Name) (p : Poset N) (V E : Fin n) (hV : v V = Vn) (hE : v E = En) :
    (sys (Poset N)).Forces v p (Sent.isGraph V E) := by
  apply forces_isGraph
  intro z q _ hz
  rw [hE] at hz
  obtain ⟨r, hr, u, w, hw, hu, he⟩ := mem_En.mp hz q le_rfl
  rw [hV]
  refine ⟨r, hr, vN u, vN w, vN_mem _ _, vN_mem _ _, fun s _ h => ?_, he⟩
  exact (r.1.lad_lt w hu).ne (eqF_vN h)

/-- The identity colours the generic graph with `ω₁` colours. -/
theorem propF_id (p : Poset N) : ∃ f, PropF p f Vn Vn En := by
  have h := forces_injection_ordN (P := Poset N) (a := Ordinal.omega 1) (b := Ordinal.omega 1) id Function.injective_id p
  refine ⟨_, (forces_mapsTo_iff _ _ _ _ _).mp (injection_mapsTo h), ?_⟩
  intro x q hq hx y r hr hy s hs he t ht hz
  obtain ⟨r', hr', z, hxz, hyz⟩ := hz t le_rfl
  have hle : r' ≤ s := hr'.trans ht
  have hxy := injection_one h ((hle.trans (hs.trans hr)).trans hq) ((sys (Poset N)).atomic.mem_mono (hle.trans (hs.trans hr)) hx)
    ((sys (Poset N)).atomic.mem_mono (hle.trans hs) hy) hxz hyz
  obtain ⟨r₁, hr₁, u, v, hv, hu, he'⟩ := mem_En.mp he r' hle
  have h1 := (sys (Poset N)).atomic.eq_trans (eq_pair_congr ((sys (Poset N)).atomic.eq_refl _ _)
    ((sys (Poset N)).atomic.eq_mono hr₁ hxy)) he'
  have h2 := eq_pair_singleton ((sys (Poset N)).atomic.eq_symm h1)
  exact (r₁.1.lad_lt v hu).ne (eqF_vN ((sys (Poset N)).atomic.eq_trans h2.1 ((sys (Poset N)).atomic.eq_symm h2.2)))

/-! ## Fact 1 in the forcing relation -/

/-- A name of a function on the vertices, as a relation. -/
def Dec (f x : (sys (Poset N)).Name) (y : ℕ) : Pre W (Stage W) → Prop :=
  fun r => ∃ s : Poset N, r ≤ s.1 ∧ App s f x (natN y)

theorem Dec.mono {f x : (sys (Poset N)).Name} {y : ℕ} {q p : Pre W (Stage W)} (h : q ≤ p) (hd : Dec f x y p) : Dec f x y q := by
  obtain ⟨s, hs, ha⟩ := hd
  exact ⟨s, h.trans hs, ha⟩

theorem dec_iff {f x : (sys (Poset N)).Name} {y : ℕ} {p : Poset N} : Dec f x y p.1 ↔ App p f x (natN y) :=
  ⟨fun ⟨_, hs, h⟩ => app_mono hs h, fun h => ⟨p, le_rfl, h⟩⟩

/-- Every name of a function from the vertices to `ω` is constant on some edge. -/
theorem exists_edge {f : (sys (Poset N)).Name} {p : Poset N} (hf : MapF p f Vn omegaN) :
    ∃ q, q ≤ p ∧ ∃ u v, v ≤ q.1.ht ∧ u ∈ q.1.lad v ∧ ∃ n, App q f (vN u) (natN n) ∧ App q f (vN v) (natN n) := by
  obtain ⟨q, hq, hqp, v, hv, u, hu, n, h1, h2⟩ := exists_monochromatic_edge' N (fun r v n => Dec f (vN v) n r)
    (fun h hd => hd.mono h) p.2 (fun q hq hqp v => by
      obtain ⟨s, hs, y, hy, -⟩ := hf.1.2 (vN v) ⟨q, hq⟩ hqp (vN_mem v _) ⟨q, hq⟩ le_rfl
      have hm := hf.2 (vN v) y ⟨q, hq⟩ hqp (vN_mem v _) s hs hy
      obtain ⟨r, hr, k, he⟩ := memF_omegaN.mp hm s le_rfl
      exact ⟨r.1, r.2, hr.trans hs, k, dec_iff.mpr
        ((app_congr ((sys (Poset N)).atomic.eq_refl _ _) ((sys (Poset N)).atomic.eq_refl _ _) he).mp (app_mono hr hy))⟩)
  exact ⟨⟨q, hq⟩, hqp, u, v, hv, hu, n, dec_iff.mp h1, dec_iff.mp h2⟩

/-- `ω₁` is not collapsed. -/
theorem not_injection (f : (sys (Poset N)).Name) (p : Poset N) :
    ¬ (sys (Poset N)).Forces ![f, ordN (Ordinal.omega 1), omegaN] p (SetLanguage.injection 0 1 2) := by
  intro h
  obtain ⟨q, hq, u, v, -, hu, n, h1, h2⟩ := exists_edge ((forces_mapsTo_iff _ _ _ _ _).mp (injection_mapsTo h))
  exact (q.1.lad_lt v hu).ne (eqF_vN (injection_one h hq (vN_mem u q) (vN_mem v q) h1 h2))

/-- The generic graph has no proper colouring with countably many colours. -/
theorem not_propF {f : (sys (Poset N)).Name} {p : Poset N} : ¬ PropF p f Vn omegaN En := by
  intro h
  obtain ⟨q, hq, u, v, hv, hu, n, h1, h2⟩ := exists_edge h.1
  exact h.2 (vN u) q hq (vN_mem u q) (vN v) q le_rfl (vN_mem v q) q le_rfl (edge_mem_En hv hu) q le_rfl
    fun q' hq' => ⟨q', le_rfl, natN n, app_mono hq' h1, app_mono hq' h2⟩

/-! ## Fact 2 in the forcing relation -/

/-- The name of the partition added at the coordinate `a`, as a function from the vertices to `ω`. -/
def Hn (a : (Stage W)) : (sys (Poset N)).Name :=
  coll (fun i : ULift.{1} (W × ℕ) => opair (vN i.down.1) (natN i.down.2))
    (fun i c => a ∈ c.1.supp ∧ i.down.1 ≤ c.1.ht ∧ Encodable.encode (c.1.col a i.down.1) = i.down.2)

theorem mem_Hn {a : (Stage W)} {p : Poset N} {z : (sys (Poset N)).Name} : (sys (Poset N)).atomic.MemF p z (Hn a) ↔
    ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ v, a ∈ r.1.supp ∧ v ≤ r.1.ht ∧
      (sys (Poset N)).atomic.EqF r z (opair (vN v) (natN (Encodable.encode (r.1.col a v)))) := by
  rw [Hn, mem_coll_of_down _ _ (fun i c b h hbc =>
    ⟨hbc.2.2.1 h.1, h.2.1.trans hbc.1, by rw [hbc.2.2.2 a h.1 _ h.2.1]; exact h.2.2⟩)]
  constructor
  · intro h q hq
    obtain ⟨r, hr, i, ⟨h1, h2, h3⟩, h4⟩ := h q hq
    exact ⟨r, hr, i.down.1, h1, h2, by rw [h3]; exact h4⟩
  · intro h q hq
    obtain ⟨r, hr, v, h1, h2, h3⟩ := h q hq
    exact ⟨r, hr, ⟨(v, _)⟩, ⟨h1, h2, rfl⟩, h3⟩

theorem app_Hn {a : (Stage W)} {p : Poset N} {x y : (sys (Poset N)).Name} : App p (Hn a) x y ↔
    ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ v, a ∈ r.1.supp ∧ v ≤ r.1.ht ∧
      (sys (Poset N)).atomic.EqF r x (vN v) ∧ (sys (Poset N)).atomic.EqF r y (natN (Encodable.encode (r.1.col a v))) := by
  rw [app_iff_mem_opair, mem_Hn]
  simp only [eq_opair_iff]

/-- The value of the partition at a vertex, once decided. -/
theorem app_Hn_vN {a : (Stage W)} {p : Poset N} {v : W} {y : (sys (Poset N)).Name} (h : App p (Hn a) (vN v) y)
    (ha : a ∈ p.1.supp) (hv : v ≤ p.1.ht) :
    (sys (Poset N)).atomic.EqF p y (natN (Encodable.encode (p.1.col a v))) := by
  apply eqF_of_dense
  intro q hq
  obtain ⟨r, hr, w, h1, h2, h3, h4⟩ := app_Hn.mp h q hq
  obtain rfl := eqF_vN h3
  refine ⟨r, hr, ?_⟩
  rwa [(hr.trans hq).2.2.2 a ha v hv] at h4

theorem mapF_Hn (a : (Stage W)) (p : Poset N) : MapF p (Hn a) Vn omegaN := by
  refine ⟨funF_intro ?_ ?_, ?_⟩
  · intro z q _ hz r hr
    obtain ⟨s, hs, v, -, -, h3⟩ := mem_Hn.mp hz r hr
    exact ⟨s, hs, _, _, vN_mem v s, h3⟩
  · intro x q _ hx r hr
    obtain ⟨s, hs, v, he⟩ := mem_Vn ((sys (Poset N)).atomic.mem_mono hr hx)
    obtain ⟨t, ht, hts, ha, hv⟩ := exists_mem_supp' s.2 a v
    let t' : Poset N := ⟨t, ht⟩
    have hts : t' ≤ s := hts
    have he := (sys (Poset N)).atomic.eq_mono hts he
    refine ⟨t', hts.trans hs, natN (Encodable.encode (t.col a v)), ?_, ?_⟩
    · refine (app_congr ((sys (Poset N)).atomic.eq_refl _ _) he ((sys (Poset N)).atomic.eq_refl _ _)).mpr
        (app_Hn.mpr fun q hq => ⟨q, le_rfl, v, hq.2.2.1 ha, hv.le.trans hq.1, (sys (Poset N)).atomic.eq_refl _ _, ?_⟩)
      rw [hq.2.2.2 a ha v hv.le]
      exact (sys (Poset N)).atomic.eq_refl _ _
    · intro y' s' hs' hy'
      have h1 := app_Hn_vN ((app_congr ((sys (Poset N)).atomic.eq_refl _ _) ((sys (Poset N)).atomic.eq_mono hs' he)
        ((sys (Poset N)).atomic.eq_refl _ _)).mp hy') (hs'.2.2.1 ha) (hv.le.trans hs'.1)
      rwa [hs'.2.2.2 a ha v hv.le] at h1
  · intro x y q _ _ r _ hxy
    apply memF_of_dense
    intro s hs
    obtain ⟨t, ht, v, -, -, -, h⟩ := app_Hn.mp hxy s hs
    exact ⟨t, ht, (memF_congr_left h).mpr (natN_memF_omegaN _ t)⟩

/-- **Fact 2 in the forcing relation**: for every name `c` of an edge colouring there is a partition into countably many pieces
such that every piece misses one of the colours `0`, `1`. -/
theorem exists_partition (hN : Universal N) {c : (sys (Poset N)).Name} {p : Poset N} (hc : MapF p c En Vn) :
    ∃ f, MapF p f Vn omegaN ∧ ∀ q, q ≤ p → ∀ n, (sys (Poset N)).atomic.MemF q n omegaN →
      ∃ r, r ≤ q ∧ ∃ a, (sys (Poset N)).atomic.MemF r a Vn ∧ ∀ s, s ≤ r → ¬ SpansF s Vn En c f n a := by
  obtain ⟨a, ha⟩ := exists_coordinate' hN (fun r u v => Dec c ((vN u).pair (vN v)) 0 r) (fun h hd => hd.mono h)
  refine ⟨Hn a, mapF_Hn a p, fun q hq n hn => ?_⟩
  obtain ⟨r, hr, k, hk⟩ := memF_omegaN.mp hn q le_rfl
  let i : Bool := ((Encodable.decode k : Option (Bool × ℕ)).getD default).1
  let j : ℕ := if i then 1 else 0
  refine ⟨r, hr, natN j, memF_ordN_ordN_iff.mpr ((Ordinal.natCast_lt_omega0 j).trans Ordinal.omega0_lt_omega_one), fun s hs hsp => ?_⟩
  obtain ⟨r₁, hr₁, x, -, h1⟩ := hsp s le_rfl
  obtain ⟨r₂, hr₂, y, -, h2⟩ := h1 r₁ le_rfl
  obtain ⟨r₃, hr₃, z, hz, he, hx, hy, hcz⟩ := h2 r₂ le_rfl
  obtain ⟨r₄, hr₄, u, v, hv, hu, he'⟩ := mem_En.mp hz r₃ le_rfl
  obtain ⟨t, ht, htr, hat, -⟩ := exists_mem_supp' r₄.2 a v
  let t' : Poset N := ⟨t, ht⟩
  have htr : t' ≤ r₄ := htr
  have h3 : t' ≤ r₃ := htr.trans hr₄
  have h4 : t' ≤ r := (h3.trans (hr₃.trans (hr₂.trans hr₁))).trans hs
  have hv' : v ≤ t.ht := hv.trans htr.1
  have hu' : u ∈ t.lad v := by rw [htr.2.1 v hv]; exact hu
  have huv : u < v := t.lad_lt v hu'
  have he' := (sys (Poset N)).atomic.eq_mono htr he'
  have hpair := (sys (Poset N)).atomic.eq_trans ((sys (Poset N)).atomic.eq_symm he') ((sys (Poset N)).atomic.eq_mono h3 he)
  -- both end points are in the class
  have hval : ∀ w, (sys (Poset N)).atomic.MemF t' (vN w) ((vN u).pair (vN v)) → w ≤ t.ht → Encodable.encode (t.col a w) = k := by
    intro w hw hwt
    have h5 := app_of_mem_pair (app_mono h3 hx) (app_mono h3 hy) ((memF_congr_right hpair).mp hw)
    have h6 := (sys (Poset N)).atomic.eq_trans ((sys (Poset N)).atomic.eq_symm (app_Hn_vN h5 hat hwt))
      ((sys (Poset N)).atomic.eq_mono h4 hk)
    exact_mod_cast eqF_ordN_iff.mp h6
  have hku := hval u (mem_pair_left _ _ _) (huv.le.trans hv')
  have hkv := hval v (mem_pair_right _ _ _) hv'
  have hi : (t.col a v).1 = i := by simp only [i, ← hkv, Encodable.encodek, Option.getD_some]
  have hF := ha t ht hat v hv' u hu' (Encodable.encode_injective (hku.trans hkv.symm))
  have hct : App t' c ((vN u).pair (vN v)) (natN j) :=
    (app_congr ((sys (Poset N)).atomic.eq_refl _ _) he' ((sys (Poset N)).atomic.eq_refl _ _)).mp (app_mono h3 hcz)
  rw [hi] at hF
  rcases hi' : i with _ | _
  · -- the class is outside `Z`, but it spans an edge of colour `0`
    rw [hi'] at hF
    have : j = 0 := by simp [j, hi']
    rw [this] at hct
    exact hF t ht le_rfl (dec_iff.mpr hct)
  · -- the class is inside `Z`, but it spans an edge of colour `1`
    rw [hi'] at hF
    have : j = 1 := by simp [j, hi']
    rw [this] at hct
    obtain ⟨t₁, ht₁, hle, hd⟩ := hF t ht le_rfl
    have hle : (⟨t₁, ht₁⟩ : Poset N) ≤ t' := hle
    have h7 := funF_unique hc.1 ((hle.trans h4).trans (hr.trans hq))
      ((sys (Poset N)).atomic.mem_mono hle (edge_mem_En (p := t') hv' hu')) (app_mono hle hct) (dec_iff.mp hd)
    have := eqF_ordN_iff.mp h7
    simp at this

/-! ## The negation of the statement is forced -/

theorem forces_not_Q (hN : Universal N) (p : Poset N) : (sys (Poset N)).Forces Fin.elim0 p Sent.Q.neg := by
  simp only [Sent.Q, SymmetricSystem.Forces, (sys (Poset N)).atomic.forceFormula_neg (sys (Poset N)).atomic_regular,
    (sys (Poset N)).atomic.forceFormula_all (sys (Poset N)).atomic_regular,
    (sys (Poset N)).atomic.forceFormula_imp (sys (Poset N)).atomic_regular]
  intro q _ h
  have h := h omegaN q le_rfl ((forces_isOmega_iff _ _ _).mpr ((sys (Poset N)).atomic.eq_refl _ _))
    Vn q le_rfl (forces_isOmegaOne _ _ _ _ rfl rfl fun q _ f => not_injection f q)
    Vn En q le_rfl (forces_graph _ _ _ _ rfl rfl)
    q le_rfl ((forces_colorable_iff _ _ _ _ _).mpr fun q' _ => ⟨q', le_rfl, propF_id q'⟩)
    q le_rfl (fun r _ hr => by
      obtain ⟨r', _, f, hf⟩ := (forces_colorable_iff _ _ _ _ _).mp hr r le_rfl
      exact not_propF hf)
  obtain ⟨r, _, c, hc, hr⟩ := (forces_good_iff _ _).mp h q le_rfl
  obtain ⟨f, hf, hbad⟩ := exists_partition hN (c := c) (p := r) hc
  obtain ⟨t, ht, n, hn, hsp⟩ := hr f r le_rfl hf r le_rfl
  obtain ⟨s, hs, a, ha, hno⟩ := hbad t ht n hn
  exact hno s le_rfl (hsp a s hs ha)

end

end Erdos1176.Force
