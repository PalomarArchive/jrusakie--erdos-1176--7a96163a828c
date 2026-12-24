module

public import Erdos1176.Proof.Sentence

@[expose] public section


/-!
# Reading the sentence in `ZFSet` (module G, part 1)

In the structure `(ZFSet, ∈)` the formulas `isOmega`, `isOmegaOne`, `colorable`, `good` say what they should say, in terms of
genuine functions between the types of members.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetLanguage Formula ZFUniverse
set_option linter.unusedSectionVars false

namespace Erdos1176.Sent

universe u

noncomputable section

/-- `ω` as a set. -/
def om : ZFSet.{u} := Ordinal.omega0.toZFSet
/-- `ω₁` as a set. -/
def om1 : ZFSet.{u} := (Ordinal.omega 1).toZFSet

section formulas
variable {n : ℕ} (v : Fin n → ZFSet.{u})

@[simp] theorem realize_inductive' (z : Fin n) :
    Realize E.{u} v (inductive' z) ↔ ∅ ∈ v z ∧ ∀ y ∈ v z, insert y y ∈ v z := by
  simp [inductive', Realize, Fin.snoc, Fin.castPred, Fin.castLT]

theorem om_inductive : ∅ ∈ om.{u} ∧ ∀ y ∈ om.{u}, insert y y ∈ om.{u} := by
  refine ⟨Ordinal.mem_toZFSet_iff.mpr ⟨0, Ordinal.omega0_pos, Ordinal.toZFSet_zero⟩, fun y hy => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
  rw [← Ordinal.toZFSet_add_one]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.isSuccLimit_omega0.succ_lt ha)

theorem om_subset {z : ZFSet.{u}} (h0 : ∅ ∈ z) (hs : ∀ y ∈ z, insert y y ∈ z) : om ⊆ z := by
  intro y hy
  obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp ha
  clear ha hy
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [Nat.cast_add_one, Ordinal.toZFSet_add_one]
    exact hs _ ih

@[simp] theorem realize_isOmega (w : Fin n) : Realize E.{u} v (isOmega w) ↔ v w = om := by
  have : Realize E.{u} v (isOmega w) ↔ (∅ ∈ v w ∧ ∀ y ∈ v w, insert y y ∈ v w) ∧
      ∀ z : ZFSet.{u}, (∅ ∈ z ∧ ∀ y ∈ z, insert y y ∈ z) → v w ⊆ z := by
    simp [isOmega, Realize, Fin.snoc, Fin.castLT]
  rw [this]
  constructor
  · rintro ⟨h, hmin⟩
    exact ZFSet.ext fun x => ⟨fun hx => hmin om om_inductive hx, fun hx => om_subset h.1 h.2 hx⟩
  · intro h
    rw [h]
    exact ⟨om_inductive, fun z hz => om_subset hz.1 hz.2⟩

theorem realize_ordinal (a : Fin n) : Realize E.{u} v (SetLanguage.ordinal a) ↔ (v a).IsOrdinal := by
  have h1 : Realize E.{u} v (SetLanguage.ordinal a) ↔ (∀ x y : ZFSet.{u}, x ∈ v a → y ∈ x → y ∈ v a) ∧
      ((∀ x ∈ v a, x ∉ x) ∧ (∀ x y z : ZFSet.{u}, x ∈ v a → y ∈ v a → z ∈ v a → x ∈ y → y ∈ z → x ∈ z) ∧
        ∀ x y : ZFSet.{u}, x ∈ v a → y ∈ v a → x = y ∨ x ∈ y ∨ y ∈ x) ∧
      ∀ x ⊆ v a, ∀ x₁ ∈ x, ∃ y ∈ x, ∀ z ∈ x, z ∉ y := by
    simp [SetLanguage.ordinal, SetLanguage.transitiveSet, SetLanguage.membershipLinear, SetLanguage.membershipWellFounded,
      Realize, Fin.snoc, Fin.castPred, Fin.castLT, E]
  rw [h1]
  constructor
  · rintro ⟨ht, ⟨-, h2, -⟩, -⟩
    refine ⟨fun x hx y hy => ht x y hx hy, fun {y z w} hyz hzw hw => ?_⟩
    have hz := ht w z hw hzw
    exact h2 y z w (ht z y hz hyz) hz hw hyz hzw
  · intro h
    refine ⟨fun x y hx hy => h.mem_trans hy hx, ⟨fun x _ => ZFSet.mem_irrefl x, fun x y z _ _ hz hxy hyz => (h.mem hz).mem_trans hxy hyz,
      fun x y hx hy => ?_⟩, fun x _ x₁ hx₁ => ?_⟩
    · rcases (h.mem hx).mem_trichotomous (h.mem hy) with h | h | h
      exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]
    · obtain ⟨y, hy, he⟩ := ZFSet.regularity x (fun h0 => ZFSet.notMem_empty x₁ (h0 ▸ hx₁))
      exact ⟨y, hy, fun z hz hzy => ZFSet.notMem_empty z (he ▸ ZFSet.mem_inter.mpr ⟨hz, hzy⟩)⟩

/-! ## Set functions and functions -/

/-- The graph of a function between the types of members. -/
def gr {X Y : ZFSet.{u}} (g : X → Y) : ZFSet.{u} := ZFSet.range (fun x : X => ZFSet.pair x.1 (g x).1)

theorem pair_mem_gr {X Y : ZFSet.{u}} (g : X → Y) (x y : ZFSet.{u}) :
    ZFSet.pair x y ∈ gr g ↔ ∃ hx : x ∈ X, (g ⟨x, hx⟩).1 = y := by
  rw [gr, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨x', hx'⟩, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp h
    exact ⟨hx', rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

theorem isFunc_gr {X Y : ZFSet.{u}} (g : X → Y) : ZFSet.IsFunc X Y (gr g) := by
  constructor
  · intro p hp
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hp
    exact ZFSet.pair_mem_prod.mpr ⟨x.2, (g x).2⟩
  · intro x hx
    refine ⟨(g ⟨x, hx⟩).1, (pair_mem_gr g _ _).mpr ⟨hx, rfl⟩, fun y hy => ?_⟩
    obtain ⟨_, rfl⟩ := (pair_mem_gr g _ _).mp hy
    rfl

theorem exists_fun {X Y f : ZFSet.{u}} (h : ZFSet.IsFunc X Y f) :
    ∃ g : X → Y, ∀ x y, ZFSet.pair x y ∈ f ↔ ∃ hx : x ∈ X, (g ⟨x, hx⟩).1 = y := by
  choose g hg using fun x : X => (h.2 x.1 x.2).exists
  refine ⟨fun x => ⟨g x, (ZFSet.pair_mem_prod.mp (h.1 (hg x))).2⟩, fun x y => ⟨fun hp => ?_, ?_⟩⟩
  · have hx := (ZFSet.pair_mem_prod.mp (h.1 hp)).1
    exact ⟨hx, (h.2 x hx).unique (hg ⟨x, hx⟩) hp⟩
  · rintro ⟨hx, rfl⟩
    exact hg ⟨x, hx⟩

theorem ex_isFunc {X Y : ZFSet.{u}} (Φ : (ZFSet.{u} → ZFSet.{u} → Prop) → Prop) :
    (∃ f, ZFSet.IsFunc X Y f ∧ Φ (fun x y => ZFSet.pair x y ∈ f)) ↔
      ∃ g : X → Y, Φ (fun x y => ∃ hx : x ∈ X, (g ⟨x, hx⟩).1 = y) := by
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨g, hg⟩ := exists_fun hf
    refine ⟨g, ?_⟩
    have : (fun x y => ZFSet.pair x y ∈ f) = (fun x y => ∃ hx : x ∈ X, (g ⟨x, hx⟩).1 = y) := by
      funext x y; exact propext (hg x y)
    rwa [this] at h
  · rintro ⟨g, h⟩
    refine ⟨gr g, isFunc_gr g, ?_⟩
    have : (fun x y => ZFSet.pair x y ∈ gr g) = (fun x y => ∃ hx : x ∈ X, (g ⟨x, hx⟩).1 = y) := by
      funext x y; exact propext (pair_mem_gr g x y)
    rwa [this]

theorem all_isFunc {X Y : ZFSet.{u}} (Φ : (ZFSet.{u} → ZFSet.{u} → Prop) → Prop) :
    (∀ f, ZFSet.IsFunc X Y f → Φ (fun x y => ZFSet.pair x y ∈ f)) ↔
      ∀ g : X → Y, Φ (fun x y => ∃ hx : x ∈ X, (g ⟨x, hx⟩).1 = y) := by
  have := (ex_isFunc (X := X) (Y := Y) (fun r => ¬ Φ r)).not
  push Not at this
  exact this

theorem realize_injects (a b : Fin n) : Realize E.{u} v (injects a b) ↔ Nonempty (v a ↪ v b) := by
  have h1 : Realize E.{u} v (injects a b) ↔ ∃ f, ZFSet.IsFunc (v a) (v b) f ∧
      ∀ x ∈ v a, ∀ y ∈ v a, ∀ z, ZFSet.pair x z ∈ f → ZFSet.pair y z ∈ f → x = y := by
    simp only [injects, injection, realize_rename, Realize, realize_mapsTo, realize_edge]
    simp [Fin.snoc, Fin.castPred, Fin.castLT, E]
    exact exists_congr fun f => and_congr_right fun _ =>
      ⟨fun h x hx y hy z => h x y z hx hy, fun h x y z hx hy => h x hx y hy z⟩
  rw [h1, ex_isFunc (fun r => ∀ x ∈ v a, ∀ y ∈ v a, ∀ z, r x z → r y z → x = y)]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, fun x y h => Subtype.ext (hg x.1 x.2 y.1 y.2 (g x).1 ⟨x.2, rfl⟩ ⟨y.2, by rw [h]⟩)⟩
  · rintro ⟨g⟩
    refine ⟨g, fun x hx y hy z => ?_⟩
    rintro ⟨_, h1⟩ ⟨_, h2⟩
    exact congrArg Subtype.val (g.injective (Subtype.ext (h1.trans h2.symm)))

theorem mk_toZFSet (o : Ordinal.{u}) : Cardinal.mk o.toZFSet = Cardinal.lift.{u + 1} o.card := by
  rw [ZFSet.cardinalMk_coe_sort, Ordinal.card_toZFSet]

theorem embeds_om_iff (o : Ordinal.{u}) : Nonempty (o.toZFSet ↪ om.{u}) ↔ o.card ≤ Cardinal.aleph0 := by
  rw [← Cardinal.le_def, om, mk_toZFSet, mk_toZFSet, Cardinal.lift_le, Ordinal.card_omega0]

theorem card_le_aleph0_iff (o : Ordinal.{u}) : o.card ≤ Cardinal.aleph0 ↔ o < Ordinal.omega 1 := by
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord, ← Cardinal.succ_aleph0, Order.lt_succ_iff]

theorem realize_isOmegaOne (A w : Fin n) (hw : v w = om) : Realize E.{u} v (isOmegaOne A w) ↔ v A = om1 := by
  have h1 : Realize E.{u} v (isOmegaOne A w) ↔ (v A).IsOrdinal ∧ ¬ Nonempty (v A ↪ om.{u}) ∧
      ∀ x ∈ v A, Nonempty (x ↪ om.{u}) := by
    simp only [isOmegaOne, realize_rename, Realize, realize_ordinal, realize_injects, realize_bAll]
    simp [Fin.snoc, Fin.castPred, Fin.castLT, hw]
  rw [h1]
  constructor
  · rintro ⟨ho, hn, hc⟩
    obtain ⟨o, ho⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp ho
    rw [← ho, embeds_om_iff, card_le_aleph0_iff, not_lt] at hn
    rw [← ho, om1]
    refine congrArg _ (le_antisymm (not_lt.mp fun h => ?_) hn)
    have := hc (Ordinal.omega 1).toZFSet (by rw [← ho]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
    rw [embeds_om_iff, card_le_aleph0_iff] at this
    exact lt_irrefl _ this
  · intro h
    rw [h, om1]
    refine ⟨ZFSet.isOrdinal_toZFSet _, ?_, fun x hx => ?_⟩
    · rw [embeds_om_iff, card_le_aleph0_iff]; exact lt_irrefl _
    · obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
      rw [embeds_om_iff, card_le_aleph0_iff]; exact ha

end formulas

/-! ## The sentence -/

/-- A proper colouring of `(V, F)` with colours in `C`. -/
def Col (V C F : ZFSet.{u}) : Prop := ∃ g : V → C, ∀ x y : V, ({x.1, y.1} : ZFSet) ∈ F → g x ≠ g y

/-- The conclusion for `(V, F)`. -/
def GoodZ (V F : ZFSet.{u}) : Prop := ∃ c : F → om1.{u}, ∀ f : V → om.{u}, ∃ n : om.{u}, ∀ a : om1.{u},
  ∃ x y : V, ∃ z : F, z.1 = {x.1, y.1} ∧ f x = n ∧ f y = n ∧ c z = a

theorem realize_colorable {n : ℕ} (v : Fin n → ZFSet.{u}) (V C F : Fin n) :
    Realize E.{u} v (colorable V C F) ↔ Col (v V) (v C) (v F) := by
  have h1 : Realize E.{u} v (colorable V C F) ↔ ∃ f, ZFSet.IsFunc (v V) (v C) f ∧
      ∀ x ∈ v V, ∀ y ∈ v V, ({x, y} : ZFSet) ∈ v F → ¬ ∃ z, ZFSet.pair x z ∈ f ∧ ZFSet.pair y z ∈ f := by
    simp only [colorable, realize_rename, Realize, realize_proper]
    simp [Fin.snoc, Fin.castPred, Fin.castLT]
  rw [h1, ex_isFunc (fun r => ∀ x ∈ v V, ∀ y ∈ v V, ({x, y} : ZFSet) ∈ v F → ¬ ∃ z, r x z ∧ r y z)]
  refine exists_congr fun g => ⟨fun h x y hxy he => ?_, fun h x hx y hy hxy => ?_⟩
  · exact h x.1 x.2 y.1 y.2 hxy ⟨(g x).1, ⟨x.2, rfl⟩, ⟨y.2, by rw [he]⟩⟩
  · rintro ⟨z, ⟨_, h1⟩, ⟨_, h2⟩⟩
    exact h ⟨x, hx⟩ ⟨y, hy⟩ hxy (Subtype.ext (h1.trans h2.symm))

theorem realize_good (v : Fin 4 → ZFSet.{u}) (h0 : v 0 = om) (h1 : v 1 = om1) :
    Realize E.{u} v good ↔ GoodZ (v 2) (v 3) := by
  have h : Realize E.{u} v good ↔ ∃ c, ZFSet.IsFunc (v 3) om1 c ∧ ∀ f, ZFSet.IsFunc (v 2) om f →
      ∃ n ∈ om.{u}, ∀ a ∈ om1.{u}, ∃ x ∈ v 2, ∃ y ∈ v 2, ∃ z ∈ v 3, z = {x, y} ∧ ZFSet.pair x n ∈ f ∧ ZFSet.pair y n ∈ f ∧
        ZFSet.pair z a ∈ c := by
    simp only [good, spans, realize_rename, Realize, realize_mapsTo, realize_bEx, realize_bAll, realize_pair, realize_edge]
    simp [Fin.snoc, Fin.castPred, Fin.castLT, h0, h1]
  rw [h, ex_isFunc (fun r => ∀ f, ZFSet.IsFunc (v 2) om f →
      ∃ n ∈ om.{u}, ∀ a ∈ om1.{u}, ∃ x ∈ v 2, ∃ y ∈ v 2, ∃ z ∈ v 3, z = {x, y} ∧ ZFSet.pair x n ∈ f ∧ ZFSet.pair y n ∈ f ∧ r z a)]
  refine exists_congr fun c => ?_
  rw [all_isFunc (fun r => ∃ n ∈ om.{u}, ∀ a ∈ om1.{u}, ∃ x ∈ v 2, ∃ y ∈ v 2, ∃ z ∈ v 3, z = {x, y} ∧ r x n ∧ r y n ∧
    ∃ hx : z ∈ v 3, (c ⟨z, hx⟩).1 = a)]
  refine forall_congr' fun f => ?_
  constructor
  · rintro ⟨n, hn, h⟩
    refine ⟨⟨n, hn⟩, fun a => ?_⟩
    obtain ⟨x, hx, y, hy, z, hz, he, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩ := h a.1 a.2
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, he, Subtype.ext h1, Subtype.ext h2, Subtype.ext h3⟩
  · rintro ⟨n, h⟩
    refine ⟨n.1, n.2, fun a ha => ?_⟩
    obtain ⟨x, y, z, he, h1, h2, h3⟩ := h ⟨a, ha⟩
    exact ⟨x.1, x.2, y.1, y.2, z.1, z.2, he, ⟨x.2, by rw [← h1]⟩, ⟨y.2, by rw [← h2]⟩, ⟨z.2, by rw [h3]⟩⟩

/-- **The meaning of `Q` in the universe of sets.** -/
theorem realize_Q : Realize E.{u} Fin.elim0 Q ↔ ∀ V F : ZFSet.{u}, (∀ p ∈ F, ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ p = {x, y}) →
    Col V om1 F → ¬ Col V om F → GoodZ V F := by
  have h : Realize E.{u} Fin.elim0 Q ↔ ∀ w : ZFSet.{u}, w = om → ∀ A : ZFSet.{u}, A = om1 → ∀ V F : ZFSet.{u},
      (∀ p ∈ F, ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ p = {x, y}) → Col V A F → ¬ Col V w F → GoodZ V F := by
    simp only [Q, Realize, realize_isOmega, realize_isGraph, realize_colorable]
    constructor
    · intro h w hw A hA V F hg hc hn
      exact (realize_good _ hw hA).mp (h w hw A ((realize_isOmegaOne _ 1 0 hw).mpr hA) V F hg hc hn)
    · intro h w hw A hA V F hg hc hn
      have hA : A = om1 := (realize_isOmegaOne (Fin.snoc (Fin.snoc Fin.elim0 w) A) 1 0 hw).mp hA
      exact (realize_good _ hw hA).mpr (h w hw A hA V F hg hc hn)
  rw [h]
  exact ⟨fun h V F => h om rfl om1 rfl V F, fun h w hw A hA V F => by subst hw hA; exact h V F⟩

end

end Erdos1176.Sent
