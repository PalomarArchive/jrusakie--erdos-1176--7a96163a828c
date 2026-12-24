import Erdos1176.Proof.Flat

/-!
# A set of stages with many pairwise compatible conditions

The entire stage order lives in the same universe as the vertices. Put
λ = 2^ℵ₀, κ = 2^λ. The only cofinality input is König's theorem.
No continuum hypothesis or regularity of κ is needed.
-/

open Cardinal Set
set_option linter.unusedSectionVars false

namespace Erdos1176.Flat
noncomputable section

def Tags (_W : Type) := Set ℕ
instance {W : Type} : EmptyCollection (Tags W) := ⟨(∅ : Set ℕ)⟩
abbrev Stage (W : Type) := (2 ^ #(Tags W) : Cardinal).ord.ToType

variable {W : Type} [LinearOrder W] [OmegaOne W]
local instance : Uncountable W := OmegaOne.uncountable

theorem tags_eq : #(Tags W) = 𝔠 := by
  unfold Tags
  rw [mk_set, mk_nat]
  rfl

theorem tags_bound : #W ≤ #(Tags W) := by
  rw [tags_eq]
  by_contra! h
  have ht := (ord_lt_ord.mpr h).trans_le (ord_le_type (α := W) (· < ·))
  obtain ⟨x,hx⟩ := Ordinal.typein_surj (α := W) (· < ·) ht
  have he := congrArg Ordinal.card hx
  rw [Ordinal.card_typein, card_ord] at he
  have hc : #(Iio x) ≤ ℵ₀ := le_aleph0_iff_set_countable.mpr
    ((OmegaOne.countable_Iic x).mono Iio_subset_Iic_self)
  exact aleph0_lt_continuum.not_ge (he.ge.trans hc)

theorem tags_inf : ℵ₀ ≤ #(Tags W) := aleph0_le_continuum.trans tags_eq.ge

theorem stage_size : #(Stage W) = 2 ^ #(Tags W) := mk_ord_toType _

theorem stage_cof : #(Tags W) < Order.cof (Stage W) := by
  unfold Stage
  rw [Ordinal.cof_toType]
  exact lt_cof_ord_power tags_inf one_lt_two

theorem stage_bound : #(Tags W) ≤ #(Stage W) := by
  rw [stage_size]
  exact (cantor _).le

theorem stage_inf : ℵ₀ ≤ #(Stage W) := tags_inf.trans stage_bound

theorem stage_nonempty : Nonempty (Stage W) := by
  by_contra hn
  have he : IsEmpty (Stage W) := not_nonempty_iff.mp hn
  exact one_ne_zero (α := Cardinal.{0}) (le_bot_iff.mp
    (show (1 : Cardinal) ≤ 0 from (one_le_aleph0.trans (stage_inf (W := W))).trans
      (mk_eq_zero_iff.mpr he).le))

theorem stage_noMax : NoMaxOrder (Stage W) := by
  have : NoTopOrder (Stage W) :=
    Order.cof_ne_one_iff.mp ((one_le_aleph0.trans tags_inf).trans_lt stage_cof).ne'
  exact NoTopOrder.to_noMaxOrder _

theorem stage_initial (b : Stage W) : #(Iio b) < #(Stage W) := by
  apply mk_Iio_lt
  unfold Stage
  rw [mk_ord_toType, Ordinal.type_toType]

/-- At most λ many types of data will suffice to witness compatibility. -/
abbrev CS (X : Type) := {s : Set X // s.Countable}
abbrev CoverKey (W : Type) :=
  W × CS (W × W) × (ℕ → Tags W) × CS (Set ℕ × CS (W × Bool × ℕ))

/-- The order type of the stages embeds in the power set of the tags. -/
def enc (W : Type) : Stage W ↪ Set (Tags W) :=
  Classical.choice (show #(Stage W) ≤ #(Set (Tags W)) from by
    rw [mk_set, Stage, mk_ord_toType])

def mask (T : ℕ → Tags W) (a : Stage W) : Set ℕ := {n | T n ∈ enc W a}

/-- Countably many tests separate all the stages in any one support. -/
theorem exists_tests {s : Set (Stage W)} (hs : s.Countable) :
    ∃ T : ℕ → Tags W, InjOn (mask T) s := by
  classical
  have h : ∀ a b : Stage W, ∃ t : Tags W, (t ∈ enc W a ↔ t ∈ enc W b) → a = b := by
    intro a b
    by_contra he
    push Not at he
    apply (he ∅).2
    exact (enc W).injective (Set.ext fun t => (he t).1)
  choose g hg using h
  let f : Stage W × Stage W → Tags W := fun x => g x.1 x.2
  obtain ⟨T, hT⟩ := (((hs.prod hs).image f).insert ∅).exists_eq_range (insert_nonempty _ _)
  refine ⟨T, fun a ha b hb he => hg a b ?_⟩
  have ht : g a b ∈ range T := by
    rw [← hT]
    exact Or.inr ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  obtain ⟨n, hn⟩ := ht
  rw [← hn]
  exact Set.ext_iff.mp he n

def tests (p : Pre W (Stage W)) : ℕ → Tags W :=
  (exists_tests p.supp_ctbl).choose

def ladderCode (p : Pre W (Stage W)) : CS (W × W) :=
  ⟨{e | e.2 ∈ p.lad e.1}, by
    refine ((OmegaOne.countable_Iic p.ht).prod (OmegaOne.countable_Iic p.ht)).mono ?_
    rintro ⟨v,u⟩ (hu : u ∈ p.lad v)
    have hv : v ≤ p.ht := by
      by_contra! h
      rw [p.lad_out v h] at hu
      exact hu
    exact ⟨hv,(p.lad_lt v hu).le.trans hv⟩⟩

def colCode (p : Pre W (Stage W)) (a : Stage W) : CS (W × Bool × ℕ) :=
  ⟨(fun v => (v, p.col a v)) '' Iic p.ht, (OmegaOne.countable_Iic p.ht).image _⟩

def coverKey (p : Pre W (Stage W)) : CoverKey W :=
  (p.ht, ladderCode p, tests p,
    ⟨(fun a => (mask (tests p) a, colCode p a)) '' p.supp, p.supp_ctbl.image _⟩)

theorem key_spec {p q : Pre W (Stage W)} (he : coverKey p = coverKey q) :
    p.ht = q.ht ∧ p.lad = q.lad ∧ ∀ a ∈ p.supp, a ∈ q.supp → p.col a = q.col a := by
  simp only [coverKey, Prod.mk.injEq] at he
  obtain ⟨hht, hlad, ht, hm⟩ := he
  refine ⟨hht, ?_, fun a ha hb => ?_⟩
  · funext v
    ext u
    exact Set.ext_iff.mp (congrArg Subtype.val hlad) (v,u)
  have hh : (mask (tests p) a, colCode p a) ∈ (fun b => (mask (tests q) b, colCode q b)) '' q.supp := by
    apply (Set.ext_iff.mp (congrArg Subtype.val hm) _).mp
    exact ⟨a, ha, rfl⟩
  obtain ⟨b, hb', e⟩ := hh
  rw [ht] at e
  have hba : b = a := (exists_tests q.supp_ctbl).choose_spec hb' hb (congrArg Prod.fst e)
  subst b
  have hcode : colCode q a = colCode p a := congrArg Prod.snd e
  funext v
  by_cases hv : v ≤ p.ht
  · have h : (v, p.col a v) ∈ (colCode q a).val := by
      rw [hcode]
      exact ⟨v,hv,rfl⟩
    obtain ⟨w,_,hw⟩ := h
    have hwv : w = v := congrArg Prod.fst hw
    subst w
    exact (congrArg Prod.snd hw).symm
  · rw [p.col_out a v (Or.inr (not_le.mp hv)), q.col_out a v (Or.inr (hht ▸ not_le.mp hv))]

/-- Legality is inherited when the ladders and the relevant column are unchanged. -/
theorem legal_merge {N : Names W (Stage W)} {p t : Pre W (Stage W)}
    {a : Stage W} (hp : LegalAt N a p) (h : t ≤ p) (hht : t.ht = p.ht)
    (hlad : t.lad = p.lad) (hc : t.col a = p.col a) : LegalAt N a t := by
  rw [legalAt_iff, hht, hlad, hc]
  exact fun v hv u hu e => (legalAt_iff.mp hp v hv u hu e).mono (Pre.res_mono h a)

/-- Equal keys witness compatibility for *every* choice of the names. -/
theorem key_linked {N : Names W (Stage W)} {p q : Pre W (Stage W)}
    (hp : p ∈ Pos N ⊤) (hq : q ∈ Pos N ⊤) (he : coverKey p = coverKey q) :
    ∃ t ∈ Pos N ⊤, t ≤ p ∧ t ≤ q := by
  classical
  obtain ⟨hht, hlad, hc⟩ := key_spec he
  let t : Pre W (Stage W) := { p with
    supp := p.supp ∪ q.supp
    col := fun a => if a ∈ p.supp then p.col a else q.col a
    supp_ctbl := p.supp_ctbl.union q.supp_ctbl
    col_out := by
      intro a v hv
      split_ifs with ha
      · exact p.col_out a v (hv.imp_left fun h ha' => h (Or.inl ha'))
      · exact q.col_out a v (hv.imp (fun h ha' => h (Or.inr ha')) (fun h => hht ▸ h)) }
  have cp : ∀ a ∈ p.supp, t.col a = p.col a := fun a ha => ite_eq_left ha
  have cq : ∀ a ∈ q.supp, t.col a = q.col a := by
    intro a hq'
    by_cases ha : a ∈ p.supp
    · exact (cp a ha).trans (hc a ha hq')
    · exact ite_eq_right ha
  have tp : t ≤ p := ⟨le_rfl, fun _ _ => rfl, subset_union_left, fun a ha v _ => congrFun (cp a ha) v⟩
  have tq : t ≤ q := ⟨hht.ge, fun v _ => congrFun hlad v, subset_union_right,
    fun a ha v _ => congrFun (cq a ha) v⟩
  refine ⟨t, ⟨t.below_top, fun a ha => ?_⟩, tp, tq⟩
  rcases ha with ha | ha
  · exact legal_merge (hp.2 a ha) tp rfl rfl (cp a ha)
  · exact legal_merge (hq.2 a ha) tq hht hlad (cq a ha)

end
end Erdos1176.Flat
