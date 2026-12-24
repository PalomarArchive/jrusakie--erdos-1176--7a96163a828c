module

public import Erdos1176.Proof.Closed
public import Erdos1176.Proof.Capacity

@[expose] public section


/-!
# Every name of a set of pairs is treated by a stage

Schedule every table cofinally often. For each pair and key it suffices
to retain one witness to membership, because any two conditions with the
same key are compatible. A single bound on the supports of these
witnesses permits a later stage to use the table.
-/

open Set Cardinal
set_option linter.unusedSectionVars false

namespace Erdos1176.Flat
attribute [local instance] stage_noMax stage_nonempty

variable {W : Type} [LinearOrder W] [OmegaOne W]

/-! ## Supports and heights can be increased -/

/-- `a` can be added to the support, and the height increased. -/
theorem exists_mem_supp' {N : Names W (Stage W)} {p : Pre W (Stage W)} (hp : p ∈ Pos N ⊤) (a : (Stage W)) (e : W) :
    ∃ q ∈ Pos N ⊤, q ≤ p ∧ a ∈ q.supp ∧ e < q.ht := by
  have key : ∃ q ∈ Pos N ⊤, q ≤ p ∧ a ∈ q.supp := by
    by_cases ha : a ∈ p.supp
    · exact ⟨p, hp, le_rfl, ha⟩
    have hne : (univ : Set W).Nonempty := ⟨p.ht, trivial⟩
    let m := wellFounded_lt.min (univ : Set W) hne
    have hm : ∀ v, m ≤ v := fun v => not_lt.1 (wellFounded_lt.not_lt_min _ (mem_univ v))
    let b : (Stage W) := Order.succ a
    -- add `a` to `p|(a+1)`, then amalgamate
    have hpb : p.res b ∈ Pos N b := Pos.res hp b
    have hSb : ∀ a' ∈ ({a} : Set (Stage W)), (a : WithTop (Stage W)) ≤ a' := fun a' h => by rw [mem_singleton_iff.1 h]
    have hpa : p.res b ∈ Pos N a := by
      refine ⟨fun a' ha' => ?_, hpb.2⟩
      have h1 := Order.lt_succ_iff.1 (WithTop.coe_lt_coe.1 ha'.2)
      exact WithTop.coe_lt_coe.2 (lt_of_le_of_ne h1 fun h => ha (h ▸ ha'.1))
    have h1 : ext (p.res b) {a} (countable_singleton a) m (fun _ _ => default) (fun _ => default) ∈ Pos N b := by
      refine ext_mem hpa (coe_lt_succ a).le hSb (fun a' h => by rw [mem_singleton_iff.1 h]; exact coe_lt_succ a) (hm _) ?_
      intro a' _ v hv u hu _
      exact absurd ((p.res b).lad_lt v hu) (not_lt.2 (hv.trans (hm u)))
    have h2 : ext (p.res b) {a} (countable_singleton a) m (fun _ _ => default) (fun _ => default) ≤ p.res b := by
      refine ⟨le_rfl, fun _ _ => rfl, fun _ h => Or.inl h, fun a' ha' v _ => ?_⟩
      have hne : a' ∉ ({a} : Set (Stage W)) := fun h => ha (by rw [← mem_singleton_iff.1 h]; exact ha'.1)
      rw [ext_col_old hne]
    obtain ⟨t, ht, htp, htr, -, -⟩ := exists_amalgam (b := (b : WithTop (Stage W))) le_top hp h1 h2 (fun _ => default)
    refine ⟨t, ht, htp, ?_⟩
    have : a ∈ (t.res b).supp := by rw [htr]; exact Or.inr rfl
    exact this.1
  obtain ⟨q, hq, hqp, haq⟩ := key
  obtain ⟨r, hr, hrq, he⟩ := exists_ht_lt hq e
  exact ⟨r, hr, hrq.trans hqp, hrq.2.2.1 haq, he⟩

/-- A table encodes a downward union of cones for each ordered pair. -/
def tableRel (D : Table W) (p : Pre W (Stage W)) (u v : W) : Prop :=
  ∃ k d, D (k, u, v) = some d ∧ p ≤ d

def Universal (N : Names W (Stage W)) : Prop :=
  ∀ (D : Table W) (b : Stage W), ∃ a : Stage W, b ≤ a ∧
    ∀ r u v, N a r u v ↔ tableRel D r u v

/-- Bookkeeping with no regularity or continuum hypothesis. -/
theorem exists_universal' : ∃ N : Names W (Stage W), Universal N := by
  obtain ⟨j⟩ := table_bound (W := W)
  let σ : Stage W → Table W × Stage W := Function.invFun j
  have hσ : Function.Surjective σ := Function.invFun_surjective j.injective
  refine ⟨fun a => tableRel (σ a).1, fun D b => ?_⟩
  suffices ∃ a, b ≤ a ∧ (σ a).1 = D by
    obtain ⟨a, hba, ha⟩ := this
    refine ⟨a, hba, fun r u v => ?_⟩
    change tableRel (σ a).1 r u v ↔ _
    rw [ha]
  by_contra hcon
  push Not at hcon
  choose g hg using fun c : Stage W => hσ (D, c)
  have hlt : ∀ c, g c < b := fun c => by
    by_contra h
    exact hcon (g c) (not_lt.mp h) (by rw [hg])
  have hinj : Function.Injective fun c => (⟨g c, hlt c⟩ : Iio b) := by
    intro c c' h
    have h1 : g c = g c' := congrArg Subtype.val h
    have h2 := (hg c).symm.trans ((congrArg σ h1).trans (hg c'))
    exact congrArg Prod.snd h2
  exact (stage_initial b).not_ge (mk_le_of_injective hinj)

/-- The selected witness at a key exists exactly when some such condition exists. -/
theorem choose_table (N : Names W (Stage W)) (Z : Pre W (Stage W) → W → W → Prop) :
    ∃ D : Table W,
      (∀ k u v d, D (k, u, v) = some d → d ∈ Pos N ⊤ ∧ coverKey d = k ∧ Z d u v) ∧
      (∀ p ∈ Pos N ⊤, ∀ u v, Z p u v → ∃ d, D (coverKey p, u, v) = some d) := by
  classical
  let R : Index W → Pre W (Stage W) → Prop :=
    fun i d => d ∈ Pos N ⊤ ∧ coverKey d = i.1 ∧ Z d i.2.1 i.2.2
  let D : Table W := fun i => if h : ∃ d, R i d then some h.choose else none
  refine ⟨D, ?_, ?_⟩
  · intro k u v d hd
    unfold D at hd
    split at hd
    next h =>
      have he := Option.some.inj hd
      subst d
      exact h.choose_spec
    next => contradiction
  · intro p hp u v hz
    have h : ∃ d, R (coverKey p, u, v) d := ⟨p, hp, rfl, hz⟩
    exact ⟨h.choose, dite_eq_left h⟩

/-- Every downward name is reflected by a single stage, simultaneously for
all pairs. Only predensity of the table witnesses is needed. -/
theorem exists_coordinate' {N : Names W (Stage W)} (hN : Universal N)
    (Z : Pre W (Stage W) → W → W → Prop)
    (hmono : ∀ {p q u v}, q ≤ p → Z p u v → Z q u v) :
    ∃ a : Stage W, ∀ p ∈ Pos N ⊤, a ∈ p.supp → ∀ v ≤ p.ht, ∀ u ∈ p.lad v,
    p.col a u = p.col a v →
    Frc (Pos N ⊤) (fun r => Z r u v) p (p.col a v).1 := by
  obtain ⟨D, hD, hsel⟩ := choose_table N Z
  obtain ⟨b, hb⟩ := bound_supp D
  obtain ⟨a, hba, ha⟩ := hN D b
  refine ⟨a, fun p hp hap v hv u hu huv => ?_⟩
  have h := legalAt_iff.mp (hp.2 a hap) v hv u hu huv
  cases hi : (p.col a v).1 with
  | false =>
    rw [hi] at h
    intro r hr hrp hZ
    obtain ⟨d, hd⟩ := hsel r hr u v hZ
    obtain ⟨hlegal, hkey, -⟩ := hD _ _ _ _ hd
    obtain ⟨t, ht, htr, htd⟩ := key_linked hr hlegal hkey.symm
    have hda : d.Below a := (hb _ _ hd).mono (WithTop.coe_le_coe.mpr hba)
    apply h (t.res a) (Pos.res ht a) (Pre.res_mono (htr.trans hrp) a)
    exact (ha _ _ _).mpr ⟨coverKey r, d, hd, (Pre.le_res_iff hda).mpr htd⟩
  | true =>
    rw [hi] at h
    intro r hr hrp
    obtain ⟨s, hs, hsr, hsN⟩ := h (r.res a) (Pos.res hr a) (Pre.res_mono hrp a)
    obtain ⟨k, d, hd, hsd⟩ := (ha s u v).mp hsN
    obtain ⟨t, ht, htr, hts, -⟩ := exists_amalgam le_top hr hs hsr (fun _ => default)
    have hts' : t ≤ s := hts ▸ t.le_res a
    exact ⟨t, ht, htr, hmono (hts'.trans hsd) (hD k u v d hd).2.2⟩

end Erdos1176.Flat
