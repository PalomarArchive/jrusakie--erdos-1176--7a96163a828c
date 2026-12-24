module

public import Erdos1176.Proof.Flat

@[expose] public section


/-!
# the filler lemma (L2) and the diagonal fusion lemma (L3)
-/

open Set
set_option linter.unusedSectionVars false

namespace Erdos1176.Flat

universe u v
variable {W : Type u} {K : Type v} [LinearOrder W] [LinearOrder K] [OmegaOne W] [WellFoundedLT K]
  {N : Names W K}

/-! ## Filler -/

/-- An injective choice of new second coordinates that avoids the colours used below `e` on the ladders. -/
theorem exists_filler (q : Pre W K) (e : W) (f : W → Bool × ℕ) :
    ∃ g : W → ℕ, InjOn g (Iic q.ht) ∧ ∀ v, e < v → ∀ u ∈ q.lad v, u ≤ e → (f u).2 ≠ g v := by
  obtain ⟨c, hc⟩ := Set.countable_iff_exists_injOn.1 (OmegaOne.countable_Iic q.ht)
  have key : ∀ v, ∃ n : ℕ, e < v → ∀ u ∈ q.lad v, u ≤ e → (f u).2 ≠ Nat.pair (c v) n := by
    intro v
    by_cases hv : e < v
    · have hfin : ((fun u => (f u).2) '' (q.lad v ∩ Iic e)).Finite := (q.lad_fin v e hv).image _
      have hinf : (range fun n => Nat.pair (c v) n).Infinite :=
        infinite_range_of_injective fun a b h => (Nat.pair_eq_pair.1 h).2
      obtain ⟨x, ⟨n, rfl⟩, hx⟩ := hinf.exists_notMem_finite hfin
      exact ⟨n, fun _ u hu hue h => hx ⟨u, ⟨hu, hue⟩, h⟩⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose n hn using key
  exact ⟨fun v => Nat.pair (c v) (n v), fun a ha b hb h => hc ha hb (Nat.pair_eq_pair.1 h).1,
    fun v hv u hu hue => hn v hv u hu hue⟩

noncomputable def filler (q : Pre W K) (e : W) (f : W → Bool × ℕ) : W → ℕ :=
  (exists_filler q e f).choose

open Classical in
/-- `q` together with new coordinates `a ∈ S`: the colours `f a` up to the height `e`, and filler
values with first index `!(z a).1` above `e`. -/
noncomputable def ext (q : Pre W K) (S : Set K) (hS : S.Countable) (e : W)
    (f : K → W → Bool × ℕ) (z : K → Bool × ℕ) : Pre W K where
  ht := q.ht
  lad := q.lad
  supp := q.supp ∪ S
  col a v := if q.ht < v then default else if a ∈ S then
    (if v ≤ e then f a v else (!(z a).1, filler q e (f a) v)) else q.col a v
  lad_lt := q.lad_lt
  lad_fin := q.lad_fin
  lad_out := q.lad_out
  supp_ctbl := q.supp_ctbl.union hS
  col_out a v h := by
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd h (by simp [h2, h1])
    · exact absurd h (by simp [h2, h1])
    · exact q.col_out a v (h.imp_left fun h h' => h (Or.inl h'))

section ext
variable {q : Pre W K} {S : Set K} {hS : S.Countable} {e : W} {f : K → W → Bool × ℕ}
  {z : K → Bool × ℕ} {b : WithTop K}

theorem ext_col_old {a : K} (ha : a ∉ S) : (ext q S hS e f z).col a = q.col a := by
  funext v
  by_cases h : q.ht < v
  · simp [ext, h, q.col_out a v (Or.inr h)]
  · simp [ext, h, ha]

theorem ext_col_low {a : K} (ha : a ∈ S) (he : e ≤ q.ht) {v : W} (hv : v ≤ e) :
    (ext q S hS e f z).col a v = f a v := by
  simp [ext, ha, hv, not_lt.2 (hv.trans he)]

theorem ext_col_high {a : K} (ha : a ∈ S) {v : W} (hv : e < v) (hv' : v ≤ q.ht) :
    (ext q S hS e f z).col a v = (!(z a).1, filler q e (f a) v) := by
  simp [ext, ha, not_le.2 hv, not_lt.2 hv']

/-- The filler avoids the colour `z a`. -/
theorem ext_col_ne {a : K} (ha : a ∈ S) {v : W} (hv : e < v) (hv' : v ≤ q.ht) :
    (ext q S hS e f z).col a v ≠ z a := by
  rw [ext_col_high ha hv hv']
  intro h
  have := congrArg Prod.fst h
  simp at this

theorem ext_res (hq : q.Below b) (hSb : ∀ a ∈ S, b ≤ (a : WithTop K)) :
    (ext q S hS e f z).res b = q := by
  refine Pre.ext rfl rfl (Subset.antisymm ?_ fun a ha => ⟨Or.inl ha, hq a ha⟩) (funext fun a => ?_)
  · rintro a ⟨ha | ha, hab⟩
    · exact ha
    · exact absurd hab (not_lt.2 (hSb a ha))
  · by_cases hab : (a : WithTop K) < b
    · rw [Pre.res_col hab, ext_col_old fun ha => not_lt.2 (hSb a ha) hab]
    · funext v
      rw [((ext q S hS e f z).res b).col_out a v (Or.inl fun h => hab h.2), q.col_out a v (Or.inl fun h => hab (hq a h))]

/-- L2, the filler lemma. If the new coordinates are legal up to the height `e`, then `ext` is legal. -/
theorem ext_mem {c : WithTop K} (hq : q ∈ Pos N b) (hbc : b ≤ c) (hSb : ∀ a ∈ S, b ≤ (a : WithTop K))
    (hSc : ∀ a ∈ S, (a : WithTop K) < c) (he : e ≤ q.ht)
    (hf : ∀ a ∈ S, ∀ v ≤ e, ∀ u ∈ q.lad v, f a u = f a v →
      Frc (Pos N a) (fun r => N a r u v) ((ext q S hS e f z).res a) (f a v).1) :
    ext q S hS e f z ∈ Pos N c := by
  refine ⟨?_, fun a ha => ?_⟩
  · rintro a (ha | ha)
    · exact (hq.1 a ha).trans_le hbc
    · exact hSc a ha
  · by_cases haS : a ∈ S
    · rw [legalAt_iff]
      intro v hv u hu huv
      have hv : v ≤ q.ht := hv
      have hu' : u < v := q.lad_lt v hu
      rcases le_or_gt v e with hve | hve
      · rw [ext_col_low haS he hve, ext_col_low haS he (hu'.le.trans hve)] at huv
        rw [ext_col_low haS he hve]
        exact hf a haS v hve u hu huv
      · exfalso
        have hg := (exists_filler q e (f a)).choose_spec
        rw [ext_col_high haS hve hv] at huv
        rcases le_or_gt u e with hue | hue
        · rw [ext_col_low haS he hue] at huv
          exact hg.2 v hve u hu hue (congrArg Prod.snd huv)
        · rw [ext_col_high haS hue (hu'.le.trans hv)] at huv
          exact hu'.ne (hg.1 (hu'.le.trans hv) hv (congrArg Prod.snd huv))
    · have haq : a ∈ q.supp := ha.resolve_right haS
      refine (legalAt_congr (p := ext q S hS e f z) (q := q) rfl rfl (ext_col_old haS) ?_).2 (hq.2 a haq)
      have h1 := ext_res (hS := hS) (e := e) (f := f) (z := z) hq.1 hSb
      calc (ext q S hS e f z).res a = ((ext q S hS e f z).res b).res a := (Pre.res_res _ (hq.1 a haq).le).symm
        _ = q.res a := by rw [h1]

end ext

/-- Amalgamation: `p` can be extended along any `q ≤ p|b`, and the new values avoid `z`. -/
theorem exists_amalgam {p q : Pre W K} {b c : WithTop K} (hbc : b ≤ c) (hp : p ∈ Pos N c)
    (hq : q ∈ Pos N b) (hqp : q ≤ p.res b) (z : K → Bool × ℕ) :
    ∃ t ∈ Pos N c, t ≤ p ∧ t.res b = q ∧ t.ht = q.ht ∧
      ∀ a ∈ p.supp, b ≤ (a : WithTop K) → ∀ v, p.ht < v → v ≤ q.ht → t.col a v ≠ z a := by
  set S : Set K := {a ∈ p.supp | b ≤ (a : WithTop K)} with hSdef
  have hS : S.Countable := p.supp_ctbl.mono (sep_subset _ _)
  have hSb : ∀ a ∈ S, b ≤ (a : WithTop K) := fun a ha => ha.2
  have hres := ext_res (hS := hS) (e := p.ht) (f := p.col) (z := z) hq.1 hSb
  have hle : ext q S hS p.ht p.col z ≤ p := by
    refine ⟨hqp.1, hqp.2.1, fun a ha => ?_, fun a ha v hv => ?_⟩
    · rcases lt_or_ge (a : WithTop K) b with hab | hab
      · exact Or.inl (hqp.2.2.1 ⟨ha, hab⟩)
      · exact Or.inr ⟨ha, hab⟩
    · by_cases haS : a ∈ S
      · exact ext_col_low haS hqp.1 hv
      · have hab : (a : WithTop K) < b := not_le.1 fun h => haS ⟨ha, h⟩
        rw [ext_col_old haS, hqp.2.2.2 a ⟨ha, hab⟩ v hv, Pre.res_col hab]
  refine ⟨ext q S hS p.ht p.col z, ?_, hle, hres, rfl, fun a ha hab v hv hv' =>
    ext_col_ne (show a ∈ S from ⟨ha, hab⟩) hv hv'⟩
  refine ext_mem hq hbc hSb (fun a ha => hp.1 a ha.1) hqp.1 fun a ha v hv u hu huv => ?_
  have hu' : u ∈ p.lad v := by
    have h : q.lad v = p.lad v := hqp.2.1 v hv
    rw [← h]; exact hu
  exact (legalAt_iff.1 (hp.2 a ha.1) v hv u hu' huv).mono (Pre.res_mono hle a)

/-! ## Fusion -/

section fusion
variable (b : ℕ → WithTop K) (q : ℕ → Pre W K)

open Classical in
/-- The union of the `q n`, with the ladder `D` at the new top `d`. -/
noncomputable def fuse (d : W) (hd : ∀ n, (q n).ht < d) (D : Set W) (hD : D ⊆ Iio d)
    (hD' : ∀ e < d, (D ∩ Iic e).Finite)
    (hfin : ∀ v, ∀ e < v, ((⋃ n, (q n).lad v) ∩ Iic e).Finite) : Pre W K where
  ht := d
  lad v := if v = d then D else ⋃ n, (q n).lad v
  supp := ⋃ n, (q n).supp
  col a v := if h : ∃ n, a ∈ (q n).supp ∧ v ≤ (q n).ht then (q h.choose).col a v else default
  lad_lt v := by
    split_ifs with h
    · exact h ▸ hD
    · exact iUnion_subset fun n => (q n).lad_lt v
  lad_fin v e he := by
    split_ifs with h
    · exact hD' e (h ▸ he)
    · exact hfin v e he
  lad_out v hv := by
    rw [ite_eq_right hv.ne']
    exact iUnion_eq_empty.2 fun n => (q n).lad_out v ((hd n).trans hv)
  supp_ctbl := countable_iUnion fun n => (q n).supp_ctbl
  col_out a v h := by
    rw [dite_eq_right]
    rintro ⟨n, hn, hv⟩
    rcases h with h | h
    · exact h (mem_iUnion.2 ⟨n, hn⟩)
    · exact absurd (hv.trans_lt (hd n)) (not_lt.2 h.le)

variable {b q}

theorem seq_res_le (hq : ∀ n, (q n).Below (b n)) (hle : ∀ n, (q (n + 1)).res (b n) ≤ q n) {n m : ℕ}
    (h : n ≤ m) : q m ≤ q n := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ((Pre.le_res_iff (hq m)).1 (hle m)).trans ih

/-- L3, diagonal fusion. The case `D = ∅` is used for `σ`-closure and at limits, the case of empty
supports at step 0. -/
theorem exists_fusion (_hb : Monotone b) (hq : ∀ n, q n ∈ Pos N (b n))
    (hle : ∀ n, (q (n + 1)).res (b n) ≤ q n) {d : W} (hd : ∀ n, (q n).ht < d)
    (hd' : ∀ e < d, ∃ n, e ≤ (q n).ht) (D : Set W) (hD : D ⊆ Iio d)
    (hD' : ∀ e < d, (D ∩ Iic e).Finite) (hDS : D = ∅ ∨ ∀ n, (q n).supp = ∅)
    {c : WithTop K} (hc : ∀ n, b n ≤ c) :
    ∃ t ∈ Pos N c, t.ht = d ∧ t.lad d = D ∧ (∀ n, t ≤ q n) ∧ t.supp = ⋃ n, (q n).supp := by
  classical
  have hmono : ∀ {n m : ℕ}, n ≤ m → q m ≤ q n := seq_res_le (fun n => (hq n).1) hle
  have hlad : ∀ n, ∀ v ≤ (q n).ht, ⋃ k, (q k).lad v = (q n).lad v := by
    intro n v hv
    refine Subset.antisymm (iUnion_subset fun k => ?_) (subset_iUnion (fun k => (q k).lad v) n)
    rcases le_total n k with h | h
    · rw [(hmono h).2.1 v hv]
    · by_cases hvk : v ≤ (q k).ht
      · rw [(hmono h).2.1 v hvk]
      · rw [(q k).lad_out v (not_le.1 hvk)]; exact empty_subset _
  have hfin : ∀ v, ∀ e < v, ((⋃ n, (q n).lad v) ∩ Iic e).Finite := by
    intro v e he
    rcases lt_or_ge v d with hv | hv
    · obtain ⟨n, hn⟩ := hd' v hv
      rw [hlad n v hn]; exact (q n).lad_fin v e he
    · rw [iUnion_eq_empty.2 fun n => (q n).lad_out v ((hd n).trans_le hv)]
      simp
  set t := fuse q d hd D hD hD' hfin with ht
  have htl : ∀ n, ∀ v ≤ (q n).ht, t.lad v = (q n).lad v := by
    intro n v hv
    change (if v = d then D else ⋃ k, (q k).lad v) = _
    rw [ite_eq_right (hv.trans_lt (hd n)).ne, hlad n v hv]
  have htc : ∀ n, ∀ a ∈ (q n).supp, ∀ v ≤ (q n).ht, t.col a v = (q n).col a v := by
    intro n a ha v hv
    have h : ∃ n, a ∈ (q n).supp ∧ v ≤ (q n).ht := ⟨n, ha, hv⟩
    change (if h : ∃ n, a ∈ (q n).supp ∧ v ≤ (q n).ht then (q h.choose).col a v else default) = _
    rw [dite_eq_left h]
    rcases le_total n h.choose with h1 | h1
    · exact (hmono h1).2.2.2 a ha v hv
    · exact ((hmono h1).2.2.2 a h.choose_spec.1 v h.choose_spec.2).symm
  have htle : ∀ n, t ≤ q n := fun n =>
    ⟨(hd n).le, htl n, subset_iUnion (fun k => (q k).supp) n, htc n⟩
  refine ⟨t, ⟨fun a ha => ?_, fun a ha => ?_⟩, rfl, ite_eq_left rfl, htle, rfl⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.1 ha
    exact ((hq n).1 a hn).trans_le (hc n)
  · obtain ⟨n, hn⟩ := mem_iUnion.1 ha
    rw [legalAt_iff]
    intro v hv u hu huv
    rcases lt_or_ge v d with hvd | hvd
    · obtain ⟨m, hm⟩ := hd' v hvd
      set k := max n m
      have hak : a ∈ (q k).supp := (hmono (le_max_left n m)).2.2.1 hn
      have hvk : v ≤ (q k).ht := hm.trans (hmono (le_max_right n m)).1
      rw [htl k v hvk] at hu
      have huk : u ≤ (q k).ht := ((q k).lad_lt v hu).le.trans hvk
      rw [htc k a hak u huk, htc k a hak v hvk] at huv
      rw [htc k a hak v hvk]
      exact (legalAt_iff.1 ((hq k).2 a hak) v hvk u hu huv).mono (Pre.res_mono (htle k) a)
    · exfalso
      have hvd' : v = d := le_antisymm hv hvd
      subst hvd'
      have : t.lad v = D := ite_eq_left rfl
      rw [this] at hu
      rcases hDS with h | h
      · rw [h] at hu; exact hu
      · rw [h n] at hn; exact hn

end fusion

end Erdos1176.Flat
