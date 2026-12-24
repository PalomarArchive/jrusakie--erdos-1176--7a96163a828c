module

public import Puente.Plano

@[expose] public section


/-!
# The filler lemma (L2) and the diagonal fusion lemma (L3), internally

Audit development (Claude Opus 5.6). It follows `Erdos1176/Proof/Fusion.lean` of the audited development.
-/

namespace Puente
open OAI.PartitionConsistency

section
variable {M : Type} [SetModel M] {W L γ : Type} [Cod M W] [Small M W] [LinearOrder W] [IWO M W] [Om1 M W]
  [Cod M L] [Small M L] [LinearOrder L] [IWO M L] [Cod M γ] {N : Names M W L}

/-! ## Filler -/

/-- An injective choice of new second coordinates that avoids the colours used below `e` on the ladders. -/
theorem exists_filler (q : Pre M W L) (e : W) {f : W → Col M} (hf : Df M f) :
    ∃ g : W → Om M, Df M g ∧ (∀ v, v ≤ q.ht → ∀ w, w ≤ q.ht → g v = g w → v = w) ∧
      ∀ v, e < v → ∀ u, q.lad v u → u ≤ e → (f u).2 ≠ g v := by
  -- an injection of the segment into the natural numbers
  obtain ⟨en, hen⟩ := Om1.seg (M := M) q.ht
  obtain ⟨c, hc, hc'⟩ := choice (M := M) (α := W) (β := Om M) (R := fun v n => v ≤ q.ht → en n = v) (by fun_prop)
    fun v => by
      by_cases hv : v ≤ q.ht
      · exact (hen v hv).imp fun n hn _ => hn
      · exact ⟨Om.zero, fun h => (hv h).elim⟩
  obtain ⟨⟨pa, hpa, hpa'⟩, _⟩ := Sq.om (M := M)
  obtain ⟨n, hn, hn'⟩ := choice (M := M) (α := W) (β := Om M)
    (R := fun v n => e < v → ∀ u, q.lad v u → u ≤ e → (f u).2 ≠ pa (c v, n)) (by simp only [ne_eq]; fun_prop) fun v => by
      by_cases hv : e < v
      · -- the numbers used are finitely many
        have h1 : Fnt M (fun n : Om M => ∃ u, (q.lad v u ∧ u ≤ e) ∧ (f u).2 = pa (c v, n)) := by
          have h2 := (q.lad_fin hv).image (f := fun u => (f u).2) (by fun_prop)
          obtain ⟨g, hg, hg'⟩ := choice (M := M) (α := Om M) (β := Om M)
            (R := fun m n => (∃ n, m = pa (c v, n)) → m = pa (c v, n)) (by fun_prop) fun m => by
              by_cases h : ∃ n, m = pa (c v, n)
              · exact h.imp fun n hn _ => hn
              · exact ⟨Om.zero, fun h' => (h h').elim⟩
          refine (h2.image hg).mono fun n ⟨u, hu, h⟩ => ⟨(f u).2, ⟨u, hu, rfl⟩, ?_⟩
          have := (hg' (f u).2 ⟨n, h⟩).symm.trans h
          exact (congrArg Prod.snd (hpa' this)).symm
        obtain ⟨n, hn⟩ := h1.exists_not (by fun_prop)
        exact ⟨n, fun _ u hu hue h => hn ⟨u, ⟨hu, hue⟩, h⟩⟩
      · exact ⟨Om.zero, fun h => (hv h).elim⟩
  refine ⟨fun v => pa (c v, n v), by fun_prop, fun v hv w hw h => ?_, fun v hv u hu hue => hn' v hv u hu hue⟩
  have h1 : c v = c w := congrArg Prod.fst (hpa' h)
  rw [← hc' v hv, h1, hc' w hw]

/-- `q` together with new coordinates `a ∈ S`: the colours `f a` up to the height `e`, and filler values with first
index `¬ (z a).1` above `e`. -/
theorem exists_ext (q : Pre M W L) {S : L → Prop} (hSd : Df M S) (hS : Ctb M S) (e : W) {f : L → W → Col M}
    (hf : Df M (fun z : L × W => f z.1 z.2)) {z : L → Col M} (hz : Df M z) (he : e ≤ q.ht) :
    ∃ t : Pre M W L, t.ht = q.ht ∧ t.lad = q.lad ∧ (∀ a, t.supp a ↔ q.supp a ∨ S a) ∧
      (∀ a, ¬ S a → ∀ v, t.col a v = q.col a v) ∧ (∀ a, S a → ∀ v, v ≤ e → t.col a v = f a v) ∧
      (∀ a, S a → ∀ v, e < v → v ≤ q.ht → t.col a v ≠ z a) ∧
      ∀ a, S a → ∀ v, e < v → v ≤ q.ht → ∀ u, q.lad v u → t.col a u ≠ t.col a v := by
  classical
  -- the fillers, all at once
  obtain ⟨g, hg, hg'⟩ := choice (M := M) (α := L) (β := Fn M W (Om M))
    (R := fun a g => (∀ v, v ≤ q.ht → ∀ w, w ≤ q.ht → g v = g w → v = w) ∧
      ∀ v, e < v → ∀ u, q.lad v u → u ≤ e → (f a u).2 ≠ g v) (by
        have : Df M (fun z : (((L × Fn M W (Om M)) × W) × W) => f z.1.1.1 z.2) :=
          hf.comp (f := fun z : (((L × Fn M W (Om M)) × W) × W) => (z.1.1.1, z.2)) (by fun_prop)
        simp only [ne_eq]; fun_prop) fun a => by
      obtain ⟨g, hg, h⟩ := exists_filler q e (hf.sec a)
      exact ⟨⟨g, hg⟩, h⟩
  let cl : L → W → Col M := fun a v => if q.ht < v then dflt else if S a then
    (if v ≤ e then f a v else (¬ (z a).1, g a v)) else q.col a v
  have hcl : Df M (fun z : L × W => cl z.1 z.2) := by simp only [cl]; fun_prop
  let t : Pre M W L := Pre.mk q.ht q.lad (fun a => q.supp a ∨ S a) cl (by fun_prop) (by fun_prop) hcl (fun _ _ => q.lad_lt)
    (fun _ _ => q.lad_fin) (fun _ => q.lad_out) (q.supp_ctbl.union hS) (fun a v h => by
      by_cases h1 : q.ht < v
      · simp only [cl, h1, ite_true]
      · have h2 := h.resolve_right h1
        push Not at h2
        simp only [cl, h1, h2.2, ite_false]
        exact q.col_out (Or.inl h2.1))
  have c1 : ∀ a, S a → ∀ v, v ≤ e → t.col a v = f a v := fun a ha v hv => by
    change cl a v = _
    simp only [cl, not_lt.2 (hv.trans he), ha, hv, ite_true, ite_false]
  have c2 : ∀ a, S a → ∀ v, e < v → v ≤ q.ht → t.col a v = (¬ (z a).1, g a v) := fun a ha v hv hv' => by
    change cl a v = _
    simp only [cl, not_lt.2 hv', ha, not_le.2 hv, ite_true, ite_false]
  refine ⟨t, rfl, rfl, fun _ => Iff.rfl, fun a ha v => ?_, c1, fun a ha v hv hv' h => ?_, fun a ha v hv hv' u hu h => ?_⟩
  · change cl a v = _
    by_cases h1 : q.ht < v
    · simp only [cl, h1, ite_true]; exact (q.col_out (Or.inr h1)).symm
    · simp only [cl, h1, ha, ite_false]
  · rw [c2 a ha v hv hv'] at h
    have h1 : (¬ (z a).1) = (z a).1 := congrArg Prod.fst h
    have h2 : ¬ (z a).1 := fun h => (h1.mpr h) h
    exact h2 (h1.mp h2)
  · have huv := q.lad_lt hu
    rw [c2 a ha v hv hv'] at h
    rcases le_or_gt u e with hue | hue
    · rw [c1 a ha u hue] at h
      exact (hg' a).2 v hv u hu hue (congrArg Prod.snd h)
    · rw [c2 a ha u hue (huv.le.trans hv')] at h
      exact huv.ne ((hg' a).1 u (huv.le.trans hv') v hv' (congrArg Prod.snd h))

/-- The restriction of an extension by coordinates that are not below `b`. -/
theorem ext_res {q t : Pre M W L} {S : L → Prop} {b : L} (hq : q.Below b) (hSb : ∀ a, S a → b ≤ a) (h1 : t.ht = q.ht)
    (h2 : t.lad = q.lad) (h3 : ∀ a, t.supp a ↔ q.supp a ∨ S a) (h4 : ∀ a, ¬ S a → ∀ v, t.col a v = q.col a v) :
    t.res b = q := by
  refine Pre.ext' h1 (fun v u => by rw [Pre.res_lad, h2]) (fun a => ?_) (fun a v => ?_)
  · rw [Pre.mem_supp_res, h3]
    exact ⟨fun ⟨h, hab⟩ => h.resolve_right fun h => absurd (hSb a h) (not_le.2 hab), fun h => ⟨Or.inl h, hq a h⟩⟩
  · by_cases hab : a < b
    · rw [Pre.res_col hab, h4 a fun ha => absurd (hSb a ha) (not_le.2 hab)]
    · rw [(t.res b).col_out (Or.inl fun h => hab h.2), q.col_out (Or.inl fun h => hab (hq a h))]

/-- L2, the filler lemma. If the new coordinates are legal up to the height `e`, then the extension is legal. -/
theorem ext_mem {q t : Pre M W L} {S : L → Prop} {b c : L} {e : W} (hq : Pos N b q) (hbc : b ≤ c)
    (hSb : ∀ a, S a → b ≤ a) (hSc : ∀ a, S a → a < c) (h1 : t.ht = q.ht) (h2 : t.lad = q.lad)
    (h3 : ∀ a, t.supp a ↔ q.supp a ∨ S a) (h4 : ∀ a, ¬ S a → ∀ v, t.col a v = q.col a v)
    (h5 : ∀ a, S a → ∀ v, e < v → v ≤ q.ht → ∀ u, q.lad v u → t.col a u ≠ t.col a v)
    (hf : ∀ a, S a → ∀ v, v ≤ e → ∀ u, q.lad v u → t.col a u = t.col a v →
      Frc (Pos N a) (fun r => N (a, r, u, v)) (t.res a) (t.col a v).1) : Pos N c t := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rcases (h3 a).1 ha with ha | ha
    · exact (hq.1 a ha).trans_le hbc
    · exact hSc a ha
  · by_cases haS : S a
    · rw [legal_iff]
      intro v hv u hu huv
      rw [h1] at hv; rw [h2] at hu
      rcases le_or_gt v e with hve | hve
      · exact hf a haS v hve u hu huv
      · exact (h5 a haS v hve hv u hu huv).elim
    · have haq := ((h3 a).1 ha).resolve_right haS
      refine (legal_congr h1 h2 (h4 a haS) ?_).2 (hq.2 a haq)
      calc t.res a = (t.res b).res a := (Pre.res_res _ (hq.1 a haq).le).symm
        _ = q.res a := by rw [ext_res hq.1 hSb h1 h2 h3 h4]

/-- Amalgamation: `p` can be extended along any `q ≤ p|b`, and the new values avoid `z`. -/
theorem exists_amalgam {p q : Pre M W L} {b c : L} (hbc : b ≤ c) (hp : Pos N c p) (hq : Pos N b q) (hqp : q ≤ p.res b)
    {z : L → Col M} (hz : Df M z) : ∃ t, Pos N c t ∧ t ≤ p ∧ t.res b = q ∧ t.ht = q.ht ∧
      ∀ a, p.supp a → b ≤ a → ∀ v, p.ht < v → v ≤ q.ht → t.col a v ≠ z a := by
  let S : L → Prop := fun a => p.supp a ∧ b ≤ a
  have hSb : ∀ a, S a → b ≤ a := fun a ha => ha.2
  obtain ⟨t, h1, h2, h3, h4, h5, h6, h7⟩ := exists_ext q (S := S) (by fun_prop) (p.supp_ctbl.mono fun _ => And.left) p.ht
    (f := p.col) (by fun_prop) hz hqp.1
  have hres := ext_res hq.1 hSb h1 h2 h3 h4
  have hle : t ≤ p := by
    refine ⟨h1 ▸ hqp.1, fun v hv u => by rw [h2]; exact hqp.2.1 v hv u, fun a ha => ?_, fun a ha v hv => ?_⟩
    · rcases lt_or_ge a b with hab | hab
      · exact (h3 a).2 (Or.inl (hqp.2.2.1 a ⟨ha, hab⟩))
      · exact (h3 a).2 (Or.inr ⟨ha, hab⟩)
    · by_cases haS : S a
      · exact h5 a haS v hv
      · have hab : a < b := not_le.1 fun h => haS ⟨ha, h⟩
        rw [h4 a haS, hqp.2.2.2 a ⟨ha, hab⟩ v hv, Pre.res_col hab]
  refine ⟨t, ?_, hle, hres, h1, fun a ha hab v hv hv' => h6 a ⟨ha, hab⟩ v hv hv'⟩
  refine ext_mem (e := p.ht) hq hbc hSb (fun a ha => hp.1 a ha.1) h1 h2 h3 h4 h7 fun a ha v hv u hu huv => ?_
  have hu' : p.lad v u := (hqp.2.1 v hv u).1 hu
  rw [h5 a ha v hv, h5 a ha u ((p.lad_lt hu').le.trans hv)] at huv
  rw [h5 a ha v hv]
  exact (legal_iff.1 (hp.2 a ha.1) v hv u hu' huv).mono (Pre.res_mono hle a)

/-! ## Fusion -/

theorem seq_res_le {b : Om M → L} {q : Om M → Pre M W L} (hqd : Df M q) (hq : ∀ n, (q n).Below (b n))
    (hle : ∀ n, (q (Om.succ n)).res (b n) ≤ q n) {n m : Om M} (h : n ≤ m) : q m ≤ q n :=
  Om.mono_of_succ (r := fun a b : Pre M W L => b ≤ a) hqd (by fun_prop) (fun _ => le_rfl) (fun h1 h2 => h2.trans h1)
    (fun n => (Pre.le_res_iff (hq n)).1 (hle n)) h

/-- L3, diagonal fusion. The case `D = ∅` is used for `σ`-closure and at limits, the case of empty supports at
step 0. -/
theorem exists_fusion {b : Om M → L} {q : Om M → Pre M W L} (hqd : Df M q) (hq : ∀ n, Pos N (b n) (q n))
    (hle : ∀ n, (q (Om.succ n)).res (b n) ≤ q n) {d : W} (hd : ∀ n, (q n).ht < d)
    (hd' : ∀ e, e < d → ∃ n, e ≤ (q n).ht) {D : W → Prop} (hDd : Df M D) (hD : ∀ u, D u → u < d)
    (hD' : ∀ e, e < d → Fnt M (fun u => D u ∧ u ≤ e)) (hDS : (∀ u, ¬ D u) ∨ ∀ n a, ¬ (q n).supp a)
    {c : L} (hc : ∀ n, b n ≤ c) :
    ∃ t, Pos N c t ∧ t.ht = d ∧ (∀ u, t.lad d u ↔ D u) ∧ (∀ n, t ≤ q n) ∧ ∀ a, t.supp a ↔ ∃ n, (q n).supp a := by
  classical
  have hmono : ∀ {n m : Om M}, n ≤ m → q m ≤ q n := seq_res_le hqd (fun n => (hq n).1) hle
  have hne : Nonempty W := ⟨d⟩
  have hlad : ∀ n v, v ≤ (q n).ht → ∀ u, (∃ k, (q k).lad v u) ↔ (q n).lad v u := by
    refine fun n v hv u => ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨n, h⟩⟩
    rcases le_total n k with h | h
    · exact ((hmono h).2.1 v hv u).1 hk
    · by_cases hvk : v ≤ (q k).ht
      · exact ((hmono h).2.1 v hvk u).2 hk
      · exact ((q k).lad_out (not_le.1 hvk) u hk).elim
  let ld : W → W → Prop := fun v u => (v = d ∧ D u) ∨ (¬ v = d ∧ ∃ n, (q n).lad v u)
  have hld : Df M (fun z : W × W => ld z.1 z.2) := by simp only [ld]; fun_prop
  have ld1 : ∀ n v, v ≤ (q n).ht → ∀ u, ld v u ↔ (q n).lad v u := fun n v hv u => by
    have : ¬ v = d := (hv.trans_lt (hd n)).ne
    simp only [ld, this, false_and, false_or, not_false_eq_true, true_and]; exact hlad n v hv u
  have ld2 : ∀ u, ld d u ↔ D u := fun u => by simp [ld]
  let sp : L → Prop := fun a => ∃ n, (q n).supp a
  have hsp : Df M sp := by simp only [sp]; fun_prop
  -- the colours
  obtain ⟨cl, hcl, hcl'⟩ := choice (M := M) (α := L × W) (β := Col M)
    (R := fun x y => (∀ n, (q n).supp x.1 → x.2 ≤ (q n).ht → y = (q n).col x.1 x.2) ∧
      ((¬ ∃ n, (q n).supp x.1 ∧ x.2 ≤ (q n).ht) → y = dflt)) (by fun_prop) (by
      rintro ⟨a, v⟩
      by_cases h : ∃ n, (q n).supp a ∧ v ≤ (q n).ht
      · obtain ⟨n, hn, hv⟩ := h
        refine ⟨(q n).col a v, fun m hm hv' => ?_, fun h => (h ⟨n, hn, hv⟩).elim⟩
        rcases le_total n m with h1 | h1
        · exact ((hmono h1).2.2.2 a hn v hv).symm
        · exact (hmono h1).2.2.2 a hm v hv'
      · exact ⟨dflt, fun n hn hv => (h ⟨n, hn, hv⟩).elim, fun _ => rfl⟩)
  let t : Pre M W L := Pre.mk d ld sp (fun a v => cl (a, v)) hld hsp (by fun_prop) (by
      rintro v u (⟨rfl, h⟩ | ⟨_, n, h⟩)
      · exact hD u h
      · exact (q n).lad_lt h) (by
      intro v e he
      by_cases hvd : v = d
      · subst hvd; exact (hD' e he).mono fun u hu => ⟨(ld2 u).1 hu.1, hu.2⟩
      · rcases lt_or_ge v d with hv | hv
        · obtain ⟨n, hn⟩ := hd' v hv
          exact ((q n).lad_fin he).mono fun u hu => ⟨(ld1 n v hn u).1 hu.1, hu.2⟩
        · refine (Fnt.empty (M := M) (α := W)).mono ?_
          rintro u ⟨⟨h, _⟩ | ⟨_, n, h⟩, _⟩
          · exact hvd h
          · exact (q n).lad_out ((hd n).trans_le hv) u h) (by
      rintro v hv u (⟨h, _⟩ | ⟨_, n, h⟩)
      · exact hv.ne' h
      · exact (q n).lad_out ((hd n).trans hv) u h)
    (Ctb.iUnion (s := fun n a => (q n).supp a) (by fun_prop) fun n => (q n).supp_ctbl) (by
      refine fun a v h => (hcl' (a, v)).2 ?_
      rintro ⟨n, hn, hv⟩
      rcases h with h | h
      · exact h ⟨n, hn⟩
      · exact absurd (hv.trans_lt (hd n)) (not_lt.2 h.le))
  have htc : ∀ n a, (q n).supp a → ∀ v, v ≤ (q n).ht → t.col a v = (q n).col a v := fun n a ha v hv =>
    (hcl' (a, v)).1 n ha hv
  have htle : ∀ n, t ≤ q n := fun n => ⟨(hd n).le, ld1 n, fun a ha => ⟨n, ha⟩, htc n⟩
  refine ⟨t, ⟨fun a ⟨n, hn⟩ => ((hq n).1 a hn).trans_le (hc n), fun a ⟨n, hn⟩ => ?_⟩, rfl, ld2, htle, fun _ => Iff.rfl⟩
  rw [legal_iff]
  intro v hv u hu huv
  rcases lt_or_ge v d with hvd | hvd
  · obtain ⟨m, hm⟩ := hd' v hvd
    have hak : (q (max n m)).supp a := (hmono (le_max_left n m)).2.2.1 a hn
    have hvk : v ≤ (q (max n m)).ht := hm.trans (hmono (le_max_right n m)).1
    have hu' := (ld1 _ v hvk u).1 hu
    have huk : u ≤ (q (max n m)).ht := ((q _).lad_lt hu').le.trans hvk
    rw [htc _ a hak u huk, htc _ a hak v hvk] at huv
    rw [htc _ a hak v hvk]
    exact (legal_iff.1 ((hq _).2 a hak) v hvk u hu' huv).mono (Pre.res_mono (htle _) a)
  · exfalso
    have hvd' : v = d := le_antisymm hv hvd
    subst hvd'
    have hu := (ld2 u).1 hu
    rcases hDS with h | h
    · exact h u hu
    · exact h n a hn

end
end Puente
