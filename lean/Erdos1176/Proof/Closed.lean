module

public import Erdos1176.Proof.Steps

@[expose] public section


/-!
# Closed families and monochromatic edges
-/

open Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos1176.Flat

universe u v
variable {W : Type u} {K : Type v} [LinearOrder W] [LinearOrder K] [OmegaOne W] [WellFoundedLT K]
  [SuccOrder K] [NoMaxOrder K]

def Ctor.idx : Ctor → ℕ
  | sub => 0 | dec => 1 | both => 2 | above => 3 | amalg => 4 | addc => 5 | restr => 6 | high => 7 | hit => 8
  | closed => 9 | pick => 10 | lim => 11 | limpick => 12

instance : Countable Ctor := ⟨⟨Ctor.idx, by intro a b h; cases a <;> cases b <;> simp_all [Ctor.idx]⟩⟩

theorem countable_finset_subset {V : Set W} (h : V.Countable) : {F : Finset W | ↑F ⊆ V}.Countable := by
  have h2 := Set.countable_ofPred_finite_subset h
  refine (h2.preimage (f := fun F : Finset W => (F : Set W)) Finset.coe_injective).mono ?_
  intro F hF
  exact ⟨F.finite_toSet, hF⟩

/-- A stage of the closing-off construction. -/
structure Stg (W : Type u) (K : Type v) [LinearOrder W] where
  C : Set (Pre W K)
  O : Set K
  R : Set (Rel W K)
  V : Set W

theorem exists_gt' (v : W) : ∃ w, v < w := by
  obtain ⟨w, hw⟩ := exists_gt_of_countable (countable_singleton v)
  exact ⟨w, hw v rfl⟩

noncomputable def gt' (v : W) : W := (exists_gt' v).choose

open Classical in
/-- A witness for `A · v`. -/
noncomputable def witF (p : Pre W K) (A : Rel W K) (v : W) : Pre W K := if h : ∃ r, A r v then h.choose else p

open Classical in
/-- A point above `e` where `A` has a witness. -/
noncomputable def reflF (A : Rel W K) (e : W) : W := if h : ∃ u, e < u ∧ ∃ r, A r u then h.choose else e

abbrev Par (W : Type u) (K : Type v) [LinearOrder W] :=
  Ctor × Rel W K × Rel W K × Pre W K × Pre W K × WithTop K × WithTop K × K × (Bool × ℕ) × Finset W × W

def lev' (O : Set K) : Set (WithTop K) := insert ⊤ ((↑) '' O)

noncomputable def Stg.next (N : Names W K) (p : Pre W K) (S : Stg W K) : Stg W K where
  C := S.C ∪ image2 (witF p) S.R S.V
  O := S.O ∪ ((⋃ c ∈ S.C, c.supp) ∪ (Order.succ '' S.O ∪ Order.succ ⁻¹' S.O))
  R := S.R ∪ (fun t : Par W K => Ctor.rel N t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.1
      t.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.2 t.1) ''
    (univ ×ˢ S.R ×ˢ S.R ×ˢ S.C ×ˢ S.C ×ˢ lev' S.O ×ˢ lev' S.O ×ˢ S.O ×ˢ univ ×ˢ {F : Finset W | ↑F ⊆ S.V} ×ˢ S.V)
  V := S.V ∪ ((⋃ v ∈ S.V, Iic v) ∪ (gt' '' S.V ∪ (Pre.ht '' S.C ∪ image2 reflF S.R S.V)))

structure Stg.Ctbl (S : Stg W K) : Prop where
  C : S.C.Countable
  O : S.O.Countable
  R : S.R.Countable
  V : S.V.Countable

theorem Stg.Ctbl.next {S : Stg W K} (h : S.Ctbl) (N : Names W K) (p : Pre W K) : (S.next N p).Ctbl where
  C := h.C.union (h.R.image2 h.V _)
  O := h.O.union ((h.C.biUnion fun c _ => c.supp_ctbl).union ((h.O.image _).union (h.O.preimage Order.succ_injective)))
  R := by
    have hl : (lev' S.O).Countable := (h.O.image _).insert _
    exact h.R.union (((countable_univ).prod (h.R.prod (h.R.prod (h.C.prod (h.C.prod (hl.prod (hl.prod (h.O.prod
      ((countable_univ).prod ((countable_finset_subset h.V).prod h.V)))))))))).image _)
  V := h.V.union ((h.V.biUnion fun v _ => OmegaOne.countable_Iic v).union ((h.V.image _).union
    ((h.C.image _).union (h.R.image2 h.V _))))

/-- Closed families exist. -/
theorem exists_closed' [Nonempty K] (N : Names W K) (p : Pre W K) (A : ℕ → Rel W K) :
    ∃ M : Fam W K, M.Closed N ∧ p ∈ M.cond ∧ ∀ n, A n ∈ M.rel := by
  classical
  let S₀ : Stg W K := ⟨{p}, p.supp ∪ {a | ∀ b, a ≤ b}, range A, {p.ht}⟩
  have hS₀ : S₀.Ctbl := ⟨countable_singleton _, p.supp_ctbl.union
    (Set.Subsingleton.countable fun a ha b hb => le_antisymm (ha b) (hb a)), countable_range A, countable_singleton _⟩
  let S : ℕ → Stg W K := fun n => Nat.rec S₀ (fun _ S => S.next N p) n
  have hS : ∀ n, S (n + 1) = (S n).next N p := fun n => rfl
  have hct : ∀ n, (S n).Ctbl := by
    intro n
    induction n with
    | zero => exact hS₀
    | succ n ih => rw [hS]; exact ih.next N p
  have mC : ∀ {n k : ℕ}, n ≤ k → (S n).C ⊆ (S k).C := fun h =>
    monotone_nat_of_le_succ (f := fun n => (S n).C) (fun n => by rw [hS]; exact subset_union_left) h
  have mO : ∀ {n k : ℕ}, n ≤ k → (S n).O ⊆ (S k).O := fun h =>
    monotone_nat_of_le_succ (f := fun n => (S n).O) (fun n => by rw [hS]; exact subset_union_left) h
  have mR : ∀ {n k : ℕ}, n ≤ k → (S n).R ⊆ (S k).R := fun h =>
    monotone_nat_of_le_succ (f := fun n => (S n).R) (fun n => by rw [hS]; exact subset_union_left) h
  have mV : ∀ {n k : ℕ}, n ≤ k → (S n).V ⊆ (S k).V := fun h =>
    monotone_nat_of_le_succ (f := fun n => (S n).V) (fun n => by rw [hS]; exact subset_union_left) h
  -- the trace on `W`
  let V : Set W := ⋃ n, (S n).V
  have hVc : V.Countable := countable_iUnion fun n => (hct n).V
  have hVd : ∀ x ∈ V, ∀ w ≤ x, w ∈ V := by
    intro x hx w hw
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨n + 1, ?_⟩
    rw [hS]; exact Or.inr (Or.inl (mem_biUnion hn hw))
  have hne : (Vᶜ).Nonempty := by
    obtain ⟨v, hv⟩ := exists_gt_of_countable hVc
    exact ⟨v, fun h => lt_irrefl v (hv v h)⟩
  let d := wellFounded_lt.min Vᶜ hne
  have hd : ∀ x, x ∈ V ↔ x < d := by
    intro x
    constructor
    · intro hx
      by_contra h
      exact wellFounded_lt.min_mem Vᶜ hne (hVd x hx d (not_lt.1 h))
    · intro hx
      by_contra h
      exact wellFounded_lt.not_lt_min Vᶜ h hx
  have hgt : ∀ x ∈ V, ∃ w ∈ V, x < w := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    refine ⟨gt' x, mem_iUnion.2 ⟨n + 1, ?_⟩, (exists_gt' x).choose_spec⟩
    rw [hS]; exact Or.inr (Or.inr (Or.inl (mem_image_of_mem _ hn)))
  have hwit : ∀ B ∈ ⋃ n, (S n).R, ∀ v ∈ V, (∃ r, B r v) → ∃ r ∈ ⋃ n, (S n).C, B r v := by
    intro B hB v hv h
    obtain ⟨n, hn⟩ := mem_iUnion.1 hB
    obtain ⟨k, hk⟩ := mem_iUnion.1 hv
    refine ⟨witF p B v, mem_iUnion.2 ⟨n + k + 1, ?_⟩, ?_⟩
    · rw [hS]; exact Or.inr (mem_image2_of_mem (mR (by omega) hn) (mV (by omega) hk))
    · simp only [witF, dite_eq_left h]; exact h.choose_spec
  obtain ⟨e, he⟩ := hVc.exists_eq_range ⟨p.ht, mem_iUnion.2 ⟨0, rfl⟩⟩
  refine ⟨⟨⋃ n, (S n).C, ⋃ n, (S n).O, ⋃ n, (S n).R, d⟩, ?_, mem_iUnion.2 ⟨0, rfl⟩, fun n => mem_iUnion.2 ⟨0, mem_range_self n⟩⟩
  constructor
  · exact countable_iUnion fun n => (hct n).R
  · exact ⟨A 0, mem_iUnion.2 ⟨0, mem_range_self 0⟩⟩
  · let o := wellFounded_lt.min (univ : Set K) univ_nonempty
    exact ⟨o, mem_iUnion.2 ⟨0, Or.inr fun b => not_lt.1 (wellFounded_lt.not_lt_min _ (mem_univ b))⟩⟩
  · exact countable_iUnion fun n => (hct n).O
  · exact countable_iUnion fun n => (hct n).C
  · refine ⟨e, fun n => (hd _).1 (he ▸ mem_range_self n), fun x hx => ?_⟩
    obtain ⟨w, hw, hxw⟩ := hgt x ((hd x).2 hx)
    rw [he] at hw
    obtain ⟨n, rfl⟩ := hw
    exact ⟨n, hxw⟩
  · intro c hc
    obtain ⟨n, hn⟩ := mem_iUnion.1 hc
    refine (hd _).1 (mem_iUnion.2 ⟨n + 1, ?_⟩)
    rw [hS]; exact Or.inr (Or.inr (Or.inr (Or.inl (mem_image_of_mem _ hn))))
  · intro c hc a ha
    obtain ⟨n, hn⟩ := mem_iUnion.1 hc
    refine mem_iUnion.2 ⟨n + 1, ?_⟩
    rw [hS]; exact Or.inr (Or.inl (mem_biUnion hn ha))
  · intro a ha
    obtain ⟨n, hn⟩ := mem_iUnion.1 ha
    refine mem_iUnion.2 ⟨n + 1, ?_⟩
    rw [hS]; exact Or.inr (Or.inr (Or.inl (mem_image_of_mem _ hn)))
  · intro a ha
    obtain ⟨n, hn⟩ := mem_iUnion.1 ha
    refine mem_iUnion.2 ⟨n + 1, ?_⟩
    rw [hS]; exact Or.inr (Or.inr (Or.inr hn))
  · exact fun a ha => mem_iUnion.2 ⟨0, Or.inr ha⟩
  · exact fun B hB v hv h => hwit B hB v ((hd v).2 hv) h
  · intro B hB hBd x hx
    have h : ∃ u, x < u ∧ ∃ r, B r u := ⟨d, hx, hBd⟩
    have h1 : x < reflF B x ∧ ∃ r, B r (reflF B x) := by
      simp only [reflF, dite_eq_left h]; exact h.choose_spec
    have h2 : reflF B x ∈ V := by
      obtain ⟨n, hn⟩ := mem_iUnion.1 hB
      obtain ⟨k, hk⟩ := mem_iUnion.1 ((hd x).2 hx)
      refine mem_iUnion.2 ⟨n + k + 1, ?_⟩
      rw [hS]
      exact Or.inr (Or.inr (Or.inr (Or.inr (mem_image2_of_mem (mR (by omega) hn) (mV (by omega) hk)))))
    exact ⟨_, h1.1, (hd _).1 h2, hwit B hB _ h2 h1.2⟩
  · intro k B hB B' hB' c hc s hs b hb b' hb' a ha z F hF x hx
    have hlev : ∀ b ∈ Fam.lev ⟨⋃ n, (S n).C, ⋃ n, (S n).O, ⋃ n, (S n).R, d⟩, ∃ n, b ∈ lev' (S n).O := by
      rintro b (rfl | ⟨a', ha', rfl⟩)
      · exact ⟨0, Or.inl rfl⟩
      · obtain ⟨n, hn⟩ := mem_iUnion.1 ha'
        exact ⟨n, Or.inr ⟨a', hn, rfl⟩⟩
    have mL : ∀ {n k : ℕ}, n ≤ k → lev' (S n).O ⊆ lev' (S k).O := fun h => insert_subset_insert (image_mono (mO h))
    obtain ⟨n1, h1⟩ := mem_iUnion.1 hB
    obtain ⟨n2, h2⟩ := mem_iUnion.1 hB'
    obtain ⟨n3, h3⟩ := mem_iUnion.1 hc
    obtain ⟨n4, h4⟩ := mem_iUnion.1 hs
    obtain ⟨n5, h5⟩ := hlev b hb
    obtain ⟨n6, h6⟩ := hlev b' hb'
    obtain ⟨n7, h7⟩ := mem_iUnion.1 ha
    obtain ⟨n8, h8⟩ := mem_iUnion.1 ((hd x).2 hx)
    obtain ⟨n9, h9⟩ : ∃ n, ↑F ⊆ (S n).V := by
      have : ∀ w : W, ∃ n, w < d → w ∈ (S n).V := fun w => by
        by_cases hw : w < d
        · obtain ⟨n, hn⟩ := mem_iUnion.1 ((hd w).2 hw)
          exact ⟨n, fun _ => hn⟩
        · exact ⟨0, fun h => absurd h hw⟩
      choose i hi using this
      exact ⟨F.sup i, fun w hw => mV (Finset.le_sup hw) (hi w (hF hw))⟩
    refine mem_iUnion.2 ⟨n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + 1, ?_⟩
    rw [hS]
    refine Or.inr ⟨(k, B, B', c, s, b, b', a, z, F, x), ?_, rfl⟩
    exact ⟨trivial, mR (by omega) h1, mR (by omega) h2, mC (by omega) h3, mC (by omega) h4, mL (by omega) h5, mL (by omega) h6,
      mO (by omega) h7, trivial, h9.trans (mV (by omega)), mV (by omega) h8⟩

/-- **Fact 1**, complete. Let `F r v n` be read "`r` decides that `f v = n`", with `F` total on a dense set. Below every
condition there is one that has an edge `uv` and decides `f u = f v`. -/
theorem exists_monochromatic_edge' [Nonempty K] (N : Names W K) (F : Pre W K → W → ℕ → Prop)
    (hmono : ∀ {p q v n}, q ≤ p → F p v n → F q v n)
    {p : Pre W K} (hp : p ∈ Pos N ⊤) (hF : ∀ q ∈ Pos N ⊤, q ≤ p → ∀ v, ∃ r ∈ Pos N ⊤, r ≤ q ∧ ∃ n, F r v n) :
    ∃ q ∈ Pos N ⊤, q ≤ p ∧ ∃ v ≤ q.ht, ∃ u ∈ q.lad v, ∃ n, F q u n ∧ F q v n := by
  obtain ⟨M, hM, hpM, hA⟩ := exists_closed' N p fun n r v => F r v n
  let o := wellFounded_lt.min (univ : Set K) univ_nonempty
  obtain ⟨q, hq, hqp⟩ := good_top' hM (o := o) (fun b => not_lt.1 (wellFounded_lt.not_lt_min _ (mem_univ b))) hpM hp
  obtain ⟨r, hr, hrq, n, hn⟩ := hF q hq.1 hqp M.d
  obtain ⟨u, hu, s, -, -, hqs, hsu⟩ := hq.2.2 _ (hA n) ⟨r, hr, hrq, hn⟩
  refine ⟨r, hr, hrq.trans hqp, M.d, hq.2.1.trans hrq.1, u, ?_, n, hmono (hrq.trans hqs) hsu, hn⟩
  rwa [hrq.2.1 M.d hq.2.1]

#print axioms exists_monochromatic_edge'

end Erdos1176.Flat
