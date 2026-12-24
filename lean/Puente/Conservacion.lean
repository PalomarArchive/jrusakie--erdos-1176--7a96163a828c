module

public import Puente.Suelo

@[expose] public section


/-!
# The generalized continuum hypothesis is preserved

Audit development (Claude Opus 5.6). `Gch M` is GCH for the small types of a model. `Tame M P` lists what is
used of the forcing notion: conditions with the same key, a set of natural numbers, are compatible; there are at most
`2 ^ 2 ^ ω` conditions; countably many decisions can be made at once. No cardinal is shown to be preserved: every set
of the extension is compared with the well-orders of the model.
-/

namespace Puente
open OAI.PartitionConsistency OAI.PartitionConsistency.ForcingQuotient

/-- The generalized continuum hypothesis of the model, for its small types. -/
def Gch (M : Type) [SetModel M] : Prop :=
  ∀ (α β : Type) [Cod M α] [Small M α] [Cod M β] [Small M β], Emb M (Om M) α → Emb M α β →
    Emb M β (Fn M α Prop) → Emb M β α ∨ Emb M (Fn M α Prop) β

/-- The sets of natural numbers of the model. -/
abbrev Re (M : Type) [SetModel M] : Type := Fn M (Om M) Prop

/-- What is needed of a forcing notion for the preservation of GCH. -/
structure Tame (M P : Type) [SetModel M] [Cod M P] [Small M P] [Preorder P] : Prop where
  linked : ∃ ky : P → Re M, Df M ky ∧ ∀ p q, ky p = ky q → ∃ r, r ≤ p ∧ r ≤ q
  emb : Emb M P (Fn M (Re M) Prop)
  dist : ∀ S : Fn M (Om M × P) Prop, (∀ {n p q}, q ≤ p → S (n, p) → S (n, q)) →
    ∀ p, ∃ q, q ≤ p ∧ ∀ n, S (n, q) ∨ ∀ r, r ≤ q → ¬ S (n, r)

attribute [instance] Hart.cT Hart.sT Hart.lT Hart.iT

section
variable {M : Type} [SetModel M] {X β γ : Type} [Cod M X] [Small M X] [Cod M β] [Cod M γ]

theorem Df.of_empty (h : β → False) (f : β → γ) : Df M f :=
  DefT.congr (R := fun _ => False) DefT.false fun _ => ⟨fun ⟨a, _⟩ => (h a).elim, False.elim⟩

theorem Emb.of_empty (h : β → False) : Emb M β γ :=
  ⟨fun b => (h b).elim, Df.of_empty h _, fun b => (h b).elim⟩

/-! ## The next cardinal -/

namespace Hart

theorem not_le (H : Hart M X) : ¬ Emb M H.T X := fun h => by
  have := H.ne
  obtain ⟨g, hg, hg'⟩ := h.surj
  obtain ⟨b, hb⟩ := H.bdd g hg
  obtain ⟨x, rfl⟩ := hg' b
  exact lt_irrefl _ (hb x)

theorem le (x₀ : X) (H : Hart M X) : Emb M X H.T := by
  rcases cmp (IWO.wo (M := M) (α := H.T)) x₀ with h | ⟨_, g, hg, hg', _⟩
  · exact (H.not_le h).elim
  · exact ⟨g, hg, hg'⟩

/-- Under GCH the power set of an infinite type is not greater than the next cardinal. -/
theorem pow_le (h : Gch M) (hX : Emb M (Om M) X) (H : Hart M X) : Emb M (Fn M X Prop) H.T :=
  (h X H.T hX (H.le (hX.choose Om.zero)) H.emb).resolve_left H.not_le

/-- What injects into a proper initial segment injects into `X`. -/
theorem of_seg [Small M β] (H : Hart M X) {a : H.T} {g : β → H.T} (hg : Df M g) (hi : Function.Injective g)
    (ha : ∀ b, g b ≤ a) : Emb M β X := by
  obtain ⟨e, he⟩ := H.cov a
  obtain ⟨s, hs, hs'⟩ := choice (M := M) (α := β) (β := X) (R := fun b x => e x = g b) (by fun_prop) fun b => he _ (ha b)
  exact ⟨s, hs, fun b b' h => hi (by rw [← hs' b, h, hs' b'])⟩

end Hart

end

section
variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
  {G : GenericFilter P} [hG : Fact (Gen M G)] {X Δ : Type} [Cod M X] [Small M X] [Cod M Δ] [Small M Δ]

/-- In the extension, a small type injects into the ground model type `X`, or is at least as large as the next cardinal of
the ground model. -/
theorem Hart.cmp_ck (H : Hart M X) {β : Type} [Cod (Ext M G) β] [Small (Ext M G) β] :
    Emb (Ext M G) β (Ck M G X) ∨ Emb (Ext M G) (Ck M G H.T) β := by
  by_cases hne : Nonempty β
  · rcases cmp ((IWO.wo (M := M) (α := H.T)).lift (G := G)) hne.some with h | ⟨a, g, hg, hg', ha⟩
    · exact Or.inr h
    · obtain ⟨e, he⟩ := H.cov (dn a)
      have h1 : Df (Ext M G) (fun z : β × Ck M G X => (up (e (dn z.2)) : Ck M G H.T)) :=
        (Df.lift (G := G) e.df).comp (f := fun z : β × Ck M G X => z.2) (by fun_prop)
      obtain ⟨s, hs, hs'⟩ := choice (M := Ext M G) (α := β) (β := Ck M G X)
        (R := fun b x => (up (e (dn x)) : Ck M G H.T) = g b) (h1.eq (by fun_prop)) fun b => by
          obtain ⟨x, hx⟩ := he (dn (g b)) (le_of_lt (ha b))
          exact ⟨up x, Ck.ext hx⟩
      exact Or.inl ⟨s, hs, fun b b' h => hg' (by rw [← hs' b, h, hs' b'])⟩
  · exact Or.inl (Emb.of_empty fun b => hne ⟨b⟩)

/-! ## The subsets of the ground model types -/

/-- The sets of the extension are given by tables. -/
theorem pow_big (hT : Tame M P) :
    Emb (Ext M G) (Fn (Ext M G) (Ck M G Δ) Prop) (Ck M G (Fn M (Re M × Δ) (Prop × P))) := by
  obtain ⟨ky, hky, hky'⟩ := hT.linked
  let s : Ck M G (Fn M (Re M × Δ) (Prop × P)) → Ck M G Δ → Prop := fun D d =>
    ∃ p, Gm G p ∧ ∃ k, dn D (k, dn d) = (True, p)
  have h0 : Df (Ext M G) (fun z : Ck M G (Fn M (Re M × Δ) (Prop × P)) × Ck M G Δ => s z.1 z.2) :=
    Df.gen₂ (S := fun (D : Fn M (Re M × Δ) (Prop × P)) d p => ∃ k, D (k, d) = (True, p)) (by fun_prop)
  let σ : Ck M G (Fn M (Re M × Δ) (Prop × P)) → Fn (Ext M G) (Ck M G Δ) Prop := fun D => ⟨s D, Df.sec h0 D⟩
  have hσ : Df (Ext M G) σ := Df.lam h0 _
  refine Emb.of_surj (g := σ) hσ fun X => ?_
  obtain ⟨S, hS, hX⟩ := exists_name X.df
  obtain ⟨p₀, _⟩ := Gm.ne G
  -- the table of the witnesses
  obtain ⟨D, hD, hD'⟩ := choice (M := M) (α := Re M × Δ) (β := Prop × P)
    (R := fun i y => (y.1 → ky y.2 = i.1 ∧ S (i.2, y.2)) ∧ ((∃ p, ky p = i.1 ∧ S (i.2, p)) → y.1)) (by fun_prop) (fun i => by
      by_cases h : ∃ p, ky p = i.1 ∧ S (i.2, p)
      · obtain ⟨p, hp⟩ := h
        exact ⟨(True, p), fun _ => hp, fun _ => trivial⟩
      · exact ⟨(False, p₀), fun h => h.elim, fun h' => (h h').elim⟩)
  refine ⟨up ⟨D, hD⟩, Fn.ext' fun d => propext ?_⟩
  change (∃ p, Gm G p ∧ ∃ k, D (k, dn d) = (True, p)) ↔ X (up (dn d))
  rw [hX]
  constructor
  · rintro ⟨p, hp, k, h⟩
    have h1 := (hD' (k, dn d)).1 (by rw [h]; trivial)
    rw [h] at h1
    exact ⟨p, hp, h1.2⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨r, hr, _, k, q, h1, h2⟩ := hG.out.below hp (D := fun r => ∃ k q, D (k, dn d) = (True, q) ∧ r ≤ q) (by fun_prop)
      fun q hq => by
        have h1 := (hD' (ky q, dn d)).2 ⟨q, rfl, hS hq h⟩
        obtain ⟨r, h2, h3⟩ := hky' q _ ((hD' (ky q, dn d)).1 h1).1.symm
        exact ⟨r, h2, ky q, _, Prod.ext (propext ⟨fun _ => trivial, fun _ => h1⟩) rfl, h3⟩
    exact ⟨q, hr.up h2, k, h1⟩

/-- There are not more tables than subsets. -/
theorem table_le (hT : Tame M P) (h : Emb M (Re M) Δ) : Emb M (Fn M (Re M × Δ) (Prop × P)) (Fn M Δ Prop) := by
  have hS : Sq M Δ := Sq.of_inf ((Emb.sng (M := M) (α := Om M)).trans h)
  exact Emb.fn hS (hS.le_prod h (Emb.refl _)) (hS.pow.le_prod hS.pow.prop_le (hT.emb.trans h.pow))

/-- No new subsets of the countable types. -/
theorem pow_small (hT : Tame M P) (h : Emb M Δ (Om M)) :
    Emb (Ext M G) (Fn (Ext M G) (Ck M G Δ) Prop) (Ck M G (Fn M Δ Prop)) := by
  obtain ⟨f, hf, hf'⟩ := h
  let s : Ck M G (Fn M Δ Prop) → Ck M G Δ → Prop := fun Y d => dn Y (dn d)
  have h0 : Df (Ext M G) (fun z : Ck M G (Fn M Δ Prop) × Ck M G Δ => s z.1 z.2) :=
    Df.rel₂ (S := fun (Y : Fn M Δ Prop) d => Y d) (by fun_prop)
  let σ : Ck M G (Fn M Δ Prop) → Fn (Ext M G) (Ck M G Δ) Prop := fun Y => ⟨s Y, Df.sec h0 Y⟩
  have hσ : Df (Ext M G) σ := Df.lam h0 _
  refine Emb.of_surj (g := σ) hσ fun X => ?_
  obtain ⟨S, hS, hX⟩ := exists_name X.df
  obtain ⟨q, hq, h1⟩ := hG.out.meet
    (fun q => ∀ n, (∃ d, f d = n ∧ S (d, q)) ∨ ∀ r, r ≤ q → ¬ ∃ d, f d = n ∧ S (d, r)) (by fun_prop)
    (hT.dist ⟨fun z => ∃ d, f d = z.1 ∧ S (d, z.2), by fun_prop⟩
      (by rintro n p q hq ⟨d, hd, h⟩; exact ⟨d, hd, hS hq h⟩))
  refine ⟨up ⟨fun d => S (d, q), by fun_prop⟩, Fn.ext' fun d => propext ?_⟩
  change S (dn d, q) ↔ X (up (dn d))
  rw [hX]
  refine ⟨fun h => ⟨q, hq, h⟩, ?_⟩
  rintro ⟨p, hp, h⟩
  rcases h1 (f (dn d)) with ⟨d', h2, h3⟩ | h2
  · rwa [hf' h2] at h3
  · obtain ⟨r, _, h3, h4⟩ := hq.dir hp
    exact (h2 r h3 ⟨_, rfl, hS h4 h⟩).elim

/-- **GCH for the ground model types**, in the extension. -/
theorem gch_ck (hM : Gch M) (hT : Tame M P) (hΔ : Emb M (Om M) Δ) {β : Type} [Cod (Ext M G) β] [Small (Ext M G) β] :
    Emb (Ext M G) β (Ck M G Δ) ∨ Emb (Ext M G) (Fn (Ext M G) (Ck M G Δ) Prop) β := by
  obtain ⟨W⟩ := exists_hart (Sq.om (M := M))
  have hW : Emb M (Re M) W.T := W.pow_le hM (Emb.refl _)
  rcases cmp (IWO.wo (M := M) (α := W.T)) (hΔ.choose Om.zero) with h | ⟨a, g, hg, hg', ha⟩
  · -- an uncountable type
    obtain ⟨H⟩ := exists_hart (Sq.of_inf hΔ)
    refine (H.cmp_ck (G := G) (β := β)).imp_right fun h1 => ?_
    exact (pow_big hT).trans ((((table_le hT (hW.trans h)).trans (H.pow_le hM hΔ)).lift).trans h1)
  · -- a countable type
    have h1 : Emb M Δ (Om M) := W.of_seg hg hg' fun b => (ha b).le
    rcases W.cmp_ck (G := G) (β := β) with h2 | h2
    · exact Or.inl (h2.trans hΔ.lift)
    · exact Or.inr ((pow_small hT h1).trans (((h1.pow.trans hW).lift).trans h2))

/-- Every infinite set of the extension has the size of a ground model type. -/
theorem exists_ground (x : Ext M G) (hx : Emb (Ext M G) (Om (Ext M G)) (El x)) :
    ∃ (Δ : Type) (_ : Cod M Δ) (_ : Small M Δ), Emb M (Om M) Δ ∧ Emb (Ext M G) (El x) (Ck M G Δ) ∧
      Emb (Ext M G) (Ck M G Δ) (El x) := by
  obtain ⟨D, hD⟩ := exists_cover x
  have hx' := hx
  obtain ⟨o, _, _⟩ := hx
  obtain ⟨lt, hlt⟩ := exists_WO (M := M) (α := El D)
  -- a type of the model with the same size
  obtain ⟨Δ, _, _, h1, h2⟩ : ∃ (Δ : Type) (_ : Cod M Δ) (_ : Small M Δ), Emb (Ext M G) (El x) (Ck M G Δ) ∧
      Emb (Ext M G) (Ck M G Δ) (El x) := by
    have hl := hlt.lift (G := G)
    let lt' : Fn (Ext M G) (Ck M G (El D) × Ck M G (El D)) Prop := ⟨_, hl.df⟩
    let q : Ck M G (El D) → Prop := fun d => ∃ f : Fn (Ext M G) (El x) (Ck M G (El D)), (∀ v w, f v = f w → v = w) ∧
      ∀ v, lt' (f v, d)
    have hq : Df (Ext M G) q := by simp only [q]; fun_prop
    by_cases hc : ∃ d, q d
    · obtain ⟨d, ⟨f, hf, hfd⟩, hd⟩ := hl.min hq hc
      have hs : Df M (fun c : El D => lt c (dn d)) := hlt.df' (by fun_prop) (by fun_prop)
      have : Fact (Df M (fun c : El D => lt c (dn d))) := ⟨hs⟩
      have hv : Df (Ext M G) (fun c : Ck M G {c : El D // lt c (dn d)} => (up (dn c).1 : Ck M G (El D))) :=
        Df.lift (f := fun c : {c : El D // lt c (dn d)} => c.1) (by fun_prop)
      refine ⟨{c : El D // lt c (dn d)}, inferInstance, inferInstance, ?_, ?_⟩
      · refine ⟨fun v => up ⟨dn (f v), hfd v⟩, Df.of_unique (p := fun v c => (up (dn c).1 : Ck M G (El D)) = f v)
          ((hv.comp (f := fun z : El x × Ck M G {c : El D // lt c (dn d)} => z.2) (by fun_prop)).eq (by fun_prop))
          fun v c => ⟨fun h => Ck.ext (Subtype.ext (congrArg dn h)), fun h => by rw [h]⟩, fun v w h => hf v w ?_⟩
        exact Ck.ext (congrArg (fun c : Ck M G {c : El D // lt c (dn d)} => (dn c).1) h)
      · rcases cmp ((hlt.sub (p := fun c : El D => lt c (dn d))).lift (G := G)) (o Om.zero) with h | ⟨a, g, hg, hg', ha⟩
        · exact h
        · refine (hd (up (dn a).1) ⟨⟨fun v => up (dn (g v)).1, hv.comp hg⟩, fun v w h => ?_, ha⟩ (dn a).2).elim
          exact hg' (Ck.ext (Subtype.ext (congrArg dn h)))
    · refine ⟨El D, inferInstance, inferInstance, hD, ?_⟩
      rcases cmp hl (o Om.zero) with h | ⟨a, g, hg, hg', ha⟩
      · exact h
      · exact (hc ⟨a, ⟨g, hg⟩, fun v w h => hg' h, ha⟩).elim
  have h3 : Nonempty Δ := by
    obtain ⟨f, _, _⟩ := h1
    exact ⟨dn (f (o Om.zero))⟩
  refine ⟨Δ × Om M, inferInstance, inferInstance, ⟨fun n => (h3.some, n), by fun_prop, fun n m h => congrArg Prod.snd h⟩,
    h1.trans (Emb.lift ⟨fun d => (d, Om.zero), by fun_prop, fun n m h => congrArg Prod.fst h⟩), ?_⟩
  have h4 : Emb (Ext M G) (Ck M G (Δ × Om M)) (Ck M G Δ × Ck M G (Om M)) :=
    ⟨fun z => (up (dn z).1, up (dn z).2), (Df.lift (f := fun z : Δ × Om M => z.1) (by fun_prop)).pair
      (Df.lift (f := fun z : Δ × Om M => z.2) (by fun_prop)), fun z w h => Ck.ext (Prod.ext
        (congrArg (fun y : Ck M G Δ × Ck M G (Om M) => dn y.1) h) (congrArg (fun y : Ck M G Δ × Ck M G (Om M) => dn y.2) h))⟩
  exact (h4.trans (h2.prod (ck_om.trans hx'))).trans (hessenberg hx')

/-- **GCH in the extension**, for its sets. -/
theorem gch_ext (hM : Gch M) (hT : Tame M P) (x : Ext M G) (hx : Emb (Ext M G) (Om (Ext M G)) (El x)) {β : Type}
    [Cod (Ext M G) β] [Small (Ext M G) β] : Emb (Ext M G) β (El x) ∨ Emb (Ext M G) (Fn (Ext M G) (El x) Prop) β := by
  obtain ⟨Δ, _, _, h1, h2, h3⟩ := exists_ground x hx
  exact (gch_ck hM hT h1).imp (fun h => h.trans h3) fun h => h2.pow.trans h

end
end Puente
