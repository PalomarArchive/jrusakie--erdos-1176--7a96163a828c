module

public import Positiva.Cohen
public import Puente.GCH

@[expose] public section


/-!
# GCH and the first uncountable cardinal after a countable forcing

Research development (Claude Opus 5.6). The forcing notion is countable in the model. A set of the extension is
given by a subset of `Δ × P`, so that GCH is preserved, and an injection of the extension between two types of the model
is decoded in the model with `P` as a parameter, so that the `ω₁` of the model stays uncountable.
-/

namespace Positiva
open Puente OAI.PartitionConsistency OAI.PartitionConsistency.Formula OAI.PartitionConsistency.ForcingQuotient

section
variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
  {G : GenericFilter P} [hG : Fact (Gen M G)] {Δ X Y : Type} [Cod M Δ] [Small M Δ] [Cod M X] [Small M X] [Cod M Y] [Small M Y]

/-! ## Subsets -/

/-- The subsets, in the extension, of a type of the model are given by the subsets of `Δ × P` of the model. -/
theorem pow_names : Emb (Ext M G) (Fn (Ext M G) (Ck M G Δ) Prop) (Ck M G (Fn M (Δ × P) Prop)) := by
  let s : Ck M G (Fn M (Δ × P) Prop) → Ck M G Δ → Prop := fun D d => ∃ p, Gm G p ∧ dn D (dn d, p)
  have h0 : Df (Ext M G) (fun z : Ck M G (Fn M (Δ × P) Prop) × Ck M G Δ => s z.1 z.2) :=
    Df.gen₂ (S := fun (D : Fn M (Δ × P) Prop) d p => D (d, p)) (by fun_prop)
  let σ : Ck M G (Fn M (Δ × P) Prop) → Fn (Ext M G) (Ck M G Δ) Prop := fun D => ⟨s D, Df.sec h0 D⟩
  have hσ : Df (Ext M G) σ := Df.lam h0 _
  refine Emb.of_surj (g := σ) hσ fun X => ?_
  obtain ⟨S, _, hX⟩ := exists_name X.df
  exact ⟨up S, Fn.ext' fun d => propext (hX (dn d)).symm⟩

/-- **GCH for the types of the model**, in the extension by a countable forcing notion. -/
theorem gch_ck (hM : Gch M) (hc : Emb M P (Om M)) (hΔ : Emb M (Om M) Δ) {β : Type} [Cod (Ext M G) β] [Small (Ext M G) β] :
    Emb (Ext M G) β (Ck M G Δ) ∨ Emb (Ext M G) (Fn (Ext M G) (Ck M G Δ) Prop) β := by
  have hS := Sq.of_inf hΔ
  obtain ⟨H⟩ := exists_hart hS
  refine (H.cmp_ck (G := G) (β := β)).imp_right fun h1 => ?_
  have h2 : Emb M (Fn M (Δ × P) Prop) H.T := (hS.le_prod (Emb.refl _) (hc.trans hΔ)).pow.trans (H.pow_le hM hΔ)
  exact (pow_names.trans h2.lift).trans h1

/-- **GCH in the extension**, for its sets. -/
theorem gch_ext (hM : Gch M) (hc : Emb M P (Om M)) (x : Ext M G) (hx : Emb (Ext M G) (Om (Ext M G)) (El x)) {β : Type}
    [Cod (Ext M G) β] [Small (Ext M G) β] : Emb (Ext M G) β (El x) ∨ Emb (Ext M G) (Fn (Ext M G) (El x) Prop) β := by
  obtain ⟨Δ, _, _, h1, h2, h3⟩ := exists_ground x hx
  exact (gch_ck hM hc h1).imp (fun h => h.trans h3) fun h => h2.pow.trans h

/-- The sentence GCH holds in the extension. -/
theorem gch_N (hM : Gch M) (hc : Emb M P (Om M)) : Realize (EN (M := M) G) Fin.elim0 GCH := by
  refine (rd_GCH (N := Ext M G)).2 fun x h1 y _ _ => ?_
  exact (gch_ext hM hc x (inj_iff.1 h1) (β := El y)).imp inj_iff.2 fun h => inj_iff.2 ((pow_emb x).trans h)

/-! ## The natural numbers and the first uncountable cardinal -/

/-- The natural numbers of the extension are not more than those of the model. -/
theorem om_ck : Emb (Ext M G) (Om (Ext M G)) (Ck M G (Om M)) := by
  have h1 : Df (Ext M G) (fun a : Ck M G (Om M) => (up (Om.succ (dn a)) : Ck M G (Om M))) :=
    Df.lift (f := fun n : Om M => Om.succ n) (by fun_prop)
  obtain ⟨h, hh, h0, hs⟩ := Om.rec_ex' (M := Ext M G) (up (Om.zero (M := M)) : Ck M G (Om M))
    (F := fun _ a => up (Om.succ (dn a))) (h1.comp (f := fun z : Om (Ext M G) × Ck M G (Om M) => z.2) (by fun_prop))
  refine ⟨h, hh, ?_⟩
  refine Om.ind (p := fun n => ∀ ⦃m⦄, h n = h m → n = m) (by fun_prop) ?_ ?_
  · intro m e
    rcases Om.cases m with rfl | ⟨k, rfl⟩
    · rfl
    · rw [h0, hs] at e
      exact (Om.succ_ne_zero _ (congrArg dn e).symm).elim
  · intro n ih m e
    rcases Om.cases m with rfl | ⟨k, rfl⟩
    · rw [h0, hs] at e
      exact (Om.succ_ne_zero _ (congrArg dn e)).elim
    · rw [hs, hs] at e
      rw [ih (Ck.ext (Om.succ_inj (congrArg dn e)))]

/-- An injection of the extension between types of the model is decoded in the model, with the conditions as a
parameter. -/
theorem decode (h : Emb (Ext M G) (Ck M G X) (Ck M G Y)) : Emb M X (Y × P) := by
  obtain ⟨g, hg, hg'⟩ := h
  have h1 : Df (Ext M G) (fun z : Ck M G (X × Y) => (up (dn z).1 : Ck M G X)) := Df.lift (f := fun z : X × Y => z.1) (by fun_prop)
  have h2 : Df (Ext M G) (fun z : Ck M G (X × Y) => (up (dn z).2 : Ck M G Y)) := Df.lift (f := fun z : X × Y => z.2) (by fun_prop)
  obtain ⟨S, hS, hX⟩ := exists_name (X := fun z : Ck M G (X × Y) => g (up (dn z).1) = up (dn z).2) (by fun_prop)
  have hX : ∀ a b, g (up a) = up b ↔ ∃ p, Gm G p ∧ S ((a, b), p) := fun a b => hX (a, b)
  -- a condition below which the name is injective
  obtain ⟨p₀, hp₀, h3⟩ := hG.out.meet (fun p => (∃ a a' b, a ≠ a' ∧ S ((a, b), p) ∧ S ((a', b), p)) ∨
      ∀ q, q ≤ p → ¬ ∃ a a' b, a ≠ a' ∧ S ((a, b), q) ∧ S ((a', b), q)) (by simp only [ne_eq]; fun_prop) fun p => by
    by_cases h : ∃ q, q ≤ p ∧ ∃ a a' b, a ≠ a' ∧ S ((a, b), q) ∧ S ((a', b), q)
    · obtain ⟨q, hq, h⟩ := h; exact ⟨q, hq, Or.inl h⟩
    · exact ⟨p, le_rfl, Or.inr fun q hq h' => h ⟨q, hq, h'⟩⟩
  have h3 := h3.resolve_left (by
    rintro ⟨a, a', b, hne, h4, h5⟩
    exact hne (congrArg dn (hg' (((hX a b).2 ⟨p₀, hp₀, h4⟩).trans ((hX a' b).2 ⟨p₀, hp₀, h5⟩).symm))))
  obtain ⟨s, hs, hs'⟩ := choice (M := M) (α := X) (β := Y × P) (R := fun a y => y.2 ≤ p₀ ∧ S ((a, y.1), y.2)) (by fun_prop)
    fun a => by
      obtain ⟨p, hp, h4⟩ := (hX a (dn (g (up a)))).1 rfl
      obtain ⟨r, _, h5, h6⟩ := hp₀.dir hp
      exact ⟨(_, r), h5, hS h6 h4⟩
  refine ⟨s, hs, fun a a' e => by_contra fun hne => ?_⟩
  have h4 := hs' a'
  rw [← e] at h4
  exact h3 _ (hs' a).1 ⟨a, a', _, hne, (hs' a).2, h4.2⟩

/-- The `ω₁` of the model is uncountable in the extension. -/
theorem hart_unc (hc : Emb M P (Om M)) (W : Hart M (Om M)) : ¬ Emb (Ext M G) (Ck M G W.T) (Om (Ext M G)) := fun h =>
  W.not_le ((decode (h.trans om_ck)).trans (Sq.om.le_prod (Emb.refl _) hc))

/-- A well-order of the extension with countable initial segments is not longer than the `ω₁` of the model. -/
theorem short (hc : Emb M P (Om M)) (W : Hart M (Om M)) {β : Type} [Cod (Ext M G) β] [Small (Ext M G) β]
    {r : β → β → Prop} (hr : WO (Ext M G) r)
    (hs : ∀ b, ∃ e : β → Om (Ext M G), Df (Ext M G) e ∧ ∀ a a', r a b → r a' b → e a = e a' → a = a') :
    Emb (Ext M G) β (Ck M G W.T) := by
  rcases cmp hr (up W.ne.some : Ck M G W.T) with h | ⟨b, g, hg, hg', hb⟩
  · exact h
  · obtain ⟨e, he, h1⟩ := hs b
    exact (hart_unc hc W ⟨fun x => e (g x), by fun_prop, fun x y h => hg' (h1 _ _ (hb x) (hb y) h)⟩).elim

end
end Positiva
