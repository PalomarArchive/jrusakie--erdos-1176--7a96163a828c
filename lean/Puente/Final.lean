module

public import Puente.Etapas
public import Puente.Reduccion
public import Puente.Conservacion

@[expose] public section


/-!
# The levels, the core in every model, and the relative consistency

Audit development (Claude Opus 5.6). The levels are the pairs of a member of a well-order `Θ`, in which all
images of the type of the tags (the sets of natural numbers) are bounded, and of a code for a table, in the lexicographic
order, with a greatest level added. No cardinal arithmetic, no continuum hypothesis and no regularity are used. This
replaces the count of `Erdos1176/Proof/Stage.lean` and `Capacity.lean`.
-/

namespace Puente
open OAI.PartitionConsistency

/-- The levels: the pairs of a member of `Θ` and a code, and one more level. -/
def Lv {Θ P : Type} (k₀ : Θ × P) : Type := {z : Prop × Θ × P // z.1 → z.2 = k₀}

section
variable {M : Type} [SetModel M] {Θ P γ : Type} [Cod M Θ] [Cod M P] [Cod M γ]

instance {k₀ : Θ × P} : Fact (Df M (fun z : Prop × Θ × P => z.1 → z.2 = k₀)) := ⟨by fun_prop⟩
noncomputable instance {k₀ : Θ × P} : Cod M (Lv k₀) := inferInstanceAs (Cod M {z : Prop × Θ × P // z.1 → z.2 = k₀})
instance [Small M Θ] [Small M P] {k₀ : Θ × P} : Small M (Lv k₀) :=
  inferInstanceAs (Small M {z : Prop × Θ × P // z.1 → z.2 = k₀})

theorem Df.lv {k₀ : Θ × P} {f : γ → Lv k₀} (hf : Df M f) : Df M (fun c => (f c).1) := hf
theorem Df.to_lv {k₀ : Θ × P} {f : γ → Lv k₀} (hf : Df M (fun c => (f c).1)) : Df M f := hf

end

/-- The forcing notion is tame, for every choice of the names. -/
theorem tame_pos {M : Type} [SetModel M] {W L : Type} [Cod M W] [Small M W] [LinearOrder W] [IWO M W] [Om1 M W] [Cod M L] [Small M L] [LinearOrder L]
    [IWO M L] {t : L} {c : L → Fn M (Re M) Prop} (hS : Stg M W (Re M) L t c) (N : Names M W L) :
    Tame M {p : Pre M W L // Pos N t p} where
  linked := by
    obtain ⟨ky, hky, hky'⟩ := hS.key
    refine ⟨fun p => ky p.1, by fun_prop, fun p q h => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hky' _ _ h
    obtain ⟨r, hr, hrp, hrq⟩ := key_linked p.2 q.2 h1 h2 h3
    exact ⟨⟨r, hr⟩, hrp, hrq⟩
  emb := Emb.sub.trans (pre_emb hS)
  dist := by
    intro S hS p
    obtain ⟨q, hq, hqp, h⟩ := exists_forall_of_dense p.2
      (D := fun n r => (∃ x : {p : Pre M W L // Pos N t p}, r ≤ x.1 ∧ S (n, x)) ∨
        ∀ x : {p : Pre M W L // Pos N t p}, x.1 ≤ r → ¬ S (n, x)) (by fun_prop) (by
          rintro n r (⟨x, hx, h⟩ | h) r' _ hr
          · exact Or.inl ⟨x, hr.trans hx, h⟩
          · exact Or.inr fun x hx => h x (hx.trans hr)) (fun n r hr _ => by
          by_cases h : ∃ x : {p : Pre M W L // Pos N t p}, x.1 ≤ r ∧ S (n, x)
          · obtain ⟨x, hx, h⟩ := h
            exact ⟨x.1, x.2, hx, Or.inl ⟨x, le_rfl, h⟩⟩
          · exact ⟨r, hr, le_rfl, Or.inr fun x hx h' => h ⟨x, hx, h'⟩⟩)
    refine ⟨⟨q, hq⟩, hqp, fun n => ?_⟩
    rcases h n with ⟨x, hx, h⟩ | h
    · exact Or.inl (hS (q := ⟨q, hq⟩) hx h)
    · exact Or.inr h

attribute [instance] CoreIn.cW CoreIn.sW CoreIn.lW CoreIn.iW CoreIn.cP CoreIn.sP CoreIn.oP CoreIn.dP

/-- **Every model of ZFC has a core**, whose forcing notion is tame. -/
theorem exists_coreIn' (M : Type) [SetModel M] : ∃ H : CoreIn M, Tame M H.P := by
  -- the `ω₁` of the model
  obtain ⟨⟨W, hWne, hWc, hWb, hWe⟩⟩ := exists_hart (Sq.om (M := M))
  have : Om1 M W := ⟨fun v => hWc v, fun s ⟨e, he⟩ => by
    obtain ⟨b, hb⟩ := hWb e e.df
    refine ⟨b, fun w hw => ?_⟩
    obtain ⟨n, rfl⟩ := he w hw
    exact hb n⟩
  have hT : Sq M (Re M) := Sq.om.pow
  have hP : Sq M (Fn M (Re M) Prop) := hT.pow
  -- the levels
  obtain ⟨⟨Θ, hΘne, -, hΘb, hΘe⟩⟩ := exists_hart hT
  obtain ⟨s, hs⟩ := exists_WO (M := M) (α := Fn M (Re M) Prop)
  let k₀ : Θ × Fn M (Re M) Prop := (hΘne.some, ⟨fun _ => False, by fun_prop⟩)
  have hlt := (WO.prop.lex ((IWO.wo (M := M) (α := Θ)).lex hs)).sub
    (p := fun z : Prop × Θ × Fn M (Re M) Prop => z.1 → z.2 = k₀)
  let _ : LinearOrder (Lv k₀) := hlt.lin
  have : IWO M (Lv k₀) := hlt.iwo
  have lt_def : ∀ x y : Lv k₀, x < y ↔ (¬ x.1.1 ∧ y.1.1) ∨ x.1.1 = y.1.1 ∧
      (x.1.2.1 < y.1.2.1 ∨ x.1.2.1 = y.1.2.1 ∧ s x.1.2.2 y.1.2.2) := fun _ _ => Iff.rfl
  let t : Lv k₀ := ⟨(True, k₀), fun _ => rfl⟩
  have eq_t : ∀ x : Lv k₀, x.1.1 → x = t := fun x h =>
    Subtype.ext (Prod.ext (propext ⟨fun _ => trivial, fun _ => h⟩) (x.2 h))
  have lt_t : ∀ x : Lv k₀, x < t ↔ ¬ x.1.1 := fun x =>
    ⟨fun h h' => lt_irrefl t (eq_t x h' ▸ h), fun h => (lt_def x t).2 (Or.inl ⟨h, trivial⟩)⟩
  have hf : ∀ x : Lv k₀, x < t → x.1.1 = False := fun x h => eq_false ((lt_t x).1 h)
  let c : Lv k₀ → Fn M (Re M) Prop := fun z => z.1.2.2
  have hlev : Emb M (Lv k₀) (Fn M (Re M) Prop) := Emb.trans ⟨fun z : Lv k₀ => z.1, Df.lv Df.id, Subtype.val_injective⟩
      (hP.le_prod hP.prop_le (hP.le_prod hΘe (Emb.refl _)))
  have hStg : Stg M W (Re M) (Lv k₀) t c := {
    top := fun a => by
      by_cases h : a.1.1
      · exact (eq_t a h).le
      · exact ((lt_t a).2 h).le
    sq := hT
    key := exists_key hWe hlev
    wT := hWe
    om := Emb.sng
    lev := hlev
    bdd := fun f hfd hft => by
      have h1 := Df.lv hfd
      obtain ⟨θ, hθ⟩ := hΘb (fun x => (f x).1.2.1) (by fun_prop)
      let b : Lv k₀ := ⟨(False, θ, k₀.2), fun h => h.elim⟩
      exact ⟨b, (lt_t b).2 id, fun x => (lt_def _ _).2 (Or.inr ⟨hf _ (hft x), Or.inl (hθ x)⟩)⟩
    dfc := by
      have h1 : Df M (fun z : Lv k₀ => z.1) := Df.lv Df.id
      simp only [c]; fun_prop
    cof := fun X b hb => by
      obtain ⟨θ, hθ⟩ := hΘb (fun _ => b.1.2.1) (by fun_prop)
      let a : Lv k₀ := ⟨(False, θ, X), fun h => h.elim⟩
      exact ⟨a, ((lt_def b a).2 (Or.inr ⟨hf _ hb, Or.inl (hθ hT.ne.some)⟩)).le, (lt_t a).2 id, rfl⟩
    lt := ⟨⟨(False, k₀), fun h => h.elim⟩, (lt_t _).2 id⟩ }
  obtain ⟨N, hN⟩ := exists_core hStg hWne.some
  exact ⟨⟨W, {p : Pre M W (Lv k₀) // Pos N t p}, _, hN⟩, tame_pos hStg N⟩

/-- **Every model of ZFC has a core.** -/
theorem exists_coreIn (M : Type) [SetModel M] : Nonempty (CoreIn M) := (exists_coreIn' M).elim fun H _ => ⟨H⟩

/-! ## The theorems -/

open Erdos1176.Sent

/-- **ZFC derives that some preordered set forces the negation of Problem 1176.** The derivation is one in the calculus
`Derives`, and nothing is assumed. -/
theorem zfc_derives_forceable_not_Q : Derives ZFC (forceable Q.neg) := derives_forceable exists_coreIn

/-- ZFC refutes that every preordered set that forces the negation of Problem 1176 forces falsity. -/
theorem zfc_derives_star_bot : Derives ZFC (star Q.neg .bot).neg := derives_star_bot zfc_derives_forceable_not_Q

/-- **Relative consistency**, obtained by translating a derivation of falsity from `ZFC + ¬Q` into one from `ZFC`. -/
theorem relative_consistency : Consistent ZFC → Consistent (ZFC ∪ {Q.neg}) :=
  consistent_of_forceable zfc_derives_forceable_not_Q

#print axioms exists_coreIn
#print axioms zfc_derives_forceable_not_Q
#print axioms zfc_derives_star_bot
#print axioms relative_consistency

end Puente
