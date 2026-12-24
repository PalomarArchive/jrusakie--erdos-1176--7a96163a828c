import Puente.Final

/-!
# The generalized continuum hypothesis, and the relative consistency over ZFC + GCH

Audit development (Claude Opus 5.6). `GCH` is a sentence of the pure language of membership. The main theorem
`relative_consistency_GCH` reduces the consistency of `ZFC + GCH + ¬Q` to that of `ZFC + GCH`, by a translation of
derivations.
-/

namespace Puente
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula OAI.PartitionConsistency.SetLanguage
open OAI.PartitionConsistency.ForcingQuotient Erdos1176.Sent

/-! ## The sentence -/

/-- `p` is the power set of `x`. -/
def isPow {n : ℕ} (p x : Fin n) : Formula n :=
  rename ![p, x] (.all (((Formula.mem 2 0).imp (subset 2 1)).conj ((subset 2 1).imp (.mem 2 0))) : Formula 2)

/-- **GCH**: if `x` is infinite and `x ≲ y ≲ 𝒫(x)`, then `y ≲ x` or `𝒫(x) ≲ y`, where `≲` is the existence of an
injection. Variables: `0 = ω`, `1 = x`, `2 = 𝒫(x)`, `3 = y`. -/
def GCH : Sentence :=
  .all ((isOmega 0).imp (.all ((injects 0 1).imp (.all ((isPow 2 1).imp (.all ((injects 1 3).imp ((injects 3 2).imp
    ((injects 3 1).disj (injects 2 3))))))))))

section
variable {N : Type} [SetModel N]

theorem rd_isPow {n : ℕ} (v : Fin n → N) (p x : Fin n) : Realize SetModel.E v (isPow p x) ↔ v p = pow (v x) := by
  simp only [isPow, realize_rename, Realize, rd_subset]
  simp only [Fin.snoc, Fin.castPred, Fin.castLT, Function.comp]
  constructor
  · intro h
    exact set_ext fun z => (iff_def.2 (h z)).trans mem_pow.symm
  · intro h z
    refine iff_def.1 ?_
    change z ε v p ↔ ∀ y, y ε z → y ε v x
    rw [h]; exact mem_pow

/-- GCH for the sets of a model. -/
theorem rd_GCH : Realize (SetModel.E (M := N)) Fin.elim0 GCH ↔ ∀ x : N, Inj (omega N) x → ∀ y, Inj x y → Inj y (pow x) →
    Inj y x ∨ Inj (pow x) y := by
  simp only [GCH, Realize, rd_isOmega, rd_injects, rd_isPow]
  constructor
  · intro h x h1 y h2 h3
    exact h _ rfl x h1 _ rfl y h2 h3
  · rintro h _ rfl x h1 p hp y h2 h3
    have hp : p = pow x := hp
    subst hp
    exact h x h1 y h2 h3

/-! ## Injections between sets, and between types -/

theorem inj_iff {a b : N} : Inj a b ↔ Emb N (El a) (El b) := by
  constructor
  · rintro ⟨f, hf, hi⟩
    obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := El a) (β := El b) (R := fun x y => pr x.1 y.1 ε f) (by fun_prop) fun x => by
      obtain ⟨y, hy, _⟩ := hf.tot x.1 x.2
      exact ⟨⟨y, hf.ran _ _ x.2 hy⟩, hy⟩
    exact ⟨g, hg, fun x x' h => Subtype.ext (hi _ _ _ x.2 x'.2 (hg' x) (h ▸ hg' x'))⟩
  · rintro ⟨g, hg, hi⟩
    have hd : Df N (fun x : El a => pr x.1 (g x).1) := by fun_prop
    have hm : ∀ {x y : N}, pr x y ε img (fun x : El a => pr x.1 (g x).1) ↔ ∃ h : x ε a, y = (g ⟨x, h⟩).1 := fun {x y} => by
      rw [mem_img hd]
      constructor
      · rintro ⟨x', h⟩
        obtain ⟨rfl, rfl⟩ := pr_inj.1 h
        exact ⟨x'.2, rfl⟩
      · rintro ⟨h, rfl⟩; exact ⟨⟨x, h⟩, rfl⟩
    refine ⟨img (fun x : El a => pr x.1 (g x).1), ⟨fun p hp => ?_, fun x hx => ⟨_, hm.2 ⟨hx, rfl⟩, fun z hz => ?_⟩,
      fun x y hx h => ?_⟩, fun x y z hx hy h h' => ?_⟩
    · obtain ⟨x, h⟩ := (mem_img hd).1 hp
      exact ⟨_, _, x.2, h⟩
    · obtain ⟨_, h⟩ := hm.1 hz; exact h
    · obtain ⟨_, rfl⟩ := hm.1 h; exact (g _).2
    · obtain ⟨_, rfl⟩ := hm.1 h
      obtain ⟨_, h2⟩ := hm.1 h'
      exact congrArg Subtype.val (hi (Subtype.ext h2))

theorem pow_emb (x : N) : Emb N (El (Puente.pow x)) (Fn N (El x) Prop) := by
  refine ⟨fun z => ⟨fun a => a.1 ε z.1, by fun_prop⟩, ?_, fun z w h => Subtype.ext (set_ext fun a => ?_)⟩
  · exact Df.lam (by fun_prop) _
  have h1 : ∀ a : El x, (a.1 ε z.1) = (a.1 ε w.1) := fun a => congrFun (congrArg Fn.toFun h) a
  exact ⟨fun ha => (h1 ⟨a, mem_pow.1 z.2 a ha⟩).mp ha, fun ha => (h1 ⟨a, mem_pow.1 w.2 a ha⟩).mpr ha⟩

theorem emb_pow (x : N) : Emb N (Fn N (El x) Prop) (El (Puente.pow x)) := by
  have hm : ∀ (S : Fn N (El x) Prop) (a : El x), a.1 ε compr S ↔ S a := fun S a => cd_mem_compr S.df
  refine ⟨fun S => ⟨compr S, mem_pow.2 fun a ha => ?_⟩, ?_, fun S S' h => Fn.ext' fun a => propext ?_⟩
  · obtain ⟨b, rfl, _⟩ := (mem_compr S.df).1 ha
    exact b.2
  · exact Df.subMk (Df.compr (p := fun (S : Fn N (El x) Prop) a => S a) (by fun_prop)) _
  · have h : compr (M := N) S = compr S' := congrArg Subtype.val h
    rw [← hm, h, hm]

theorem emb_all (α : Type) [Cod N α] [Small N α] : Emb N α (El (all N α)) :=
  ⟨fun a => ⟨cd a, mem_all a⟩, by fun_prop, fun _ _ h => cd_inj.1 (congrArg Subtype.val h)⟩

theorem all_emb (α : Type) [Cod N α] [Small N α] : Emb N (El (all N α)) α :=
  Emb.of_surj (g := fun a : α => (⟨cd a, mem_all a⟩ : El (all N α))) (by fun_prop) fun x => by
    obtain ⟨a, h⟩ := of_mem_all x.2; exact ⟨a, Subtype.ext h.symm⟩

/-- The sentence, for the small types. -/
theorem gch_iff : Realize (SetModel.E (M := N)) Fin.elim0 GCH ↔ Gch N := by
  rw [rd_GCH]
  constructor
  · intro h α β _ _ _ _ h1 h2 h3
    refine (h (all N α) (inj_iff.2 (h1.trans (emb_all α))) (all N β) (inj_iff.2 (((all_emb α).trans h2).trans (emb_all β)))
      (inj_iff.2 ((((all_emb β).trans h3).trans (emb_all α).pow).trans (emb_pow _)))).imp (fun h4 => ?_) fun h4 => ?_
    · exact ((emb_all β).trans (inj_iff.1 h4)).trans (all_emb α)
    · exact ((((emb_all α).pow.trans (emb_pow _)).trans (inj_iff.1 h4)).trans (all_emb β))
  · intro h x h1 y h2 h3
    refine (h (El x) (El y) (inj_iff.1 h1) (inj_iff.1 h2) ((inj_iff.1 h3).trans (pow_emb x))).imp inj_iff.2 fun h4 => ?_
    exact inj_iff.2 ((pow_emb x).trans h4)

end

/-! ## Forcing -/

section
variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]

/-- GCH holds in the extension. -/
theorem gch_N (hM : Gch M) (hT : Tame M P) {G : GenericFilter P} [Fact (Gen M G)] :
    Realize (EN (M := M) G) Fin.elim0 GCH := by
  refine (rd_GCH (N := Ext M G)).2 fun x h1 y _ _ => ?_
  exact (gch_ext hM hT x (inj_iff.1 h1) (β := El y)).imp inj_iff.2 fun h => inj_iff.2 ((pow_emb x).trans h)

/-- What holds in all the generic extensions is forced. -/
theorem forces_of_ext [Countable M] {φ : Sentence}
    (h : ∀ (G : GenericFilter P) [Fact (Gen M G)], Realize (EN (M := M) G) Fin.elim0 φ) (p : P) :
    (atom M P).Force Fin.elim0 p φ.toBasic := by
  refine force_dense φ.toBasic fun q _ => ?_
  obtain ⟨G, hq, hG⟩ := exists_gen M q
  have : Fact (Gen M G) := ⟨hG⟩
  have e : vl (M := M) G ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Ext M G) := Subsingleton.elim _ _
  have h1 := h G
  rw [← e] at h1
  obtain ⟨r, hr, h2⟩ := (tr hG φ _).1 h1
  obtain ⟨s, _, h3, h4⟩ := hq.dir hr
  exact ⟨s, h3, (atom M P).force_mono _ _ h4 h2⟩

omit hP in
/-- Tameness can be moved along an isomorphism of the model. -/
theorem Tame.transport {P' : Type} [Cod M P'] [Small M P'] [Preorder P'] (h : Tame M P) {i : P → P'} {j : P' → P}
    (hi : Df M i) (hj : Df M j) (hij : ∀ x, i (j x) = x) (hle : ∀ p q, i p ≤ i q ↔ p ≤ q) : Tame M P' := by
  have hle1 : ∀ {x : P'} {p : P}, i p ≤ x ↔ p ≤ j x := fun {x p} => by rw [← hle, hij]
  have hle2 : ∀ {x : P'} {p : P}, x ≤ i p ↔ j x ≤ p := fun {x p} => by rw [← hle, hij]
  refine ⟨?_, ?_, fun S hS x => ?_⟩
  · obtain ⟨ky, hky, h1⟩ := h.linked
    refine ⟨fun x => ky (j x), by fun_prop, fun x y e => ?_⟩
    obtain ⟨r, h2, h3⟩ := h1 _ _ e
    exact ⟨i r, hle1.2 h2, hle1.2 h3⟩
  · exact Emb.trans ⟨j, hj, fun x y e => by rw [← hij x, e, hij]⟩ h.emb
  · obtain ⟨q, hq, h1⟩ := h.dist ⟨fun z => S (z.1, i z.2), by fun_prop⟩ (fun hq h => hS ((hle _ _).2 hq) h) (j x)
    refine ⟨i q, hle1.2 hq, fun n => (h1 n).imp id fun h2 r hr h3 => h2 (j r) (hle2.1 hr) ?_⟩
    change S (n, i (j r))
    rwa [hij]

end

/-- A model of ZFC + GCH has a preordered set that forces GCH and the negation of Problem 1176. -/
theorem forced_both {M : Type} [SetModel M] [Countable M] (hM : Gch M) :
    ∃ (P₀ R : M) (h : IsOrd P₀ R), Forced h (GCH.conj Q.neg) := by
  obtain ⟨⟨W, P, ed, h⟩, hT⟩ := exists_coreIn' M
  obtain ⟨P₀, R, ho, i, j, hi, hj, hij, hji, hle⟩ := exists_copy (M := M) P h.ne
  let _ := ordOf ho
  have := dfOrder_ordOf ho
  have hT' : Tame M (El P₀) := hT.transport hi hj hij hle
  exact ⟨P₀, R, ho, fun p => ⟨forces_of_ext (φ := GCH) (fun G _ => gch_N hM hT') p,
    forces_not_Q (h.transport hi hj hij hji hle) p⟩⟩

/-! ## The theorems -/

/-- **ZFC + GCH derives that some preordered set forces GCH and the negation of Problem 1176.** -/
theorem gch_derives_forceable : Derives (ZFC ∪ {GCH}) (forceable (GCH.conj Q.neg)) := by
  refine derives_of_models (Or.inl emptySet_mem) fun M _ _ E hE => ?_
  let _ : SetModel M := ⟨E, fun φ hφ => hE φ (Or.inl hφ)⟩
  exact (rd_forceable (M := M) _).2 (forced_both (gch_iff.1 (hE GCH (Or.inr rfl))))

/-- Relative consistency by translation, with an additional axiom in the base theory. -/
theorem consistent_of_forceable_over {A ψ : Sentence} (h : Derives (ZFC ∪ {A}) (forceable ψ))
    (hc : Consistent (ZFC ∪ {A})) : Consistent (ZFC ∪ {ψ}) := by
  intro n hd
  have h1 : Derives (ZFC ∪ {ψ}) .bot := derives_bot_zero (Or.inl emptySet_mem) hd
  have h2 : Derives (ZFC ∪ {A}) (star ψ .bot) := (derives_star h1).weaken Set.subset_union_left
  have h3 : Derives (ZFC ∪ {A}) (star ψ .bot).neg := by
    refine derives_of_models (Or.inl emptySet_mem) fun M _ _ E hE => ?_
    let _ : SetModel M := ⟨E, fun φ hφ => hE φ (Or.inl hφ)⟩
    intro h4
    obtain ⟨P₀, R, ho, h5⟩ := (rd_forceable (M := M) ψ).1 (models_of_derives h E hE)
    obtain ⟨x, hx⟩ := ho.ne
    exact (rd_star (M := M) ψ .bot).1 h4 P₀ R ho h5 ⟨x, hx⟩
  exact hc 0 (by rw [at_zero]; exact h3.impE h2)

/-- **Relative consistency over ZFC + GCH**, by translation of derivations. -/
theorem relative_consistency_GCH : Consistent (ZFC ∪ {GCH}) → Consistent (ZFC ∪ {GCH.conj Q.neg}) :=
  consistent_of_forceable_over gch_derives_forceable

/-- The same with the two sentences as separate axioms. -/
theorem relative_consistency_GCH' (hc : Consistent (ZFC ∪ {GCH})) : Consistent (ZFC ∪ {GCH, Q.neg}) := by
  intro n hd
  have h1 : Derives (ZFC ∪ {GCH, Q.neg}) .bot := derives_bot_zero (Or.inl emptySet_mem) hd
  have h2 : Derives (ZFC ∪ {GCH.conj Q.neg}) .bot := derives_of_models (Or.inl emptySet_mem) fun M _ _ E hE => by
    refine h1.sound E _ fun φ hφ => ?_
    have h3 : Realize E Fin.elim0 (GCH.conj Q.neg) := hE _ (Or.inr rfl)
    rcases hφ with hφ | rfl | rfl
    · exact hE φ (Or.inl hφ)
    · exact h3.1
    · exact h3.2
  exact relative_consistency_GCH hc 0 (by rwa [at_zero])

/-- What remains of the title: Gödel's theorem, as a hypothesis. -/
theorem relative_consistency_of_L (godel : Consistent ZFC → Consistent (ZFC ∪ {GCH})) :
    Consistent ZFC → Consistent (ZFC ∪ {GCH, Q.neg}) := fun h => relative_consistency_GCH' (godel h)

#print axioms gch_derives_forceable
#print axioms relative_consistency_GCH
#print axioms relative_consistency_GCH'

end Puente
