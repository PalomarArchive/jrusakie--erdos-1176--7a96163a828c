module

public import Positiva.Color
public import Positiva.LecturaPos
public import Puente.Godel

@[expose] public section


/-!
# The relative consistency of ZFC + GCH + Q, and both relative consistencies

Research development (Claude Opus 5.6). In every countable model of ZFC + GCH, possibly ill founded, the finite
sequences of natural numbers of the model force GCH and Problem 1176. The derivations are translated as in
`Puente/GCH.lean`, and Gödel's constructible sets remove GCH from the hypothesis.
-/

namespace Positiva
open Puente OAI.PartitionConsistency OAI.PartitionConsistency.Formula OAI.PartitionConsistency.SetLanguage
open OAI.PartitionConsistency.ForcingQuotient Erdos1176.Sent

section
variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
  {G : GenericFilter P} [hG : Fact (Gen M G)]

/-- **Problem 1176 holds in the Cohen extension**, for every graph of the extension. -/
theorem Q_N (B : Arb M P) : Realize (EN (M := M) G) Fin.elim0 Q := by
  refine Q_of (N := Ext M G) fun A V Eg hwo _ hctb _ hgr f hf hfp hnc => ?_
  obtain ⟨W⟩ := exists_hart (Sq.om (M := M))
  obtain ⟨v₀⟩ : Nonempty (El V) := by
    by_contra h
    exact hnc ⟨fun _ => Om.zero, by fun_prop, fun x => (h ⟨x⟩).elim⟩
  -- the members of `A` and the `ω₁` of the model
  obtain ⟨ι, hι, hιi⟩ : Emb (Ext M G) (El A) (Ck M G W.T) := short B.ctb W hwo fun b => by
    obtain ⟨e, he, hei⟩ := hctb b
    obtain ⟨e', he', h1⟩ := choice (M := Ext M G) (α := El A) (β := Om (Ext M G))
      (R := fun a n => ∀ u : El b.1, u.1 = a.1 → n = e u) (by fun_prop) fun a => by
        by_cases h : a.1 ε b.1
        · exact ⟨e ⟨a.1, h⟩, fun u hu => by rw [show u = ⟨a.1, h⟩ from Subtype.ext hu]⟩
        · exact ⟨Om.zero, fun u hu => (h (hu ▸ u.2)).elim⟩
    refine ⟨e', he', fun a a' h h' h2 => ?_⟩
    rw [h1 a ⟨a.1, h⟩ rfl, h1 a' ⟨a'.1, h'⟩ rfl] at h2
    have h3 : a.1 = a'.1 := Subtype.mk.inj (hei h2)
    exact Subtype.ext h3
  obtain ⟨θ, hθ, hθs⟩ := Emb.surj (hne := ⟨f v₀⟩) ⟨ι, hι, hιi⟩
  -- the vertices and a type of the model
  obtain ⟨D, φ, hφ, hφi⟩ := exists_cover V
  obtain ⟨ψ, hψ, hψφ⟩ := choice (M := Ext M G) (α := Ck M G (El D)) (β := El V)
    (R := fun d v => ∀ u, φ u = d → v = u) (by fun_prop) fun d => by
      by_cases h : ∃ u, φ u = d
      · obtain ⟨u, rfl⟩ := h; exact ⟨u, fun u' h => (hφi h).symm⟩
      · exact ⟨v₀, fun u hu => (h ⟨u, hu⟩).elim⟩
  have hψφ : ∀ v, ψ (φ v) = v := fun v => hψφ _ v rfl
  let R : Fn (Ext M G) (Ck M G (El D) × Ck M G (El D)) Prop :=
    ⟨fun z => upair (ψ z.1).1 (ψ z.2).1 ε Eg ∧ φ (ψ z.1) = z.1 ∧ φ (ψ z.2) = z.2, by fun_prop⟩
  obtain ⟨c, hc, hc'⟩ := hk (Δ := El D) B W (f := fun d => ι (f (ψ d))) (by fun_prop) R
    (fun x y h => ⟨by rw [upair_symm]; exact h.1, h.2.2, h.2.1⟩) (fun x y h e => hfp _ _ h.1 (hιi e)) (by
      rintro ⟨k, hk⟩
      refine hnc ⟨fun v => k (φ v), by fun_prop, fun x y hxy => hk _ _ ⟨?_, ?_, ?_⟩⟩
      · change upair (ψ (φ x)).1 (ψ (φ y)).1 ε Eg
        rw [hψφ, hψφ]; exact hxy
      · change φ (ψ (φ x)) = φ x
        rw [hψφ]
      · change φ (ψ (φ y)) = φ y
        rw [hψφ])
  -- the colours of the edges
  let lt : Fn (Ext M G) (Ck M G W.T × Ck M G W.T) Prop := ⟨fun z => dn z.1 < dn z.2, Df.rel₂ (S := fun a b : W.T => a < b) (by fun_prop)⟩
  obtain ⟨C, hC, hC'⟩ := choice (M := Ext M G) (α := El Eg) (β := El A)
    (R := fun p a => ∃ u v : El V, p.1 = upair u.1 v.1 ∧ lt (ι (f u), ι (f v)) ∧ a = θ (c (φ u, φ v))) (by fun_prop) fun p => by
      obtain ⟨u, v, _, e⟩ := hgr p.1 p.2
      have h1 : upair u.1 v.1 ε Eg := e ▸ p.2
      rcases lt_trichotomy (dn (ι (f u))) (dn (ι (f v))) with h | h | h
      · exact ⟨_, u, v, e, h, rfl⟩
      · exact (hfp u v h1 (hιi (Ck.ext h))).elim
      · exact ⟨_, v, u, e.trans (upair_symm _ _), h, rfl⟩
  refine ⟨C, hC, fun g hg => ?_⟩
  obtain ⟨n, hn⟩ := hc' (fun d => g (ψ d)) (by fun_prop)
  refine ⟨n, fun a => ?_⟩
  obtain ⟨ξ, rfl⟩ := hθs a
  obtain ⟨x, y, ⟨h1, h2, h3⟩, h4, h5, h6, rfl⟩ := hn ξ
  have h1 : upair (ψ x).1 (ψ y).1 ε Eg := h1
  have h2 : φ (ψ x) = x := h2
  have h3 : φ (ψ y) = y := h3
  refine ⟨ψ x, ψ y, h1, h5, h6, ?_⟩
  obtain ⟨u, v, e, h7, h8⟩ := hC' ⟨_, h1⟩
  have h7 : dn (ι (f u)) < dn (ι (f v)) := h7
  rw [h8]
  rcases upair_eq e with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [← Subtype.ext e1, ← Subtype.ext e2, h2, h3]
  · rw [← Subtype.ext e1, ← Subtype.ext e2] at h7
    exact (lt_asymm h4 h7).elim

end

/-- A countable model of ZFC + GCH has a preordered set that forces GCH and Problem 1176. -/
theorem forced_Q {M : Type} [SetModel M] [Countable M] (hM : Gch M) :
    ∃ (P₀ R : M) (h : IsOrd P₀ R), Forced h (GCH.conj Q) := by
  obtain ⟨P₀, R, ho, i, j, hi, hj, hij, hji, hle⟩ := exists_copy (M := M) (Suc M) (cohen M).ne
  let _ := ordOf ho
  have := dfOrder_ordOf ho
  let B : Arb M (El P₀) := (cohen M).transport hi hj hij hji hle
  exact ⟨P₀, R, ho, fun p => ⟨forces_of_ext (φ := GCH) (fun G _ => gch_N hM B.ctb) p,
    forces_of_ext (φ := Q) (fun G _ => Q_N B) p⟩⟩

/-- The same without GCH: a countable model of ZFC has a preordered set that forces Problem 1176. This is the published
theorem of Hajnal and Komjáth (Theorem 1 with `κ = ω`), for countable models that may be ill founded. -/
theorem forced_Q' {M : Type} [SetModel M] [Countable M] : ∃ (P₀ R : M) (h : IsOrd P₀ R), Forced h Q := by
  obtain ⟨P₀, R, ho, i, j, hi, hj, hij, hji, hle⟩ := exists_copy (M := M) (Suc M) (cohen M).ne
  let _ := ordOf ho
  have := dfOrder_ordOf ho
  let B : Arb M (El P₀) := (cohen M).transport hi hj hij hji hle
  exact ⟨P₀, R, ho, fun p => forces_of_ext (φ := Q) (fun G _ => Q_N B) p⟩

/-! ## The theorems -/

/-- **ZFC derives that some preordered set forces Problem 1176** (Hajnal and Komjáth). -/
theorem zfc_derives_forceable_Q : Derives ZFC (forceable Q) := by
  refine derives_of_models emptySet_mem fun M _ _ E hE => ?_
  let _ : SetModel M := ⟨E, hE⟩
  exact (rd_forceable (M := M) _).2 forced_Q'

/-- **ZFC + GCH derives that some preordered set forces GCH and Problem 1176.** -/
theorem gch_derives_forceable_Q : Derives (ZFC ∪ {GCH}) (forceable (GCH.conj Q)) := by
  refine derives_of_models (Or.inl emptySet_mem) fun M _ _ E hE => ?_
  let _ : SetModel M := ⟨E, fun φ hφ => hE φ (Or.inl hφ)⟩
  exact (rd_forceable (M := M) _).2 (forced_Q (gch_iff.1 (hE GCH (Or.inr rfl))))

/-- Relative consistency over ZFC + GCH, by translation of derivations. -/
theorem relative_consistency_GCH_Q (hc : Consistent (ZFC ∪ {GCH})) : Consistent (ZFC ∪ {GCH, Q}) := by
  intro n hd
  have h1 : Derives (ZFC ∪ {GCH, Q}) .bot := derives_bot_zero (Or.inl emptySet_mem) hd
  have h2 : Derives (ZFC ∪ {GCH.conj Q}) .bot := derives_of_models (Or.inl emptySet_mem) fun M _ _ E hE => by
    refine h1.sound E _ fun φ hφ => ?_
    have h3 : Realize E Fin.elim0 (GCH.conj Q) := hE _ (Or.inr rfl)
    rcases hφ with hφ | rfl | rfl
    · exact hE φ (Or.inl hφ)
    · exact h3.1
    · exact h3.2
  exact consistent_of_forceable_over gch_derives_forceable_Q hc 0 (by rwa [at_zero])

/-- **Con(ZFC) → Con(ZFC + GCH + Q).** -/
theorem positive_relative_consistency (hc : Consistent ZFC) : Consistent (ZFC ∪ {GCH, Q}) :=
  relative_consistency_GCH_Q (consistent_GCH hc)

/-- **Both relative consistencies under GCH**, with the consistency of ZFC as the only hypothesis. -/
theorem both_relative_consistencies (hc : Consistent ZFC) :
    Consistent (ZFC ∪ {GCH, Q}) ∧ Consistent (ZFC ∪ {GCH, Q.neg}) :=
  ⟨positive_relative_consistency hc, main_relative_consistency hc⟩

/-- **Independence**: if ZFC is consistent, then ZFC + GCH derives neither Problem 1176 nor its negation. -/
theorem independence (hc : Consistent ZFC) : ¬ Derives (ZFC ∪ {GCH}) Q ∧ ¬ Derives (ZFC ∪ {GCH}) Q.neg := by
  obtain ⟨h1, h2⟩ := both_relative_consistencies hc
  have hs : ∀ φ : Sentence, ZFC ∪ {GCH} ⊆ ZFC ∪ {GCH, φ} := fun φ =>
    Set.union_subset_union_right _ (Set.singleton_subset_iff.2 (Or.inl rfl))
  refine ⟨fun h => h2 0 ?_, fun h => h1 0 ?_⟩ <;> rw [at_zero]
  · exact (Derives.hyp (Or.inr (Or.inr rfl)) : Derives (ZFC ∪ {GCH, Q.neg}) Q.neg).impE (h.weaken (hs _))
  · exact (h.weaken (hs _)).impE (Derives.hyp (Or.inr (Or.inr rfl)))

/-- The translation of a derivation from ZFC + GCH + Q: relativization to the constructible sets of "every preordered set
that forces GCH and Problem 1176 forces `φ`". -/
theorem derives_translation_Q {φ : Sentence} (h : Derives (ZFC ∪ {GCH.conj Q}) φ) :
    Derives ZFC (itp (star (GCH.conj Q) φ)) :=
  derives_itp ((derives_star h).weaken Set.subset_union_left)

/-- ZFC refutes the translation of falsity. -/
theorem refutes_translation_Q : Derives ZFC (itp (star (GCH.conj Q) .bot)).neg := by
  refine derives_itp (φ := (star (GCH.conj Q) .bot).neg) ?_
  refine derives_of_models (Or.inl emptySet_mem) fun M _ _ E hE => ?_
  let _ : SetModel M := ⟨E, fun φ hφ => hE φ (Or.inl hφ)⟩
  intro h4
  obtain ⟨P₀, R, ho, h5⟩ := (rd_forceable (M := M) (GCH.conj Q)).1 (models_of_derives gch_derives_forceable_Q E hE)
  obtain ⟨x, hx⟩ := ho.ne
  exact (rd_star (M := M) (GCH.conj Q) .bot).1 h4 P₀ R ho h5 ⟨x, hx⟩

#print axioms zfc_derives_forceable_Q
#print axioms gch_derives_forceable_Q
#print axioms relative_consistency_GCH_Q
#print axioms positive_relative_consistency
#print axioms both_relative_consistencies
#print axioms independence
#print axioms derives_translation_Q
#print axioms refutes_translation_Q

end Positiva
