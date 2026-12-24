module

public import Puente.GCH

@[expose] public section


/-!
# Problem 1176 holds in a model, in terms of the types of the model

Research development (Claude Opus 5.6). `Q_of` lists what has to be shown in a model `N`, which may be ill
founded, for the sentence `Q` to hold in `N`. The graph is arbitrary: any set of vertices and any set of edges of `N`.
-/

namespace Positiva
open Puente OAI.PartitionConsistency OAI.PartitionConsistency.Formula OAI.PartitionConsistency.SetLanguage Erdos1176.Sent

section
variable {N : Type} [SetModel N]

theorem upair_symm (x y : N) : upair x y = upair y x :=
  set_ext fun z => by rw [mem_upair, mem_upair, or_comm]

/-- A set that is a map gives a map of the types. -/
theorem isMap_fn {f D R : N} (h : IsMap f D R) :
    ∃ g : El D → El R, Df N g ∧ ∀ (x : El D) y, pr x.1 y ε f ↔ y = (g x).1 := by
  obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := El D) (β := El R) (R := fun x y => pr x.1 y.1 ε f) (by fun_prop) fun x => by
    obtain ⟨y, hy, _⟩ := h.tot x.1 x.2
    exact ⟨⟨y, h.ran _ _ x.2 hy⟩, hy⟩
  exact ⟨g, hg, fun x y => ⟨fun h' => h.uniq x.2 h' (hg' x), fun e => e ▸ hg' x⟩⟩

/-- A map of the types gives a set that is a map. -/
theorem exists_isMap {D R : N} {g : El D → El R} (hg : Df N g) :
    ∃ f, IsMap f D R ∧ ∀ (x : El D) y, pr x.1 y ε f ↔ y = (g x).1 := by
  have hd : Df N (fun x : El D => pr x.1 (g x).1) := by fun_prop
  have hm : ∀ {x y : N}, pr x y ε img (fun x : El D => pr x.1 (g x).1) ↔ ∃ h : x ε D, y = (g ⟨x, h⟩).1 := fun {x y} => by
    rw [mem_img hd]
    constructor
    · rintro ⟨x', h⟩
      obtain ⟨rfl, rfl⟩ := pr_inj.1 h
      exact ⟨x'.2, rfl⟩
    · rintro ⟨h, rfl⟩; exact ⟨⟨x, h⟩, rfl⟩
  refine ⟨img (fun x : El D => pr x.1 (g x).1), ⟨fun p hp => ?_, fun x hx => ⟨_, hm.2 ⟨hx, rfl⟩, fun z hz => ?_⟩,
    fun x y hx h => ?_⟩, fun x y => hm.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩⟩
  · obtain ⟨x, h⟩ := (mem_img hd).1 hp
    exact ⟨_, _, x.2, h⟩
  · obtain ⟨_, h⟩ := hm.1 hz; exact h
  · obtain ⟨_, rfl⟩ := hm.1 h; exact (g _).2

/-- **What proves `Q`** in the model `N`. The hypotheses given are: `A` is an uncountable ordinal with countable members;
`(V, Eg)` is a graph with a proper colouring `f` by the members of `A` and without one by the natural numbers. -/
theorem Q_of (h : ∀ A V Eg : N, WO N (fun x y : El A => x.1 ε y.1) → ¬ Emb N (El A) (Om N) →
    (∀ x : El A, Emb N (El x.1) (Om N)) → (∀ x y, x ε A → y ε x → y ε A) →
    (∀ p, p ε Eg → ∃ x y : El V, x ≠ y ∧ p = upair x.1 y.1) →
    ∀ f : El V → El A, Df N f → (∀ x y : El V, upair x.1 y.1 ε Eg → f x ≠ f y) →
    (¬ ∃ k : El V → Om N, Df N k ∧ ∀ x y : El V, upair x.1 y.1 ε Eg → k x ≠ k y) →
    ∃ c : El Eg → El A, Df N c ∧ ∀ g : El V → Om N, Df N g → ∃ n, ∀ a, ∃ (x y : El V) (h : upair x.1 y.1 ε Eg),
      g x = n ∧ g y = n ∧ c ⟨_, h⟩ = a) :
    Realize (SetModel.E (M := N)) Fin.elim0 Q := by
  intro w hw A hA V Eg hG h1 h2
  have hw : w = omega N := (rd_isOmega _ _).1 hw
  subst hw
  obtain ⟨⟨h3, h4, _⟩, h5, h6⟩ := (rd_isOmegaOne _ _ _).1 hA
  have h3 : ∀ x y, x ε A → y ε x → y ε A := (rd_transitiveSet _ _).1 h3
  obtain ⟨h7, h8, h9⟩ := (rd_membershipLinear _ _).1 h4
  have h8 : ∀ x y z, x ε A → y ε A → z ε A → x ε y → y ε z → x ε z := h8
  have h9 : ∀ x y, x ε A → y ε A → x = y ∨ x ε y ∨ y ε x := h9
  have h5 : ¬ Inj A (omega N) := h5
  have h6 : ∀ x, x ε A → Inj x (omega N) := h6
  have hG : ∀ p, p ε Eg → ∃ x, x ε V ∧ ∃ y, y ε V ∧ x ≠ y ∧ p = upair x y := (rd_isGraph _ _ _).1 hG
  obtain ⟨f, hf, hfp⟩ : ∃ f, IsMap f V A ∧ ∀ x, x ε V → ∀ y, y ε V → upair x y ε Eg → ¬ ∃ z, pr x z ε f ∧ pr y z ε f :=
    (rd_colorable _ _ _ _).1 h1
  have h2 : ¬ ∃ f, IsMap f V (omega N) ∧ ∀ x, x ε V → ∀ y, y ε V → upair x y ε Eg → ¬ ∃ z, pr x z ε f ∧ pr y z ε f :=
    fun h => h2 ((rd_colorable _ _ _ _).2 h)
  have hwo : WO N (fun x y : El A => x.1 ε y.1) := {
    df := by fun_prop
    irrefl := fun x => mem_irrefl _
    trans := fun {x y z} h h' => h8 _ _ _ x.2 y.2 z.2 h h'
    tri := fun x y => by
      rcases h9 _ _ x.2 y.2 with h | h | h
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    min := fun {p} hp hne => by
      obtain ⟨a, ha⟩ := hne
      obtain ⟨_, hy, h'⟩ := foundation' (x := compr (M := N) p) ⟨_, (cd_mem_compr hp).2 ha⟩
      obtain ⟨b, rfl, hb⟩ := (mem_compr hp).1 hy
      exact ⟨b, hb, fun d hd h => h' _ h ((cd_mem_compr hp).2 hd)⟩ }
  obtain ⟨f', hf', hff⟩ := isMap_fn hf
  obtain ⟨c, hc, hc'⟩ := h A V Eg hwo (fun h => h5 (inj_iff.2 h)) (fun x => inj_iff.1 (h6 x.1 x.2)) h3 (fun p hp => by
      obtain ⟨x, hx, y, hy, hxy, e⟩ := hG p hp
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy (congrArg Subtype.val h), e⟩) f' hf' (fun x y hxy e =>
      hfp x.1 x.2 y.1 y.2 hxy ⟨_, (hff x _).2 rfl, (hff y _).2 (congrArg Subtype.val e)⟩) (by
      rintro ⟨k, hk, hk'⟩
      obtain ⟨F, hF, hF'⟩ := exists_isMap (D := V) (R := omega N) hk
      refine h2 ⟨F, hF, fun x hx y hy hxy ⟨z, h, h'⟩ => hk' ⟨x, hx⟩ ⟨y, hy⟩ hxy (Subtype.ext ?_)⟩
      exact ((hF' ⟨x, hx⟩ z).1 h).symm.trans ((hF' ⟨y, hy⟩ z).1 h'))
  obtain ⟨C, hC, hC'⟩ := exists_isMap hc
  refine ⟨C, (rd_mapsTo' _ _ _ _).2 hC, fun g hg => ?_⟩
  have hg : IsMap g V (omega N) := (rd_mapsTo' _ _ _ _).1 hg
  obtain ⟨g', hg', hgg⟩ := isMap_fn hg
  obtain ⟨n, hn⟩ := hc' g' hg'
  refine (rd_bEx _ _ _).2 ⟨n.1, n.2, (rd_bAll _ _ _).2 fun a ha => ?_⟩
  have ha : a ε A := ha
  obtain ⟨x, y, hxy, h10, h11, h12⟩ := hn ⟨a, ha⟩
  rw [realize_rename]
  have e : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 (omega N) : Fin 1 → N) A :
    Fin 2 → N) V : Fin 3 → N) Eg : Fin 4 → N) C : Fin 5 → N) g : Fin 6 → N) n.1 : Fin 7 → N) a : Fin 8 → N) ∘
      ![2, 3, 4, 5, 6, 7] = ![V, Eg, C, g, n.1, a] := by
    funext i; fin_cases i <;> rfl
  rw [e]
  exact (rd_spans _ _ _ _ _ _).2 ⟨x.1, x.2, y.1, y.2, _, hxy, rfl, (hgg x _).2 (congrArg Subtype.val h10.symm),
    (hgg y _).2 (congrArg Subtype.val h11.symm), (hC' ⟨_, hxy⟩ a).2 (congrArg Subtype.val h12.symm)⟩

end
end Positiva
