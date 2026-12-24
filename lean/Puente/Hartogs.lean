module

public import Puente.Numeros

@[expose] public section


/-!
# Internal injections and a Hartogs-type well-order

Audit development (Claude Opus 5.6). `Emb M α β` says that the model has an injection of `α` into `β`. For
a small type `X` with `X × X ≲ X`, `Hart M X` is a well-order all of whose initial segments are images of `X`, in
which every image of `X` is bounded. For `X = ω` it is the `ω₁` of the model.
-/

namespace Puente
open OAI.PartitionConsistency

section
variable {M : Type} [SetModel M] {α β γ δ : Type} [Cod M α] [Cod M β] [Cod M γ] [Cod M δ]

/-- The model has an injection of `α` into `β`. -/
def Emb (M : Type) [SetModel M] (α β : Type) [Cod M α] [Cod M β] : Prop := ∃ f : α → β, Df M f ∧ Function.Injective f

namespace Emb

theorem refl (α : Type) [Cod M α] : Emb M α α := ⟨fun a => a, by fun_prop, fun _ _ h => h⟩

theorem trans (h : Emb M α β) (h' : Emb M β γ) : Emb M α γ := by
  obtain ⟨f, hf, hf'⟩ := h
  obtain ⟨g, hg, hg'⟩ := h'
  exact ⟨fun a => g (f a), by fun_prop, fun _ _ h => hf' (hg' h)⟩

theorem prod (h : Emb M α β) (h' : Emb M γ δ) : Emb M (α × γ) (β × δ) := by
  obtain ⟨f, hf, hf'⟩ := h
  obtain ⟨g, hg, hg'⟩ := h'
  exact ⟨fun a => (f a.1, g a.2), by fun_prop, fun _ _ h =>
    Prod.ext (hf' (congrArg Prod.fst h)) (hg' (congrArg Prod.snd h))⟩

theorem sub {p : α → Prop} [Fact (Df M p)] : Emb M {a // p a} α := ⟨fun a => a.1, by fun_prop, Subtype.val_injective⟩

/-- Images of subsets. -/
theorem pow [Small M α] [Small M β] (h : Emb M α β) : Emb M (Fn M α Prop) (Fn M β Prop) := by
  obtain ⟨f, hf, hf'⟩ := h
  refine ⟨fun X => ⟨fun b => ∃ a, X a ∧ f a = b, by fun_prop⟩, ?_, fun X Y h => ?_⟩
  · exact Df.lam (by fun_prop) _
  refine Fn.ext' fun a => ?_
  have h1 := congrFun (congrArg Fn.toFun h) (f a)
  have h1 : (∃ a', X a' ∧ f a' = f a) = ∃ a', Y a' ∧ f a' = f a := h1
  have h2 : ∀ Z : Fn M α Prop, (∃ a', Z a' ∧ f a' = f a) ↔ Z a := fun Z =>
    ⟨fun ⟨a', h, e⟩ => hf' e ▸ h, fun h => ⟨a, h, rfl⟩⟩
  exact propext ((h2 X).symm.trans ((iff_of_eq h1).trans (h2 Y)))

/-- A function is determined by its graph. -/
theorem graph [Small M α] [Small M β] : Emb M (Fn M α β) (Fn M (α × β) Prop) := by
  refine ⟨fun F => ⟨fun z => F z.1 = z.2, by fun_prop⟩, ?_, fun F G h => ?_⟩
  · exact Df.lam (by fun_prop) _
  refine Fn.ext' fun a => ?_
  have h1 := congrFun (congrArg Fn.toFun h) (a, F a)
  have h1 : (F a = F a) = (G a = F a) := h1
  exact (h1.mp rfl).symm

/-- Currying. -/
theorem curry [Small M α] [Small M β] : Emb M (Fn M α (Fn M β Prop)) (Fn M (α × β) Prop) := by
  refine ⟨fun F => ⟨fun z => F z.1 z.2, by fun_prop⟩, ?_, fun F G h => ?_⟩
  · exact Df.lam (by fun_prop) _
  exact Fn.ext' fun a => Fn.ext' fun b => congrFun (congrArg Fn.toFun h) (a, b)

theorem sng [Small M α] : Emb M α (Fn M α Prop) := by
  refine ⟨fun a => ⟨fun b => b = a, by fun_prop⟩, ?_, fun a b h => ?_⟩
  · exact Df.lam (by fun_prop) _
  have h1 : (a = a) = (a = b) := congrFun (congrArg Fn.toFun h) a
  exact h1.mp rfl

/-- An injection gives a surjection backwards. -/
theorem surj [Small M β] [hne : Nonempty α] (h : Emb M α β) : ∃ g : β → α, Df M g ∧ Function.Surjective g := by
  obtain ⟨f, hf, hf'⟩ := h
  obtain ⟨g, hg, hg'⟩ := choice (M := M) (α := β) (β := α) (R := fun b a => (∃ a', f a' = b) → f a = b) (by fun_prop)
    fun b => by
      by_cases h : ∃ a', f a' = b
      · exact h.imp fun a ha _ => ha
      · exact ⟨hne.some, fun h' => (h h').elim⟩
  exact ⟨g, hg, fun a => ⟨f a, hf' (hg' (f a) ⟨a, rfl⟩)⟩⟩

end Emb

/-- `α × α ≲ α`, and `α` has two members. -/
structure Sq (M : Type) [SetModel M] (α : Type) [Cod M α] : Prop where
  emb : Emb M (α × α) α
  two : ∃ a b : α, a ≠ b

namespace Sq

theorem ne (h : Sq M α) : Nonempty α := ⟨h.two.choose⟩

theorem le_prod (h : Sq M γ) (h1 : Emb M α γ) (h2 : Emb M β γ) : Emb M (α × β) γ := (h1.prod h2).trans h.emb

theorem prop_le (h : Sq M α) : Emb M Prop α := by
  classical
  obtain ⟨a, b, hab⟩ := h.two
  refine ⟨fun p => if p then a else b, by fun_prop, fun p q h => ?_⟩
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] at h ⊢
  · exact hab h
  · exact hab h.symm

/-- The power set of such a type is another one. -/
theorem pow [Small M α] (h : Sq M α) : Sq M (Fn M α Prop) := by
  obtain ⟨⟨f, hf, hf'⟩, a, b, hab⟩ := h
  constructor
  · refine ⟨fun X => ⟨fun c => (∃ x, X.1 x ∧ c = f (a, x)) ∨ ∃ x, X.2 x ∧ c = f (b, x), by fun_prop⟩,
      ?_, fun X Y h => ?_⟩
    · exact Df.lam (by fun_prop) _
    have h1 : ∀ c, ((∃ x, X.1 x ∧ c = f (a, x)) ∨ ∃ x, X.2 x ∧ c = f (b, x)) ↔
        (∃ x, Y.1 x ∧ c = f (a, x)) ∨ ∃ x, Y.2 x ∧ c = f (b, x) := fun c => iff_of_eq (congrFun (congrArg Fn.toFun h) c)
    have k1 : ∀ (Z : Fn M α Prop × Fn M α Prop) x, ((∃ y, Z.1 y ∧ f (a, x) = f (a, y)) ∨ ∃ y, Z.2 y ∧ f (a, x) = f (b, y)) ↔
        Z.1 x := fun Z x => by
      constructor
      · rintro (⟨y, hy, e⟩ | ⟨y, hy, e⟩)
        · have := congrArg Prod.snd (hf' e); simp only at this; rwa [this]
        · exact (hab (congrArg Prod.fst (hf' e))).elim
      · exact fun h => Or.inl ⟨x, h, rfl⟩
    have k2 : ∀ (Z : Fn M α Prop × Fn M α Prop) x, ((∃ y, Z.1 y ∧ f (b, x) = f (a, y)) ∨ ∃ y, Z.2 y ∧ f (b, x) = f (b, y)) ↔
        Z.2 x := fun Z x => by
      constructor
      · rintro (⟨y, hy, e⟩ | ⟨y, hy, e⟩)
        · exact (hab (congrArg Prod.fst (hf' e)).symm).elim
        · have := congrArg Prod.snd (hf' e); simp only at this; rwa [this]
      · exact fun h => Or.inr ⟨x, h, rfl⟩
    exact Prod.ext (Fn.ext' fun x => propext ((k1 X x).symm.trans ((h1 _).trans (k1 Y x))))
      (Fn.ext' fun x => propext ((k2 X x).symm.trans ((h1 _).trans (k2 Y x))))
  · refine ⟨⟨fun _ => True, by fun_prop⟩, ⟨fun _ => False, by fun_prop⟩, fun h => ?_⟩
    have h1 : True = False := congrFun (congrArg Fn.toFun h) a
    exact h1.mp trivial

theorem om : Sq M (Om M) := by
  constructor
  · obtain ⟨z, hz, hz'⟩ := Om.exists_unpair (M := M)
    obtain ⟨g, hg, hg'⟩ := choice (M := M) (α := Om M × Om M) (β := Om M) (R := fun x n => z n = x) (by fun_prop) hz'
    exact ⟨g, hg, fun x y h => by rw [← hg' x, h, hg' y]⟩
  · exact ⟨Om.succ Om.zero, Om.zero, Om.succ_ne_zero _⟩

end Sq

/-- No map from a type onto its power set. -/
theorem cantor [Small M α] {f : α → Fn M α Prop} (hf : Df M f) : ¬ Function.Surjective f := fun h => by
  obtain ⟨a, ha⟩ := h ⟨fun a => ¬ f a a, by fun_prop⟩
  have h1 : f a a = ¬ f a a := congrFun (congrArg Fn.toFun ha) a
  have h2 : ¬ f a a := fun h => (h1.mp h) h
  exact h2 (h1.mpr h2)

/-! ### The well-order -/

instance {p : α → Prop} [Fact (Df M p)] [LinearOrder α] [h : IWO M α] : IWO M {a // p a} where
  le' := by
    have := h.le'
    exact this.comp (f := fun z : {a // p a} × {a // p a} => (z.1.1, z.2.1)) (by fun_prop)
  min := by
    intro q hq hne
    obtain ⟨b, hb⟩ := hne
    obtain ⟨_, ⟨c, rfl, hc⟩, h'⟩ := h.min (p := fun a => ∃ b : {a // p a}, b.1 = a ∧ q b) (by fun_prop) ⟨b.1, b, rfl, hb⟩
    exact ⟨c, hc, fun b hb => h' b.1 ⟨b, rfl, hb⟩⟩

/-- A well-order all of whose initial segments are images of `X`, and in which every image of `X` is bounded. -/
structure Hart (M : Type) [SetModel M] (X : Type) [Cod M X] [Small M X] where
  /-- the order -/
  T : Type
  [cT : Cod M T]
  [sT : Small M T]
  [lT : LinearOrder T]
  [iT : IWO M T]
  ne : Nonempty T
  cov : ∀ b : T, ∃ e : Fn M X T, ∀ c, c ≤ b → ∃ x, e x = c
  bdd : ∀ f : X → T, Df M f → ∃ b, ∀ x, f x < b
  emb : Emb M T (Fn M X Prop)

theorem exists_hart {X : Type} [Cod M X] [Small M X] (hX : Sq M X) : Nonempty (Hart M X) := by
  classical
  obtain ⟨lt, hlt⟩ := exists_WO (M := M) (α := Fn M X Prop)
  let _ : LinearOrder (Fn M X Prop) := hlt.lin
  have : IWO M (Fn M X Prop) := hlt.iwo
  have hne := hX.ne
  obtain ⟨x₀, x₁, hx⟩ := hX.two
  obtain ⟨z, hz, hz'⟩ := hX.emb.surj
  let q : Fn M X Prop → Prop := fun b => ∃ e : Fn M X (Fn M X Prop), ∀ c, c < b → ∃ x, e x = c
  have hq : Df M q := by simp only [q]; fun_prop
  have : Fact (Df M q) := ⟨hq⟩
  have down : ∀ {b c}, q b → c < b → q c := fun ⟨e, he⟩ hc => ⟨e, fun d hd => he d (hd.trans hc)⟩
  -- the least member
  obtain ⟨m, _, hm⟩ := (inferInstance : IWO M (Fn M X Prop)).min (p := fun _ => True) (by fun_prop) ⟨⟨fun _ => True, by fun_prop⟩, trivial⟩
  have hmq : q m := ⟨⟨fun _ => m, by fun_prop⟩, fun c hc => absurd (hm c trivial) (not_le.2 hc)⟩
  -- covers of the initial segments
  have cov : ∀ b : {b // q b}, ∃ e : Fn M X {b // q b}, ∀ c, c < b → ∃ x, e x = c := by
    rintro ⟨b, e, he⟩
    obtain ⟨g, hg, hg'⟩ := choice (M := M) (α := X) (β := {b // q b})
      (R := fun x t => t.1 = e x ∨ ¬ ∃ t : {b // q b}, t.1 = e x) (by fun_prop) fun x => by
        by_cases h : ∃ t : {b // q b}, t.1 = e x
        · exact h.imp fun t ht => Or.inl ht
        · exact ⟨⟨m, hmq⟩, Or.inr h⟩
    refine ⟨⟨g, hg⟩, fun c hc => ?_⟩
    obtain ⟨x, hx⟩ := he c.1 hc
    exact ⟨x, Subtype.ext (((hg' x).resolve_right fun h => h ⟨c, hx.symm⟩).trans hx)⟩
  refine ⟨⟨{b // q b}, ⟨⟨m, hmq⟩⟩, ?_, ?_, Emb.sub⟩⟩
  · intro b
    obtain ⟨e, he⟩ := cov b
    refine ⟨⟨fun x => if (z x).1 = x₀ then b else e (z x).2, by fun_prop⟩, fun c hc => ?_⟩
    rcases le_iff_lt_or_eq.1 hc with hc | rfl
    · obtain ⟨x, hx'⟩ := he c hc
      obtain ⟨y, hy⟩ := hz' (x₁, x)
      exact ⟨y, by simp [hy, hx.symm, hx']⟩
    · obtain ⟨y, hy⟩ := hz' (x₀, x₀)
      exact ⟨y, by simp [hy]⟩
  · intro f hf
    by_contra hn
    push Not at hn
    -- then the order is an image of `X`
    obtain ⟨E, hE, hE'⟩ := choice (M := M) (α := X) (β := Fn M X {b // q b})
      (R := fun x e => ∀ c, c < f x → ∃ y, e y = c) (by fun_prop) fun x => cov (f x)
    let G : X → {b // q b} := fun x => if (z (z x).2).1 = x₀ then f (z x).1 else E (z x).1 (z (z x).2).2
    have hG : Df M G := by simp only [G]; fun_prop
    have hGs : Function.Surjective G := by
      intro c
      obtain ⟨x, hx'⟩ := hn c
      rcases le_iff_lt_or_eq.1 hx' with h | h
      · obtain ⟨y, hy⟩ := hE' x c h
        obtain ⟨w, hw⟩ := hz' (x₁, y)
        obtain ⟨v, hv⟩ := hz' (x, w)
        exact ⟨v, by simp [G, hv, hw, hx.symm, hy]⟩
      · obtain ⟨w, hw⟩ := hz' (x₀, x₀)
        obtain ⟨v, hv⟩ := hz' (x, w)
        exact ⟨v, by simp [G, hv, hw, h]⟩
    by_cases hall : ∀ b, q b
    · exact cantor (M := M) (f := fun x => (G x).1) (by fun_prop) fun b => by
        obtain ⟨x, hx⟩ := hGs ⟨b, hall b⟩
        exact ⟨x, congrArg Subtype.val hx⟩
    · push Not at hall
      obtain ⟨y, hy, hy'⟩ := (inferInstance : IWO M (Fn M X Prop)).min hq.not hall
      refine hy ⟨⟨fun x => (G x).1, by fun_prop⟩, fun c hc => ?_⟩
      have hcq : q c := by_contra fun h => absurd (hy' c h) (not_le.2 hc)
      obtain ⟨x, hx⟩ := hGs ⟨c, hcq⟩
      exact ⟨x, congrArg Subtype.val hx⟩

end
end Puente
