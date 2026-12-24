module

public import Puente.Tipos

@[expose] public section


/-!
# Sets, internal functions and small types

Audit development (Claude Opus 5.6).
-/

namespace Puente
open OAI.PartitionConsistency

section
variable {M : Type} [SetModel M] {α β γ δ : Type} [Cod M α] [Cod M β] [Cod M γ] [Cod M δ]

/-- The codes of `α` form a set of the model. -/
class Small (M : Type) [SetModel M] (α : Type) [Cod M α] : Prop where
  ex : ∃ A : M, ∀ x, x ε A ↔ ∃ a : α, x = cd a

theorem sep' {p : M → Prop} (hp : Df M p) (A : M) : ∃ B : M, ∀ x, x ε B ↔ x ε A ∧ p x := by
  obtain ⟨B, hB⟩ := exists_sep hp.tr A
  refine ⟨B, fun x => (hB x).trans (and_congr_right fun _ => ?_)⟩
  exact ⟨fun ⟨a, h, h'⟩ => (show x = a from h) ▸ h', fun h => ⟨x, rfl, h⟩⟩

/-- Replacement. -/
theorem repl' {f : α → β} (hf : Df M f) {A : M} (hA : ∀ x, x ε A → ∃ a : α, x = cd a) :
    ∃ B : M, ∀ y, y ε B ↔ ∃ a : α, (cd a : M) ε A ∧ y = cd (f a) := by
  obtain ⟨B, hB⟩ := exists_repl hf A fun x hx => by
    obtain ⟨a, rfl⟩ := hA x hx
    refine ⟨_, ⟨a, rfl, rfl⟩, ?_⟩
    rintro y ⟨b, h, rfl⟩; rw [cd_inj.1 h]
  refine ⟨B, fun y => (hB y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, a, rfl, h⟩; exact ⟨a, hx, h⟩
  · rintro ⟨a, h, h'⟩; exact ⟨_, h, a, rfl, h'⟩

/-! ### Comprehension -/

open Classical in
/-- The set of the codes of the members of `p`, when it exists. -/
noncomputable def compr (p : α → Prop) : M :=
  if h : ∃ A : M, ∀ x, x ε A ↔ ∃ a, x = cd a ∧ p a then h.choose else emp

theorem mem_compr' {p : α → Prop} (h : ∃ A : M, ∀ x, x ε A ↔ ∃ a, x = cd a ∧ p a) {x : M} :
    x ε compr p ↔ ∃ a, x = cd a ∧ p a := by
  unfold compr; rw [dite_eq_left h]; exact h.choose_spec x

/-- A definable predicate bounded by a set defines a set. -/
theorem compr_ex {p : α → Prop} (hp : Df M p) (A : M) (hA : ∀ a, p a → (cd a : M) ε A) :
    ∃ A : M, ∀ x, x ε A ↔ ∃ a, x = cd a ∧ p a := by
  obtain ⟨B, hB⟩ := sep' (M := M) (p := fun x => ∃ a, x = cd a ∧ p a) (by fun_prop) A
  refine ⟨B, fun x => (hB x).trans ⟨And.right, ?_⟩⟩
  rintro ⟨a, rfl, ha⟩; exact ⟨hA a ha, a, rfl, ha⟩

theorem small_ex [Small M α] {p : α → Prop} (hp : Df M p) :
    ∃ A : M, ∀ x, x ε A ↔ ∃ a, x = cd a ∧ p a := by
  obtain ⟨A, hA⟩ := Small.ex (M := M) (α := α)
  exact compr_ex hp A fun a _ => (hA _).2 ⟨a, rfl⟩

theorem mem_compr [Small M α] {p : α → Prop} (hp : Df M p) {x : M} :
    x ε compr p ↔ ∃ a, x = cd a ∧ p a := mem_compr' (small_ex hp)

theorem cd_mem_compr [Small M α] {p : α → Prop} (hp : Df M p) {a : α} : (cd a : M) ε compr p ↔ p a := by
  rw [mem_compr hp]; exact ⟨fun ⟨b, h, h'⟩ => cd_inj.1 h ▸ h', fun h => ⟨a, rfl, h⟩⟩

theorem eq_compr_iff' {p : α → Prop} (h : ∃ A : M, ∀ x, x ε A ↔ ∃ a, x = cd a ∧ p a) {y : M} :
    y = compr p ↔ ∀ x, x ε y ↔ ∃ a, x = cd a ∧ p a :=
  ⟨fun e x => e ▸ mem_compr' h, fun e => set_ext fun x => (e x).trans (mem_compr' h).symm⟩

theorem Df.compr' {p : γ → α → Prop} (hp : Df M (fun z : γ × α => p z.1 z.2))
    (h : ∀ c, ∃ A : M, ∀ x, x ε A ↔ ∃ a, x = cd a ∧ p c a) : Df M (fun c => (Puente.compr (p c) : M)) :=
  Df.of_unique (p := fun c y => ∀ x, x ε y ↔ ∃ a, x = cd a ∧ p c a) (by fun_prop) fun c _ =>
    (eq_compr_iff' (h c)).symm

theorem Df.sec {f : γ → α → β} (hf : Df M (fun z : γ × α => f z.1 z.2)) (c : γ) : Df M (f c) :=
  hf.comp (f := fun a => (c, a)) (by fun_prop)

@[fun_prop] theorem Df.compr [Small M α] {p : γ → α → Prop} (hp : Df M (fun z : γ × α => p z.1 z.2)) :
    Df M (fun c => (Puente.compr (p c) : M)) := Df.compr' hp fun c => small_ex (hp.sec c)

/-- The image of a small type under a definable map is a set. -/
theorem image_ex [Small M α] {f : α → β} (hf : Df M f) :
    ∃ A : M, ∀ x, x ε A ↔ ∃ b, x = cd b ∧ ∃ a, b = f a := by
  obtain ⟨A, hA⟩ := Small.ex (M := M) (α := α)
  obtain ⟨B, hB⟩ := repl' hf fun x hx => (hA x).1 hx
  refine ⟨B, fun x => (hB x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨a, _, rfl⟩; exact ⟨_, rfl, a, rfl⟩
  · rintro ⟨_, rfl, a, rfl⟩; exact ⟨a, (hA _).2 ⟨a, rfl⟩, rfl⟩

/-- The set of the values of `f`. -/
noncomputable def img (f : α → β) : M := compr (fun b => ∃ a, b = f a)

theorem mem_img [Small M α] {f : α → β} (hf : Df M f) {x : M} : x ε img f ↔ ∃ a, x = cd (f a) := by
  unfold img; rw [mem_compr' (image_ex hf)]
  exact ⟨fun ⟨_, h, a, h'⟩ => ⟨a, h' ▸ h⟩, fun ⟨a, h⟩ => ⟨_, h, a, rfl⟩⟩

@[fun_prop] theorem Df.img [Small M α] {f : γ → α → β} (hf : Df M (fun z : γ × α => f z.1 z.2)) :
    Df M (fun c => (Puente.img (f c) : M)) :=
  Df.compr' (p := fun c b => ∃ a, b = f c a) (by fun_prop) fun c => image_ex (hf.sec c)

/-! ### Union and power set -/

/-- The union of the members of `x`. -/
noncomputable def sUn (x : M) : M := (exists_union x).choose
theorem mem_sUn {x z : M} : z ε sUn x ↔ ∃ y, y ε x ∧ z ε y := (exists_union x).choose_spec z

/-- The power set. -/
noncomputable def pow (x : M) : M := (exists_power x).choose
theorem mem_pow {x z : M} : z ε pow x ↔ ∀ y, y ε z → y ε x := (exists_power x).choose_spec z

/-- The union of two sets. -/
noncomputable def un (x y : M) : M := sUn (upair x y)
theorem mem_un {x y z : M} : z ε un x y ↔ z ε x ∨ z ε y := by
  unfold un; rw [mem_sUn]
  simp only [mem_upair, or_and_right, exists_or, exists_eq_left]

/-- The set whose only member is `x`. -/
noncomputable def sng (x : M) : M := upair x x
theorem mem_sng {x z : M} : z ε sng x ↔ z = x := by unfold sng; rw [mem_upair, or_self]

@[fun_prop] theorem Df.sUn {f : α → M} (hf : Df M f) : Df M (fun a => Puente.sUn (f a)) :=
  Df.of_unique (p := fun a y => ∀ z, z ε y ↔ ∃ w, w ε f a ∧ z ε w) (by fun_prop) fun _ _ =>
    ⟨fun h => set_ext fun z => (h z).trans mem_sUn.symm, fun h z => h ▸ mem_sUn⟩
@[fun_prop] theorem Df.pow {f : α → M} (hf : Df M f) : Df M (fun a => Puente.pow (f a)) :=
  Df.of_unique (p := fun a y => ∀ z, z ε y ↔ ∀ w, w ε z → w ε f a) (by fun_prop) fun _ _ =>
    ⟨fun h => set_ext fun z => (h z).trans mem_pow.symm, fun h z => h ▸ mem_pow⟩
@[fun_prop] theorem Df.un {f g : α → M} (hf : Df M f) (hg : Df M g) :
    Df M (fun a => Puente.un (f a) (g a)) := by unfold Puente.un; fun_prop
@[fun_prop] theorem Df.sng {f : α → M} (hf : Df M f) : Df M (fun a => Puente.sng (f a)) := by
  unfold Puente.sng; fun_prop

/-! ### Subtypes -/

/-- A definable part of a coded type is coded. -/
noncomputable instance instCodSub {p : α → Prop} [h : Fact (Df M p)] : Cod M {a // p a} where
  code a := cd a.1
  inj _ _ e := Subtype.ext (cd_inj.1 e)
  dom' := h.out.tr.congr fun v => ⟨fun ⟨a, e⟩ => ⟨a.1, e, a.2⟩, fun ⟨a, e, ha⟩ => ⟨⟨a, ha⟩, e⟩⟩

theorem cd_sub {p : α → Prop} [Fact (Df M p)] (a : {a // p a}) : (cd a : M) = cd a.1 := rfl

@[fun_prop] theorem Df.val {p : α → Prop} [Fact (Df M p)] {f : γ → {a // p a}} (hf : Df M f) :
    Df M (fun c => (f c).1) := hf

@[fun_prop] theorem Df.subMk {p : α → Prop} [Fact (Df M p)] {f : γ → α} (hf : Df M f) (h : ∀ c, p (f c)) :
    Df M (fun c => (⟨f c, h c⟩ : {a // p a})) := hf

instance {p : α → Prop} [h : Fact (Df M p)] [Small M α] : Small M {a // p a} where
  ex := by
    obtain ⟨A, hA⟩ := small_ex h.out
    exact ⟨A, fun x => (hA x).trans ⟨fun ⟨a, e, ha⟩ => ⟨⟨a, ha⟩, e⟩, fun ⟨a, e⟩ => ⟨a.1, e, a.2⟩⟩⟩

instance (A : M) : Fact (Df M (fun x : M => x ε A)) := ⟨by fun_prop⟩

/-- The type of the members of the set `A`. -/
abbrev El (A : M) : Type := {x : M // x ε A}

instance (A : M) : Small M (El A) where
  ex := ⟨A, fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨a, e⟩ => e ▸ a.2⟩⟩

/-! ### Small types -/

theorem Small.of_mem (A : M) (h : ∀ a : α, (cd a : M) ε A) : Small M α where
  ex := by
    obtain ⟨B, hB⟩ := compr_ex (M := M) (p := fun _ : α => True) (by fun_prop) A fun a _ => h a
    exact ⟨B, fun x => (hB x).trans (by simp)⟩

/-- The set of all the codes. -/
noncomputable def all (M : Type) [SetModel M] (α : Type) [Cod M α] : M := compr (fun _ : α => True)
theorem mem_all [Small M α] (a : α) : (cd a : M) ε all M α := (cd_mem_compr (by fun_prop)).2 trivial
theorem of_mem_all [Small M α] {x : M} (h : x ε all M α) : ∃ a : α, x = cd a := by
  obtain ⟨a, h, _⟩ := (mem_compr (by fun_prop)).1 h; exact ⟨a, h⟩

instance : Small M Prop := Small.of_mem (upair emp one) fun p => by
  rw [mem_upair]; by_cases h : p
  · exact Or.inr (cd_prop.2 h)
  · exact Or.inl (cd_not h)

theorem Small.of_surj [Small M α] {f : α → β} (hf : Df M f) (h : ∀ b, ∃ a, f a = b) : Small M β where
  ex := by
    obtain ⟨A, hA⟩ := image_ex hf
    exact ⟨A, fun x => (hA x).trans ⟨fun ⟨b, e, _⟩ => ⟨b, e⟩, fun ⟨b, e⟩ => ⟨b, e, (h b).imp fun _ => Eq.symm⟩⟩⟩

theorem Small.of_inj [Small M β] {f : α → β} (hf : Df M f) (h : Function.Injective f) : Small M α where
  ex := by
    obtain ⟨A, hA⟩ := small_ex (M := M) (p := fun b => ∃ a, b = f a) (by fun_prop)
    unfold Df at hf
    obtain ⟨B, hB⟩ := exists_repl (M := M) (R := fun y x => Gr f x y) (by crudo') A fun y hy => by
      obtain ⟨_, rfl, a, rfl⟩ := (hA y).1 hy
      refine ⟨cd a, ⟨a, rfl, rfl⟩, ?_⟩
      rintro x ⟨a', rfl, e⟩; rw [h (cd_inj.1 e)]
    refine ⟨B, fun x => (hB x).trans ⟨?_, ?_⟩⟩
    · rintro ⟨_, _, a, e, _⟩; exact ⟨a, e⟩
    · rintro ⟨a, rfl⟩; exact ⟨cd (f a), (hA _).2 ⟨_, rfl, a, rfl⟩, a, rfl, rfl⟩

/-- A union of sets indexed by a small type. -/
theorem iUnion_ex [Small M α] {f : α → M} (hf : Df M f) : ∃ B : M, ∀ x, x ε B ↔ ∃ a, x ε f a := by
  refine ⟨sUn (img f), fun x => ?_⟩
  rw [mem_sUn]
  constructor
  · rintro ⟨_, h, hx⟩
    obtain ⟨a, rfl⟩ := (mem_img hf).1 h
    exact ⟨a, hx⟩
  · rintro ⟨a, hx⟩; exact ⟨_, (mem_img hf).2 ⟨a, rfl⟩, hx⟩

instance [Small M α] [Small M β] : Small M (α × β) := by
  obtain ⟨B, hB⟩ := iUnion_ex (M := M) (α := α) (f := fun a => img (fun b : β => (a, b))) (by fun_prop)
  exact Small.of_mem B fun z => (hB _).2 ⟨z.1, (mem_img (by fun_prop)).2 ⟨z.2, rfl⟩⟩

end
end Puente
