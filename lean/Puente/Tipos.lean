module

public import Puente.Lectura

@[expose] public section


/-!
# Internal types and definable maps

Audit development (Claude Opus 5.6). Let `M` be a model of ZFC, possibly ill founded. A Lean
type `α` with `[Cod M α]` is coded by a definable class of `M`; `Df M f` says that the map `f` between
coded types is definable with parameters. `fun_prop` proves the definability of composite maps and
relations, so that arguments inside `M` can be written as ordinary mathematics.
-/

namespace Puente
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula

section Pairs
variable {M : Type} [SetModel M]

/-- The empty set of the model. -/
noncomputable def emp : M := exists_empty.choose
theorem not_mem_emp (x : M) : ¬ x ε (emp : M) := (exists_empty (M := M)).choose_spec x

/-- The unordered pair. -/
noncomputable def upair (x y : M) : M := (exists_pairing x y).choose
theorem mem_upair {x y z : M} : z ε upair x y ↔ z = x ∨ z = y := (exists_pairing x y).choose_spec z

theorem eq_upair_iff {p x y : M} : p = upair x y ↔ ∀ z, z ε p ↔ z = x ∨ z = y :=
  ⟨fun h z => h ▸ mem_upair, fun h => set_ext fun z => (h z).trans mem_upair.symm⟩

/-- The Kuratowski pair. -/
noncomputable def pr (x y : M) : M := upair (upair x x) (upair x y)

theorem isPr_iff {p x y : M} : IsPr SetModel.E p x y ↔ p = pr x y := by
  constructor
  · rintro ⟨a, b, ha, hb, hp⟩
    have ha' : a = upair x x := eq_upair_iff.2 fun z => by rw [ha z, or_self]
    have hb' : b = upair x y := eq_upair_iff.2 hb
    subst ha'; subst hb'
    exact eq_upair_iff.2 hp
  · rintro rfl
    exact ⟨_, _, fun z => by rw [mem_upair, or_self], fun z => mem_upair, fun z => mem_upair⟩

theorem pr_inj {x y x' y' : M} : pr x y = pr x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    have h1 : ∀ z, (z = upair x x ∨ z = upair x y) ↔ z = upair x' x' ∨ z = upair x' y' := fun z => by
      rw [← mem_upair, ← mem_upair]; unfold pr at h; rw [h]
    have hx : x = x' := by
      rcases (h1 _).1 (Or.inl rfl) with h2 | h2
      · have := (eq_upair_iff.1 h2 x).1 (mem_upair.2 (Or.inl rfl)); tauto
      · have h3 : x' ε upair x x := h2 ▸ mem_upair.2 (Or.inl rfl)
        have h4 := mem_upair.1 h3
        tauto
    subst hx
    refine ⟨rfl, ?_⟩
    have k1 : y = x ∨ y = y' := by
      rcases (h1 _).1 (Or.inr rfl) with h2 | h2
      · have : y ε upair x x := h2 ▸ mem_upair.2 (Or.inr rfl)
        exact Or.inl (by simpa using mem_upair.1 this)
      · have : y ε upair x y' := h2 ▸ mem_upair.2 (Or.inr rfl)
        exact mem_upair.1 this
    have k2 : y' = x ∨ y' = y := by
      rcases (h1 _).2 (Or.inr rfl) with h2 | h2
      · have : y' ε upair x x := h2 ▸ mem_upair.2 (Or.inr rfl)
        exact Or.inl (by simpa using mem_upair.1 this)
      · have : y' ε upair x y := h2 ▸ mem_upair.2 (Or.inr rfl)
        exact mem_upair.1 this
    rcases k1 with k1 | k1
    · rcases k2 with k2 | k2
      · rw [k1, k2]
      · exact k2.symm
    · exact k1
  · rintro ⟨rfl, rfl⟩; rfl

theorem Dt.upair {n : ℕ} (i j k : Fin n) : Dt (fun v : Fin n → M => v i = Puente.upair (v j) (v k)) := by
  refine DefT.congr (R := fun v => ∀ z, z ε v i ↔ z = v j ∨ z = v k) ?_ fun v => eq_upair_iff
  crudo

theorem Dt.pr {n : ℕ} (i j k : Fin n) : Dt (fun v : Fin n → M => v i = Puente.pr (v j) (v k)) := by
  refine DefT.congr (R := fun v => ∃ a b, (∀ z, z ε a ↔ z = v j) ∧ (∀ z, z ε b ↔ z = v j ∨ z = v k) ∧
    ∀ z, z ε v i ↔ z = a ∨ z = b) ?_ fun v => isPr_iff.symm
  crudo

/-- The set that codes the true proposition. -/
noncomputable def one : M := upair emp emp
theorem mem_one {x : M} : x ε one ↔ x = emp := by rw [one, mem_upair, or_self]
theorem emp_ne_one : (emp : M) ≠ one := fun h => not_mem_emp (M := M) emp (by
  have := mem_one.2 (rfl : (emp : M) = emp); rwa [← h] at this)

end Pairs

/-! ## Coded types -/

/-- `α` is coded by a definable class of `M`. -/
class Cod (M : Type) [SetModel M] (α : Type) where
  code : α → M
  inj : Function.Injective code
  dom' : Dt (fun v : Fin 1 → M => ∃ a, v 0 = code a)

section
variable {M : Type} [SetModel M] {α β γ δ : Type} [Cod M α] [Cod M β] [Cod M γ] [Cod M δ]

/-- The code of `a`. -/
abbrev cd (a : α) : M := Cod.code a

theorem cd_inj {a b : α} : (cd a : M) = cd b ↔ a = b := Cod.inj.eq_iff

variable (M) in
/-- The class of the codes. -/
def Dom (α : Type) [Cod M α] (x : M) : Prop := ∃ a : α, x = cd a
/-- The graph of a map, in terms of codes. -/
def Gr (f : α → β) (x y : M) : Prop := ∃ a, x = cd a ∧ y = cd (f a)
/-- The class of the codes of the members of a predicate. -/
def Tr (p : α → Prop) (x : M) : Prop := ∃ a, x = cd a ∧ p a

theorem Dom.def : Dt (fun v : Fin 1 → M => Dom M α (v 0)) := Cod.dom'

/-- `f` is definable over `M`, with parameters. -/
@[fun_prop] def Df (M : Type) [SetModel M] {α β : Type} [Cod M α] [Cod M β] (f : α → β) : Prop :=
  Dt (fun v : Fin 2 → M => Gr f (v 0) (v 1))

/-- Decomposes the definability of relations between codes. -/
macro "crudo'" : tactic => `(tactic| repeat' first
  | exact DefT.mem _ _ | exact DefT.eq _ _ | exact Dt.pr _ _ _ | exact DefT.eqc _ _ | exact DefT.memc _ _
  | exact DefT.false
  | exact DefT.rel1 Dom.def _
  | exact DefT.rel1 (by assumption) _
  | exact DefT.rel2 (by assumption) _ _
  | exact DefT.rel3 (by assumption) _ _ _
  | apply DefT.and | apply DefT.or | apply DefT.iff | apply DefT.not
  | refine DefT.ex ?_ | refine DefT.all ?_ | apply DefT.imp)

noncomputable instance : Cod M M where
  code := id
  inj := Function.injective_id
  dom' := DefT.congr (R := fun v => v 0 = v 0) (DefT.eq _ _) fun v => by simp

theorem cd_self (x : M) : (cd x : M) = x := rfl

noncomputable instance : Cod M (α × β) where
  code z := pr (cd z.1) (cd z.2)
  inj z w h := by
    have := pr_inj.1 h
    exact Prod.ext (cd_inj.1 this.1) (cd_inj.1 this.2)
  dom' := by
    refine DefT.congr (R := fun v => ∃ x y : M, Dom M α x ∧ Dom M β y ∧ v 0 = pr x y) (by crudo') fun v => ?_
    constructor
    · rintro ⟨z, h⟩; exact ⟨_, _, ⟨z.1, rfl⟩, ⟨z.2, rfl⟩, h⟩
    · rintro ⟨_, _, ⟨a, rfl⟩, ⟨b, rfl⟩, h⟩; exact ⟨(a, b), h⟩

theorem cd_pair (a : α) (b : β) : (cd (a, b) : M) = pr (cd a) (cd b) := rfl

open Classical in
/-- The code of a proposition. -/
noncomputable def cdP (p : Prop) : M := if p then one else emp

noncomputable instance : Cod M Prop where
  code := cdP
  inj p q h := by
    by_cases hp : p <;> by_cases hq : q <;> simp [cdP, hp, hq] at h ⊢
    · exact emp_ne_one h.symm
    · exact emp_ne_one h
  dom' := by
    refine DefT.congr (R := fun v => v 0 = one ∨ v 0 = emp) (by crudo') fun v => ?_
    constructor
    · rintro ⟨p, h⟩; by_cases hp : p <;> simp [cdP, hp] at h <;> tauto
    · rintro (h | h)
      · exact ⟨True, by simp [cdP, h]⟩
      · exact ⟨False, by simp [cdP, h]⟩

theorem cd_prop {p : Prop} : ((cd p : M) = one ↔ p) := by
  change cdP p = one ↔ p
  by_cases hp : p <;> simp [cdP, hp, emp_ne_one]

theorem cd_not {p : Prop} (hp : ¬ p) : (cd p : M) = emp := by
  change cdP p = emp
  simp [cdP, hp]

theorem cd_true : (cd True : M) = one := cd_prop.2 trivial

theorem df_iff {f : α → β} : Df M f ↔ Dt (fun v : Fin 2 → M => Gr f (v 0) (v 1)) := Iff.rfl

theorem df_prop {p : α → Prop} : Df M p ↔ Dt (fun v : Fin 1 → M => Tr p (v 0)) := by
  constructor
  · intro h
    refine DefT.congr (R := fun v : Fin 1 → M => ∃ y : M, y = one ∧ Gr p (v 0) y) (by crudo') fun v => ?_
    constructor
    · rintro ⟨a, ha, hp⟩; exact ⟨_, rfl, a, ha, (cd_prop.2 hp).symm⟩
    · rintro ⟨_, rfl, a, ha, hp⟩; exact ⟨a, ha, cd_prop.1 hp.symm⟩
  · intro h
    refine DefT.congr (R := fun v : Fin 2 → M => (Tr p (v 0) ∧ v 1 = one) ∨
      (Dom M α (v 0) ∧ ¬ Tr p (v 0) ∧ v 1 = emp)) (by crudo') fun v => ?_
    constructor
    · rintro ⟨a, ha, hp⟩
      by_cases h : p a
      · exact Or.inl ⟨⟨a, ha, h⟩, hp.trans (cd_prop.2 h)⟩
      · refine Or.inr ⟨⟨a, ha⟩, ?_, hp.trans ?_⟩
        · rintro ⟨b, hb, h'⟩; exact h (cd_inj.1 (ha.symm.trans hb) ▸ h')
        · exact cd_not h
    · rintro (⟨⟨a, ha, h⟩, h1⟩ | ⟨⟨a, ha⟩, h, h1⟩)
      · exact ⟨a, ha, h1.trans (cd_prop.2 h).symm⟩
      · have : ¬ p a := fun h' => h ⟨a, ha, h'⟩
        exact ⟨a, ha, h1.trans (cd_not this).symm⟩

theorem Df.tr {p : α → Prop} (h : Df M p) : Dt (fun v : Fin 1 → M => Tr p (v 0)) := df_prop.1 h

/-! ### Closure properties -/

@[fun_prop] theorem Df.id : Df M (fun a : α => a) := by
  refine DefT.congr (R := fun v : Fin 2 → M => Dom M α (v 0) ∧ v 1 = v 0) (by crudo') fun v => ?_
  exact ⟨fun ⟨a, h, h'⟩ => ⟨⟨a, h⟩, h'.trans h.symm⟩, fun ⟨⟨a, h⟩, h'⟩ => ⟨a, h, h'.trans h⟩⟩

@[fun_prop] theorem Df.const (b : β) : Df M (fun _ : α => b) := by
  refine DefT.congr (R := fun v : Fin 2 → M => Dom M α (v 0) ∧ v 1 = cd b) (by crudo') fun v => ?_
  exact ⟨fun ⟨a, h, h'⟩ => ⟨⟨a, h⟩, h'⟩, fun ⟨⟨a, h⟩, h'⟩ => ⟨a, h, h'⟩⟩

@[fun_prop] theorem Df.comp {g : β → γ} {f : α → β} (hg : Df M g) (hf : Df M f) :
    Df M (fun a => g (f a)) := by
  unfold Df at hg hf
  refine DefT.congr (R := fun v : Fin 2 → M => ∃ y, Gr f (v 0) y ∧ Gr g y (v 1)) (by crudo') fun v => ?_
  constructor
  · rintro ⟨a, h, h'⟩; exact ⟨_, ⟨a, h, rfl⟩, f a, rfl, h'⟩
  · rintro ⟨_, ⟨a, h, rfl⟩, b, hb, h'⟩
    exact ⟨a, h, by rw [h']; exact congrArg (fun x => cd (g x)) (cd_inj.1 hb).symm⟩

@[fun_prop] theorem Df.pair {f : α → β} {g : α → γ} (hf : Df M f) (hg : Df M g) :
    Df M (fun a => (f a, g a)) := by
  unfold Df at hg hf
  refine DefT.congr (R := fun v : Fin 2 → M => ∃ y z, Gr f (v 0) y ∧ Gr g (v 0) z ∧ v 1 = pr y z)
    (by crudo') fun v => ?_
  constructor
  · rintro ⟨a, h, h'⟩; exact ⟨_, _, ⟨a, h, rfl⟩, ⟨a, h, rfl⟩, h'⟩
  · rintro ⟨_, _, ⟨a, h, rfl⟩, ⟨b, hb, rfl⟩, h'⟩
    cases cd_inj.1 (h.symm.trans hb)
    exact ⟨a, h, h'⟩

theorem Df.fst' : Df M (fun z : α × β => z.1) := by
  refine DefT.congr (R := fun v : Fin 2 → M => ∃ y z, Dom M α y ∧ Dom M β z ∧ v 0 = pr y z ∧ v 1 = y)
    (by crudo') fun v => ?_
  constructor
  · rintro ⟨z, h, h'⟩; exact ⟨_, _, ⟨z.1, rfl⟩, ⟨z.2, rfl⟩, h, h'⟩
  · rintro ⟨_, _, ⟨a, rfl⟩, ⟨b, rfl⟩, h, h'⟩; exact ⟨(a, b), h, h'⟩

theorem Df.snd' : Df M (fun z : α × β => z.2) := by
  refine DefT.congr (R := fun v : Fin 2 → M => ∃ y z, Dom M α y ∧ Dom M β z ∧ v 0 = pr y z ∧ v 1 = z)
    (by crudo') fun v => ?_
  constructor
  · rintro ⟨z, h, h'⟩; exact ⟨_, _, ⟨z.1, rfl⟩, ⟨z.2, rfl⟩, h, h'⟩
  · rintro ⟨_, _, ⟨a, rfl⟩, ⟨b, rfl⟩, h, h'⟩; exact ⟨(a, b), h, h'⟩

@[fun_prop] theorem Df.fst {f : α → β × γ} (hf : Df M f) : Df M (fun a => (f a).1) := Df.fst'.comp hf
@[fun_prop] theorem Df.snd {f : α → β × γ} (hf : Df M f) : Df M (fun a => (f a).2) := Df.snd'.comp hf

@[fun_prop] theorem Df.and {p q : α → Prop} (hp : Df M p) (hq : Df M q) : Df M (fun a => p a ∧ q a) := by
  have hp := hp.tr; have hq := hq.tr
  refine df_prop.2 (DefT.congr (R := fun v : Fin 1 → M => Tr p (v 0) ∧ Tr q (v 0)) (by crudo') fun v => ?_)
  constructor
  · rintro ⟨a, h, h1, h2⟩; exact ⟨⟨a, h, h1⟩, a, h, h2⟩
  · rintro ⟨⟨a, h, h1⟩, b, hb, h2⟩
    cases cd_inj.1 (h.symm.trans hb)
    exact ⟨a, h, h1, h2⟩

@[fun_prop] theorem Df.not {p : α → Prop} (hp : Df M p) : Df M (fun a => ¬ p a) := by
  have hp := hp.tr
  refine df_prop.2 (DefT.congr (R := fun v : Fin 1 → M => Dom M α (v 0) ∧ ¬ Tr p (v 0)) (by crudo')
    fun v => ?_)
  constructor
  · rintro ⟨a, h, h1⟩
    refine ⟨⟨a, h⟩, ?_⟩
    rintro ⟨b, hb, h2⟩
    exact h1 (cd_inj.1 (h.symm.trans hb) ▸ h2)
  · rintro ⟨⟨a, h⟩, h1⟩; exact ⟨a, h, fun h2 => h1 ⟨a, h, h2⟩⟩

theorem Df.congr {f g : α → β} (hf : Df M f) (h : ∀ a, g a = f a) : Df M g := by
  rwa [show g = f from funext h]

theorem Df.congrP {p q : α → Prop} (hf : Df M p) (h : ∀ a, q a ↔ p a) : Df M q :=
  hf.congr fun a => propext (h a)

@[fun_prop] theorem Df.or {p q : α → Prop} (hp : Df M p) (hq : Df M q) : Df M (fun a => p a ∨ q a) :=
  (hp.not.and hq.not).not.congrP fun a => by tauto

@[fun_prop] theorem Df.imp {p q : α → Prop} (hp : Df M p) (hq : Df M q) : Df M (fun a => p a → q a) :=
  (hp.not.or hq).congrP fun a => by tauto

@[fun_prop] theorem Df.iff {p q : α → Prop} (hp : Df M p) (hq : Df M q) : Df M (fun a => p a ↔ q a) :=
  ((hp.imp hq).and (hq.imp hp)).congrP fun a => iff_def

@[fun_prop] theorem Df.ex {p : α → β → Prop} (hp : Df M (fun z : α × β => p z.1 z.2)) :
    Df M (fun a => ∃ b, p a b) := by
  have hp := hp.tr
  refine df_prop.2 (DefT.congr (R := fun v : Fin 1 → M => ∃ y z, z = pr (v 0) y ∧
    Tr (fun z : α × β => p z.1 z.2) z) (by crudo') fun v => ?_)
  constructor
  · rintro ⟨a, h, b, h1⟩; exact ⟨cd b, _, rfl, (a, b), by rw [h, cd_pair], h1⟩
  · rintro ⟨y, _, rfl, ⟨a, b⟩, h, h1⟩
    rw [cd_pair, pr_inj] at h
    exact ⟨a, h.1, b, h1⟩

@[fun_prop] theorem Df.all {p : α → β → Prop} (hp : Df M (fun z : α × β => p z.1 z.2)) :
    Df M (fun a => ∀ b, p a b) :=
  (Df.ex (p := fun a b => ¬ p a b) hp.not).not.congrP fun a => by simp

@[fun_prop] theorem Df.eq {f g : α → β} (hf : Df M f) (hg : Df M g) : Df M (fun a => f a = g a) := by
  have hf' := hf; have hg' := hg
  unfold Df at hf' hg'
  refine df_prop.2 (DefT.congr (R := fun v : Fin 1 → M => ∃ y, Gr f (v 0) y ∧ Gr g (v 0) y) (by crudo')
    fun v => ?_)
  constructor
  · rintro ⟨a, h, h1⟩; exact ⟨_, ⟨a, h, rfl⟩, a, h, by rw [h1]⟩
  · rintro ⟨_, ⟨a, h, rfl⟩, b, hb, h1⟩
    cases cd_inj.1 (h.symm.trans hb)
    exact ⟨a, h, cd_inj.1 h1⟩

theorem Df.ne {f g : α → β} (hf : Df M f) (hg : Df M g) : Df M (fun a => f a ≠ g a) := (hf.eq hg).not

@[fun_prop] theorem Df.mem {f g : α → M} (hf : Df M f) (hg : Df M g) : Df M (fun a => f a ε g a) := by
  have hf' := hf; have hg' := hg
  unfold Df at hf' hg'
  refine df_prop.2 (DefT.congr (R := fun v : Fin 1 → M => ∃ y z, Gr f (v 0) y ∧ Gr g (v 0) z ∧ y ε z)
    (by crudo') fun v => ?_)
  constructor
  · rintro ⟨a, h, h1⟩; exact ⟨_, _, ⟨a, h, rfl⟩, ⟨a, h, rfl⟩, h1⟩
  · rintro ⟨_, _, ⟨a, h, rfl⟩, ⟨b, hb, rfl⟩, h1⟩
    cases cd_inj.1 (h.symm.trans hb)
    exact ⟨a, h, h1⟩

/-- A map with definable graph is definable. -/
theorem Df.of_graph {f : α → β} (h : Df M (fun z : α × β => z.2 = f z.1)) : Df M f := by
  have h := h.tr
  refine DefT.congr (R := fun v : Fin 2 → M => ∃ p, p = pr (v 0) (v 1) ∧
    Tr (fun z : α × β => z.2 = f z.1) p) (by crudo') fun v => ?_
  constructor
  · rintro ⟨a, h, h'⟩; exact ⟨_, rfl, (a, f a), by rw [h, h', cd_pair], rfl⟩
  · rintro ⟨_, rfl, ⟨a, b⟩, h, h'⟩
    rw [cd_pair, pr_inj] at h
    exact ⟨a, h.1, by rw [h.2]; exact congrArg cd h'⟩

/-- A map defined by a definable description is definable. -/
theorem Df.of_unique {f : α → β} {p : α → β → Prop} (hp : Df M (fun z : α × β => p z.1 z.2))
    (h : ∀ a b, p a b ↔ b = f a) : Df M f :=
  Df.of_graph (hp.congrP fun z => (h z.1 z.2).symm)

@[fun_prop] theorem Df.code {f : α → β} (hf : Df M f) : Df M (fun a => (cd (f a) : M)) := hf

@[fun_prop] theorem Df.ite {p : α → Prop} [DecidablePred p] {f g : α → β} (hp : Df M p) (hf : Df M f)
    (hg : Df M g) : Df M (fun a => if p a then f a else g a) := by
  refine Df.of_unique (p := fun a b => (p a ∧ b = f a) ∨ (¬ p a ∧ b = g a)) (by fun_prop) fun a b => ?_
  by_cases h : p a <;> simp [h]

@[fun_prop] theorem Df.upair {f g : α → M} (hf : Df M f) (hg : Df M g) :
    Df M (fun a => Puente.upair (f a) (g a)) := by
  refine Df.of_unique (p := fun a b => ∀ z, z ε b ↔ z = f a ∨ z = g a) (by fun_prop) fun a b => ?_
  exact eq_upair_iff.symm

@[fun_prop] theorem Df.pr {f g : α → M} (hf : Df M f) (hg : Df M g) :
    Df M (fun a => Puente.pr (f a) (g a)) := by
  unfold Puente.pr; fun_prop

end

example {M : Type} [SetModel M] {α β γ δ : Type} [Cod M α] [Cod M β] [Cod M γ] [Cod M δ]
    (R : α × δ → Prop) (S : δ × γ → Prop) (f : γ → β) (hR : Df M R) (hS : Df M S) (hf : Df M f) :
    Df M (fun z : α × β => ∀ c, (∃ d, R (z.1, d) ∧ S (d, c)) → z.2 = f c) := by fun_prop

end Puente
