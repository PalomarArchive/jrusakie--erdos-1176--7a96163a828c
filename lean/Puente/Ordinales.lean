module

public import Puente.Clausula

@[expose] public section


/-!
# The ordinals of a model

Audit development (Claude Opus 5.6). `Od M` is the class of the ordinals of the model, that is, of the
transitive sets of transitive sets. It is a definable well-order, all of whose initial segments are sets, and every
map from a small type into it is bounded.
-/

namespace Puente
open OAI.PartitionConsistency

section
variable {M : Type} [SetModel M]

/-- A transitive set of transitive sets. -/
def On (x : M) : Prop := (∀ y, y ε x → ∀ z, z ε y → z ε x) ∧ ∀ y, y ε x → ∀ z, z ε y → ∀ u, u ε z → u ε y

@[fun_prop] theorem Df.on {γ : Type} [Cod M γ] {f : γ → M} (hf : Df M f) : Df M (fun c => On (f c)) := by
  unfold On; fun_prop

theorem On.mem {x y : M} (hx : On x) (hy : y ε x) : On y :=
  ⟨fun z hz u hu => hx.2 y hy z hz u hu, fun z hz u hu w hw => hx.2 z (hx.1 y hy z hz) u hu w hw⟩

theorem On.tri {a : M} : ∀ b : M, On a → On b → a ε b ∨ a = b ∨ b ε a := by
  refine mem_ind (p := fun a => ∀ b : M, On a → On b → a ε b ∨ a = b ∨ b ε a) (by fun_prop) (fun a iha => ?_) a
  refine mem_ind (p := fun b => On a → On b → a ε b ∨ a = b ∨ b ε a) (by fun_prop) fun b ihb ha hb => ?_
  by_cases h1 : ∃ x, x ε a ∧ ¬ x ε b
  · obtain ⟨x, hx, hxb⟩ := h1
    rcases iha x hx b (ha.mem hx) hb with h | rfl | h
    · exact (hxb h).elim
    · exact Or.inr (Or.inr hx)
    · exact Or.inr (Or.inr (ha.1 x hx b h))
  · by_cases h2 : ∃ x, x ε b ∧ ¬ x ε a
    · obtain ⟨x, hx, hxa⟩ := h2
      rcases ihb x hx ha (hb.mem hx) with h | rfl | h
      · exact Or.inl (hb.1 x hx a h)
      · exact Or.inl hx
      · exact (hxa h).elim
    · push Not at h1 h2
      exact Or.inr (Or.inl (set_ext fun x => ⟨h1 x, h2 x⟩))

instance : Fact (Df M (On (M := M))) := ⟨by fun_prop⟩

variable (M) in
/-- The class of the ordinals of the model. -/
abbrev Od : Type := {x : M // On x}

theorem Od.wo : WO M (fun a b : Od M => a.1 ε b.1) where
  df := by fun_prop
  irrefl a := mem_irrefl _
  trans {a b c} h h' := c.2.1 _ h' _ h
  tri a b := (On.tri b.1 a.2 b.2).imp_right fun h => h.imp_left Subtype.ext
  min := by
    intro p hp ⟨a, ha⟩
    by_contra hn
    push Not at hn
    have key : ∀ x : M, ∀ b : Od M, b.1 = x → ¬ p b := by
      refine mem_ind (p := fun x => ∀ b : Od M, b.1 = x → ¬ p b) (by fun_prop) ?_
      rintro _ ih b rfl hb
      obtain ⟨c, hc, h⟩ := hn b hb
      exact ih c.1 h c rfl hc
    exact key _ a rfl ha

noncomputable instance : LinearOrder (Od M) := Od.wo.lin
instance : IWO M (Od M) := Od.wo.iwo

theorem Od.lt_def {a b : Od M} : a < b ↔ a.1 ε b.1 := Iff.rfl

variable {α β γ : Type} [Cod M α] [Cod M β] [Cod M γ]

@[fun_prop] theorem Df.olt {f g : γ → Od M} (hf : Df M f) (hg : Df M g) : Df M (fun c => f c < g c) := by
  simp only [Od.lt_def]; fun_prop

@[fun_prop] theorem Df.ole {f g : γ → Od M} (hf : Df M f) (hg : Df M g) : Df M (fun c => f c ≤ g c) := by
  simp only [← not_lt]; fun_prop

namespace Od

instance ltFact {b : Od M} : Fact (Df M (fun a : Od M => a < b)) := ⟨by fun_prop⟩
instance leFact {b : Od M} : Fact (Df M (fun a : Od M => a ≤ b)) := ⟨by fun_prop⟩

/-- Any set of ordinals is bounded. -/
theorem bdd_set (B : M) : ∃ b : Od M, ∀ a : Od M, a.1 ε B → a < b := by
  obtain ⟨C, hC⟩ := sep' (M := M) (p := On) (by fun_prop) B
  let U : M := sUn (img (fun x : El C => suc x.1))
  have hd : Df M (fun x : El C => suc x.1) := by fun_prop
  have hU : ∀ z, z ε U ↔ ∃ x, x ε C ∧ (z ε x ∨ z = x) := fun z => by
    simp only [U]
    rw [mem_sUn]
    constructor
    · rintro ⟨y, hy, hz⟩
      obtain ⟨x, rfl⟩ := (mem_img hd).1 hy
      exact ⟨x.1, x.2, mem_suc.1 hz⟩
    · rintro ⟨x, hx, hz⟩
      exact ⟨_, (mem_img hd).2 ⟨⟨x, hx⟩, rfl⟩, mem_suc.2 hz⟩
  have hO : ∀ z, z ε U → On z := fun z hz => by
    obtain ⟨x, hx, h⟩ := (hU z).1 hz
    rcases h with h | rfl
    · exact ((hC x).1 hx).2.mem h
    · exact ((hC _).1 hx).2
  refine ⟨⟨U, fun y hy z hz => ?_, fun y hy z hz u hu => (hO y hy).1 z hz u hu⟩, fun a ha => ?_⟩
  · obtain ⟨x, hx, h⟩ := (hU y).1 hy
    refine (hU z).2 ⟨x, hx, Or.inl ?_⟩
    rcases h with h | rfl
    · exact ((hC x).1 hx).2.1 y h z hz
    · exact hz
  · exact (hU a.1).2 ⟨a.1, (hC _).2 ⟨ha, a.2⟩, Or.inr rfl⟩

/-- The values of a definable map on a small type are bounded. -/
theorem bdd [Small M α] {f : α → Od M} (hf : Df M f) : ∃ b : Od M, ∀ a, f a < b := by
  obtain ⟨b, hb⟩ := bdd_set (img (M := M) f)
  exact ⟨b, fun a => hb (f a) ((mem_img hf (x := (f a).1)).2 ⟨a, rfl⟩)⟩

/-- Bounded witnesses. -/
theorem coll [Small M α] {R : α → Od M → Prop} (hR : Df M (fun z : α × Od M => R z.1 z.2)) :
    ∃ b : Od M, ∀ a, (∃ x, R a x) → ∃ x, R a x ∧ x < b := by
  obtain ⟨B, hB⟩ := collection hR
  obtain ⟨b, hb⟩ := bdd_set B
  exact ⟨b, fun a ha => (hB a ha).imp fun x hx => ⟨hx.1, hb x hx.2⟩⟩

instance : Nonempty (Od M) := ⟨(bdd_set (emp : M)).choose⟩

/-- There is a greater ordinal. -/
theorem gt (a : Od M) : ∃ b, a < b := by
  obtain ⟨b, hb⟩ := bdd_set (sng a.1)
  exact ⟨b, hb a (mem_sng.2 rfl)⟩

instance : NoMaxOrder (Od M) := ⟨gt⟩

instance smallLt {b : Od M} : Small M {a : Od M // a < b} := Small.of_mem b.1 fun a => a.2
instance smallLe {b : Od M} : Small M {a : Od M // a ≤ b} := by
  refine Small.of_mem (suc b.1) fun a => mem_suc.2 ?_
  exact (le_iff_lt_or_eq.1 a.2).imp id fun h => congrArg Subtype.val h

theorem ind {p : Od M → Prop} (hp : Df M p) (h : ∀ a, (∀ b, b < a → p b) → p a) (a : Od M) : p a :=
  IWO.ind hp h a

/-- Least members of nonempty definable classes. -/
theorem least {p : Od M → Prop} (hp : Df M p) (h : ∃ a, p a) : ∃ a, p a ∧ ∀ b, b < a → ¬ p b := by
  obtain ⟨a, ha, h'⟩ := IWO.min (M := M) hp h
  exact ⟨a, ha, fun b hb hpb => absurd (h' b hpb) (not_le.2 hb)⟩

/-- An ordinal closed under a definable map, above a given one. -/
theorem exists_closed {f : Od M → Od M} (hf : Df M f) (a : Od M) : ∃ b, a < b ∧ ∀ x, x < b → f x < b := by
  -- a strict bound of the values up to `x`
  have h1 : ∀ x : Od M, ∃ b, (x < b ∧ ∀ y, y ≤ x → f y < b) ∧ ∀ c, c < b → ¬ (x < c ∧ ∀ y, y ≤ x → f y < c) := fun x => by
    refine least (p := fun b => x < b ∧ ∀ y, y ≤ x → f y < b) (by fun_prop) ?_
    obtain ⟨b, hb⟩ := bdd (M := M) (α := {y : Od M // y ≤ x}) (f := fun y => f y.1) (by fun_prop)
    obtain ⟨c, hc⟩ := gt (max b x)
    exact ⟨c, (le_max_right _ _).trans_lt hc, fun y hy => (hb ⟨y, hy⟩).trans ((le_max_left _ _).trans_lt hc)⟩
  choose h hh1 hh2 using h1
  have hd : Df M h := by
    refine Df.of_unique (p := fun x b => (x < b ∧ ∀ y, y ≤ x → f y < b) ∧
      ∀ c, c < b → ¬ (x < c ∧ ∀ y, y ≤ x → f y < c)) (by fun_prop) fun x b => ⟨fun hb => ?_, fun hb => hb ▸ ⟨hh1 x, hh2 x⟩⟩
    rcases lt_trichotomy b (h x) with h3 | h3 | h3
    · exact (hh2 x b h3 hb.1).elim
    · exact h3
    · exact (hb.2 _ h3 (hh1 x)).elim
  obtain ⟨g, hg, h0, hs⟩ := Om.rec_ex' (M := M) a (F := fun _ y => h y) (by fun_prop)
  obtain ⟨u, hu⟩ := bdd hg
  obtain ⟨b, hb, hb'⟩ := least (p := fun b => ∀ n, g n < b) (by fun_prop) ⟨u, hu⟩
  refine ⟨b, h0 ▸ hb Om.zero, fun x hx => ?_⟩
  have := hb' x hx
  push Not at this
  obtain ⟨n, hn⟩ := this
  exact ((hh1 (g n)).2 x hn).trans (hs n ▸ hb (Om.succ n))

end Od

end
end Puente
