module

public import Puente.Hartogs

@[expose] public section


/-!
# Comparison with a well-order, and squares of infinite sets, internally

Audit development (Claude Opus 5.6). `cmp`: a well-order `α` of the model injects into the small type `β`, or
`β` injects into a proper initial segment of `α`. `hessenberg`: `α × α ≲ α` for the infinite small types.
-/

namespace Puente
open OAI.PartitionConsistency

section
variable {M : Type} [SetModel M] {α β γ δ T : Type} [Cod M α] [Cod M β] [Cod M γ] [Cod M δ] [Cod M T]

/-- A surjection gives an injection backwards. -/
theorem Emb.of_surj [Small M α] {g : β → α} (hg : Df M g) (h : Function.Surjective g) : Emb M α β := by
  obtain ⟨s, hs, hs'⟩ := choice (M := M) (α := α) (β := β) (R := fun a b => g b = a) (by fun_prop) h
  exact ⟨s, hs, fun a a' e => by rw [← hs' a, e, hs' a']⟩

/-- **Comparison.** -/
theorem cmp [Small M α] [Small M β] {r : α → α → Prop} (hr : WO M r) (b₀ : β) :
    Emb M α β ∨ ∃ a, ∃ g : β → α, Df M g ∧ Function.Injective g ∧ ∀ b, r (g b) a := by
  have hrd := hr.df
  obtain ⟨H, hH, hH'⟩ := choice (M := M) (α := α × Fn M α β) (β := β)
    (R := fun z b => (∃ b', ∀ a', r a' z.1 → z.2 a' ≠ b') → ∀ a', r a' z.1 → z.2 a' ≠ b) (by
      have h1 : Df M (fun x : (((α × Fn M α β) × β) × β) × α => r x.2 x.1.1.1.1) :=
        hrd.comp (f := fun x : (((α × Fn M α β) × β) × β) × α => (x.2, x.1.1.1.1)) (by fun_prop)
      have h2 : Df M (fun x : ((α × Fn M α β) × β) × α => r x.2 x.1.1.1) :=
        hrd.comp (f := fun x : ((α × Fn M α β) × β) × α => (x.2, x.1.1.1)) (by fun_prop)
      simp only [ne_eq]; fun_prop) (fun z => by
      by_cases h : ∃ b', ∀ a', r a' z.1 → z.2 a' ≠ b'
      · exact h.imp fun b hb _ => hb
      · exact ⟨b₀, fun h' => (h h').elim⟩)
  obtain ⟨f, hf, h⟩ := hr.rec_ex b₀ (H := fun a F => H (a, F)) (by fun_prop)
  -- `f a` is new whenever this is possible
  have key : ∀ a, (∃ b', ∀ a', r a' a → f a' ≠ b') → ∀ a', r a' a → f a' ≠ f a := by
    intro a hb a' ha'
    obtain ⟨b', hb'⟩ := hb
    obtain ⟨hc, e⟩ := h a
    have e2 : ∀ a', r a' a → cut r b₀ a f a' = f a' := fun a' ha' => by unfold cut; simp [ha']
    have h1 := hH' (a, ⟨cut r b₀ a f, hc⟩) ⟨b', fun a'' h'' => by
      change cut r b₀ a f a'' ≠ b'; rw [e2 a'' h'']; exact hb' a'' h''⟩ a' ha'
    have h1 : cut r b₀ a f a' ≠ H (a, ⟨cut r b₀ a f, hc⟩) := h1
    rw [e2 a' ha'] at h1
    rw [e]; exact h1
  by_cases hall : ∀ a, ∃ b', ∀ a', r a' a → f a' ≠ b'
  · refine Or.inl ⟨f, hf, fun a a' e => ?_⟩
    rcases hr.tri a a' with h1 | h1 | h1
    · exact (key a' (hall a') a h1 e).elim
    · exact h1
    · exact (key a (hall a) a' h1 e.symm).elim
  · push Not at hall
    obtain ⟨a, ha⟩ := hall
    have h1 : Df M (fun x : β × α => r x.2 a) := hrd.comp (f := fun x : β × α => (x.2, a)) (by fun_prop)
    obtain ⟨g, hg, hg'⟩ := choice (M := M) (α := β) (β := α) (R := fun b a' => r a' a ∧ f a' = b) (by fun_prop) ha
    exact Or.inr ⟨a, g, hg, fun b b' e => by rw [← (hg' b).2, e, (hg' b').2], fun b => (hg' b).1⟩

/-- The order pulled back along an injection. -/
theorem WO.pull {s : β → β → Prop} (hs : WO M s) {f : α → β} (hf : Df M f) (hi : Function.Injective f) :
    WO M (fun x y : α => s (f x) (f y)) where
  df := hs.df' (f := fun z : α × α => f z.1) (g := fun z => f z.2) (by fun_prop) (by fun_prop)
  irrefl x := hs.irrefl _
  trans := hs.trans
  tri x y := (hs.tri (f x) (f y)).imp_right fun h => h.imp_left fun h => hi h
  min := by
    intro p hp hne
    obtain ⟨a, ha⟩ := hne
    obtain ⟨_, ⟨c, hc, rfl⟩, h'⟩ := hs.min (p := fun b => ∃ a, p a ∧ f a = b) (by fun_prop) ⟨f a, a, ha, rfl⟩
    exact ⟨c, hc, fun b hb => h' _ ⟨b, hb, rfl⟩⟩

/-- The lexicographic order. -/
theorem WO.lex {r : α → α → Prop} {s : β → β → Prop} (hr : WO M r) (hs : WO M s) :
    WO M (fun x y : α × β => r x.1 y.1 ∨ x.1 = y.1 ∧ s x.2 y.2) where
  df := by
    have h1 := hr.df' (f := fun z : (α × β) × (α × β) => z.1.1) (g := fun z => z.2.1) (by fun_prop) (by fun_prop)
    have h2 := hs.df' (f := fun z : (α × β) × (α × β) => z.1.2) (g := fun z => z.2.2) (by fun_prop) (by fun_prop)
    exact h1.or (Df.and (by fun_prop) h2)
  irrefl x := by
    rintro (h | ⟨_, h⟩)
    · exact hr.irrefl _ h
    · exact hs.irrefl _ h
  trans := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨a'', b''⟩ (h | ⟨e, h⟩) (h' | ⟨e', h'⟩)
    · exact Or.inl (hr.trans h h')
    · exact Or.inl ((show a' = a'' from e') ▸ h)
    · exact Or.inl ((show a = a' from e) ▸ h')
    · exact Or.inr ⟨e.trans e', hs.trans h h'⟩
  tri x y := by
    rcases hr.tri x.1 y.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases hs.tri x.2 y.2 with h' | h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inl (Prod.ext h h'))
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h'⟩))
    · exact Or.inr (Or.inr (Or.inl h))
  min := by
    intro p hp hne
    obtain ⟨x, hx⟩ := hne
    obtain ⟨a, ⟨b, hb⟩, ha⟩ := hr.min (p := fun a => ∃ b, p (a, b)) (by fun_prop) ⟨x.1, x.2, hx⟩
    obtain ⟨b', hb', h'⟩ := hs.min (p := fun b => p (a, b)) (by fun_prop) ⟨b, hb⟩
    refine ⟨(a, b'), hb', ?_⟩
    rintro ⟨c, d⟩ hcd (h | ⟨e, h⟩)
    · exact ha c ⟨d, hcd⟩ h
    · have e : c = a := e
      subst e
      exact h' d hcd h

/-! ## Squares -/

instance segFact [Small M α] [LinearOrder α] [IWO M α] {a : α} : Fact (Df M (fun x : α => x < a)) := ⟨by fun_prop⟩
instance segFact' [Small M α] [LinearOrder α] [IWO M α] {a : α} : Fact (Df M (fun x : α => x ≤ a)) := ⟨by fun_prop⟩

/-- One more point can be added to an infinite initial segment. -/
theorem seg_le [Small M α] [LinearOrder α] [IWO M α] {a : α} {δ : Type} [Cod M δ] (h : Emb M {x : α // x < a} δ)
    (h' : Emb M (Om M) δ) : Emb M {x : α // x ≤ a} (Prop × δ) := by
  classical
  obtain ⟨f, hf, hf'⟩ := h
  obtain ⟨e, _, _⟩ := h'
  let g : {x : α // x ≤ a} → Prop × δ := fun x => if h : x.1 < a then (True, f ⟨x.1, h⟩) else (False, e Om.zero)
  refine ⟨g, ?_, fun x y hxy => ?_⟩
  · refine Df.of_unique (p := fun x y => (∃ z : {x : α // x < a}, z.1 = x.1 ∧ y = (True, f z)) ∨
      (¬ x.1 < a ∧ y = (False, e Om.zero))) (by fun_prop) fun x y => ?_
    simp only [g]
    by_cases h : x.1 < a
    · rw [dite_eq_left h]
      constructor
      · rintro (⟨z, hz, rfl⟩ | ⟨h1, _⟩)
        · rw [show z = ⟨x.1, h⟩ from Subtype.ext hz]
        · exact (h1 h).elim
      · rintro rfl; exact Or.inl ⟨⟨x.1, h⟩, rfl, rfl⟩
    · rw [dite_eq_right h]
      constructor
      · rintro (⟨z, hz, _⟩ | ⟨_, h1⟩)
        · exact (h (hz ▸ z.2)).elim
        · exact h1
      · rintro rfl; exact Or.inr ⟨h, rfl⟩
  · simp only [g] at hxy
    by_cases h : x.1 < a <;> by_cases h1 : y.1 < a
    · rw [dite_eq_left h, dite_eq_left h1] at hxy
      have := hf' (congrArg Prod.snd hxy)
      exact Subtype.ext (congrArg (fun z : {x : α // x < a} => z.1) this)
    · rw [dite_eq_left h, dite_eq_right h1] at hxy
      have : True = False := congrArg Prod.fst hxy
      exact (this ▸ trivial : False).elim
    · rw [dite_eq_right h, dite_eq_left h1] at hxy
      have : False = True := congrArg Prod.fst hxy
      exact (this ▸ trivial : False).elim
    · exact Subtype.ext ((le_antisymm x.2 (not_lt.1 h)).trans (le_antisymm y.2 (not_lt.1 h1)).symm)

/-- The step: if all infinite proper initial segments have the property, then so has the whole order. -/
theorem square_step [Small M α] [LinearOrder α] [IWO M α] (hinf : Emb M (Om M) α)
    (ih : ∀ a : α, Emb M (Om M) {x : α // x < a} → Emb M ({x : α // x < a} × {x : α // x < a}) {x : α // x < a}) :
    Emb M (α × α) α := by
  have hO := Sq.om (M := M)
  by_cases hs : ∃ a : α, Emb M α {x : α // x < a}
  · obtain ⟨a, ha⟩ := hs
    exact ((ha.prod ha).trans (ih a (hinf.trans ha))).trans Emb.sub
  have hw := IWO.wo (M := M) (α := α)
  let μ : α × α → α × α × α := fun z => (max z.1 z.2, z.1, z.2)
  have hμ : Df M μ := by
    have : Df M (fun z : α × α => max z.1 z.2) := by simp only [max_def]; fun_prop
    simp only [μ]; fun_prop
  have hμ' : Function.Injective μ := fun z w h => congrArg Prod.snd h
  have hinf' := hinf
  obtain ⟨e, _, _⟩ := hinf
  rcases cmp ((hw.lex (hw.lex hw)).pull hμ hμ') (e Om.zero) with h | ⟨z₀, g, hg, hg', hz⟩
  · exact h
  let m := max z₀.1 z₀.2
  have hle : ∀ b, (g b).1 ≤ m ∧ (g b).2 ≤ m := fun b => by
    have h1 : max (g b).1 (g b).2 ≤ m := by
      rcases hz b with h | ⟨h, _⟩
      · exact le_of_lt h
      · exact le_of_eq h
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1⟩
  have hαm : Emb M α ({x : α // x ≤ m} × {x : α // x ≤ m}) :=
    ⟨fun b => (⟨(g b).1, (hle b).1⟩, ⟨(g b).2, (hle b).2⟩), by fun_prop, fun b b' h => hg' (Prod.ext
      (congrArg (fun z : {x : α // x ≤ m} × {x : α // x ≤ m} => z.1.1) h)
      (congrArg (fun z : {x : α // x ≤ m} × {x : α // x ≤ m} => z.2.1) h))⟩
  by_cases hm : Emb M (Om M) {x : α // x < m}
  · -- then the whole order is not greater than the segment
    exfalso
    have hq : Sq M {x : α // x < m} := ⟨ih m hm, by
      obtain ⟨f, _, hf'⟩ := hm
      exact ⟨f (Om.succ Om.zero), f Om.zero, fun h => Om.succ_ne_zero _ (hf' h)⟩⟩
    have h1 : Emb M {x : α // x ≤ m} {x : α // x < m} :=
      (seg_le (Emb.refl _) hm).trans (hq.le_prod hq.prop_le (Emb.refl _))
    exact hs ⟨m, hαm.trans (hq.le_prod h1 h1)⟩
  · -- then the order is countable
    have h1 : Emb M {x : α // x < m} (Om M) := by
      by_cases hne : Nonempty {x : α // x < m}
      · rcases cmp (Om.wo (M := M)) hne.some with h | ⟨_, g, hg, hg', _⟩
        · exact (hm h).elim
        · exact ⟨g, hg, hg'⟩
      · have : ∀ x : {x : α // x < m}, False := fun x => hne ⟨x⟩
        refine ⟨fun _ => Om.zero, by fun_prop, fun x => (this x).elim⟩
    have h2 : Emb M {x : α // x ≤ m} (Om M) :=
      (seg_le h1 (Emb.refl _)).trans (hO.le_prod hO.prop_le (Emb.refl _))
    have h3 : Emb M α (Om M) := hαm.trans (hO.le_prod h2 h2)
    exact (hO.le_prod h3 h3).trans hinf'

/-- **Hessenberg's theorem** in the model: `α × α ≲ α` for the infinite small types. -/
theorem hessenberg [Small M α] (hinf : Emb M (Om M) α) : Emb M (α × α) α := by
  obtain ⟨lt, hlt⟩ := exists_WO (M := M) (α := α)
  let _ : LinearOrder α := hlt.lin
  have : IWO M α := hlt.iwo
  let Q : α → Prop := fun a => (∃ e : Fn M (Om M) α, (∀ n m, e n = e m → n = m) ∧ ∀ n, e n < a) →
    ∃ f : Fn M (α × α) α, (∀ x y x' y', x < a → y < a → x' < a → y' < a → f (x, y) = f (x', y') → x = x' ∧ y = y') ∧
      ∀ x y, x < a → y < a → f (x, y) < a
  have hQ : Df M Q := by simp only [Q]; fun_prop
  have fwd : ∀ a, Q a → Emb M (Om M) {x : α // x < a} →
      Emb M ({x : α // x < a} × {x : α // x < a}) {x : α // x < a} := by
    rintro a h ⟨e, he, he'⟩
    obtain ⟨f, h1, h2⟩ := h ⟨⟨fun n => (e n).1, by fun_prop⟩, fun n m h => he' (Subtype.ext h), fun n => (e n).2⟩
    refine ⟨fun z => ⟨f (z.1.1, z.2.1), h2 _ _ z.1.2 z.2.2⟩, by fun_prop, fun z w h => ?_⟩
    obtain ⟨h3, h4⟩ := h1 _ _ _ _ z.1.2 z.2.2 w.1.2 w.2.2 (congrArg (fun x : {x : α // x < a} => x.1) h)
    exact Prod.ext (Subtype.ext h3) (Subtype.ext h4)
  have bwd : ∀ a, (Emb M (Om M) {x : α // x < a} →
      Emb M ({x : α // x < a} × {x : α // x < a}) {x : α // x < a}) → Q a := by
    classical
    rintro a h ⟨e, he, he'⟩
    obtain ⟨f, hf, hf'⟩ := h ⟨fun n => ⟨e n, he' n⟩, by fun_prop, fun n m h => he _ _ (congrArg (fun x : {x : α // x < a} => x.1) h)⟩
    let F : α × α → α := fun z => if h : z.1 < a ∧ z.2 < a then (f (⟨z.1, h.1⟩, ⟨z.2, h.2⟩)).1 else a
    have hF : ∀ x y (hx : x < a) (hy : y < a), F (x, y) = (f (⟨x, hx⟩, ⟨y, hy⟩)).1 := fun x y hx hy => by
      simp only [F]; rw [dite_eq_left ⟨hx, hy⟩]
    have hFd : Df M F := by
      refine Df.of_unique (p := fun z y => (∃ u v : {x : α // x < a}, u.1 = z.1 ∧ v.1 = z.2 ∧ y = (f (u, v)).1) ∨
        (¬ (z.1 < a ∧ z.2 < a) ∧ y = a)) (by fun_prop) ?_
      rintro ⟨x, y⟩ b
      by_cases hc : x < a ∧ y < a
      · rw [hF x y hc.1 hc.2]
        constructor
        · rintro (⟨u, v, h1, h2, rfl⟩ | ⟨h1, _⟩)
          · rw [show u = ⟨x, hc.1⟩ from Subtype.ext h1, show v = ⟨y, hc.2⟩ from Subtype.ext h2]
          · exact (h1 hc).elim
        · rintro rfl; exact Or.inl ⟨⟨x, hc.1⟩, ⟨y, hc.2⟩, rfl, rfl, rfl⟩
      · have : F (x, y) = a := by simp only [F]; rw [dite_eq_right hc]
        rw [this]
        constructor
        · rintro (⟨u, v, h1, h2, _⟩ | ⟨_, h1⟩)
          · exact (hc ⟨(show u.1 = x from h1) ▸ u.2, (show v.1 = y from h2) ▸ v.2⟩).elim
          · exact h1
        · exact fun h1 => Or.inr ⟨hc, h1⟩
    refine ⟨⟨F, hFd⟩, fun x y x' y' hx hy hx' hy' h1 => ?_, fun x y hx hy => ?_⟩
    · have h1 : F (x, y) = F (x', y') := h1
      rw [hF x y hx hy, hF x' y' hx' hy'] at h1
      have h2 := hf' (Subtype.ext h1)
      exact ⟨congrArg (fun z : {x : α // x < a} × {x : α // x < a} => z.1.1) h2,
        congrArg (fun z : {x : α // x < a} × {x : α // x < a} => z.2.1) h2⟩
    · change F (x, y) < a
      rw [hF x y hx hy]; exact (f _).2
  refine square_step hinf fun a => fwd a (IWO.ind hQ (fun a ih => bwd a fun h => square_step h fun b hb => ?_) a)
  -- the segments of a segment
  have e1 : Emb M {y : {x : α // x < a} // y < b} {x : α // x < b.1} :=
    ⟨fun y => ⟨y.1.1, y.2⟩, by fun_prop, fun y z h => Subtype.ext (Subtype.ext (congrArg (fun x : {x : α // x < b.1} => x.1) h))⟩
  have e2 : Emb M {x : α // x < b.1} {y : {x : α // x < a} // y < b} :=
    ⟨fun x => ⟨⟨x.1, x.2.trans b.2⟩, x.2⟩, by fun_prop, fun y z h =>
      Subtype.ext (congrArg (fun x : {y : {x : α // x < a} // y < b} => x.1.1) h)⟩
  exact ((e1.prod e1).trans (fwd b.1 (ih b.1 b.2) (hb.trans e1))).trans e2

/-- An infinite small type satisfies `Sq`. -/
theorem Sq.of_inf [Small M α] (hinf : Emb M (Om M) α) : Sq M α :=
  ⟨hessenberg hinf, by
    obtain ⟨f, _, hf'⟩ := hinf
    exact ⟨f (Om.succ Om.zero), f Om.zero, fun h => Om.succ_ne_zero _ (hf' h)⟩⟩


/-! ## Other orders and injections -/

/-- Falsity is less than truth. -/
theorem WO.prop : WO M (fun p q : Prop => ¬ p ∧ q) where
  df := by fun_prop
  irrefl _ h := h.1 h.2
  trans h h' := ⟨h.1, h'.2⟩
  tri p q := by by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  min := by
    intro p _ hne
    by_cases h : p False
    · exact ⟨False, h, fun _ _ h' => h'.2⟩
    · obtain ⟨q, hq⟩ := hne
      refine ⟨q, hq, fun b hb h' => ?_⟩
      have : b = False := eq_false h'.1
      exact h (this ▸ hb)

theorem WO.sub {r : α → α → Prop} (hr : WO M r) {p : α → Prop} [Fact (Df M p)] :
    WO M (fun x y : {a // p a} => r x.1 y.1) where
  df := hr.df' (f := fun z : {a // p a} × {a // p a} => z.1.1) (g := fun z => z.2.1) (by fun_prop) (by fun_prop)
  irrefl x := hr.irrefl _
  trans := hr.trans
  tri x y := (hr.tri x.1 y.1).imp_right fun h => h.imp_left fun h => Subtype.ext h
  min := by
    intro q hq hne
    obtain ⟨b, hb⟩ := hne
    obtain ⟨_, ⟨c, rfl, hc⟩, h'⟩ := hr.min (p := fun a => ∃ b : {a // p a}, b.1 = a ∧ q b) (by fun_prop) ⟨b.1, b, rfl, hb⟩
    exact ⟨c, hc, fun b hb => h' b.1 ⟨b, rfl, hb⟩⟩

theorem Emb.post [Small M α] (h : Emb M β T) : Emb M (Fn M α β) (Fn M α T) := by
  obtain ⟨f, hf, hf'⟩ := h
  refine ⟨fun F => ⟨fun a => f (F a), by fun_prop⟩, ?_, fun F G h =>
    Fn.ext' fun a => hf' (congrFun (congrArg Fn.toFun h) a)⟩
  exact Df.lam (by fun_prop) _

/-- Functions into a power set. -/
theorem Emb.fn [Small M α] [Small M T] (hT : Sq M T) (hα : Emb M α T) (hβ : Emb M β (Fn M T Prop)) :
    Emb M (Fn M α β) (Fn M T Prop) :=
  ((Emb.post hβ).trans Emb.curry).trans (hT.le_prod hα (Emb.refl T)).pow

end
end Puente
