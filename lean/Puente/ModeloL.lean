module

public import Puente.Operaciones
public import Puente.Extension

@[expose] public section


/-!
# The constructible structure is a model of ZFC

Audit development (Claude Opus 5.6). Separation is proved by induction on the formula, with the nine operations.
No reflection principle is needed: the quantifiers are bounded one by one, by collection in `M`.
-/

namespace Puente
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula OAI.PartitionConsistency.SetLanguage
open OAI.PartitionConsistency.ForcingQuotient

section
variable {M : Type} [SetModel M] {γ : Type} [Cod M γ]

/-! ## Tuples -/

variable (M) in
/-- An arbitrary ordinal. -/
noncomputable def o₀ : Od M := Classical.arbitrary _

/-- The code of a tuple. -/
noncomputable def tp : (n : ℕ) → (Fin n → Od M) → Od M
  | 0, _ => o₀ M
  | n + 1, v => pA (tp n (Fin.init v)) (v (Fin.last n))

theorem tp_snoc {n : ℕ} (v : Fin n → Od M) (x : Od M) : tp (n + 1) (Fin.snoc v x) = pA (tp n v) x := by
  simp only [tp, Fin.init_snoc, Fin.snoc_last]

theorem tp_inj : ∀ {n : ℕ} {v w : Fin n → Od M}, tp n v = tp n w → v = w
  | 0, _, _, _ => Subsingleton.elim _ _
  | n + 1, v, w, h => by
    obtain ⟨h1, h2⟩ := pA_inj.1 h
    rw [← Fin.snoc_init_self v, ← Fin.snoc_init_self w, tp_inj h1, h2]

theorem all_snoc {n : ℕ} {v : Fin n → Od M} {x m : Od M} :
    (∀ i, (Fin.snoc v x : Fin (n + 1) → Od M) i < m) ↔ (∀ i, v i < m) ∧ x < m := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h i.castSucc, by simpa using h (Fin.last n)⟩
  · rintro ⟨h1, h2⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using h2
    · simpa using h1 j

open Classical in
/-- The first component of a pair. -/
noncomputable def p1 (t : Od M) : Od M := if h : ∃ x y, t = pA x y then h.choose else o₀ M
open Classical in
/-- The second component. -/
noncomputable def p2 (t : Od M) : Od M := if h : ∃ y x, t = pA x y then h.choose else o₀ M

theorem p1_pA (x y : Od M) : p1 (pA x y) = x := by
  have h : ∃ x' y', pA x y = pA x' y' := ⟨x, y, rfl⟩
  unfold p1; rw [dite_eq_left h]
  obtain ⟨y', h'⟩ := h.choose_spec
  exact (pA_inj.1 h').1.symm
theorem p2_pA (x y : Od M) : p2 (pA x y) = y := by
  have h : ∃ y' x', pA x y = pA x' y' := ⟨y, x, rfl⟩
  unfold p2; rw [dite_eq_left h]
  obtain ⟨y', h'⟩ := h.choose_spec
  exact (pA_inj.1 h').2.symm

theorem p1_not {t : Od M} (h : ¬ ∃ x y, t = pA x y) : p1 t = o₀ M := by unfold p1; rw [dite_eq_right h]
theorem p2_not {t : Od M} (h : ¬ ∃ x y, t = pA x y) : p2 t = o₀ M := by
  unfold p2; rw [dite_eq_right fun ⟨y, x, e⟩ => h ⟨x, y, e⟩]

@[fun_prop] theorem Df.p1 {f : γ → Od M} (hf : Df M f) : Df M (fun c => Puente.p1 (f c)) := by
  refine Df.of_unique (p := fun c x => (∃ y, f c = Puente.pA x y) ∨ (¬ ∃ x y, f c = Puente.pA x y) ∧ x = o₀ M)
    (by fun_prop) fun c x => ⟨?_, ?_⟩
  · rintro (⟨y, h⟩ | ⟨h, rfl⟩)
    · rw [h, p1_pA]
    · rw [p1_not h]
  · rintro rfl
    by_cases h : ∃ x y, f c = Puente.pA x y
    · obtain ⟨x, y, h⟩ := h; exact Or.inl ⟨y, by rw [h, p1_pA]⟩
    · exact Or.inr ⟨h, p1_not h⟩
@[fun_prop] theorem Df.p2 {f : γ → Od M} (hf : Df M f) : Df M (fun c => Puente.p2 (f c)) := by
  refine Df.of_unique (p := fun c y => (∃ x, f c = Puente.pA x y) ∨ (¬ ∃ x y, f c = Puente.pA x y) ∧ y = o₀ M)
    (by fun_prop) fun c x => ⟨?_, ?_⟩
  · rintro (⟨y, h⟩ | ⟨h, rfl⟩)
    · rw [h, p2_pA]
    · rw [p2_not h]
  · rintro rfl
    by_cases h : ∃ x y, f c = Puente.pA x y
    · obtain ⟨x, y, h⟩ := h; exact Or.inl ⟨x, by rw [h, p2_pA]⟩
    · exact Or.inr ⟨h, p2_not h⟩

/-- The components of a tuple. -/
noncomputable def ut : (n : ℕ) → Od M → Fin n → Od M
  | 0, _ => Fin.elim0
  | n + 1, t => Fin.snoc (ut n (p1 t)) (p2 t)

theorem ut_tp : ∀ {n : ℕ} (v : Fin n → Od M), ut n (tp n v) = v
  | 0, _ => Subsingleton.elim _ _
  | n + 1, v => by simp only [ut, tp, p1_pA, p2_pA, ut_tp, Fin.snoc_init_self]

theorem Df.ut : ∀ {n : ℕ} (i : Fin n) {f : γ → Od M}, Df M f → Df M (fun c => Puente.ut n (f c) i)
  | 0, i, _, _ => i.elim0
  | n + 1, i, f, hf => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Puente.ut, Fin.snoc_last]; fun_prop
    · simp only [Puente.ut, Fin.snoc_castSucc]; exact Df.ut j (by fun_prop)

theorem Df.realize : ∀ {n : ℕ} (φ : BasicFormula n) {γ : Type} [Cod M γ] {v : γ → Fin n → Od M},
    (∀ i, Df M (fun c => v c i)) → Df M (fun c => φ.Realize EE (v c)) := by
  intro n φ
  induction φ with
  | bot => intro γ _ v _; exact Df.const False
  | mem x y => intro γ _ v hv; exact Df.ee (hv x) (hv y)
  | equal x y => intro γ _ v hv; exact (hv x).eq (hv y)
  | conj p q h1 h2 => intro γ _ v hv; exact (h1 hv).and (h2 hv)
  | neg p h => intro γ _ v hv; exact (h hv).not
  | @ex n p h =>
    intro γ _ v hv
    refine Df.ex (p := fun c x => p.Realize EE (Fin.snoc (v c) x)) ?_
    refine h (γ := γ × Od M) (v := fun z => Fin.snoc (v z.1) z.2) fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; fun_prop
    · simp only [Fin.snoc_castSucc]; exact (hv j).comp Df.fst'

/-! ## Separation -/

theorem cs_tup : ∀ (n : ℕ) (m : Od M), Cs (fun t => ∃ v : Fin n → Od M, (∀ i, v i < m) ∧ t = tp n v)
  | 0, m => (cs_two (o₀ M) (o₀ M)).congr fun w =>
      ⟨fun ⟨_, _, h⟩ => Or.inl h, fun h => ⟨Fin.elim0, fun i => i.elim0, h.elim id id⟩⟩
  | n + 1, m => ((cs_tup n m).prod (cs_lt m)).congr fun t => by
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, _, ⟨Fin.init v, fun i => hv _, rfl⟩, hv (Fin.last n), rfl⟩
    · rintro ⟨_, x, ⟨v, hv, rfl⟩, hx, rfl⟩
      exact ⟨Fin.snoc v x, all_snoc.2 ⟨hv, hx⟩, (tp_snoc v x).symm⟩

theorem cs_proj : ∀ {n : ℕ} (i : Fin n) (m : Od M),
    Cs (fun x => ∃ v : Fin n → Od M, (∀ i, v i < m) ∧ x = pA (tp n v) (v i))
  | 0, i, _ => i.elim0
  | n + 1, i, m => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · refine (((cs_tup n m).prod (cs_lt m)).join (Cs.idd m)).congr fun x => ⟨?_, ?_⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨tp n (Fin.init v), v (Fin.last n), v (Fin.last n), rfl,
          ⟨_, _, ⟨_, fun i => hv _, rfl⟩, hv (Fin.last n), rfl⟩, _, hv (Fin.last n), rfl⟩
      · rintro ⟨u, w, c, rfl, ⟨_, c', ⟨v, hv, rfl⟩, hc, h1⟩, c'', _, h2⟩
        obtain ⟨rfl, rfl⟩ := pA_inj.1 h1
        obtain ⟨rfl, rfl⟩ := pA_inj.1 h2
        exact ⟨Fin.snoc v _, all_snoc.2 ⟨hv, hc⟩, by rw [tp_snoc, Fin.snoc_last]⟩
    · refine ((cs_proj j m).join ((cs_lt m).prod (cs_lt m))).congr fun x => ⟨?_, ?_⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨tp n (Fin.init v), v (Fin.last n), v j.castSucc, rfl, ⟨Fin.init v, fun i => hv _, rfl⟩,
          _, _, hv _, hv _, rfl⟩
      · rintro ⟨u, w, c, rfl, ⟨v, hv, h1⟩, w', c', hw, hc, h2⟩
        obtain ⟨rfl, rfl⟩ := pA_inj.1 h1
        obtain ⟨rfl, rfl⟩ := pA_inj.1 h2
        exact ⟨Fin.snoc v w, all_snoc.2 ⟨hv, hw⟩, by rw [tp_snoc, Fin.snoc_castSucc]⟩

/-- **The relations given by formulas are coded.** -/
theorem cs_formula : ∀ {n : ℕ} (φ : BasicFormula n) (m : Od M),
    Cs (fun t => ∃ v : Fin n → Od M, (∀ i, v i < m) ∧ t = tp n v ∧ φ.Realize EE v) := by
  intro n φ
  induction φ with
  | bot => intro m; exact cs_empty.congr fun t => ⟨fun ⟨_, _, _, h⟩ => h, False.elim⟩
  | @mem n i j =>
    intro m
    refine (((cs_proj i m).comp ((cs_lt m).prod (cs_lt m)).mem).inter (cs_proj j m)).dom.congr fun t => ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl, h⟩
      exact ⟨v j, ⟨_, _, rfl, v i, ⟨v, hv, rfl⟩, ⟨_, _, hv i, hv j, rfl⟩, _, _, rfl, h⟩, v, hv, rfl⟩
    · rintro ⟨w, ⟨u, w', h1, c, ⟨v, hv, h2⟩, _, c', w'', h3, h4⟩, v', hv', h5⟩
      obtain ⟨rfl, rfl⟩ := pA_inj.1 h1
      obtain ⟨rfl, rfl⟩ := pA_inj.1 h2
      obtain ⟨rfl, rfl⟩ := pA_inj.1 h3
      obtain ⟨h6, h7⟩ := pA_inj.1 h5
      obtain rfl := tp_inj h6
      exact ⟨v, hv, rfl, by subst h7; exact h4⟩
  | @equal n i j =>
    intro m
    refine ((cs_proj i m).inter (cs_proj j m)).dom.congr fun t => ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl, h⟩
      exact ⟨v i, ⟨v, hv, rfl⟩, v, hv, by rw [show v i = v j from h]⟩
    · rintro ⟨w, ⟨v, hv, h2⟩, v', hv', h5⟩
      obtain ⟨rfl, rfl⟩ := pA_inj.1 h2
      obtain ⟨h6, h7⟩ := pA_inj.1 h5
      obtain rfl := tp_inj h6
      exact ⟨v, hv, rfl, h7⟩
  | conj p q h1 h2 =>
    intro m
    refine ((h1 m).inter (h2 m)).congr fun t => ⟨?_, ?_⟩
    · rintro ⟨v, hv, h, h3, h4⟩; exact ⟨⟨v, hv, h, h3⟩, v, hv, h, h4⟩
    · rintro ⟨⟨v, hv, rfl, h3⟩, v', hv', h, h4⟩
      obtain rfl := tp_inj h
      exact ⟨v, hv, rfl, h3, h4⟩
  | @neg n p h1 =>
    intro m
    refine ((cs_tup n m).diff (h1 m)).congr fun t => ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl, h⟩
      refine ⟨⟨v, hv, rfl⟩, ?_⟩
      rintro ⟨v', _, h2, h3⟩
      exact h (tp_inj h2 ▸ h3)
    · rintro ⟨⟨v, hv, rfl⟩, h⟩
      exact ⟨v, hv, rfl, fun h2 => h ⟨v, hv, rfl, h2⟩⟩
  | @ex n p ih =>
    intro m
    obtain ⟨c, hc⟩ := cs_tup n m
    obtain ⟨b, hb⟩ := Od.coll (M := M) (α := {t : Od M // t < c})
      (R := fun t x => p.Realize EE (Fin.snoc (ut n t.1) x)) (by
        refine Df.realize p (γ := {t : Od M // t < c} × Od M) (v := fun z => Fin.snoc (ut n z.1.1) z.2) fun i => ?_
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]; fun_prop
        · simp only [Fin.snoc_castSucc]; exact Df.ut j (by fun_prop))
    refine ((cs_tup n m).inter (ih (max m b)).dom).congr fun t => ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl, h⟩
      have h1 : tp n v < c := ((hc _).2 ⟨v, hv, rfl⟩).lt
      obtain ⟨x, h2, h3⟩ := hb ⟨tp n v, h1⟩ (by rw [ut_tp]; exact h)
      rw [ut_tp] at h2
      exact ⟨⟨v, hv, rfl⟩, x, Fin.snoc v x, all_snoc.2 ⟨fun i => (hv i).trans_le (le_max_left _ _),
        h3.trans_le (le_max_right _ _)⟩, (tp_snoc v x).symm, h2⟩
    · rintro ⟨⟨v, hv, rfl⟩, x, w, hw, h1, h2⟩
      rw [← tp_snoc] at h1
      obtain rfl := tp_inj h1
      exact ⟨v, hv, rfl, x, h2⟩

theorem sep_L {n : ℕ} (p : Formula (n + 1)) : Realize (EE (M := M)) Fin.elim0 (separation p) := by
  rw [realize_separation]
  intro w a
  obtain ⟨m₀, hm₀⟩ := Finite.exists_le w
  obtain ⟨m, h1, h2⟩ := Od.gt2 m₀ a
  have hw : ∀ i, w i < m := fun i => (hm₀ i).trans_lt h1
  obtain ⟨y, hy⟩ := ((cs_formula p.toBasic m).inter ((cs_two (tp n w) (tp n w)).prod (Cs.self a))).conv.dom
  refine ⟨y, fun x => (hy x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨c, u, x', ⟨⟨v, hv, h3, h4⟩, u', x'', h5, h6, h7⟩, h8⟩
    obtain ⟨rfl, rfl⟩ := pA_inj.1 h8
    obtain ⟨rfl, rfl⟩ := pA_inj.1 h7
    obtain rfl : c = tp n w := by simpa using h5
    rw [← tp_snoc] at h3
    obtain rfl := tp_inj h3
    exact ⟨h6, (realize_toBasic _ _ _).1 h4⟩
  · rintro ⟨h3, h4⟩
    exact ⟨tp n w, tp n w, x, ⟨⟨Fin.snoc w x, all_snoc.2 ⟨hw, h3.lt.trans h2⟩, (tp_snoc w x).symm,
      (realize_toBasic _ _ _).2 h4⟩, _, _, Or.inl rfl, h3, rfl⟩, rfl⟩

theorem sep_L' {R : Od M → Prop} (hR : DefT EE (fun v : Fin 1 → Od M => R (v 0))) (a : Od M) :
    ∃ b, ∀ x, EE x b ↔ EE x a ∧ R x := sep_of (fun p => sep_L p) hR a

/-! ## The other axioms -/

/-- Bounded classes that are definable in the structure are coded. -/
theorem cs_def {R : Od M → Prop} (hR : DefT EE (fun v : Fin 1 → Od M => R (v 0))) (m : Od M) (hm : ∀ x, R x → x < m) :
    Cs R := by
  obtain ⟨a, ha⟩ := cs_lt m
  obtain ⟨b, hb⟩ := sep_L' hR a
  exact ⟨b, fun x => (hb x).trans ⟨And.right, fun h => ⟨(ha x).2 (hm x h), h⟩⟩⟩

theorem repl_L {n : ℕ} (p : Formula (n + 2)) : Realize (EE (M := M)) Fin.elim0 (replacement p) := by
  rw [realize_replacement]
  intro w a ha
  obtain ⟨b, hb⟩ := Od.coll (M := M) (α := {x : Od M // x < a})
    (R := fun x y => Realize EE (Fin.snoc (Fin.snoc w x.1 : Fin (n + 1) → Od M) y : Fin (n + 2) → Od M) p) (by
      refine (Df.realize p.toBasic (γ := {x : Od M // x < a} × Od M)
        (v := fun z => Fin.snoc (Fin.snoc w z.1.1 : Fin (n + 1) → Od M) z.2) fun i => ?_).congrP
        fun z => (realize_toBasic _ _ _).symm
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; fun_prop
      · simp only [Fin.snoc_castSucc]
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [Fin.snoc_last]; fun_prop
        · simp only [Fin.snoc_castSucc]; fun_prop)
  refine cs_def (R := fun y => ∃ x, EE x a ∧ Realize EE (Fin.snoc (Fin.snoc w x : Fin (n + 1) → Od M) y) p) ?_ b ?_
  · refine DefT.ex (R := fun v x => EE x a ∧
        Realize EE (Fin.snoc (Fin.snoc w x : Fin (n + 1) → Od M) (v 0)) p) ?_
    exact DefT.and (DefT.memc _ _) ((defT_two p w).comp ![1, 0])
  · rintro y ⟨x, hx, hy⟩
    obtain ⟨y₀, _, hu⟩ := ha x hx
    obtain ⟨y', h1, h2⟩ := hb ⟨x, hx.lt⟩ ⟨y, hy⟩
    rw [hu _ hy, ← hu _ h1]; exact h2

theorem union_L (x : Od M) : Cs (fun z => ∃ y, EE y x ∧ EE z y) :=
  cs_def (by crudo) x fun _ ⟨_, h1, h2⟩ => h2.lt.trans h1.lt

theorem power_L (x : Od M) : Cs (fun z => ∀ y, EE y z → EE y x) := by
  obtain ⟨b, hb⟩ := Od.coll (M := M) (α := Fn M {y : Od M // y < x} Prop)
    (R := fun S z => ∀ y, EE y z ↔ ∃ u : {y : Od M // y < x}, u.1 = y ∧ S u) (by fun_prop)
  refine cs_def (by crudo) b fun z hz => ?_
  have h0 : ∀ y, EE y z ↔ ∃ u : {y : Od M // y < x}, u.1 = y ∧ EE u.1 z := fun y =>
    ⟨fun h => ⟨⟨y, (hz y h).lt⟩, rfl, h⟩, fun ⟨u, h1, h2⟩ => h1 ▸ h2⟩
  obtain ⟨z', h1, h2⟩ := hb ⟨fun y => EE y.1 z, by fun_prop⟩ ⟨z, h0⟩
  rwa [show z = z' from EE.ext fun y => (h0 y).trans (h1 y).symm]

theorem infinity_L : ∃ w : Od M, (∃ z, EE z w ∧ ∀ x, ¬ EE x z) ∧
    ∀ x, EE x w → ∃ y, EE y w ∧ ∀ z, EE z y ↔ EE z x ∨ z = x := by
  have hs : ∀ x : Od M, Cs (fun z => EE z x ∨ z = x) := fun x => by
    obtain ⟨m, hm⟩ := Od.gt x
    exact cs_def (by crudo) m fun z hz => hz.elim (fun h => h.lt.trans hm) fun h => h ▸ hm
  choose s hs using hs
  have hd : Df M s := Df.of_unique (p := fun x y => ∀ z, EE z y ↔ EE z x ∨ z = x) (by fun_prop) fun x y =>
    ⟨fun h => EE.ext fun z => (h z).trans (hs x z).symm, fun h => h ▸ hs x⟩
  obtain ⟨e, he⟩ := cs_empty (M := M)
  obtain ⟨m, h1, h2⟩ := Od.exists_closed hd e
  obtain ⟨w, hw⟩ := cs_lt m
  exact ⟨w, ⟨e, (hw e).2 h1, fun x hx => (he x).1 hx⟩, fun x hx => ⟨s x, (hw _).2 (h2 x ((hw x).1 hx)), hs x⟩⟩

theorem choice_L (A : Od M) (hA : ∀ x, EE x A → ∃ y, EE y x) :
    ∃ c, ((∀ p, EE p c → ∃ x y, EE x A ∧ IsPr EE p x y) ∧
      ∀ x, EE x A → ∃ y, (∃ p, EE p c ∧ IsPr EE p x y) ∧
        ∀ z, (∃ p, EE p c ∧ IsPr EE p x z) → z = y) ∧
      ∀ x, EE x A → ∃ y, (∃ p, EE p c ∧ IsPr EE p x y) ∧ EE y x := by
  obtain ⟨r, hr⟩ := ((cs_lt A).prod (cs_lt A)).ord
  have hr' : ∀ {x y}, x < A → y < A → (EE (pA x y) r ↔ x < y) := fun {x y} hx hy => by
    rw [hr]
    constructor
    · rintro ⟨_, u, w, h, h'⟩; obtain ⟨rfl, rfl⟩ := pA_inj.1 h; exact h'
    · exact fun h => ⟨⟨x, y, hx, hy, rfl⟩, x, y, rfl, h⟩
  obtain ⟨b, hb⟩ := Od.bdd (M := M) (α := {u : Od M // u < A} × {u : Od M // u < A}) (f := fun z => pA z.1.1 z.2.1)
    (by fun_prop)
  obtain ⟨c, hc⟩ := cs_def (M := M) (R := fun p => ∃ x y, EE x A ∧ (IsPr EE p x y ∧ (EE y x ∧
    ∀ z, EE z x → ¬ ∃ q, EE q r ∧ IsPr EE q z y))) (by unfold IsPr; crudo) b (by
      rintro p ⟨x, y, h1, h2, h3, _⟩
      rw [isPrA.1 h2]; exact hb (⟨x, h1.lt⟩, ⟨y, h3.lt.trans h1.lt⟩))
  have hc' : ∀ x y, EE (pA x y) c ↔ EE x A ∧ EE y x ∧ ∀ z, EE z x → ¬ z < y := fun x y => by
    rw [hc]
    simp only [isPrA, exists_eq_right]
    constructor
    · rintro ⟨x', y', h1, h2, h3, h4⟩
      obtain ⟨rfl, rfl⟩ := pA_inj.1 h2
      exact ⟨h1, h3, fun z hz h5 => h4 z hz ((hr' (hz.lt.trans h1.lt) (h3.lt.trans h1.lt)).2 h5)⟩
    · rintro ⟨h1, h3, h4⟩
      exact ⟨x, y, h1, rfl, h3, fun z hz h5 => h4 z hz ((hr' (hz.lt.trans h1.lt) (h3.lt.trans h1.lt)).1 h5)⟩
  have ex : ∀ x, EE x A → ∃ y, EE (pA x y) c := fun x hx => by
    obtain ⟨y, h1, h2⟩ := Od.least (M := M) (p := fun y => EE y x) (by fun_prop) (hA x hx)
    exact ⟨y, (hc' x y).2 ⟨hx, h1, fun z hz h3 => h2 z h3 hz⟩⟩
  simp only [isPrA, exists_eq_right]
  refine ⟨c, ⟨fun p hp => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨x, y, h1, h2, _⟩ := (hc p).1 hp
    exact ⟨x, y, h1, isPrA.1 h2⟩
  · obtain ⟨y, hy⟩ := ex x hx
    refine ⟨y, hy, fun z hz => ?_⟩
    obtain ⟨_, h1, h2⟩ := (hc' _ _).1 hy
    obtain ⟨_, h3, h4⟩ := (hc' _ _).1 hz
    exact le_antisymm (not_lt.1 (h4 y h1)) (not_lt.1 (h2 z h3))
  · obtain ⟨y, hy⟩ := ex x hx
    exact ⟨y, hy, ((hc' _ _).1 hy).2.1⟩

/-- **The constructible structure is a model of ZFC.** -/
theorem models_L : Models (EE (M := M)) Erdos1176.Sent.ZFC := by
  rintro φ (hφ | rfl)
  · cases hφ with
    | extensionality =>
      simp only [extensionality, Realize]
      intro x y h
      refine EE.ext fun z => iff_def.2 ?_
      simpa [Fin.snoc, Fin.castPred, Fin.castLT] using h z
    | emptySet =>
      simp only [emptySet, Realize, rd_empty]
      obtain ⟨e, he⟩ := cs_empty (M := M)
      exact ⟨e, fun x => by simpa [Fin.snoc] using he x⟩
    | pairing =>
      simp only [pairing, Realize, rd_unorderedPair]
      intro x y
      exact ⟨uA x y, fun z => by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using mem_uA⟩
    | union =>
      simp only [union, Realize]
      intro x
      obtain ⟨u, hu⟩ := union_L x
      exact ⟨u, fun z => iff_def.1 (by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using hu z)⟩
    | powerSet =>
      simp only [powerSet, Realize, rd_subset]
      intro x
      obtain ⟨u, hu⟩ := power_L x
      exact ⟨u, fun z => iff_def.1 (by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using hu z)⟩
    | infinity =>
      simp only [infinity, Realize, rd_empty, rd_successor]
      obtain ⟨w, ⟨z, h1, h2⟩, h3⟩ := infinity_L (M := M)
      exact ⟨w, ⟨z, by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using h1, fun x => by simpa [Fin.snoc] using h2 x⟩,
        fun x hx => by
          obtain ⟨y, h4, h5⟩ := h3 x (by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using hx)
          exact ⟨y, by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using h4, fun z => by
            simpa [Fin.snoc, Fin.castPred, Fin.castLT] using h5 z⟩⟩
    | foundation =>
      simp only [foundation, Realize, rd_nonempty]
      intro x hx
      obtain ⟨y, h1, h2⟩ := Od.least (M := M) (p := fun y => EE y x) (by fun_prop) (by simpa [Fin.snoc] using hx)
      exact ⟨y, by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using h1, fun z hz => by
        simpa [Fin.snoc, Fin.castPred, Fin.castLT] using
          h2 z (EE.lt (by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using hz))⟩
    | separation p => exact sep_L p
    | replacement p => exact repl_L p
  · simp only [AC, Realize, rd_nonempty, rd_choiceOn, rd_functionOn]
    intro A hA
    obtain ⟨c, hc⟩ := choice_L A (by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using hA)
    exact ⟨c, by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using hc⟩

end
end Puente
