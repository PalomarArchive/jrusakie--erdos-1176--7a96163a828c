import Conjunta

/- C3, revisión adversarial de #1176 (Claude Opus 5.6). La especificación se reescribe aquí desde cero, como
   enunciados sobre una relación binaria cualquiera `E`, sin axiomas de conjuntos ni los lemas de lectura del kit.
   Los teoremas `*_lit` son igualdades por cómputo: la sentencia de primer orden del kit es ese enunciado. -/
namespace C3
/-- Presenta `Eq.refl` sin pasar por el unificador: la igualdad por cómputo la decide solo el núcleo. -/
elab "nucleo_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t ← Lean.instantiateMVars (← g.getType)
  let some (_, a, _) := t.eq? | throwError "no es una igualdad"
  g.assign (← Lean.Meta.mkEqRefl a)
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula Erdos1176.Sent
universe u
section
variable {M : Type u} (E : M → M → Prop)

/-- Doble implicación. -/
def Sii (a b : Prop) : Prop := (a → b) ∧ (b → a)
theorem sii_iff {a b : Prop} : Sii a b ↔ (a ↔ b) := iff_def.symm
def Vacio (a : M) : Prop := ∀ x, ¬ E x a
/-- `b = a ∪ {a}` -/
def Suc (b a : M) : Prop := ∀ z, Sii (E z b) (E z a ∨ z = a)
/-- `p = {x, y}` -/
def Par (p x y : M) : Prop := ∀ z, Sii (E z p) (z = x ∨ z = y)
/-- `p = (x, y)` de Kuratowski -/
def Ord (p x y : M) : Prop := ∃ a b, Par E a x x ∧ Par E b x y ∧ Par E p a b
/-- `f(x) = y`, como pertenencia a la gráfica -/
def Ap (f x y : M) : Prop := ∃ p, E p f ∧ Ord E p x y
def Func (f d : M) : Prop :=
  (∀ p, E p f → ∃ x y, E x d ∧ Ord E p x y) ∧ ∀ x, E x d → ∃ y, Ap E f x y ∧ ∀ z, Ap E f x z → z = y
/-- `f : d → r` -/
def Va (f d r : M) : Prop := Func E f d ∧ ∀ x y, E x d → Ap E f x y → E y r
/-- hay una inyección interna de `a` en `b` -/
def Cabe (a b : M) : Prop :=
  ∃ f, Va E f a b ∧ ∀ x y z, E x a → E y a → Ap E f x z ∧ Ap E f y z → x = y
def Induct (w : M) : Prop := (∃ z, E z w ∧ Vacio E z) ∧ ∀ x, E x w → ∃ y, E y w ∧ Suc E y x
def EsOmega (w : M) : Prop := Induct E w ∧ ∀ z, Induct E z → ∀ x, E x w → E x z
def Ordinal' (a : M) : Prop :=
  (∀ x y, E x a → E y x → E y a) ∧
  ((∀ x, E x a → ¬ E x x) ∧ (∀ x y z, E x a → E y a → E z a → E x y ∧ E y z → E x z) ∧
    ∀ x y, E x a → E y a → x = y ∨ E x y ∨ E y x) ∧
  ∀ s, ((∀ x, E x s → E x a) ∧ ∃ x, E x s) → ∃ x, E x s ∧ ∀ y, E y s → ¬ E y x
/-- ordinal que no cabe en `w` y cuyos miembros caben en `w` -/
def EsOmega1 (A w : M) : Prop := Ordinal' E A ∧ ¬ Cabe E A w ∧ ∀ x, E x A → Cabe E x w
def Grafo (V F : M) : Prop := ∀ p, E p F → ∃ x, E x V ∧ ∃ y, E y V ∧ x ≠ y ∧ Par E p x y
def Colorea (V C F : M) : Prop :=
  ∃ f, Va E f V C ∧ ∀ x, E x V → ∀ y, E y V → (∃ p, E p F ∧ Par E p x y) → ¬ ∃ z, Ap E f x z ∧ Ap E f y z

/-- El problema: para TODO grafo (V,F) con χ ≤ ω₁ y χ ≰ ω hay c : F → ω₁ tal que toda f : V → ω tiene UNA clase n
    en la que aparecen todos los colores a ∈ ω₁. -/
def MiQ : Prop :=
  ∀ w, EsOmega E w → ∀ W, EsOmega1 E W w → ∀ V F, Grafo E V F → Colorea E V W F → ¬ Colorea E V w F →
    ∃ c, Va E c F W ∧ ∀ f, Va E f V w → ∃ n, E n w ∧ ∀ a, E a W →
      ∃ x, E x V ∧ ∃ y, E y V ∧ ∃ e, E e F ∧ Par E e x y ∧ Ap E f x n ∧ Ap E f y n ∧ Ap E c e a

/-- GCH para todo conjunto infinito, sin restricción de tamaño. -/
def MiGCH : Prop :=
  ∀ w, EsOmega E w → ∀ x, Cabe E w x → ∀ p, (∀ z, Sii (E z p) (∀ y, E y z → E y x)) →
    ∀ y, Cabe E x y → Cabe E y p → Cabe E y x ∨ Cabe E p y

theorem Q_lit : Realize E Fin.elim0 Erdos1176.Sent.Q = MiQ E := by nucleo_rfl
theorem GCH_lit : Realize E Fin.elim0 Puente.GCH = MiGCH E := by nucleo_rfl
theorem noQ_lit : Realize E Fin.elim0 Erdos1176.Sent.Q.neg = ¬ MiQ E := by nucleo_rfl

/-! ### Los axiomas -/
theorem extensionality_lit : Realize E Fin.elim0 SetLanguage.extensionality =
    ∀ x y, (∀ z, Sii (E z x) (E z y)) → x = y := by nucleo_rfl
theorem empty_lit : Realize E Fin.elim0 SetLanguage.emptySet = ∃ x, Vacio E x := by nucleo_rfl
theorem pairing_lit : Realize E Fin.elim0 SetLanguage.pairing = ∀ x y, ∃ p, Par E p x y := by nucleo_rfl
theorem union_lit : Realize E Fin.elim0 SetLanguage.union =
    ∀ x, ∃ s, ∀ z, Sii (E z s) (∃ y, E y x ∧ E z y) := by nucleo_rfl
theorem power_lit : Realize E Fin.elim0 SetLanguage.powerSet =
    ∀ x, ∃ p, ∀ z, Sii (E z p) (∀ y, E y z → E y x) := by nucleo_rfl
theorem infinity_lit : Realize E Fin.elim0 SetLanguage.infinity = ∃ w, Induct E w := by nucleo_rfl
theorem foundation_lit : Realize E Fin.elim0 SetLanguage.foundation =
    ∀ x, (∃ y, E y x) → ∃ y, E y x ∧ ∀ z, E z y → ¬ E z x := by nucleo_rfl
theorem AC_lit : Realize E Fin.elim0 SetLanguage.AC =
    ∀ A, (∀ x, E x A → ∃ y, E y x) → ∃ c, Func E c A ∧ ∀ x, E x A → ∃ y, Ap E c x y ∧ E y x := by nucleo_rfl

/-- ZFC escrita entera: ocho axiomas y los dos esquemas para toda fórmula y todo número de parámetros. En separación el
    propio `A` puede figurar entre los parámetros `v`. -/
def MiZFC : Prop :=
  (∀ x y, (∀ z, E z x ↔ E z y) → x = y) ∧ (∃ x, Vacio E x) ∧ (∀ x y, ∃ p, ∀ z, E z p ↔ z = x ∨ z = y) ∧
  (∀ x, ∃ s, ∀ z, E z s ↔ ∃ y, E y x ∧ E z y) ∧ (∀ x, ∃ p, ∀ z, E z p ↔ ∀ y, E y z → E y x) ∧
  (∃ w, Induct E w) ∧ (∀ x, (∃ y, E y x) → ∃ y, E y x ∧ ∀ z, E z y → ¬ E z x) ∧
  (∀ A, (∀ x, E x A → ∃ y, E y x) → ∃ c, Func E c A ∧ ∀ x, E x A → ∃ y, Ap E c x y ∧ E y x) ∧
  (∀ (n : ℕ) (f : Formula (n+1)) (v : Fin n → M) A, ∃ B, ∀ x, E x B ↔ E x A ∧ Realize E (Fin.snoc v x) f) ∧
  ∀ (n : ℕ) (f : Formula (n+2)) (v : Fin n → M) A,
    (∀ x, E x A → ∃! y, Realize E (Fin.snoc (Fin.snoc v x) y) f) →
    ∃ B, ∀ y, E y B ↔ ∃ x, E x A ∧ Realize E (Fin.snoc (Fin.snoc v x) y) f

theorem ZFC_lit : Models E Erdos1176.Sent.ZFC ↔ MiZFC E := by
  have e : ∀ a b : Prop, Sii a b = (a ↔ b) := fun a b => propext sii_iff
  constructor
  · intro h
    have z : ∀ {φ}, SetLanguage.IsZFAxiom φ → Realize E Fin.elim0 φ := fun k => h _ (Or.inl k)
    have h1 := z .extensionality; have h3 := z .pairing; have h4 := z .union; have h5 := z .powerSet
    rw [extensionality_lit] at h1; rw [pairing_lit] at h3; rw [union_lit] at h4; rw [power_lit] at h5
    simp only [e, Par] at h1 h3 h4 h5
    have h2 := z .emptySet; have h6 := z .infinity; have h7 := z .foundation
    have h8 : Realize E Fin.elim0 SetLanguage.AC := h _ (Or.inr rfl)
    rw [empty_lit] at h2; rw [infinity_lit] at h6; rw [foundation_lit] at h7; rw [AC_lit] at h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
      fun n f => (SetLanguage.realize_separation E f).1 (z (.separation f)),
      fun n f => (SetLanguage.realize_replacement E f).1 (z (.replacement f))⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ φ (hφ | rfl)
    · cases hφ with
      | extensionality => rw [extensionality_lit]; simpa only [e] using h1
      | emptySet => rw [empty_lit]; exact h2
      | pairing => rw [pairing_lit]; simpa only [e, Par] using h3
      | union => rw [union_lit]; simpa only [e] using h4
      | powerSet => rw [power_lit]; simpa only [e] using h5
      | infinity => rw [infinity_lit]; exact h6
      | foundation => rw [foundation_lit]; exact h7
      | separation f => exact (SetLanguage.realize_separation E f).2 (h9 _ f)
      | replacement f => exact (SetLanguage.realize_replacement E f).2 (h10 _ f)
    · rw [AC_lit]; exact h8
end

#print axioms Q_lit
#print axioms GCH_lit
#print axioms noQ_lit
#print axioms AC_lit
#print axioms ZFC_lit
end C3
