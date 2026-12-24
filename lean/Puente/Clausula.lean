module

public import Puente.Comparacion

@[expose] public section


/-!
# The recursive clause of the constructible structure

Audit development (Claude Opus 5.6). The constructible sets of a model are presented as *one* binary relation
`E` on its ordinals, with `E x y → x < y`. The set coded by `y` is the first set, among those obtained from smaller
elements by nine explicit operations, that has not been coded yet; when there is none, it is the set of all the smaller
elements. This rule, `Phi`, is a first-order property of the structure `(ordinals below y, <, E)`. So uniqueness,
absoluteness and condensation all reduce to three facts about first-order formulas: invariance under isomorphism,
reflection in Skolem hulls, and definability.
-/

namespace Puente

/-! ## Formulas with two relation symbols, and bounded universe -/

/-- Assignments of `n` values. -/
def Tp (A : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => Tp A n × A

/-- Variables. The last one is the most recent. -/
inductive Vr : ℕ → Type
  | last {n : ℕ} : Vr (n + 1)
  | up {n : ℕ} : Vr n → Vr (n + 1)

def Vr.get {A : Type} : {n : ℕ} → Vr n → Tp A n → A
  | _, .last, v => v.2
  | _, .up i, v => i.get v.1

inductive Fml : ℕ → Type
  | lt {n : ℕ} (i j : Vr n) : Fml n
  | mem {n : ℕ} (i j : Vr n) : Fml n
  | eq {n : ℕ} (i j : Vr n) : Fml n
  | neg {n : ℕ} : Fml n → Fml n
  | and {n : ℕ} : Fml n → Fml n → Fml n
  | ex {n : ℕ} : Fml (n + 1) → Fml n

/-- Satisfaction, with the quantifiers restricted to `U`. -/
def Sat {A : Type} (U : A → Prop) (lt E : A → A → Prop) : {n : ℕ} → Tp A n → Fml n → Prop
  | _, v, .lt i j => lt (i.get v) (j.get v)
  | _, v, .mem i j => E (i.get v) (j.get v)
  | _, v, .eq i j => i.get v = j.get v
  | _, v, .neg φ => ¬ Sat U lt E v φ
  | _, v, .and φ ψ => Sat U lt E v φ ∧ Sat U lt E v ψ
  | n, v, .ex φ => ∃ x, U x ∧ Sat U lt E (n := n + 1) (v, x) φ

/-- All the values satisfy `U`. -/
def Tp.In {A : Type} (U : A → Prop) : {n : ℕ} → Tp A n → Prop
  | 0, _ => True
  | _ + 1, v => Tp.In U v.1 ∧ U v.2

def Tp.map {A B : Type} (j : A → B) : {n : ℕ} → Tp A n → Tp B n
  | 0, _ => ()
  | _ + 1, v => (Tp.map j v.1, j v.2)

theorem Tp.In.get {A : Type} {U : A → Prop} : {n : ℕ} → (i : Vr n) → {v : Tp A n} → v.In U → U (i.get v)
  | _, .last, _, h => h.2
  | _, .up i, _, h => Tp.In.get i h.1

theorem Tp.get_map {A B : Type} (j : A → B) : {n : ℕ} → (i : Vr n) → (v : Tp A n) → i.get (v.map j) = j (i.get v)
  | _, .last, _ => rfl
  | _, .up i, v => Tp.get_map j i v.1

theorem Tp.In.mono {A : Type} {U U' : A → Prop} (h : ∀ x, U x → U' x) : {n : ℕ} → {v : Tp A n} → v.In U → v.In U'
  | 0, _, _ => trivial
  | _ + 1, _, hv => ⟨hv.1.mono h, h _ hv.2⟩

/-- **Invariance.** -/
theorem Sat.map {A B : Type} {U : A → Prop} {U' : B → Prop} {lt E : A → A → Prop} {lt' E' : B → B → Prop} (j : A → B)
    (hU : ∀ x, U x → U' (j x)) (hs : ∀ y, U' y → ∃ x, U x ∧ j x = y)
    (hi : ∀ x y, U x → U y → j x = j y → x = y)
    (hlt : ∀ x y, U x → U y → (lt x y ↔ lt' (j x) (j y))) (hE : ∀ x y, U x → U y → (E x y ↔ E' (j x) (j y))) :
    ∀ {n : ℕ} (φ : Fml n) (v : Tp A n), v.In U → (Sat U lt E v φ ↔ Sat U' lt' E' (v.map j) φ) := by
  intro n φ
  induction φ with
  | lt a b => intro v hv; simp only [Sat, Tp.get_map]; exact hlt _ _ (hv.get a) (hv.get b)
  | mem a b => intro v hv; simp only [Sat, Tp.get_map]; exact hE _ _ (hv.get a) (hv.get b)
  | eq a b => intro v hv; simp only [Sat, Tp.get_map]; exact ⟨fun h => by rw [h], hi _ _ (hv.get a) (hv.get b)⟩
  | neg φ ih => intro v hv; exact not_congr (ih v hv)
  | and φ ψ h1 h2 => intro v hv; exact and_congr (h1 v hv) (h2 v hv)
  | ex φ ih =>
    intro v hv
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨j x, hU x hx, (ih (v, x) ⟨hv, hx⟩).1 h⟩
    · rintro ⟨y, hy, h⟩
      obtain ⟨x, hx, rfl⟩ := hs y hy
      exact ⟨x, hx, (ih (v, x) ⟨hv, hx⟩).2 h⟩

/-- `H` contains witnesses for the existential subformulas. -/
def Rf {A : Type} (lt E : A → A → Prop) (H : A → Prop) : {n : ℕ} → Fml n → Prop
  | _, .lt _ _ => True
  | _, .mem _ _ => True
  | _, .eq _ _ => True
  | _, .neg φ => Rf lt E H φ
  | _, .and φ ψ => Rf lt E H φ ∧ Rf lt E H ψ
  | n, .ex φ => Rf lt E H φ ∧ ∀ v : Tp A n, v.In H → (∃ x, Sat (fun _ => True) lt E (n := n + 1) (v, x) φ) →
      ∃ x, H x ∧ Sat (fun _ => True) lt E (n := n + 1) (v, x) φ

/-- **Reflection.** -/
theorem Sat.hull {A : Type} {lt E : A → A → Prop} {H : A → Prop} : ∀ {n : ℕ} {φ : Fml n},
    Rf lt E H φ → ∀ v : Tp A n, v.In H → (Sat H lt E v φ ↔ Sat (fun _ => True) lt E v φ) := by
  intro n φ
  induction φ with
  | lt a b => intro _ v _; exact Iff.rfl
  | mem a b => intro _ v _; exact Iff.rfl
  | eq a b => intro _ v _; exact Iff.rfl
  | neg φ ih => intro h v h2; exact not_congr (ih h v h2)
  | and φ ψ ih1 ih2 => intro h v h2; exact and_congr (ih1 h.1 v h2) (ih2 h.2 v h2)
  | ex φ ih =>
    intro h v h2
    constructor
    · rintro ⟨x, hx, h3⟩
      exact ⟨x, trivial, (ih h.1 (v, x) ⟨h2, hx⟩).1 h3⟩
    · rintro ⟨x, _, h3⟩
      obtain ⟨x, hx, h4⟩ := h.2 v h2 ⟨x, h3⟩
      exact ⟨x, hx, (ih h.1 (v, x) ⟨h2, hx⟩).2 h4⟩

/-- Restriction of all the quantifiers to the elements less than a variable. -/
def bdF : {n : ℕ} → Vr n → Fml n → Fml n
  | _, _, .lt i j => .lt i j
  | _, _, .mem i j => .mem i j
  | _, _, .eq i j => .eq i j
  | _, k, .neg φ => .neg (bdF k φ)
  | _, k, .and φ ψ => .and (bdF k φ) (bdF k ψ)
  | _, k, .ex φ => .ex (.and (.lt .last k.up) (bdF k.up φ))

theorem sat_bdF {A : Type} {U : A → Prop} {lt E : A → A → Prop} : ∀ {n : ℕ} (φ : Fml n) (k : Vr n) (v : Tp A n),
    Sat U lt E v (bdF k φ) ↔ Sat (fun z => U z ∧ lt z (k.get v)) lt E v φ := by
  intro n φ
  induction φ with
  | lt | mem | eq => intro k v; exact Iff.rfl
  | neg φ ih => intro k v; exact not_congr (ih k v)
  | and φ ψ h1 h2 => intro k v; exact and_congr (h1 k v) (h2 k v)
  | ex φ ih =>
    intro k v
    refine exists_congr fun x => ?_
    rw [and_assoc]
    exact and_congr_right fun _ => and_congr Iff.rfl (ih k.up (v, x))

/-! ## Uniformly first-order properties -/

/-- Properties of a structure `(A, U, lt, E)` and an assignment. -/
abbrev Sy (n : ℕ) : Type 1 := (A : Type) → (A → Prop) → (A → A → Prop) → (A → A → Prop) → Tp A n → Prop

/-- A formula that expresses the property. This is data, so that the formula of the rule can be computed. -/
structure Uni {n : ℕ} (R : Sy n) where
  /-- the formula -/
  φ : Fml n
  h : ∀ A U lt E v, R A U lt E v ↔ Sat U lt E v φ

/-- `f` is a variable. -/
structure IsV {n : ℕ} (f : (A : Type) → Tp A n → A) where
  /-- the variable -/
  i : Vr n
  h : ∀ A v, f A v = i.get v

namespace IsV
variable {n : ℕ} (l : Vr n)
def up0 : IsV (fun A (v : Tp A n) => l.get v) := ⟨l, fun _ _ => rfl⟩
def up1 : IsV (fun A (v : Tp A (n + 1)) => l.get v.1) := ⟨.up l, fun _ _ => rfl⟩
def up2 : IsV (fun A (v : Tp A (n + 2)) => l.get v.1.1) := ⟨.up (.up l), fun _ _ => rfl⟩
def up3 : IsV (fun A (v : Tp A (n + 3)) => l.get v.1.1.1) := ⟨.up (.up (.up l)), fun _ _ => rfl⟩
def up4 : IsV (fun A (v : Tp A (n + 4)) => l.get v.1.1.1.1) := ⟨.up (.up (.up (.up l))), fun _ _ => rfl⟩
def up5 : IsV (fun A (v : Tp A (n + 5)) => l.get v.1.1.1.1.1) :=
  ⟨.up (.up (.up (.up (.up l)))), fun _ _ => rfl⟩
def up6 : IsV (fun A (v : Tp A (n + 6)) => l.get v.1.1.1.1.1.1) :=
  ⟨.up (.up (.up (.up (.up (.up l))))), fun _ _ => rfl⟩
end IsV

/-- Recognizes variables. -/
macro "isv" : tactic => `(tactic| first
  | exact ⟨.last, fun _ _ => rfl⟩
  | exact ⟨.up .last, fun _ _ => rfl⟩
  | exact ⟨.up (.up .last), fun _ _ => rfl⟩
  | exact ⟨.up (.up (.up .last)), fun _ _ => rfl⟩
  | exact ⟨.up (.up (.up (.up .last))), fun _ _ => rfl⟩
  | exact ⟨.up (.up (.up (.up (.up .last)))), fun _ _ => rfl⟩
  | exact IsV.up0 _ | exact IsV.up1 _ | exact IsV.up2 _ | exact IsV.up3 _ | exact IsV.up4 _ | exact IsV.up5 _
  | exact IsV.up6 _)

namespace Uni
variable {n : ℕ} {R S : Sy n} {f g : (A : Type) → Tp A n → A}

def lt (hf : IsV f) (hg : IsV g) : Uni (fun A _ lt _ v => lt (f A v) (g A v)) := by
  obtain ⟨i, hi⟩ := hf; obtain ⟨j, hj⟩ := hg
  exact ⟨.lt i j, fun A U lt E v => by simp only [hi, hj]; exact Iff.rfl⟩
def mem (hf : IsV f) (hg : IsV g) : Uni (fun A _ _ E v => E (f A v) (g A v)) := by
  obtain ⟨i, hi⟩ := hf; obtain ⟨j, hj⟩ := hg
  exact ⟨.mem i j, fun A U lt E v => by simp only [hi, hj]; exact Iff.rfl⟩
def eq (hf : IsV f) (hg : IsV g) : Uni (fun A _ _ _ v => f A v = g A v) := by
  obtain ⟨i, hi⟩ := hf; obtain ⟨j, hj⟩ := hg
  exact ⟨.eq i j, fun A U lt E v => by simp only [hi, hj]; exact Iff.rfl⟩
def not (h : Uni R) : Uni (fun A U lt E v => ¬ R A U lt E v) := by
  obtain ⟨φ, h⟩ := h
  exact ⟨.neg φ, fun A U lt E v => not_congr (h A U lt E v)⟩
def and (h : Uni R) (h' : Uni S) : Uni (fun A U lt E v => R A U lt E v ∧ S A U lt E v) := by
  obtain ⟨φ, h⟩ := h; obtain ⟨ψ, h'⟩ := h'
  exact ⟨.and φ ψ, fun A U lt E v => and_congr (h A U lt E v) (h' A U lt E v)⟩
def congr (h : Uni R) (e : ∀ A U lt E v, S A U lt E v ↔ R A U lt E v) : Uni S := by
  obtain ⟨φ, h⟩ := h
  exact ⟨φ, fun A U lt E v => (e A U lt E v).trans (h A U lt E v)⟩
def or (h : Uni R) (h' : Uni S) : Uni (fun A U lt E v => R A U lt E v ∨ S A U lt E v) :=
  (h.not.and h'.not).not.congr fun A U lt E v => by tauto
def imp (h : Uni R) (h' : Uni S) : Uni (fun A U lt E v => R A U lt E v → S A U lt E v) :=
  (h.and h'.not).not.congr fun A U lt E v => by tauto
def iff (h : Uni R) (h' : Uni S) : Uni (fun A U lt E v => (R A U lt E v ↔ S A U lt E v)) :=
  ((h.imp h').and (h'.imp h)).congr fun A U lt E v => iff_def

def ex {R : (A : Type) → (A → Prop) → (A → A → Prop) → (A → A → Prop) → Tp A n → A → Prop}
    (h : Uni (n := n + 1) (fun A U lt E v => R A U lt E v.1 v.2)) :
    Uni (fun A U lt E v => ∃ x, U x ∧ R A U lt E v x) := by
  obtain ⟨φ, h⟩ := h
  exact ⟨.ex φ, fun A U lt E v => exists_congr fun x => and_congr_right fun _ => h A U lt E (v, x)⟩
def all {R : (A : Type) → (A → Prop) → (A → A → Prop) → (A → A → Prop) → Tp A n → A → Prop}
    (h : Uni (n := n + 1) (fun A U lt E v => R A U lt E v.1 v.2)) :
    Uni (fun A U lt E v => ∀ x, U x → R A U lt E v x) :=
  (ex (R := fun A U lt E v x => ¬ R A U lt E v x) h.not).not.congr fun A U lt E v => by
    simp only [not_exists, not_and, not_not]

def prop (p : Prop) [Decidable p] : Uni (n := n) (fun _ _ _ _ _ => p) := by
  by_cases hp : p
  · exact ⟨.neg (.ex (.neg (.eq .last .last))), fun A U lt E v => by simp [Sat, hp]⟩
  · exact ⟨.ex (.neg (.eq .last .last)), fun A U lt E v => by simp [Sat, hp]⟩

def exK : {m : ℕ} → {R : Fin m → Sy n} → (∀ k, Uni (R k)) → Uni (fun A U lt E v => ∃ k, R k A U lt E v)
  | 0, _, _ => (prop False).congr fun A U lt E v => by simp
  | _ + 1, _, h => ((h 0).or (exK fun k => h k.succ)).congr fun _ _ _ _ _ => Fin.exists_fin_succ

def bd (hf : IsV f) (h : Uni R) : Uni (fun A U lt E v => R A (fun z => U z ∧ lt z (f A v)) lt E v) := by
  obtain ⟨k, hk⟩ := hf; obtain ⟨φ, h⟩ := h
  exact ⟨bdF k φ, fun A U lt E v => by simp only [hk]; exact (h _ _ _ _ _).trans (sat_bdF φ k v).symm⟩

end Uni

/-! ## The operations -/

section
variable {A : Type} (U : A → Prop) (lt E : A → A → Prop)

/-- `p = (x, y)`, a Kuratowski pair. -/
def PrU (p x y : A) : Prop := ∃ s, U s ∧ ∃ t, U t ∧ ((∀ z, U z → (E z s ↔ z = x)) ∧
  (∀ z, U z → (E z t ↔ (z = x ∨ z = y))) ∧ ∀ z, U z → (E z p ↔ (z = s ∨ z = t)))

/-- `x` belongs to the value of the operation number `k` at `a`, `b`: everything; pair; difference; product; domain;
converse; join of two relations; the restrictions of `E` and of `lt`. -/
def Op (a b x : A) : ℕ → Prop
  | 0 => x = x
  | 1 => x = a ∨ x = b
  | 2 => E x a ∧ ¬ E x b
  | 3 => ∃ u, U u ∧ ∃ w, U w ∧ (E u a ∧ E w b ∧ PrU U E x u w)
  | 4 => ∃ w, U w ∧ ∃ p, U p ∧ (E p a ∧ PrU U E p x w)
  | 5 => ∃ u, U u ∧ ∃ w, U w ∧ ∃ p, U p ∧ (E p a ∧ PrU U E p u w ∧ PrU U E x w u)
  | 6 => ∃ u, U u ∧ ∃ w, U w ∧ ∃ c, U c ∧ ∃ q, U q ∧ (PrU U E q u w ∧ PrU U E x q c ∧
      (∃ p, U p ∧ (E p a ∧ PrU U E p u c)) ∧ ∃ p, U p ∧ (E p b ∧ PrU U E p w c))
  | 7 => E x a ∧ ∃ u, U u ∧ ∃ w, U w ∧ (PrU U E x u w ∧ E u w)
  | _ => E x a ∧ ∃ u, U u ∧ ∃ w, U w ∧ (PrU U E x u w ∧ lt u w)

/-- The value of the operation with the parameters `a`, `b`, computed below `m`. -/
def Yy (k : ℕ) (m a b x : A) : Prop := lt x m ∧ Op (fun z => U z ∧ lt z m) lt E a b x k

/-- It has not been coded yet. -/
def Cand (k : ℕ) (m a b : A) : Prop := lt a m ∧ lt b m ∧ ∀ y, U y → ∃ w, U w ∧ ¬ (E w y ↔ Yy U lt E k m a b w)

/-- The first one not coded yet, in the lexicographic order of `(m, a, b, k)`. -/
def Best (k : Fin 9) (m a b : A) : Prop := Cand U lt E k m a b ∧
  (¬ ∃ k' : Fin 9, k' < k ∧ Cand U lt E k' m a b) ∧
  (¬ ∃ b', U b' ∧ (lt b' b ∧ ∃ k' : Fin 9, Cand U lt E k' m a b')) ∧
  (¬ ∃ a', U a' ∧ (lt a' a ∧ ∃ b', U b' ∧ ∃ k' : Fin 9, Cand U lt E k' m a' b')) ∧
  ¬ ∃ m', U m' ∧ (lt m' m ∧ ∃ a', U a' ∧ ∃ b', U b' ∧ ∃ k' : Fin 9, Cand U lt E k' m' a' b')

/-- **The rule.** `x` belongs to the first set not coded yet or, if there is none, no condition. -/
def Phi (x : A) : Prop :=
  (∃ k : Fin 9, ∃ m, U m ∧ ∃ a, U a ∧ ∃ b, U b ∧ (Best U lt E k m a b ∧ Yy U lt E k m a b x)) ∨
  ¬ ∃ k : Fin 9, ∃ m, U m ∧ ∃ a, U a ∧ ∃ b, U b ∧ Cand U lt E k m a b

end

/-! ## They are uniformly first-order -/

namespace Uni
variable {n : ℕ} {f g h f' : (A : Type) → Tp A n → A}

/-- Decomposes a uniformly first-order property. -/
macro "uni" : tactic => `(tactic| repeat' first
  | assumption
  | refine Uni.lt ?_ ?_ <;> isv
  | refine Uni.mem ?_ ?_ <;> isv
  | refine Uni.eq ?_ ?_ <;> isv
  | apply Uni.and | apply Uni.or | apply Uni.iff | apply Uni.not
  | refine Uni.ex ?_ | refine Uni.all ?_ | apply Uni.imp)

def prU (hf : IsV f) (hg : IsV g) (hh : IsV h) : Uni (fun A U _ E v => PrU U E (f A v) (g A v) (h A v)) := by
  obtain ⟨i, hi⟩ := hf; obtain ⟨j, hj⟩ := hg; obtain ⟨k, hk⟩ := hh
  simp only [hi, hj, hk]
  unfold PrU
  uni

macro "uni'" : tactic => `(tactic| repeat' first
  | refine Uni.lt ?_ ?_ <;> isv
  | refine Uni.mem ?_ ?_ <;> isv
  | refine Uni.eq ?_ ?_ <;> isv
  | refine Uni.prU ?_ ?_ ?_ <;> isv
  | apply Uni.and | apply Uni.or | apply Uni.iff | apply Uni.not
  | refine Uni.ex ?_ | refine Uni.all ?_ | apply Uni.imp)

def op (hf : IsV f) (hg : IsV g) (hh : IsV h) :
    ∀ k, Uni (fun A U lt E v => Op U lt E (f A v) (g A v) (h A v) k) := by
  obtain ⟨i, hi⟩ := hf; obtain ⟨j, hj⟩ := hg; obtain ⟨l, hl⟩ := hh
  intro k
  simp only [hi, hj, hl]
  match k with
  | 0 => simp only [Op]; exact Uni.prop _
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => simp only [Op]; uni'

def yy (hf' : IsV f') (hf : IsV f) (hg : IsV g) (hh : IsV h) (k : ℕ) :
    Uni (fun A U lt E v => Yy U lt E k (f' A v) (f A v) (g A v) (h A v)) :=
  (Uni.lt hh hf').and (Uni.bd hf' (Uni.op hf hg hh k))

def cand (hf : IsV f) (hg : IsV g) (hh : IsV h) (k : ℕ) :
    Uni (fun A U lt E v => Cand U lt E k (f A v) (g A v) (h A v)) := by
  obtain ⟨i, hi⟩ := hf; obtain ⟨j, hj⟩ := hg; obtain ⟨l, hl⟩ := hh
  simp only [hi, hj, hl]
  unfold Cand
  refine Uni.and ?_ (Uni.and ?_ (Uni.all (Uni.ex (Uni.not (Uni.iff ?_ (Uni.yy ?_ ?_ ?_ ?_ k))))))
  · uni'
  · uni'
  · uni'
  all_goals isv

def best (hf : IsV f) (hg : IsV g) (hh : IsV h) (k : Fin 9) :
    Uni (fun A U lt E v => Best U lt E k (f A v) (g A v) (h A v)) := by
  obtain ⟨i, hi⟩ := hf; obtain ⟨j, hj⟩ := hg; obtain ⟨l, hl⟩ := hh
  simp only [hi, hj, hl]
  unfold Best
  refine Uni.and ?_ (Uni.and (Uni.not (Uni.exK fun k' => Uni.and (Uni.prop _) ?_)) (Uni.and
    (Uni.not (Uni.ex (Uni.and ?_ (Uni.exK fun k' => ?_)))) (Uni.and
    (Uni.not (Uni.ex (Uni.and ?_ (Uni.ex (Uni.exK fun k' => ?_)))))
    (Uni.not (Uni.ex (Uni.and ?_ (Uni.ex (Uni.ex (Uni.exK fun k' => ?_)))))))))
  · exact Uni.cand (by isv) (by isv) (by isv) _
  · exact Uni.cand (by isv) (by isv) (by isv) _
  · uni'
  · exact Uni.cand (by isv) (by isv) (by isv) _
  · uni'
  · exact Uni.cand (by isv) (by isv) (by isv) _
  · uni'
  · exact Uni.cand (by isv) (by isv) (by isv) _

def phi (hf : IsV f) : Uni (fun A U lt E v => Phi U lt E (f A v)) := by
  obtain ⟨i, hi⟩ := hf
  simp only [hi]
  unfold Phi
  refine Uni.or (Uni.exK fun k => Uni.ex (Uni.ex (Uni.ex (Uni.and ?_ ?_))))
    (Uni.not (Uni.exK fun k => Uni.ex (Uni.ex (Uni.ex ?_))))
  · exact Uni.best (by isv) (by isv) (by isv) _
  · exact Uni.yy (by isv) (by isv) (by isv) (by isv) _
  · exact Uni.cand (by isv) (by isv) (by isv) _

end Uni

/-- The formula of the rule. -/
theorem exists_phi : ∃ φ : Fml 1, ∀ (A : Type) (U : A → Prop) (lt E : A → A → Prop) (x : A),
    Phi U lt E x ↔ Sat U lt E (n := 1) ((), x) φ := by
  obtain ⟨φ, h⟩ := Uni.phi (n := 1) (f := fun A v => v.2) (by isv)
  exact ⟨φ, fun A U lt E x => h A U lt E ((), x)⟩

/-- The rule for `y` depends only on the isomorphism type of the structure below `y`. -/
theorem Phi.map {A B : Type} {U : A → Prop} {U' : B → Prop} {lt E : A → A → Prop} {lt' E' : B → B → Prop} (j : A → B)
    (hU : ∀ x, U x → U' (j x)) (hs : ∀ y, U' y → ∃ x, U x ∧ j x = y)
    (hi : ∀ x y, U x → U y → j x = j y → x = y)
    (hlt : ∀ x y, U x → U y → (lt x y ↔ lt' (j x) (j y))) (hE : ∀ x y, U x → U y → (E x y ↔ E' (j x) (j y)))
    {x : A} (hx : U x) : Phi U lt E x ↔ Phi U' lt' E' (j x) := by
  obtain ⟨φ, h⟩ := exists_phi
  rw [h, h]
  exact Sat.map j hU hs hi hlt hE φ (n := 1) ((), x) ⟨trivial, hx⟩

theorem Phi.congr {A : Type} {U : A → Prop} {lt lt' E E' : A → A → Prop} (hlt : ∀ x y, U x → U y → (lt x y ↔ lt' x y))
    (hE : ∀ x y, U x → U y → (E x y ↔ E' x y)) {x : A} (hx : U x) : Phi U lt E x ↔ Phi U lt' E' x :=
  Phi.map (fun x => x) (fun _ h => h) (fun y hy => ⟨y, hy, rfl⟩) (fun _ _ _ _ h => h) hlt hE hx

end Puente
