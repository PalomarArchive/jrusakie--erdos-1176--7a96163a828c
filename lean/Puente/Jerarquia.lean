module

public import Puente.Ordinales

@[expose] public section


/-!
# The constructible structure on the ordinals of a model

Audit development (Claude Opus 5.6). `EE x y` is the only relation on the ordinals of the model with
`EE x y ↔ x < y ∧ Phi (below y) x`. It is extensional, and every value of the nine operations is the extension of some
ordinal.
-/

namespace Puente
open OAI.PartitionConsistency

/-! ## Definability of satisfaction -/

section
variable {M : Type} [SetModel M] {A : Type} [Cod M A]

theorem Df.exFin {γ : Type} [Cod M γ] : ∀ {n : ℕ} {p : Fin n → γ → Prop}, (∀ k, Df M (p k)) →
    Df M (fun c => ∃ k, p k c)
  | 0, _, _ => (Df.const False).congrP fun c => by simp
  | _ + 1, p, h => ((h 0).or (Df.exFin fun k => h k.succ)).congrP fun _ => Fin.exists_fin_succ

theorem Df.sat : ∀ {n : ℕ} (φ : Fml n) {γ : Type} [Cod M γ] {U : γ → A → Prop} {lt E : γ → A → A → Prop}
    {v : γ → Tp A n}, Df M (fun z : γ × A => U z.1 z.2) → Df M (fun z : γ × A × A => lt z.1 z.2.1 z.2.2) →
    Df M (fun z : γ × A × A => E z.1 z.2.1 z.2.2) → (∀ i : Vr n, Df M (fun c => i.get (v c))) →
    Df M (fun c => Sat (U c) (lt c) (E c) (v c) φ) := by
  intro n φ
  induction φ with
  | lt i j =>
    intro γ _ U lt E v _ hl _ hv
    exact hl.comp (f := fun c => (c, i.get (v c), j.get (v c))) (Df.id.pair ((hv i).pair (hv j)))
  | mem i j =>
    intro γ _ U lt E v _ _ hE hv
    exact hE.comp (f := fun c => (c, i.get (v c), j.get (v c))) (Df.id.pair ((hv i).pair (hv j)))
  | eq i j => intro γ _ U lt E v _ _ _ hv; exact (hv i).eq (hv j)
  | neg φ ih => intro γ _ U lt E v hU hl hE hv; exact (ih hU hl hE hv).not
  | and φ ψ h1 h2 => intro γ _ U lt E v hU hl hE hv; exact (h1 hU hl hE hv).and (h2 hU hl hE hv)
  | @ex n φ ih =>
    intro γ _ U lt E v hU hl hE hv
    refine Df.ex (p := fun c x => U c x ∧ Sat (U c) (lt c) (E c) (n := n + 1) (v c, x) φ) (hU.and ?_)
    refine ih (γ := γ × A) (U := fun z => U z.1) (lt := fun z => lt z.1) (E := fun z => E z.1)
      (v := fun z => (v z.1, z.2)) ?_ ?_ ?_ ?_
    · exact hU.comp (f := fun z : (γ × A) × A => (z.1.1, z.2)) (by fun_prop)
    · exact hl.comp (f := fun z : (γ × A) × A × A => (z.1.1, z.2.1, z.2.2)) (by fun_prop)
    · exact hE.comp (f := fun z : (γ × A) × A × A => (z.1.1, z.2.1, z.2.2)) (by fun_prop)
    · intro i
      cases i with
      | last => exact Df.snd'
      | up i => exact (hv i).comp Df.fst'

/-- A uniformly first-order property is definable. -/
theorem Uni.df {n : ℕ} {R : Sy n} (h : Uni R) {γ : Type} [Cod M γ] {U : γ → A → Prop} {lt E : γ → A → A → Prop}
    {v : γ → Tp A n} (hU : Df M (fun z : γ × A => U z.1 z.2)) (hl : Df M (fun z : γ × A × A => lt z.1 z.2.1 z.2.2))
    (hE : Df M (fun z : γ × A × A => E z.1 z.2.1 z.2.2)) (hv : ∀ i : Vr n, Df M (fun c => i.get (v c))) :
    Df M (fun c => R A (U c) (lt c) (E c) (v c)) := by
  obtain ⟨φ, h⟩ := h
  exact (Df.sat φ hU hl hE hv).congrP fun c => h _ _ _ _ _

theorem Df.phi {γ : Type} [Cod M γ] {U : γ → A → Prop} {lt E : γ → A → A → Prop} {x : γ → A}
    (hU : Df M (fun z : γ × A => U z.1 z.2)) (hl : Df M (fun z : γ × A × A => lt z.1 z.2.1 z.2.2))
    (hE : Df M (fun z : γ × A × A => E z.1 z.2.1 z.2.2)) (hx : Df M x) :
    Df M (fun c => Phi (U c) (lt c) (E c) (x c)) := by
  refine Uni.df (Uni.phi (n := 1) (f := fun A v => v.2) (by isv)) (v := fun c => ((), x c)) hU hl hE fun i => ?_
  cases i with
  | last => exact hx
  | up i => cases i

/-! ## The recursion on a small well-order -/

theorem exists_rel [Small M A] {lt : A → A → Prop} (h : WO M lt) : ∃ R : A → A → Prop,
    Df M (fun z : A × A => R z.1 z.2) ∧ ∀ x y, R x y ↔ lt x y ∧ Phi (fun z => lt z y) lt R x := by
  classical
  have hd := h.df
  have key : Df M (fun z : (A × Fn M A (Fn M A Prop)) × A =>
      lt z.2 z.1.1 ∧ Phi (fun u => lt u z.1.1) lt (fun u w => z.1.2 w u) z.2) := by
    refine Df.and (h.df' (by fun_prop) (by fun_prop)) (Df.phi (γ := (A × Fn M A (Fn M A Prop)) × A)
      (U := fun z u => lt u z.1.1) (lt := fun _ => lt) (E := fun z u w => z.1.2 w u) ?_ ?_ ?_ ?_)
    · exact h.df' (by fun_prop) (by fun_prop)
    · exact h.df' (by fun_prop) (by fun_prop)
    · fun_prop
    · fun_prop
  let H : A → Fn M A (Fn M A Prop) → Fn M A Prop := fun y F =>
    ⟨fun x => lt x y ∧ Phi (fun u => lt u y) lt (fun u w => F w u) x,
      key.comp (f := fun x : A => ((y, F), x)) (by fun_prop)⟩
  obtain ⟨f, hf, hf'⟩ := h.rec_ex (β := Fn M A Prop) ⟨fun _ => False, by fun_prop⟩ (H := H) (Df.lam key _)
  refine ⟨fun x y => f y x, by fun_prop, fun x y => ?_⟩
  obtain ⟨hc, e⟩ := hf' y
  change f y x ↔ _
  rw [e]
  refine and_congr_right fun hxy => ?_
  refine Phi.congr (fun _ _ _ _ => Iff.rfl) (fun u w _ hw => ?_) hxy
  change (cut lt _ y f w) u ↔ f w u
  unfold cut; rw [ite_eq_left hw]

end

/-! ## The relation -/

section
variable {M : Type} [SetModel M]

/-- `e` is the relation, on the members of `d`. -/
def Ap (d e : M) : Prop := ∀ u, u ε d → ∀ w, w ε d → (pr u w ε e ↔
  u ε w ∧ Phi (fun z => z ε w) (fun a b => a ε b) (fun a b => pr a b ε e) u)

/-- The relation, for the sets of the model. -/
def EM (x y : M) : Prop := ∃ d e : M, On d ∧ Ap d e ∧ x ε d ∧ y ε d ∧ pr x y ε e

/-- **The constructible relation** on the ordinals. -/
def EE (x y : Od M) : Prop := EM x.1 y.1

theorem Ap.unique {d e d' e' : M} (hd : On d) (hd' : On d') (h : Ap d e) (h' : Ap d' e') : ∀ y, y ε d → y ε d' →
    ∀ x, x ε d → x ε d' → (pr x y ε e ↔ pr x y ε e') := by
  refine mem_ind (p := fun y => y ε d → y ε d' → ∀ x, x ε d → x ε d' → (pr x y ε e ↔ pr x y ε e')) (by fun_prop) ?_
  intro y ih hy hy' x hx hx'
  rw [h x hx y hy, h' x hx' y hy']
  refine and_congr_right fun hxy => Phi.congr (fun _ _ _ _ => Iff.rfl) (fun u w hu hw => ?_) hxy
  exact ih w hw (hd.1 y hy w hw) (hd'.1 y hy' w hw) u (hd.1 y hy u hu) (hd'.1 y hy' u hu)

theorem Ap.exists (d : Od M) : ∃ e : M, Ap d.1 e := by
  obtain ⟨R, hR, h⟩ := exists_rel (M := M) (A := {a : Od M // a < d}) (Od.wo.sub)
  refine ⟨compr (fun z : {a : Od M // a < d} × {a : Od M // a < d} => R z.1 z.2), fun u hu w hw => ?_⟩
  have hm : ∀ a b : {a : Od M // a < d}, pr a.1.1 b.1.1 ε compr (M := M)
      (fun z : {a : Od M // a < d} × {a : Od M // a < d} => R z.1 z.2) ↔ R a b := fun a b =>
    cd_mem_compr (M := M) (a := (a, b)) hR
  let a : {a : Od M // a < d} := ⟨⟨u, d.2.mem hu⟩, hu⟩
  let b : {a : Od M // a < d} := ⟨⟨w, d.2.mem hw⟩, hw⟩
  refine (hm a b).trans ((h a b).trans (and_congr_right fun hab => ?_))
  refine Phi.map (U' := fun z => z ε w) (lt' := fun a b => a ε b) (E' := fun u w => pr u w ε compr (M := M)
      (fun z : {a : Od M // a < d} × {a : Od M // a < d} => R z.1 z.2))
    (fun x : {a : Od M // a < d} => x.1.1) (fun x hx => hx) (fun y hy => ?_)
    (fun x y _ _ e => Subtype.ext (Subtype.ext e)) (fun _ _ _ _ => Iff.rfl) (fun x y _ _ => (hm x y).symm) hab
  have hyd : y ε d.1 := d.2.1 w hw y hy
  exact ⟨⟨⟨y, d.2.mem hyd⟩, hyd⟩, hy, rfl⟩

theorem EE.iff_ap {d : Od M} {e : M} (h : Ap d.1 e) {x y : Od M} (hx : x < d) (hy : y < d) :
    EE x y ↔ pr x.1 y.1 ε e :=
  ⟨fun ⟨_, _, h1, h2, h3, h4, h5⟩ => (Ap.unique h1 d.2 h2 h y.1 h4 hy x.1 h3 hx).1 h5, fun h1 => ⟨_, _, d.2, h, hx, hy, h1⟩⟩

/-- **The recursive description.** -/
theorem EE.spec (x y : Od M) : EE x y ↔ x < y ∧ Phi (fun z => z < y) (fun a b => a < b) EE x := by
  obtain ⟨d, hd⟩ := Od.gt (max x y)
  have hx : x < d := (le_max_left _ _).trans_lt hd
  have hy : y < d := (le_max_right _ _).trans_lt hd
  obtain ⟨e, he⟩ := Ap.exists d
  rw [EE.iff_ap he hx hy, he x.1 hx y.1 hy]
  refine and_congr_right fun hxy => Iff.symm ?_
  refine Phi.map (U := fun z => z < y) (lt := fun a b => a < b) (E := EE) (U' := fun z => z ε y.1)
    (lt' := fun a b => a ε b) (E' := fun u w => pr u w ε e)
    (fun x : Od M => x.1) (fun x hx => hx) (fun z hz => ⟨⟨z, y.2.mem hz⟩, hz, rfl⟩)
    (fun x y _ _ e => Subtype.ext e) (fun _ _ _ _ => Iff.rfl) (fun u w hu hw => ?_) hxy
  exact EE.iff_ap he (hu.trans hy) (hw.trans hy)

theorem EE.lt {x y : Od M} (h : EE x y) : x < y := ((EE.spec x y).1 h).1

theorem EE.irrefl (x : Od M) : ¬ EE x x := fun h => lt_irrefl _ h.lt

variable {γ : Type} [Cod M γ]

theorem Df.em : Df M (fun z : M × M => EM z.1 z.2) := by
  have h1 : Df M (fun z : M × M => Ap z.1 z.2) := by
    unfold Ap
    have : Df M (fun z : ((M × M) × M) × M => Phi (fun a => a ε z.2) (fun a b => a ε b) (fun a b => Puente.pr a b ε z.1.1.2) z.1.2) :=
      Df.phi (γ := ((M × M) × M) × M) (U := fun z a => a ε z.2) (lt := fun _ a b => a ε b)
        (E := fun z a b => Puente.pr a b ε z.1.1.2) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    fun_prop
  have h2 : Df M (fun z : ((M × M) × M) × M => Ap z.1.2 z.2) :=
    h1.comp (f := fun z : ((M × M) × M) × M => (z.1.2, z.2)) (by fun_prop)
  unfold EM; fun_prop

@[fun_prop] theorem Df.ee {f g : γ → Od M} (hf : Df M f) (hg : Df M g) : Df M (fun c => EE (f c) (g c)) :=
  Df.em.comp (f := fun c => ((f c).1, (g c).1)) (by fun_prop)

/-! ## The values of the operations -/

/-- The value of the operation, without reference to a stage. -/
def Vl (k : ℕ) (m a b x : Od M) : Prop := x < m ∧ Op (fun z => z < m) (fun a b => a < b) EE a b x k

theorem yy_iff {k : ℕ} {y m a b x : Od M} (h : m ≤ y) :
    Yy (fun z => z < y) (fun a b => a < b) EE k m a b x ↔ Vl k m a b x := by
  unfold Yy Vl
  rw [show (fun z => z < y ∧ z < m) = (fun z : Od M => z < m) from
    funext fun z => propext ⟨And.right, fun hz => ⟨hz.trans_le h, hz⟩⟩]

/-- The candidate is new at the stage `y`. -/
def Cy (k : ℕ) (y m a b : Od M) : Prop := Cand (fun z => z < y) (fun a b => a < b) EE k m a b

theorem Df.cy (k : ℕ) {y m a b : γ → Od M} (hy : Df M y) (hm : Df M m) (ha : Df M a) (hb : Df M b) :
    Df M (fun c => Cy k (y c) (m c) (a c) (b c)) := by
  refine Uni.df (Uni.cand (n := 3) (f := fun A v => v.1.1.2) (g := fun A v => v.1.2) (h := fun A v => v.2)
    (by isv) (by isv) (by isv) k) (v := fun c => ((((), m c), a c), b c)) (U := fun c z => z < y c)
    (lt := fun _ a b => a < b) (E := fun _ => EE) (by fun_prop) (by fun_prop) (by fun_prop) fun i => ?_
  match i with
  | .last => exact hb
  | .up .last => exact ha
  | .up (.up .last) => exact hm

/-- The best candidate at the stage `y`. -/
def By (k : Fin 9) (y m a b : Od M) : Prop := Best (fun z => z < y) (fun a b => a < b) EE k m a b

theorem Df.by (k : Fin 9) {y m a b : γ → Od M} (hy : Df M y) (hm : Df M m) (ha : Df M a) (hb : Df M b) :
    Df M (fun c => By k (y c) (m c) (a c) (b c)) := by
  refine Uni.df (Uni.best (n := 3) (f := fun A v => v.1.1.2) (g := fun A v => v.1.2) (h := fun A v => v.2)
    (by isv) (by isv) (by isv) k) (v := fun c => ((((), m c), a c), b c)) (U := fun c z => z < y c)
    (lt := fun _ a b => a < b) (E := fun _ => EE) (by fun_prop) (by fun_prop) (by fun_prop) fun i => ?_
  match i with
  | .last => exact hb
  | .up .last => exact ha
  | .up (.up .last) => exact hm

theorem By.exists {y : Od M} (h : ∃ k : Fin 9, ∃ m, m < y ∧ ∃ a, a < y ∧ ∃ b, b < y ∧ Cy k y m a b) :
    ∃ k : Fin 9, ∃ m, m < y ∧ ∃ a, a < y ∧ ∃ b, b < y ∧ By k y m a b := by
  have hC : ∀ k : Fin 9, Df M (fun z : Od M × Od M × Od M => Cy k y z.1 z.2.1 z.2.2) := fun k =>
    Df.cy k (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hC' : Df M (fun z : Od M × Od M × Od M => ∃ k : Fin 9, Cy k y z.1 z.2.1 z.2.2) := Df.exFin hC
  obtain ⟨k, m, hm, a, ha, b, hb, hk⟩ := h
  obtain ⟨m, ⟨hm, a, ha, b, hb, k, hk⟩, m1⟩ := Od.least (M := M)
    (p := fun m => m < y ∧ ∃ a, a < y ∧ ∃ b, b < y ∧ ∃ k : Fin 9, Cy k y m a b) (by
      have : Df M (fun z : (Od M × Od M) × Od M => ∃ k : Fin 9, Cy k y z.1.1 z.1.2 z.2) :=
        hC'.comp (f := fun z : (Od M × Od M) × Od M => (z.1.1, z.1.2, z.2)) (by fun_prop)
      fun_prop) ⟨m, hm, a, ha, b, hb, k, hk⟩
  obtain ⟨a, ⟨ha, b, hb, k, hk⟩, m2⟩ := Od.least (M := M)
    (p := fun a => a < y ∧ ∃ b, b < y ∧ ∃ k : Fin 9, Cy k y m a b) (by
      have : Df M (fun z : Od M × Od M => ∃ k : Fin 9, Cy k y m z.1 z.2) :=
        hC'.comp (f := fun z : Od M × Od M => (m, z.1, z.2)) (by fun_prop)
      fun_prop) ⟨a, ha, b, hb, k, hk⟩
  obtain ⟨b, ⟨hb, k, hk⟩, m3⟩ := Od.least (M := M) (p := fun b => b < y ∧ ∃ k : Fin 9, Cy k y m a b) (by
      have : Df M (fun z : Od M => ∃ k : Fin 9, Cy k y m a z) :=
        hC'.comp (f := fun z : Od M => (m, a, z)) (by fun_prop)
      fun_prop) ⟨b, hb, k, hk⟩
  obtain ⟨k, hk, m4⟩ := wellFounded_lt.has_min {k : Fin 9 | Cy k y m a b} ⟨k, hk⟩
  refine ⟨k, m, hm, a, ha, b, hb, hk, ?_, ?_, ?_, ?_⟩
  · rintro ⟨k', h1, h2⟩; exact m4 k' h2 h1
  · rintro ⟨b', h1, h2, h3⟩; exact m3 b' h2 ⟨h1, h3⟩
  · rintro ⟨a', h1, h2, h3⟩; exact m2 a' h2 ⟨h1, h3⟩
  · rintro ⟨m', h1, h2, h3⟩; exact m1 m' h2 ⟨h1, h3⟩

theorem By.unique {y m a b m' a' b' : Od M} {k k' : Fin 9} (h : By k y m a b) (h' : By k' y m' a' b')
    (hm : m < y) (hm' : m' < y) : k = k' ∧ m = m' ∧ a = a' ∧ b = b' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h1', h2', h3', h4', h5'⟩ := h'
  have ha := h1.1.trans hm; have hb := h1.2.1.trans hm
  have ha' := h1'.1.trans hm'; have hb' := h1'.2.1.trans hm'
  obtain rfl : m = m' := by
    rcases lt_trichotomy m m' with h | h | h
    · exact (h5' ⟨m, hm, h, a, ha, b, hb, k, h1⟩).elim
    · exact h
    · exact (h5 ⟨m', hm', h, a', ha', b', hb', k', h1'⟩).elim
  obtain rfl : a = a' := by
    rcases lt_trichotomy a a' with h | h | h
    · exact (h4' ⟨a, ha, h, b, hb, k, h1⟩).elim
    · exact h
    · exact (h4 ⟨a', ha', h, b', hb', k', h1'⟩).elim
  obtain rfl : b = b' := by
    rcases lt_trichotomy b b' with h | h | h
    · exact (h3' ⟨b, hb, h, k, h1⟩).elim
    · exact h
    · exact (h3 ⟨b', hb', h, k', h1'⟩).elim
  refine ⟨?_, rfl, rfl, rfl⟩
  rcases lt_trichotomy k k' with h | h | h
  · exact (h2' ⟨k, h, h1⟩).elim
  · exact h
  · exact (h2 ⟨k', h, h1'⟩).elim

/-- What is coded at the stage `y`. -/
theorem By.spec {y m a b : Od M} {k : Fin 9} (h : By k y m a b) (hm : m < y) (x : Od M) :
    EE x y ↔ Vl k m a b x := by
  rw [EE.spec]
  constructor
  · rintro ⟨hx, ⟨k', m', hm', a', _, b', _, h1, h2⟩ | h1⟩
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := By.unique h h1 hm hm'
      exact (yy_iff hm.le).1 h2
    · exact (h1 ⟨k, m, hm, a, h.1.1.trans hm, b, h.1.2.1.trans hm, h.1⟩).elim
  · intro hx
    exact ⟨hx.1.trans hm, Or.inl ⟨k, m, hm, a, h.1.1.trans hm, b, h.1.2.1.trans hm, h, (yy_iff hm.le).2 hx⟩⟩

/-- **Extensionality**, for different ordinals. -/
theorem EE.ne {x y : Od M} (h : x < y) : ∃ w, ¬ (EE w x ↔ EE w y) := by
  by_cases hC : ∃ k : Fin 9, ∃ m, m < y ∧ ∃ a, a < y ∧ ∃ b, b < y ∧ Cy k y m a b
  · obtain ⟨k, m, hm, a, ha, b, hb, hB⟩ := By.exists hC
    obtain ⟨w, _, hw⟩ := hB.1.2.2 x h
    exact ⟨w, fun e => hw (e.trans ((hB.spec hm w).trans (yy_iff hm.le).symm))⟩
  · exact ⟨x, fun e => EE.irrefl x (e.2 ((EE.spec x y).2 ⟨h, Or.inr hC⟩))⟩

theorem EE.ext {x y : Od M} (h : ∀ w, EE w x ↔ EE w y) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · obtain ⟨w, hw⟩ := EE.ne h1; exact (hw (h w)).elim
  · exact h1
  · obtain ⟨w, hw⟩ := EE.ne h1; exact (hw (h w).symm).elim

/-- **Every value is coded.** -/
theorem coded (k : Fin 9) {m a b : Od M} (ha : a < m) (hb : b < m) : ∃ y, ∀ w, EE w y ↔ Vl k m a b w := by
  by_contra hn
  push Not at hn
  have hn : ∀ x, ∃ w, ¬ (EE w x ↔ Vl k m a b w) := fun x => by
    obtain ⟨w, hw⟩ := hn x
    exact ⟨w, fun h => by rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto⟩
  have hC : ∀ y, m < y → Cy k y m a b := fun y hy => by
    refine ⟨ha, hb, fun x hx => ?_⟩
    obtain ⟨w, hw⟩ := hn x
    refine ⟨w, ?_, fun h => hw (h.trans (yy_iff hy.le))⟩
    by_contra h1
    exact hw ⟨fun h2 => (h1 (h2.lt.trans hx)).elim, fun h2 => (h1 (h2.1.trans hy)).elim⟩
  -- the best candidates are bounded by `m`
  have hB : ∀ y, m < y → ∃ k' : Fin 9, ∃ m', m' ≤ m ∧ ∃ a', a' ≤ m ∧ ∃ b', b' ≤ m ∧ By k' y m' a' b' := fun y hy => by
    obtain ⟨k', m', hm', a', _, b', _, h⟩ := By.exists ⟨k, m, hy, a, ha.trans hy, b, hb.trans hy, hC y hy⟩
    have hle : m' ≤ m := not_lt.1 fun h1 => h.2.2.2.2 ⟨m, hy, h1, a, ha.trans hy, b, hb.trans hy, k, hC y hy⟩
    exact ⟨k', m', hle, a', (h.1.1.le.trans hle), b', (h.1.2.1.le.trans hle), h⟩
  have h1 : ∀ k' : Fin 9, ∃ c : Od M, ∀ t : {x : Od M // x ≤ m} × {x : Od M // x ≤ m} × {x : Od M // x ≤ m},
      (∃ y, m < y ∧ By k' y t.1.1 t.2.1.1 t.2.2.1) → ∃ y, (m < y ∧ By k' y t.1.1 t.2.1.1 t.2.2.1) ∧ y < c := fun k' =>
    Od.coll (Df.and (by fun_prop) (Df.by k' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
  choose c hc using h1
  obtain ⟨d, hd⟩ := Finite.exists_le c
  obtain ⟨y, hy⟩ := Od.gt (max d m)
  have hym := (le_max_right _ _).trans_lt hy
  obtain ⟨k', m', hm', a', ha', b', hb', h⟩ := hB y hym
  obtain ⟨y', ⟨h1, h2⟩, h3⟩ := hc k' (⟨m', hm'⟩, ⟨a', ha'⟩, ⟨b', hb'⟩) ⟨y, hym, h⟩
  have h4 : y' < y := (h3.trans_le (hd k')).trans ((le_max_left _ _).trans_lt hy)
  obtain ⟨w, hw⟩ := EE.ne h4
  exact hw ((h2.spec (hm'.trans_lt h1) w).trans (h.spec (hm'.trans_lt hym) w).symm)

end
end Puente
