module

public import Puente.Orden

@[expose] public section


/-!
# Names and atomic forcing over an arbitrary model

Audit development (Claude Opus 5.6). Every element of `M` is a name; `(π, r) ∈ σ` is read "`π`
belongs to `σ` if `r` is in the filter". Equality is forced when there is a bisimulation *in* `M`, so
no recursion along the membership relation of `M`, which may be ill founded, is involved.
-/

namespace Puente
open OAI.PartitionConsistency OAI.PartitionConsistency.ForcingQuotient

section
variable (M : Type) [SetModel M] (P : Type) [Cod M P] [Small M P] [Preorder P]

/-- The order of `P` is definable. -/
class DfOrder : Prop where
  le' : Df M (fun z : P × P => z.1 ≤ z.2)
end

section
variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
  {γ : Type} [Cod M γ]

@[fun_prop] theorem Df.ple {f g : γ → P} (hf : Df M f) (hg : Df M g) : Df M (fun c => f c ≤ g c) :=
  hP.le'.comp (hf.pair hg)

/-- `(π, r)` is a member of the name `σ`. -/
def Ch (σ π : M) (r : P) : Prop := (cd (π, r) : M) ε σ

omit [Small M P] [Preorder P] hP in
@[fun_prop] theorem Df.ch {f g : γ → M} {h : γ → P} (hf : Df M f) (hg : Df M g) (hh : Df M h) :
    Df M (fun c => Ch (f c) (g c) (h c)) := by unfold Ch; fun_prop

/-- Below `q`, the members of `π` are densely related by `X` to members of `ρ`. -/
def Half (X : P → M → M → Prop) (q : P) (π ρ : M) : Prop :=
  ∀ π' (r : P), Ch π π' r → ∀ q', q' ≤ q → q' ≤ r → ∃ q'', q'' ≤ q' ∧ ∃ ρ', ∃ s : P, Ch ρ ρ' s ∧ q'' ≤ s ∧ X q'' π' ρ'

/-- The operator whose greatest fixed point is forced equality. -/
def PhiEq (X : P × M × M → Prop) (z : P × M × M) : Prop :=
  Half (fun q a b => X (q, a, b)) z.1 z.2.1 z.2.2 ∧ Half (fun q a b => X (q, b, a)) z.1 z.2.2 z.2.1

/-- `p` forces `σ = τ`. -/
def EqF (p : P) (σ τ : M) : Prop := nu M (PhiEq (P := P) (M := M)) (p, σ, τ)

/-- `p` forces `σ ∈ τ`. -/
def MemF (p : P) (σ τ : M) : Prop :=
  ∀ q, q ≤ p → ∃ q', q' ≤ q ∧ ∃ ρ, ∃ s : P, Ch τ ρ s ∧ q' ≤ s ∧ EqF q' σ ρ

theorem half_df {X : P → M → M → Prop} (hX : Df M (fun z : P × M × M => X z.1 z.2.1 z.2.2)) :
    Df M (fun z : P × M × M => Half X z.1 z.2.1 z.2.2) := by
  unfold Half
  have h : Df M (fun z : (((((((P × M × M) × M) × P) × P) × P) × M) × P) =>
      X z.1.1.2 z.1.1.1.1.1.2 z.1.2) := hX.comp (f := fun z : (((((((P × M × M) × M) × P) × P) × P) × M) × P) =>
        (z.1.1.2, z.1.1.1.1.1.2, z.1.2)) (by fun_prop)
  fun_prop

theorem eqF_df' : Df M (fun z : P × M × M => EqF z.1 z.2.1 z.2.2) := by
  unfold EqF nu PhiEq Half
  fun_prop

@[fun_prop] theorem Df.eqF {f : γ → P} {g h : γ → M} (hf : Df M f) (hg : Df M g) (hh : Df M h) :
    Df M (fun c => EqF (f c) (g c) (h c)) := eqF_df'.comp (hf.pair (hg.pair hh))

@[fun_prop] theorem Df.memF {f : γ → P} {g h : γ → M} (hf : Df M f) (hg : Df M g) (hh : Df M h) :
    Df M (fun c => MemF (f c) (g c) (h c)) := by unfold MemF; fun_prop

omit [Small M P] [Preorder P] hP in
theorem ch_trans {T σ π : M} {r : P} (hT : ∀ y z, y ε T → z ε y → z ε T) (hσ : σ ε T) (h : Ch σ π r) :
    π ε T := by
  have h1 : (cd (π, r) : M) ε T := hT _ _ hσ h
  have h2 : upair π π ε T := hT _ _ h1 (mem_upair.2 (Or.inl rfl))
  exact hT _ _ h2 (mem_upair.2 (Or.inl rfl))

omit hP in
theorem half_mono {X Y : P → M → M → Prop} {q : P} {π ρ : M}
    (h : ∀ q' a b, (∃ r : P, Ch π a r) → (∃ s : P, Ch ρ b s) → X q' a b → Y q' a b) (hX : Half X q π ρ) :
    Half Y q π ρ := fun π' r hr q' h1 h2 => by
  obtain ⟨q'', h3, ρ', s, h4, h5, h6⟩ := hX π' r hr q' h1 h2
  exact ⟨q'', h3, ρ', s, h4, h5, h _ _ _ ⟨r, hr⟩ ⟨s, h4⟩ h6⟩

omit hP in
theorem eq_local : Local M (PhiEq (P := P) (M := M))
    (fun z w => (∃ r : P, Ch z.2.1 w.2.1 r) ∧ ∃ s : P, Ch z.2.2 w.2.2 s) where
  loc h h' := ⟨half_mono (fun q a b ha hb => h (q, a, b) ⟨ha, hb⟩) h'.1,
    half_mono (fun q a b ha hb => h (q, b, a) ⟨hb, ha⟩) h'.2⟩
  sup z := by
    obtain ⟨T, hT, hT'⟩ := exists_trans z.2.1
    obtain ⟨S, hS, hS'⟩ := exists_trans z.2.2
    refine ⟨all M (P × El T × El S), mem_all ((z.1, ⟨z.2.1, hT⟩, ⟨z.2.2, hS⟩) : P × El T × El S),
      fun b c hb hc => ?_⟩
    obtain ⟨w, hw⟩ := of_mem_all hb
    have hw := pr_inj.1 (pr_inj.1 hw).2
    have h1 : b.2.1 ε T := by rw [show b.2.1 = w.2.1.1 from hw.1]; exact w.2.1.2
    have h2 : b.2.2 ε S := by rw [show b.2.2 = w.2.2.1 from hw.2]; exact w.2.2.2
    obtain ⟨⟨r, hr⟩, s, hs⟩ := hc
    exact mem_all ((c.1, ⟨c.2.1, ch_trans hT' h1 hr⟩, ⟨c.2.2, ch_trans hS' h2 hs⟩) : P × El T × El S)

omit hP in
theorem EqF.unfold {p : P} {σ τ : M} (h : EqF p σ τ) :
    Half (fun q a b => EqF q a b) p σ τ ∧ Half (fun q a b => EqF q b a) p τ σ := eq_local.unfold h

theorem eqF_coind {Z : P → M → M → Prop} (hZ : Df M (fun z : P × M × M => Z z.1 z.2.1 z.2.2))
    (h : ∀ q a b, Z q a b → Half Z q a b ∧ Half (fun q a b => Z q b a) q b a) {p : P} {σ τ : M}
    (hp : Z p σ τ) : EqF p σ τ :=
  eq_local.coind (Z := fun z => Z z.1 z.2.1 z.2.2) hZ (fun z hz => h z.1 z.2.1 z.2.2 hz) (a := (p, σ, τ)) hp

theorem eqF_fold {p : P} {σ τ : M} (h1 : Half (fun q a b => EqF q a b) p σ τ)
    (h2 : Half (fun q a b => EqF q b a) p τ σ) : EqF p σ τ :=
  eqF_coind (Z := fun q a b => Half (fun q a b => EqF q a b) q a b ∧ Half (fun q a b => EqF q b a) q b a)
    (by
      have h3 : Df M (fun z : P × M × M => Half (fun (q : P) (a b : M) => EqF q a b) z.1 z.2.1 z.2.2) :=
        half_df (by fun_prop)
      have h4 : Df M (fun z : P × M × M => Half (fun (q : P) (a b : M) => EqF q b a) z.1 z.2.2 z.2.1) :=
        (half_df (X := fun (q : P) (a b : M) => EqF q b a) (by fun_prop)).comp
          (f := fun z : P × M × M => (z.1, z.2.2, z.2.1)) (by fun_prop)
      exact h3.and h4)
    (fun q a b h => ⟨half_mono (fun _ _ _ _ _ h => h.unfold) h.1, half_mono (fun _ _ _ _ _ h => h.unfold) h.2⟩)
    ⟨h1, h2⟩

omit hP in
theorem half_le {X : P → M → M → Prop} {p q : P} {π ρ : M} (h : Half X p π ρ) (hq : q ≤ p) : Half X q π ρ :=
  fun π' r hr q' h1 h2 => h π' r hr q' (h1.trans hq) h2

theorem EqF.mono {p q : P} {σ τ : M} (hq : q ≤ p) (h : EqF p σ τ) : EqF q σ τ :=
  eqF_fold (half_le h.unfold.1 hq) (half_le h.unfold.2 hq)

theorem EqF.refl (p : P) (σ : M) : EqF p σ σ :=
  eqF_coind (Z := fun _ a b => a = b) (by fun_prop) (fun q a b h => by
    subst h
    exact ⟨fun π r hr q' _ h2 => ⟨q', le_rfl, π, r, hr, h2, rfl⟩,
      fun π r hr q' _ h2 => ⟨q', le_rfl, π, r, hr, h2, rfl⟩⟩) rfl

theorem EqF.symm {p : P} {σ τ : M} (h : EqF p σ τ) : EqF p τ σ :=
  eqF_coind (Z := fun q a b => EqF q b a) (by fun_prop) (fun _ _ _ h => ⟨h.unfold.2, h.unfold.1⟩) h

theorem EqF.trans {p : P} {ρ σ τ : M} (h : EqF p ρ σ) (h' : EqF p σ τ) : EqF p ρ τ := by
  refine eqF_coind (Z := fun q a b => ∃ c, EqF q a c ∧ EqF q c b) (by fun_prop) ?_ ⟨σ, h, h'⟩
  rintro q a b ⟨c, h1, h2⟩
  constructor
  · intro π r hr q' hq hr'
    obtain ⟨q1, h3, θ, s, h4, h5, h6⟩ := h1.unfold.1 π r hr q' hq hr'
    obtain ⟨q2, h7, ζ, t, h8, h9, h10⟩ := h2.unfold.1 θ s h4 q1 (h3.trans hq) h5
    exact ⟨q2, h7.trans h3, ζ, t, h8, h9, θ, h6.mono h7, h10⟩
  · intro π r hr q' hq hr'
    obtain ⟨q1, h3, θ, s, h4, h5, h6⟩ := h2.unfold.2 π r hr q' hq hr'
    obtain ⟨q2, h7, ζ, t, h8, h9, h10⟩ := h1.unfold.2 θ s h4 q1 (h3.trans hq) h5
    exact ⟨q2, h7.trans h3, ζ, t, h8, h9, θ, h10, h6.mono h7⟩

theorem EqF.dense {p : P} {σ τ : M} (h : ∀ q, q ≤ p → ∃ r, r ≤ q ∧ EqF r σ τ) : EqF p σ τ := by
  refine eqF_fold (fun π r hr q hq hr' => ?_) (fun π r hr q hq hr' => ?_)
  · obtain ⟨q', h1, h2⟩ := h q hq
    obtain ⟨q'', h3, h4⟩ := h2.unfold.1 π r hr q' le_rfl (h1.trans hr')
    exact ⟨q'', h3.trans h1, h4⟩
  · obtain ⟨q', h1, h2⟩ := h q hq
    obtain ⟨q'', h3, h4⟩ := h2.unfold.2 π r hr q' le_rfl (h1.trans hr')
    exact ⟨q'', h3.trans h1, h4⟩

omit hP in
theorem MemF.mono {p q : P} {σ τ : M} (hq : q ≤ p) (h : MemF p σ τ) : MemF q σ τ :=
  fun r hr => h r (hr.trans hq)

omit hP in
theorem MemF.dense {p : P} {σ τ : M} (h : ∀ q, q ≤ p → ∃ r, r ≤ q ∧ MemF r σ τ) : MemF p σ τ := fun q hq => by
  obtain ⟨r, hr, h⟩ := h q hq
  obtain ⟨q', h1, h2⟩ := h r le_rfl
  exact ⟨q', h1.trans hr, h2⟩

theorem MemF.of_ch {p : P} {σ τ : M} {r : P} (h : Ch τ σ r) (hp : p ≤ r) : MemF p σ τ :=
  fun q hq => ⟨q, le_rfl, σ, r, h, hq.trans hp, EqF.refl q σ⟩

theorem MemF.congr {p : P} {a a' b b' : M} (ha : EqF p a a') (hb : EqF p b b') (h : MemF p a b) :
    MemF p a' b' := fun q hq => by
  obtain ⟨q1, h1, ρ, s, h2, h3, h4⟩ := h q hq
  obtain ⟨q2, h5, ρ', t, h6, h7, h8⟩ := hb.unfold.1 ρ s h2 q1 (h1.trans hq) h3
  exact ⟨q2, h5.trans h1, ρ', t, h6, h7,
    ((ha.mono (h5.trans (h1.trans hq))).symm.trans (h4.mono h5)).trans h8⟩

/-- Extensionality for the forced relations. -/
theorem eqF_ext {p : P} {σ τ : M} (h1 : ∀ π (r : P), Ch σ π r → ∀ q, q ≤ p → q ≤ r → MemF q π τ)
    (h2 : ∀ π (r : P), Ch τ π r → ∀ q, q ≤ p → q ≤ r → MemF q π σ) : EqF p σ τ :=
  eqF_fold (fun π r hr q hq hr' => h1 π r hr q hq hr' q le_rfl) fun π r hr q hq hr' => by
    obtain ⟨q', a, ρ, s, b, c, d⟩ := h2 π r hr q hq hr' q le_rfl
    exact ⟨q', a, ρ, s, b, c, d.symm⟩

variable (M P) in
/-- The atomic forcing relations, as data for the quotient by a generic filter. -/
def atom : AtomicData P M where
  EqF := EqF
  MemF := MemF
  eq_mono := EqF.mono
  mem_mono := MemF.mono
  eq_refl := EqF.refl
  eq_symm := EqF.symm
  eq_trans := EqF.trans
  mem_congr ha hb := ⟨MemF.congr ha hb, MemF.congr ha.symm hb.symm⟩

/-- `p ⊩ φ(v)`. -/
abbrev Fo {n : ℕ} (v : Fin n → M) (p : P) (φ : Formula n) : Prop := (atom M P).Force v p φ.toBasic

/-- Forcing a fixed formula is definable. -/
theorem force_df {n : ℕ} (φ : BasicFormula n) : ∀ {γ : Type} [Cod M γ] {v : Fin n → γ → M} {f : γ → P},
    (∀ i, Df M (v i)) → Df M f → Df M (fun c => (atom M P).Force (fun i => v i c) (f c) φ) := by
  induction φ with
  | bot => intro γ _ v f _ _; exact Df.const False
  | mem x y => intro γ _ v f hv hf; exact Df.memF hf (hv x) (hv y)
  | equal x y => intro γ _ v f hv hf; exact Df.eqF hf (hv x) (hv y)
  | conj φ ψ ih1 ih2 => intro γ _ v f hv hf; exact (ih1 hv hf).and (ih2 hv hf)
  | neg φ ih =>
    intro γ _ v f hv hf
    have h := ih (γ := γ × P) (v := fun i z => v i z.1) (f := fun z => z.2)
      (fun i => (hv i).comp (by fun_prop)) (by fun_prop)
    change Df M (fun c => ∀ q, q ≤ f c → ¬ (atom M P).Force (fun i => v i c) q φ)
    fun_prop
  | @ex n φ ih =>
    intro γ _ v f hv hf
    have h := ih (γ := ((γ × P) × P) × M) (v := Fin.snoc (fun i z => v i z.1.1.1) (fun z => z.2))
      (f := fun z => z.1.2) (fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]; fun_prop
        · simp only [Fin.snoc_castSucc]; exact (hv j).comp (by fun_prop)) (by fun_prop)
    have h' : Df M (fun z : ((γ × P) × P) × M =>
        (atom M P).Force (Fin.snoc (fun i => v i z.1.1.1) z.2) z.1.2 φ) := h.congr fun z => by
      congr 1
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    change Df M (fun c => ∀ q, q ≤ f c → ∃ r, r ≤ q ∧ ∃ x : M, (atom M P).Force (Fin.snoc (fun i => v i c) x) r φ)
    fun_prop

/-- Forcing is a local property. -/
theorem force_dense {n : ℕ} (φ : BasicFormula n) : ∀ {v : Fin n → M} {p : P},
    (∀ q, q ≤ p → ∃ r, r ≤ q ∧ (atom M P).Force v r φ) → (atom M P).Force v p φ := by
  induction φ with
  | bot => intro v p h; obtain ⟨_, _, h⟩ := h p le_rfl; exact h
  | mem x y => intro v p h; exact MemF.dense h
  | equal x y => intro v p h; exact EqF.dense h
  | conj φ ψ ih1 ih2 =>
    intro v p h
    exact ⟨ih1 fun q hq => (h q hq).imp fun r hr => ⟨hr.1, hr.2.1⟩,
      ih2 fun q hq => (h q hq).imp fun r hr => ⟨hr.1, hr.2.2⟩⟩
  | neg φ ih =>
    intro v p h q hq hφ
    obtain ⟨r, hr, h⟩ := h q hq
    exact h r le_rfl ((atom M P).force_mono φ v hr hφ)
  | ex φ ih =>
    intro v p h q hq
    obtain ⟨r, hr, h⟩ := h q hq
    obtain ⟨s, hs, h⟩ := h r le_rfl
    exact ⟨s, hs.trans hr, h⟩

end
end Puente
