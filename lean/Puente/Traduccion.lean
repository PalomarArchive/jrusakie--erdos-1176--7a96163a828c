module

public import Puente.Extension
public import Puente.Logica

@[expose] public section


set_option linter.style.haveILetI false

/-!
# The forcing translation of sentences and the transfer of derivations

Audit development (Claude Opus 5.6).

`star ψ φ` is the sentence of set theory "every preordered set that forces `ψ` forces `φ`". It is given
by an explicit recursion on `φ`. The main theorem `derives_star` says that a derivation of `φ` from
`ZFC + ψ` yields a derivation of `star ψ φ` from ZFC, so that the relative consistency of `ψ` is
reduced to *one* derivation from ZFC, the one of `forceable ψ`.
-/

namespace Puente
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula OAI.PartitionConsistency.SetLanguage
open OAI.PartitionConsistency.ForcingQuotient Erdos1176.Sent

/-! ## Syntax -/

/-- `(p, (s, t)) ∈ b`. -/
def trip {n : ℕ} (b p s t : Fin n) : Formula n :=
  .ex ((orderedPair (Fin.last n) s.castSucc t.castSucc).conj (edge b.castSucc p.castSucc (Fin.last n)))

/-- `R` is a preorder of the nonempty set `P`. Variables: `0 = P`, `1 = R`. `(q, p) ∈ R` is read `q ≤ p`. -/
def ordF : Formula 2 :=
  (SetLanguage.nonempty 0).conj ((bAll 0 (edge 1 2 2)).conj
    (bAll 0 (bAll 0 (bAll 0 ((edge 1 2 3).imp ((edge 1 3 4).imp (edge 1 2 4)))))))

/-- Variables: `0 = P`, `1 = R`, `2 = B`, `3 = q`, `4 = a`, `5 = b`; then `6 = c`, `7 = r`, `8 = q'`, `9 = q''`,
`10 = d`, `11 = s`. -/
def halfF (X : Formula 12) : Formula 6 :=
  .all (bAll 0 ((edge 4 6 7).imp (bAll 0 ((edge 1 8 3).imp ((edge 1 8 7).imp
    (bEx 0 ((edge 1 9 8).conj (.ex (bEx 0 ((edge 5 10 11).conj ((edge 1 9 11).conj X)))))))))))

/-- `p ⊩ σ = τ`. Variables: `0 = P`, `1 = R`, `2 = p`, `3 = σ`, `4 = τ`. -/
def eqFm : Formula 5 :=
  .ex ((trip 5 2 3 4).conj (bAll 0 (.all (.all ((trip 5 6 7 8).imp
    ((rename ![0, 1, 5, 6, 7, 8] (halfF (trip 2 9 6 10))).conj
      (rename ![0, 1, 5, 6, 8, 7] (halfF (trip 2 9 10 6)))))))))

/-- `p ⊩ σ ∈ τ`. Variables: `0 = P`, `1 = R`, `2 = p`, `3 = σ`, `4 = τ`. -/
def memFm : Formula 5 :=
  bAll 0 ((edge 1 5 2).imp (bEx 0 ((edge 1 6 5).conj (.ex (bEx 0 ((edge 4 7 8).conj
    ((edge 1 6 8).conj (rename ![0, 1, 6, 3, 7] eqFm))))))))

/-- The variable of the formula, after `P`, `R` and `p`. -/
def vr {n : ℕ} (i : Fin n) : Fin (n + 3) := i.succ.succ.succ

/-- Replaces `p` by the last variable. -/
def r1 {n : ℕ} : Fin (n + 3) → Fin (n + 4) :=
  Fin.cases 0 (Fin.cases 1 (Fin.cases (Fin.last (n + 3)) fun i => (vr i).castSucc))

/-- Replaces `p` by the last but one variable, and moves the last variable of the formula. -/
def r2 {n : ℕ} : Fin (n + 4) → Fin (n + 6) :=
  Fin.cases 0 (Fin.cases 1 (Fin.cases (Fin.last (n + 4)).castSucc
    (Fin.lastCases (Fin.last (n + 5)) fun i => (vr i).castSucc.castSucc.castSucc)))

/-- `p ⊩ φ(v)`. Variables: `0 = P`, `1 = R`, `2 = p`, and then those of `φ`. -/
def force : {n : ℕ} → BasicFormula n → Formula (n + 3)
  | _, .bot => .bot
  | _, .mem x y => rename ![0, 1, 2, vr x, vr y] memFm
  | _, .equal x y => rename ![0, 1, 2, vr x, vr y] eqFm
  | _, .conj φ ψ => .conj (force φ) (force ψ)
  | n, .neg φ => bAll 0 ((edge 1 (Fin.last (n + 3)) 2).imp (rename r1 (force φ)).neg)
  | n, .ex φ => bAll 0 ((edge 1 (Fin.last (n + 3)) 2).imp
      (bEx 0 ((edge 1 (Fin.last (n + 4)) (Fin.last (n + 3)).castSucc).conj (.ex (rename r2 (force φ))))))

/-- Every member of `P` forces `φ`. Variables: `0 = P`, `1 = R`. -/
def forced (φ : Sentence) : Formula 2 := bAll 0 (force φ.toBasic : Formula 3)

/-- "Every preordered set that forces `ψ` forces `φ`." -/
def star (ψ φ : Sentence) : Sentence := .all (.all (ordF.imp ((forced ψ).imp (forced φ))))

/-- "Some preordered set forces `ψ`." -/
def forceable (ψ : Sentence) : Sentence := .ex (.ex (ordF.conj (forced ψ)))

/-! ## Reading the formulas -/

section
variable {M : Type} [SetModel M]

theorem rd_bAll {n : ℕ} (v : Fin n → M) (a : Fin n) (φ : Formula (n + 1)) :
    Realize SetModel.E v (bAll a φ) ↔ ∀ x, x ε v a → Realize SetModel.E (Fin.snoc v x : Fin (n + 1) → M) φ := by
  simp [bAll, Realize]

theorem rd_bEx {n : ℕ} (v : Fin n → M) (a : Fin n) (φ : Formula (n + 1)) :
    Realize SetModel.E v (bEx a φ) ↔ ∃ x, x ε v a ∧ Realize SetModel.E (Fin.snoc v x : Fin (n + 1) → M) φ := by
  simp [bEx, Realize]

theorem rd_edge' {n : ℕ} (v : Fin n → M) (f x y : Fin n) :
    Realize SetModel.E v (edge f x y) ↔ pr (v x) (v y) ε v f := by
  rw [rd_edge]; simp only [isPr_iff, exists_eq_right]

theorem rd_trip {n : ℕ} (v : Fin n → M) (b p s t : Fin n) :
    Realize SetModel.E v (trip b p s t) ↔ pr (v p) (pr (v s) (v t)) ε v b := by
  simp only [trip, Realize, rd_orderedPair, rd_edge', isPr_iff, Fin.snoc_last, Fin.snoc_castSucc, exists_eq_left]

/-- `R` is a preorder of the nonempty set `P₀`. -/
structure IsOrd (P₀ R : M) : Prop where
  ne : ∃ x, x ε P₀
  refl : ∀ x, x ε P₀ → pr x x ε R
  trans : ∀ x, x ε P₀ → ∀ y, y ε P₀ → ∀ z, z ε P₀ → pr x y ε R → pr y z ε R → pr x z ε R

/-- Three sets followed by a tuple. -/
def env {n : ℕ} (P₀ R p : M) (v : Fin n → M) : Fin (n + 3) → M := Fin.cons P₀ (Fin.cons R (Fin.cons p v))

theorem env0 {n : ℕ} (P₀ R p : M) (v : Fin n → M) : env P₀ R p v 0 = P₀ := rfl
theorem env1 {n : ℕ} (P₀ R p : M) (v : Fin n → M) : env P₀ R p v 1 = R := rfl
theorem env2 {n : ℕ} (P₀ R p : M) (v : Fin n → M) : env P₀ R p v 2 = p := rfl
theorem envv {n : ℕ} (P₀ R p : M) (v : Fin n → M) (i : Fin n) : env P₀ R p v (vr i) = v i := rfl

theorem env_r1 {n : ℕ} (P₀ R p q : M) (v : Fin n → M) :
    (Fin.snoc (env P₀ R p v) q : Fin (n + 4) → M) ∘ r1 = env P₀ R q v := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · change (Fin.snoc (env P₀ R p v) q : Fin (n + 4) → M) (Fin.castSucc 0) = _
    rw [Fin.snoc_castSucc]; rfl
  · refine Fin.cases ?_ (fun i => ?_) i
    · change (Fin.snoc (env P₀ R p v) q : Fin (n + 4) → M) (Fin.castSucc 1) = _
      rw [Fin.snoc_castSucc]; rfl
    · refine Fin.cases ?_ (fun i => ?_) i
      · change (Fin.snoc (env P₀ R p v) q : Fin (n + 4) → M) (Fin.last _) = _
        rw [Fin.snoc_last]; rfl
      · change (Fin.snoc (env P₀ R p v) q : Fin (n + 4) → M) (Fin.castSucc (vr i)) = _
        rw [Fin.snoc_castSucc]; rfl

theorem env_r2 {n : ℕ} (P₀ R p q r x : M) (v : Fin n → M) :
    (Fin.snoc (Fin.snoc (Fin.snoc (env P₀ R p v) q : Fin (n + 4) → M) r : Fin (n + 5) → M) x : Fin (n + 6) → M) ∘ r2 =
      env P₀ R r (Fin.snoc v x : Fin (n + 1) → M) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · change (Fin.snoc (Fin.snoc (Fin.snoc (env P₀ R p v) q : Fin (n + 4) → M) r : Fin (n + 5) → M) x :
      Fin (n + 6) → M) (Fin.castSucc (Fin.castSucc (Fin.castSucc 0))) = _
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
  · refine Fin.cases ?_ (fun i => ?_) i
    · change (Fin.snoc (Fin.snoc (Fin.snoc (env P₀ R p v) q : Fin (n + 4) → M) r : Fin (n + 5) → M) x :
        Fin (n + 6) → M) (Fin.castSucc (Fin.castSucc (Fin.castSucc 1))) = _
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    · refine Fin.cases ?_ (fun i => ?_) i
      · change (Fin.snoc (Fin.snoc (Fin.snoc (env P₀ R p v) q : Fin (n + 4) → M) r : Fin (n + 5) → M) x :
          Fin (n + 6) → M) (Fin.castSucc (Fin.last _)) = _
        rw [Fin.snoc_castSucc, Fin.snoc_last]; rfl
      · change _ = (Fin.snoc v x : Fin (n + 1) → M) i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · have : (r2 (Fin.last n).succ.succ.succ : Fin (n + 6)) = Fin.last (n + 5) := by
            change Fin.lastCases (motive := fun _ => Fin (n + 6)) (Fin.last (n + 5))
              (fun i => (vr i).castSucc.castSucc.castSucc) (Fin.last n) = _
            exact Fin.lastCases_last
          simp only [Function.comp_apply, this, Fin.snoc_last]
        · have : (r2 j.castSucc.succ.succ.succ : Fin (n + 6)) = (vr j).castSucc.castSucc.castSucc := by
            change Fin.lastCases (motive := fun _ => Fin (n + 6)) (Fin.last (n + 5))
              (fun i => (vr i).castSucc.castSucc.castSucc) j.castSucc = _
            exact Fin.lastCases_castSucc _
          simp only [Function.comp_apply, this, Fin.snoc_castSucc]; rfl

theorem rd_ord (P₀ R : M) : Realize SetModel.E ![P₀, R] ordF ↔ IsOrd P₀ R := by
  simp only [ordF, Realize, rd_nonempty, rd_bAll, rd_edge']
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3⟩

variable {P₀ R : M}

/-- The preorder of the members of `P₀` given by `R`. -/
@[reducible] def ordOf (h : IsOrd P₀ R) : Preorder (El P₀) where
  le p q := (cd (p, q) : M) ε R
  le_refl p := h.refl p.1 p.2
  le_trans p q r := h.trans p.1 p.2 q.1 q.2 r.1 r.2

theorem dfOrder_ordOf (h : IsOrd P₀ R) : @DfOrder M _ (El P₀) _ (ordOf h) :=
  letI := ordOf h
  ⟨by change Df M (fun z : El P₀ × El P₀ => (cd (z.1, z.2) : M) ε R); fun_prop⟩

theorem rd_half (X : Formula 12) (B q a b : M) :
    Realize SetModel.E ![P₀, R, B, q, a, b] (halfF X) ↔
      ∀ c r, r ε P₀ → pr c r ε a → ∀ q', q' ε P₀ → pr q' q ε R → pr q' r ε R → ∃ q'', q'' ε P₀ ∧ pr q'' q' ε R ∧
        ∃ d s, s ε P₀ ∧ pr d s ε b ∧ pr q'' s ε R ∧
          Realize SetModel.E ![P₀, R, B, q, a, b, c, r, q', q'', d, s] X := by
  have e : ∀ c r q' q'' d s : M, (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![P₀, R, B, q, a, b] c :
      Fin 7 → M) r : Fin 8 → M) q' : Fin 9 → M) q'' : Fin 10 → M) d : Fin 11 → M) s : Fin 12 → M) =
      ![P₀, R, B, q, a, b, c, r, q', q'', d, s] := by
    intro c r q' q'' d s; funext i; fin_cases i <;> rfl
  simp only [halfF, Realize, rd_bAll, rd_bEx, rd_edge', e]
  rfl

theorem rd_eqF (h : IsOrd P₀ R) (p : El P₀) (σ τ : M) :
    Realize SetModel.E ![P₀, R, p.1, σ, τ] eqFm ↔ @EqF M _ (El P₀) _ (ordOf h) p σ τ := by
  letI := ordOf h
  have e : ∀ B q a b : M, (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![P₀, R, p.1, σ, τ] B : Fin 6 → M) q : Fin 7 → M) a :
      Fin 8 → M) b : Fin 9 → M) = ![P₀, R, p.1, σ, τ, B, q, a, b] := by
    intro B q a b; funext i; fin_cases i <;> rfl
  have e1 : ∀ B q a b : M, ![P₀, R, p.1, σ, τ, B, q, a, b] ∘ ![0, 1, 5, 6, 7, 8] = ![P₀, R, B, q, a, b] := by
    intro B q a b; funext i; fin_cases i <;> rfl
  have e2 : ∀ B q a b : M, ![P₀, R, p.1, σ, τ, B, q, a, b] ∘ ![0, 1, 5, 6, 8, 7] = ![P₀, R, B, q, b, a] := by
    intro B q a b; funext i; fin_cases i <;> rfl
  simp only [eqFm, Realize, rd_bAll, e, realize_rename, e1, e2, rd_half, rd_trip]
  change (∃ B : M, pr p.1 (pr σ τ) ε B ∧ ∀ q, q ε P₀ → ∀ a b, pr q (pr a b) ε B → _) ↔ ∃ B : M, _
  refine exists_congr fun B => and_congr_right fun _ => ?_
  constructor
  · rintro h1 ⟨q, a, b⟩ hb
    obtain ⟨h2, h3⟩ := h1 q.1 q.2 a b hb
    constructor
    · intro c r hr q' hq hr'
      obtain ⟨q'', h4, h5, d, s, h6, h7, h8, h9⟩ := h2 c r.1 r.2 hr q'.1 q'.2 hq hr'
      exact ⟨⟨q'', h4⟩, h5, d, ⟨s, h6⟩, h7, h8, h9⟩
    · intro c r hr q' hq hr'
      obtain ⟨q'', h4, h5, d, s, h6, h7, h8, h9⟩ := h3 c r.1 r.2 hr q'.1 q'.2 hq hr'
      exact ⟨⟨q'', h4⟩, h5, d, ⟨s, h6⟩, h7, h8, h9⟩
  · intro h1 q hq a b hb
    obtain ⟨h2, h3⟩ := h1 (⟨q, hq⟩, a, b) hb
    constructor
    · intro c r hr hr1 q' hq1 hq2 hr'
      obtain ⟨q'', h5, d, s, h7, h8, h9⟩ := h2 c ⟨r, hr⟩ hr1 ⟨q', hq1⟩ hq2 hr'
      exact ⟨q''.1, q''.2, h5, d, s.1, s.2, h7, h8, h9⟩
    · intro c r hr hr1 q' hq1 hq2 hr'
      obtain ⟨q'', h5, d, s, h7, h8, h9⟩ := h3 c ⟨r, hr⟩ hr1 ⟨q', hq1⟩ hq2 hr'
      exact ⟨q''.1, q''.2, h5, d, s.1, s.2, h7, h8, h9⟩

theorem rd_memF (h : IsOrd P₀ R) (p : El P₀) (σ τ : M) :
    Realize SetModel.E ![P₀, R, p.1, σ, τ] memFm ↔ @MemF M _ (El P₀) _ (ordOf h) p σ τ := by
  letI := ordOf h
  have e : ∀ q q' ρ s : M, (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![P₀, R, p.1, σ, τ] q : Fin 6 → M) q' : Fin 7 → M) ρ :
      Fin 8 → M) s : Fin 9 → M) = ![P₀, R, p.1, σ, τ, q, q', ρ, s] := by
    intro B q a b; funext i; fin_cases i <;> rfl
  have e1 : ∀ q q' ρ s : M, ![P₀, R, p.1, σ, τ, q, q', ρ, s] ∘ ![0, 1, 6, 3, 7] = ![P₀, R, q', σ, ρ] := by
    intro B q a b; funext i; fin_cases i <;> rfl
  simp only [memFm, Realize, rd_bAll, rd_bEx, e, realize_rename, e1, rd_edge']
  constructor
  · intro h1 q hq
    obtain ⟨q', h2, h3, ρ, s, h4, h5, h6, h7⟩ := h1 q.1 q.2 hq
    exact ⟨⟨q', h2⟩, h3, ρ, ⟨s, h4⟩, h5, h6, (rd_eqF h ⟨q', h2⟩ σ ρ).1 h7⟩
  · intro h1 q hq hq'
    obtain ⟨q', h3, ρ, s, h5, h6, h7⟩ := h1 ⟨q, hq⟩ hq'
    exact ⟨q'.1, q'.2, h3, ρ, s.1, s.2, h5, h6, (rd_eqF h q' σ ρ).2 h7⟩

/-- Forcing for the preordered set `(P₀, R)`. -/
def FoEl (h : IsOrd P₀ R) {n : ℕ} (v : Fin n → M) (p : El P₀) (φ : BasicFormula n) : Prop :=
  letI := ordOf h
  haveI := dfOrder_ordOf h
  (atom M (El P₀)).Force v p φ

theorem rd_force (h : IsOrd P₀ R) {n : ℕ} (φ : BasicFormula n) : ∀ (p : El P₀) (v : Fin n → M),
    Realize SetModel.E (env P₀ R p.1 v) (force φ) ↔ FoEl h v p φ := by
  letI := ordOf h
  haveI := dfOrder_ordOf h
  induction φ with
  | bot => intro p v; rfl
  | mem x y =>
    intro p v
    have : env P₀ R p.1 v ∘ ![0, 1, 2, vr x, vr y] = ![P₀, R, p.1, v x, v y] := by
      funext i; fin_cases i <;> rfl
    simp only [force, realize_rename, this]
    exact rd_memF h p (v x) (v y)
  | equal x y =>
    intro p v
    have : env P₀ R p.1 v ∘ ![0, 1, 2, vr x, vr y] = ![P₀, R, p.1, v x, v y] := by
      funext i; fin_cases i <;> rfl
    simp only [force, realize_rename, this]
    exact rd_eqF h p (v x) (v y)
  | conj φ ψ ih1 ih2 =>
    intro p v
    simp only [force, Realize, ih1, ih2]; rfl
  | @neg n φ ih =>
    intro p v
    simp only [force, Realize, rd_bAll, rd_edge', realize_rename, env_r1]
    have e : ∀ q : M, (Fin.snoc (env P₀ R p.1 v) q : Fin (n + 4) → M) (Fin.last (n + 3)) = q := fun q => Fin.snoc_last ..
    have e1 : ∀ q : M, (Fin.snoc (env P₀ R p.1 v) q : Fin (n + 4) → M) 1 = R := fun q => by
      change (Fin.snoc (env P₀ R p.1 v) q : Fin (n + 4) → M) (Fin.castSucc 1) = _
      rw [Fin.snoc_castSucc]; rfl
    have e2 : ∀ q : M, (Fin.snoc (env P₀ R p.1 v) q : Fin (n + 4) → M) 2 = p.1 := fun q => by
      change (Fin.snoc (env P₀ R p.1 v) q : Fin (n + 4) → M) (Fin.castSucc 2) = _
      rw [Fin.snoc_castSucc]; rfl
    simp only [e, e1, e2]
    constructor
    · intro h1 q hq h2; exact h1 q.1 q.2 hq ((ih q v).2 h2)
    · intro h1 q hq hq' h2; exact h1 ⟨q, hq⟩ hq' ((ih ⟨q, hq⟩ v).1 h2)
  | @ex n φ ih =>
    intro p v
    simp only [force, Realize, rd_bAll, rd_bEx, rd_edge', realize_rename, env_r2]
    have e : ∀ q : M, (Fin.snoc (env P₀ R p.1 v) q : Fin (n + 4) → M) (Fin.last (n + 3)) = q := fun q => Fin.snoc_last ..
    have e1 : ∀ q : M, (Fin.snoc (env P₀ R p.1 v) q : Fin (n + 4) → M) 1 = R := fun q => by
      change (Fin.snoc (env P₀ R p.1 v) q : Fin (n + 4) → M) (Fin.castSucc 1) = _
      rw [Fin.snoc_castSucc]; rfl
    have e2 : ∀ q : M, (Fin.snoc (env P₀ R p.1 v) q : Fin (n + 4) → M) 2 = p.1 := fun q => by
      change (Fin.snoc (env P₀ R p.1 v) q : Fin (n + 4) → M) (Fin.castSucc 2) = _
      rw [Fin.snoc_castSucc]; rfl
    have e0 : ∀ q : M, (Fin.snoc (env P₀ R p.1 v) q : Fin (n + 4) → M) 0 = P₀ := fun q => by
      change (Fin.snoc (env P₀ R p.1 v) q : Fin (n + 4) → M) (Fin.castSucc 0) = _
      rw [Fin.snoc_castSucc]; rfl
    have e3 : ∀ q r : M, (Fin.snoc (Fin.snoc (env P₀ R p.1 v) q : Fin (n + 4) → M) r : Fin (n + 5) → M) 1 = R := fun q r => by
      change (Fin.snoc (Fin.snoc (env P₀ R p.1 v) q : Fin (n + 4) → M) r : Fin (n + 5) → M) (Fin.castSucc 1) = _
      rw [Fin.snoc_castSucc]; exact e1 q
    simp only [e, e0, e1, e2, e3, Fin.snoc_last, Fin.snoc_castSucc]
    constructor
    · intro h1 q hq
      obtain ⟨r, hr, hr', x, h2⟩ := h1 q.1 q.2 hq
      exact ⟨⟨r, hr⟩, hr', x, (ih ⟨r, hr⟩ _).1 h2⟩
    · intro h1 q hq hq'
      obtain ⟨r, hr', x, h2⟩ := h1 ⟨q, hq⟩ hq'
      exact ⟨r.1, r.2, hr', x, (ih r _).2 h2⟩

/-- `φ` is forced by every member of `P₀`. -/
def Forced (h : IsOrd P₀ R) (φ : Sentence) : Prop := ∀ p : El P₀, FoEl h Fin.elim0 p φ.toBasic

theorem rd_forced (h : IsOrd P₀ R) (φ : Sentence) :
    Realize SetModel.E ![P₀, R] (forced φ) ↔ Forced h φ := by
  unfold forced Forced
  rw [rd_bAll]
  have e : ∀ p : M, (Fin.snoc ![P₀, R] p : Fin 3 → M) = env P₀ R p Fin.elim0 := by
    intro p; funext i; fin_cases i <;> rfl
  constructor
  · intro h1 p
    have := h1 p.1 p.2
    rw [e] at this
    exact (rd_force h φ.toBasic p Fin.elim0).1 this
  · intro h1 p hp
    rw [e]; exact (rd_force h φ.toBasic ⟨p, hp⟩ Fin.elim0).2 (h1 ⟨p, hp⟩)

theorem snoc2 (x y : M) : (Fin.snoc (Fin.snoc Fin.elim0 x : Fin 1 → M) y : Fin 2 → M) = ![x, y] := by
  funext i; fin_cases i <;> rfl

theorem rd_star (ψ φ : Sentence) : Realize (SetModel.E (M := M)) Fin.elim0 (star ψ φ) ↔
    ∀ (P₀ R : M) (h : IsOrd P₀ R), Forced h ψ → Forced h φ := by
  simp only [star, Realize, snoc2, rd_ord]
  exact forall₂_congr fun P₀ R => ⟨fun h1 h h2 => (rd_forced h φ).1 (h1 h ((rd_forced h ψ).2 h2)),
    fun h1 h h2 => (rd_forced h φ).2 (h1 h ((rd_forced h ψ).1 h2))⟩

theorem rd_forceable (ψ : Sentence) : Realize (SetModel.E (M := M)) Fin.elim0 (forceable ψ) ↔
    ∃ (P₀ R : M) (h : IsOrd P₀ R), Forced h ψ := by
  simp only [forceable, Realize, snoc2, rd_ord]
  exact exists₂_congr fun P₀ R => ⟨fun ⟨h, h1⟩ => ⟨h, (rd_forced h ψ).1 h1⟩, fun ⟨h, h1⟩ => ⟨h, (rd_forced h ψ).2 h1⟩⟩

end

/-! ## Soundness of forcing over an arbitrary countable model -/

/-- What is derivable from `ZFC + ψ` is forced wherever `ψ` is. -/
theorem forced_of_derives {M : Type} [SetModel M] [Countable M] {P : Type} [Cod M P] [Small M P] [Preorder P]
    [DfOrder M P] {ψ φ : Sentence} (h : Derives (ZFC ∪ {ψ}) φ) (hψ : ∀ p : P, (atom M P).Force Fin.elim0 p ψ.toBasic)
    (p : P) : (atom M P).Force Fin.elim0 p φ.toBasic := by
  refine force_dense φ.toBasic fun q _ => ?_
  by_contra hn
  push Not at hn
  -- `q` forces the negation of `φ`
  obtain ⟨G, hq, hG⟩ := exists_gen M q
  have e : vl (M := M) G ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Ext M G) := Subsingleton.elim _ _
  have h1 : Realize (EN (M := M) G) Fin.elim0 φ := h.sound _ _ fun χ hχ => by
    rcases hχ with hχ | rfl
    · exact models_N hG χ hχ
    · rw [← e]; exact (tr hG χ _).2 ⟨q, hq, hψ q⟩
  rw [← e] at h1
  obtain ⟨r, hr, h2⟩ := (tr hG φ _).1 h1
  obtain ⟨s, _, h3, h4⟩ := hq.dir hr
  exact hn s h3 ((atom M P).force_mono _ _ h4 h2)

/-! ## The transfer -/

theorem emptySet_mem : Formula.ex (empty 0) ∈ ZFC := Or.inl .emptySet

/-- **Translation of derivations.** If `φ` is derivable from `ZFC + ψ`, then ZFC derives that every
preordered set forcing `ψ` forces `φ`. -/
theorem derives_star {ψ φ : Sentence} (h : Derives (ZFC ∪ {ψ}) φ) : Derives ZFC (star ψ φ) := by
  refine derives_of_models emptySet_mem fun M _ _ E hE => ?_
  letI : SetModel M := ⟨E, hE⟩
  refine (rd_star (M := M) ψ φ).2 fun P₀ R ho hψ p => ?_
  letI := ordOf ho
  haveI := dfOrder_ordOf ho
  exact forced_of_derives (P := El P₀) h hψ p

/-- ZFC refutes that every preordered set that forces `ψ` forces falsity, if it proves that some
preordered set forces `ψ`. -/
theorem derives_star_bot {ψ : Sentence} (h : Derives ZFC (forceable ψ)) : Derives ZFC (star ψ .bot).neg := by
  refine derives_of_models emptySet_mem fun M _ _ E hE => ?_
  letI : SetModel M := ⟨E, hE⟩
  intro h1
  obtain ⟨P₀, R, ho, h2⟩ := (rd_forceable (M := M) ψ).1 (models_of_derives h E hE)
  obtain ⟨x, hx⟩ := ho.ne
  exact (rd_star (M := M) ψ .bot).1 h1 P₀ R ho h2 ⟨x, hx⟩

/-- **Relative consistency by translation**: only syntactic objects occur in the statement and in the
composition. -/
theorem consistent_of_forceable {ψ : Sentence} (h : Derives ZFC (forceable ψ)) (hc : Consistent ZFC) :
    Consistent (ZFC ∪ {ψ}) := by
  intro n hd
  have h1 : Derives (ZFC ∪ {ψ}) .bot := derives_bot_zero (Or.inl emptySet_mem) hd
  have h2 : Derives ZFC .bot := (derives_star_bot h).impE (derives_star h1)
  exact hc 0 (by rwa [at_zero])

#print axioms models_N
#print axioms derives_star
#print axioms consistent_of_forceable

end Puente
