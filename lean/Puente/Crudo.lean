module

public import OAI.SetTheory.PartitionConsistency.Logic.GroundModels

@[expose] public section


/-!
# Relations definable with parameters

Audit development (Claude Opus 5.6). `(M, E)` is an arbitrary structure.
-/

namespace Puente
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula

variable {M : Type} (E : M → M → Prop)

/-- `R` is first-order definable over `(M, E)`, with finitely many parameters from `M`. -/
def DefT {n : ℕ} (R : (Fin n → M) → Prop) : Prop :=
  ∃ (m : ℕ) (p : Formula (m + n)) (w : Fin m → M), ∀ v, R v ↔ Realize E (Fin.append w v) p

variable {E}

theorem snoc_append {m n : ℕ} (w : Fin m → M) (v : Fin n → M) (x : M) :
    (Fin.snoc (Fin.append w v) x : Fin (m + n + 1) → M) = Fin.append w (Fin.snoc v x : Fin (n + 1) → M) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    have : (Fin.last (m + n) : Fin (m + n + 1)) = Fin.natAdd m (Fin.last n) := rfl
    rw [this, Fin.append_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · have : (Fin.castAdd n a).castSucc = Fin.castAdd (n + 1) a := rfl
      rw [this, Fin.append_left, Fin.append_left]
    · have : (Fin.natAdd m b).castSucc = Fin.natAdd m b.castSucc := rfl
      rw [this, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

namespace DefT
variable {n k : ℕ} {R S : (Fin n → M) → Prop}

theorem congr (h : DefT E R) (e : ∀ v, S v ↔ R v) : DefT E S := by
  obtain ⟨m, p, w, hp⟩ := h
  exact ⟨m, p, w, fun v => (e v).trans (hp v)⟩

theorem of_formula (p : Formula n) : DefT E (fun v => Realize E v p) := by
  refine ⟨0, rename (Fin.natAdd 0) p, Fin.elim0, fun v => ?_⟩
  rw [realize_rename]
  have : Fin.append (Fin.elim0 : Fin 0 → M) v ∘ Fin.natAdd 0 = v := by
    funext i; simp
  rw [this]

theorem mem (i j : Fin n) : DefT E (fun v : Fin n → M => E (v i) (v j)) := of_formula (.mem i j)
theorem eq (i j : Fin n) : DefT E (fun v : Fin n → M => v i = v j) := of_formula (.equal i j)

theorem eqc (i : Fin n) (c : M) : DefT E (fun v : Fin n → M => v i = c) := by
  refine ⟨1, .equal (Fin.natAdd 1 i) (Fin.castAdd n 0), fun _ => c, fun v => ?_⟩
  simp [Realize]

theorem memc (i : Fin n) (c : M) : DefT E (fun v : Fin n → M => E (v i) c) := by
  refine ⟨1, .mem (Fin.natAdd 1 i) (Fin.castAdd n 0), fun _ => c, fun v => ?_⟩
  simp [Realize]

/-- Both formulas with the same parameters. -/
theorem merge (hR : DefT E R) (hS : DefT E S) : ∃ (m : ℕ) (p q : Formula (m + n)) (w : Fin m → M),
    (∀ v, R v ↔ Realize E (Fin.append w v) p) ∧ ∀ v, S v ↔ Realize E (Fin.append w v) q := by
  obtain ⟨m, p, w, hp⟩ := hR
  obtain ⟨m', q, w', hq⟩ := hS
  let r : Fin (m + n) → Fin (m + m' + n) :=
    Fin.addCases (fun i => Fin.castAdd n (Fin.castAdd m' i)) (Fin.natAdd (m + m'))
  let r' : Fin (m' + n) → Fin (m + m' + n) :=
    Fin.addCases (fun i => Fin.castAdd n (Fin.natAdd m i)) (Fin.natAdd (m + m'))
  refine ⟨m + m', rename r p, rename r' q, Fin.append w w', fun v => ?_, fun v => ?_⟩
  · have h : Fin.append (Fin.append w w') v ∘ r = Fin.append w v := by
      funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [r]
    rw [realize_rename, h]; exact hp v
  · have h : Fin.append (Fin.append w w') v ∘ r' = Fin.append w' v := by
      funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [r']
    rw [realize_rename, h]; exact hq v

theorem and (hR : DefT E R) (hS : DefT E S) : DefT E (fun v => R v ∧ S v) := by
  obtain ⟨m, p, q, w, hp, hq⟩ := merge hR hS
  exact ⟨m, .conj p q, w, fun v => by simp only [Realize, hp v, hq v]⟩

theorem or (hR : DefT E R) (hS : DefT E S) : DefT E (fun v => R v ∨ S v) := by
  obtain ⟨m, p, q, w, hp, hq⟩ := merge hR hS
  exact ⟨m, .disj p q, w, fun v => by simp only [Realize, hp v, hq v]⟩

theorem imp (hR : DefT E R) (hS : DefT E S) : DefT E (fun v => R v → S v) := by
  obtain ⟨m, p, q, w, hp, hq⟩ := merge hR hS
  exact ⟨m, .imp p q, w, fun v => by simp only [Realize, hp v, hq v]⟩

theorem iff (hR : DefT E R) (hS : DefT E S) : DefT E (fun v => R v ↔ S v) :=
  ((hR.imp hS).and (hS.imp hR)).congr fun _ => iff_def

theorem false : DefT E (fun _ : Fin n → M => False) := of_formula .bot

theorem not (hR : DefT E R) : DefT E (fun v => ¬ R v) := hR.imp false

theorem ex {R : (Fin n → M) → M → Prop}
    (h : DefT E (fun v : Fin (n + 1) → M => R (Fin.init v) (v (Fin.last n)))) :
    DefT E (fun v => ∃ x, R v x) := by
  obtain ⟨m, p, w, hp⟩ := h
  refine ⟨m, .ex p, w, fun v => ?_⟩
  simp only [Realize]
  refine exists_congr fun x => ?_
  have := hp (Fin.snoc v x)
  simp only [Fin.init_snoc, Fin.snoc_last] at this
  rw [this, ← snoc_append]

theorem all {R : (Fin n → M) → M → Prop}
    (h : DefT E (fun v : Fin (n + 1) → M => R (Fin.init v) (v (Fin.last n)))) :
    DefT E (fun v => ∀ x, R v x) :=
  (h.not.ex (R := fun v x => ¬ R v x)).not.congr fun _ => by simp

/-- Renaming of the variables. -/
theorem comp {R : (Fin k → M) → Prop} (h : DefT E R) (r : Fin k → Fin n) :
    DefT E (fun v : Fin n → M => R (v ∘ r)) := by
  obtain ⟨m, p, w, hp⟩ := h
  let r' : Fin (m + k) → Fin (m + n) := Fin.addCases (Fin.castAdd n) (fun i => Fin.natAdd m (r i))
  refine ⟨m, rename r' p, w, fun v => ?_⟩
  have : Fin.append w v ∘ r' = Fin.append w (v ∘ r) := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [r']
  rw [realize_rename, this]
  exact hp _

theorem rel1 {R : M → Prop} (h : DefT E (fun v : Fin 1 → M => R (v 0))) (i : Fin n) :
    DefT E (fun v : Fin n → M => R (v i)) := h.comp (fun _ => i)

theorem rel2 {R : M → M → Prop} (h : DefT E (fun v : Fin 2 → M => R (v 0) (v 1))) (i j : Fin n) :
    DefT E (fun v : Fin n → M => R (v i) (v j)) := h.comp ![i, j]

theorem rel3 {R : M → M → M → Prop} (h : DefT E (fun v : Fin 3 → M => R (v 0) (v 1) (v 2)))
    (i j l : Fin n) : DefT E (fun v : Fin n → M => R (v i) (v j) (v l)) := h.comp ![i, j, l]

/-- A parameter in the last place. -/
theorem snocc {R : (Fin (n + 1) → M) → Prop} (h : DefT E R) (c : M) :
    DefT E (fun v : Fin n → M => R (Fin.snoc v c)) := by
  have := ((h.and (eqc (Fin.last n) c)).congr (S := fun v => R (Fin.snoc (Fin.init v) (v (Fin.last n))) ∧
    v (Fin.last n) = c) fun v => by rw [Fin.snoc_init_self])
  refine (ex (R := fun v x => R (Fin.snoc v x) ∧ x = c) this).congr fun v => ?_
  constructor
  · exact fun h => ⟨c, h, rfl⟩
  · rintro ⟨x, h, rfl⟩; exact h

end DefT

/-- Decomposes the definability of a relation between tuples. -/
macro "crudo" : tactic => `(tactic| repeat' first
  | assumption
  | exact DefT.mem _ _ | exact DefT.eq _ _ | exact DefT.eqc _ _ | exact DefT.memc _ _
  | exact DefT.false
  | exact DefT.rel1 (by assumption) _
  | exact DefT.rel2 (by assumption) _ _
  | exact DefT.rel3 (by assumption) _ _ _
  | apply DefT.and | apply DefT.or | apply DefT.iff | apply DefT.not
  | refine DefT.ex ?_ | refine DefT.all ?_ | apply DefT.imp)

example : DefT E (fun v : Fin 2 → M => ∀ x, E x (v 0) → ∃ y, E y (v 1) ∧ ¬ x = y) := by crudo

end Puente
