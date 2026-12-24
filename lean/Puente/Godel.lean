module

public import Puente.EtapaL
public import Puente.GCH

@[expose] public section


set_option linter.style.haveILetI false

/-!
# Gödel's theorem on GCH, by translation of derivations, and the final relative consistency

Audit development (Claude Opus 5.6). `onF` and `eF` are formulas of the language of membership which define, in
*every* model of ZFC, the class of the ordinals and the constructible relation on it. `itp φ` is the relativization of
`φ` to that structure. ZFC derives `itp φ` for all the axioms `φ` of ZFC + GCH.
-/

namespace Puente
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula OAI.PartitionConsistency.SetLanguage Erdos1176.Sent

/-! ## The formulas -/

/-- The rule with bounded quantifiers, `x` belongs to the set coded by `y`, with its formula. Variables: `y`, `x`. -/
def ruleU : Uni (n := 2) (fun _ U lt E v => Phi (fun z => U z ∧ lt z v.1.2) lt E v.2) :=
  Uni.bd (n := 2) (f := fun _ v => v.1.2) (by isv) (Uni.phi (n := 2) (f := fun _ v => v.2) (by isv))

/-- The rule, as a formula with the two symbols `<` and `E`. -/
def ruleF : Fml 2 := ruleU.φ

/-- The variables of `toF`, after `0 = e`. -/
def fv : {n : ℕ} → Vr n → Fin (n + 1)
  | _, .last => Fin.last _
  | _, .up i => (fv i).castSucc

/-- The formula with `<` read as membership, and `E` as the set of pairs `e`. Variable `0 = e`. -/
def toF : {n : ℕ} → Fml n → Formula (n + 1)
  | _, .lt i j => .mem (fv i) (fv j)
  | _, .mem i j => edge 0 (fv i) (fv j)
  | _, .eq i j => .equal (fv i) (fv j)
  | _, .neg φ => (toF φ).neg
  | _, .and φ ψ => (toF φ).conj (toF ψ)
  | _, .ex φ => .ex (toF φ)

/-- "`x` is an ordinal": a transitive set of transitive sets. -/
def onF : Formula 1 :=
  (bAll 0 (bAll 1 (.mem 2 0))).conj (bAll 0 (bAll 1 (bAll 2 (.mem 3 1))))

/-- "`e` is the constructible relation on `d`". Variables: `0 = d`, `1 = e`. -/
def apF : Formula 2 :=
  bAll 0 (bAll 0 ((edge 1 2 3).iff ((Formula.mem 2 3).conj (rename ![1, 3, 2] (toF ruleF)))))

/-- "`x` belongs to `y` in the constructible structure". Variables: `0 = x`, `1 = y`. -/
def eF : Formula 2 :=
  .ex (.ex ((rename ![2] onF).conj ((rename ![2, 3] apF).conj ((Formula.mem 0 2).conj ((Formula.mem 1 2).conj (edge 3 0 1))))))

/-- **The relativization to the constructible structure.** -/
def itp : {n : ℕ} → Formula n → Formula n
  | _, .bot => .bot
  | _, .mem i j => rename ![i, j] eF
  | _, .equal i j => .equal i j
  | _, .imp φ ψ => (itp φ).imp (itp ψ)
  | _, .conj φ ψ => (itp φ).conj (itp ψ)
  | _, .disj φ ψ => (itp φ).disj (itp ψ)
  | n, .all φ => .all ((rename ![Fin.last n] onF).imp (itp φ))
  | n, .ex φ => .ex ((rename ![Fin.last n] onF).conj (itp φ))

/-! ## Reading them -/

section
variable {M : Type} [SetModel M]

/-- The assignment for `toF`. -/
def ev (e : M) : {n : ℕ} → Tp M n → Fin (n + 1) → M
  | 0, _ => fun _ => e
  | _ + 1, v => Fin.snoc (ev e v.1) v.2

theorem ev_fv (e : M) : ∀ {n : ℕ} (i : Vr n) (v : Tp M n), ev e v (fv i) = i.get v
  | _, .last, v => by simp only [ev, fv, Fin.snoc_last]; rfl
  | _, .up i, v => by simp only [ev, fv, Fin.snoc_castSucc, ev_fv e i]; rfl

theorem ev_zero (e : M) : ∀ {n : ℕ} (v : Tp M n), ev e v 0 = e
  | 0, _ => rfl
  | n + 1, v => by
    change (Fin.snoc (ev e v.1) v.2 : Fin (n + 2) → M) (Fin.castSucc 0) = e
    rw [Fin.snoc_castSucc, ev_zero e v.1]

theorem rd_toF (e : M) : ∀ {n : ℕ} (φ : Fml n) (v : Tp M n), Realize SetModel.E (ev e v) (toF φ) ↔
    Sat (fun _ => True) (fun a b : M => a ε b) (fun a b => pr a b ε e) v φ := by
  intro n φ
  induction φ with
  | lt i j => intro v; simp only [toF, Realize, ev_fv, Sat]
  | mem i j => intro v; simp only [toF, rd_edge', ev_fv, ev_zero, Sat]
  | eq i j => intro v; simp only [toF, Realize, ev_fv, Sat]
  | neg φ ih => intro v; simp only [toF, Realize, ih, Sat]
  | and φ ψ h1 h2 => intro v; simp only [toF, Realize, h1, h2, Sat]
  | ex φ ih =>
    intro v
    simp only [toF, Realize, Sat, true_and]
    exact exists_congr fun x => ih (v, x)

theorem rd_rule (e y x : M) : Realize SetModel.E ![e, y, x] (toF ruleF) ↔
    Phi (fun z => z ε y) (fun a b : M => a ε b) (fun a b => pr a b ε e) x := by
  have h1 : (![e, y, x] : Fin 3 → M) = ev e (n := 2) (((), y), x) := by funext i; fin_cases i <;> rfl
  rw [h1]
  refine (rd_toF e (n := 2) ruleF (((), y), x)).trans ?_
  have h2 := ruleU.h M (fun _ => True) (fun a b => a ε b) (fun a b => pr a b ε e) (((), y), x)
  simp only [true_and] at h2
  exact h2.symm

theorem rd_onF (x : M) : Realize SetModel.E ![x] onF ↔ On x := by
  simp only [onF, Realize, rd_bAll]; rfl

theorem rd_apF (d e : M) : Realize SetModel.E ![d, e] apF ↔ Ap d e := by
  have h : ∀ u w : M, (Fin.snoc (Fin.snoc ![d, e] u : Fin 3 → M) w : Fin 4 → M) ∘ ![1, 3, 2] = ![e, w, u] := by
    intro u w; funext i; fin_cases i <;> rfl
  simp only [apF, Realize, rd_bAll, rd_edge', realize_rename, h, rd_rule]
  unfold Ap
  refine forall_congr' fun u => imp_congr_right fun _ => forall_congr' fun w => imp_congr_right fun _ => ?_
  exact iff_def.symm

theorem rd_eF (x y : M) : Realize SetModel.E ![x, y] eF ↔ EM x y := by
  have h1 : ∀ d e : M, (Fin.snoc (Fin.snoc ![x, y] d : Fin 3 → M) e : Fin 4 → M) ∘ ![2] = ![d] := by
    intro d e; funext i; fin_cases i; rfl
  have h2 : ∀ d e : M, (Fin.snoc (Fin.snoc ![x, y] d : Fin 3 → M) e : Fin 4 → M) ∘ ![2, 3] = ![d, e] := by
    intro d e; funext i; fin_cases i <;> rfl
  simp only [eF, Realize, rd_edge', realize_rename, h1, h2, rd_onF, rd_apF]
  rfl

theorem val_snoc {n : ℕ} (v : Fin n → Od M) (x : Od M) :
    (Fin.snoc (fun i => (v i).1) x.1 : Fin (n + 1) → M) = fun i => ((Fin.snoc v x : Fin (n + 1) → Od M) i).1 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

/-- **The relativization is the truth in the constructible structure.** -/
theorem rd_itp : ∀ {n : ℕ} (φ : Formula n) (v : Fin n → Od M),
    Realize SetModel.E (fun i => (v i).1) (itp φ) ↔ Realize EE v φ := by
  intro n φ
  have hon : ∀ {n : ℕ} (v : Fin n → M) (x : M),
      Realize SetModel.E (Fin.snoc v x : Fin (n + 1) → M) (rename ![Fin.last n] onF) ↔ On x := fun {n} v x => by
    rw [realize_rename, show (Fin.snoc v x : Fin (n + 1) → M) ∘ ![Fin.last n] = ![x] from by
      funext i; fin_cases i; exact Fin.snoc_last (α := fun _ => M) x v]
    exact rd_onF x
  induction φ with
  | bot => intro v; rfl
  | mem i j =>
    intro v
    simp only [itp, realize_rename, Realize]
    rw [show (fun i => (v i).1) ∘ ![i, j] = ![(v i).1, (v j).1] from by funext i; fin_cases i <;> rfl]
    exact rd_eF _ _
  | equal i j => intro v; simp only [itp, Realize]; exact Subtype.ext_iff.symm
  | imp φ ψ h1 h2 => intro v; simp only [itp, Realize, h1, h2]
  | conj φ ψ h1 h2 => intro v; simp only [itp, Realize, h1, h2]
  | disj φ ψ h1 h2 => intro v; simp only [itp, Realize, h1, h2]
  | all φ ih =>
    intro v
    simp only [itp, Realize, hon]
    refine ⟨fun h x => ?_, fun h x hx => ?_⟩
    · have := h x.1 x.2; rwa [val_snoc, ih] at this
    · have := h ⟨x, hx⟩; rw [← ih, ← val_snoc] at this; exact this
  | ex φ ih =>
    intro v
    simp only [itp, Realize, hon]
    refine ⟨fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, ?_⟩, fun ⟨x, h⟩ => ⟨x.1, x.2, ?_⟩⟩
    · rw [← ih, ← val_snoc]; exact h
    · rw [val_snoc, ih]; exact h

theorem rd_itp_sentence (φ : Sentence) : Realize (SetModel.E (M := M)) Fin.elim0 (itp φ) ↔
    Realize (EE (M := M)) Fin.elim0 φ := by
  rw [← rd_itp φ Fin.elim0]
  rw [show (fun i => ((Fin.elim0 : Fin 0 → Od M) i).1) = (Fin.elim0 : Fin 0 → M) from Subsingleton.elim _ _]

/-- The constructible structure is a model of ZFC + GCH. -/
theorem models_L_GCH : Models (EE (M := M)) (ZFC ∪ {GCH}) := by
  rintro φ (hφ | rfl)
  · exact models_L φ hφ
  · letI := modelL M
    exact (gch_iff (N := Od M)).2 gch_L

end

/-! ## The theorems -/

/-- **ZFC derives the relativization of every axiom of ZFC + GCH.** -/
theorem derives_itp_axiom {φ : Sentence} (hφ : φ ∈ ZFC ∪ {GCH}) : Derives ZFC (itp φ) := by
  refine derives_of_models emptySet_mem fun M _ _ E hE => ?_
  letI : SetModel M := ⟨E, hE⟩
  exact (rd_itp_sentence (M := M) φ).2 (models_L_GCH φ hφ)

/-- **Translation of derivations** from ZFC + GCH to ZFC. -/
theorem derives_itp {φ : Sentence} (h : Derives (ZFC ∪ {GCH}) φ) : Derives ZFC (itp φ) := by
  refine derives_of_models emptySet_mem fun M _ _ E hE => ?_
  letI : SetModel M := ⟨E, hE⟩
  exact (rd_itp_sentence (M := M) φ).2 (h.sound _ _ models_L_GCH)

/-- **Gödel**: the relative consistency of GCH. A derivation of falsity is translated to a derivation of falsity. -/
theorem consistent_GCH (hc : Consistent ZFC) : Consistent (ZFC ∪ {GCH}) := by
  intro n hd
  have h1 : Derives ZFC (itp .bot) := derives_itp (derives_bot_zero (Or.inl emptySet_mem) hd)
  exact hc 0 (by rw [at_zero]; exact h1)

/-- The translation of a derivation from ZFC + GCH + ¬Q: relativization of "every preordered set that forces GCH and the
negation of Problem 1176 forces `φ`". -/
theorem derives_translation {φ : Sentence} (h : Derives (ZFC ∪ {GCH.conj Q.neg}) φ) :
    Derives ZFC (itp (star (GCH.conj Q.neg) φ)) :=
  derives_itp ((derives_star h).weaken Set.subset_union_left)

/-- ZFC refutes the translation of falsity. -/
theorem refutes_translation : Derives ZFC (itp (star (GCH.conj Q.neg) .bot)).neg := by
  refine derives_itp (φ := (star (GCH.conj Q.neg) .bot).neg) ?_
  refine derives_of_models (Or.inl emptySet_mem) fun M _ _ E hE => ?_
  let _ : SetModel M := ⟨E, fun φ hφ => hE φ (Or.inl hφ)⟩
  intro h4
  obtain ⟨P₀, R, ho, h5⟩ := (rd_forceable (M := M) (GCH.conj Q.neg)).1 (models_of_derives gch_derives_forceable E hE)
  obtain ⟨x, hx⟩ := ho.ne
  exact (rd_star (M := M) (GCH.conj Q.neg) .bot).1 h4 P₀ R ho h5 ⟨x, hx⟩

/-- **Con(ZFC) → Con(ZFC + GCH + ¬Q)**, with no hypothesis left. -/
theorem main_relative_consistency (hc : Consistent ZFC) : Consistent (ZFC ∪ {GCH, Q.neg}) :=
  relative_consistency_of_L consistent_GCH hc

-- The translation of falsity is falsity, by computation.
example : itp (.bot : Sentence) = .bot := rfl

#print axioms derives_itp_axiom
#print axioms derives_itp
#print axioms consistent_GCH
#print axioms derives_translation
#print axioms refutes_translation
#print axioms main_relative_consistency

end Puente
