module
-- Modified for the Lean 4.36 module system. See NOTICE for upstream sources.

public import Erdos1176.Proof.Sentence
public import OAI.SetTheory.PartitionConsistency.Forcing.SymmetricChoice
public import OAI.SetTheory.PartitionConsistency.Forcing.EquivariantMixing

@[expose] public section


/-!
# The full forcing extension by an arbitrary poset, and the forcing of the basic formulas

Generalised to an arbitrary partial order `P` with top from `OCA/Final/System.lean` and `OCA/Final/Toolkit.lean` of
`fireflySentinel-experiments/open-coloring-axiom` (Apache 2.0), which in turn specialise files of `openai/math`,
`lean/OAI/SetTheory/PartitionConsistency` (Apache 2.0). Changes: the poset is a variable, universes are general.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
set_option linter.unusedSectionVars false

namespace Erdos1176.Force

universe u

noncomputable section

section system
variable (P : Type u) [Preorder P]

def pcode (b : P) : ZFSet.{u} := (Ordinal.typein (WellOrderingRel (α := P)) b).toZFSet

theorem pcode_injective : Function.Injective (pcode P) :=
  Ordinal.toZFSet_injective.comp (Ordinal.typein_injective _)

/-- The trivial action of the trivial group on the coded conditions. -/
def action : ConditionAction.{u} Unit where
  conditions := ZFSet.range (pcode P)
  perm := 1

def pcodeEquiv : P ≃ (action P).conditions :=
  Equiv.ofBijective (fun b => ⟨pcode P b, ZFSet.mem_range_self b⟩)
    ⟨fun _ _ h => pcode_injective P (congrArg Subtype.val h), fun x => by
      obtain ⟨x, hx⟩ := x
      obtain ⟨b, rfl⟩ := ZFSet.mem_range.mp hx
      exact ⟨b, rfl⟩⟩

/-- The forcing interpretation of set theory in the generic extension of Lean's universe by `P`. -/
def sys : SymmetricSystem.{u} P Unit where
  action := action P
  codeEquiv := pcodeEquiv P
  order g p q := by
    change (pcodeEquiv P).symm ((pcodeEquiv P) p) ≤ (pcodeEquiv P).symm ((pcodeEquiv P) q) ↔ _
    simp only [Equiv.symm_apply_apply]
  filter := Set.univ
  normal := ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩

end system

variable {P : Type u} [PartialOrder P] [OrderTop P]

theorem sys_move (g : Unit) (p : P) : (sys P).move g p = p := by
  change (pcodeEquiv P).symm ((pcodeEquiv P) p) = p
  rw [Equiv.symm_apply_apply]

/-! ## Collected names -/

/-- The name whose entries are `(f i, c)` for all `c` with `R i c`. -/
def coll {ι : Type (u+1)} [Small.{u} ι] (f : ι → (sys P).Name) (R : ι → P → Prop) : (sys P).Name :=
  (sys P).collect f R ⊤ trivial (fun g _ i p hR => ⟨i, by rw [show g = 1 from rfl]; exact (@MulAction.one_smul _ _ _ SymmetricSystem.Name.instMulAction (f i)).symm, by rwa [sys_move]⟩)

theorem edge_coll {ι : Type (u+1)} [Small.{u} ι] (f : ι → (sys P).Name) (R : ι → P → Prop)
    (ν : (sys P).Name) (c : P) :
    ZFSet.pair ν.raw ((sys P).code c) ∈ (coll f R).raw ↔ ∃ i, R i c ∧ f i = ν := by
  change ZFSet.pair ν.raw ((sys P).code c) ∈ (sys P).collectRaw f R ↔ _
  rw [(sys P).edge_collectRaw]
  constructor
  · rintro ⟨i, p, hR, hν, hc⟩
    obtain rfl := (sys P).code_injective hc
    exact ⟨i, hR, SymmetricSystem.Name.ext hν⟩
  · rintro ⟨i, hR, rfl⟩
    exact ⟨i, c, hR, rfl, rfl⟩

/-- Membership in a collected name. -/
theorem mem_coll {ι : Type (u+1)} [Small.{u} ι] (f : ι → (sys P).Name) (R : ι → P → Prop)
    (ν : (sys P).Name) (p : P) :
    (sys P).atomic.MemF p ν (coll f R) ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ i a, R i a ∧ r ≤ a ∧ (sys P).atomic.EqF r ν (f i) := by
  constructor
  · intro hm q hqp
    obtain ⟨r, hrq, τ, a, he, hra, heq⟩ := (sys P).mem_iff.mp hm q hqp
    obtain ⟨i, hR, rfl⟩ := (edge_coll f R τ a).mp he
    exact ⟨r, hrq, i, a, hR, hra, heq⟩
  · intro h
    apply (sys P).mem_iff.mpr
    intro q hqp
    obtain ⟨r, hrq, i, a, hR, hra, heq⟩ := h q hqp
    exact ⟨r, hrq, f i, a, (edge_coll f R (f i) a).mpr ⟨i, hR, rfl⟩, hra, heq⟩

/-- Members of a collected name with downward closed activation: the value of membership. -/
theorem mem_coll_of_down {ι : Type (u+1)} [Small.{u} ι] (f : ι → (sys P).Name) (R : ι → P → Prop)
    (hR : ∀ i a b, R i a → b ≤ a → R i b) (ν : (sys P).Name) (p : P) :
    (sys P).atomic.MemF p ν (coll f R) ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ i, R i r ∧ (sys P).atomic.EqF r ν (f i) := by
  rw [mem_coll]
  constructor
  · intro h q hqp
    obtain ⟨r, hrq, i, a, hRa, hra, heq⟩ := h q hqp
    exact ⟨r, hrq, i, hR i a r hRa hra, heq⟩
  · intro h q hqp
    obtain ⟨r, hrq, i, hRi, heq⟩ := h q hqp
    exact ⟨r, hrq, i, r, hRi, le_rfl, heq⟩

/-! ## Check names -/

/-- The check name of a ground set. -/
abbrev chk (x : ZFSet.{u}) : (sys P).Name := SymmetricSystem.Name.check (S := sys P) x

/-- Forced equality of check names is equality. -/
theorem chk_eq_of_eqF (x : ZFSet.{u}) : ∀ (y : ZFSet.{u}) (p : P),
    (sys P).atomic.EqF p (chk x) (chk y) → x = y := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
  intro y p h
  have h' := AtomicForcing.eq_iff.mp h
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    have hm : (sys P).atomic.MemF p (chk z) (chk y) :=
      h'.1 (chk z).raw ⊤ (edge_checkName_iff.mpr ⟨z, hz, rfl, rfl⟩) p le_rfl le_top
    obtain ⟨r, -, w, hw, heq⟩ := ((sys P).mem_check y (chk z) p).mp hm p le_rfl
    rw [ih z hz w r heq]
    exact hw
  · intro hz
    have hm : (sys P).atomic.MemF p (chk z) (chk x) :=
      h'.2 (chk z).raw ⊤ (edge_checkName_iff.mpr ⟨z, hz, rfl, rfl⟩) p le_rfl le_top
    obtain ⟨r, -, w, hw, heq⟩ := ((sys P).mem_check x (chk z) p).mp hm p le_rfl
    exact (ih w hw z r ((sys P).atomic.eq_symm heq)) ▸ hw

theorem eqF_chk_iff {x y : ZFSet.{u}} {p : P} :
    (sys P).atomic.EqF p (chk x) (chk y) ↔ x = y :=
  ⟨chk_eq_of_eqF x y p, fun h => h ▸ (sys P).atomic.eq_refl p (chk x)⟩

/-- Forced membership of check names is membership. -/
theorem memF_chk_iff {x y : ZFSet.{u}} {p : P} :
    (sys P).atomic.MemF p (chk x) (chk y) ↔ x ∈ y := by
  constructor
  · intro h
    obtain ⟨r, -, w, hw, heq⟩ := ((sys P).mem_check y (chk x) p).mp h p le_rfl
    exact (chk_eq_of_eqF x w r heq) ▸ hw
  · intro h
    exact (sys P).check_mem_of_mem h p

/-! ## Pairs, functions, injections -/

namespace Tk

/-- The name for the Kuratowski pair. -/
def opair (σ τ : (sys P).Name) : (sys P).Name := (σ.pair σ).pair (σ.pair τ)

theorem mem_pair_left (p : P) (σ τ : (sys P).Name) : (sys P).atomic.MemF p σ (σ.pair τ) :=
  ((sys P).mem_pair σ τ σ p).mpr (fun q _ => ⟨q,le_rfl,Or.inl ((sys P).atomic.eq_refl q σ)⟩)

theorem mem_pair_right (p : P) (σ τ : (sys P).Name) : (sys P).atomic.MemF p τ (σ.pair τ) :=
  ((sys P).mem_pair σ τ τ p).mpr (fun q _ => ⟨q,le_rfl,Or.inr ((sys P).atomic.eq_refl q τ)⟩)

theorem eq_pair_congr {p : P} {σ σ' τ τ' : (sys P).Name}
    (hσ : (sys P).atomic.EqF p σ σ') (hτ : (sys P).atomic.EqF p τ τ') :
    (sys P).atomic.EqF p (σ.pair τ) (σ'.pair τ') := by
  apply (sys P).eq_of_same_members
  intro ν q hqp
  rw [(sys P).mem_pair,(sys P).mem_pair]
  constructor
  · intro h r hrq
    obtain ⟨s,hsr,h | h⟩ := h r hrq
    · exact ⟨s,hsr,Or.inl ((sys P).atomic.eq_trans h ((sys P).atomic.eq_mono (hsr.trans (hrq.trans hqp)) hσ))⟩
    · exact ⟨s,hsr,Or.inr ((sys P).atomic.eq_trans h ((sys P).atomic.eq_mono (hsr.trans (hrq.trans hqp)) hτ))⟩
  · intro h r hrq
    obtain ⟨s,hsr,h | h⟩ := h r hrq
    · exact ⟨s,hsr,Or.inl ((sys P).atomic.eq_trans h
        ((sys P).atomic.eq_symm ((sys P).atomic.eq_mono (hsr.trans (hrq.trans hqp)) hσ)))⟩
    · exact ⟨s,hsr,Or.inr ((sys P).atomic.eq_trans h
        ((sys P).atomic.eq_symm ((sys P).atomic.eq_mono (hsr.trans (hrq.trans hqp)) hτ)))⟩

theorem mem_singleton (p : P) (σ τ : (sys P).Name) :
    (sys P).atomic.MemF p σ (τ.pair τ) ↔ (sys P).atomic.EqF p σ τ := by
  rw [(sys P).mem_pair]
  constructor
  · intro h
    apply (sys P).atomic_regular.1
    intro q hqp
    obtain ⟨r,hrq,h | h⟩ := h q hqp <;> exact ⟨r,hrq,h⟩
  · intro h q hqp
    exact ⟨q,le_rfl,Or.inl ((sys P).atomic.eq_mono hqp h)⟩

theorem eq_pair_singleton {p : P} {σ τ ν : (sys P).Name}
    (he : (sys P).atomic.EqF p (σ.pair τ) (ν.pair ν)) :
    (sys P).atomic.EqF p σ ν ∧ (sys P).atomic.EqF p τ ν := by
  constructor
  · exact (mem_singleton p σ ν).mp
      (((sys P).atomic.mem_congr ((sys P).atomic.eq_refl p σ) he).mp (mem_pair_left p σ τ))
  · exact (mem_singleton p τ ν).mp
      (((sys P).atomic.mem_congr ((sys P).atomic.eq_refl p τ) he).mp (mem_pair_right p σ τ))

/-- Cancellation for unordered pairs with a common first entry. -/
theorem eq_pair_cancel_left {p : P} {σ τ ν : (sys P).Name}
    (he : (sys P).atomic.EqF p (σ.pair τ) (σ.pair ν)) : (sys P).atomic.EqF p τ ν := by
  apply (sys P).atomic_regular.1
  intro q hqp
  have hm := ((sys P).atomic.mem_congr ((sys P).atomic.eq_refl p τ) he).mp (mem_pair_right p σ τ)
  obtain ⟨r,hrq,h | h⟩ := ((sys P).mem_pair σ ν τ p).mp hm q hqp
  · have hs := eq_pair_congr ((sys P).atomic.eq_refl r σ) h
    have h' := (sys P).atomic.eq_trans ((sys P).atomic.eq_symm ((sys P).atomic.eq_mono (hrq.trans hqp) he)) hs
    exact ⟨r,hrq,(sys P).atomic.eq_trans h ((sys P).atomic.eq_symm (eq_pair_singleton h').2)⟩
  · exact ⟨r,hrq,h⟩

theorem eq_opair_congr {p : P} {σ σ' τ τ' : (sys P).Name}
    (hσ : (sys P).atomic.EqF p σ σ') (hτ : (sys P).atomic.EqF p τ τ') :
    (sys P).atomic.EqF p (opair σ τ) (opair σ' τ') :=
  eq_pair_congr (eq_pair_congr hσ hσ) (eq_pair_congr hσ hτ)

/-- Injectivity of ordered-pair names is a forcing theorem, not an assumption
on the name quotient. -/
theorem eq_opair_iff {p : P} {σ σ' τ τ' : (sys P).Name} :
    (sys P).atomic.EqF p (opair σ τ) (opair σ' τ') ↔
      (sys P).atomic.EqF p σ σ' ∧ (sys P).atomic.EqF p τ τ' := by
  constructor
  · intro he
    have hσ : (sys P).atomic.EqF p σ σ' := by
      apply (sys P).atomic_regular.1
      intro q hqp
      have hm := ((sys P).atomic.mem_congr ((sys P).atomic.eq_refl p (σ.pair σ)) he).mp
        (mem_pair_left p (σ.pair σ) (σ.pair τ))
      obtain ⟨r,hrq,h | h⟩ := ((sys P).mem_pair (σ'.pair σ') (σ'.pair τ') (σ.pair σ) p).mp hm q hqp
      · exact ⟨r,hrq,(eq_pair_singleton h).1⟩
      · exact ⟨r,hrq,(sys P).atomic.eq_symm (eq_pair_singleton ((sys P).atomic.eq_symm h)).1⟩
    refine ⟨hσ,?_⟩
    have h := (sys P).atomic.eq_trans ((sys P).atomic.eq_symm (eq_opair_congr hσ ((sys P).atomic.eq_refl p τ))) he
    have h' := eq_pair_cancel_left h
    exact eq_pair_cancel_left h'
  · rintro ⟨hσ,hτ⟩
    exact eq_opair_congr hσ hτ

/-- The pure first-order unordered-pair formula agrees with the canonical name. -/
theorem forces_unorderedPair {n} (v : Fin n → (sys P).Name) (p : P) (a x y : Fin n) :
    (sys P).Forces v p (SetLanguage.unorderedPair a x y) ↔
      (sys P).atomic.EqF p (v a) ((v x).pair (v y)) := by
  simp only [SymmetricSystem.Forces,SetLanguage.unorderedPair,Formula.iff,
    (sys P).atomic.forceFormula_rename (sys P).atomic_regular,(sys P).atomic.forceFormula_all (sys P).atomic_regular,
    (sys P).atomic.forceFormula_imp (sys P).atomic_regular,ForcingQuotient.AtomicData.forceFormula_conj,
    ForcingQuotient.AtomicData.forceFormula_mem,ForcingQuotient.AtomicData.forceFormula_disj,
    ForcingQuotient.AtomicData.forceFormula_equal]
  constructor
  · intro h
    apply (sys P).eq_of_same_members
    intro ν q hqp
    rw [(sys P).mem_pair]
    exact ⟨(h ν).1 q hqp,(h ν).2 q hqp⟩
  · intro he ν
    constructor
    · intro q hqp hm
      exact ((sys P).mem_pair _ _ ν q).mp
        (((sys P).atomic.mem_congr ((sys P).atomic.eq_refl q ν) ((sys P).atomic.eq_mono hqp he)).mp hm)
    · intro q hqp hm
      exact ((sys P).atomic.mem_congr ((sys P).atomic.eq_refl q ν) ((sys P).atomic.eq_mono hqp he)).mpr
        (((sys P).mem_pair _ _ ν q).mpr hm)

/-- The pure first-order Kuratowski-pair formula agrees with the canonical name. -/
theorem forces_orderedPair {n} (v : Fin n → (sys P).Name) (p : P) (a x y : Fin n) :
    (sys P).Forces v p (SetLanguage.orderedPair a x y) ↔
      (sys P).atomic.EqF p (v a) (opair (v x) (v y)) := by
  simp only [SymmetricSystem.Forces,SetLanguage.orderedPair,(sys P).atomic.forceFormula_rename (sys P).atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_ex,ForcingQuotient.AtomicData.forceFormula_conj,
    forces_unorderedPair]
  constructor
  · intro h
    apply (sys P).atomic_regular.1
    intro q hqp
    obtain ⟨r,hrq,A,h⟩ := h q hqp
    obtain ⟨s,hsr,B,hA,hB,hp⟩ := h r le_rfl
    exact ⟨s,hsr.trans hrq,(sys P).atomic.eq_trans hp (eq_pair_congr hA hB)⟩
  · intro h q hqp
    refine ⟨q,le_rfl,(v x).pair (v x),?_⟩
    intro r hrq
    exact ⟨r,le_rfl,(v x).pair (v y),(sys P).atomic.eq_refl _ _, (sys P).atomic.eq_refl _ _,
      (sys P).atomic.eq_mono (hrq.trans hqp) h⟩

/-- Application is the forcing of the literal internal ordered-pair graph
formula. It does not replace a set function by an external function. -/
def App (p : P) (f x y : (sys P).Name) : Prop :=
  (sys P).Forces ![f,x,y] p (SetLanguage.edge 0 1 2)

theorem forces_edge {n} (v : Fin n → (sys P).Name) (p : P) (f x y : Fin n) :
    (sys P).Forces v p (SetLanguage.edge f x y) ↔ App p (v f) (v x) (v y) := by
  simp only [App, SymmetricSystem.Forces, SetLanguage.edge, (sys P).atomic.forceFormula_rename (sys P).atomic_regular]
  have hv : v ∘ ![f,x,y] = ![v f,v x,v y] ∘ ![0,1,2] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]

theorem app_mono {p q : P} {f x y : (sys P).Name} (h : q ≤ p) (ha : App p f x y) :
    App q f x y := (sys P).atomic.forceFormula_mono h ha

theorem app_congr {p : P} {f f' x x' y y' : (sys P).Name}
    (hf : (sys P).atomic.EqF p f f') (hx : (sys P).atomic.EqF p x x') (hy : (sys P).atomic.EqF p y y') :
    App p f x y ↔ App p f' x' y' := by
  apply (sys P).atomic.forceFormula_tuple_congr
  intro i
  fin_cases i <;> assumption

/-- Internal application is literal membership of the Kuratowski-pair name. -/
theorem app_iff_mem_opair (p : P) (f x y : (sys P).Name) :
    App p f x y ↔ (sys P).atomic.MemF p (opair x y) f := by
  simp only [App,SymmetricSystem.Forces,SetLanguage.edge,(sys P).atomic.forceFormula_rename (sys P).atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_ex,ForcingQuotient.AtomicData.forceFormula_conj,
    ForcingQuotient.AtomicData.forceFormula_mem,forces_orderedPair]
  constructor
  · intro h
    apply (sys P).atomic_regular.2
    intro q hqp
    obtain ⟨r,hrq,z,hm,he⟩ := h q hqp
    exact ⟨r,hrq,((sys P).atomic.mem_congr he ((sys P).atomic.eq_refl r f)).mp hm⟩
  · intro h q hqp
    exact ⟨q,le_rfl,opair x y,(sys P).atomic.mem_mono hqp h,(sys P).atomic.eq_refl _ _⟩

/-- The totality/uniqueness conjunct of the internal set-function sentence. -/
theorem functionOn_total {n} (v : Fin n → (sys P).Name) (p : P) (f d : Fin n)
    (hf : (sys P).Forces v p (SetLanguage.functionOn f d))
    (x : (sys P).Name) {q : P} (hqp : q ≤ p) (hx : (sys P).atomic.MemF q x (v d)) :
    ∀ r, r ≤ q → ∃ s, s ≤ r ∧ ∃ y : (sys P).Name, App s (v f) x y ∧
      ∀ z : (sys P).Name, ∀ t, t ≤ s → App t (v f) x z → (sys P).atomic.EqF t z y := by
  simp only [SymmetricSystem.Forces,SetLanguage.functionOn,(sys P).atomic.forceFormula_rename (sys P).atomic_regular,
    (sys P).atomic.forceFormula_all (sys P).atomic_regular,(sys P).atomic.forceFormula_imp (sys P).atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj,ForcingQuotient.AtomicData.forceFormula_ex,
    ForcingQuotient.AtomicData.forceFormula_mem,ForcingQuotient.AtomicData.forceFormula_equal,
    forces_edge] at hf
  exact hf.2 x q hqp hx

theorem forces_nonempty {n} (v : Fin n → (sys P).Name) (p : P) (a : Fin n) :
    (sys P).Forces v p (SetLanguage.nonempty a) ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ x : (sys P).Name, (sys P).atomic.MemF r x (v a) := by
  simp only [SymmetricSystem.Forces,SetLanguage.nonempty,(sys P).atomic.forceFormula_rename (sys P).atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_ex,ForcingQuotient.AtomicData.forceFormula_mem]
  rfl

/-- Unpacking a choice function retains exactly the original graph formula. -/
theorem forces_choiceOn {n} (v : Fin n → (sys P).Name) (p : P) (c a : Fin n) :
    (sys P).Forces v p (SetLanguage.choiceOn c a) ↔
      (sys P).Forces ![v c,v a] p (SetLanguage.functionOn 0 1) ∧
      ∀ x : (sys P).Name, ∀ q, q ≤ p → (sys P).atomic.MemF q x (v a) →
        ∀ r, r ≤ q → ∃ s, s ≤ r ∧ ∃ y : (sys P).Name,
          App s (v c) x y ∧ (sys P).atomic.MemF s y x := by
  simp only [SymmetricSystem.Forces,SetLanguage.choiceOn,(sys P).atomic.forceFormula_rename (sys P).atomic_regular,
    (sys P).atomic.forceFormula_all (sys P).atomic_regular,(sys P).atomic.forceFormula_imp (sys P).atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj,ForcingQuotient.AtomicData.forceFormula_ex,
    ForcingQuotient.AtomicData.forceFormula_mem,forces_edge]
  have hv : v ∘ ![c,a] = ![v c,v a] := by
    funext i
    fin_cases i <;> rfl
  simp [hv,Fin.snoc]

/-- Unpacking an internal map leaves its full set-function conjunct intact. -/
theorem forces_mapsTo {n} (v : Fin n → (sys P).Name) (p : P) (f a b : Fin n) :
    (sys P).Forces v p (SetLanguage.mapsTo f a b) ↔
      (sys P).Forces ![v f,v a] p (SetLanguage.functionOn 0 1) ∧
      ∀ x y : (sys P).Name, ∀ q, q ≤ p → (sys P).atomic.MemF q x (v a) →
        ∀ r, r ≤ q → App r (v f) x y → (sys P).atomic.MemF r y (v b) := by
  simp only [SymmetricSystem.Forces,SetLanguage.mapsTo,(sys P).atomic.forceFormula_rename (sys P).atomic_regular,
    (sys P).atomic.forceFormula_all (sys P).atomic_regular,(sys P).atomic.forceFormula_imp (sys P).atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj,ForcingQuotient.AtomicData.forceFormula_mem,
    forces_edge]
  have hv : (v ∘ ![f,a,b]) ∘ ![0,1] = ![v f,v a] ∘ ![0,1] := by
    funext i
    fin_cases i <;> rfl
  simp only [SetLanguage.functionOn,(sys P).atomic.forceFormula_rename (sys P).atomic_regular,hv]
  rfl

/-- The injection sentence, with its full maps-to conjunct retained. -/
theorem forces_injection {n} (v : Fin n → (sys P).Name) (p : P) (f a b : Fin n) :
    (sys P).Forces v p (SetLanguage.injection f a b) ↔
      (sys P).Forces ![v f,v a,v b] p (SetLanguage.mapsTo 0 1 2) ∧
      ∀ x y z : (sys P).Name, ∀ q, q ≤ p → (sys P).atomic.MemF q x (v a) →
        ∀ r, r ≤ q → (sys P).atomic.MemF r y (v a) → ∀ s, s ≤ r →
          App s (v f) x z ∧ App s (v f) y z → (sys P).atomic.EqF s x y := by
  simp only [SymmetricSystem.Forces,SetLanguage.injection,(sys P).atomic.forceFormula_rename (sys P).atomic_regular,
    (sys P).atomic.forceFormula_all (sys P).atomic_regular,(sys P).atomic.forceFormula_imp (sys P).atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj,ForcingQuotient.AtomicData.forceFormula_mem,
    ForcingQuotient.AtomicData.forceFormula_equal,forces_edge]
  have hv : (v ∘ ![f,a,b]) ∘ ![0,1,2] = ![v f,v a,v b] ∘ ![0,1,2] := by
    funext i
    fin_cases i <;> rfl
  simp only [SetLanguage.mapsTo,(sys P).atomic.forceFormula_rename (sys P).atomic_regular,hv]
  rfl

/-- Convenient semantic consequences of the full internal function formulas. -/
theorem mapsTo_function {f X Y : (sys P).Name} {p : P}
    (h : (sys P).Forces ![f,X,Y] p (SetLanguage.mapsTo 0 1 2)) :
    (sys P).Forces ![f,X] p (SetLanguage.functionOn 0 1) := (forces_mapsTo _ _ _ _ _).mp h |>.1

theorem mapsTo_value {f X Y x y : (sys P).Name} {p q : P}
    (h : (sys P).Forces ![f,X,Y] p (SetLanguage.mapsTo 0 1 2)) (hq : q ≤ p)
    (hx : (sys P).atomic.MemF q x X) (hxy : App q f x y) : (sys P).atomic.MemF q y Y :=
  (forces_mapsTo _ _ _ _ _).mp h |>.2 x y q hq hx q le_rfl hxy

theorem mapsTo_total {f X Y x : (sys P).Name} {p q : P}
    (h : (sys P).Forces ![f,X,Y] p (SetLanguage.mapsTo 0 1 2)) (hq : q ≤ p)
    (hx : (sys P).atomic.MemF q x X) :
    ∀ r, r ≤ q → ∃ s, s ≤ r ∧ ∃ y : (sys P).Name, (sys P).atomic.MemF s y Y ∧ App s f x y := by
  intro r hrq
  obtain ⟨s,hsr,y,hy,_⟩ := functionOn_total ![f,X] p 0 1 (mapsTo_function h) x hq hx r hrq
  exact ⟨s,hsr,y,mapsTo_value h (hsr.trans (hrq.trans hq))
    ((sys P).atomic.mem_mono (hsr.trans hrq) hx) hy,hy⟩

theorem injection_mapsTo {f X Y : (sys P).Name} {p : P}
    (h : (sys P).Forces ![f,X,Y] p (SetLanguage.injection 0 1 2)) :
    (sys P).Forces ![f,X,Y] p (SetLanguage.mapsTo 0 1 2) := (forces_injection _ _ _ _ _).mp h |>.1

theorem injection_one {f X Y x y z : (sys P).Name} {p q : P}
    (h : (sys P).Forces ![f,X,Y] p (SetLanguage.injection 0 1 2)) (hq : q ≤ p)
    (hx : (sys P).atomic.MemF q x X) (hy : (sys P).atomic.MemF q y X)
    (hxz : App q f x z) (hyz : App q f y z) : (sys P).atomic.EqF q x y :=
  (forces_injection _ _ _ _ _).mp h |>.2 x y z q hq hx q le_rfl hy q le_rfl ⟨hxz,hyz⟩

/-! ## Bounded quantifiers -/

theorem forces_bAll {n} (v : Fin n → (sys P).Name) (p : P) (a : Fin n) (φ : Formula (n + 1)) :
    (sys P).Forces v p (Sent.bAll a φ) ↔
      ∀ x : (sys P).Name, ∀ q, q ≤ p → (sys P).atomic.MemF q x (v a) → (sys P).Forces (Fin.snoc v x) q φ := by
  simp only [Sent.bAll, SymmetricSystem.Forces, (sys P).atomic.forceFormula_all (sys P).atomic_regular,
    (sys P).atomic.forceFormula_imp (sys P).atomic_regular, ForcingQuotient.AtomicData.forceFormula_mem,
    Fin.snoc_last, Fin.snoc_castSucc]

theorem forces_bEx {n} (v : Fin n → (sys P).Name) (p : P) (a : Fin n) (φ : Formula (n + 1)) :
    (sys P).Forces v p (Sent.bEx a φ) ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ x : (sys P).Name,
        (sys P).atomic.MemF r x (v a) ∧ (sys P).Forces (Fin.snoc v x) r φ := by
  simp only [Sent.bEx, SymmetricSystem.Forces, ForcingQuotient.AtomicData.forceFormula_ex,
    ForcingQuotient.AtomicData.forceFormula_conj, ForcingQuotient.AtomicData.forceFormula_mem,
    Fin.snoc_last, Fin.snoc_castSucc]

end Tk

end

end Erdos1176.Force
