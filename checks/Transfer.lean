import OAI.SetTheory.PartitionConsistency.Logic.Completeness
import Erdos1176.Proof.Sentence

/- A conditional finite-fragment bridge. No use of the forcing construction
   or of an unconditional model of ZFC. Index zero stores the domain. -/
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula
namespace Audit1176

def rel : {n : ℕ} → Formula n → Formula (n+1)
  | _, .bot => .bot
  | _, .mem i j => .mem i.succ j.succ
  | _, .equal i j => .equal i.succ j.succ
  | _, .imp p q => .imp (rel p) (rel q)
  | _, .conj p q => .conj (rel p) (rel q)
  | _, .disj p q => .disj (rel p) (rel q)
  | n, .all p => .all (.imp (.mem (Fin.last (n+1)) 0) (rel p))
  | n, .ex p => .ex (.conj (.mem (Fin.last (n+1)) 0) (rel p))

variable {M : Type} (E : M → M → Prop) (a : M)
abbrev Dom := {x // E x a}
def restricted (x y : Dom E a) := E x.val y.val

private theorem next {n : ℕ} (v : Fin (n+1) → M) (w : Fin n → Dom E a)
    (hw : ∀ i, v i.succ = (w i).val) (x : Dom E a) (i : Fin (n+1)) :
    Fin.snoc (α := fun _ => M) v x.val i.succ = (Fin.snoc (α := fun _ => Dom E a) w x i).val := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simpa only [← Fin.castSucc_succ, Fin.snoc_castSucc] using hw j

theorem rel_spec {n : ℕ} (p : Formula n) (v : Fin (n+1) → M) (w : Fin n → Dom E a)
    (hv : v 0 = a) (hw : ∀ i, v i.succ = (w i).val) :
    Realize E v (rel p) ↔ Realize (restricted E a) w p := by
  induction p with
  | bot => rfl
  | mem i j => simp only [rel, Realize, hw, restricted]
  | equal i j => simp only [rel, Realize, hw, Subtype.val_inj]
  | imp p q ip iq | conj p q ip iq | disj p q ip iq =>
    simp only [rel, Realize, ip v w hv hw, iq v w hv hw]
  | all p ih =>
    simp only [rel, Realize, Fin.snoc_last, Fin.snoc_apply_zero, hv]
    constructor
    · intro h x
      exact (ih _ _ (by simpa only [Fin.snoc_apply_zero] using hv) (next E a v w hw x)).mp (h x.val x.property)
    · intro h x hx
      exact (ih _ _ (by simpa only [Fin.snoc_apply_zero] using hv) (next E a v w hw ⟨x,hx⟩)).mpr (h ⟨x,hx⟩)
  | ex p ih =>
    simp only [rel, Realize, Fin.snoc_last, Fin.snoc_apply_zero, hv]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨⟨x,hx⟩,(ih _ _ (by simpa only [Fin.snoc_apply_zero] using hv) (next E a v w hw ⟨x,hx⟩)).mp h⟩
    · rintro ⟨x,h⟩
      exact ⟨x.val,x.property,(ih _ _ (by simpa only [Fin.snoc_apply_zero] using hv) (next E a v w hw x)).mpr h⟩

def bundle : List Sentence → Formula 1
  | [] => .equal 0 0
  | p :: L => .conj (rel p) (bundle L)

def hasModel (L : List Sentence) : Sentence :=
  .ex (.conj (.ex (.mem 1 0)) (bundle L))

theorem bundle_spec (L : List Sentence) :
    Realize E (Fin.snoc Fin.elim0 a) (bundle L) ↔
      ∀ p ∈ L, Realize (restricted E a) Fin.elim0 p := by
  induction L with
  | nil => simp [bundle,Realize]
  | cons p L ih =>
    have h := rel_spec E a p (Fin.snoc Fin.elim0 a) Fin.elim0 (by simp [Fin.snoc]) (fun i => i.elim0)
    simp only [bundle, Realize, h, ih, List.forall_mem_cons]

/-- Every finite list has its own *ordinary first-order proof* over the base.
    No correctness assumption on an internal satisfaction predicate is needed. -/
def FragmentProofs (B T : Theory) :=
  ∀ L : List Sentence, (∀ p ∈ L, p ∈ T) → Derives B (hasModel L)

theorem transfer {B T : Theory} (proofs : FragmentProofs B T) (hB : Consistent B) :
    Consistent T := by
  classical
  obtain ⟨M,_,_,E,hM⟩ := (Completeness.consistent_iff_has_countable_model B).mp hB
  apply consistent_iff_finite.mpr
  intro S hf hs
  let L := hf.toFinset.toList
  have hm : ∀ p, p ∈ L ↔ p ∈ S := by simp [L]
  have h := (proofs L (fun p hp => hs ((hm p).mp hp))).sound E Fin.elim0 hM
  simp only [hasModel, Realize, Fin.snoc_zero] at h
  obtain ⟨a,⟨x,hx⟩,ha⟩ := h
  have : Nonempty (Dom E a) := ⟨⟨x,hx⟩⟩
  exact consistent_of_model (restricted E a) (fun p hp => (bundle_spec E a L).mp ha p ((hm p).mpr hp))

open Erdos1176.Sent
theorem transfer1176 (h : FragmentProofs ZFC (ZFC ∪ {Q.neg})) :
    Consistent ZFC → Consistent (ZFC ∪ {Q.neg}) := transfer h

#print axioms rel_spec
#print axioms transfer1176
end Audit1176
