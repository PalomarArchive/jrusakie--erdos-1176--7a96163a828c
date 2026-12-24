import Puente.Godel
import Erdos1176.Proof.Bridge

/- Independent checks for #1176, prepared by OpenAI Codex (AI).
   This file only interprets GCH in ZFSet and checks interfaces.
   It does not infer a ZFC theorem from truth in ZFSet. -/
namespace Auditoria1176
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula
open Erdos1176.Sent ZFUniverse
universe u

theorem power {n : ℕ} (v : Fin n → ZFSet.{u}) (p x : Fin n) :
    Realize E v (Puente.isPow p x) ↔ v p = ZFSet.powerset (v x) := by
  simp only [Puente.isPow, realize_rename, Realize, realize_subset]
  constructor
  · intro h
    exact ZFSet.ext fun z => (iff_def.mpr (h z)).trans ZFSet.mem_powerset.symm
  · intro h z
    change (z ∈ v p → z ⊆ v x) ∧ (z ⊆ v x → z ∈ v p)
    rw [h]
    exact ⟨ZFSet.mem_powerset.mp, ZFSet.mem_powerset.mpr⟩

theorem inj {n : ℕ} (v : Fin n → ZFSet.{u}) (a b : Fin n) :
    Realize E v (injects a b) ↔ (v a).card ≤ (v b).card := by
  rw [realize_injects, ← Cardinal.le_def, ZFSet.cardinalMk_coe_sort,
    ZFSet.cardinalMk_coe_sort, Cardinal.lift_le]

theorem gch_exact : Realize E.{u} Fin.elim0 Puente.GCH ↔
    ∀ κ : Cardinal.{u}, Cardinal.aleph0 ≤ κ → 2 ^ κ = Order.succ κ := by
  have hw : om.{u}.card = Cardinal.aleph0 := by
    rw [om, Ordinal.card_toZFSet, Ordinal.card_omega0]
  simp only [Puente.GCH, Realize, realize_isOmega, inj, power]
  change (∀ w : ZFSet.{u}, w = om → ∀ x : ZFSet.{u}, w.card ≤ x.card →
    ∀ p : ZFSet.{u}, p = ZFSet.powerset x → ∀ y : ZFSet.{u}, x.card ≤ y.card →
    y.card ≤ p.card → y.card ≤ x.card ∨ p.card ≤ y.card) ↔ _
  constructor
  · intro h κ hκ
    let x := κ.ord.toZFSet
    let y := (Order.succ κ).ord.toZFSet
    have hx : x.card = κ := by simp only [x, Ordinal.card_toZFSet, Cardinal.card_ord]
    have hy : y.card = Order.succ κ := by simp only [y, Ordinal.card_toZFSet, Cardinal.card_ord]
    have hl := Order.succ_le_of_lt (Cardinal.cantor κ)
    have ht := h om rfl x (by rwa [hw, hx]) (ZFSet.powerset x) rfl y
    rw [hx, hy, ZFSet.card_powerset, hx] at ht
    exact le_antisymm ((ht (Order.le_succ κ) hl).resolve_left (not_le_of_gt (Order.lt_succ κ))) hl
  · rintro h _ rfl x hω _ rfl y _ _
    rw [hw] at hω
    rw [ZFSet.card_powerset, h _ hω]
    exact (le_or_gt y.card x.card).imp_right Order.succ_le_of_lt

theorem closed {T : Theory} (ht : ZFC ⊆ T) :
    Consistent T ↔ ¬ Derives T .bot := by
  constructor
  · intro h
    simpa only [Puente.at_zero] using h 0
  · exact fun h _ d => h (Puente.derives_bot_zero (ht Puente.emptySet_mem) d)

theorem using_closed_proofs :
    (¬ Derives (SetLanguage.ZF ∪ {SetLanguage.AC}) .bot) →
      ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Puente.GCH, Q.neg}) .bot :=
  fun h => (closed (T := ZFC ∪ {Puente.GCH, Q.neg}) Set.subset_union_left).mp
    (Puente.main_relative_consistency ((closed (T := ZFC) (fun _ hx => hx)).mpr h))

#print axioms gch_exact
#print axioms using_closed_proofs
end Auditoria1176
