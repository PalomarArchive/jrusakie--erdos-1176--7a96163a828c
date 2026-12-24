import AuditSharp

/- Additional check by OpenAI Codex (GPT-6.3-Astra).
   Adapted from the argument of Erdos1176.Force.exists_partition,
   revision c2c87bb. See NOTICE and LICENSE in the repository root.
   The edge, both endpoints, the class and the subset can all be names. -/
open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open Erdos1176 Erdos1176.Flat Erdos1176.Force Erdos1176.Force.Fn Erdos1176.Force.Tk
namespace Second1176
variable {N : Names W (Stage W)}
attribute [local instance] stage_noMax stage_nonempty

/-- A single total column for X. Densely decide the bit for a named class
    before any edge or endpoint is chosen. It then works at all stronger
    conditions. No assumption that X belongs to an intermediate model. -/
def Homogeneous (N : Names W (Stage W)) : Prop :=
  ∀ X : (sys (Poset N)).Name,
    ∃ a : Stage W, (∀ p : Poset N, MapF p (Hn a) Vn omegaN) ∧
      ∀ p : Poset N, ∀ n, (sys (Poset N)).atomic.MemF p n omegaN →
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ bit : Bool, ∀ s, s ≤ r →
      ∀ x y e : (sys (Poset N)).Name,
        (sys (Poset N)).atomic.MemF s e En →
        (sys (Poset N)).atomic.EqF s e (x.pair y) →
        App s (Hn a) x n → App s (Hn a) y n →
        ((sys (Poset N)).atomic.MemF s e X ↔ bit = true)

theorem named_edges (hN : Universal N) : Homogeneous N := by
  intro X
  obtain ⟨a, hmap, hb⟩ := Reduced1176.binary hN X
  refine ⟨a, hmap, ?_⟩
  intro p n hn q hq
  obtain ⟨r, hr, k, hk⟩ := memF_omegaN.mp hn q hq
  let bit := ((Encodable.decode k : Option (Bool × ℕ)).getD default).1
  refine ⟨r, hr, bit, ?_⟩
  intro s hs x y e he hed hx hy
  have dense : ∀ l, l ≤ s → ∃ t, t ≤ l ∧
      ((sys (Poset N)).atomic.MemF t e X ↔ bit = true) := by
    intro l hl
    obtain ⟨w, hw, u, v, hv, hu, heq⟩ := mem_En.mp he l hl
    obtain ⟨t, ht, htw, hat, -⟩ := exists_mem_supp' w.2 a v
    let t' : Poset N := ⟨t,ht⟩
    have htw : t' ≤ w := htw
    have hts := (htw.trans hw).trans hl
    have hv' : v ≤ t.ht := hv.trans htw.1
    have hu' : u ∈ t.lad v := by rw [htw.2.1 v hv]; exact hu
    have heq' := (sys (Poset N)).atomic.eq_mono htw heq
    have hp := (sys (Poset N)).atomic.eq_trans ((sys (Poset N)).atomic.eq_symm heq')
      ((sys (Poset N)).atomic.eq_mono hts hed)
    have val : ∀ z, (sys (Poset N)).atomic.MemF t' (vN z) ((vN u).pair (vN v)) →
        z ≤ t.ht → Encodable.encode (t.col a z) = k := by
      intro z hz hzt
      have h := app_of_mem_pair (app_mono hts hx) (app_mono hts hy) ((memF_congr_right hp).mp hz)
      have h' := (sys (Poset N)).atomic.eq_trans ((sys (Poset N)).atomic.eq_symm (app_Hn_vN h hat hzt))
        ((sys (Poset N)).atomic.eq_mono (hts.trans hs) hk)
      exact_mod_cast eqF_ordN_iff.mp h'
    have hku := val u (mem_pair_left _ _ _) ((t.lad_lt v hu').le.trans hv')
    have hkv := val v (mem_pair_right _ _ _) hv'
    have hi : (t.col a v).1 = bit := by simp only [bit, ← hkv, Encodable.encodek, Option.getD_some]
    have h := hb t' hat v hv' u hu' (Encodable.encode_injective (hku.trans hkv.symm)) t' le_rfl
    refine ⟨t', htw.trans hw, (memF_congr_left heq').trans ?_⟩
    exact h.trans (by rw [show (t'.1.col a v).1 = bit from hi])
  constructor
  · intro hm
    obtain ⟨t, ht, hh⟩ := dense s le_rfl
    exact hh.mp ((sys (Poset N)).atomic.mem_mono ht hm)
  · intro hi
    apply memF_of_dense
    intro l hl
    obtain ⟨t, ht, hh⟩ := dense l hl
    exact ⟨t, ht, hh.mpr hi⟩

open Erdos1176.Sent Cardinal

/-- All claims refer to the same order, vertex name Vn and edge name En.
    Homogeneous unpacks the forcing assertion, it is not object-language syntax. -/
theorem joint :
    ∃ N : Names W (Stage W), Universal N ∧
      #(Poset N) ≤ (2 : Cardinal.{0}) ^ 𝔠 ∧
      (∃ (I : Type) (_ : #I ≤ 𝔠) (k : Poset N → I),
        ∀ p q, k p = k q → ∃ t, t ≤ p ∧ t ≤ q) ∧
      (∀ q : ℕ → Poset N, Antitone q → ∃ t, ∀ n, t ≤ q n) ∧
      (∀ φ ∈ ZFC ∪ {Q.neg}, (sys (Poset N)).Forces Fin.elim0 ⊤ φ) ∧
      (∀ p : Poset N,
        (sys (Poset N)).Forces ![omegaN, Vn, En] p (isOmega 0) ∧
        (sys (Poset N)).Forces ![omegaN, Vn, En] p (isOmegaOne 1 0) ∧
        (sys (Poset N)).Forces ![omegaN, Vn, En] p (isGraph 1 2) ∧
        (sys (Poset N)).Forces ![omegaN, Vn, En] p (colorable 1 1 2) ∧
        (sys (Poset N)).Forces ![omegaN, Vn, En] p (colorable 1 0 2).neg) ∧
      Homogeneous N := by
  obtain ⟨N,hN,hs,hl,hc,hf⟩ := Reduced1176.certificate
  refine ⟨N,hN,hs,hl,hc,hf,?_,named_edges hN⟩
  intro p
  refine ⟨(forces_isOmega_iff _ _ _).mpr ((sys (Poset N)).atomic.eq_refl _ _),
    forces_isOmegaOne _ _ _ _ rfl rfl (fun q _ f => not_injection f q),
    forces_graph _ _ _ _ rfl rfl,
    (forces_colorable_iff _ _ _ _ _).mpr (fun q _ => ⟨q, le_rfl, propF_id q⟩), ?_⟩
  simp only [SymmetricSystem.Forces,
    (sys (Poset N)).atomic.forceFormula_neg (sys (Poset N)).atomic_regular]
  intro q _ h
  obtain ⟨r, _, f, hproper⟩ := (forces_colorable_iff _ _ _ _ _).mp h q le_rfl
  exact not_propF hproper

#check joint
#print axioms named_edges
#print axioms joint
end Second1176
