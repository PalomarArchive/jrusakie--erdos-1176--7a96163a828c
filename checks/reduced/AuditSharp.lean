import Erdos1176

/- Supplement for the smaller order. Requires reduced Stage and Capacity. -/
open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames
open Erdos1176 Erdos1176.Flat Erdos1176.Force Erdos1176.Force.Fn
open Erdos1176.Sent Cardinal
namespace Reduced1176
variable {N : Names W (Stage W)}

/-- Closure includes sequences with eventually constant height. -/
theorem closed (q : ℕ → Poset N) (hq : Antitone q) :
    ∃ t : Poset N, ∀ n, t ≤ q n := by
  obtain ⟨d,hd,hd'⟩ := exists_sup (fun n => (q n).1.ht)
  obtain ⟨t, ht, _, _, h, _⟩ := exists_fusion (N := N)
    (b := fun _ => ⊤) (q := fun n => (q n).1) monotone_const (fun n => (q n).2)
    (fun n => (Pre.le_res_iff (q n).2.1).mpr (hq (Nat.le_succ n))) hd hd'
    ∅ (Set.empty_subset _) (by simp) (Or.inl rfl) (c := ⊤) (fun _ => le_rfl)
  exact ⟨⟨t,ht⟩,h⟩

/-- All edge-subset names, even names constrained only below a condition.
    The same coordinate works at every deciding edge. -/
theorem binary (hN : Universal N) (X : (sys (Poset N)).Name) :
    ∃ a : Stage W, (∀ p : Poset N, MapF p (Hn a) Vn omegaN) ∧
      ∀ p : Poset N, a ∈ p.1.supp → ∀ v ≤ p.1.ht, ∀ u ∈ p.1.lad v,
        p.1.col a u = p.1.col a v →
        ∀ q : Poset N, q ≤ p →
          ((sys (Poset N)).atomic.MemF q ((vN u).pair (vN v)) X ↔
            (p.1.col a v).1 = true) := by
  let Z := fun (r : Pre W (Stage W)) (u v : W) =>
    ∃ s : Poset N, r ≤ s.1 ∧ (sys (Poset N)).atomic.MemF s ((vN u).pair (vN v)) X
  obtain ⟨a, ha⟩ := exists_coordinate' hN Z (by
    rintro p q u v h ⟨s,hs,hm⟩
    exact ⟨s,h.trans hs,hm⟩)
  refine ⟨a, mapF_Hn a, ?_⟩
  intro p hap v hv u hu he q hq
  have H := ha p.1 p.2 hap v hv u hu he
  cases h : (p.1.col a v).1 with
  | false =>
    rw [h] at H
    exact ⟨fun hm => (H q.1 q.2 hq ⟨q,le_rfl,hm⟩).elim, by simp⟩
  | true =>
    rw [h] at H
    refine ⟨fun _ => rfl, fun _ => memF_of_dense ?_⟩
    intro r hr
    obtain ⟨t,ht,htr,s,hs,hm⟩ := H r.1 r.2 (hr.trans hq)
    exact ⟨⟨t,ht⟩,htr,(sys (Poset N)).atomic.mem_mono hs hm⟩

theorem certificate :
    ∃ N : Names W (Stage W), Universal N ∧
      #(Poset N) ≤ (2 : Cardinal.{0}) ^ 𝔠 ∧
      (∃ (I : Type) (_ : #I ≤ 𝔠) (k : Poset N → I),
        ∀ p q, k p = k q → ∃ t, t ≤ p ∧ t ≤ q) ∧
      (∀ q : ℕ → Poset N, Antitone q → ∃ t, ∀ n, t ≤ q n) ∧
      ∀ φ ∈ ZFC ∪ {Q.neg}, (sys (Poset N)).Forces Fin.elim0 ⊤ φ := by
  obtain ⟨N,hN⟩ := exists_universal' (W := W)
  refine ⟨N,hN,?_,?_,closed,?_⟩
  · have h := (mk_le_of_injective (Subtype.val_injective (p := fun p => p ∈ Pos N ⊤))).trans pre_bound
    refine h.trans_eq ?_
    rw [stage_size, tags_eq]
  · refine ⟨CoverKey W, key_bound.trans_eq tags_eq, fun p => coverKey p.1, ?_⟩
    intro p q he
    obtain ⟨t,ht,hp,hq⟩ := key_linked p.2 q.2 he
    exact ⟨⟨t,ht⟩,hp,hq⟩
  · rintro φ (h|h)
    · exact forces_ZFC ⊤ φ h
    · rw [Set.mem_singleton_iff.mp h]
      exact forces_not_Q hN ⊤

#check certificate
#print axioms closed
#print axioms binary
#print axioms certificate
end Reduced1176
