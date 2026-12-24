module

public import Puente.ModeloL
public import Puente.Constructible

@[expose] public section


/-!
# Every set of the constructible structure is constructible in its own sense

Audit development (Claude Opus 5.6).
-/

namespace Puente
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula OAI.PartitionConsistency.ForcingQuotient

section
variable {M : Type} [SetModel M]

variable (M) in
/-- The constructible structure, as a model. -/
@[reducible] def modelL : SetModel (Od M) := ⟨EE, models_L⟩

attribute [local instance] modelL

theorem prL {x y : Od M} : pr x y = pA x y := (isPrA.1 (isPr_iff.2 rfl))

/-- What is definable over the constructible structure is definable over the model. -/
theorem df_of_dfL {p : Od M → Prop} (h : Df (Od M) p) : Df M p := by
  obtain ⟨m, φ, w, hφ⟩ := h.tr
  refine (Df.realize φ.toBasic (γ := Od M) (v := fun x => Fin.append w (fun _ : Fin 1 => x)) fun i => ?_).congrP fun x => ?_
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]; fun_prop
    · simp only [Fin.append_right]; fun_prop
  · refine Iff.trans ?_ ((hφ fun _ => x).trans (realize_toBasic _ _ _).symm)
    exact ⟨fun h => ⟨x, rfl, h⟩, fun ⟨a, h, h'⟩ => (show x = a from h) ▸ h'⟩

theorem cst_L : Cst (Od M) := by
  intro a
  obtain ⟨a', ha'⟩ := cs_lt a
  obtain ⟨c, hc⟩ := power_L a'
  obtain ⟨m, ham, hcm⟩ := Od.gt2 a c
  obtain ⟨D, hD⟩ := cs_lt m
  obtain ⟨r, hr⟩ := ((cs_lt m).prod (cs_lt m)).ord
  have hD : ∀ x : Od M, x ε D ↔ x < m := hD
  have hr : ∀ x y : Od M, pr x y ε r ↔ x < m ∧ y < m ∧ x < y := fun x y => by
    rw [prL]
    refine (hr _).trans ⟨?_, ?_⟩
    · rintro ⟨⟨u, w, hu, hw, h⟩, u', w', h', h1⟩
      obtain ⟨rfl, rfl⟩ := pA_inj.1 h; obtain ⟨rfl, rfl⟩ := pA_inj.1 h'
      exact ⟨hu, hw, h1⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨x, y, h1, h2, rfl⟩, x, y, rfl, h3⟩
  have hr' : ∀ x y : El D, pr x.1 y.1 ε r ↔ x.1 < y.1 := fun x y =>
    (hr _ _).trans ⟨fun h => h.2.2, fun h => ⟨(hD _).1 x.2, (hD _).1 y.2, h⟩⟩
  refine ⟨D, r, (hD a).2 ham, fun x hx y hy => (hD y).2 ((EE.lt hy).trans ((hD x).1 hx)), ?_, fun x y => ?_, fun s hs => ?_⟩
  · refine ⟨by fun_prop, fun x h => lt_irrefl _ ((hr' _ _).1 h), fun h h' => (hr' _ _).2 (((hr' _ _).1 h).trans ((hr' _ _).1 h')),
      fun x y => ?_, fun {p} hp hne => ?_⟩
    · rcases lt_trichotomy x.1 y.1 with h | h | h
      · exact Or.inl ((hr' _ _).2 h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr ((hr' _ _).2 h))
    · obtain ⟨x, hx⟩ := hne
      have hq : Df (Od M) (fun z : Od M => ∃ x : El D, x.1 = z ∧ p x) := by fun_prop
      obtain ⟨_, ⟨z, rfl, hz⟩, h⟩ := Od.least (df_of_dfL hq) ⟨x.1, x, rfl, hx⟩
      exact ⟨z, hz, fun b hb h' => h b.1 ((hr' _ _).1 h') ⟨b, rfl, hb⟩⟩
  · refine (EE.spec x.1 y.1).trans ((and_congr_right fun hxy => ?_).trans (and_congr_left' (hr' x y).symm))
    refine Iff.symm (Phi.map (U := fun z : El D => pr z.1 y.1 ε r) (lt := fun u w => pr u.1 w.1 ε r)
      (E := fun u w => u.1 ε w.1) (U' := fun z => z < y.1) (lt' := fun u w => u < w) (E' := EE) (fun z : El D => z.1)
      (fun z hz => (hr' _ _).1 hz) (fun z hz => ?_) (fun u w _ _ h => Subtype.ext h) (fun u w _ _ => hr' u w)
      (fun u w _ _ => Iff.rfl) ((hr' _ _).2 hxy))
    have hz' : z ε D := (hD z).2 (hz.trans ((hD _).1 y.2))
    exact ⟨⟨z, hz'⟩, (hr' ⟨z, hz'⟩ y).2 hz, rfl⟩
  · have h1 : EE s c := (hc s).2 fun x hx => (ha' x).2 ((hr _ _).1 (hs x hx).2).2.2
    exact (hD s).2 (h1.lt.trans hcm)

/-- **GCH holds in the constructible structure.** -/
theorem gch_L : Gch (Od M) := gch_of_cst cst_L

end
end Puente
