module

public import Puente.Jerarquia

@[expose] public section


/-!
# Set operations in the constructible structure

Audit development (Claude Opus 5.6). `Cs S` says that the class `S` of ordinals is the extension of an ordinal
for the constructible relation `EE`.
-/

namespace Puente
open OAI.PartitionConsistency

section
variable {M : Type} [SetModel M] {γ : Type} [Cod M γ]

/-- `S` is the extension of an element. -/
def Cs (S : Od M → Prop) : Prop := ∃ y, ∀ w, EE w y ↔ S w

theorem Cs.congr {S T : Od M → Prop} (h : Cs S) (e : ∀ w, T w ↔ S w) : Cs T := by
  obtain ⟨y, hy⟩ := h; exact ⟨y, fun w => (hy w).trans (e w).symm⟩

theorem Cs.self (a : Od M) : Cs (fun w => EE w a) := ⟨a, fun _ => Iff.rfl⟩

theorem Od.gt2 (a b : Od M) : ∃ m, a < m ∧ b < m := by
  obtain ⟨m, hm⟩ := Od.gt (max a b)
  exact ⟨m, (le_max_left _ _).trans_lt hm, (le_max_right _ _).trans_lt hm⟩

/-! ## Pairs -/

theorem cs_two (a b : Od M) : Cs (fun w => w = a ∨ w = b) := by
  obtain ⟨m, ha, hb⟩ := Od.gt2 a b
  obtain ⟨y, hy⟩ := coded 1 ha hb
  refine ⟨y, fun w => (hy w).trans ⟨And.right, fun h => ⟨?_, h⟩⟩⟩
  rcases h with rfl | rfl <;> assumption

/-- The unordered pair. -/
noncomputable def uA (a b : Od M) : Od M := (cs_two a b).choose
theorem mem_uA {a b w : Od M} : EE w (uA a b) ↔ w = a ∨ w = b := (cs_two a b).choose_spec w

/-- The ordered pair. -/
noncomputable def pA (a b : Od M) : Od M := uA (uA a a) (uA a b)

@[fun_prop] theorem Df.uA {f g : γ → Od M} (hf : Df M f) (hg : Df M g) : Df M (fun c => Puente.uA (f c) (g c)) :=
  Df.of_unique (p := fun c y => ∀ w, EE w y ↔ w = f c ∨ w = g c) (by fun_prop) fun _ _ =>
    ⟨fun h => EE.ext fun w => (h w).trans mem_uA.symm, fun h w => h ▸ mem_uA⟩

@[fun_prop] theorem Df.pA {f g : γ → Od M} (hf : Df M f) (hg : Df M g) : Df M (fun c => Puente.pA (f c) (g c)) := by
  unfold Puente.pA; fun_prop

theorem uA_inj {a b c d : Od M} (h : uA a b = uA c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h1 : ∀ w, (w = a ∨ w = b) ↔ (w = c ∨ w = d) := fun w => by rw [← mem_uA, h, mem_uA]
  have ha := (h1 a).1 (Or.inl rfl); have hb := (h1 b).1 (Or.inr rfl)
  have hc := (h1 c).2 (Or.inl rfl); have hd := (h1 d).2 (Or.inr rfl)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

theorem pA_inj {a b c d : Od M} : pA a b = pA c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    rcases uA_inj h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl : a = c := by rcases uA_inj h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      rcases uA_inj h2 with ⟨_, h⟩ | ⟨h, h'⟩
      · exact ⟨rfl, h⟩
      · exact ⟨rfl, h'.trans h⟩
    · have h3 : a = c ∧ a = d := by rcases uA_inj h1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> exact ⟨by assumption, by assumption⟩
      have h4 : a = c ∧ b = c := by rcases uA_inj h2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> exact ⟨by assumption, by assumption⟩
      exact ⟨h3.1, h4.2.trans (h3.1.symm.trans h3.2)⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem lt_pA_left (a b : Od M) : a < pA a b := (mem_uA.2 (Or.inl rfl) : EE a (uA a a)).lt.trans
  (mem_uA.2 (Or.inl rfl) : EE (uA a a) (pA a b)).lt
theorem lt_pA_right (a b : Od M) : b < pA a b := (mem_uA.2 (Or.inr rfl) : EE b (uA a b)).lt.trans
  (mem_uA.2 (Or.inr rfl) : EE (uA a b) (pA a b)).lt

theorem isPrA {p x y : Od M} : IsPr EE p x y ↔ p = pA x y := by
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    have h1 : s = uA x x := EE.ext fun w => by rw [hs, mem_uA, or_self]
    have h2 : t = uA x y := EE.ext fun w => by rw [ht, mem_uA]
    subst h1; subst h2
    exact EE.ext fun w => by rw [hp]; exact mem_uA.symm
  · rintro rfl
    exact ⟨_, _, fun z => by rw [mem_uA, or_self], fun z => mem_uA, fun z => mem_uA⟩

/-- Pairs are absolute. -/
theorem prU_iff {m p x y : Od M} (hp : p < m) (hx : x < m) (hy : y < m) :
    PrU (fun z => z < m) EE p x y ↔ p = pA x y := by
  rw [← isPrA]
  constructor
  · rintro ⟨s, hs, t, ht, h1, h2, h3⟩
    refine ⟨s, t, fun z => ?_, fun z => ?_, fun z => ?_⟩
    · exact ⟨fun h => (h1 z (h.lt.trans hs)).1 h, fun h => (h1 z (h ▸ hx)).2 h⟩
    · refine ⟨fun h => (h2 z (h.lt.trans ht)).1 h, fun h => (h2 z ?_).2 h⟩
      rcases h with rfl | rfl <;> assumption
    · refine ⟨fun h => (h3 z (h.lt.trans hp)).1 h, fun h => (h3 z ?_).2 h⟩
      rcases h with rfl | rfl <;> assumption
  · rintro ⟨s, t, h1, h2, h3⟩
    exact ⟨s, ((h3 s).2 (Or.inl rfl)).lt.trans hp, t, ((h3 t).2 (Or.inr rfl)).lt.trans hp, fun z _ => h1 z,
      fun z _ => h2 z, fun z _ => h3 z⟩

/-! ## The operations -/

theorem cs_diff (a b : Od M) : Cs (fun w => EE w a ∧ ¬ EE w b) := by
  obtain ⟨m, ha, hb⟩ := Od.gt2 a b
  obtain ⟨y, hy⟩ := coded 2 ha hb
  exact ⟨y, fun w => (hy w).trans ⟨And.right, fun h => ⟨h.1.lt.trans ha, h⟩⟩⟩

theorem cs_empty : Cs (fun _ : Od M => False) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (Od M))
  exact (cs_diff a a).congr fun w => by tauto

theorem cs_lt (m : Od M) : Cs (fun w => w < m) := by
  by_cases h : ∃ a, a < m
  · obtain ⟨a, ha⟩ := h
    obtain ⟨y, hy⟩ := coded 0 ha ha
    exact ⟨y, fun w => (hy w).trans ⟨And.left, fun h => ⟨h, rfl⟩⟩⟩
  · push Not at h
    exact cs_empty.congr fun w => ⟨fun h' => absurd (h w) (not_le.2 h'), False.elim⟩

theorem cs_prod (a b : Od M) : Cs (fun x => ∃ u w, EE u a ∧ EE w b ∧ x = pA u w) := by
  obtain ⟨c, hc⟩ := Od.bdd (M := M) (α := {u : Od M // u < a} × {u : Od M // u < b}) (f := fun z => pA z.1.1 z.2.1)
    (by fun_prop)
  obtain ⟨m, h1, h2⟩ := Od.gt2 (max a b) c
  have ha := (le_max_left a b).trans_lt h1; have hb := (le_max_right a b).trans_lt h1
  obtain ⟨y, hy⟩ := coded 3 ha hb
  refine ⟨y, fun x => (hy x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hx, u, hu, w, hw, h3, h4, h5⟩
    exact ⟨u, w, h3, h4, (prU_iff hx hu hw).1 h5⟩
  · rintro ⟨u, w, h3, h4, rfl⟩
    have h5 : pA u w < m := (hc (⟨u, h3.lt⟩, ⟨w, h4.lt⟩)).trans h2
    exact ⟨h5, u, h3.lt.trans ha, w, h4.lt.trans hb, h3, h4, (prU_iff h5 (h3.lt.trans ha) (h4.lt.trans hb)).2 rfl⟩

theorem cs_dom (a : Od M) : Cs (fun x => ∃ w, EE (pA x w) a) := by
  obtain ⟨m, ha⟩ := Od.gt a
  obtain ⟨y, hy⟩ := coded 4 ha ha
  refine ⟨y, fun x => (hy x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hx, w, hw, p, hp, h1, h2⟩
    exact ⟨w, (prU_iff hp hx hw).1 h2 ▸ h1⟩
  · rintro ⟨w, h⟩
    have hp := h.lt.trans ha
    have hx := (lt_pA_left x w).trans hp; have hw := (lt_pA_right x w).trans hp
    exact ⟨hx, w, hw, _, hp, h, (prU_iff hp hx hw).2 rfl⟩

theorem cs_conv (a : Od M) : Cs (fun x => ∃ u w, EE (pA u w) a ∧ x = pA w u) := by
  obtain ⟨c, hc⟩ := Od.bdd (M := M) (α := {u : Od M // u < a} × {u : Od M // u < a}) (f := fun z => pA z.1.1 z.2.1)
    (by fun_prop)
  obtain ⟨m, ha, h2⟩ := Od.gt2 a c
  obtain ⟨y, hy⟩ := coded 5 ha ha
  refine ⟨y, fun x => (hy x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hx, u, hu, w, hw, p, hp, h3, h4, h5⟩
    exact ⟨u, w, (prU_iff hp hu hw).1 h4 ▸ h3, (prU_iff hx hw hu).1 h5⟩
  · rintro ⟨u, w, h, rfl⟩
    have hu := (lt_pA_left u w).trans h.lt; have hw := (lt_pA_right u w).trans h.lt
    have h5 : pA w u < m := (hc (⟨w, hw⟩, ⟨u, hu⟩)).trans h2
    exact ⟨h5, u, hu.trans ha, w, hw.trans ha, _, h.lt.trans ha, h,
      (prU_iff (h.lt.trans ha) (hu.trans ha) (hw.trans ha)).2 rfl, (prU_iff h5 (hw.trans ha) (hu.trans ha)).2 rfl⟩

theorem cs_join (a b : Od M) : Cs (fun x => ∃ u w c, x = pA (pA u w) c ∧ EE (pA u c) a ∧ EE (pA w c) b) := by
  obtain ⟨c, hc⟩ := Od.bdd (M := M) (α := ({u : Od M // u < a} × {u : Od M // u < b}) × {u : Od M // u < a})
    (f := fun z => pA (pA z.1.1.1 z.1.2.1) z.2.1) (by fun_prop)
  obtain ⟨m, h1, h2⟩ := Od.gt2 (max a b) c
  have ha := (le_max_left a b).trans_lt h1; have hb := (le_max_right a b).trans_lt h1
  obtain ⟨y, hy⟩ := coded 6 ha hb
  refine ⟨y, fun x => (hy x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hx, u, hu, w, hw, c, hc, q, hq, h3, h4, ⟨p, hp, h5, h6⟩, p', hp', h7, h8⟩
    refine ⟨u, w, c, ?_, (prU_iff hp hu hc).1 h6 ▸ h5, (prU_iff hp' hw hc).1 h8 ▸ h7⟩
    rw [(prU_iff hx hq hc).1 h4, (prU_iff hq hu hw).1 h3]
  · rintro ⟨u, w, d, rfl, h3, h4⟩
    have hu := (lt_pA_left u d).trans h3.lt; have hd := (lt_pA_right u d).trans h3.lt
    have hw := (lt_pA_left w d).trans h4.lt
    have h5 : pA (pA u w) d < m := (hc ((⟨u, hu⟩, ⟨w, hw⟩), ⟨d, hd⟩)).trans h2
    have h6 : pA u w < m := (lt_pA_left _ _).trans h5
    exact ⟨h5, u, hu.trans ha, w, hw.trans hb, d, hd.trans ha, _, h6, (prU_iff h6 (hu.trans ha) (hw.trans hb)).2 rfl,
      (prU_iff h5 h6 (hd.trans ha)).2 rfl,
      ⟨_, h3.lt.trans ha, h3, (prU_iff (h3.lt.trans ha) (hu.trans ha) (hd.trans ha)).2 rfl⟩,
      ⟨_, h4.lt.trans hb, h4, (prU_iff (h4.lt.trans hb) (hw.trans hb) (hd.trans ha)).2 rfl⟩⟩

theorem cs_mem (a : Od M) : Cs (fun x => EE x a ∧ ∃ u w, x = pA u w ∧ EE u w) := by
  obtain ⟨m, ha⟩ := Od.gt a
  obtain ⟨y, hy⟩ := coded 7 ha ha
  refine ⟨y, fun x => (hy x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hx, h, u, hu, w, hw, h1, h2⟩
    exact ⟨h, u, w, (prU_iff hx hu hw).1 h1, h2⟩
  · rintro ⟨h, u, w, rfl, h1⟩
    have hx := h.lt.trans ha
    have hu := (lt_pA_left u w).trans hx; have hw := (lt_pA_right u w).trans hx
    exact ⟨hx, h, u, hu, w, hw, (prU_iff hx hu hw).2 rfl, h1⟩

theorem cs_ord (a : Od M) : Cs (fun x => EE x a ∧ ∃ u w, x = pA u w ∧ u < w) := by
  obtain ⟨m, ha⟩ := Od.gt a
  obtain ⟨y, hy⟩ := coded 8 ha ha
  refine ⟨y, fun x => (hy x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hx, h, u, hu, w, hw, h1, h2⟩
    exact ⟨h, u, w, (prU_iff hx hu hw).1 h1, h2⟩
  · rintro ⟨h, u, w, rfl, h1⟩
    have hx := h.lt.trans ha
    have hu := (lt_pA_left u w).trans hx; have hw := (lt_pA_right u w).trans hx
    exact ⟨hx, h, u, hu, w, hw, (prU_iff hx hu hw).2 rfl, h1⟩

/-! ## The same, for classes -/

namespace Cs
variable {S T : Od M → Prop}

theorem diff (hS : Cs S) (hT : Cs T) : Cs (fun w => S w ∧ ¬ T w) := by
  obtain ⟨a, ha⟩ := hS; obtain ⟨b, hb⟩ := hT
  exact (cs_diff a b).congr fun w => by rw [ha, hb]
theorem inter (hS : Cs S) (hT : Cs T) : Cs (fun w => S w ∧ T w) := (hS.diff (hS.diff hT)).congr fun w => by tauto
theorem prod (hS : Cs S) (hT : Cs T) : Cs (fun x => ∃ u w, S u ∧ T w ∧ x = pA u w) := by
  obtain ⟨a, ha⟩ := hS; obtain ⟨b, hb⟩ := hT
  exact (cs_prod a b).congr fun w => by simp only [ha, hb]
theorem dom (hS : Cs S) : Cs (fun x => ∃ w, S (pA x w)) := by
  obtain ⟨a, ha⟩ := hS; exact (cs_dom a).congr fun w => by simp only [ha]
theorem conv (hS : Cs S) : Cs (fun x => ∃ u w, S (pA u w) ∧ x = pA w u) := by
  obtain ⟨a, ha⟩ := hS; exact (cs_conv a).congr fun w => by simp only [ha]
theorem join (hS : Cs S) (hT : Cs T) : Cs (fun x => ∃ u w c, x = pA (pA u w) c ∧ S (pA u c) ∧ T (pA w c)) := by
  obtain ⟨a, ha⟩ := hS; obtain ⟨b, hb⟩ := hT
  exact (cs_join a b).congr fun w => by simp only [ha, hb]
theorem mem (hS : Cs S) : Cs (fun x => S x ∧ ∃ u w, x = pA u w ∧ EE u w) := by
  obtain ⟨a, ha⟩ := hS; exact (cs_mem a).congr fun w => by simp only [ha]
theorem ord (hS : Cs S) : Cs (fun x => S x ∧ ∃ u w, x = pA u w ∧ u < w) := by
  obtain ⟨a, ha⟩ := hS; exact (cs_ord a).congr fun w => by simp only [ha]

/-- Composition of relations. -/
theorem comp (hS : Cs S) (hT : Cs T) : Cs (fun x => ∃ u w, x = pA u w ∧ ∃ c, S (pA u c) ∧ T (pA c w)) := by
  refine (hS.join hT.conv).dom.congr fun x => ⟨?_, ?_⟩
  · rintro ⟨u, w, rfl, c, h1, h2⟩
    exact ⟨c, u, w, c, rfl, h1, c, w, h2, rfl⟩
  · rintro ⟨c, u, w, c', h, h1, c'', w', h2, h3⟩
    obtain ⟨rfl, rfl⟩ := pA_inj.1 h
    obtain ⟨rfl, rfl⟩ := pA_inj.1 h3
    exact ⟨u, _, rfl, _, h1, h2⟩

/-- The identity below `m`. -/
theorem idd (m : Od M) : Cs (fun x => ∃ u, u < m ∧ x = pA u u) := by
  have h := (cs_lt m).prod (cs_lt m)
  refine ((h.diff h.ord).diff (h.ord.conv)).congr fun x => ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨⟨u, u, hu, hu, rfl⟩, ?_⟩, ?_⟩
    · rintro ⟨_, a, b, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := pA_inj.1 h1; exact lt_irrefl _ h2
    · rintro ⟨a, b, ⟨_, c, d, h1, h2⟩, h3⟩
      obtain ⟨rfl, rfl⟩ := pA_inj.1 h1; obtain ⟨rfl, h4⟩ := pA_inj.1 h3
      exact lt_irrefl _ (h4 ▸ h2)
  · rintro ⟨⟨⟨u, w, hu, hw, rfl⟩, h1⟩, h2⟩
    rcases lt_trichotomy u w with h3 | rfl | h3
    · exact (h1 ⟨⟨u, w, hu, hw, rfl⟩, u, w, rfl, h3⟩).elim
    · exact ⟨u, hu, rfl⟩
    · exact (h2 ⟨w, u, ⟨⟨w, u, hw, hu, rfl⟩, w, u, rfl, h3⟩, rfl⟩).elim

end Cs

end
end Puente
