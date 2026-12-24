module

public import Positiva.Combi
public import Positiva.Conserva

@[expose] public section


/-!
# The edge colouring that a Cohen real adds

Research development (Claude Opus 5.6). After Hajnal and Komjáth, *Some remarks on the simultaneous chromatic
number*, Combinatorica 23 (2003), Theorem 1 with `κ = ω`. The graph is in the extension, and so are its proper colouring
`f` with the members of `ω₁` and the partitions of its vertices. Let `{x, y}` be an edge with `a = f x < b = f y`. The
first condition `s` of the generic branch that decides all this and has length at least the position of `a` in the enumeration of
`b` is used: if `s ⌢ τ` is on the branch, then the colour of the edge is the `τ`-th member of the enumeration of `b`.
-/

namespace Positiva
open Puente OAI.PartitionConsistency OAI.PartitionConsistency.ForcingQuotient

section
variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
  {Δ T : Type} [Cod M Δ] [Small M Δ] [Cod M T] [Small M T] [LinearOrder T] [IWO M T]

/-! ## In the model -/

/-- `p` decides the colours `a`, `b` of `x`, `y` and that they are joined, and has length at least the position of `a`. -/
noncomputable def rdy (A : Arb M P) (j : Fn M (T × T) (Om M)) (Sf : Fn M ((Δ × T) × P) Prop) (SR : Fn M ((Δ × Δ) × P) Prop) :
    Fn M (((Δ × Δ) × (T × T)) × P) Prop :=
  ⟨fun z => (Sf ((z.1.1.1, z.1.2.1), z.2) ∧ Sf ((z.1.1.2, z.1.2.2), z.2) ∧ SR (z.1.1, z.2)) ∧ j (z.1.2.2, z.1.2.1) ≤ A.len z.2,
    by have := A.len_df; fun_prop⟩

/-- `s` is the first such condition on its branch. -/
noncomputable def fst' (A : Arb M P) (D : Fn M (((Δ × Δ) × (T × T)) × P) Prop) : Fn M (((Δ × Δ) × (T × T)) × P) Prop :=
  ⟨fun z => D z ∧ ∀ t, z.2 ≤ t → A.len t < A.len z.2 → ¬ D (z.1, t), by have := A.len_df; fun_prop⟩

/-- `q` decides that the colour of the edge is `ξ`. -/
noncomputable def ecol (A : Arb M P) (e : Fn M (T × Om M) T) (F : Fn M (((Δ × Δ) × (T × T)) × P) Prop) :
    Fn M (((Δ × Δ) × T) × P) Prop :=
  ⟨fun z => ∃ w : T × T, ∃ s : P, ∃ τ : Om M, w.1 < w.2 ∧ F ((z.1.1, w), s) ∧ z.2 ≤ A.ap s τ ∧ z.1.2 = e (w.2, τ), by
    have h1 := A.ap_df
    have h2 : Df M (fun z : ((((( Δ × Δ) × T) × P) × (T × T)) × P) × Om M => A.ap z.1.2 z.2) :=
      h1.comp (f := fun z : ((((( Δ × Δ) × T) × P) × (T × T)) × P) × Om M => (z.1.2, z.2)) (by fun_prop)
    fun_prop⟩

theorem exists_fst (A : Arb M P) {D : Fn M (((Δ × Δ) × (T × T)) × P) Prop} {w : (Δ × Δ) × (T × T)} {t : P} (h : D (w, t)) :
    ∃ s, t ≤ s ∧ fst' A D (w, s) := by
  have hl := A.len_df
  obtain ⟨n, ⟨s, h1, h2, rfl⟩, h3⟩ := (inferInstance : IWO M (Om M)).min (p := fun n => ∃ s, t ≤ s ∧ D (w, s) ∧ A.len s = n)
    (by fun_prop) ⟨_, t, le_rfl, h, rfl⟩
  exact ⟨s, h1, h2, fun u hu hl h4 => absurd (h3 _ ⟨u, h1.trans hu, h4, rfl⟩) (not_le.2 hl)⟩

/-- The first condition on the generic branch has a definite length. -/
theorem fst_len (A : Arb M P) {D : Fn M (((Δ × Δ) × (T × T)) × P) Prop} {w : (Δ × Δ) × (T × T)} {G : GenericFilter P}
    {s s' : P} (hs : Gm G s) (hs' : Gm G s') (h : fst' A D (w, s)) (h' : fst' A D (w, s')) : A.len s = A.len s' := by
  have key : ∀ {s s' : P}, Gm G s → Gm G s' → fst' A D (w, s) → fst' A D (w, s') → ¬ A.len s' < A.len s := by
    intro s s' hs hs' h h' hl
    obtain ⟨r, _, h1, h2⟩ := hs.dir hs'
    exact h.2 s' (A.comp h2 h1 hl.le) hl h'.1
  exact le_antisymm (not_lt.1 (key hs hs' h h')) (not_lt.1 (key hs' hs h' h))

end

section
variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
  {G : GenericFilter P} [hG : Fact (Gen M G)] {Δ : Type} [Cod M Δ] [Small M Δ]

/-- The generic branch is long. -/
theorem branch_long (A : Arb M P) {t : P} (ht : Gm G t) (m : Om M) : ∃ s, Gm G s ∧ s ≤ t ∧ m ≤ A.len s := by
  have hl := A.len_df
  exact hG.out.below ht (D := fun s => m ≤ A.len s) (by fun_prop) fun q _ => (A.long q m).imp fun _ h => h

/-- **The colouring of Hajnal and Komjáth**, for the graphs of the extension on a type of the model. -/
theorem hk (A : Arb M P) (W : Hart M (Om M)) {f : Ck M G Δ → Ck M G W.T} (hf : Df (Ext M G) f)
    (R : Fn (Ext M G) (Ck M G Δ × Ck M G Δ) Prop) (hs : ∀ x y, R (x, y) → R (y, x)) (hp : ∀ x y, R (x, y) → f x ≠ f y)
    (hnc : ¬ ∃ k : Fn (Ext M G) (Ck M G Δ) (Om (Ext M G)), ∀ x y, R (x, y) → ¬ k x = k y) :
    ∃ c : Ck M G Δ × Ck M G Δ → Ck M G W.T, Df (Ext M G) c ∧ ∀ g : Ck M G Δ → Om (Ext M G), Df (Ext M G) g →
      ∃ n, ∀ ξ, ∃ x y, R (x, y) ∧ dn (f x) < dn (f y) ∧ g x = n ∧ g y = n ∧ c (x, y) = ξ := by
  obtain ⟨e, j, hej, hcol⟩ := exists_enum W
  have p1 : ∀ {α β : Type} [Cod M α] [Small M α] [Cod M β] [Small M β],
      Df (Ext M G) (fun z : Ck M G (α × β) => (up (dn z).1 : Ck M G α)) := fun {α β} _ _ _ _ => Df.lift (f := fun z : α × β => z.1) (by fun_prop)
  have p2 : ∀ {α β : Type} [Cod M α] [Small M α] [Cod M β] [Small M β],
      Df (Ext M G) (fun z : Ck M G (α × β) => (up (dn z).2 : Ck M G β)) := fun {α β} _ _ _ _ => Df.lift (f := fun z : α × β => z.2) (by fun_prop)
  -- the names of the graph and of its colouring
  have a1 := p1 (α := Δ) (β := W.T)
  have a2 := p2 (α := Δ) (β := W.T)
  have b1 := p1 (α := Δ) (β := Δ)
  have b2 := p2 (α := Δ) (β := Δ)
  obtain ⟨Sf, hSf, hf'⟩ := exists_name (X := fun z : Ck M G (Δ × W.T) => f (up (dn z).1) = up (dn z).2) (by fun_prop)
  have hf' : ∀ x a, f x = a ↔ ∃ p, Gm G p ∧ Sf ((dn x, dn a), p) := fun x a => hf' (dn x, dn a)
  obtain ⟨SR, hSR, hR'⟩ := exists_name (X := fun z : Ck M G (Δ × Δ) => R (up (dn z).1, up (dn z).2)) (by fun_prop)
  have hR' : ∀ x y, R (x, y) ↔ ∃ p, Gm G p ∧ SR ((dn x, dn y), p) := fun x y => hR' (dn x, dn y)
  -- the colour of an edge
  let F := fst' A (rdy A j Sf SR)
  obtain ⟨E, hE⟩ : ∃ E : Fn M (((Δ × Δ) × W.T) × P) Prop, ∀ x y ξ q, E (((x, y), ξ), q) ↔
      ∃ w : W.T × W.T, ∃ s : P, ∃ τ : Om M, w.1 < w.2 ∧ F (((x, y), w), s) ∧ q ≤ A.ap s τ ∧ ξ = e (w.2, τ) :=
    ⟨ecol A e F, fun _ _ _ _ => Iff.rfl⟩
  let Θ : Ck M G Δ × Ck M G Δ → Ck M G W.T → Prop := fun z ξ => ∃ q, Gm G q ∧ E (((dn z.1, dn z.2), dn ξ), q)
  have hΘ : Df (Ext M G) (fun z : (Ck M G Δ × Ck M G Δ) × Ck M G W.T => Θ z.1 z.2) :=
    (Df.gen₂ (S := fun (z : Δ × Δ) (ξ : W.T) q => E ((z, ξ), q)) (by fun_prop)).comp
      (f := fun z : (Ck M G Δ × Ck M G Δ) × Ck M G W.T => ((up (dn z.1.1, dn z.1.2) : Ck M G (Δ × Δ)), z.2))
      ((Df.pr₂.comp (f := fun z : (Ck M G Δ × Ck M G Δ) × Ck M G W.T => z.1) (by fun_prop)).pair (by fun_prop))
  have val : ∀ {x y s a b}, Gm G s → F (((dn x, dn y), (a, b)), s) → R (x, y) ∧ f x = up a ∧ f y = up b :=
    fun {x y s a b} hs h => ⟨(hR' x y).2 ⟨s, hs, h.1.1.2.2⟩, (hf' x (up a)).2 ⟨s, hs, h.1.1.1⟩, (hf' y (up b)).2 ⟨s, hs, h.1.1.2.1⟩⟩
  have uniq : ∀ z ξ ξ', Θ z ξ → Θ z ξ' → ξ = ξ' := by
    rintro ⟨x, y⟩ ⟨ξ⟩ ⟨ξ'⟩ ⟨q, hq, h⟩ ⟨q', hq', h'⟩
    obtain ⟨⟨a, b⟩, s, τ, _, h2, h3, h4⟩ := (hE _ _ _ _).1 h
    obtain ⟨⟨a', b'⟩, s', τ', _, h2', h3', h4'⟩ := (hE _ _ _ _).1 h'
    have g1 := hq.up h3
    have g1' := hq'.up h3'
    have g2 := g1.up (A.ap_le _ _)
    have g2' := g1'.up (A.ap_le _ _)
    obtain ⟨_, e1, e2⟩ := val g2 h2
    obtain ⟨_, e1', e2'⟩ := val g2' h2'
    cases congrArg dn (e1.symm.trans e1')
    cases congrArg dn (e2.symm.trans e2')
    have hl := fst_len A g2 g2' h2 h2'
    obtain ⟨r, _, h5, h6⟩ := g1.dir g1'
    have h7 : A.ap s' τ' ≤ A.ap s τ := A.comp h5 h6 (by rw [A.len_ap, A.len_ap, hl])
    have h8 := A.ap_inj h7 hl.symm
    have h4 : ξ = e (b, τ) := h4
    have h4' : ξ' = e (b, τ') := h4'
    rw [h4, h4', h8]
  obtain ⟨c, hc, hc'⟩ := choice (M := Ext M G) (α := Ck M G Δ × Ck M G Δ) (β := Ck M G W.T)
    (R := fun z ξ => (∃ ξ', Θ z ξ') → Θ z ξ) (by
      have h1 : Df (Ext M G) (fun z : ((Ck M G Δ × Ck M G Δ) × Ck M G W.T) × Ck M G W.T => Θ z.1.1 z.2) :=
        hΘ.comp (f := fun z : ((Ck M G Δ × Ck M G Δ) × Ck M G W.T) × Ck M G W.T => (z.1.1, z.2)) (by fun_prop)
      fun_prop) fun z => by
        by_cases h : ∃ ξ, Θ z ξ
        · exact h.imp fun _ h _ => h
        · exact ⟨up W.ne.some, fun h' => (h h').elim⟩
  have hcΘ : ∀ {z ξ}, Θ z ξ → c z = ξ := fun {z ξ} h => uniq z _ _ (hc' z ⟨ξ, h⟩) h
  refine ⟨c, hc, fun g hg => ?_⟩
  -- the name of the partition
  obtain ⟨o, ho, hoi⟩ := om_ck (M := M) (G := G)
  have c1 := p1 (α := Δ) (β := Om M)
  have c2 := p2 (α := Δ) (β := Om M)
  obtain ⟨Sg, hSg, hg'⟩ := exists_name (X := fun z : Ck M G (Δ × Om M) => o (g (up (dn z).1)) = up (dn z).2) (by fun_prop)
  have hg' : ∀ x n, o (g x) = n ↔ ∃ p, Gm G p ∧ Sg ((dn x, dn n), p) := fun x n => hg' (dn x, dn n)
  -- a part of a class that is decided by one condition, and whose chromatic number is uncountable
  let L : Fn (Ext M G) (Ck M G Δ × Ck M G (P × Om M)) Prop :=
    ⟨fun z => Gm G (dn z.2).1 ∧ Sg ((dn z.1, (dn z.2).2), (dn z.2).1), by
      have h1 : Df (Ext M G) (fun z : Ck M G Δ × Ck M G (P × Om M) => Gm G (dn z.2).1) :=
        Df.gm.comp (f := fun z : Ck M G Δ × Ck M G (P × Om M) => (up (dn z.2).1 : Ck M G P))
          (p1.comp (f := fun z : Ck M G Δ × Ck M G (P × Om M) => z.2) (by fun_prop))
      exact h1.and (Df.rel₂ (S := fun (x : Δ) (i : P × Om M) => Sg ((x, i.2), i.1)) (by fun_prop))⟩
  obtain ⟨⟨p₁, n⟩, hi⟩ : ∃ i, ¬ ∃ k : Fn (Ext M G) (Ck M G Δ) (Om (Ext M G)), ∀ x y, L (x, i) → L (y, i) → R (x, y) → ¬ k x = k y := by
    by_contra hall
    push Not at hall
    obtain ⟨kk, hkk, hkk'⟩ := choice (M := Ext M G) (α := Ck M G (P × Om M)) (β := Fn (Ext M G) (Ck M G Δ) (Om (Ext M G)))
      (R := fun i k => ∀ x y, L (x, i) → L (y, i) → R (x, y) → ¬ k x = k y) (by fun_prop) hall
    obtain ⟨q, hq, hq'⟩ := choice (M := Ext M G) (α := Ck M G Δ) (β := Ck M G (P × Om M))
      (R := fun x i => L (x, i)) (by fun_prop) fun x => by
        obtain ⟨p, h1, h2⟩ := (hg' x _).1 rfl
        exact ⟨up (p, _), h1, h2⟩
    obtain ⟨τ, hτ, hτi⟩ : Emb (Ext M G) (Ck M G (P × Om M) × Om (Ext M G)) (Om (Ext M G)) :=
      Sq.om.le_prod ((Sq.om.le_prod A.ctb (Emb.refl _)).lift.trans ck_om) (Emb.refl _)
    refine hnc ⟨⟨fun x => τ (q x, kk (q x) x), by fun_prop⟩, fun x y hxy h => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hτi h)
    have h3 := hq' y
    rw [← h1] at h2 h3
    exact hkk' (q x) x y (hq' x) h3 hxy h2
  obtain ⟨x₀, hx₀⟩ : ∃ x, L (x, up (p₁, n)) := by
    by_contra h
    exact hi ⟨⟨fun _ => Om.zero, by fun_prop⟩, fun x _ hx => (h ⟨x, hx⟩).elim⟩
  have hp₁ : Gm G p₁ := hx₀.1
  have gL : ∀ {x p}, Gm G p → Sg ((dn x, n), p) → g x = g x₀ := fun {x p} hp h =>
    hoi (((hg' x (up n)).2 ⟨p, hp, h⟩).trans ((hg' x₀ (up n)).2 ⟨p₁, hx₀⟩).symm)
  refine ⟨g x₀, fun ξ => by_contra fun hno => ?_⟩
  -- a condition below which the colour is missed
  obtain ⟨r, hr, h1⟩ := hG.out.meet (fun q => (∃ x y, E (((x, y), dn ξ), q) ∧ Sg ((x, n), q) ∧ Sg ((y, n), q)) ∨
      ∀ q', q' ≤ q → ¬ ∃ x y, E (((x, y), dn ξ), q') ∧ Sg ((x, n), q') ∧ Sg ((y, n), q')) (by fun_prop) fun q => by
    by_cases h : ∃ q', q' ≤ q ∧ ∃ x y, E (((x, y), dn ξ), q') ∧ Sg ((x, n), q') ∧ Sg ((y, n), q')
    · obtain ⟨q', hq, h⟩ := h; exact ⟨q', hq, Or.inl h⟩
    · exact ⟨q, le_rfl, Or.inr fun q' hq h' => h ⟨q', hq, h'⟩⟩
  have h1 := h1.resolve_left (by
    rintro ⟨x, y, h2, h3, h4⟩
    have h5 : c (up x, up y) = ξ := hcΘ ⟨r, hr, h2⟩
    obtain ⟨⟨a, b⟩, s, τ, h6, h7, h8, _⟩ := (hE _ _ _ _).1 h2
    obtain ⟨h9, e1, e2⟩ := val (x := up x) (y := up y) ((hr.up h8).up (A.ap_le _ _)) h7
    exact hno ⟨up x, up y, h9, by rw [e1, e2]; exact h6, gL (x := up x) hr h3, gL (x := up y) hr h4, h5⟩)
  obtain ⟨p, hp', h2, h3⟩ := hr.dir hp₁
  obtain ⟨k, hk⟩ := hcol (A.len p)
  -- then the places are bounded
  have key : ∀ x y, L (x, up (p₁, n)) → L (y, up (p₁, n)) → R (x, y) → dn (f x) < dn (f y) → dn ξ ≤ dn (f y) →
      j (dn (f y), dn (f x)) < A.len p := by
    intro x y hx hy hxy hlt hξ
    by_contra hj
    obtain ⟨q1, g1, k1⟩ := (hf' x _).1 rfl
    obtain ⟨q2, g2, k2⟩ := (hf' y _).1 rfl
    obtain ⟨q3, g3, k3⟩ := (hR' x y).1 hxy
    obtain ⟨u, hu, l1, l2⟩ := g1.dir g2
    obtain ⟨v, hv, l3, l4⟩ := hu.dir g3
    obtain ⟨t, ht, l5, l6⟩ := branch_long A hv (j (dn (f y), dn (f x)))
    have h4 : rdy A j Sf SR (((dn x, dn y), (dn (f x), dn (f y))), t) :=
      ⟨⟨hSf (l5.trans (l3.trans l1)) k1, hSf (l5.trans (l3.trans l2)) k2, hSR (l5.trans l4) k3⟩, l6⟩
    obtain ⟨s, hts, h5⟩ := exists_fst A h4
    obtain ⟨w, _, l7, l8⟩ := (ht.up hts).dir hp'
    have h6 : s ≤ p := A.comp l8 l7 ((not_lt.1 hj).trans h5.1.2)
    have h7 : A.ap s (j (dn (f y), dn ξ)) ≤ p := (A.ap_le _ _).trans h6
    exact h1 _ (h7.trans h2) ⟨dn x, dn y, (hE _ _ _ _).2 ⟨(dn (f x), dn (f y)), s, _, hlt, h5, le_rfl, (hej _ _ hξ).symm⟩,
      hSg (h7.trans h3) hx.2, hSg (h7.trans h3) hy.2⟩
  -- and the part has a countable colouring
  obtain ⟨π, hπ, hπi⟩ := (Sq.om (M := M)).emb
  obtain ⟨u₀, hu₀, hui⟩ := ck_om (M := M) (G := G)
  have hκ : Df (Ext M G) (fun x : Ck M G Δ => u₀ (up (π (k (dn (f x)), j (dn ξ, dn (f x)))))) :=
    hu₀.comp ((Df.lift (f := fun a : W.T => π (k a, j (dn ξ, a))) (by fun_prop)).comp hf)
  have col : ∀ x y, L (x, up (p₁, n)) → L (y, up (p₁, n)) → R (x, y) → dn (f x) < dn (f y) →
      u₀ (up (π (k (dn (f x)), j (dn ξ, dn (f x))))) ≠ u₀ (up (π (k (dn (f y)), j (dn ξ, dn (f y))))) := by
    intro x y hx hy hxy hlt h
    obtain ⟨h4, h5⟩ := Prod.mk.inj (hπi (congrArg dn (hui h)))
    by_cases hξ : dn ξ ≤ dn (f y)
    · exact hk _ _ hlt (key x y hx hy hxy hlt hξ) h4
    · have h6 := (not_le.1 hξ).le
      have h7 := hej _ _ (hlt.le.trans h6)
      rw [h5, hej _ _ h6] at h7
      exact hlt.ne' h7
  refine hi ⟨⟨_, hκ⟩, fun x y hx hy hxy h => ?_⟩
  rcases lt_trichotomy (dn (f x)) (dn (f y)) with h4 | h4 | h4
  · exact col x y hx hy hxy h4 h
  · exact hp x y hxy (Ck.ext h4)
  · exact col y x hy hx (hs x y hxy) h4 h.symm

end
end Positiva
