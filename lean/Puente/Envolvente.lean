module

public import Puente.Jerarquia
public import Puente.Conservacion

@[expose] public section


/-!
# Skolem hulls and collapses in a well-order of the model

Audit development (Claude Opus 5.6). For one formula and a small infinite set of parameters there is a hull which
is not greater than the set of parameters. Any definable part of a well-order is collapsed onto an initial segment.
-/

namespace Puente
open OAI.PartitionConsistency

/-! ## Tuples as a coded type -/

section
variable {M : Type} [SetModel M] {A B : Type} [Cod M A] [Cod M B] {γ : Type} [Cod M γ]

noncomputable instance : Cod M Unit where
  code _ := emp
  inj _ _ _ := rfl
  dom' := DefT.congr (R := fun v => v 0 = emp) (by crudo') fun v => ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

instance : Small M Unit := Small.of_mem (sng emp) fun _ => mem_sng.2 rfl

noncomputable instance codTp : (n : ℕ) → Cod M (Tp A n)
  | 0 => inferInstanceAs (Cod M Unit)
  | n + 1 => letI := codTp n; inferInstanceAs (Cod M (Tp A n × A))

instance smallTp [Small M A] : (n : ℕ) → Small M (Tp A n)
  | 0 => inferInstanceAs (Small M Unit)
  | n + 1 => haveI := smallTp n; inferInstanceAs (Small M (Tp A n × A))

theorem Df.tfst {n : ℕ} : Df M (fun v : Tp A (n + 1) => v.1) := Df.fst' (M := M) (α := Tp A n) (β := A)
theorem Df.tsnd {n : ℕ} : Df M (fun v : Tp A (n + 1) => v.2) := Df.snd' (M := M) (α := Tp A n) (β := A)
theorem Df.tpair {n : ℕ} {f : γ → Tp A n} {g : γ → A} (hf : Df M f) (hg : Df M g) :
    Df M (fun c => ((f c, g c) : Tp A (n + 1))) := Df.pair (M := M) (β := Tp A n) (γ := A) hf hg

theorem Df.get : ∀ {n : ℕ} (i : Vr n), Df M (fun v : Tp A n => i.get v)
  | _, .last => Df.tsnd
  | _, .up i => (Df.get i).comp Df.tfst

theorem Df.tin : ∀ {n : ℕ} {S : γ → A → Prop} {v : γ → Tp A n}, Df M (fun z : γ × A => S z.1 z.2) → Df M v →
    Df M (fun c => (v c).In (S c))
  | 0, _, _, _, _ => Df.const True
  | n + 1, S, v, hS, hv => (Df.tin hS (Df.tfst.comp hv)).and (hS.comp (f := fun c => (c, (v c).2)) (Df.id.pair (Df.tsnd.comp hv)))

theorem Df.tmap {e : A → B} (he : Df M e) : ∀ {n : ℕ}, Df M (fun v : Tp A n => v.map e)
  | 0 => Df.const ()
  | _ + 1 => Df.tpair ((Df.tmap he).comp Df.tfst) (he.comp Df.tsnd)

theorem Emb.tp {I : Type} [Cod M I] (h : Sq M I) : ∀ n : ℕ, Emb M (Tp I n) I
  | 0 => by
    obtain ⟨a, _⟩ := h.two
    exact ⟨fun _ => a, by fun_prop, fun _ _ _ => rfl⟩
  | n + 1 => h.le_prod (α := Tp I n) (β := I) (Emb.tp h n) (Emb.refl I)

theorem Tp.In.lift {S : B → Prop} {e : A → B} (h : ∀ x, S x → ∃ i, e i = x) : ∀ {n : ℕ} {v : Tp B n}, v.In S →
    ∃ u : Tp A n, u.map e = v
  | 0, _, _ => ⟨(), rfl⟩
  | n + 1, v, hv => by
    obtain ⟨u, hu⟩ := Tp.In.lift h hv.1
    obtain ⟨i, hi⟩ := h _ hv.2
    exact ⟨(u, i), Prod.ext hu hi⟩

end

/-! ## Least members, and the collapse of a definable part of a well-order -/

section
variable {M : Type} [SetModel M] {T : Type} [Cod M T] [Small M T] [LinearOrder T] [IWO M T] {γ : Type} [Cod M γ]

theorem exists_least_fun (b₀ : T) {p : γ → T → Prop} (hp : Df M (fun z : γ × T => p z.1 z.2)) :
    ∃ f : γ → T, Df M f ∧ ∀ c, (∃ z, p c z) → p c (f c) ∧ ∀ z, p c z → f c ≤ z := by
  have hp' : Df M (fun z : (γ × T) × T => p z.1.1 z.2) := hp.comp (f := fun z : (γ × T) × T => (z.1.1, z.2)) (by fun_prop)
  have key : ∀ c, ∃ z, ∀ z', ((p c z' ∧ ∀ w, p c w → z' ≤ w) ∨ (¬ ∃ z, p c z) ∧ z' = b₀) ↔ z' = z := fun c => by
    by_cases h : ∃ z, p c z
    · obtain ⟨z, hz, hz'⟩ := IWO.min (M := M) (hp.sec c) h
      refine ⟨z, fun z' => ⟨?_, fun e => Or.inl (e ▸ ⟨hz, hz'⟩)⟩⟩
      rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · exact le_antisymm (h2 z hz) (hz' z' h1)
      · exact (h1 h).elim
    · exact ⟨b₀, fun z' => ⟨fun h' => h'.elim (fun h1 => (h ⟨_, h1.1⟩).elim) And.right, fun e => Or.inr ⟨h, e⟩⟩⟩
  choose f hf using key
  refine ⟨f, Df.of_unique (p := fun c z' => (p c z' ∧ ∀ w, p c w → z' ≤ w) ∨ (¬ ∃ z, p c z) ∧ z' = b₀)
    (by fun_prop) hf, fun c hc => ?_⟩
  exact ((hf c _).2 rfl).resolve_right fun h => h.1 hc

theorem exists_collapse {H : T → Prop} (hH : Df M H) (b₀ : T) : ∃ j : T → T, Df M j ∧ (∀ x, j x ≤ x) ∧
    (∀ x y, H x → x < y → j x < j y) ∧ ∀ x, ∀ z, z < j x → ∃ y, H y ∧ y < x ∧ j y = z := by
  obtain ⟨G, hG, hG'⟩ := exists_least_fun (M := M) (T := T) (γ := T × Fn M T T) b₀
    (p := fun c z => ∀ y, y < c.1 → H y → c.2 y < z) (by fun_prop)
  obtain ⟨j, hj, h⟩ := (IWO.wo (M := M) (α := T)).rec_ex b₀ (H := fun x F => G (x, F)) (by fun_prop)
  have key : ∀ x, (∃ z, ∀ y, y < x → H y → j y < z) → (∀ y, y < x → H y → j y < j x) ∧
      ∀ z, (∀ y, y < x → H y → j y < z) → j x ≤ z := by
    intro x hx
    obtain ⟨hc, e⟩ := h x
    have e2 : ∀ y, y < x → cut (fun a b : T => a < b) b₀ x j y = j y := fun y hy => by unfold cut; simp [hy]
    have e3 : ∀ z, (∀ y, y < x → H y → (⟨cut (fun a b : T => a < b) b₀ x j, hc⟩ : Fn M T T) y < z) ↔
        ∀ y, y < x → H y → j y < z := fun z => forall₃_congr fun y hy _ => by
      change cut (fun a b : T => a < b) b₀ x j y < z ↔ _; rw [e2 y hy]
    obtain ⟨h1, h2⟩ := hG' (x, ⟨cut (fun a b : T => a < b) b₀ x j, hc⟩) (hx.imp fun z hz => (e3 z).2 hz)
    rw [e]
    exact ⟨(e3 _).1 h1, fun z hz => h2 z ((e3 z).2 hz)⟩
  have hle : ∀ x, j x ≤ x := by
    refine IWO.ind (M := M) (p := fun x => j x ≤ x) (by fun_prop) fun x ih => ?_
    have h1 : ∀ y, y < x → H y → j y < x := fun y hy _ => (ih y hy).trans_lt hy
    exact (key x ⟨x, h1⟩).2 x h1
  have hb : ∀ x, ∃ z, ∀ y, y < x → H y → j y < z := fun x => ⟨x, fun y hy _ => (hle y).trans_lt hy⟩
  refine ⟨j, hj, hle, fun x y hx hxy => (key y (hb y)).1 x hxy hx, ?_⟩
  refine IWO.ind (M := M) (p := fun x => ∀ z, z < j x → ∃ y, H y ∧ y < x ∧ j y = z) (by fun_prop) fun x ih z hz => ?_
  have h1 : ¬ ∀ y, y < x → H y → j y < z := fun h2 => absurd ((key x (hb x)).2 z h2) (not_le.2 hz)
  push Not at h1
  obtain ⟨y, hy, hHy, h2⟩ := h1
  rcases le_iff_lt_or_eq.1 h2 with h3 | rfl
  · obtain ⟨y', h4, h5, h6⟩ := ih y hy z h3
    exact ⟨y', h4, h5.trans hy, h6⟩
  · exact ⟨y, hHy, hy, rfl⟩

/-! ## Covers -/

/-- `S` is contained in an image of `I`. -/
def Cv (M : Type) [SetModel M] (I : Type) {T : Type} [Cod M I] [Cod M T] (S : T → Prop) : Prop :=
  ∃ e : I → T, Df M e ∧ ∀ x, S x → ∃ i, e i = x

variable {I : Type} [Cod M I] [Small M I]

omit [Small M T] [LinearOrder T] [IWO M T] in
theorem Cv.of [Nonempty γ] (h : Emb M γ I) {g : γ → T} (hg : Df M g) {S : T → Prop} (hS : ∀ x, S x → ∃ c, g c = x) :
    Cv M I S := by
  obtain ⟨f, hf, hf'⟩ := h.surj
  refine ⟨fun i => g (f i), by fun_prop, fun x hx => ?_⟩
  obtain ⟨c, rfl⟩ := hS x hx
  obtain ⟨i, rfl⟩ := hf' c
  exact ⟨i, rfl⟩

omit [Small M T] [LinearOrder T] [IWO M T] in
theorem Cv.or (hI : Sq M I) {S S' : T → Prop} (h : Cv M I S) (h' : Cv M I S') : Cv M I (fun x => S x ∨ S' x) := by
  classical
  obtain ⟨e, he, h1⟩ := h
  obtain ⟨e', he', h2⟩ := h'
  have := hI.ne
  refine Cv.of (γ := Prop × I) (hI.le_prod hI.prop_le (Emb.refl I)) (g := fun z => if z.1 then e z.2 else e' z.2)
    (by fun_prop) fun x hx => ?_
  rcases hx with hx | hx
  · obtain ⟨i, rfl⟩ := h1 x hx; exact ⟨(True, i), by simp⟩
  · obtain ⟨i, rfl⟩ := h2 x hx; exact ⟨(False, i), by simp⟩

omit [Small M I] [LinearOrder T] [IWO M T] in
theorem Cv.emb {S : T → Prop} [Fact (Df M S)] (h : Cv M I S) : Emb M {x // S x} I := by
  obtain ⟨e, he, h1⟩ := h
  obtain ⟨g, hg, hg'⟩ := choice (M := M) (α := {x // S x}) (β := I) (R := fun x i => e i = x.1) (by fun_prop)
    fun x => h1 x.1 x.2
  exact ⟨g, hg, fun x y hxy => Subtype.ext (by rw [← hg' x, hxy, hg' y])⟩

/-! ## Skolem hulls -/

variable (E : T → T → Prop)

/-- `x` is the least witness. -/
def Lst {n : ℕ} (ψ : Fml (n + 1)) (v : Tp T n) (x : T) : Prop :=
  Sat (fun _ => True) (fun a b : T => a < b) E (n := n + 1) (v, x) ψ ∧
    ∀ y, Sat (fun _ => True) (fun a b : T => a < b) E (n := n + 1) (v, y) ψ → x ≤ y

/-- The least witnesses of the existential subformulas, for parameters in `S`. -/
def Sk : {n : ℕ} → Fml n → (T → Prop) → T → Prop
  | _, .lt _ _, _, _ => False
  | _, .mem _ _, _, _ => False
  | _, .eq _ _, _, _ => False
  | _, .neg φ, S, x => Sk φ S x
  | _, .and φ ψ, S, x => Sk φ S x ∨ Sk ψ S x
  | n, .ex ψ, S, x => Sk ψ S x ∨ ∃ v : Tp T n, v.In S ∧ Lst E ψ v x

variable {E} (hE : Df M (fun z : T × T => E z.1 z.2))
include hE

theorem df_sat {n : ℕ} (φ : Fml n) : Df M (fun v : Tp T n => Sat (fun _ => True) (fun a b : T => a < b) E v φ) :=
  Df.sat φ (U := fun _ _ => True) (lt := fun _ a b => a < b) (E := fun _ => E) (by fun_prop) (by fun_prop)
    (hE.comp (f := fun z : Tp T n × T × T => (z.2.1, z.2.2)) (by fun_prop)) Df.get

theorem df_lst {n : ℕ} (ψ : Fml (n + 1)) : Df M (fun z : Tp T n × T => Lst E ψ z.1 z.2) := by
  have h1 : Df M (fun z : Tp T n × T => Sat (fun _ => True) (fun a b : T => a < b) E (n := n + 1) (z.1, z.2) ψ) :=
    df_sat hE ψ
  have h2 : Df M (fun z : (Tp T n × T) × T => Sat (fun _ => True) (fun a b : T => a < b) E (n := n + 1) (z.1.1, z.2) ψ) :=
    h1.comp (f := fun z : (Tp T n × T) × T => (z.1.1, z.2)) (by fun_prop)
  unfold Lst; fun_prop

theorem df_sk : ∀ {n : ℕ} (φ : Fml n), Df M (fun z : Fn M T Prop × T => Sk E φ z.1 z.2) := by
  intro n φ
  induction φ with
  | lt | mem | eq => exact Df.const False
  | neg φ ih => exact ih
  | and φ ψ h1 h2 => exact h1.or h2
  | @ex n ψ ih =>
    refine Df.or ih (Df.ex (p := fun (z : Fn M T Prop × T) v => v.In z.1 ∧ Lst E ψ v z.2) (Df.and ?_ ?_))
    · exact Df.tin (γ := (Fn M T Prop × T) × Tp T n) (S := fun z x => z.1.1 x) (v := fun z => z.2) (by fun_prop) (by fun_prop)
    · exact (df_lst hE ψ).comp (f := fun z : (Fn M T Prop × T) × Tp T n => (z.2, z.1.2)) (by fun_prop)

theorem cv_sk (hI : Sq M I) {S : T → Prop} (hS : Cv M I S) : ∀ {n : ℕ} (φ : Fml n), Cv M I (Sk E φ S) := by
  obtain ⟨e, he, h1⟩ := hS
  have h0 : Cv M I (fun _ : T => False) := ⟨e, he, fun _ h => h.elim⟩
  intro n φ
  induction φ with
  | lt | mem | eq => exact h0
  | neg φ ih => exact ih
  | and φ ψ h1 h2 => exact Cv.or hI h1 h2
  | @ex n ψ ih =>
    refine Cv.or hI ih ?_
    obtain ⟨i₀⟩ := hI.ne
    have : Nonempty (Tp I n) := by
      clear * - i₀
      induction n with
      | zero => exact ⟨()⟩
      | succ n ih => obtain ⟨u⟩ := ih; exact ⟨(u, i₀)⟩
    obtain ⟨g, hg, hg'⟩ := choice (M := M) (α := Tp I n) (β := T)
      (R := fun u x => (∃ x', Lst E ψ (u.map e) x') → Lst E ψ (u.map e) x) (by
        have h2 : Df M (fun u : Tp I n => u.map e) := Df.tmap he
        have h3 : Df M (fun z : Tp I n × T => Lst E ψ (z.1.map e) z.2) :=
          (df_lst hE ψ).comp (f := fun z : Tp I n × T => (z.1.map e, z.2)) (by fun_prop)
        have h4 : Df M (fun z : (Tp I n × T) × T => Lst E ψ (z.1.1.map e) z.2) :=
          h3.comp (f := fun z : (Tp I n × T) × T => (z.1.1, z.2)) (by fun_prop)
        fun_prop) fun u => by
          by_cases h : ∃ x', Lst E ψ (u.map e) x'
          · exact h.imp fun x hx _ => hx
          · exact ⟨e i₀, fun h' => (h h').elim⟩
    refine Cv.of (Emb.tp hI n) hg fun x hx => ?_
    obtain ⟨v, hv, hx⟩ := hx
    obtain ⟨u, rfl⟩ := hv.lift h1
    have h2 := hg' u ⟨x, hx⟩
    exact ⟨u, le_antisymm (h2.2 x hx.1) (hx.2 _ h2.1)⟩

/-- **Löwenheim–Skolem** for one formula, in the model. -/
theorem exists_sk_hull (hinf : Emb M (Om M) I) (hI : Sq M I) {S : T → Prop} (hSd : Df M S) (hS : Cv M I S) {n : ℕ} (φ : Fml n) :
    ∃ H : T → Prop, Df M H ∧ (∀ x, S x → H x) ∧ Cv M I H ∧ Rf (fun a b : T => a < b) E H φ := by
  have hsk := df_sk hE φ
  let G : Fn M T Prop → Fn M T Prop := fun S => ⟨fun x => S x ∨ Sk E φ S x,
    Df.or (by fun_prop) (hsk.comp (f := fun x : T => (S, x)) (by fun_prop))⟩
  have hG' : Df M (fun z : Fn M T Prop × T => z.1 z.2 ∨ Sk E φ z.1 z.2) := Df.or (by fun_prop) hsk
  have hG : Df M G := Df.lam hG' _
  obtain ⟨g, hg, h0, hs⟩ := Om.rec_ex' (M := M) (⟨S, hSd⟩ : Fn M T Prop) (F := fun _ S => G S) (by fun_prop)
  have hs1 : ∀ k x, g (Om.succ k) x ↔ g k x ∨ Sk E φ (g k) x := fun k x => by rw [hs k]
  have mono : ∀ k l, k ≤ l → ∀ x, g k x → g l x := by
    intro k l
    refine Om.ind (p := fun l => k ≤ l → ∀ x, g k x → g l x) (by fun_prop) ?_ (fun l ih hkl x hx => ?_) l
    · intro h x hx
      rwa [← le_antisymm h (Om.zero_le k)]
    · rcases le_iff_lt_or_eq.1 hkl with h | rfl
      · exact (hs1 l x).2 (Or.inl (ih (Om.lt_succ.1 h) x hx))
      · exact hx
  have cv : ∀ k, ∃ e : Fn M I T, ∀ x, g k x → ∃ i, e i = x := by
    refine Om.ind (p := fun k => ∃ e : Fn M I T, ∀ x, g k x → ∃ i, e i = x) (by fun_prop) ?_ ?_
    · obtain ⟨e, he, h⟩ := hS
      exact ⟨⟨e, he⟩, fun x hx => h x (by rw [h0] at hx; exact hx)⟩
    · rintro k ⟨e, he⟩
      have h1 : Cv M I (g k) := ⟨e, e.df, he⟩
      obtain ⟨e', he', h2⟩ := h1.or hI (cv_sk hE hI h1 φ)
      exact ⟨⟨e', he'⟩, fun x hx => h2 x ((hs1 k x).1 hx)⟩
  obtain ⟨e, he, he'⟩ := choice (M := M) (α := Om M) (β := Fn M I T) (R := fun k e => ∀ x, g k x → ∃ i, e i = x)
    (by fun_prop) cv
  have hne := hI.ne
  have : Nonempty (Om M) := ⟨Om.zero⟩
  refine ⟨fun x => ∃ k, g k x, by fun_prop, fun x hx => ⟨Om.zero, by rw [h0]; exact hx⟩, ?_, ?_⟩
  · refine Cv.of (γ := Om M × I) (hI.le_prod hinf (Emb.refl I)) (g := fun z => e z.1 z.2) (by fun_prop) ?_
    rintro x ⟨k, hx⟩
    obtain ⟨i, hi⟩ := he' k x hx
    exact ⟨(k, i), hi⟩
  · have tin : ∀ {n : ℕ} {v : Tp T n}, v.In (fun x => ∃ k, g k x) → ∃ k, v.In (g k) := by
      intro n
      induction n with
      | zero => exact fun _ => ⟨Om.zero, trivial⟩
      | succ n ih =>
        intro v hv
        obtain ⟨k, hk⟩ := ih hv.1
        obtain ⟨l, hl⟩ := hv.2
        exact ⟨max k l, hk.mono (mono k _ (le_max_left _ _)), mono l _ (le_max_right _ _) _ hl⟩
    have key : ∀ {n : ℕ} (ψ : Fml n), (∀ k x, Sk E ψ (g k) x → ∃ k, g k x) →
        Rf (fun a b : T => a < b) E (fun x => ∃ k, g k x) ψ := by
      intro n ψ
      induction ψ with
      | lt | mem | eq => intro _; trivial
      | neg ψ ih => exact ih
      | and ψ χ h1 h2 => exact fun h => ⟨h1 fun k x hx => h k x (Or.inl hx), h2 fun k x hx => h k x (Or.inr hx)⟩
      | @ex n ψ ih =>
        intro h
        refine ⟨ih fun k x hx => h k x (Or.inl hx), fun v hv hx => ?_⟩
        obtain ⟨k, hk⟩ := tin hv
        have h1 : Df M (fun z : Tp T n × T => Sat (fun _ => True) (fun a b : T => a < b) E (n := n + 1) (z.1, z.2) ψ) :=
          df_sat hE ψ
        have h4 : Df M (fun x : T => Sat (fun _ => True) (fun a b : T => a < b) E (n := n + 1) (v, x) ψ) :=
          h1.comp (f := fun x : T => (v, x)) (by fun_prop)
        obtain ⟨x, hx, hx'⟩ := IWO.min (M := M) h4 hx
        exact ⟨x, h k x (Or.inr ⟨v, hk, hx, hx'⟩), hx⟩
    exact key φ fun k x hx => ⟨Om.succ k, (hs1 k x).2 (Or.inr hx)⟩

end
end Puente
