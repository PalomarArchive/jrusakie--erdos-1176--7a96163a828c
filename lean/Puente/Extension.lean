module

public import Puente.Nombres

@[expose] public section


/-!
# The generic extension of an arbitrary countable model satisfies ZFC

Audit development (Claude Opus 5.6). `M` is a model of ZFC, possibly ill founded, and `G` is an
external filter that meets the dense sets of `M`.
-/

namespace Puente
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula OAI.PartitionConsistency.SetLanguage
open OAI.PartitionConsistency.ForcingQuotient

/-- Kuratowski pairs are injective in any structure. -/
theorem IsPr.inj {N : Type} {E : N → N → Prop} {p x y x' y' : N} (h : IsPr E p x y) (h' : IsPr E p x' y') :
    x = x' ∧ y = y' := by
  obtain ⟨a, b, ha, hb, hp⟩ := h
  obtain ⟨a', b', ha', hb', hp'⟩ := h'
  have hx : x = x' := by
    rcases (hp' a).1 ((hp a).2 (Or.inl rfl)) with rfl | rfl
    · exact (ha' x).1 ((ha x).2 rfl)
    · exact ((ha x').1 ((hb' x').2 (Or.inl rfl))).symm
  subst hx
  refine ⟨rfl, ?_⟩
  have k1 : y = x ∨ y = y' := by
    rcases (hp' b).1 ((hp b).2 (Or.inr rfl)) with rfl | rfl
    · exact Or.inl ((ha' y).1 ((hb y).2 (Or.inr rfl)))
    · exact (hb' y).1 ((hb y).2 (Or.inr rfl))
  have k2 : y' = x ∨ y' = y := by
    rcases (hp b').1 ((hp' b').2 (Or.inr rfl)) with rfl | rfl
    · exact Or.inl ((ha y').1 ((hb' y').2 (Or.inr rfl)))
    · exact (hb y').1 ((hb' y').2 (Or.inr rfl))
  rcases k1 with k1 | k1
  · rcases k2 with k2 | k2
    · rw [k1, k2]
    · exact k2.symm
  · exact k1

theorem append_one {N : Type} {m : ℕ} (w : Fin m → N) (x : N) :
    (Fin.snoc w x : Fin (m + 1) → N) = Fin.append w (fun _ : Fin 1 => x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]; exact (Fin.append_right w (fun _ : Fin 1 => x) 0).symm
  · rw [Fin.snoc_castSucc]; exact (Fin.append_left w (fun _ : Fin 1 => x) j).symm

theorem append_two {N : Type} {m : ℕ} (w : Fin m → N) (x y : N) :
    (Fin.snoc (Fin.snoc w x : Fin (m + 1) → N) y : Fin (m + 2) → N) = Fin.append w ![x, y] := by
  rw [append_one w x, snoc_append]
  congr 1
  funext i; fin_cases i <;> simp [Fin.snoc]

theorem sep_of {N : Type} {E : N → N → Prop}
    (h : ∀ {n : ℕ} (p : Formula (n + 1)), Realize E Fin.elim0 (separation p)) {R : N → Prop}
    (hR : DefT E (fun v : Fin 1 → N => R (v 0))) (A : N) : ∃ B, ∀ x, E x B ↔ E x A ∧ R x := by
  obtain ⟨m, p, w, hp⟩ := hR
  obtain ⟨B, hB⟩ := (realize_separation E p).1 (h p) w A
  refine ⟨B, fun x => (hB x).trans (and_congr_right fun _ => ?_)⟩
  rw [append_one]; exact (hp _).symm

theorem defT_two {N : Type} {E : N → N → Prop} {m : ℕ} (p : Formula (m + 2)) (w : Fin m → N) :
    DefT E (fun v : Fin 2 → N => Realize E (Fin.snoc (Fin.snoc w (v 0) : Fin (m + 1) → N) (v 1) : Fin (m + 2) → N) p) :=
  ⟨m, p, w, fun v => by
    change Realize E (Fin.snoc (Fin.snoc w (v 0) : Fin (m + 1) → N) (v 1) : Fin (m + 2) → N) p ↔ _
    rw [append_two]
    have : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
    rw [this]⟩

section
variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
  {γ : Type} [Cod M γ]

/-! ### Names by comprehension -/

/-- The name with the given members. -/
noncomputable def nm (R : M → P → Prop) : M := compr (fun z : M × P => R z.1 z.2)

omit [Preorder P] hP in
theorem nm_ex {R : M → P → Prop} (hR : Df M (fun z : M × P => R z.1 z.2)) (A : M) (hA : ∀ π r, R π r → π ε A) :
    ∃ B : M, ∀ x, x ε B ↔ ∃ a : M × P, x = cd a ∧ R a.1 a.2 :=
  compr_ex hR (all M (El A × P)) fun z hz => mem_all ((⟨z.1, hA _ _ hz⟩, z.2) : El A × P)

omit [Preorder P] hP in
theorem ch_nm {R : M → P → Prop} (hR : Df M (fun z : M × P => R z.1 z.2)) (A : M) (hA : ∀ π r, R π r → π ε A)
    {π : M} {r : P} : Ch (nm R) π r ↔ R π r := by
  unfold Ch nm; rw [mem_compr' (nm_ex hR A hA)]
  constructor
  · rintro ⟨⟨π', r'⟩, h, h'⟩
    cases cd_inj.1 h; exact h'
  · exact fun h => ⟨_, rfl, h⟩

omit [Preorder P] hP in
theorem Df.nm {R : γ → M → P → Prop} (hR : Df M (fun z : γ × M × P => R z.1 z.2.1 z.2.2)) (A : γ → M)
    (hA : ∀ c π r, R c π r → π ε A c) : Df M (fun c => (Puente.nm (R c) : M)) :=
  Df.compr' (p := fun c (z : M × P) => R c z.1 z.2) hR fun c => nm_ex
    (hR.comp (f := fun z : M × P => (c, z.1, z.2)) (by fun_prop)) (A c) (hA c)

omit [Preorder P] hP in
/-- The first coordinates of the members of a name form a set. -/
theorem dom_ex (P : Type) [Cod M P] [Small M P] (σ : M) : ∃ D : M, ∀ π, π ε D ↔ ∃ r : P, Ch σ π r := by
  obtain ⟨T, hT, hT'⟩ := exists_trans σ
  obtain ⟨D, hD⟩ := sep' (M := M) (p := fun π => ∃ r : P, Ch σ π r) (by fun_prop) T
  exact ⟨D, fun π => (hD π).trans ⟨And.right, fun h => ⟨ch_trans hT' hT h.choose_spec, h⟩⟩⟩

omit [Preorder P] hP in
/-- Induction along the members of names. -/
theorem ch_ind {p : M → Prop} (hp : Df M p) (h : ∀ π, (∀ π' (r : P), Ch π π' r → p π') → p π) (π : M) : p π := by
  refine (mem_ind (p := fun x => p x ∧ ∀ y, y ε x → p y ∧ ∀ z, z ε y → p z) (by fun_prop) (fun x ih => ?_) π).1
  refine ⟨h x fun π' r hr => ?_, fun y hy => ⟨(ih y hy).1, fun z hz => ((ih y hy).2 z hz).1⟩⟩
  exact ((ih _ hr).2 (upair π' π') (mem_upair.2 (Or.inl rfl))).2 π' (mem_upair.2 (Or.inl rfl))

/-! ### Generic filters -/

/-- Membership in the filter. -/
def Gm (G : GenericFilter P) (p : P) : Prop := p ∈ G

theorem Gm.up {G : GenericFilter P} {p q : P} (h : Gm G q) (hq : q ≤ p) : Gm G p := G.lower hq h
theorem Gm.dir {G : GenericFilter P} {p q : P} (h : Gm G p) (h' : Gm G q) : ∃ r, Gm G r ∧ r ≤ p ∧ r ≤ q := by
  obtain ⟨r, hr, h1, h2⟩ := G.directed _ h _ h'
  exact ⟨r, hr, h1, h2⟩
theorem Gm.ne (G : GenericFilter P) : ∃ p, Gm G p := G.nonempty

variable (M) in
/-- `G` decides formulas and meets the dense sets of the model. -/
structure Gen (G : GenericFilter P) : Prop where
  gen : (atom M P).IsGeneric G
  meet : ∀ D : P → Prop, Df M D → (∀ p, ∃ q, q ≤ p ∧ D q) → ∃ p, Gm G p ∧ D p

variable (M) in
theorem exists_gen [Countable M] (p : P) : ∃ G : GenericFilter P, Gm G p ∧ Gen M G := by
  have : Countable (Fn M P Prop) := (Cod.inj (M := M) (α := Fn M P Prop)).countable
  obtain ⟨G, hp, h1, h2⟩ := (atom M P).exists_generic (I := {D : Fn M P Prop // ∀ p, ∃ q, q ≤ p ∧ D q})
    (fun D => {q | D.1 q}) (fun D => D.2) p
  exact ⟨G, hp, h2, fun D hD h => h1 ⟨⟨D, hD⟩, h⟩⟩

theorem Gen.below {G : GenericFilter P} (hG : Gen M G) {p : P} (hp : Gm G p) {D : P → Prop} (hD : Df M D)
    (h : ∀ q, q ≤ p → ∃ r, r ≤ q ∧ D r) : ∃ r, Gm G r ∧ r ≤ p ∧ D r := by
  obtain ⟨q, hq, h'⟩ := hG.meet (fun q => (D q ∧ q ≤ p) ∨ ∀ r, r ≤ q → ¬ r ≤ p) (by fun_prop) fun q => by
    by_cases hc : ∃ r, r ≤ q ∧ r ≤ p
    · obtain ⟨r, h1, h2⟩ := hc
      obtain ⟨s, h3, h4⟩ := h r h2
      exact ⟨s, h3.trans h1, Or.inl ⟨h4, h3.trans h2⟩⟩
    · push Not at hc; exact ⟨q, le_rfl, Or.inr hc⟩
  rcases h' with h' | h'
  · exact ⟨q, hq, h'.2, h'.1⟩
  · obtain ⟨r, _, h1, h2⟩ := hq.dir hp
    exact (h' r h1 h2).elim

variable (M) in
/-- The generic extension. -/
abbrev Ext (G : GenericFilter P) : Type := (atom M P).Extension G

/-- The value of a name. -/
def vl (G : GenericFilter P) (σ : M) : Ext M G := (atom M P).nameClass G σ
/-- Membership in the extension. -/
abbrev EN (G : GenericFilter P) : Ext M G → Ext M G → Prop := (atom M P).Membership G

variable {G : GenericFilter P}

theorem vl_surj (x : Ext M G) : ∃ σ, x = vl G σ := (Quotient.exists_rep x).imp fun _ => Eq.symm

theorem vl_eq {σ τ : M} : vl G σ = vl G τ ↔ ∃ p, Gm G p ∧ EqF p σ τ := (atom M P).nameClass_eq_iff G σ τ

theorem vl_mem' {σ τ : M} : EN G (vl G σ) (vl G τ) ↔ ∃ p, Gm G p ∧ MemF p σ τ := Iff.rfl

theorem vl_mem (hG : Gen M G) {σ τ : M} :
    EN G (vl G σ) (vl G τ) ↔ ∃ ρ, ∃ r : P, Ch τ ρ r ∧ Gm G r ∧ vl G σ = vl G ρ := by
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨q, hq, _, ρ, s, h1, h2, h3⟩ := hG.below hp
      (D := fun q => ∃ ρ, ∃ s : P, Ch τ ρ s ∧ q ≤ s ∧ EqF q σ ρ) (by fun_prop) h
    exact ⟨ρ, s, h1, hq.up h2, vl_eq.2 ⟨q, hq, h3⟩⟩
  · rintro ⟨ρ, r, h, hr, e⟩
    rw [e]; exact ⟨r, hr, MemF.of_ch h le_rfl⟩

theorem vl_mem_iff (hG : Gen M G) {τ : M} {x : Ext M G} :
    EN G x (vl G τ) ↔ ∃ ρ, ∃ r : P, Ch τ ρ r ∧ Gm G r ∧ x = vl G ρ := by
  obtain ⟨σ, rfl⟩ := vl_surj x; exact vl_mem hG

theorem tr {n : ℕ} (hG : Gen M G) (φ : Formula n) (v : Fin n → M) :
    Realize (EN G) (vl G ∘ v) φ ↔ ∃ p, Gm G p ∧ Fo v p φ := (atom M P).formula_truth G hG.gen φ v

theorem vl_lift {n : ℕ} (v : Fin n → Ext M G) : ∃ w : Fin n → M, v = vl G ∘ w := by
  choose w hw using fun i => vl_surj (v i)
  exact ⟨w, funext hw⟩

theorem vl_snoc {n : ℕ} (w : Fin n → M) (x : M) :
    (Fin.snoc (vl G ∘ w) (vl G x) : Fin (n + 1) → Ext M G) = vl G ∘ (Fin.snoc w x : Fin (n + 1) → M) := by
  rw [Fin.comp_snoc]

/-! ### The axioms -/

theorem ext_N (hG : Gen M G) {x y : Ext M G} (h : ∀ z, EN G z x ↔ EN G z y) : x = y := by
  obtain ⟨σ, rfl⟩ := vl_surj x
  obtain ⟨τ, rfl⟩ := vl_surj y
  let W : M → M → P → Prop := fun σ τ q => ∃ π, ∃ r : P, Ch σ π r ∧ q ≤ r ∧ ∀ q', q' ≤ q → ¬ MemF q' π τ
  have nd : ∀ {q : P} {π τ : M}, ¬ MemF q π τ → ∃ r, r ≤ q ∧ ∀ q', q' ≤ r → ¬ MemF q' π τ := by
    intro q π τ h; by_contra h'; push Not at h'; exact h (MemF.dense h')
  have hW : ∀ {σ τ : M} {q : P}, Gm G q → W σ τ q → (∀ z, EN G z (vl G σ) → EN G z (vl G τ)) → False := by
    rintro σ τ q hq ⟨π, r, h1, h2, h3⟩ h
    obtain ⟨p, hp, h4⟩ := h _ ((vl_mem hG).2 ⟨π, r, h1, hq.up h2, rfl⟩)
    obtain ⟨s, _, h5, h6⟩ := hq.dir hp
    exact h3 s h5 (h4.mono h6)
  obtain ⟨p, hp, h'⟩ := hG.meet (fun q => EqF q σ τ ∨ W σ τ q ∨ W τ σ q) (by fun_prop) fun p => by
    by_cases he : EqF p σ τ
    · exact ⟨p, le_rfl, Or.inl he⟩
    · by_cases h1 : ∀ π (r : P), Ch σ π r → ∀ q, q ≤ p → q ≤ r → MemF q π τ
      · by_cases h2 : ∀ π (r : P), Ch τ π r → ∀ q, q ≤ p → q ≤ r → MemF q π σ
        · exact (he (eqF_ext h1 h2)).elim
        · push Not at h2
          obtain ⟨π, r, h3, q, h4, h5, h6⟩ := h2
          obtain ⟨s, h7, h8⟩ := nd h6
          exact ⟨s, h7.trans h4, Or.inr (Or.inr ⟨π, r, h3, h7.trans h5, h8⟩)⟩
      · push Not at h1
        obtain ⟨π, r, h3, q, h4, h5, h6⟩ := h1
        obtain ⟨s, h7, h8⟩ := nd h6
        exact ⟨s, h7.trans h4, Or.inr (Or.inl ⟨π, r, h3, h7.trans h5, h8⟩)⟩
  rcases h' with h' | h' | h'
  · exact vl_eq.2 ⟨p, hp, h'⟩
  · exact (hW hp h' fun z => (h z).1).elim
  · exact (hW hp h' fun z => (h z).2).elim

theorem sep_N (hG : Gen M G) {n : ℕ} (p : Formula (n + 1)) : Realize (EN (M := M) G) Fin.elim0 (separation p) := by
  rw [realize_separation]
  intro v A
  obtain ⟨w, rfl⟩ := vl_lift v
  obtain ⟨σ, rfl⟩ := vl_surj A
  obtain ⟨D, hD⟩ := dom_ex P σ
  let R : M → P → Prop := fun π q => (∃ r : P, Ch σ π r ∧ q ≤ r) ∧ Fo (Fin.snoc w π) q p
  have hF : Df M (fun z : M × P => Fo (P := P) (Fin.snoc w z.1 : Fin (n + 1) → M) z.2 p) := by
    refine (force_df (P := P) p.toBasic (γ := M × P) (v := Fin.snoc (fun i _ => w i) (fun z => z.1))
      (f := fun z => z.2) (fun i => ?_) (by fun_prop)).congr fun z => ?_
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; fun_prop
      · simp only [Fin.snoc_castSucc]; fun_prop
    · unfold Fo; congr 1; funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  have hR : Df M (fun z : M × P => R z.1 z.2) := by fun_prop
  have hc : ∀ {π : M} {r : P}, Ch (nm R) π r ↔ R π r :=
    ch_nm hR D fun π r h => (hD π).2 (h.1.imp fun _ => And.left)
  refine ⟨vl G (nm R), fun x => ?_⟩
  rw [vl_mem_iff hG]
  constructor
  · rintro ⟨π, q, h, hq, rfl⟩
    obtain ⟨⟨r, h1, h2⟩, h3⟩ := hc.1 h
    refine ⟨(vl_mem hG).2 ⟨π, r, h1, hq.up h2, rfl⟩, ?_⟩
    rw [vl_snoc]; exact (tr hG p _).2 ⟨q, hq, h3⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨π, r, h3, hr, rfl⟩ := (vl_mem_iff hG).1 h1
    rw [vl_snoc] at h2
    obtain ⟨q, hq, h4⟩ := (tr hG p _).1 h2
    obtain ⟨s, hs, h5, h6⟩ := hr.dir hq
    exact ⟨π, s, hc.2 ⟨⟨r, h3, h5⟩, (atom M P).force_mono _ _ h6 h4⟩, hs, rfl⟩

theorem sep_N' (hG : Gen M G) {R : Ext M G → Prop} (hR : DefT (EN G) (fun v : Fin 1 → Ext M G => R (v 0)))
    (A : Ext M G) : ∃ B, ∀ x, EN G x B ↔ EN G x A ∧ R x := sep_of (fun p => sep_N hG p) hR A

/-- The name of all the values of the names in the set `A`. -/
noncomputable def full (P : Type) [Cod M P] (A : M) : M := nm (fun π (_ : P) => π ε A)

omit [Preorder P] hP in
theorem ch_full {A π : M} {r : P} : Ch (full P A) π r ↔ π ε A :=
  ch_nm (R := fun π (_ : P) => π ε A) (by fun_prop) A fun _ _ h => h

theorem mem_full (hG : Gen M G) {A : M} {x : Ext M G} : EN G x (vl G (full P A)) ↔ ∃ π, π ε A ∧ x = vl G π := by
  rw [vl_mem_iff hG]
  constructor
  · rintro ⟨π, r, h, _, e⟩; exact ⟨π, ch_full.1 h, e⟩
  · rintro ⟨π, h, e⟩
    obtain ⟨p, hp⟩ := Gm.ne G
    exact ⟨π, p, ch_full.2 h, hp, e⟩

theorem repl_N (hG : Gen M G) {n : ℕ} (p : Formula (n + 2)) : Realize (EN (M := M) G) Fin.elim0 (replacement p) := by
  rw [realize_replacement]
  intro v A hA
  obtain ⟨w, rfl⟩ := vl_lift v
  obtain ⟨σ, rfl⟩ := vl_surj A
  obtain ⟨D, hD⟩ := dom_ex P σ
  let R : El D × P → M → Prop := fun z ρ => Fo (Fin.snoc (Fin.snoc w z.1.1 : Fin (n + 1) → M) ρ) z.2 p
  have hR : Df M (fun z : (El D × P) × M => R z.1 z.2) := by
    refine (force_df (P := P) p.toBasic (γ := (El D × P) × M)
      (v := Fin.snoc (Fin.snoc (fun i _ => w i) (fun z => z.1.1.1) : Fin (n + 1) → _ → M) (fun z => z.2))
      (f := fun z => z.1.2) (fun i => ?_) (by fun_prop)).congr fun z => ?_
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; fun_prop
      · simp only [Fin.snoc_castSucc]
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [Fin.snoc_last]; fun_prop
        · simp only [Fin.snoc_castSucc]; fun_prop
    · change Fo _ _ _ = _
      unfold Fo; congr 1; funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp only [Fin.snoc_castSucc]
        refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  obtain ⟨B, hB⟩ := collection hR
  obtain ⟨C, hC⟩ := sep_N' hG (R := fun y => ∃ x, EN G x (vl G σ) ∧
    Realize (EN G) (Fin.snoc (Fin.snoc (vl G ∘ w) x : Fin (n + 1) → Ext M G) y) p) (by
      refine DefT.ex (R := fun v x => EN G x (vl G σ) ∧
        Realize (EN G) (Fin.snoc (Fin.snoc (vl G ∘ w) x : Fin (n + 1) → Ext M G) (v 0)) p) ?_
      exact DefT.and (DefT.memc _ _) ((defT_two p (vl G ∘ w)).comp ![1, 0])) (vl G (full P B))
  refine ⟨C, fun y => (hC y).trans ⟨And.right, fun h => ⟨?_, h⟩⟩⟩
  obtain ⟨x, hx, hxy⟩ := h
  obtain ⟨y₀, _, hu⟩ := hA x hx
  obtain ⟨π, r, h1, hr, rfl⟩ := (vl_mem_iff hG).1 hx
  obtain ⟨ρ, rfl⟩ := vl_surj y
  have hxy' := hxy
  rw [vl_snoc, vl_snoc] at hxy'
  obtain ⟨q, hq, h2⟩ := (tr hG p _).1 hxy'
  have hπ : π ε D := (hD π).2 ⟨r, h1⟩
  obtain ⟨ρ', h3, h4⟩ := hB (⟨π, hπ⟩, q) ⟨ρ, h2⟩
  have h5 : Realize (EN G) (Fin.snoc (Fin.snoc (vl G ∘ w) (vl G π) : Fin (n + 1) → Ext M G) (vl G ρ')) p := by
    rw [vl_snoc, vl_snoc]; exact (tr hG p _).2 ⟨q, hq, h3⟩
  rw [hu _ hxy, ← hu _ h5]
  exact (mem_full hG).2 ⟨ρ', h4, rfl⟩

/-! ### Names of pairs -/

/-- A name of the unordered pair. -/
noncomputable def upN (P : Type) [Cod M P] (σ τ : M) : M := full P (upair σ τ)
/-- A name of the ordered pair. -/
noncomputable def opN (P : Type) [Cod M P] (σ τ : M) : M := upN P (upN P σ σ) (upN P σ τ)

omit [Preorder P] hP in
@[fun_prop] theorem Df.full {f : γ → M} (hf : Df M f) : Df M (fun c => Puente.full P (f c)) :=
  Df.nm (R := fun c π (_ : P) => π ε f c) (by fun_prop) f fun _ _ _ h => h
omit [Preorder P] hP in
@[fun_prop] theorem Df.opN {f g : γ → M} (hf : Df M f) (hg : Df M g) :
    Df M (fun c => Puente.opN P (f c) (g c)) := by unfold Puente.opN Puente.upN; fun_prop

theorem mem_upN (hG : Gen M G) {σ τ : M} {x : Ext M G} :
    EN G x (vl G (upN P σ τ)) ↔ x = vl G σ ∨ x = vl G τ := by
  unfold upN; rw [mem_full hG]
  simp only [mem_upair, or_and_right, exists_or, exists_eq_left]

theorem isPr_opN (hG : Gen M G) (σ τ : M) : IsPr (EN G) (vl G (opN P σ τ)) (vl G σ) (vl G τ) :=
  ⟨vl G (upN P σ σ), vl G (upN P σ τ), fun z => by rw [mem_upN hG, or_self], fun z => mem_upN hG,
    fun z => mem_upN hG⟩

theorem isPr_N (hG : Gen M G) {σ τ : M} {x : Ext M G} (h : IsPr (EN G) x (vl G σ) (vl G τ)) :
    x = vl G (opN P σ τ) := by
  obtain ⟨a, b, ha, hb, hx⟩ := h
  have ha' : a = vl G (upN P σ σ) := ext_N hG fun z => by rw [ha, mem_upN hG, or_self]
  have hb' : b = vl G (upN P σ τ) := ext_N hG fun z => by rw [hb, mem_upN hG]
  subst ha'; subst hb'
  exact ext_N hG fun z => by rw [hx]; exact (mem_upN hG).symm

theorem power_N (hG : Gen M G) (x : Ext M G) : ∃ u, ∀ z, EN G z u ↔ ∀ y, EN G y z → EN G y x := by
  obtain ⟨σ, rfl⟩ := vl_surj x
  obtain ⟨D, hD⟩ := dom_ex P σ
  obtain ⟨C, hC⟩ := sep_N' hG (R := fun z => ∀ y, EN G y z → EN G y (vl G σ)) (by crudo)
    (vl G (full P (pow (all M (El D × P)))))
  refine ⟨C, fun z => (hC z).trans ⟨And.right, fun h => ⟨?_, h⟩⟩⟩
  obtain ⟨τ, rfl⟩ := vl_surj z
  let R : M → P → Prop := fun π q => π ε D ∧ MemF q π τ
  have hR : Df M (fun z : M × P => R z.1 z.2) := by fun_prop
  have hc : ∀ {π : M} {r : P}, Ch (nm R) π r ↔ R π r := ch_nm hR D fun π r h => h.1
  refine (mem_full hG).2 ⟨nm R, mem_pow.2 fun y hy => ?_, ext_N hG fun u => ?_⟩
  · obtain ⟨⟨π, q⟩, rfl, h1⟩ := (mem_compr' (nm_ex hR D fun π r h => h.1)).1 hy
    exact mem_all ((⟨π, h1.1⟩, q) : El D × P)
  · constructor
    · intro hu
      obtain ⟨π, r, h1, hr, rfl⟩ := (vl_mem_iff hG).1 (h u hu)
      obtain ⟨q, hq, h2⟩ := hu
      exact (vl_mem hG).2 ⟨π, q, hc.2 ⟨(hD π).2 ⟨r, h1⟩, h2⟩, hq, rfl⟩
    · intro hu
      obtain ⟨π, q, h1, hq, rfl⟩ := (vl_mem_iff hG).1 hu
      exact ⟨q, hq, (hc.1 h1).2⟩

theorem union_N (hG : Gen M G) (x : Ext M G) : ∃ u, ∀ z, EN G z u ↔ ∃ y, EN G y x ∧ EN G z y := by
  obtain ⟨σ, rfl⟩ := vl_surj x
  obtain ⟨T, hT, hT'⟩ := exists_trans σ
  let R : M → P → Prop := fun ρ q => ∃ π, ∃ r s : P, Ch σ π r ∧ Ch π ρ s ∧ q ≤ r ∧ q ≤ s
  have hR : Df M (fun z : M × P => R z.1 z.2) := by fun_prop
  have hc : ∀ {π : M} {r : P}, Ch (nm R) π r ↔ R π r := ch_nm hR T fun ρ q ⟨π, r, s, h1, h2, _⟩ =>
    ch_trans hT' (ch_trans hT' hT h1) h2
  refine ⟨vl G (nm R), fun z => ?_⟩
  rw [vl_mem_iff hG]
  constructor
  · rintro ⟨ρ, q, h, hq, rfl⟩
    obtain ⟨π, r, s, h1, h2, h3, h4⟩ := hc.1 h
    exact ⟨vl G π, (vl_mem hG).2 ⟨π, r, h1, hq.up h3, rfl⟩, (vl_mem hG).2 ⟨ρ, s, h2, hq.up h4, rfl⟩⟩
  · rintro ⟨y, h1, h2⟩
    obtain ⟨π, r, h3, hr, rfl⟩ := (vl_mem_iff hG).1 h1
    obtain ⟨ρ, s, h4, hs, rfl⟩ := (vl_mem_iff hG).1 h2
    obtain ⟨q, hq, h5, h6⟩ := hr.dir hs
    exact ⟨ρ, q, hc.2 ⟨π, r, s, h3, h4, h5, h6⟩, hq, rfl⟩

theorem foundation_N (hG : Gen M G) {x : Ext M G} (h : ∃ y, EN G y x) :
    ∃ y, EN G y x ∧ ∀ z, EN G z y → ¬ EN G z x := by
  obtain ⟨σ, rfl⟩ := vl_surj x
  obtain ⟨y, hy⟩ := h
  obtain ⟨π₀, rfl⟩ := vl_surj y
  obtain ⟨p₀, hp₀, h₀⟩ := hy
  let D : P → Prop := fun q => ∃ π, MemF q π σ ∧ ∀ π', ∀ s : P, Ch π π' s → ∀ q', q' ≤ q → q' ≤ s → ¬ MemF q' π' σ
  obtain ⟨q, hq, _, π, h1, h2⟩ := hG.below hp₀ (D := D) (by fun_prop) fun p hp => by
    by_contra hn
    push Not at hn
    have key : ∀ π, ¬ ∃ q, q ≤ p ∧ MemF q π σ := by
      refine ch_ind (P := P) (p := fun π => ¬ ∃ q : P, q ≤ p ∧ MemF q π σ) (by fun_prop) ?_
      rintro π ih ⟨q, hq, hπ⟩
      refine hn q hq ⟨π, hπ, fun π' s hs q' h1 h2 h3 => ih π' s hs ⟨q', h1.trans hq, h3⟩⟩
    exact key π₀ ⟨p, le_rfl, h₀.mono hp⟩
  refine ⟨vl G π, ⟨q, hq, h1⟩, fun z hz hz' => ?_⟩
  obtain ⟨π', s, h3, hs, rfl⟩ := (vl_mem_iff hG).1 hz
  obtain ⟨r, hr, h4⟩ := hz'
  obtain ⟨t, ht, h5, h6⟩ := hq.dir hs
  obtain ⟨u, _, h7, h8⟩ := ht.dir hr
  exact h2 π' s h3 u (h7.trans h5) (h7.trans h6) (h4.mono h8)

/-- A name of the successor. -/
noncomputable def sucN (P : Type) [Cod M P] (σ : M) : M := nm (fun π (r : P) => Ch σ π r ∨ π = σ)

omit [Preorder P] hP in
theorem sucN_bd (σ : M) : ∃ A : M, ∀ π (r : P), (Ch σ π r ∨ π = σ) → π ε A := by
  obtain ⟨T, hT, hT'⟩ := exists_trans σ
  exact ⟨T, fun π r h => h.elim (ch_trans hT' hT) fun e => e ▸ hT⟩

theorem mem_sucN (hG : Gen M G) {σ : M} {x : Ext M G} :
    EN G x (vl G (sucN P σ)) ↔ EN G x (vl G σ) ∨ x = vl G σ := by
  obtain ⟨A, hA⟩ := sucN_bd (P := P) σ
  have hc : ∀ {π : M} {r : P}, Ch (sucN P σ) π r ↔ Ch σ π r ∨ π = σ :=
    ch_nm (R := fun π (r : P) => Ch σ π r ∨ π = σ) (by fun_prop) A hA
  rw [vl_mem_iff hG, vl_mem_iff hG]
  constructor
  · rintro ⟨π, r, h, hr, rfl⟩
    rcases hc.1 h with h | rfl
    · exact Or.inl ⟨π, r, h, hr, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨π, r, h, hr, rfl⟩ | rfl)
    · exact ⟨π, r, hc.2 (Or.inl h), hr, rfl⟩
    · obtain ⟨p, hp⟩ := Gm.ne G
      exact ⟨σ, p, hc.2 (Or.inr rfl), hp, rfl⟩

omit [Preorder P] hP in
theorem Df.sucN' : Df M (fun σ : M => Puente.sucN P σ) := by
  choose A hA using fun σ : M => sucN_bd (P := P) σ
  exact Df.nm (R := fun σ π (r : P) => Ch σ π r ∨ π = σ) (by fun_prop) A hA

omit [Preorder P] hP in
@[fun_prop] theorem Df.sucN {f : γ → M} (hf : Df M f) : Df M (fun c => Puente.sucN P (f c)) := Df.sucN'.comp hf

omit [Preorder P] hP in
variable (M P) in
/-- Names of the natural numbers of the model. -/
theorem numN_ex : ∃ g : Om M → M, Df M g ∧ g Om.zero = emp ∧ ∀ n, g (Om.succ n) = sucN P (g n) :=
  Om.rec_ex' (M := M) emp (F := fun _ y => sucN P y) (by fun_prop)

variable (M P) in
/-- The name of the natural number `n`. -/
noncomputable def numN : Om M → M := (numN_ex M P).choose
omit [Preorder P] hP in
theorem numN_df : Df M (numN M P) := (numN_ex M P).choose_spec.1
omit [Preorder P] hP in
theorem numN_zero : numN M P Om.zero = emp := (numN_ex M P).choose_spec.2.1
omit [Preorder P] hP in
theorem numN_succ (n : Om M) : numN M P (Om.succ n) = sucN P (numN M P n) := (numN_ex M P).choose_spec.2.2 n

theorem not_mem_empN (hG : Gen M G) (x : Ext M G) : ¬ EN G x (vl G emp) := fun h => by
  obtain ⟨π, r, h, _⟩ := (vl_mem_iff hG).1 h
  exact not_mem_emp _ h

theorem infinity_N (hG : Gen M G) : ∃ w : Ext M G, (∃ z, EN G z w ∧ ∀ x, ¬ EN G x z) ∧
    ∀ x, EN G x w → ∃ y, EN G y w ∧ ∀ z, EN G z y ↔ EN G z x ∨ z = x := by
  have h := numN_df (M := M) (P := P)
  refine ⟨vl G (full P (img (numN M P))), ⟨vl G emp, (mem_full hG).2 ⟨emp, (mem_img h).2 ⟨Om.zero, numN_zero.symm⟩, rfl⟩,
    not_mem_empN hG⟩, fun x hx => ?_⟩
  obtain ⟨_, h1, rfl⟩ := (mem_full hG).1 hx
  obtain ⟨n, rfl⟩ := (mem_img h).1 h1
  exact ⟨vl G (sucN P (numN M P n)), (mem_full hG).2 ⟨_, (mem_img h).2 ⟨Om.succ n, (numN_succ n).symm⟩, rfl⟩,
    fun z => mem_sucN hG⟩

theorem choice_N (hG : Gen M G) (A : Ext M G) (hA : ∀ x, EN G x A → ∃ y, EN G y x) :
    ∃ c, ((∀ p, EN G p c → ∃ x y, EN G x A ∧ IsPr (EN G) p x y) ∧
      ∀ x, EN G x A → ∃ y, (∃ p, EN G p c ∧ IsPr (EN G) p x y) ∧
        ∀ z, (∃ p, EN G p c ∧ IsPr (EN G) p x z) → z = y) ∧
      ∀ x, EN G x A → ∃ y, (∃ p, EN G p c ∧ IsPr (EN G) p x y) ∧ EN G y x := by
  obtain ⟨σ, rfl⟩ := vl_surj A
  obtain ⟨T, hT, hT'⟩ := exists_trans σ
  obtain ⟨lt, hlt⟩ := exists_WO (M := M) (α := El T)
  have hltd := hlt.df
  -- `q` decides that `ρ` is the first index of a member of `π`
  let F : P → M → El T → Prop := fun q π ρ => MemF q ρ.1 π ∧ ∀ ρ', lt ρ' ρ → ∀ q', q' ≤ q → ¬ MemF q' ρ'.1 π
  have hF : Df M (fun z : P × M × El T => F z.1 z.2.1 z.2.2) := by
    have : Df M (fun z : (P × M × El T) × El T => lt z.2 z.1.2.2) := hlt.df' (by fun_prop) (by fun_prop)
    fun_prop
  let R : M → P → Prop := fun x q => ∃ π, ∃ r : P, ∃ ρ : El T, x = opN P π ρ.1 ∧ Ch σ π r ∧ q ≤ r ∧ F q π ρ
  have hR : Df M (fun z : M × P => R z.1 z.2) := by
    have : Df M (fun z : (((M × P) × M) × P) × El T => F z.1.1.1.2 z.1.1.2 z.2) :=
      hF.comp (f := fun z : (((M × P) × M) × P) × El T => (z.1.1.1.2, z.1.1.2, z.2)) (by fun_prop)
    fun_prop
  have hc : ∀ {x : M} {q : P}, Ch (nm R) x q ↔ R x q := by
    refine ch_nm hR (img (fun z : El T × El T => opN P z.1.1 z.2.1)) ?_
    rintro _ q ⟨π, r, ρ, rfl, h1, _⟩
    exact (mem_img (by fun_prop)).2 ⟨(⟨π, ch_trans hT' hT h1⟩, ρ), rfl⟩
  have hmem : ∀ p, EN G p (vl G (nm R)) ↔ ∃ π, ∃ r q : P, ∃ ρ : El T, p = vl G (opN P π ρ.1) ∧ Ch σ π r ∧ Gm G r ∧
      Gm G q ∧ F q π ρ := fun p => by
    rw [vl_mem_iff hG]
    constructor
    · rintro ⟨_, q, h, hq, rfl⟩
      obtain ⟨π, r, ρ, rfl, h1, h2, h3⟩ := hc.1 h
      exact ⟨π, r, q, ρ, rfl, h1, hq.up h2, hq, h3⟩
    · rintro ⟨π, r, q, ρ, rfl, h1, hr, hq, h2, h3⟩
      obtain ⟨s, hs, h4, h5⟩ := hr.dir hq
      exact ⟨_, s, hc.2 ⟨π, r, ρ, rfl, h1, h4, h2.mono h5, fun ρ' h q' hq' => h3 ρ' h q' (hq'.trans h5)⟩, hs, rfl⟩
  have ex : ∀ π (r : P), Ch σ π r → Gm G r → ∃ q, Gm G q ∧ ∃ ρ, F q π ρ := fun π r hr hr' => by
    obtain ⟨y, hy⟩ := hA _ ((vl_mem hG).2 ⟨π, r, hr, hr', rfl⟩)
    obtain ⟨ρ₀, s, h1, hs, rfl⟩ := (vl_mem_iff hG).1 hy
    obtain ⟨p, hp, h2⟩ := hy
    have hρ₀ : ρ₀ ε T := ch_trans hT' (ch_trans hT' hT hr) h1
    obtain ⟨q, hq, _, h⟩ := hG.below hp (D := fun q => ∃ ρ, F q π ρ) (by
      have : Df M (fun z : P × El T => F z.1 π z.2) :=
        hF.comp (f := fun z : P × El T => (z.1, π, z.2)) (by fun_prop)
      fun_prop) fun p' hp' => by
        obtain ⟨ρ, ⟨q, hq, h3⟩, h4⟩ := hlt.min (p := fun ρ : El T => ∃ q, q ≤ p' ∧ MemF q ρ.1 π) (by fun_prop)
          ⟨⟨ρ₀, hρ₀⟩, p', le_rfl, h2.mono hp'⟩
        exact ⟨q, hq, ρ, h3, fun ρ' h q' hq' h5 => h4 ρ' ⟨q', hq'.trans hq, h5⟩ h⟩
    exact ⟨q, hq, h⟩
  have uni : ∀ {π π' : M} {q q' : P} {ρ ρ' : El T}, vl G π = vl G π' → Gm G q → Gm G q' → F q π ρ → F q' π' ρ' →
      ¬ lt ρ ρ' := by
    intro π π' q q' ρ ρ' e hq hq' h h' hl
    have h1 : EN G (vl G ρ.1) (vl G π) := ⟨q, hq, h.1⟩
    rw [e] at h1
    obtain ⟨p, hp, h2⟩ := h1
    obtain ⟨s, _, h3, h4⟩ := hq'.dir hp
    exact h'.2 ρ hl s h3 (h2.mono h4)
  have uni' : ∀ {π π' : M} {q q' : P} {ρ ρ' : El T}, vl G π = vl G π' → Gm G q → Gm G q' → F q π ρ → F q' π' ρ' →
      ρ = ρ' := fun {π π' q q' ρ ρ'} e hq hq' h h' => by
    rcases hlt.tri ρ ρ' with h1 | h1 | h1
    · exact (uni e hq hq' h h' h1).elim
    · exact h1
    · exact (uni e.symm hq' hq h' h h1).elim
  have main : ∀ x, EN G x (vl G σ) → ∃ y, (∃ p, EN G p (vl G (nm R)) ∧ IsPr (EN G) p x y) ∧ EN G y x ∧
      ∀ z, (∃ p, EN G p (vl G (nm R)) ∧ IsPr (EN G) p x z) → z = y := fun x hx => by
    obtain ⟨π, r, h1, hr, rfl⟩ := (vl_mem_iff hG).1 hx
    obtain ⟨q, hq, ρ, h2⟩ := ex π r h1 hr
    refine ⟨vl G ρ.1, ⟨_, (hmem _).2 ⟨π, r, q, ρ, rfl, h1, hr, hq, h2⟩, isPr_opN hG _ _⟩, ⟨q, hq, h2.1⟩, ?_⟩
    rintro z ⟨p, hp, hz⟩
    obtain ⟨π', r', q', ρ', rfl, h3, hr', hq', h4⟩ := (hmem p).1 hp
    obtain ⟨e1, e2⟩ := (isPr_opN hG π' ρ'.1).inj hz
    rw [← e2, uni' e1 hq' hq h4 h2]
  refine ⟨vl G (nm R), ⟨fun p hp => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨π, r, q, ρ, rfl, h1, hr, hq, h2⟩ := (hmem p).1 hp
    exact ⟨vl G π, vl G ρ.1, (vl_mem hG).2 ⟨π, r, h1, hr, rfl⟩, isPr_opN hG _ _⟩
  · obtain ⟨y, h1, _, h2⟩ := main x hx; exact ⟨y, h1, h2⟩
  · obtain ⟨y, h1, h2, _⟩ := main x hx; exact ⟨y, h1, h2⟩

/-- The generic extension is a model of ZFC. -/
theorem models_N (hG : Gen M G) : Models (EN (M := M) G) Erdos1176.Sent.ZFC := by
  rintro φ (hφ | rfl)
  · cases hφ with
    | extensionality =>
      simp only [extensionality, Realize]
      intro x y h
      refine ext_N hG fun z => iff_def.2 ?_
      simpa [Fin.snoc, Fin.castPred, Fin.castLT] using h z
    | emptySet =>
      simp only [emptySet, Realize, rd_empty]
      exact ⟨vl G emp, fun x => by simpa [Fin.snoc] using not_mem_empN hG x⟩
    | pairing =>
      simp only [pairing, Realize, rd_unorderedPair]
      intro x y
      obtain ⟨σ, rfl⟩ := vl_surj x
      obtain ⟨τ, rfl⟩ := vl_surj y
      exact ⟨vl G (upN P σ τ), fun z => by
        simpa [Fin.snoc, Fin.castPred, Fin.castLT] using mem_upN hG⟩
    | union =>
      simp only [union, Realize]
      intro x
      obtain ⟨u, hu⟩ := union_N hG x
      exact ⟨u, fun z => iff_def.1 (by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using hu z)⟩
    | powerSet =>
      simp only [powerSet, Realize, rd_subset]
      intro x
      obtain ⟨u, hu⟩ := power_N hG x
      exact ⟨u, fun z => iff_def.1 (by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using hu z)⟩
    | infinity =>
      simp only [infinity, Realize, rd_empty, rd_successor]
      obtain ⟨w, ⟨z, h1, h2⟩, h3⟩ := infinity_N hG
      exact ⟨w, ⟨z, by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using h1, fun x => by simpa [Fin.snoc] using h2 x⟩,
        fun x hx => by
          obtain ⟨y, h4, h5⟩ := h3 x (by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using hx)
          exact ⟨y, by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using h4, fun z => by
            simpa [Fin.snoc, Fin.castPred, Fin.castLT] using h5 z⟩⟩
    | foundation =>
      simp only [foundation, Realize, rd_nonempty]
      intro x hx
      obtain ⟨y, h1, h2⟩ := foundation_N hG (x := x) (by simpa [Fin.snoc] using hx)
      exact ⟨y, by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using h1, fun z hz => by
        simpa [Fin.snoc, Fin.castPred, Fin.castLT] using h2 z (by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using hz)⟩
    | separation p => exact sep_N hG p
    | replacement p => exact repl_N hG p
  · simp only [AC, Realize, rd_nonempty, rd_choiceOn, rd_functionOn]
    intro A hA
    obtain ⟨c, hc⟩ := choice_N hG A (by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using hA)
    exact ⟨c, by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using hc⟩

end
end Puente
