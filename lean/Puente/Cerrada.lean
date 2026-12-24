module

public import Puente.Pasos

@[expose] public section


/-!
# Countable closed families and monochromatic edges, internally

Audit development (Claude Opus 5.6). It follows `Erdos1176/Proof/Closed.lean` of the audited development. The
closed family is a countable set of the model, obtained with `exists_hull`.
-/

namespace Puente
open OAI.PartitionConsistency

section
variable {M : Type} [SetModel M] {α : Type} [Cod M α]

/-- A countable set of the model enumerates its members of a given type. -/
theorem Ctb.enum {H : M} (h : Ctb M (fun x : M => x ε H)) {a₀ : α} (ha₀ : (cd a₀ : M) ε H) :
    ∃ R : Om M → α, Df M R ∧ (∀ n, (cd (R n) : M) ε H) ∧ ∀ a : α, (cd a : M) ε H → ∃ n, R n = a := by
  obtain ⟨e, he⟩ := h
  have hR : ∀ n : Om M, ∃ a : α, (cd a : M) ε H ∧ ∀ b : α, (cd b : M) ε H → e n = cd b → a = b := by
    intro n
    by_cases hn : ∃ a : α, (cd a : M) ε H ∧ e n = cd a
    · obtain ⟨a, ha, h'⟩ := hn
      exact ⟨a, ha, fun b _ hb => cd_inj.1 (h'.symm.trans hb)⟩
    · exact ⟨a₀, ha₀, fun b hb h' => (hn ⟨b, hb, h'⟩).elim⟩
  obtain ⟨R, hRd, hR'⟩ := choice (M := M) (α := Om M) (β := α)
    (R := fun n a => (cd a : M) ε H ∧ ∀ b : α, (cd b : M) ε H → e n = cd b → a = b) (by fun_prop) hR
  refine ⟨R, hRd, fun n => (hR' n).1, fun a ha => ?_⟩
  obtain ⟨n, hn⟩ := he _ ha
  exact ⟨n, (hR' n).2 a ha hn⟩

end

/-- The list of the constructors. -/
def Ctor.all : List Ctor := [.sub, .dec, .both, .above, .amalg, .addc, .restr, .high, .hit, .closed, .pick, .lim, .limpick]

theorem Ctor.mem_all (k : Ctor) : k ∈ Ctor.all := by cases k <;> simp [Ctor.all]

section
variable {M : Type} [SetModel M] {W L γ : Type} [Cod M W] [Small M W] [LinearOrder W] [IWO M W] [Om1 M W]
  [Cod M L] [Small M L] [LinearOrder L] [IWO M L] [Cod M γ]

/-- Closed families exist. -/
theorem exists_closed (N : Names M W L) {t : L} (ht : ∀ a, a ≤ t) (p : Pre M W L) {A : Om M → Rel M W L} (hA : Df M A) :
    ∃ (H : M) (d : W), Closed N H d ∧ (cd p : M) ε H ∧ ∀ n, (cd (A n) : M) ε H := by
  classical
  obtain ⟨o, -, ho⟩ := (inferInstance : IWO M L).min (p := fun _ => True) (by fun_prop) ⟨t, trivial⟩
  have ho : ∀ a, o ≤ a := fun a => ho a trivial
  -- the closing-off functions
  obtain ⟨wt, hwt, hwt'⟩ := choice (M := M) (α := Rel M W L × W) (β := Pre M W L)
    (R := fun x r => (∃ r', x.1 (r', x.2)) → x.1 (r, x.2)) (by fun_prop) (fun x => by
      by_cases h : ∃ r', x.1 (r', x.2)
      · obtain ⟨r, hr⟩ := h; exact ⟨r, fun _ => hr⟩
      · exact ⟨p, fun h' => (h h').elim⟩)
  obtain ⟨rf, hrf, hrf'⟩ := choice (M := M) (α := Rel M W L × W) (β := W)
    (R := fun x u => (∃ u', x.2 < u' ∧ ∃ r, x.1 (r, u')) → x.2 < u ∧ ∃ r, x.1 (r, u)) (by fun_prop) (fun x => by
      by_cases h : ∃ u', x.2 < u' ∧ ∃ r, x.1 (r, u')
      · obtain ⟨u, hu⟩ := h; exact ⟨u, fun _ => hu⟩
      · exact ⟨x.2, fun h' => (h h').elim⟩)
  obtain ⟨sp, hsp, hsp'⟩ := choice (M := M) (α := Pre M W L) (β := Fn M (Om M) L)
    (R := fun r e => ∀ a, r.supp a → ∃ n, e n = a) (by fun_prop) (fun r => r.supp_ctbl)
  obtain ⟨sg, hsg, hsg'⟩ := choice (M := M) (α := W) (β := Fn M (Om M) W)
    (R := fun v e => ∀ w, w ≤ v → ∃ n, e n = w) (by fun_prop) (fun v => Om1.seg v)
  obtain ⟨gt, hgt, hgt'⟩ := choice (M := M) (α := W) (β := W) (R := fun v w => v < w) (by fun_prop) (fun v => by
    obtain ⟨w, hw, -⟩ := exists_gt2 M v v; exact ⟨w, hw⟩)
  have hsucc : ∀ {a s s' : L}, IsSucc a s → IsSucc a s' → s = s' := fun h h' => le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)
  have hpred : ∀ {a a' s : L}, IsSucc a s → IsSucc a' s → a = a' := fun h h' =>
    le_antisymm (h'.le_of_lt h.1) (h.le_of_lt h'.1)
  have hSd : Df M (fun z : L × L => IsSucc z.1 z.2) := by unfold IsSucc; fun_prop
  have hSd1 : Df M (fun z : (L × L) × L => IsSucc z.1.1 z.2) :=
    hSd.comp (f := fun z : (L × L) × L => (z.1.1, z.2)) (by fun_prop)
  have hSd2 : Df M (fun z : (L × L) × L => IsSucc z.2 z.1.1) :=
    hSd.comp (f := fun z : (L × L) × L => (z.2, z.1.1)) (by fun_prop)
  obtain ⟨sc, hsc, hsc'⟩ := choice (M := M) (α := L) (β := L) (R := fun a s => ∀ s', IsSucc a s' → s = s') (by fun_prop)
    (fun a => by
      by_cases h : ∃ s, IsSucc a s
      · obtain ⟨s, hs⟩ := h; exact ⟨s, fun s' hs' => hsucc hs hs'⟩
      · exact ⟨a, fun s' hs' => (h ⟨s', hs'⟩).elim⟩)
  obtain ⟨pd, hpd, hpd'⟩ := choice (M := M) (α := L) (β := L) (R := fun s a => ∀ a', IsSucc a' s → a = a') (by fun_prop)
    (fun s => by
      by_cases h : ∃ a, IsSucc a s
      · obtain ⟨a, ha⟩ := h; exact ⟨a, fun a' ha' => hpred ha ha'⟩
      · exact ⟨s, fun a' ha' => (h ⟨a', ha'⟩).elim⟩)
  let ins : Fn M W Prop × W → Fn M W Prop := fun z => ⟨fun w => z.1 w ∨ w = z.2, by fun_prop⟩
  have hins : Df M ins := Df.lam (by fun_prop) _
  let l : List (M → M) := [clo wt, clo rf, clo (fun r : Pre M W L => r.ht), clo (fun z : Pre M W L × Om M => sp z.1 z.2),
    clo (fun z : W × Om M => sg z.1 z.2), clo gt, clo sc, clo pd, clo (Om.succ : Om M → Om M),
    clo (fun n : Om M => ((True, n) : Col M)), clo (fun n : Om M => ((False, n) : Col M)), clo ins, clo A,
    clo (fun _ : Pre M W L => o), clo (fun _ : Pre M W L => t), clo (fun _ : Pre M W L => nof M W),
    clo (fun _ : Pre M W L => (Om.zero : Om M))] ++ Ctor.all.map fun k => clo (k.rel N)
  have hl : ∀ g ∈ l, Df M g := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;>
        exact clo_df (by fun_prop)
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hg
      exact clo_df (k.df_rel N)
  obtain ⟨H, hpH, hpair, hcl, hct⟩ := exists_hull (cd p : M) l hl
  have cl : ∀ {α β : Type} [Cod M α] [Cod M β] (f : α → β), (clo f : M → M) ∈ l → ∀ a : α, (cd a : M) ε H →
      (cd (f a) : M) ε H := fun f hf a ha => by
    have := hcl _ hf _ ha; rwa [clo_cd] at this
  have cl2 : ∀ {α α' β : Type} [Cod M α] [Cod M α'] [Cod M β] (f : α × α' → β), (clo f : M → M) ∈ l →
      ∀ (a : α) (a' : α'), (cd a : M) ε H → (cd a' : M) ε H → (cd (f (a, a')) : M) ε H := fun f hf a a' ha ha' =>
    cl f hf (a, a') (by rw [cd_pair]; exact hpair _ _ ha ha')
  have ml : ∀ {g : M → M}, g ∈ ([clo wt, clo rf, clo (fun r : Pre M W L => r.ht),
      clo (fun z : Pre M W L × Om M => sp z.1 z.2),
      clo (fun z : W × Om M => sg z.1 z.2), clo gt, clo sc, clo pd, clo (Om.succ : Om M → Om M),
      clo (fun n : Om M => ((True, n) : Col M)), clo (fun n : Om M => ((False, n) : Col M)), clo ins, clo A,
      clo (fun _ : Pre M W L => o), clo (fun _ : Pre M W L => t), clo (fun _ : Pre M W L => nof M W),
      clo (fun _ : Pre M W L => (Om.zero : Om M))] : List (M → M)) → g ∈ l := fun h => List.mem_append.2 (Or.inl h)
  have hoH : (cd o : M) ε H := cl (fun _ : Pre M W L => o) (ml (by simp)) p hpH
  have htH : (cd t : M) ε H := cl (fun _ : Pre M W L => t) (ml (by simp)) p hpH
  have hnH : (cd (nof M W) : M) ε H := cl (fun _ : Pre M W L => nof M W) (ml (by simp)) p hpH
  have hzH : (cd (Om.zero : Om M) : M) ε H := cl (fun _ : Pre M W L => (Om.zero : Om M)) (ml (by simp)) p hpH
  have homH : ∀ n : Om M, (cd n : M) ε H :=
    Om.ind (p := fun n => (cd n : M) ε H) (by fun_prop) hzH fun n hn => cl Om.succ (ml (by simp)) n hn
  have hAH : ∀ n, (cd (A n) : M) ε H := fun n => cl A (ml (by simp)) n (homH n)
  have hhtH : ∀ r : Pre M W L, (cd r : M) ε H → (cd r.ht : M) ε H := fun r hr =>
    cl (fun r : Pre M W L => r.ht) (ml (by simp)) r hr
  have hgtH : ∀ v : W, (cd v : M) ε H → (cd (gt v) : M) ε H := fun v hv => cl gt (ml (by simp)) v hv
  have hsegH : ∀ v : W, (cd v : M) ε H → ∀ w, w ≤ v → (cd w : M) ε H := fun v hv w hw => by
    obtain ⟨n, rfl⟩ := hsg' v w hw
    exact cl2 (fun z : W × Om M => sg z.1 z.2) (ml (by simp)) v n hv (homH n)
  have hsuppH : ∀ r : Pre M W L, (cd r : M) ε H → ∀ a, r.supp a → (cd a : M) ε H := fun r hr a ha => by
    obtain ⟨n, rfl⟩ := hsp' r a ha
    exact cl2 (fun z : Pre M W L × Om M => sp z.1 z.2) (ml (by simp)) r n hr (homH n)
  have hwtH : ∀ (B : Rel M W L) (v : W), (cd B : M) ε H → (cd v : M) ε H → (cd (wt (B, v)) : M) ε H :=
    cl2 wt (ml (by simp))
  have hrfH : ∀ (B : Rel M W L) (v : W), (cd B : M) ε H → (cd v : M) ε H → (cd (rf (B, v)) : M) ε H :=
    cl2 rf (ml (by simp))
  have hinsH : ∀ (F : Fn M W Prop) (v : W), (cd F : M) ε H → (cd v : M) ε H → (cd (ins (F, v)) : M) ε H :=
    cl2 ins (ml (by simp))
  -- the trace on `W`
  obtain ⟨eW, heW, heW1, heW2⟩ := hct.enum (α := W) (hhtH p hpH)
  have hWc : Ctb M (fun x : W => (cd x : M) ε H) := Ctb.mk' heW heW2
  obtain ⟨v, hv⟩ := Om1.bdd _ hWc
  obtain ⟨d, hd, hd'⟩ := (inferInstance : IWO M W).min (p := fun x => ¬ (cd x : M) ε H) (by fun_prop)
    ⟨v, fun h => lt_irrefl _ (hv v h)⟩
  have hmd : ∀ x : W, (cd x : M) ε H ↔ x < d := fun x =>
    ⟨fun hx => not_le.1 fun h => hd (hsegH x hx d h), fun hx => by_contra fun h => absurd (hd' x h) (not_le.2 hx)⟩
  refine ⟨H, d, ?_, hpH, hAH⟩
  exact {
    pair := hpair
    mem_d := hmd
    cof := ⟨eW, heW, fun n => (hmd _).1 (heW1 n), fun x hx => by
      obtain ⟨n, hn⟩ := heW2 _ (hgtH x ((hmd x).2 hx))
      exact ⟨n, hn ▸ hgt' x⟩⟩
    rels := hct.enum (α := Rel M W L) (hAH Om.zero)
    ords := by
      obtain ⟨R, hR, -, hR'⟩ := hct.enum (α := L) hoH
      exact Ctb.mk' hR hR'
    ht_lt := fun r hr => (hmd _).1 (hhtH r hr)
    supp_sub := hsuppH
    succ_mem := fun a s hs ha => by
      have := cl sc (ml (by simp)) a ha
      rwa [hsc' a s hs] at this
    pred_mem := fun a s hs h => by
      have := cl pd (ml (by simp)) s h
      rwa [hpd' s a hs] at this
    bot_mem := fun a ha => le_antisymm (ho a) (ha o) ▸ hoH
    top_mem := fun a ha => le_antisymm (ha t) (ht a) ▸ htH
    col_mem := fun z => by
      obtain ⟨i, n⟩ := z
      by_cases hi : i
      · have := cl (fun n : Om M => ((True, n) : Col M)) (ml (by simp)) n (homH n)
        rwa [eq_true hi]
      · have := cl (fun n : Om M => ((False, n) : Col M)) (ml (by simp)) n (homH n)
        rwa [eq_false hi]
    fin_mem := by
      refine Fnt.ind (Q := fun F : Fn M W Prop => (∀ w, F w → w < d) → (cd F : M) ε H) (by fun_prop) ?_ ?_
      · intro F hF _
        have : F = nof M W := Fn.ext' fun a => propext ⟨fun h => (hF a h).elim, fun h => (show False from h).elim⟩
        rwa [this]
      · intro s F a ih hF hFd
        have h1 := hinsH s a (ih fun w hw => hFd w ((hF w).2 (Or.inl hw))) ((hmd a).2 (hFd a ((hF a).2 (Or.inr rfl))))
        have : F = ins (s, a) := Fn.ext' fun b => propext (hF b)
        rwa [this]
    wit := fun B hB v hv h => ⟨wt (B, v), hwtH B v hB ((hmd v).2 hv), hwt' (B, v) h⟩
    refl := fun B hB hBd e he => by
      obtain ⟨h1, h2⟩ := hrf' (B, e) ⟨d, he, hBd⟩
      have h3 := hrfH B e hB ((hmd e).2 he)
      exact ⟨rf (B, e), h1, (hmd _).1 h3, wt (B, rf (B, e)), hwtH B _ hB h3, hwt' (B, rf (B, e)) h2⟩
    ctor' := fun k t ht => cl (k.rel N) (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨k, k.mem_all, rfl⟩))) t ht }

/-- **The main fact.** Let `F r v n` be read "`r` decides that `f v = n`", with `F` total on a dense set. Below every
condition there is one that has an edge `uv` and decides `f u = f v`. -/
theorem exists_monochromatic_edge (N : Names M W L) {t : L} (ht : ∀ a, a ≤ t) {F : Pre M W L → W → Om M → Prop}
    (hFd : Df M (fun z : Pre M W L × W × Om M => F z.1 z.2.1 z.2.2)) (hmono : ∀ {p q v n}, q ≤ p → F p v n → F q v n)
    {p : Pre M W L} (hp : Pos N t p) (hF : ∀ q, Pos N t q → q ≤ p → ∀ v, ∃ r, Pos N t r ∧ r ≤ q ∧ ∃ n, F r v n) :
    ∃ q, Pos N t q ∧ q ≤ p ∧ ∃ v, v ≤ q.ht ∧ ∃ u, q.lad v u ∧ ∃ n, F q u n ∧ F q v n := by
  let A : Om M → Rel M W L := fun n => ⟨fun z => F z.1 z.2 n,
    hFd.comp (f := fun z : Pre M W L × W => (z.1, z.2, n)) (by fun_prop)⟩
  have hA : Df M A := Df.lam (hFd.comp (f := fun z : Om M × Pre M W L × W => (z.2.1, z.2.2, z.1)) (by fun_prop)) _
  obtain ⟨H, d, hM, hpH, hAH⟩ := exists_closed N ht p hA
  obtain ⟨q, hq, hqp⟩ := good_ex hM (hM.top_mem t ht) hpH hp
  obtain ⟨r, hr, hrq, n, hn⟩ := hF q hq.1 hqp d
  obtain ⟨u, hu, s, -, -, hqs, hsu⟩ := hq.2.2 (A n) (hAH n) ⟨r, hr, hrq, hn⟩
  exact ⟨r, hr, hrq.trans hqp, d, hq.2.1.trans hrq.1, u, (hrq.2.1 d hq.2.1 u).2 hu, n, hmono (hrq.trans hqs) hsu, hn⟩

end

#print axioms exists_monochromatic_edge

end Puente
