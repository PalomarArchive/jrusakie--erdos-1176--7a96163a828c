module

public import Puente.Funciones

@[expose] public section


/-!
# Internal well-orders

Audit development (Claude Opus 5.6). Zermelo's theorem and transfinite recursion, inside an
arbitrary model of ZFC. "Well-order" refers to the definable predicates only.
-/

namespace Puente
open OAI.PartitionConsistency

section
variable {M : Type} [SetModel M] {α β γ δ : Type} [Cod M α] [Cod M β] [Cod M γ] [Cod M δ]

/-- `lt` is a well-order of `α` in the sense of the model. -/
structure WO (M : Type) [SetModel M] {α : Type} [Cod M α] (lt : α → α → Prop) : Prop where
  df : Df M (fun z : α × α => lt z.1 z.2)
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  tri : ∀ a b, lt a b ∨ a = b ∨ lt b a
  min : ∀ {p : α → Prop}, Df M p → (∃ a, p a) → ∃ a, p a ∧ ∀ b, p b → ¬ lt b a

namespace WO
variable {lt : α → α → Prop}

theorem df' (h : WO M lt) {f g : γ → α} (hf : Df M f) (hg : Df M g) : Df M (fun c => lt (f c) (g c)) :=
  h.df.comp (hf.pair hg)

theorem ind (h : WO M lt) {p : α → Prop} (hp : Df M p) (hs : ∀ a, (∀ b, lt b a → p b) → p a) (a : α) : p a := by
  by_contra ha
  obtain ⟨b, hb, hb'⟩ := h.min hp.not ⟨a, ha⟩
  exact hb (hs b fun c hc => by_contra fun hc' => hb' c hc' hc)

theorem asymm (h : WO M lt) {a b : α} (h1 : lt a b) : ¬ lt b a := fun h2 => h.irrefl a (h.trans h1 h2)

end WO

/-- Zermelo's theorem in the model. -/
theorem exists_WO [Small M α] : ∃ lt : α → α → Prop, WO M lt := by
  classical
  rcases isEmpty_or_nonempty α with he | hne
  · refine ⟨fun _ _ => False, ⟨by fun_prop, fun a _ => he.elim a, fun h => h.elim, fun a => he.elim a, ?_⟩⟩
    rintro p _ ⟨a, _⟩; exact he.elim a
  -- a choice function on the subsets
  obtain ⟨ch, hchd, hch⟩ := choice (M := M) (α := Fn M α Prop) (β := α) (R := fun s a => (∃ b, s b) → s a)
    (by fun_prop) fun s => by
      by_cases h : ∃ b, s b
      · exact h.imp fun a ha _ => ha
      · exact ⟨hne.some, fun h' => (h h').elim⟩
  let rem : Fn M α Prop → Fn M α Prop := fun s => ⟨fun a => s a ∧ ¬ a = ch s, by fun_prop⟩
  have hremd : Df M rem := Df.lam (by fun_prop) _
  let inter : Fn M (Fn M α Prop) Prop → Fn M α Prop := fun Y => ⟨fun a => ∀ s, Y s → s a, by fun_prop⟩
  have hinterd : Df M inter := Df.lam (by fun_prop) _
  let Closed : Fn M (Fn M α Prop) Prop → Prop := fun X => (∀ s, X s → X (rem s)) ∧
    ∀ Y : Fn M (Fn M α Prop) Prop, (∀ s, Y s → X s) → X (inter Y)
  have hClosedd : Df M Closed := by fun_prop
  let Θ : Fn M α Prop → Prop := fun s => ∀ X, Closed X → X s
  have hΘd : Df M Θ := by fun_prop
  have Θrem : ∀ s, Θ s → Θ (rem s) := fun s h X hX => hX.1 s (h X hX)
  have Θinter : ∀ Y : Fn M (Fn M α Prop) Prop, (∀ s, Y s → Θ s) → Θ (inter Y) := fun Y h X hX =>
    hX.2 Y fun s hs => h s hs X hX
  have Θind : ∀ p : Fn M α Prop → Prop, Df M p → (∀ s, Θ s → p s → p (rem s)) →
      (∀ Y : Fn M (Fn M α Prop) Prop, (∀ s, Y s → Θ s ∧ p s) → p (inter Y)) → ∀ s, Θ s → p s := by
    intro p hp h1 h2 s hs
    exact (hs ⟨fun s => Θ s ∧ p s, by fun_prop⟩ ⟨fun s hs => ⟨Θrem s hs.1, h1 s hs.1 hs.2⟩,
      fun Y hY => ⟨Θinter Y fun s hs => (hY s hs).1, h2 Y hY⟩⟩).2
  let sb : Fn M α Prop → Fn M α Prop → Prop := fun s t => ∀ a, s a → t a
  have hsbd : Df M (fun z : Fn M α Prop × Fn M α Prop => sb z.1 z.2) := by fun_prop
  -- the chain is linearly ordered
  have chain : ∀ c, Θ c → ∀ s, Θ s → sb s c ∨ sb c s := by
    refine Θind (fun c => ∀ s, Θ s → sb s c ∨ sb c s) (by fun_prop) ?_ ?_
    · intro c hc ihc
      have claim : ∀ s, Θ s → sb c s ∨ sb s (rem c) := by
        refine Θind (fun s => sb c s ∨ sb s (rem c)) (by fun_prop) ?_ ?_
        · rintro s hs (h | h)
          · rcases ihc (rem s) (Θrem s hs) with h' | h'
            · by_cases hcs : c (ch s)
              · right
                have hsc : s = c := Fn.ext' fun a => propext ⟨fun ha => by
                  by_cases e : a = ch s
                  · exact e ▸ hcs
                  · exact h' a ⟨ha, e⟩, h a⟩
                rw [hsc]; exact fun a ha => ha
              · exact Or.inl fun a ha => ⟨h a ha, fun e => hcs (e ▸ ha)⟩
            · exact Or.inl h'
          · exact Or.inr fun a ha => h a ha.1
        · intro Y hY
          by_cases h : ∀ s, Y s → sb c s
          · exact Or.inl fun a ha s hs => h s hs a ha
          · push Not at h
            obtain ⟨s, hs, h⟩ := h
            exact Or.inr fun a ha => (hY s hs).2.resolve_left h a (ha s hs)
      intro s hs
      rcases claim s hs with h | h
      · exact Or.inr fun a ha => h a ha.1
      · exact Or.inl h
    · intro Y hY s hs
      by_cases h : ∀ t, Y t → sb s t
      · exact Or.inl fun a ha t ht => h t ht a ha
      · push Not at h
        obtain ⟨t, ht, h⟩ := h
        exact Or.inr fun a ha => ((hY t ht).2 s hs).resolve_left h a (ha t ht)
  -- the least member of the chain that contains a given predicate
  let hull : Fn M α Prop → Fn M α Prop := fun p => inter ⟨fun s => Θ s ∧ sb p s, by fun_prop⟩
  have hhulld : Df M hull := by
    have : Df M (fun p : Fn M α Prop => (⟨fun s => Θ s ∧ sb p s, by fun_prop⟩ : Fn M (Fn M α Prop) Prop)) :=
      Df.lam (by fun_prop) _
    exact hinterd.comp this
  have hull1 : ∀ p, Θ (hull p) := fun p => Θinter _ fun s hs => hs.1
  have hull2 : ∀ p, sb p (hull p) := fun p a ha s hs => hs.2 a ha
  have hull3 : ∀ p s, Θ s → sb p s → sb (hull p) s := fun p s hs h a ha => ha s ⟨hs, h⟩
  have hull4 : ∀ p : Fn M α Prop, (∃ a, p a) → p (ch (hull p)) := by
    rintro p ⟨a, ha⟩
    by_contra h
    have h1 : sb (hull p) (rem (hull p)) := hull3 p _ (Θrem _ (hull1 p)) fun b hb =>
      ⟨hull2 p b hb, fun e => h (e ▸ hb)⟩
    exact (h1 _ (hch (hull p) ⟨a, hull2 p a ha⟩)).2 rfl
  let sg : α → Fn M α Prop := fun a => ⟨fun b => b = a, by fun_prop⟩
  have hsgd : Df M sg := Df.lam (by fun_prop) _
  let seg : α → Fn M α Prop := fun a => hull (sg a)
  have hsegd : Df M seg := by fun_prop
  have seg1 : ∀ a, seg a a := fun a => hull2 (sg a) a rfl
  have seg2 : ∀ a, ch (seg a) = a := fun a => hull4 (sg a) ⟨a, rfl⟩
  have seg3 : ∀ a s, Θ s → s a → sb (seg a) s := fun a s hs h => hull3 _ s hs fun b hb => by
    have : b = a := hb
    exact this ▸ h
  refine ⟨fun a b => ¬ seg b a, by fun_prop, fun a h => h (seg1 a), ?_, ?_, ?_⟩
  · intro a b c hab hbc hac
    rcases chain _ (hull1 (sg b)) _ (hull1 (sg c)) with h | h
    · exact hab (h a hac)
    · exact hbc (h b (seg1 b))
  · intro a b
    by_cases h1 : seg b a
    · by_cases h2 : seg a b
      · refine Or.inr (Or.inl ?_)
        have : seg a = seg b := Fn.ext' fun c => propext
          ⟨seg3 a _ (hull1 _) h1 c, seg3 b _ (hull1 _) h2 c⟩
        rw [← seg2 a, this, seg2 b]
      · exact Or.inr (Or.inr h2)
    · exact Or.inl h1
  · intro p hp hne'
    let P : Fn M α Prop := ⟨p, hp⟩
    refine ⟨ch (hull P), hull4 P hne', fun b hb h => h ?_⟩
    have hb' : hull P b := hull2 P b hb
    by_cases e : b = ch (hull P)
    · rw [← e]; exact seg1 b
    · rcases chain _ (Θrem _ (hull1 P)) _ (hull1 (sg (ch (hull P)))) with h' | h'
      · exact ((h' _ (seg1 _)).2 rfl).elim
      · exact h' b ⟨hb', e⟩

/-! ### Transfinite recursion -/

open Classical in
/-- `f` below `a`, and `b₀` elsewhere. -/
noncomputable def cut (lt : α → α → Prop) (b₀ : β) (a : α) (f : α → β) (c : α) : β :=
  if lt c a then f c else b₀

theorem cut_df {lt : α → α → Prop} (h : WO M lt) (b₀ : β) {f : γ → α → β} {g : γ → α}
    (hf : Df M (fun z : γ × α => f z.1 z.2)) (hg : Df M g) :
    Df M (fun z : γ × α => cut lt b₀ (g z.1) (f z.1) z.2) := by
  classical
  unfold cut
  exact Df.ite (h.df' (by fun_prop) (by fun_prop)) hf (by fun_prop)

theorem cut_congr {lt : α → α → Prop} {b₀ : β} {a : α} {f g : α → β} (h : ∀ c, lt c a → f c = g c) :
    cut lt b₀ a f = cut lt b₀ a g := by
  classical
  funext c; unfold cut; split_ifs with hc
  · exact h c hc
  · rfl

/-- Transfinite recursion along a well-order of the model. `H a f` may use `f` below `a` only, and gets
that restriction as an element of the model. -/
theorem WO.rec_ex [Small M α] {lt : α → α → Prop} (h : WO M lt) (b₀ : β) {H : α → Fn M α β → β}
    (hH : Df M (fun z : α × Fn M α β => H z.1 z.2)) :
    ∃ (f : α → β) (hf : Df M f), ∀ a, ∃ hc : Df M (cut lt b₀ a f), f a = H a ⟨cut lt b₀ a f, hc⟩ := by
  classical
  have hcd : ∀ (a : α) (F : Fn M α β), Df M (cut lt b₀ a F) := fun a F =>
    (cut_df h b₀ (γ := α) (f := fun _ => F) (g := fun _ => a) (by fun_prop) (by fun_prop)).comp
      (f := fun c => (a, c)) (by fun_prop)
  let ct : α → Fn M α β → Fn M α β := fun a F => ⟨cut lt b₀ a F, hcd a F⟩
  have hctd : Df M (fun z : α × Fn M α β => ct z.1 z.2) :=
    Df.lam (cut_df h b₀ (γ := α × Fn M α β) (f := fun z => z.2) (g := fun z => z.1) (by fun_prop) (by fun_prop)) _
  have hlt := h.df
  let At : α → Fn M α β → Prop := fun a F => ∀ c, lt c a ∨ c = a → F c = H c (ct c F)
  have hAt : Df M (fun z : α × Fn M α β => At z.1 z.2) := by
    have h1 : Df M (fun z : (α × Fn M α β) × α => H z.2 (ct z.2 z.1.2)) :=
      hH.comp (f := fun z : (α × Fn M α β) × α => (z.2, ct z.2 z.1.2))
        (Df.pair (by fun_prop) (hctd.comp (f := fun z : (α × Fn M α β) × α => (z.2, z.1.2)) (by fun_prop)))
    have h2 : Df M (fun z : (α × Fn M α β) × α => lt z.2 z.1.1) := h.df' (by fun_prop) (by fun_prop)
    fun_prop
  have uniq : ∀ a F b G, At a F → At b G → ∀ c, (lt c a ∨ c = a) → (lt c b ∨ c = b) → F c = G c := by
    intro a F b G hF hG
    refine h.ind (p := fun c => (lt c a ∨ c = a) → (lt c b ∨ c = b) → F c = G c) ?_ ?_
    · have h1 : Df M (fun c => lt c a) := h.df' (by fun_prop) (by fun_prop)
      have h2 : Df M (fun c => lt c b) := h.df' (by fun_prop) (by fun_prop)
      fun_prop
    · intro c ih hca hcb
      rw [hF c hca, hG c hcb]
      have : ct c F = ct c G := Fn.ext (cut_congr fun d hd => ih d hd
        (Or.inl (hca.elim (h.trans hd) fun e => e ▸ hd)) (Or.inl (hcb.elim (h.trans hd) fun e => e ▸ hd)))
      rw [this]
  have ex : ∀ a, ∃ F, At a F := by
    refine h.ind (p := fun a => ∃ F, At a F) (by fun_prop) fun a ih => ?_
    have hG : ∀ c, ∃ b, ∀ b', ((lt c a ∧ ∃ F, At c F ∧ b' = F c) ∨ (¬ lt c a ∧ b' = b₀)) ↔ b' = b := by
      intro c
      by_cases hc : lt c a
      · obtain ⟨F, hF⟩ := ih c hc
        refine ⟨F c, fun b' => ⟨?_, fun e => Or.inl ⟨hc, F, hF, e⟩⟩⟩
        rintro (⟨_, G, hG, rfl⟩ | ⟨h', _⟩)
        · exact uniq c G c F hG hF c (Or.inr rfl) (Or.inr rfl)
        · exact (h' hc).elim
      · exact ⟨b₀, fun b' => ⟨fun h' => h'.elim (fun h'' => (hc h''.1).elim) And.right, fun e => Or.inr ⟨hc, e⟩⟩⟩
    choose G hG using hG
    have hGd : Df M G := by
      refine Df.of_unique (p := fun c b' => (lt c a ∧ ∃ F, At c F ∧ b' = F c) ∨ (¬ lt c a ∧ b' = b₀)) ?_ hG
      have h1 : Df M (fun z : α × β => lt z.1 a) := h.df' (by fun_prop) (by fun_prop)
      have h2 : Df M (fun z : (α × β) × Fn M α β => At z.1.1 z.2) :=
        hAt.comp (f := fun z : (α × β) × Fn M α β => (z.1.1, z.2)) (by fun_prop)
      fun_prop
    have G1 : ∀ c, lt c a → ∀ F, At c F → G c = F c := fun c hc F hF =>
      ((hG c _).1 (Or.inl ⟨hc, F, hF, rfl⟩)).symm
    have G2 : ∀ c, ¬ lt c a → G c = b₀ := fun c hc => ((hG c _).1 (Or.inr ⟨hc, rfl⟩)).symm
    let F : Fn M α β := ⟨fun c => if c = a then H a ⟨G, hGd⟩ else G c, by fun_prop⟩
    have F1 : ∀ c, lt c a → F c = G c := fun c hc => by
      have : c ≠ a := fun e => h.irrefl a (e ▸ hc)
      change (if c = a then _ else _) = _; simp [this]
    refine ⟨F, fun c hc => ?_⟩
    rcases hc with hc | rfl
    · obtain ⟨F', hF'⟩ := ih c hc
      rw [F1 c hc, G1 c hc F' hF', hF' c (Or.inr rfl)]
      congr 1
      refine Fn.ext (cut_congr fun d hd => ?_)
      have hda := h.trans hd hc
      obtain ⟨F'', hF''⟩ := ih d hda
      change F' d = F d
      rw [F1 d hda, G1 d hda F'' hF'']
      exact uniq c F' d F'' hF' hF'' d (Or.inl hd) (Or.inr rfl)
    · have : F c = H c ⟨G, hGd⟩ := by change (if c = c then _ else _) = _; simp
      rw [this]; congr 1
      refine Fn.ext (funext fun d => ?_)
      change G d = cut lt b₀ c F d
      unfold cut; split_ifs with hd
      · exact (F1 d hd).symm
      · exact G2 d hd
  have val : ∀ a, ∃ b, ∀ b', (∃ F, At a F ∧ b' = F a) ↔ b' = b := fun a => by
    obtain ⟨F, hF⟩ := ex a
    refine ⟨F a, fun b' => ⟨?_, fun e => ⟨F, hF, e⟩⟩⟩
    rintro ⟨G, hG, rfl⟩; exact uniq a G a F hG hF a (Or.inr rfl) (Or.inr rfl)
  choose f hf using val
  have hfd : Df M f := by
    refine Df.of_unique (p := fun a b' => ∃ F, At a F ∧ b' = F a) ?_ hf
    have h2 : Df M (fun z : (α × β) × Fn M α β => At z.1.1 z.2) :=
      hAt.comp (f := fun z : (α × β) × Fn M α β => (z.1.1, z.2)) (by fun_prop)
    fun_prop
  refine ⟨f, hfd, fun a => ⟨hcd a ⟨f, hfd⟩, ?_⟩⟩
  obtain ⟨F, hF⟩ := ex a
  rw [← (hf a _).1 ⟨F, hF, rfl⟩, hF a (Or.inr rfl)]
  congr 1
  refine Fn.ext (cut_congr fun d hd => ?_)
  obtain ⟨G, hG⟩ := ex d
  rw [← (hf d _).1 ⟨G, hG, rfl⟩]
  exact uniq a F d G hF hG d (Or.inl hd) (Or.inr rfl)

end
end Puente
