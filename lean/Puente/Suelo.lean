module

public import Puente.NoQ
public import Puente.Comparacion

@[expose] public section


/-!
# The small types of the ground model, seen in the generic extension

Audit development (Claude Opus 5.6). `Ck M G α` is the small type `α` of `M`, coded in the extension by the
names of its members. Maps, relations and well-orders of the model stay definable in the extension; every definable
part of `Ck M G α` has a name in the model; every set of the extension injects into some `Ck M G α`.
-/

namespace Puente
open OAI.PartitionConsistency OAI.PartitionConsistency.ForcingQuotient

section
variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]

omit [Preorder P] hP in
variable (M P) in
/-- Names of the members of a small type. -/
theorem exists_ck (α : Type) [Cod M α] [Small M α] : ∃ lt : α → α → Prop, WO M lt := exists_WO

variable (M P) in
/-- A name of the member `a` of a small type. -/
noncomputable def ck {α : Type} [Cod M α] [Small M α] (a : α) : M :=
  letI := (exists_ck M α).choose_spec.lin
  haveI := (exists_ck M α).choose_spec.iwo
  chk M P a

variable {α β γ : Type} [Cod M α] [Small M α] [Cod M β] [Small M β] [Cod M γ] [Small M γ]

omit [Preorder P] hP in
theorem ck_df : Df M (ck M P : α → M) :=
  letI := (exists_ck M α).choose_spec.lin
  haveI := (exists_ck M α).choose_spec.iwo
  chk_df

omit [Preorder P] hP in
@[fun_prop] theorem Df.ck {δ : Type} [Cod M δ] {f : δ → α} (hf : Df M f) : Df M (fun c => (Puente.ck M P (f c) : M)) :=
  ck_df.comp hf

theorem ck_inj {G : GenericFilter P} [Fact (Gen M G)] {a b : α} (h : vl G (ck M P a) = vl G (ck M P b)) : a = b :=
  letI := (exists_ck M α).choose_spec.lin
  haveI := (exists_ck M α).choose_spec.iwo
  vl_chk_inj h

end

/-- The small type `α` of the model `M`, as a type of the extension. -/
@[ext] structure Ck (M : Type) [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] (G : GenericFilter P)
    (α : Type) where
  /-- the passage to the extension -/
  up ::
  /-- the passage to the model -/
  dn : α

export Ck (up dn)

section
variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [hP : DfOrder M P]
  {G : GenericFilter P} {α β γ : Type}

variable [hG : Fact (Gen M G)] [Cod M α] [Small M α] [Cod M β] [Small M β] [Cod M γ] [Small M γ]

variable (M G α) in
/-- The set of the names. -/
noncomputable def ckN : Ext M G := vl G (full P (img (ck M P : α → M)))

theorem mem_ckN {x : Ext M G} : x ε ckN M G α ↔ ∃ a : α, x = vl G (ck M P a) := by
  unfold ckN; rw [mem_full']
  constructor
  · rintro ⟨_, h, rfl⟩
    obtain ⟨a, rfl⟩ := (mem_img ck_df).1 h
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩; exact ⟨_, (mem_img ck_df).2 ⟨a, rfl⟩, rfl⟩

noncomputable instance : Cod (Ext M G) (Ck M G α) where
  code a := vl G (ck M P (dn a))
  inj a b h := Ck.ext (ck_inj (P := P) h)
  dom' := (DefT.memc (0 : Fin 1) (ckN M G α)).congr fun _ =>
    ⟨fun ⟨a, h⟩ => mem_ckN.2 ⟨dn a, h⟩, fun h => (mem_ckN.1 h).elim fun a h => ⟨up a, h⟩⟩

theorem cd_ck (a : Ck M G α) : (cd a : Ext M G) = vl G (ck M P (dn a)) := rfl

instance : Small (Ext M G) (Ck M G α) where
  ex := ⟨ckN M G α, fun _ => ⟨fun h => (mem_ckN.1 h).elim fun a h => ⟨up a, h⟩, fun ⟨a, h⟩ => mem_ckN.2 ⟨dn a, h⟩⟩⟩

/-! ### Definability -/

/-- Relations with a parameter in the generic filter. -/
theorem Df.gen₂ {S : α → β → P → Prop} (hS : Df M (fun z : α × β × P => S z.1 z.2.1 z.2.2)) :
    Df (Ext M G) (fun z : Ck M G α × Ck M G β => ∃ p, Gm G p ∧ S (dn z.1) (dn z.2) p) := by
  let R : M → P → Prop := fun π p => ∃ a b, π = Puente.opN P (Puente.ck M P a) (Puente.ck M P b) ∧ S a b p
  have hR : Df M (fun z : M × P => R z.1 z.2) := by
    have : Df M (fun z : ((M × P) × α) × β => S z.1.2 z.2 z.1.1.2) :=
      hS.comp (f := fun z : ((M × P) × α) × β => (z.1.2, z.2, z.1.1.2)) (by fun_prop)
    fun_prop
  have hc : ∀ {π : M} {r : P}, Ch (Puente.nm R) π r ↔ R π r := by
    refine ch_nm hR (Puente.img (fun z : α × β => Puente.opN P (Puente.ck M P z.1) (Puente.ck M P z.2))) ?_
    rintro _ _ ⟨a, b, rfl, _⟩
    exact (mem_img (by fun_prop)).2 ⟨(a, b), rfl⟩
  refine Df.congrP (p := fun z : Ck M G α × Ck M G β => (cd z : Ext M G) ε vl G (Puente.nm R)) (by fun_prop) ?_
  rintro ⟨a, b⟩
  have e : (cd (a, b) : Ext M G) = vl G (Puente.opN P (Puente.ck M P (dn a)) (Puente.ck M P (dn b))) := pr_vl _ _
  constructor
  · rintro ⟨p, hp, h⟩
    exact mem_vl.2 ⟨_, p, hc.2 ⟨dn a, dn b, rfl, h⟩, hp, e⟩
  · intro h
    obtain ⟨π, r, h1, hr, h2⟩ := mem_vl.1 h
    obtain ⟨a', b', rfl, h3⟩ := hc.1 h1
    rw [← pr_vl] at h2
    obtain ⟨h4, h5⟩ := pr_inj.1 h2
    have h4 := ck_inj (P := P) h4
    have h5 := ck_inj (P := P) h5
    exact ⟨r, hr, by change S (dn a) (dn b) r; rw [h4, h5]; exact h3⟩

/-- Relations of the model. -/
theorem Df.rel₂ {S : α → β → Prop} (hS : Df M (fun z : α × β => S z.1 z.2)) :
    Df (Ext M G) (fun z : Ck M G α × Ck M G β => S (dn z.1) (dn z.2)) := by
  refine (Df.gen₂ (S := fun a b (_ : P) => S a b)
    (hS.comp (f := fun z : α × β × P => (z.1, z.2.1)) (by fun_prop))).congrP fun z => ?_
  obtain ⟨p, hp⟩ := Gm.ne G
  exact ⟨fun h => ⟨p, hp, h⟩, fun ⟨_, _, h⟩ => h⟩

/-- Maps of the model. -/
theorem Df.lift {f : α → β} (hf : Df M f) : Df (Ext M G) (fun a : Ck M G α => (up (f (dn a)) : Ck M G β)) :=
  Df.of_graph ((Df.rel₂ (S := fun a b => b = f a) (by fun_prop)).congrP fun _ => ⟨fun h => congrArg dn h, fun h => Ck.ext h⟩)

/-- The pairs of two types of the model. -/
theorem Df.pr₂ : Df (Ext M G) (fun z : Ck M G α × Ck M G β => (up (dn z.1, dn z.2) : Ck M G (α × β))) := by
  have h1 : Df (Ext M G) (fun a : Ck M G (α × β) => (up (dn a).1 : Ck M G α)) := Df.lift (f := fun z : α × β => z.1) (by fun_prop)
  have h2 : Df (Ext M G) (fun a : Ck M G (α × β) => (up (dn a).2 : Ck M G β)) := Df.lift (f := fun z : α × β => z.2) (by fun_prop)
  have h1' : Df (Ext M G) (fun z : (Ck M G α × Ck M G β) × Ck M G (α × β) => (up (dn z.2).1 : Ck M G α)) :=
    h1.comp (f := fun z : (Ck M G α × Ck M G β) × Ck M G (α × β) => z.2) (by fun_prop)
  have h2' : Df (Ext M G) (fun z : (Ck M G α × Ck M G β) × Ck M G (α × β) => (up (dn z.2).2 : Ck M G β)) :=
    h2.comp (f := fun z : (Ck M G α × Ck M G β) × Ck M G (α × β) => z.2) (by fun_prop)
  refine Df.of_unique (p := fun z c => (up (dn c).1 : Ck M G α) = z.1 ∧ (up (dn c).2 : Ck M G β) = z.2)
    ((h1'.eq (by fun_prop)).and (h2'.eq (by fun_prop))) ?_
  rintro ⟨a, b⟩ c
  refine ⟨fun h => Ck.ext (Prod.ext (congrArg dn h.1) (congrArg dn h.2)), fun h => ?_⟩
  rw [h]; exact ⟨rfl, rfl⟩

/-- Predicates with a parameter in the generic filter. -/
theorem Df.gen {S : α → P → Prop} (hS : Df M (fun z : α × P => S z.1 z.2)) :
    Df (Ext M G) (fun a : Ck M G α => ∃ p, Gm G p ∧ S (dn a) p) := by
  have h := Df.gen₂ (G := G) (S := fun a (_ : α) p => S a p) (hS.comp (f := fun z : α × α × P => (z.1, z.2.2)) (by fun_prop))
  exact h.comp (f := fun a : Ck M G α => (a, a)) (by fun_prop)

/-- Predicates of the model. -/
theorem Df.pred {S : α → Prop} (hS : Df M S) : Df (Ext M G) (fun a : Ck M G α => S (dn a)) :=
  (Df.rel₂ (S := fun a (_ : α) => S a) (hS.comp (f := fun z : α × α => z.1) (by fun_prop))).comp
    (f := fun a : Ck M G α => (a, a)) (by fun_prop)

/-- The generic filter belongs to the extension. -/
theorem Df.gm : Df (Ext M G) (fun p : Ck M G P => Gm G (dn p)) :=
  (Df.gen (S := fun p q : P => p = q) (by fun_prop)).congrP fun p => ⟨fun h => ⟨_, h, rfl⟩, by
    rintro ⟨q, hq, h⟩
    have h : dn p = q := h
    exact h ▸ hq⟩

/-- Injections of the model. -/
theorem Emb.lift (h : Emb M α β) : Emb (Ext M G) (Ck M G α) (Ck M G β) := by
  obtain ⟨f, hf, hf'⟩ := h
  exact ⟨_, Df.lift hf, fun a b h => Ck.ext (hf' (congrArg dn h))⟩

/-- Every definable part has a name. -/
theorem exists_name {X : Ck M G α → Prop} (hX : Df (Ext M G) X) : ∃ S : Fn M (α × P) Prop,
    (∀ {a p q}, q ≤ p → S (a, p) → S (a, q)) ∧ ∀ a, X (up a) ↔ ∃ p, Gm G p ∧ S (a, p) := by
  obtain ⟨σ, hσ⟩ := vl_surj (M := M) (G := G) (compr X)
  refine ⟨⟨fun z => MemF z.2 (Puente.ck M P z.1) σ, by fun_prop⟩, fun hq h => MemF.mono hq h, fun a => ?_⟩
  rw [← cd_mem_compr hX, hσ, cd_ck]
  exact vl_mem_vl

/-- The well-orders of the model. -/
theorem WO.lift {lt : α → α → Prop} (h : WO M lt) : WO (Ext M G) (fun a b : Ck M G α => lt (dn a) (dn b)) where
  df := Df.rel₂ h.df
  irrefl a := h.irrefl _
  trans := h.trans
  tri a b := (h.tri (dn a) (dn b)).imp_right fun h => h.imp_left Ck.ext
  min := by
    intro X hX hne
    let lt' : Fn M (α × α) Prop := ⟨_, h.df⟩
    obtain ⟨S, hm, hS⟩ := exists_name hX
    obtain ⟨⟨a₀⟩, ha₀⟩ := hne
    obtain ⟨p₀, hp₀, h0⟩ := (hS a₀).1 ha₀
    obtain ⟨r, hr, _, a, ha, h'⟩ := hG.out.below hp₀
      (D := fun q => ∃ a, S (a, q) ∧ ∀ b, lt' (b, a) → ∀ r, r ≤ q → ¬ S (b, r)) (by fun_prop) fun q hq => by
        obtain ⟨a, ⟨r, hr, ha⟩, h'⟩ := h.min (p := fun a => ∃ r, r ≤ q ∧ S (a, r)) (by fun_prop) ⟨a₀, q, le_rfl, hm hq h0⟩
        exact ⟨r, hr, a, ha, fun b hb r' hr' hb' => h' b ⟨r', hr'.trans hr, hb'⟩ hb⟩
    refine ⟨up a, (hS a).2 ⟨r, hr, ha⟩, fun b hb hba => ?_⟩
    obtain ⟨p, hp, h2⟩ := (hS (dn b)).1 hb
    obtain ⟨s, _, h3, h4⟩ := hr.dir hp
    exact h' _ hba s h3 (hm h4 h2)

/-- Every set of the extension injects into a type of the model. -/
theorem exists_cover (x : Ext M G) : ∃ D : M, Emb (Ext M G) (El x) (Ck M G (El D)) := by
  obtain ⟨σ, rfl⟩ := vl_surj x
  obtain ⟨D, hD⟩ := dom_ex P σ
  refine ⟨D, ?_⟩
  let R : M → P → Prop := fun π _ => ∃ a : El D, π = Puente.opN P (Puente.ck M P a) a.1
  have hR : Df M (fun z : M × P => R z.1 z.2) := by fun_prop
  have hc : ∀ {π : M} {r : P}, Ch (Puente.nm R) π r ↔ R π r := by
    refine ch_nm hR (Puente.img (fun a : El D => Puente.opN P (Puente.ck M P a) a.1)) ?_
    rintro _ _ ⟨a, rfl⟩
    exact (mem_img (by fun_prop)).2 ⟨a, rfl⟩
  have hm : ∀ (y : Ext M G) (a : Ck M G (El D)), pr (cd a) y ε vl G (Puente.nm R) ↔ y = vl G (dn a).1 := fun y a => by
    rw [mem_vl]
    constructor
    · rintro ⟨π, r, h1, _, h2⟩
      obtain ⟨b, rfl⟩ := hc.1 h1
      rw [← pr_vl] at h2
      obtain ⟨h3, h4⟩ := pr_inj.1 h2
      rw [h4, ck_inj (P := P) (a := dn a) (b := b) h3]
    · rintro rfl
      obtain ⟨p, hp⟩ := Gm.ne G
      exact ⟨_, p, hc.2 ⟨dn a, rfl⟩, hp, pr_vl (Puente.ck M P (dn a)) _⟩
  obtain ⟨f, hf, hf'⟩ := choice (M := Ext M G) (α := El (vl G σ)) (β := Ck M G (El D))
    (R := fun y a => pr (cd a) y.1 ε vl G (Puente.nm R)) (by fun_prop) (fun y => by
      obtain ⟨ρ, r, h1, _, h2⟩ := mem_vl.1 y.2
      exact ⟨up ⟨ρ, (hD ρ).2 ⟨r, h1⟩⟩, (hm _ _).2 h2⟩)
  exact ⟨f, hf, fun y z h => Subtype.ext (by rw [(hm _ _).1 (hf' y), (hm _ _).1 (hf' z), h])⟩

/-- The natural numbers of the model are not more than those of the extension. -/
theorem ck_om : Emb (Ext M G) (Ck M G (Om M)) (Om (Ext M G)) := by
  have h2 := numN_df (M := M) (P := P)
  let R : M → P → Prop := fun π _ => ∃ n : Om M, π = Puente.opN P (Puente.ck M P n) (numN M P n)
  have hR : Df M (fun z : M × P => R z.1 z.2) := by fun_prop
  have hc : ∀ {π : M} {r : P}, Ch (Puente.nm R) π r ↔ R π r := by
    refine ch_nm hR (Puente.img (fun n : Om M => Puente.opN P (Puente.ck M P n) (numN M P n))) ?_
    rintro _ _ ⟨a, rfl⟩
    exact (mem_img (by fun_prop)).2 ⟨a, rfl⟩
  have hm : ∀ (n : Ck M G (Om M)) (k : Om (Ext M G)), pr (cd n) (cd k) ε vl G (Puente.nm R) ↔
      k = ⟨vl G (numN M P (dn n)), vl_num_mem _⟩ := fun n k => by
    rw [mem_vl]
    constructor
    · rintro ⟨π, r, h1, _, h2⟩
      obtain ⟨b, rfl⟩ := hc.1 h1
      rw [← pr_vl] at h2
      obtain ⟨h3, h4⟩ := pr_inj.1 h2
      refine Subtype.ext ?_
      change (cd k : Ext M G) = _
      rw [h4, ck_inj (P := P) (a := dn n) (b := b) h3]
    · rintro rfl
      obtain ⟨p, hp⟩ := Gm.ne G
      exact ⟨_, p, hc.2 ⟨dn n, rfl⟩, hp, pr_vl (Puente.ck M P (dn n)) (numN M P (dn n))⟩
  refine ⟨fun n => ⟨vl G (numN M P (dn n)), vl_num_mem _⟩, Df.of_unique (p := fun n k => pr (cd n) (cd k) ε vl G (Puente.nm R))
    (by fun_prop) hm, fun n m h => Ck.ext (vl_num_inj (congrArg (fun k : Om (Ext M G) => k.1) h))⟩

end
end Puente
