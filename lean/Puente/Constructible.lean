module

public import Puente.Condensacion

@[expose] public section


/-!
# Models in which every set is constructible satisfy GCH

Audit development (Claude Opus 5.6). `Cst M` says, for the sets of the model, that every set belongs to a
well-ordered transitive set on which membership is given by the rule `Phi`. This is the axiom of constructibility in the
form that is used here.
-/

namespace Puente
open OAI.PartitionConsistency

/-- `D` is a transitive set, well-ordered by `r`, on which membership is given by the rule. It contains `a`, and all the
sets of elements less than `a`. -/
structure Stage {M : Type} [SetModel M] (D r a : M) : Prop where
  mem : a ε D
  tr : ∀ x, x ε D → ∀ y, y ε x → y ε D
  wo : WO M (fun x y : El D => pr x.1 y.1 ε r)
  spec : ∀ x y : El D, x.1 ε y.1 ↔ pr x.1 y.1 ε r ∧
    Phi (fun z : El D => pr z.1 y.1 ε r) (fun u w => pr u.1 w.1 ε r) (fun u w => u.1 ε w.1) x
  pow : ∀ s, (∀ x, x ε s → x ε D ∧ pr x a ε r) → s ε D

/-- **Constructibility.** -/
def Cst (M : Type) [SetModel M] : Prop := ∀ a : M, ∃ D r : M, Stage D r a

/-- **GCH.** -/
theorem gch_of_cst {M : Type} [SetModel M] (hM : Cst M) : Gch M := by
  intro α β _ _ _ _ hα hαβ _
  obtain ⟨D, r, hS⟩ := hM (all M α)
  let _ : LinearOrder (El D) := hS.wo.lin
  have : IWO M (El D) := hS.wo.iwo
  have ltd : ∀ {x y : El D}, x < y ↔ pr x.1 y.1 ε r := Iff.rfl
  let a : El D := ⟨all M α, hS.mem⟩
  have hαa : ∀ i : α, ∃ h : (cd i : M) ε D, (⟨cd i, h⟩ : El D) < a := fun i =>
    ⟨hS.tr _ hS.mem _ (mem_all i), ((hS.spec ⟨cd i, hS.tr _ hS.mem _ (mem_all i)⟩ a).1 (mem_all i)).1⟩
  -- the least segment that is not less than `α`
  let p : El D → Prop := fun m => ∃ f : Fn M α (El D), (∀ i i', f i = f i' → i = i') ∧ ∀ i, f i < m
  have hpd : Df M p := by simp only [p]; fun_prop
  have hpa : p a := ⟨⟨fun i => ⟨cd i, (hαa i).1⟩, by fun_prop⟩, fun i i' h => cd_inj.1 (congrArg Subtype.val h),
    fun i => (hαa i).2⟩
  obtain ⟨m, hm, hmin⟩ := IWO.min (M := M) hpd ⟨a, hpa⟩
  have hma : m ≤ a := hmin a hpa
  have h1 : Emb M α {x : El D // x < m} := by
    obtain ⟨f, hf, hf'⟩ := hm
    exact ⟨fun i => ⟨f i, hf' i⟩, by fun_prop, fun i i' h => hf i i' (congrArg Subtype.val h)⟩
  obtain ⟨n₀, _, _⟩ := id hα
  obtain ⟨b₀, _, _⟩ := id hαβ
  have h2 : Emb M {x : El D // x < m} α := by
    rcases cmp (IWO.wo (M := M) (α := {x : El D // x < m})) (n₀ Om.zero) with h | ⟨c, g, hg, hg', hc⟩
    · exact h
    · have h3 : p c.1 := ⟨⟨fun i => (g i).1, by fun_prop⟩, fun i i' h => hg' (Subtype.ext h), fun i => hc i⟩
      exact absurd (hmin _ h3) (not_le.2 c.2)
  -- the sets of elements less than `m`
  have hcm : ∀ (S : Fn M {x : El D // x < m} Prop) x, x ε compr S ↔ ∃ i, x = cd i ∧ S i := fun S x => mem_compr S.df
  have hc : ∀ S : Fn M {x : El D // x < m} Prop, compr S ε D := fun S => hS.pow _ fun x hx => by
    obtain ⟨i, rfl, _⟩ := (hcm S x).1 hx
    exact ⟨i.1.2, i.2.trans_le hma⟩
  let e : Fn M {x : El D // x < m} Prop → El D := fun S => ⟨compr S, hc S⟩
  have he : Df M e := Df.subMk (Df.compr (p := fun (S : Fn M {x : El D // x < m} Prop) i => S i) (by fun_prop)) _
  have he' : Function.Injective e := fun S S' h => Fn.ext' fun i => propext (by
    have h : compr (M := M) S = compr S' := congrArg Subtype.val h
    rw [← cd_mem_compr S.df, h, cd_mem_compr S'.df])
  have h4 : ∀ S, Emb M {x : El D // x < e S} α := fun S => by
    refine (condensation (M := M) (T := El D) (E := fun x y => x.1 ε y.1) (by fun_prop) hS.spec (fun x y h => ?_)
      (hα.trans h1) (σ := e S) fun x hx => ?_).trans h2
    · refine Subtype.ext (set_ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
      · exact (h ⟨z, hS.tr _ x.2 _ hz⟩).1 hz
      · exact (h ⟨z, hS.tr _ y.2 _ hz⟩).2 hz
    · obtain ⟨i, h5, _⟩ := (hcm S x.1).1 hx
      rw [show x = i.1 from Subtype.ext h5]; exact i.2
  -- comparison
  rcases cmp ((IWO.wo (M := M) (α := El D)).pull he he') (b₀ (n₀ Om.zero)) with h | ⟨S, g, hg, hg', h⟩
  · exact Or.inr (h1.pow.trans h)
  · refine Or.inl (Emb.trans ⟨fun b => ⟨e (g b), h b⟩, by fun_prop, fun b b' h5 => ?_⟩ (h4 S))
    exact hg' (he' (congrArg (fun x : {x : El D // x < e S} => x.1) h5))

end Puente
