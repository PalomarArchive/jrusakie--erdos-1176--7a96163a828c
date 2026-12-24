import Init

/- Check for problem 1176, written by OpenAI Codex (GPT-6.3-Astra).
   No import of the forcing development or Mathlib. Smaller means stronger. -/
namespace PrefixTests
universe u v
variable {P : Type u} {Q : Type v}

def Hit {T : Type u} (le : T → T → Prop) (Z : T → Prop) (p : T) : Prop :=
  ∃ r, le r p ∧ Z r

def Test {T : Type u} (le : T → T → Prop) (Z : T → Prop) (p : T) : Bool → Prop
  | false => ¬ Hit le Z p
  | true => ∀ r, le r p → Hit le Z r

structure Projection (L : P → P → Prop) (B : Q → Q → Prop)
    (π : P → Q) (ι : Q → P) : Prop where
  trans : ∀ {x y z}, L x y → L y z → L x z
  transB : ∀ {x y z}, B x y → B y z → B x z
  mono : ∀ {r p}, L r p → B (π r) (π p)
  restrict : ∀ {p s}, L p (ι s) ↔ B (π p) s
  fill : ∀ {p y}, B y (π p) → ∃ t, L t p ∧ B (π t) y

/-- S consists of positive prefix witnesses and is predense among positives.
    A maximal antichain inside Z whose members lie in the prefix suffices. -/
structure Witnesses (L : P → P → Prop) (ι : Q → P) (Z : P → Prop) (S : Q → Prop) : Prop where
  sound : ∀ s, S s → Z (ι s)
  predense : ∀ r, Z r → ∃ s, S s ∧ ∃ t, L t r ∧ L t (ι s)

def Cones (B : Q → Q → Prop) (S : Q → Prop) (y : Q) : Prop :=
  ∃ s, S s ∧ B y s

variable {L : P → P → Prop} {B : Q → Q → Prop} {π : P → Q} {ι : Q → P}
  {Z : P → Prop} {S : Q → Prop}
  (proj : Projection L B π ι) (wit : Witnesses L ι Z S)
  (down : ∀ r t, Z r → L t r → Z t)
include proj wit down

theorem hit_iff (p : P) : Hit L Z p ↔ Hit B (Cones B S) (π p) := by
  constructor
  · rintro ⟨r, hr, hz⟩
    obtain ⟨s, hs, t, ht, hts⟩ := wit.predense r hz
    exact ⟨π t, proj.mono (proj.trans ht hr), s, hs, proj.restrict.mp hts⟩
  · rintro ⟨y, hy, s, hs, hys⟩
    obtain ⟨t, ht, hty⟩ := proj.fill hy
    exact ⟨t, ht, down _ _ (wit.sound s hs) (proj.restrict.mpr (proj.transB hty hys))⟩

theorem test_iff (p : P) (bit : Bool) :
    Test L Z p bit ↔ Test B (Cones B S) (π p) bit := by
  cases bit with
  | false => exact not_congr (hit_iff proj wit down p)
  | true =>
    constructor
    · intro h y hy
      obtain ⟨t, ht, hty⟩ := proj.fill hy
      obtain ⟨z, hz, hS⟩ := (hit_iff proj wit down t).mp (h t ht)
      exact ⟨z, proj.transB hz hty, hS⟩
    · intro h r hr
      exact (hit_iff proj wit down r).mpr (h (π r) (proj.mono hr))

#print axioms hit_iff
#print axioms test_iff
end PrefixTests
