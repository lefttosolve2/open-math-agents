import Mathlib

/-!
# Counting diagonal integer points in adelic windows

Maurizio Moreschi asks for a sufficient geometric condition under which
counting diagonal integer vectors in expanding real boxes agrees with
adelic Haar volume up to a relative error tending to zero.
https://mathoverflow.net/questions/314397/counting-lattice-points-in-adelic-spaces

Use ordinary Lebesgue measure at infinity and normalize finite Haar measure
so that the integral finite adeles (the product of all Z_p) have mass one.
Take E = R^m × W, with W in that integral part, of positive Haar measure.
Assume that for every ε>0 the window is contained between two finite
congruence cylinders whose measures differ by less than ε. The reduction
map must reduce every diagonal integer vector coordinatewise modulo q.
The condition only uses congruences, inclusions and Haar measures.

The proof establishes the exact residue counts in translated boxes of
side divisible by q. Inscribed and circumscribed boxes give the density
for any side length, uniformly in the choice of the translated box at
each length. Translation invariance gives each finite quotient fiber
equal mass. A squeeze then proves the result for the whole window.
Finally the actual diagonal integer points in [-B,B]^m are put in
bijection with a box of side 2 floor(B)+1, while the product Haar volume
of the adelic window is (2B)^m times the finite Haar measure of W.

The statement also verifies that any p-adic residue condition at any
prime power supplies such a window and computes its Haar measure. The
general condition permits inner and outer cylinders to vary with ε.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace OMA.S_mo_314397

abbrev Vec (m : ℕ) (A : Type*) := Fin m → A

def proportion {m q : ℕ} (S : Set (Vec m (ZMod q))) : ℝ := Nat.card S / (q:ℝ)^m

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]

def approximable {m : ℕ} (μ : Measure G) (ι : Vec m ℤ → G) (W : Set G) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ (q : ℕ) (_hq : NeZero q) (π : G →+ Vec m (ZMod q))
    (U V : Set (Vec m (ZMod q))),
    (∀ y, MeasurableSet (π ⁻¹' {y})) ∧
    (∀ x, π (ι x) = fun i => (x i : ZMod q)) ∧
    π ⁻¹' U ⊆ W ∧ W ⊆ π ⁻¹' V ∧ μ.real (π ⁻¹' V) - μ.real (π ⁻¹' U) < ε

def cube (m : ℕ) (B : ℝ) : Set (Vec m ℝ) := Icc (fun _ => -B) (fun _ => B)

def points {m : ℕ} {G : Type*} (ι : Vec m ℤ → G) (W : Set G) (B : ℝ) : Set (Vec m ℤ) :=
  (fun x => (fun i => (x i:ℝ),ι x)) ⁻¹' (cube m B ×ˢ W)

local instance primeFact (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

local instance padicMeas (p : ℕ) [Fact p.Prime] : MeasurableSpace ℤ_[p] := borel _
local instance padicBorel (p : ℕ) [Fact p.Prime] : BorelSpace ℤ_[p] := ⟨rfl⟩

/-- The integral finite-adic part of the rational adele space in dimension m. -/
abbrev IntegralPart (m : ℕ) := (p : Nat.Primes) → Vec m ℤ_[p.val]

def diagonal {m : ℕ} (z : Vec m ℤ) : IntegralPart m := fun _ i => (z i : _)

def reduction (m : ℕ) (p : Nat.Primes) (k : ℕ) : IntegralPart m →+ Vec m (ZMod (p.val^k)) where
  toFun x i := PadicInt.toZModPow k (x p i)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem main : ∀ (m : ℕ) (μ : Measure (IntegralPart m)) [IsProbabilityMeasure μ]
    [μ.IsAddLeftInvariant],
    (∀ (W : Set (IntegralPart m)), approximable μ diagonal W → 0<μ.real W →
      Tendsto (fun B : ℝ => |(Nat.card (points diagonal W B):ℝ) -
        ((volume : Measure (Vec m ℝ)).prod μ).real (cube m B ×ˢ W)| /
        ((volume : Measure (Vec m ℝ)).prod μ).real (cube m B ×ˢ W)) atTop (𝓝 0)) ∧
    (∀ (p : Nat.Primes) (k : ℕ) (S : Set (Vec m (ZMod (p.val^k)))),
      approximable μ diagonal ((reduction m p k) ⁻¹' S) ∧
        μ.real ((reduction m p k) ⁻¹' S) = proportion S) := by
  sorry

end OMA.S_mo_314397
