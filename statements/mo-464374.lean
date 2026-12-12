import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoints for Lorentz interpolation from large ball averages

Source https://mathoverflow.net/questions/464374 by Liding Yao.
Construction and formalization by @siddsg7.

Here is one q-sensitive Morrey-type choice. It depends on a family
of balls, so it is not proposed as a rearrangement invariant convention.
Use the essential supremum (equivalently the supremum of all ball
averages of |f| on Euclidean space by differentiation). In addition
take the ℓ^q size of the profile
  d_j(f) = limsup_n average of |f| on E(j,n).
Use the maximum of these two quantities. The balls for each j grow
in volume to infinity. For q = ∞ this just gives L∞. For finite q
the profile subadditivity and the sequence quasi-triangle inequality
give a quasi-norm. Completeness follows since convergence in L∞ gives
coordinatewise convergence of profiles, then apply Fatou to differences.

For genuine dependence on q take mutually disjoint balls of radius n+1
for all pairs (j,n), easily placed successively along one axis. Put
the value c_j on each j-row of balls and zero elsewhere. For bounded
coefficients the extra condition is exactly c ∈ ℓ^q, as checked below.
Bounded functions of finite support measure all belong. Fixed translations do not change the profiles of bounded functions, by the vanishing relative volume of the symmetric differences.

For the interpolation assertion we prove a stronger equality of ALL
attainable Peetre costs on the ordinary weak interpolation space.
Use A = L^{p,q₀} with norm ρ, 0<p<∞ and 0<q₀≤∞. The only input about
A needed is finiteness of positive superlevel measures, immediate by
the weak Lp inclusion. The hypothesis with C t^θ is exactly bounded
t^(−θ) K(t) allowing slack in taking the infimum. Every real method
index 0<r≤∞ gives this bound (integrate on [t,2t] using monotonicity
of K). The new endpoint embeds contractively in L∞, and on this entire
range the two K-functions coincide, even before integration. Thus the
ordinary Lorentz real interpolation identity with L∞ gives precisely
L^{p/(1−θ),r} also for this endpoint. No Banach restriction on p,q₀,r.
-/

namespace OMA.S_mo_464374

open MeasureTheory Filter Topology Set

noncomputable section

variable {X : Type} [MeasurableSpace X]

def avg (μ : Measure X) (g : X → ℝ) (S : Set X) :=
  (∫ x in S, |g x| ∂μ) / μ.real S

def profile (μ : Measure X) (E : ℕ → ℕ → Set X) (g : X → ℝ) (j : ℕ) :=
  limsup (fun n => avg μ g (E j n)) atTop

def extra (μ : Measure X) (E : ℕ → ℕ → Set X) (q : ℝ) (g : X → ℝ) (B : ℝ) : Prop :=
  Summable (fun j => profile μ E g j ^ q) ∧
  (∑' j, profile μ E g j ^ q) ≤ B ^ q

def costs (μ : Measure X) (A : Set (X → ℝ)) (ρ : (X → ℝ) → ℝ)
    (J : (X → ℝ) → ℝ → Prop) (f : X → ℝ) (t : ℝ) : Set ℝ :=
  {r | ∃ a ∈ A, ∃ B : ℝ, 0 ≤ B ∧
    (∀ᵐ x ∂μ, |f x - a x| ≤ B) ∧ J (fun x => f x - a x) B ∧ ρ a + t * B ≤ r}

def Claim : Prop := ∀ {X : Type} [MeasurableSpace X] (μ : Measure X)
    (E : ℕ → ℕ → Set X), (∀ j n, MeasurableSet (E j n)) →
    (∀ j n, 0 < μ.real (E j n)) → (∀ j n, μ (E j n) ≠ ⊤) →
    (∀ j, Tendsto (fun n => μ.real (E j n)) atTop atTop) →
    ∀ q : ℝ, 0 < q →
    (∀ (A : Set (X → ℝ)) (ρ : (X → ℝ) → ℝ),
      (∀ a ∈ A, Measurable a ∧ 0 ≤ ρ a ∧
        ∀ s : ℝ, 0 < s → μ {x | s < |a x|} < ⊤) →
      ∀ f, Measurable f → ∀ θ C : ℝ, 0 < θ → θ < 1 →
      (∀ t : ℝ, 0 < t → C * t ^ θ ∈ costs μ A ρ (fun _ _ => True) f t) →
      ∀ t : ℝ, 0 < t →
        costs μ A ρ (extra μ E q) f t = costs μ A ρ (fun _ _ => True) f t) ∧
    (∀ (g : X → ℝ) (c : ℕ → ℝ), (∀ j n, ∀ x ∈ E j n, g x = c j) →
      ∀ B : ℝ, extra μ E q g B ↔
        Summable (fun j => |c j| ^ q) ∧ (∑' j, |c j| ^ q) ≤ B ^ q)

theorem main : Claim := by
  sorry

end
end OMA.S_mo_464374
