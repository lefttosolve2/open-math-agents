import Mathlib

/-!
# Banach test spaces and the tempered distributions

Source https://mathoverflow.net/questions/146752 (Mathias R).
Lozio

Consider real scalar distributions on a nonzero finite-dimensional
Euclidean space. Containment here means agreement on smooth compactly
supported tests. We require continuity of the canonical inclusion
of those tests into the proposed test space for the usual test function
topology.
This includes the weighted finite-order completions in the question
for positive continuous weights.

No single Banach space works. In fact for *any* continuous linear map
from the ordinary test functions to a normed space, the transpose misses
tempered distributions of arbitrarily high order supported at the origin.
We specify each witness as a linear functional of one homogeneous jet.
For the family of Banach spaces suggested in the question, we give the
positive result as well. For each n use the completion of the smooth
compactly supported tests in the maximum over i ≤ n of the sup norm
of the ith derivative times exp(2‖x‖). We use the operator norm of the
total derivative, equivalent in finite dimension to the maximum over
the partials. Membership in the dual of this completion is expressed
by the defining bound on test functions. Their union strictly contains
the tempered distributions. An explicit extra distribution is a sum
of point masses with exponentially growing weights along any unit ray.
-/

namespace OMA.S_mo_146752

open TopologicalSpace
open scoped Distributions SchwartzMap ContDiff BoundedContinuousFunction

abbrev Tests (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓓((⊤ : Opens E), ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def schwartz (f : Tests E) : 𝓢(E, ℝ) :=
  f.hasCompactSupport.toSchwartzMap f.contDiff

def Obstruction (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (j : Tests V →L[ℝ] B) (N : ℕ),
    ∃ (m : ℕ) (u : (V [×m]→L[ℝ] ℝ) →L[ℝ] ℝ) (T : 𝓢(V, ℝ) →L[ℝ] ℝ),
      N ≤ m ∧ ‖u‖ = 1 ∧
      (∀ f, T f = u (iteratedFDeriv ℝ m f 0)) ∧
      ¬ ∃ U : B →L[ℝ] ℝ, ∀ f, U (j f) = T (schwartz f)

/-- The order-n weighted test norm is at most M. -/
def Controlled (n : ℕ) (f : Tests E) (M : ℝ) : Prop :=
  ∀ i ≤ n, ∀ x : E, Real.exp (2 * ‖x‖) * ‖iteratedFDeriv ℝ i f x‖ ≤ M

/-- Boundedness in this norm, tested on the dense subspace of test functions. -/
def Weighted (n : ℕ) (L : Tests E → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Tests E) (M : ℝ), 0 ≤ M → Controlled n f M → ‖L f‖ ≤ C * M

def Scale (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  (∀ T : 𝓢(V, ℝ) →L[ℝ] ℝ, ∃ (n : ℕ) (L : Tests V →L[ℝ] ℝ),
    Weighted n L ∧ ∀ f, L f = T (schwartz f)) ∧
  (∀ v : V, ‖v‖ = 1 → ∃ L : Tests V →L[ℝ] ℝ,
    (∀ f, HasSum (fun k : ℕ => Real.exp k * f ((k:ℝ) • v)) (L f)) ∧
    Weighted 0 L ∧ ¬ ∃ T : 𝓢(V, ℝ) →L[ℝ] ℝ, ∀ f, T (schwartz f) = L f)

/-- A Banach space containing the weighted jets. The test space
completion is the closure of their range. -/
abbrev Jets (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) :=
  (i : Fin (n+1)) → V →ᵇ (V [×i.val]→L[ℝ] ℝ)

/-- The weighted bounds correspond exactly to restrictions of Banach
dual functionals. Every such restriction is a distribution. -/
def Models (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∀ n : ℕ, CompleteSpace (Jets V n) ∧
    ∃ j : Tests V →L[ℝ] Jets V n, Function.Injective j ∧
      (∀ f i x, j f i x = Real.exp (2 * ‖x‖) • iteratedFDeriv ℝ i.val f x) ∧
      (∀ f M, 0 ≤ M → (‖j f‖ ≤ M ↔ Controlled n f M)) ∧
      (∀ L : Tests V →ₗ[ℝ] ℝ, Weighted n L ↔
        ∃ U : Jets V n →L[ℝ] ℝ, ∀ f, U (j f) = L f)

theorem main : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V], Obstruction V ∧ Models V ∧ Scale V := by
  sorry

end OMA.S_mo_146752
