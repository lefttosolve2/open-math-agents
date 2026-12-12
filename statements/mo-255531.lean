import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Sharp failure exponent for the lower Gram edge with sub-exponential columns

Source: https://mathoverflow.net/questions/255531
Credit: mohi (question), @siddsg7 (comparison and construction).
References: Vershynin, Introduction to the non-asymptotic analysis of
random matrices, Theorem 5.58, https://arxiv.org/abs/1011.3027 .
For positive RIP bounds see Adamczak et al., https://arxiv.org/abs/0904.4723 .

Can the lower-edge probability scale of Theorem 5.58 hold for uniformly
sub-exponential columns? No, even for two i.i.d. centered isotropic
columns of deterministic length √d, with d=m². A fixed fractional drop
in the minimum singular value under that theorem would have probability
at most C exp(−c d) for all large d. We exhibit finite laws with actual
singularity probability at least exp(−8√d), beating every such bound.

The normalization is uniform: E exp(⟨u,X⟩) ≤ exp(1/2)+1 for every unit
vector u, also for −u. This gives a dimension-free ψ₁ bound by adding
the two estimates and rescaling. The model uses independent signs most
of the time and signed coordinate axes with total mass exp(−√d).

We also give a matching upper bound in exponential order at a fixed
fractional drop for all finite laws with this normalization and two
columns. The event is defined by the Rayleigh quotient for the Gram
matrix. The double sum is exactly the independent product probability.
-/

namespace OMA.S_mo_255531
open Real Finset
noncomputable section
open scoped Classical

abbrev Vec (m : ℕ) := Fin (m*m) → ℝ

def dot {m : ℕ} (x y : Vec m) : ℝ := ∑ i, x i * y i

structure Law (m : ℕ) (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  X : Ω → Vec m
  nonneg : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  fixed : ∀ a, dot (X a) (X a) = (m : ℝ)^2
  center : ∀ i, ∑ a, w a * X a i = 0
  iso : ∀ i j, ∑ a, w a * (X a i * X a j) = if i = j then 1 else 0
  mgf : ∀ u : Vec m, dot u u = 1 →
    ∑ a, w a * exp (dot u (X a)) ≤ exp (1/2) + 1

def Bad {m : ℕ} (t : ℝ) (x y : Vec m) : Prop :=
  ∃ a b : ℝ, 0 < a^2+b^2 ∧
    ∑ i, (a*x i + b*y i)^2 ≤ ((m : ℝ)^2-t)*(a^2+b^2)

def risk {m : ℕ} {Ω : Type} [Fintype Ω] (L : Law m Ω) (t : ℝ) : ℝ :=
  ∑ i, L.w i * ∑ j, L.w j * (if Bad t (L.X i) (L.X j) then 1 else 0)

def Claim : Prop :=
  (∀ m : ℕ, 2 ≤ m → ∀ (Ω : Type) [Fintype Ω] (L : Law m Ω) (t : ℝ),
    risk L t ≤ 2 * (exp (1/2)+1) * exp (-t/m)) ∧
  (∀ m : ℕ, 2 ≤ m → ∃ (Ω : Type) (_ : Fintype Ω) (L : Law m Ω),
    exp (-8*(m : ℝ)) ≤ risk L ((m : ℝ)^2)) ∧
  ∀ C c : ℝ, 0 < C → 0 < c → ∀ N : ℕ,
    ∃ m : ℕ, 2 ≤ m ∧ N ≤ m ∧ ∃ (Ω : Type) (_ : Fintype Ω) (L : Law m Ω),
      C * exp (-c*(m : ℝ)^2) < risk L ((m : ℝ)^2)

theorem main : Claim := by
  sorry
end
end OMA.S_mo_255531
