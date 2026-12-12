import Mathlib

/-!
# Interior regularity of a Bellman equation

Lozio
Source https://mathoverflow.net/questions/457346 by mnmn1993, including
the clarification on countable controls.

The post leaves "regular enough" unspecified. We test smoothness of every
coefficient on a neighborhood of the closed cylinder, uniform boundedness
and uniform ellipticity. No common modulus of continuity of the countable
family is imposed. The question with additional uniform Hölder estimates
on the coefficients is outside this formulation.

We state the negative answer by asking for a counterexample already in
one space dimension with diffusion identically one. Time is translated
by −1/2. All indicated derivatives must exist pointwise and the equation
must hold pointwise. We require Lipschitz data even on the whole closed
cylinder, using the trace of the solution as the prescribed boundary value.
A discontinuous second spatial derivative rules out interior C^(2,1).
-/

namespace OMA.S_mo_457346
open Set
open scoped ContDiff

def Q : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1/2) (1/2)

def JointLip (g : ℝ → ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x t y s : ℝ, (x,t) ∈ Q → (y,s) ∈ Q →
    |g x t - g y s| ≤ K * (|x - y| + |t - s|)

theorem main :
    ∃ (u v w q f : ℝ → ℝ → ℝ) (b : ℕ → ℝ × ℝ → ℝ),
      JointLip f ∧ JointLip u ∧
      (∀ i, ∀ z ∈ Q, ContDiffAt ℝ ∞ (b i) z) ∧
      (∃ C : ℝ, ∀ i, ∀ z ∈ Q, |b i z| ≤ C) ∧
      (∀ x t : ℝ, (x,t) ∈ Q →
        HasDerivAt (fun y => u y t) (v x t) x ∧
        HasDerivAt (fun y => v y t) (w x t) x ∧
        HasDerivAt (u x) (q x t) t ∧
        IsLUB (range (fun i => w x t + b i (x,t) * v x t)) (f x t - q x t)) ∧
      ¬ ContinuousOn (fun z : ℝ × ℝ => w z.1 z.2)
        (Ioo (-1) 1 ×ˢ Ioo (-1/2) (1/2)) := by
  sorry

end OMA.S_mo_457346

