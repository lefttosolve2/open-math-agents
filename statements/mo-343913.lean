import Mathlib

/-!
# Is the inverse of a measurably parametrised family of bijections between standard Borel spaces measurably parametrised?

Source: https://mathoverflow.net/questions/343913
Credit: @Aryan-Poonacha

Is it necessarily the case that the map $(\omega,x) \mapsto f_\omega^{-1}(x)$ is $(\mathcal{F}\otimes\mathcal{B}([0,1]),\mathcal{B}([0,1]))$-measurable?

The real unit interval has its Borel sigma-algebra and the product carries the
product sigma-algebra. The parameter space is arbitrary. This is the only ask.
There was no accepted answer on 2026-11-29. The negative answer and the
counterexample here are this submission's own.

Note (statement audit, 2026-12-05): `main` asserts the negative answer
restricted to `Ω : Type` (Type 0), which is stronger than a bare negative
answer to the MathOverflow question (arbitrary measurable space `Ω`).
Proving `main` answers the question "No" with a small counterexample;
disproving it proves the universal only for Type-0 parameter spaces.
-/

namespace OMA.S_mo_343913

theorem main : ¬ (∀ (Ω : Type) [MeasurableSpace Ω]
    (f : Ω → (Set.Icc (0 : ℝ) 1 ≃ Set.Icc (0 : ℝ) 1)),
    Measurable (fun q : Ω × Set.Icc (0 : ℝ) 1 => f q.1 q.2) →
    Measurable (fun q : Ω × Set.Icc (0 : ℝ) 1 => (f q.1).symm q.2)) := by
  sorry

end OMA.S_mo_343913
