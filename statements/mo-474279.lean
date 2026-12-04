import Mathlib

/-!
# Comparing unitaries which are perturbatively close

Source: https://mathoverflow.net/questions/474279
Credit: @bufoproover

Let H₀ and H₁ be Hermitian operators on a complex Hilbert space. Here
Hermitian means an everywhere-defined bounded self-adjoint complex-linear
operator. Write U_H(t) = exp(−itH), using the Banach algebra exponential
of bounded operators, with multiplication given by composition. Define
T₁(t) to be the integral from 0 to t of
U_H₀(t − s) (H₁ − H₀) U_H₀(s) with respect to s, with no scalar prefactor.
This is an oriented Bochner integral with respect to Lebesgue measure,
so for negative t it is the negative of the integral from t to 0.

Does the supremum of ‖U_H₀(t) − U_H₁(t)‖ over real t with |t| < 1 never
exceed C times the supremum of ‖T₁(t)‖ over the same times, for some real
constant C independent of the Hilbert space and the two operators? Both
norms are operator norms and both suprema are real. The conjectured
answer is no: there is no such constant.
-/

namespace OMA.S_mo_474279

open MeasureTheory

noncomputable def evolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (H : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)

noncomputable def firstTerm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (H₀ H₁ : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  ∫ s in (0 : ℝ)..t, evolution H₀ (t - s) * (H₁ - H₀) * evolution H₀ s

theorem main :
    ¬ ∃ C : ℝ,
      ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        [CompleteSpace E] (H₀ H₁ : E →L[ℂ] E),
        IsSelfAdjoint H₀ → IsSelfAdjoint H₁ →
          sSup ((fun t : ℝ => ‖evolution H₀ t - evolution H₁ t‖) ''
              {t : ℝ | |t| < 1}) ≤
            C * sSup ((fun t : ℝ => ‖firstTerm H₀ H₁ t‖) ''
              {t : ℝ | |t| < 1}) := by
  sorry

end OMA.S_mo_474279
