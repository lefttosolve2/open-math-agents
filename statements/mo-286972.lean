import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Mixed tensor bracket from a single joint driver
Source: https://mathoverflow.net/questions/286972

Fix a horizon and work on a path on which the bracket identities hold.
Use W=(M,N) in the Hilbert sum E, with its coordinate projections P,R.
Write d[[W]]=C dμ. The upper right block P C R* is the density of
d[[M,N]] (take Φ=I below). Q for M alone cannot specify it: replacing
N=M by N=-M reverses the sign without changing the diagonal brackets.

Use the scalar Itô bracket rule quoted in the question, on W and the
two scalar integrands and their sum. I denotes scalar integration
against W and V the quadratic variation of a real process at the
horizon. The two rows a,b give the projections of Φ·M onto u and N
onto v, respectively (N up to its initial value). We prove that the
mixed bracket, defined by polarization, is the weak operator integral
of Φ P C R*. This determines the tensor bracket also for different
target spaces. As usual the formula is for each fixed test pair a.s.;
one can take simultaneous versions on countable dense families.

For the scalar bracket one needs the same target or an identification:
take K=H and vᵢ=uᵢ an orthonormal basis. We prove the trace formula
with the absolute diagonal integrability condition explicit. In the
usual square-integrable setting it follows by Cauchy-Schwarz for the
two Hilbert-Schmidt rows against C^(1/2). No uniqueness of a bracket
from the martingale property alone is presumed.
-/

open MeasureTheory
open scoped InnerProductSpace InnerProduct ENNReal

namespace OMA.S_mo_286972

noncomputable def cross {L : Type} [Add L] (V : L → ℝ) (x y : L) :=
  (V (x + y) - V x - V y) / 2

theorem main : ∀ {S E U H K L : Type} [MeasurableSpace S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [Add L] (μ : Measure S) (C : S → E →L[ℝ] E) (P : E →L[ℝ] U)
    (R : E →L[ℝ] K) (Φ : S → U →L[ℝ] H) (I : (S → E) → L) (V : L → ℝ),
    let a := fun (u : H) (s : S) => (P†) (((Φ s)†) u)
    let b := fun (v : K) (_ : S) => (R†) v
    let B := fun (u : H) (v : K) (s : S) => ⟪Φ s (P (C s ((R†) v))), u⟫_ℝ
    let energy := fun (h : S → E) (s : S) => ⟪C s (h s), h s⟫_ℝ
    let rule := fun h => Integrable (energy h) μ ∧ V (I h) = ∫ s, energy h s ∂μ
    (∀ s x y, ⟪C s x,y⟫_ℝ = ⟪C s y,x⟫_ℝ) →
    (∀ u v, I (a u + b v) = I (a u) + I (b v)) →
    (∀ u, rule (a u)) → (∀ v, rule (b v)) → (∀ u v, rule (a u + b v)) →
    (∀ u v, Integrable (B u v) μ ∧ cross V (I (a u)) (I (b v)) = ∫ s, B u v s ∂μ) ∧
    ∀ {ι : Type} [Countable ι] (u : ι → H) (v : ι → K),
      (∑' i, ∫⁻ s, ‖B (u i) (v i) s‖ₑ ∂μ) ≠ ∞ →
      (∑' i, cross V (I (a (u i))) (I (b (v i)))) =
        ∫ s, ∑' i, B (u i) (v i) s ∂μ := by
  sorry

end OMA.S_mo_286972
