import Mathlib

/-!
# Asymptotic spectrum of a complex Sturm-Liouville operator

Source: https://mathoverflow.net/questions/481881
Credit: Sudharsan Rajendiran

For ε > 0 let L_ε f = ε² f'' + i V f on [0,1] with Neumann conditions f'(0) = f'(1) = 0,
where V = 1 on [0, 1/2) and V = -1 on [1/2, 1]. Its spectrum consists of eigenvalues λ_j(ε),
all with negative real part. With L(ε) = sup_j Re λ_j(ε) ≤ 0, the asker asks whether
L(ε) → 0 as ε → 0, and reports that numerical simulations suggest it is true. We state this
expected positive answer.

Formalization conventions:
* L_ε has compact resolvent, so its spectrum is the set of its eigenvalues. Since V jumps at 1/2,
  an eigenfunction is a C¹ function f satisfying ε² f'' + i V f = λ f away from x = 1/2.
  On each half-interval the equation has constant coefficients, so such an f extends to a C¹
  function on ℝ; we therefore quantify over f : ℝ → ℂ with ContDiff ℝ 1 f, require the equation
  (as HasDerivAt of f') at every x ∈ (0,1) with x ≠ 1/2, Neumann conditions f'(0) = f'(1) = 0,
  and that f does not vanish identically on [0,1].
* L(ε) is the supremum (sSup in ℝ) of the real parts of the eigenvalues; the limit is taken as
  ε → 0 from the right.
-/

namespace OMA.S_mo_481881

/-- The potential V: 1 on [0, 1/2), -1 elsewhere (only its values on [0,1] matter). -/
noncomputable def V (x : ℝ) : ℝ :=
  if x < 1 / 2 then 1 else -1

/-- λ is an eigenvalue of L_ε f = ε² f'' + i V f on [0,1] with Neumann boundary conditions. -/
def IsEigen (ε : ℝ) (lam : ℂ) : Prop :=
  ∃ f : ℝ → ℂ, ContDiff ℝ 1 f ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, x ≠ 1 / 2 →
      HasDerivAt (deriv f) ((lam - Complex.I * (V x : ℂ)) * f x / ((ε : ℂ) ^ 2)) x) ∧
    deriv f 0 = 0 ∧ deriv f 1 = 0 ∧
    ∃ x ∈ Set.Icc (0 : ℝ) 1, f x ≠ 0

/-- L(ε) = sup of the real parts of the eigenvalues of L_ε. -/
noncomputable def Lsup (ε : ℝ) : ℝ :=
  sSup ((fun lam : ℂ => lam.re) '' {lam | IsEigen ε lam})

theorem main :
    Filter.Tendsto Lsup (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  sorry

end OMA.S_mo_481881
