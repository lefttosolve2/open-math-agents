import Mathlib

/-!
# A smooth cutoff of the identity with a derivative bound
Source: https://mathoverflow.net/questions/81802
-/

namespace OMA.S_mo_81802

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def axis (i : Fin 3) : E := PiLp.single 2 i (1 : ℝ)

noncomputable def diagDeriv (g : E → E) (i : Fin 3) (x : E) : ℝ :=
  EuclideanSpace.proj i ((fderiv ℝ g x) (axis i))

theorem main : ¬ ∃ (g : E → E) (C : ℝ), 0 < C ∧ ContDiff ℝ ⊤ g ∧
    (∀ x, ‖x‖ ≤ 1 → g x = 0) ∧ (∀ x, 2 ≤ ‖x‖ → g x = x) ∧
    (∀ (x : E) (j : Fin 3),
      (∑ k : Fin 3, |fderiv ℝ (diagDeriv g k) x (axis j)|) ≤
        C * ∑ i : Fin 3, |diagDeriv g i x|) := by sorry

end OMA.S_mo_81802
