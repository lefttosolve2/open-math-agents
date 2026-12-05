import OMAStatements.S_mo_22687
import Mathlib

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_22687

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_22687.main) := by
  intro every
  have derivative (x : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
    simpa [Pi.pow_def, id_def] using (hasDerivAt_id x).pow 2
  have bound (x y : ℝ) : |2*x-2*y| ≤ 2*|x-y| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have failure := every (fun t => t^2) (fun t => 2*t) derivative
    ⟨0, sq_nonneg⟩ ⟨2, by norm_num, bound⟩ (1/4) (3/4) 1 (1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [StrongWolfe]) (-(1/2))
  norm_num [StrongWolfe] at failure
