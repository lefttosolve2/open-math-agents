import OMAStatements.S_arxiv_2501_00344
import Mathlib

/-!
With ν = nu τ > 0 and u x = (3/2) x + ν ^ (3/2) > 0 for x ≥ 0, the profile is u ^ (2/3) - ν.
At 0 it is (ν ^ (3/2)) ^ (2/3) - ν = 0. Its derivative is (3/2)(2/3) u ^ (-1/3), and
1 / sqrt (ν + profile) = 1 / sqrt (u ^ (2/3)) = u ^ (-1/3).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00344.main := by
  intro τ _
  have key : ∀ ν : ℝ, 0 < ν → (((3 / 2 : ℝ) * 0 + ν ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) - ν = 0) ∧
      ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun y => ((3 / 2 : ℝ) * y + ν ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) - ν)
        (1 / Real.sqrt (ν + (((3 / 2 : ℝ) * x + ν ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) - ν))) x := by
    intro ν hν
    have hp : 0 < ν ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hν _
    refine ⟨?_, fun x hx => ?_⟩
    · rw [mul_zero, zero_add, ← Real.rpow_mul hν.le]
      norm_num
    · have hu : 0 < (3 / 2 : ℝ) * x + ν ^ (3 / 2 : ℝ) :=
        add_pos_of_nonneg_of_pos (by positivity) hp
      have hd := ((((hasDerivAt_id' x).const_mul (3 / 2 : ℝ)).add_const
        (ν ^ (3 / 2 : ℝ))).rpow_const (p := (2 / 3 : ℝ)) (Or.inl hu.ne')).sub_const ν
      refine hd.congr_deriv ?_
      have e : ν + (((3 / 2 : ℝ) * x + ν ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) - ν) =
          ((3 / 2 : ℝ) * x + ν ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by ring
      have e1 : -((2 / 3 : ℝ) * (1 / 2)) = 2 / 3 - 1 := by norm_num
      rw [e, Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le, one_div, ← Real.rpow_neg hu.le, e1]
      ring
  have hmax : (0 : ℝ) < max 1 (Real.log τ) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hν : 0 < OMA.S_arxiv_2501_00344.nu τ :=
    one_div_pos.mpr (Real.rpow_pos_of_pos hmax _)
  exact key _ hν
