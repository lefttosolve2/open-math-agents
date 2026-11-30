import OMAStatements.S_mo_212339
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212339.main := by
  intro d α hα
  refine ⟨Real.rpow 4 ((d : ℝ) / 2) * Real.exp (α ^ 2 / 4),
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.exp_pos _), ?_⟩
  intro t ht x y z hxy
  have hbase : 0 < 4 * Real.pi * t :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) ht
  have h4t : 0 < 4 * t := mul_pos (by norm_num) ht
  have h16t : 0 < 4 * (4 * t) := mul_pos (by norm_num) h4t
  have hA :
      Real.rpow 4 (-(d : ℝ) / 2) * Real.rpow 4 ((d : ℝ) / 2) = 1 := by
    calc
      Real.rpow 4 (-(d : ℝ) / 2) * Real.rpow 4 ((d : ℝ) / 2) =
          Real.rpow 4 (-(d : ℝ) / 2 + (d : ℝ) / 2) :=
        (Real.rpow_add (show (0 : ℝ) < 4 by norm_num)
          (-(d : ℝ) / 2) ((d : ℝ) / 2)).symm
      _ = Real.rpow 4 0 := congrArg (Real.rpow 4) (by ring)
      _ = 1 := Real.rpow_zero 4
  have hmul :
      Real.rpow (4 * (4 * Real.pi * t)) (-(d : ℝ) / 2) =
        Real.rpow 4 (-(d : ℝ) / 2) *
          Real.rpow (4 * Real.pi * t) (-(d : ℝ) / 2) :=
    Real.mul_rpow (by norm_num) hbase.le
  have hq :
      Real.rpow 4 ((d : ℝ) / 2) *
          Real.rpow (4 * Real.pi * (4 * t)) (-(d : ℝ) / 2) =
        Real.rpow (4 * Real.pi * t) (-(d : ℝ) / 2) := by
    rw [show 4 * Real.pi * (4 * t) = 4 * (4 * Real.pi * t) by ring, hmul]
    calc
      Real.rpow 4 ((d : ℝ) / 2) *
          (Real.rpow 4 (-(d : ℝ) / 2) *
            Real.rpow (4 * Real.pi * t) (-(d : ℝ) / 2)) =
        (Real.rpow 4 (-(d : ℝ) / 2) * Real.rpow 4 ((d : ℝ) / 2)) *
          Real.rpow (4 * Real.pi * t) (-(d : ℝ) / 2) := by ring
      _ = Real.rpow (4 * Real.pi * t) (-(d : ℝ) / 2) := by
        rw [hA, one_mul]
  have htri : ‖x - z‖ ≤ ‖y - x‖ + ‖y - z‖ := by
    calc
      ‖x - z‖ = ‖(x - y) + (y - z)‖ := by congr 1; abel
      _ ≤ ‖x - y‖ + ‖y - z‖ := norm_add_le _ _
      _ = ‖y - x‖ + ‖y - z‖ := by rw [norm_sub_rev x y]
  have hαsq : 0 < α ^ 2 / 4 := div_pos (pow_pos hα 2) (by norm_num)
  have hexp :
      Real.exp (-(‖y - z‖ ^ 2) / (4 * t)) ≤
        Real.exp (α ^ 2 / 4) * Real.exp (-(‖x - z‖ ^ 2) / (4 * (4 * t))) := by
    have hbound :
        ‖x - z‖ ^ 2 / (4 * (4 * t)) - ‖y - z‖ ^ 2 / (4 * t) ≤ α ^ 2 / 4 := by
      by_cases hcase : 2 * α * Real.sqrt t ≤ ‖x - z‖
      · have hrle : ‖x - z‖ ≤ 2 * ‖y - z‖ := by
          nlinarith [htri, hxy, hcase]
        have hsquare : ‖x - z‖ ^ 2 ≤ 4 * ‖y - z‖ ^ 2 := by
          calc
            ‖x - z‖ ^ 2 = ‖x - z‖ * ‖x - z‖ := by ring
            _ ≤ (2 * ‖y - z‖) * (2 * ‖y - z‖) :=
              mul_self_le_mul_self (norm_nonneg _) hrle
            _ = 4 * ‖y - z‖ ^ 2 := by ring
        have hm := mul_le_mul_of_nonneg_right hsquare ht.le
        have hquot :
            ‖x - z‖ ^ 2 / (4 * (4 * t)) ≤ ‖y - z‖ ^ 2 / (4 * t) := by
          apply (div_le_div_iff₀ h16t h4t).2
          nlinarith [hm]
        calc
          ‖x - z‖ ^ 2 / (4 * (4 * t)) - ‖y - z‖ ^ 2 / (4 * t) ≤ 0 :=
            sub_nonpos.mpr hquot
          _ ≤ α ^ 2 / 4 := hαsq.le
      · have hsmall : ‖x - z‖ < 2 * α * Real.sqrt t := lt_of_not_ge hcase
        have hsqrt : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
        have hsmallSq : ‖x - z‖ ^ 2 < 4 * α ^ 2 * t := by
          calc
            ‖x - z‖ ^ 2 = ‖x - z‖ * ‖x - z‖ := by ring
            _ < (2 * α * Real.sqrt t) * (2 * α * Real.sqrt t) :=
              mul_self_lt_mul_self (norm_nonneg _) hsmall
            _ = 4 * α ^ 2 * (Real.sqrt t) ^ 2 := by ring
            _ = 4 * α ^ 2 * t := by rw [hsqrt]
        have hquot : ‖x - z‖ ^ 2 / (4 * (4 * t)) < α ^ 2 / 4 := by
          rw [div_lt_div_iff₀ h16t (by norm_num)]
          nlinarith [hsmallSq]
        have hsnonneg : 0 ≤ ‖y - z‖ ^ 2 / (4 * t) := by positivity
        calc
          ‖x - z‖ ^ 2 / (4 * (4 * t)) - ‖y - z‖ ^ 2 / (4 * t) ≤
              ‖x - z‖ ^ 2 / (4 * (4 * t)) := sub_le_self _ hsnonneg
          _ ≤ α ^ 2 / 4 := hquot.le
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      -(‖y - z‖ ^ 2) / (4 * t) =
          (‖x - z‖ ^ 2 / (4 * (4 * t)) - ‖y - z‖ ^ 2 / (4 * t)) -
            ‖x - z‖ ^ 2 / (4 * (4 * t)) := by ring
      _ ≤ α ^ 2 / 4 - ‖x - z‖ ^ 2 / (4 * (4 * t)) :=
        sub_le_sub_right hbound _
      _ = α ^ 2 / 4 + -(‖x - z‖ ^ 2) / (4 * (4 * t)) := by ring
  have hpref : 0 ≤ Real.rpow (4 * Real.pi * t) (-(d : ℝ) / 2) :=
    (Real.rpow_pos_of_pos hbase _).le
  unfold OMA.S_mo_212339.heatKernel
  calc
    Real.rpow (4 * Real.pi * t) (-(d : ℝ) / 2) *
        Real.exp (-(‖y - z‖ ^ 2) / (4 * t)) ≤
      Real.rpow (4 * Real.pi * t) (-(d : ℝ) / 2) *
        (Real.exp (α ^ 2 / 4) * Real.exp (-(‖x - z‖ ^ 2) / (4 * (4 * t)))) :=
      mul_le_mul_of_nonneg_left hexp hpref
    _ = (Real.rpow 4 ((d : ℝ) / 2) *
          Real.rpow (4 * Real.pi * (4 * t)) (-(d : ℝ) / 2)) *
        (Real.exp (α ^ 2 / 4) * Real.exp (-(‖x - z‖ ^ 2) / (4 * (4 * t)))) := by
      rw [hq]
    _ = (Real.rpow 4 ((d : ℝ) / 2) * Real.exp (α ^ 2 / 4)) *
        (Real.rpow (4 * Real.pi * (4 * t)) (-(d : ℝ) / 2) *
          Real.exp (-(‖x - z‖ ^ 2) / (4 * (4 * t)))) := by ring
