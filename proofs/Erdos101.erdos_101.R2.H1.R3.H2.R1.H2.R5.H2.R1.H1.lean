import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5_H2_R1

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5.H2.R1
-- Credit: @joffewilliam
-- Both weights are nonzero, so the third point has a new first coordinate. Then solve the two
-- relations a + b = 1 and a x0 + b y0 = z0 for the weights.

open EuclideanGeometry
open scoped Classical Affine

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5_H2_R1.H1 := by
  intro x y z hxy a b d hab hz hd
  have h0 : (a : ℝ) * x 0 + (b : ℝ) * y 0 = z 0 := by
    have h := congrArg (fun v : ℝ² => v 0) hz
    simpa using h
  have ha : (a : ℝ) ≠ 0 := Units.ne_zero a
  have hb : (b : ℝ) ≠ 0 := Units.ne_zero b
  have hxz : x 0 ≠ z 0 := by
    intro h
    have m : (b : ℝ) * (y 0 - x 0) = 0 := by
      linear_combination h0 - (x 0) * hab - h
    rcases mul_eq_zero.1 m with k | k
    · exact hb k
    · exact hxy (sub_eq_zero.1 k).symm
  have hyz : y 0 ≠ z 0 := by
    intro h
    have m : (a : ℝ) * (x 0 - y 0) = 0 := by
      linear_combination h0 - (y 0) * hab - h
    rcases mul_eq_zero.1 m with k | k
    · exact ha k
    · exact hxy (sub_eq_zero.1 k)
  have hzy : z 0 - y 0 ≠ 0 := sub_ne_zero.2 hyz.symm
  refine ⟨hxz, hyz, ?_, ?_, ?_, ?_⟩
  · have e : (b : ℝ) • (y -ᵥ x) +ᵥ x = z := by
      rw [← hz]
      refine PiLp.ext fun i => ?_
      simp
      linear_combination (-(x i)) * hab
    have m : (b : ℝ) • (y -ᵥ x) +ᵥ x ∈ line[ℝ, x, y] :=
      vadd_left_mem_affineSpan_pair.2 ⟨_, rfl⟩
    rwa [e] at m
  · rw [eq_div_iff (sub_ne_zero.2 hxy)]
    linear_combination h0 - (y 0) * hab
  · rw [eq_div_iff (sub_ne_zero.2 hxy.symm)]
    linear_combination h0 - (x 0) * hab
  · rw [hd, Units.val_div_eq_div_val, div_eq_div_iff ha hzy]
    linear_combination (z 0) * hab - h0
