import OMAReductions.R_wp_sphere_packing_R1_H3_R1_H1_R1
namespace E6Grid

/-- Squaring eliminates the square root of three from the grid certificate. -/
theorem threshold_iff (A t M K : ℕ) (ht : 0<t) :
    192*(A*t*(M+3)^6)^2 ≤ ((t+1)*K^6)^2 ↔
    (A:ℝ)*(Real.pi^3/6) ≤
      (Real.pi^3/(48*Real.sqrt 3))*(1+1/(t:ℝ))*((K:ℝ)/((M:ℝ)+3))^6 := by
  have hs : 0<Real.sqrt 3 := by positivity
  have hsq := Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))
  have hpi : 0<Real.pi^3 := by positivity
  have ht' : (0:ℝ)<t := by exact_mod_cast ht
  have hm : (0:ℝ)<(M:ℝ)+3 := by positivity
  have eq : ((8*Real.sqrt 3)*((A:ℝ)*t*((M:ℝ)+3)^6))^2 =
      192*((A:ℝ)*t*((M:ℝ)+3)^6)^2 := by rw [mul_pow,mul_pow,hsq]; ring
  have hp : (0:ℝ)≤8*Real.sqrt 3*((A:ℝ)*t*((M:ℝ)+3)^6) := by positivity
  have hq : (0:ℝ)≤((t:ℝ)+1)*(K:ℝ)^6 := by positivity
  have hi : 192*(A*t*(M+3)^6)^2 ≤ ((t+1)*K^6)^2 ↔
      8*Real.sqrt 3*((A:ℝ)*t*((M:ℝ)+3)^6) ≤ ((t:ℝ)+1)*(K:ℝ)^6 := by
    rw [← sq_le_sq₀ hp hq,eq]; norm_cast
  rw [hi]
  constructor <;> intro h
  · field_simp at ⊢
    linarith only [h]
  · field_simp at h
    linarith only [h]

theorem unit_volume :
    (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 1)).toReal =
      Real.pi ^ 3 / 6 := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 6)) = 2 * 3 := by simp
  rw [InnerProductSpace.volume_ball_of_dim_even hd]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  norm_num [Nat.factorial]

end E6Grid
theorem OMA.solution : OMA.R_wp_sphere_packing_R1_H3_R1_H1_R1.H2 := by
  intro A t M K ht
  rw [E6Grid.unit_volume]
  exact E6Grid.threshold_iff A t M K ht
