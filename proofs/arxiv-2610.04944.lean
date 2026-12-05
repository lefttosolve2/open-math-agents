import OMAStatements.S_arxiv_2610_04944

-- Problem: Near-Optimal Complexity of Finite-Sum Nonconvex-Strongly-Concave Minimax Optimization
-- Upstream: formal-conjectures statements/arxiv-2610.04944.lean:0 (declaration OMA.S_arxiv_2610_04944.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

namespace OMA.PotProof
open OMA.S_arxiv_2610_04944

noncomputable def f (u : ℝ) : ℝ := u ^ 2 * (u - 1) / (1 + u ^ 2)

theorem hf : Continuous f := by
  unfold f
  exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)

theorem hasD (t : ℝ) : HasDerivAt potential (120 * f t) t := by
  have h := (hf.integral_hasStrictDerivAt 1 t).hasDerivAt.const_mul 120
  exact h

theorem dpot : deriv potential = fun t => 120 * f t := funext fun t => (hasD t).deriv

theorem hasD2 (t : ℝ) : HasDerivAt (fun t => 120 * f t)
    (120 * (1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2)) t := by
  have h1 := (hasDerivAt_pow 2 t).mul ((hasDerivAt_id t).sub_const 1)
  have h2 := (hasDerivAt_pow 2 t).const_add 1
  have h3 := (h1.div h2 (by positivity)).const_mul 120
  have hpos : (1 + t ^ 2) ≠ 0 := by positivity
  refine h3.congr_deriv ?_
  simp only [id, Nat.cast_ofNat, Pi.mul_apply]
  field_simp
  ring

theorem main_aux :
    potential 1 = 0 ∧ potential 0 ≤ 10 ∧ deriv potential 0 = 0 ∧ deriv potential 1 = 0 ∧
    ∀ t : ℝ, 0 ≤ potential t ∧
      HasDerivAt potential (120 * (t ^ 2 * (t - 1) / (1 + t ^ 2))) t ∧
      HasDerivAt (deriv potential)
        (120 * (1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2)) t ∧
      |deriv (deriv potential) t| ≤ 360 := by
  refine ⟨?_, ?_, ?_, ?_, fun t => ⟨?_, hasD t, ?_, ?_⟩⟩
  · simp [potential]
  · have hpoly : ∫ u in (0:ℝ)..1, (u ^ 3 - u ^ 2) = -1 / 12 := by
      rw [intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_pow 3)
        (intervalIntegral.intervalIntegrable_pow 2)]
      simp [integral_pow]
      norm_num
    have hle : ∫ u in (0:ℝ)..1, (u ^ 3 - u ^ 2) ≤ ∫ u in (0:ℝ)..1, f u := by
      apply intervalIntegral.integral_mono_on zero_le_one
      · exact (by fun_prop : Continuous fun u : ℝ => u ^ 3 - u ^ 2).intervalIntegrable 0 1
      · exact hf.intervalIntegrable 0 1
      · intro x hx
        unfold f
        rw [le_div_iff₀ (by positivity)]
        have : x ^ 4 * (x - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hx.2])
        nlinarith
    have e : potential 0 = 120 * -(∫ u in (0:ℝ)..1, f u) := by
      unfold potential
      rw [intervalIntegral.integral_symm]
      rfl
    rw [e]
    linarith
  · rw [dpot]
    simp [f]
  · rw [dpot]
    simp [f]
  · unfold potential
    rcases le_or_gt 1 t with h | h
    · apply mul_nonneg (by norm_num)
      apply intervalIntegral.integral_nonneg h
      intro u hu
      apply div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hu.1])) (by positivity)
    · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      apply mul_nonneg (by norm_num)
      apply intervalIntegral.integral_nonneg h.le
      intro u hu
      rw [neg_nonneg]
      apply div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith [hu.2])) (by positivity)
  · rw [dpot]
    exact hasD2 t
  · rw [dpot, (hasD2 t).deriv]
    have hp : 0 < (1 + t ^ 2) ^ 2 := by positivity
    have g1 : (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ hp]
      nlinarith [sq_nonneg (t - 1), sq_nonneg t, mul_nonneg (sq_nonneg t) (sq_nonneg t)]
    have g2 : -2 ≤ (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2 := by
      rw [le_div_iff₀ hp]
      nlinarith [sq_nonneg (t + 1), sq_nonneg t, mul_nonneg (sq_nonneg t) (sq_nonneg t)]
    rw [abs_le]
    constructor <;> linarith

end OMA.PotProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04944.main := OMA.PotProof.main_aux
