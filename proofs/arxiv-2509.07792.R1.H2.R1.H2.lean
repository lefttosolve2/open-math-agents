import OMAReductions.R_arxiv_2509_07792_R1_H2_R1

namespace OMA.P_arxiv_2509_07792_R1_H2_R1_H2

open Complex Metric

theorem norm_zeta_le {w : ℂ} (hw : 3 / 2 ≤ w.re) :
    ‖riemannZeta w‖ ≤ ∑' k : ℕ, 1 / (k : ℝ) ^ (3 / 2 : ℝ) := by
  have hs : Summable (fun k : ℕ => 1 / (k : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, zero_re] at hw
    norm_num at hw
  have hle : ∀ k : ℕ, ‖1 / (k : ℂ) ^ w‖ ≤ 1 / (k : ℝ) ^ (3 / 2 : ℝ) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [zero_cpow hw0]
    · rw [norm_div, norm_one, norm_natCast_cpow_of_pos hk]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow_of_exponent_le hk1 hw)
  have hsn : Summable (fun k : ℕ => ‖1 / (k : ℂ) ^ w‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  rw [zeta_eq_tsum_one_div_nat_cpow (by linarith)]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle hs)

theorem norm_iteratedDeriv_zeta_le (n : ℕ) (y : ℝ) :
    ‖iteratedDeriv n riemannZeta (2 + y * I)‖ ≤
      n.factorial * (∑' k : ℕ, 1 / (k : ℝ) ^ (3 / 2 : ℝ)) / (1 / 2) ^ n := by
  have hre : ∀ z ∈ closedBall (2 + y * I : ℂ) (1 / 2), 3 / 2 ≤ z.re := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 := abs_re_le_norm (z - (2 + y * I))
    have h2 : (z - (2 + y * I)).re = z.re - 2 := by simp
    rw [h2] at h1
    have h3 := neg_abs_le (z.re - 2)
    linarith
  have hd : DiffContOnCl ℂ riemannZeta (ball (2 + y * I : ℂ) (1 / 2)) := by
    refine differentiableOn_riemannZeta.diffContOnCl_ball ?_
    intro z hz h1
    have := hre z hz
    rw [Set.mem_singleton_iff.mp h1, one_re] at this
    norm_num at this
  refine norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num) hd ?_
  intro z hz
  exact norm_zeta_le (hre z (sphere_subset_closedBall hz))

theorem zeta_norm_ge (t : ℝ) : 1 / 3 ≤ ‖riemannZeta (2 + t * I)‖ := by
  have hs : 1 < (2 + t * I : ℂ).re := by simp
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (2 + t * I)) := by
    have := (Complex.summable_one_div_nat_cpow (p := 2 + t * I)).mpr hs
    exact (summable_nat_add_iff 1).mpr this |>.congr fun n => by push_cast; rfl
  have hsq : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    have e1 : (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 2) =
        fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2 := by
      funext n
      push_cast
      ring
    have e2 : (∑ i ∈ Finset.range 2, 1 / (i : ℝ) ^ 2) = 1 := by norm_num [Finset.sum_range_succ]
    rw [e2, e1] at h
    exact h
  have hsub : ‖riemannZeta (2 + t * I) - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, hsum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, one_cpow, div_one, add_sub_cancel_left]
    have hb : ∀ n : ℕ, ‖1 / ((((n + 1 : ℕ) : ℂ)) + 1) ^ (2 + t * I)‖ ≤
        1 / ((n : ℝ) + 2) ^ 2 := by
      intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hcast : (((n + 1 : ℕ) : ℂ)) + 1 = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos hpos]
      simp
    exact tsum_of_norm_bounded hsq hb
  have h1 : ‖(1 : ℂ)‖ ≤ ‖riemannZeta (2 + t * I)‖ + ‖riemannZeta (2 + t * I) - 1‖ := by
    calc ‖(1 : ℂ)‖ = ‖riemannZeta (2 + t * I) - (riemannZeta (2 + t * I) - 1)‖ := by ring_nf
      _ ≤ ‖riemannZeta (2 + t * I)‖ + ‖riemannZeta (2 + t * I) - 1‖ := norm_sub_le _ _
  rw [norm_one] at h1
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  nlinarith

theorem solution_core : OMA.R_arxiv_2509_07792_R1_H2_R1.H2 := by
  intro n
  set Z := ∑' k : ℕ, 1 / (k : ℝ) ^ (3 / 2 : ℝ) with hZ
  refine ⟨(1 * Z / (1 / 2) ^ 1) * 3 * (n.factorial * Z / (1 / 2) ^ n), fun y => ?_⟩
  have h1 := norm_iteratedDeriv_zeta_le 1 y
  have hn := norm_iteratedDeriv_zeta_le n y
  rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one] at h1
  have hz := zeta_norm_ge y
  have hz0 : 0 < ‖riemannZeta (2 + y * I)‖ := by linarith
  rw [norm_mul, logDeriv_apply, norm_div]
  have hq : ‖deriv riemannZeta (2 + y * I)‖ / ‖riemannZeta (2 + y * I)‖ ≤
      (1 * Z / (1 / 2) ^ 1) * 3 := by
    rw [div_le_iff₀ hz0]
    have h0 : 0 ≤ 1 * Z / (1 / 2) ^ 1 := (norm_nonneg _).trans h1
    nlinarith
  exact mul_le_mul hq hn (norm_nonneg _) (by
    have h0 : 0 ≤ 1 * Z / (1 / 2) ^ 1 := (norm_nonneg _).trans h1
    positivity)

end OMA.P_arxiv_2509_07792_R1_H2_R1_H2

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H2_R1.H2 :=
  OMA.P_arxiv_2509_07792_R1_H2_R1_H2.solution_core
