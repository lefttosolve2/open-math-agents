import OMAStatements.S_mo_224713

/-!
# Proof of the Dirichlet-exponential tail bound (`mo-224713`)

For `a > 0` and `Re s > 0`, every term `f n = exp (-a * n) * (n + 1) ^ (-s)` satisfies
`‖(n + 1) ^ (-s)‖ = exp (-s.re * log (n + 1)) ≤ 1`, hence `‖f n‖ ≤ exp (-a) ^ n`.
Comparison with the geometric series gives summability, splitting `n = 0` bounds
`‖∑' n, f n - 1‖ ≤ exp (-a) / (1 - exp (-a))`, and for `a > log 2` this bound is
strictly below `1`, forcing `∑' n, f n ≠ 0`.
-/

namespace OMA.P_mo_224713

private lemma norm_natAddOne_cpow_neg_le_one (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖((n : ℂ) + 1) ^ (-s)‖ ≤ 1 := by
  have hx_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne')]
  rw [← Complex.ofReal_log hx_pos.le, Complex.norm_exp]
  have hre : (((Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * (-s)).re =
      Real.log ((n : ℝ) + 1) * (-s.re) := by
    simp
  rw [hre, Real.exp_le_one_iff]
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  nlinarith

private lemma solve_main :
    ∀ a : ℝ, 0 < a → ∀ s : ℂ, 0 < s.re →
      Summable (fun n : ℕ => (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)) ∧
      ‖(∑' n : ℕ, (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)) - 1‖ ≤
        Real.exp (-a) / (1 - Real.exp (-a)) ∧
      (Real.log 2 < a → (∑' n : ℕ, (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)) ≠ 0) := by
  intro a ha s hs
  let q : ℝ := Real.exp (-a)
  let f : ℕ → ℂ := fun n => (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)
  have hq_nonneg : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hf_norm : ∀ n : ℕ, ‖f n‖ ≤ q ^ n := by
    intro n
    have hpow : Real.exp (-a * (n : ℝ)) = q ^ n := by
      have hmul : -a * (n : ℝ) = (n : ℝ) * (-a) := mul_comm _ _
      rw [hmul, Real.exp_nat_mul]
    calc ‖f n‖ = ‖(Real.exp (-a * (n : ℝ)) : ℂ)‖ * ‖((n : ℂ) + 1) ^ (-s)‖ := norm_mul _ _
      _ = Real.exp (-a * (n : ℝ)) * ‖((n : ℂ) + 1) ^ (-s)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ Real.exp (-a * (n : ℝ)) * 1 := by
        gcongr
        exact norm_natAddOne_cpow_neg_le_one n hs
      _ = q ^ n := by rw [mul_one, hpow]
  have hq_sum : Summable (fun n : ℕ => q ^ n) :=
    summable_geometric_of_lt_one hq_nonneg hq_lt1
  have hf_sum : Summable f := Summable.of_norm_bounded hq_sum hf_norm
  have hbound : ‖(∑' n : ℕ, f n) - 1‖ ≤ q / (1 - q) := by
    have hf0 : f 0 = 1 := by simp [f]
    have hsplit : ∑' n : ℕ, f n = 1 + ∑' n : ℕ, f (n + 1) := by
      rw [hf_sum.tsum_eq_zero_add, hf0]
    have hsub : (∑' n : ℕ, f n) - 1 = ∑' n : ℕ, f (n + 1) := by
      rw [hsplit]
      ring
    have hf_shift : Summable (fun n : ℕ => f (n + 1)) :=
      (summable_nat_add_iff 1).mpr hf_sum
    have hq_shift : Summable (fun n : ℕ => q ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr hq_sum
    have htail_norm : ‖∑' n : ℕ, f (n + 1)‖ ≤ ∑' n : ℕ, q ^ (n + 1) :=
      (norm_tsum_le_tsum_norm hf_shift.norm).trans
        (hf_shift.norm.tsum_le_tsum (fun n => hf_norm (n + 1)) hq_shift)
    have hgeom : ∑' n : ℕ, q ^ (n + 1) = q / (1 - q) := by
      have hsucc : (fun n : ℕ => q ^ (n + 1)) = fun n => q * q ^ n := by
        ext n
        exact pow_succ' q n
      rw [hsucc, tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt1, div_eq_mul_inv]
    rw [hsub]
    exact htail_norm.trans_eq hgeom
  refine ⟨hf_sum, hbound, ?_⟩
  intro ha2 hzero
  have hq_half : q < 1 / 2 := by
    have hexp : Real.exp (-a) < Real.exp (-Real.log 2) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hrhs : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    exact hexp.trans_eq hrhs
  have hlt1 : q / (1 - q) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hzero' : ∑' n : ℕ, f n = 0 := hzero
  have h1 : ‖(∑' n : ℕ, f n) - 1‖ = 1 := by simp [hzero']
  linarith

end OMA.P_mo_224713

theorem OMA.solution : type_of% @OMA.S_mo_224713.main :=
  OMA.P_mo_224713.solve_main
