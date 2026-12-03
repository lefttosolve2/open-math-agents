import OMAStatements.S_mo_224713

open OMA.S_mo_224713

theorem OMA.solution : type_of% @OMA.S_mo_224713.main := by
  intro a ha s hs
  set f : ℕ → ℂ := fun n => (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)
  have hnorm : ∀ n : ℕ, ‖f n‖ ≤ (Real.exp (-a)) ^ n := by
    intro n
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hbase : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcpow : ‖((n : ℂ) + 1) ^ (-s)‖ = ((n : ℝ) + 1) ^ (-s.re) := by
      have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hbase]
      simp
    rw [hcpow]
    have hpow_le : ((n : ℝ) + 1) ^ (-s.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    have hexp_eq : Real.exp (-a * n) = (Real.exp (-a)) ^ n := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hexp_eq]
    calc
      Real.exp (-a) ^ n * ((n : ℝ) + 1) ^ (-s.re)
          ≤ Real.exp (-a) ^ n * 1 := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = Real.exp (-a) ^ n := mul_one _
  have hr_nonneg : 0 ≤ Real.exp (-a) := Real.exp_nonneg _
  have hr_lt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hsum_geom : Summable (fun n : ℕ => (Real.exp (-a)) ^ n) :=
    summable_geometric_of_lt_one hr_nonneg hr_lt
  have hsum_f : Summable f := Summable.of_norm_bounded hsum_geom hnorm
  have hbound : ‖(∑' n : ℕ, f n) - 1‖ ≤ Real.exp (-a) / (1 - Real.exp (-a)) := by
    have hf0 : f 0 = 1 := by simp [f]
    rw [hsum_f.tsum_eq_zero_add, hf0, add_sub_cancel_left]
    have hshift : Summable (fun n : ℕ => f (n + 1)) := hsum_f.comp_injective Nat.succ_injective
    have hgeom_shift : Summable (fun n : ℕ => Real.exp (-a) ^ (n + 1)) :=
      hsum_geom.comp_injective Nat.succ_injective
    calc
      ‖∑' n : ℕ, f (n + 1)‖ ≤ ∑' n : ℕ, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm hshift.norm
      _ ≤ ∑' n : ℕ, Real.exp (-a) ^ (n + 1) :=
            Summable.tsum_le_tsum (fun n => hnorm (n + 1)) hshift.norm hgeom_shift
      _ = Real.exp (-a) * ∑' n : ℕ, Real.exp (-a) ^ n := by
            simp_rw [pow_succ', tsum_mul_left]
      _ = Real.exp (-a) / (1 - Real.exp (-a)) := by
            rw [tsum_geometric_of_lt_one hr_nonneg hr_lt, div_eq_mul_inv]
  refine ⟨hsum_f, hbound, ?_⟩
  intro hlog hzero
  rw [hzero, zero_sub, norm_neg, norm_one] at hbound
  have hexp_lt : Real.exp (-a) < 1 / 2 := by
    have h1 : Real.exp (Real.log 2) < Real.exp a := Real.exp_lt_exp.2 hlog
    rw [Real.exp_log (by norm_num)] at h1
    rw [Real.exp_neg]
    have : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
    rw [← this]
    exact inv_strictAnti₀ (by norm_num) h1
  have hden : 0 < 1 - Real.exp (-a) := by linarith
  have hlt1 : Real.exp (-a) / (1 - Real.exp (-a)) < 1 :=
    (div_lt_one hden).2 (by linarith)
  linarith
