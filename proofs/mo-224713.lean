import OMAStatements.S_mo_224713

namespace OMA.P_mo_224713

open OMA.S_mo_224713

theorem solution : type_of% @OMA.S_mo_224713.main := by
  intro a ha s hs
  let f : ℕ → ℂ := fun n => (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)
  have hnorm_le : ∀ n : ℕ, ‖f n‖ ≤ Real.exp (-a) ^ n := by
    intro n
    dsimp [f]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hpow_eq : Real.exp (-a * (n : ℝ)) = Real.exp (-a) ^ n := by
      rw [mul_comm, Real.exp_nat_mul]
    rw [hpow_eq]
    have hbase : 0 < (n : ℝ) + 1 := by positivity
    have hcpow : ‖((n : ℂ) + 1) ^ (-s)‖ = ((n : ℝ) + 1) ^ (-s.re) := by
      have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hbase, Complex.neg_re]
    rw [hcpow]
    have hrpow_le : ((n : ℝ) + 1) ^ (-s.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    nlinarith [pow_nonneg (Real.exp_pos (-a)).le n]
  have hexp_lt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => Real.exp (-a) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hexp_lt
  have hsumm : Summable f := Summable.of_norm_bounded hgeom hnorm_le
  have hbound : ‖(∑' n : ℕ, f n) - 1‖ ≤ Real.exp (-a) / (1 - Real.exp (-a)) := by
    have hf0 : f 0 = 1 := by simp [f]
    have hsplit : (∑' n : ℕ, f n) = f 0 + ∑' n : ℕ, f (n + 1) :=
      hsumm.tsum_eq_zero_add
    rw [hsplit, hf0, add_sub_cancel_left]
    have hsumm_shift : Summable (fun n : ℕ => f (n + 1)) :=
      (summable_nat_add_iff 1).mpr hsumm
    have hgeom_shift : Summable (fun n : ℕ => Real.exp (-a) ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr hgeom
    have h1 : ‖∑' n : ℕ, f (n + 1)‖ ≤ ∑' n : ℕ, ‖f (n + 1)‖ :=
      norm_tsum_le_tsum_norm hsumm_shift.norm
    have h2 : (∑' n : ℕ, ‖f (n + 1)‖) ≤ ∑' n : ℕ, Real.exp (-a) ^ (n + 1) :=
      hsumm_shift.norm.tsum_le_tsum (fun n => hnorm_le (n + 1)) hgeom_shift
    have h3 : (∑' n : ℕ, Real.exp (-a) ^ (n + 1)) = Real.exp (-a) / (1 - Real.exp (-a)) := by
      have hpow : (fun n : ℕ => Real.exp (-a) ^ (n + 1)) =
          fun n : ℕ => Real.exp (-a) * Real.exp (-a) ^ n := by
        ext n; rw [pow_succ']
      rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hexp_lt, div_eq_mul_inv]
    linarith
  refine ⟨hsumm, hbound, ?_⟩
  intro hlog hzero
  rw [hzero, zero_sub, norm_neg, norm_one] at hbound
  have hlt : Real.exp (-a) < 1 / 2 := by
    have h1 : Real.exp (Real.log 2) < Real.exp a := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log (by norm_num)] at h1
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp a := Real.exp_pos a
    rw [inv_lt_comm₀ hpos (by norm_num)]
    linarith
  have hden : 0 < 1 - Real.exp (-a) := by linarith
  have hlt1 : Real.exp (-a) / (1 - Real.exp (-a)) < 1 := by
    rw [div_lt_one hden]
    linarith
  linarith

end OMA.P_mo_224713

theorem OMA.solution : type_of% @OMA.S_mo_224713.main :=
  OMA.P_mo_224713.solution
