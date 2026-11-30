import OMAStatements.S_mo_431996

theorem OMA.solution : type_of% @OMA.S_mo_431996.main := by
  intro n a b c s ha hb hc hab hs hs'
  refine Finset.sum_le_sum (fun i _ => ?_)
  have ha1 : a i ≤ 1 := by linarith [hab i, hb i]
  have hb1 : b i ≤ 1 := by linarith [hab i, ha i]
  have hp : a i ^ s * b i ≤ b i ^ s := calc
    a i ^ s * b i ≤ 1 * b i := by
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_one (ha i) ha1 hs.le) (hb i)
    _ = b i := one_mul _
    _ ≤ b i ^ s := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (hb i) hb1 hs.le hs'.le
  have hca : 0 ≤ c i * a i * c i := mul_nonneg (mul_nonneg (hc i) (ha i)) (hc i)
  rw [Real.rpow_add_of_nonneg hca zero_le_one hs.le, Real.rpow_one]
  rw [Real.mul_rpow (mul_nonneg (hc i) (ha i)) (hc i), Real.mul_rpow (hc i) (ha i)]
  rw [Real.mul_rpow (mul_nonneg (hc i) (hb i)) (hc i), Real.mul_rpow (hc i) (hb i)]
  calc
    _ = ((c i * a i * c i) * c i ^ s * c i ^ s) * (a i ^ s * b i) := by ring
    _ ≤ ((c i * a i * c i) * c i ^ s * c i ^ s) * b i ^ s :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg (mul_nonneg hca (Real.rpow_nonneg (hc i) _))
        (Real.rpow_nonneg (hc i) _))
    _ = _ := by ring
