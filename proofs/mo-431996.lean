import OMAStatements.S_mo_431996

open OMA.S_mo_431996


namespace OMA.S_mo_431996

lemma term_le (a b c s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : a + b = 1) (hs0 : 0 < s) (hs1 : s < 1) :
    (c * a * c) ^ (1 + s) * b ≤ (c * b * c) ^ s * (c * a * c) := by
  have hA : 0 ≤ c * a * c := by positivity
  have hB : 0 ≤ c * b * c := by positivity
  have hAM : a ^ s * b ^ (1 - s) ≤ s * a + (1 - s) * b :=
    Real.geom_mean_le_arith_mean2_weighted hs0.le (by linarith) ha hb (by ring)
  have hweighted : s * a + (1 - s) * b ≤ 1 := by
    nlinarith
  have h1 : a ^ s * b ^ (1 - s) ≤ 1 := hAM.trans hweighted
  have hbpow : b ^ (1 - s) * b ^ s = b := by
    rw [← Real.rpow_add_of_nonneg hb (by linarith) hs0.le, sub_add_cancel, Real.rpow_one]
  have h2 : a ^ s * b ≤ b ^ s := by
    calc
      a ^ s * b = a ^ s * (b ^ (1 - s) * b ^ s) := by rw [hbpow]
      _ = (a ^ s * b ^ (1 - s)) * b ^ s := by ring
      _ ≤ 1 * b ^ s := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hb s)
      _ = b ^ s := one_mul _
  have h3 : (c * a * c) ^ s * b ≤ (c * b * c) ^ s := by
    calc
      (c * a * c) ^ s * b = ((c ^ 2) ^ s * a ^ s) * b := by
        rw [show c * a * c = c ^ 2 * a by ring, Real.mul_rpow (sq_nonneg c) ha]
      _ = (c ^ 2) ^ s * (a ^ s * b) := by ring
      _ ≤ (c ^ 2) ^ s * b ^ s :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (sq_nonneg c) s)
      _ = (c * b * c) ^ s := by
        rw [show c * b * c = c ^ 2 * b by ring, Real.mul_rpow (sq_nonneg c) hb]
  calc
    (c * a * c) ^ (1 + s) * b = (c * a * c) * ((c * a * c) ^ s * b) := by
      rw [show 1 + s = s + 1 by ring,
        Real.rpow_add_of_nonneg hA hs0.le zero_le_one, Real.rpow_one]
      ring
    _ ≤ (c * a * c) * (c * b * c) ^ s :=
      mul_le_mul_of_nonneg_left h3 hA
    _ = (c * b * c) ^ s * (c * a * c) := by ring

end OMA.S_mo_431996

theorem OMA.solution : type_of% @OMA.S_mo_431996.main := by
  intro n a b c s ha hb hc hab hs0 hs1
  exact Finset.sum_le_sum fun i _ => term_le (a i) (b i) (c i) s (ha i) (hb i) (hc i) (hab i) hs0 hs1
