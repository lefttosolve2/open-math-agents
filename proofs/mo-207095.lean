import OMAStatements.S_mo_207095

namespace OMA.Aux207095
open MeasureTheory Set

theorem betaR (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    ∫ y in (0 : ℝ)..1, y ^ (u - 1) * (1 - y) ^ (v - 1)
      = Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div (u : ℂ) (v : ℂ) (by simpa using hu)
    (by simpa using hv)
  unfold Complex.betaIntegral at h
  have e : ∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)
      = ((∫ y in (0 : ℝ)..1, y ^ (u - 1) * (1 - y) ^ (v - 1) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have h1 : (0 : ℝ) ≤ 1 - x := by linarith [hx.2]
    simp only [Complex.ofReal_mul]
    rw [Complex.ofReal_cpow hx.1, Complex.ofReal_cpow h1]
    push_cast
    rfl
  rw [e] at h
  apply Complex.ofReal_injective
  rw [h]
  push_cast
  rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add, Complex.Gamma_ofReal]

theorem subst (c : ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ c * (1 - x ^ (4 : ℝ)) ^ ((1 / 2 : ℝ) - 1)
      = (1 / 4) * ∫ y in Ioo (0 : ℝ) 1, y ^ ((c + 1) / 4 - 1) * (1 - y) ^ ((1 / 2 : ℝ) - 1) := by
  have hI : Ioi (0 : ℝ) ∩ Ioo 0 1 = Ioo 0 1 := Set.inter_eq_right.2 Ioo_subset_Ioi_self
  have key := integral_comp_rpow_Ioi_of_pos
    (g := (Ioo (0 : ℝ) 1).indicator
      (fun y : ℝ => (1 / 4 : ℝ) * (y ^ ((c + 1) / 4 - 1) * (1 - y) ^ ((1 / 2 : ℝ) - 1))))
    (p := 4) (by norm_num)
  rw [setIntegral_indicator measurableSet_Ioo, hI, integral_const_mul] at key
  rw [← key]
  conv_lhs => rw [← hI, ← setIntegral_indicator measurableSet_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  simp only []
  by_cases h1 : x < 1
  · have hm : x ^ (4 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.rpow_pos_of_pos hx0 _, Real.rpow_lt_one hx0.le h1 (by norm_num)⟩
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem (show x ∈ Ioo (0 : ℝ) 1 from ⟨hx0, h1⟩)]
    simp only [smul_eq_mul]
    have e : x ^ ((4 : ℝ) - 1) * (x ^ (4 : ℝ)) ^ ((c + 1) / 4 - 1) = x ^ c := by
      rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
      congr 1; ring
    rw [← e]; ring
  · have hm : x ^ (4 : ℝ) ∉ Ioo (0 : ℝ) 1 := by
      intro h
      have := Real.one_le_rpow (not_lt.1 h1) (show (0 : ℝ) ≤ 4 by norm_num)
      exact absurd h.2 (not_lt.2 this)
    rw [Set.indicator_of_notMem hm,
      Set.indicator_of_notMem (show x ∉ Ioo (0 : ℝ) 1 from fun h => h1 h.2)]
    simp

theorem toIoo (f : ℝ → ℝ) : ∫ x in (0 : ℝ)..1, f x = ∫ x in Ioo (0 : ℝ) 1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

theorem val (c : ℝ) (hc : -1 < c) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ c * (1 - x ^ (4 : ℝ)) ^ ((1 / 2 : ℝ) - 1)
      = (1 / 4) * (Real.Gamma ((c + 1) / 4) * Real.Gamma (1 / 2)
          / Real.Gamma ((c + 1) / 4 + 1 / 2)) := by
  rw [subst, ← toIoo, betaR _ _ (by linarith) (by norm_num)]

theorem conv (k : ℕ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    x ^ k / Real.sqrt (1 - x ^ 4) = x ^ (k : ℝ) * (1 - x ^ (4 : ℝ)) ^ ((1 / 2 : ℝ) - 1) := by
  have h4 : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by exact_mod_cast Real.rpow_natCast x 4
  have hpos : 0 < 1 - x ^ 4 := by
    have : x ^ 4 < 1 := pow_lt_one₀ hx.1.le hx.2 (by norm_num)
    linarith
  rw [h4, Real.rpow_natCast, Real.sqrt_eq_rpow, Real.rpow_sub hpos, Real.rpow_one]
  field_simp
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hpos.le]

end OMA.Aux207095

open MeasureTheory Set OMA.Aux207095 in
theorem OMA.solution : type_of% @OMA.S_mo_207095.main := by
  have i0 : ∫ x in (0 : ℝ)..1, 1 / Real.sqrt (1 - x ^ 4)
      = ∫ x in Ioo (0 : ℝ) 1, x ^ (0 : ℝ) * (1 - x ^ (4 : ℝ)) ^ ((1 / 2 : ℝ) - 1) := by
    rw [toIoo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have := conv 0 x hx
    simpa using this
  have i2 : ∫ x in (0 : ℝ)..1, x ^ 2 / Real.sqrt (1 - x ^ 4)
      = ∫ x in Ioo (0 : ℝ) 1, x ^ (2 : ℝ) * (1 - x ^ (4 : ℝ)) ^ ((1 / 2 : ℝ) - 1) := by
    rw [toIoo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have := conv 2 x hx
    simpa using this
  show (∫ x in (0 : ℝ)..1, 1 / Real.sqrt (1 - x ^ 4)) *
      (∫ x in (0 : ℝ)..1, x ^ 2 / Real.sqrt (1 - x ^ 4)) = Real.pi / 4
  rw [i0, i2, val 0 (by norm_num), val 2 (by norm_num)]
  have e1 : ((0 : ℝ) + 1) / 4 + 1 / 2 = 3 / 4 := by norm_num
  have e2 : ((2 : ℝ) + 1) / 4 = 3 / 4 := by norm_num
  have e3 : (3 : ℝ) / 4 + 1 / 2 = 1 / 4 + 1 := by norm_num
  have e4 : ((0 : ℝ) + 1) / 4 = 1 / 4 := by norm_num
  rw [e1, e2, e3, e4, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hp := Real.sq_sqrt Real.pi_pos.le
  have g1 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have g3 : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  conv_rhs => rw [← hp]
  field_simp
