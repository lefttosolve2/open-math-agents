import OMAStatements.S_arxiv_2008_01654
import Mathlib

open MeasureTheory in
lemma OMA.beta_half_aux (d : ℝ) (hd : 0 < d) :
    ∫ u in Set.Ioo 0 d, u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ) = Real.pi := by
  have h1 := Complex.betaIntegral_scaled (1/2) (1/2) hd
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num)] at h1
  have hR : (d:ℂ) ^ ((1/2:ℂ) + 1/2 - 1) * (Complex.Gamma (1/2) * Complex.Gamma (1/2) /
      Complex.Gamma (1/2 + 1/2)) = (Real.pi : ℂ) := by
    have e1 : ((1:ℂ)/2 + 1/2 - 1) = 0 := by norm_num
    have e2 : ((1:ℂ)/2 + 1/2) = 1 := by norm_num
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [e1, e2, Complex.cpow_zero, Complex.Gamma_one, Complex.Gamma_one_half_eq,
      ← Complex.cpow_add _ _ hpi, e2, Complex.cpow_one]
    simp
  have hL : ∫ x in (0:ℝ)..d, (x:ℂ) ^ ((1/2:ℂ) - 1) * ((d:ℂ) - x) ^ ((1/2:ℂ) - 1) =
      ((∫ u in Set.Ioo 0 d, u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hd.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← integral_complex_ofReal]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : 0 ≤ d - x := (sub_pos.mpr hx.2).le
    have e : ((1:ℂ)/2 - 1) = ((-(1/2) : ℝ) : ℂ) := by push_cast; norm_num
    simp only
    rw [e, Complex.ofReal_mul, Complex.ofReal_cpow hx0, Complex.ofReal_cpow hx1,
      Complex.ofReal_sub]
  rw [hL, hR] at h1
  exact_mod_cast h1

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_01654.main := by
  have key : ∀ d : ℝ, OMA.S_arxiv_2008_01654.halfSpikeIntegral d =
      if 0 < d then Real.sqrt Real.pi else 0 := by
    intro d
    unfold OMA.S_arxiv_2008_01654.halfSpikeIntegral
    split_ifs with hd
    · rw [OMA.beta_half_aux d hd, Real.Gamma_one_half_eq]
      exact Real.div_sqrt
    · have h0 : Set.Ioo 0 d = ∅ := Set.Ioo_eq_empty (by linarith)
      rw [h0]; simp
  intro c x t
  rw [key, key]
  simp only [sub_pos]
  exact ⟨trivial, trivial⟩
