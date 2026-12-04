import OMAStatements.S_mo_360529

open MeasureTheory Set
open scoped FourierTransform
namespace OMA.X_mo_360529
theorem interval (a b : ℝ) (c : ℂ) (p : ℝ) (hp : 1<p) :
    MemLp (𝓕 ((Ioc a b).indicator (fun _ => c))) (ENNReal.ofReal p) := by
  by_cases hab : a≤b
  case neg =>
    rw [Ioc_eq_empty (fun h => hab h.le)]
    simp only [Set.indicator_empty]
    have hz : 𝓕 (fun _ : ℝ => (0:ℂ)) = 0 := by funext w; simp [Real.fourier_real_eq_integral_exp_smul]
    rw [hz]; exact MemLp.zero
  let f := (Ioc a b).indicator (fun _ => c)
  have integ : Integrable f := (integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc
  have meas : Continuous (𝓕 f) := by
    rw [←Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr integ)]
    exact BoundedContinuousFunction.continuous _
  let k (w : ℝ) := ((-2*Real.pi*w:ℝ):ℂ)*Complex.I
  have normK (w : ℝ) : ‖k w‖=2*Real.pi*‖w‖ := by
    simp [k,norm_mul,abs_mul,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have en (w x : ℝ) : ‖Complex.exp (k w*x)‖=1 := by simp [k,Complex.norm_exp,Complex.mul_re]
  have evaluate (w : ℝ) : 𝓕 f w=(∫ x in a..b,Complex.exp (k w*x))*c := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have he (v : ℝ) : Complex.exp (↑(-2*Real.pi*v*w)*Complex.I) • f v =
        (Ioc a b).indicator (fun x : ℝ => Complex.exp (k w*x)*c) v := by
      rw [Set.indicator_mul_right]
      change Complex.exp _ * _ = Complex.exp _ * _
      congr 2
      dsimp [k]; push_cast; ring
    simp_rw [he]
    rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hab,intervalIntegral.integral_mul_const]
  let C := (b-a)*‖c‖+2*‖c‖/(2*Real.pi)
  have hC : 0≤C := by dsimp [C]; positivity
  have bound (w : ℝ) : ‖𝓕 f w‖≤ C/(1+‖w‖) := by
    have h₁ : ‖𝓕 f w‖≤(b-a)*‖c‖ := by
      rw [evaluate,norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1) (fun x _ => (en w x).le)
      simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using h
    have h₂ : ‖𝓕 f w‖*‖w‖≤2*‖c‖/(2*Real.pi) := by
      by_cases hw : w=0
      · subst w; simp; positivity
      have hk : k w≠0 := by dsimp [k]; exact mul_ne_zero (by exact_mod_cast mul_ne_zero (by positivity : (-2:ℝ)*Real.pi ≠ 0) hw) Complex.I_ne_zero
      rw [evaluate,integral_exp_mul_complex hk,norm_mul,norm_div,normK]
      have hN := norm_sub_le (Complex.exp (k w*b)) (Complex.exp (k w*a))
      rw [en,en] at hN
      have hpos : 0<‖w‖ := norm_pos_iff.mpr hw
      have hcancel : ∀ A : ℝ,A/(2*Real.pi*‖w‖)*‖c‖*‖w‖=A*‖c‖/(2*Real.pi) := by
        intro A; field_simp
      rw [hcancel]
      gcongr
      linarith
    apply (le_div_iff₀ (by positivity)).mpr
    change ‖𝓕 f w‖*(1+‖w‖)≤(b-a)*‖c‖+2*‖c‖/(2*Real.pi)
    linarith only [add_le_add h₁ h₂,show ‖𝓕 f w‖*(1+‖w‖)=‖𝓕 f w‖+‖𝓕 f w‖*‖w‖ by ring]
  apply (integrable_norm_rpow_iff meas.aestronglyMeasurable (by simp [ENNReal.ofReal_eq_zero,show ¬p≤0 by linarith]) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (by linarith)]
  apply ((integrable_one_add_norm (E := ℝ) (μ := volume) (r := p) (by simpa using hp)).const_mul (C^p)).mono'
    ((meas.norm.rpow_const (fun _ => Or.inr (by linarith))).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro w
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  apply (Real.rpow_le_rpow (norm_nonneg _) (bound w) (by linarith)).trans_eq
  rw [Real.div_rpow hC (by positivity),Real.rpow_neg (by positivity),div_eq_mul_inv]
end OMA.X_mo_360529
open OMA.X_mo_360529 in
theorem OMA.solution : type_of% @OMA.S_mo_360529.main := by
  intro ι s a b c f hf p hp
  let F (i : ι) := (Ioc (a i) (b i)).indicator (fun _ => c i)
  have Fi (i : ι) : Integrable (F i) := (integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc
  have he : 𝓕 f = fun w => ∑ i ∈ s,𝓕 (F i) w := by
    funext w
    simp only [Real.fourier_eq,hf,Finset.smul_sum]
    exact integral_finsetSum _ fun i _ => (Real.fourierIntegral_convergent_iff w).mpr (Fi i)
  rw [he]
  exact memLp_finsetSum _ (fun i _ => interval (a i) (b i) (c i) p hp)
