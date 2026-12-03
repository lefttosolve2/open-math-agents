import OMAStatements.S_oeis_a060294

-- Problem: A060294: Cesaro means of |sin(k*m)| and |cos(k*m)| equal 2/pi
-- Upstream: statements/oeis-a060294.lean (declaration OMA.S_oeis_a060294.main)
-- Credit: @cgaray

open Filter Topology Real Complex MeasureTheory
open scoped Real

namespace A

instance : Fact (0 < π) := ⟨pi_pos⟩

noncomputable def avg (m : ℤ) (f : C(AddCircle π,ℂ)) (n : ℕ) : ℂ :=
  (1 / (n : ℂ))*∑ k ∈ Finset.Icc 1 n,f (((k : ℝ)*(m : ℝ) : ℝ) : AddCircle π)

lemma e2n {j m : ℤ} (hj : j ≠ 0) (hm : m ≠ 0) :
    Complex.exp (2*I*(j : ℂ)*(m : ℂ)) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨r,hr⟩
  have h2I : (2 : ℂ)*I ≠ 0 := by
    simp [I_ne_zero]
  have hmul : (j : ℂ)*(m : ℂ)=(r : ℂ)*(π : ℂ) := by
    apply mul_left_cancel₀ h2I
    calc (2 : ℂ)*I*((j : ℂ)*(m : ℂ))
       =2*I*(j : ℂ)*(m : ℂ) := by ring
      _=(r : ℂ)*(2*π*I) := hr
      _=(2 : ℂ)*I*((r : ℂ)*(π : ℂ)) := by ring
  have hreal : ((j : ℝ)*(m : ℝ))=(r : ℝ)*π := by
    have := congr_arg Complex.re hmul
    simpa using this
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [Int.cast_zero,zero_mul] at hreal
    have : (j : ℝ)=0 ∨ (m : ℝ)=0 := mul_eq_zero.mp hreal
    rcases this with h1 | h2
    · exact hj (Int.cast_eq_zero.mp h1)
    · exact hm (Int.cast_eq_zero.mp h2)
  · have hr_ne : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr0
    have hpi : π=((j*m : ℚ) / (r : ℚ) : ℚ) := by
      push_cast
      field_simp [hr_ne]
      linarith
    exact irrational_pi ⟨(j*m : ℚ) / (r : ℚ),hpi.symm⟩

lemma taf {m : ℤ} (hm : m ≠ 0) (j : ℤ) :
    Tendsto (avg m (fourier (T := π) j)) atTop
      (𝓝 (fourierCoeff (T := π) (fourier (T := π) j) 0)) := by
  rw [fourierCoeff_fourier]
  rcases eq_or_ne j 0 with rfl | hj
  · simp only [Pi.single_eq_same]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [avg,fourier_zero,Finset.sum_const,Nat.card_Icc,add_tsub_cancel_right,
      nsmul_eq_mul,mul_one]
    field_simp [hn_ne]
  · simp only [Pi.single_eq_of_ne (Ne.symm hj)]
    set z : ℂ := Complex.exp (2*I*(j : ℂ)*(m : ℂ))
    have hz1 : z ≠ 1 := e2n hj hm
    have hz_norm : ‖z‖=1 := by
      have harg : (2*I*(j : ℂ)*(m : ℂ))=(((2*(j : ℝ)*(m : ℝ)) : ℝ) : ℂ)*I := by
        push_cast; ring
      rw [show z=Complex.exp (2*I*(j : ℂ)*(m : ℂ)) from rfl,harg]
      exact Complex.norm_exp_ofReal_mul_I _
    have hsum : ∀ n : ℕ,1 ≤ n →
        ∑ k ∈ Finset.Icc 1 n,fourier (T := π) j (((k : ℝ)*(m : ℝ) : ℝ) : AddCircle π) =
        z*((z ^ n - 1) / (z - 1)) := by
      intro n _
      have hterm : ∀ k : ℕ,
          fourier (T := π) j (((k : ℝ)*(m : ℝ) : ℝ) : AddCircle π)=z ^ k := by
        intro k
        rw [fourier_coe_apply,← Complex.exp_nat_mul]
        congr 1
        have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
        push_cast
        field_simp [hpi]
      simp_rw [hterm]
      have hshift : ∀ m : ℕ,∑ k ∈ Finset.Icc 1 m,z ^ k=∑ k ∈ Finset.range m,z ^ (k+1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_Icc_succ_top (by omega),Finset.sum_range_succ,ih]
      rw [hshift n]
      simp_rw [pow_succ']
      rw [← Finset.mul_sum,geom_sum_eq hz1]
    have hbound : Tendsto (fun n : ℕ => (2 / ‖z - 1‖) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [avg,hsum n hn,norm_mul,norm_mul,one_div,norm_inv,Complex.norm_natCast,
      hz_norm,one_mul,norm_div]
    have hnum : ‖z ^ n - 1‖ ≤ 2 := by
      calc ‖z ^ n - 1‖ ≤ ‖z ^ n‖+‖(1 : ℂ)‖ := norm_sub_le _ _
        _=‖z‖ ^ n+1 := by rw [norm_pow,norm_one]
        _=2 := by rw [hz_norm,one_pow]; norm_num
    have hden_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [div_eq_mul_inv,inv_mul_eq_div,div_le_div_iff_of_pos_right hn_pos]
    exact div_le_div_of_nonneg_right hnum hden_pos.le

lemma tas {m : ℤ} (hm : m ≠ 0)
    {f : C(AddCircle π,ℂ)} (hf : f ∈ Submodule.span ℂ (Set.range (fourier (T := π)))) :
    Tendsto (avg m f) atTop (𝓝 (fourierCoeff (T := π) f 0)) := by
  refine Submodule.span_induction (p := fun g _ => Tendsto (avg m g) atTop (𝓝 (fourierCoeff (T := π) g 0)))
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨j,rfl⟩
    exact taf hm j
  · have havg : avg m 0=fun _ => 0 := by ext n; simp [avg]
    have hfc : fourierCoeff (T := π) (0 : C(AddCircle π,ℂ)) 0=0 := by
      simp [fourierCoeff]
    rw [havg,hfc]
    exact tendsto_const_nhds
  · intro f₁ f₂ _ _ hf₁ hf₂
    have havg : avg m (f₁+f₂)=fun n => avg m f₁ n+avg m f₂ n := by
      ext n
      simp only [avg,ContinuousMap.add_apply,Finset.sum_add_distrib,mul_add]
    have hfc : fourierCoeff (T := π) (f₁+f₂) 0 =
        fourierCoeff (T := π) f₁ 0+fourierCoeff (T := π) f₂ 0 := by
      have hi1 : Integrable f₁ AddCircle.haarAddCircle :=
        f₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable f₂ AddCircle.haarAddCircle :=
        f₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact congr_fun (fourierCoeff.add hi1 hi2) 0
    rw [havg,hfc]
    exact hf₁.add hf₂
  · intro c f₁ _ hf₁
    have havg : avg m (c • f₁)=fun n => c*avg m f₁ n := by
      ext n
      simp only [avg,ContinuousMap.smul_apply,smul_eq_mul,← Finset.mul_sum]
      ring
    have hfc : fourierCoeff (T := π) (c • f₁) 0 =
        c*fourierCoeff (T := π) f₁ 0 := by
      simpa [smul_eq_mul] using fourierCoeff.const_smul (T := π) f₁ c 0
    rw [havg,hfc]
    exact hf₁.const_mul c

lemma nas (m : ℤ) (f g : C(AddCircle π,ℂ)) {n : ℕ} (hn : 1 ≤ n) :
    ‖avg m f n - avg m g n‖ ≤ ‖f - g‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsub : avg m f n - avg m g n =
      (1 / (n : ℂ))*∑ k ∈ Finset.Icc 1 n,(f - g) (((k : ℝ)*(m : ℝ) : ℝ) : AddCircle π) := by
    simp only [avg,ContinuousMap.sub_apply,Finset.sum_sub_distrib,mul_sub]
  rw [hsub,norm_mul,one_div,norm_inv,Complex.norm_natCast]
  calc (n : ℝ)⁻¹*‖∑ k ∈ Finset.Icc 1 n,(f - g) (((k : ℝ)*(m : ℝ) : ℝ) : AddCircle π)‖
      ≤ (n : ℝ)⁻¹*∑ k ∈ Finset.Icc 1 n,‖(f - g) (((k : ℝ)*(m : ℝ) : ℝ) : AddCircle π)‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ (n : ℝ)⁻¹*∑ _k ∈ Finset.Icc 1 n,‖f - g‖ := by
        gcongr with k _; exact ContinuousMap.norm_coe_le_norm (f - g) _
    _=‖f - g‖ := by
        simp only [Finset.sum_const,Nat.card_Icc,add_tsub_cancel_right,nsmul_eq_mul]
        field_simp [ne_of_gt hn_pos]

lemma nfz (f g : C(AddCircle π,ℂ)) :
    ‖fourierCoeff (T := π) f 0 - fourierCoeff (T := π) g 0‖ ≤ ‖f - g‖ := by
  have hsub : fourierCoeff (T := π) f 0 - fourierCoeff (T := π) g 0 =
      ∫ t : AddCircle π,(f - g) t ∂AddCircle.haarAddCircle := by
    simp only [fourierCoeff,neg_zero,fourier_zero,one_smul,ContinuousMap.sub_apply]
    have hi1 : Integrable f AddCircle.haarAddCircle :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable g AddCircle.haarAddCircle :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hi1 hi2]
  rw [hsub]
  calc ‖∫ t : AddCircle π,(f - g) t ∂AddCircle.haarAddCircle‖
      ≤ ∫ t : AddCircle π,‖(f - g) t‖ ∂AddCircle.haarAddCircle :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _t : AddCircle π,‖f - g‖ ∂AddCircle.haarAddCircle := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (integrable_const _) (ae_of_all _ fun t => ContinuousMap.norm_coe_le_norm (f - g) t)
    _=‖f - g‖ := by simp

lemma tac {m : ℤ} (hm : m ≠ 0) (f : C(AddCircle π,ℂ)) :
    Tendsto (avg m f) atTop (𝓝 (fourierCoeff (T := π) f 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense : f ∈ closure (Submodule.span ℂ (Set.range (fourier (T := π))) :
      Set C(AddCircle π,ℂ)) := by
    change f ∈ (Submodule.span ℂ (Set.range (fourier (T := π)))).topologicalClosure
    rw [span_fourier_closure_eq_top]
    trivial
  obtain ⟨g,hg_mem,hfg⟩ := Metric.mem_closure_iff.mp hdense (ε / 3) (by linarith)
  rw [dist_eq_norm] at hfg
  have hg_lim := Metric.tendsto_atTop.mp (tas hm hg_mem) (ε / 3) (by linarith)
  obtain ⟨N,hN⟩ := hg_lim
  refine ⟨max N 1,fun n hn => ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖avg m f n - avg m g n‖ ≤ ‖f - g‖ := nas m f g (le_trans (le_max_right _ _) hn)
  have h2 : ‖avg m g n - fourierCoeff (T := π) g 0‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN n (le_trans (le_max_left _ _) hn)
  have h3 : ‖fourierCoeff (T := π) g 0 - fourierCoeff (T := π) f 0‖ ≤ ‖f - g‖ := by
    rw [norm_sub_rev]
    exact nfz f g
  have htri : ‖avg m f n - fourierCoeff (T := π) f 0‖ ≤
      ‖avg m f n - avg m g n‖+‖avg m g n - fourierCoeff (T := π) g 0‖ +
      ‖fourierCoeff (T := π) g 0 - fourierCoeff (T := π) f 0‖ := by
    calc ‖avg m f n - fourierCoeff (T := π) f 0‖
       =‖(avg m f n - avg m g n)+(avg m g n - fourierCoeff (T := π) g 0) +
            (fourierCoeff (T := π) g 0 - fourierCoeff (T := π) f 0)‖ := by
          congr 1; ring
      _ ≤ ‖(avg m f n - avg m g n)+(avg m g n - fourierCoeff (T := π) g 0)‖ +
            ‖fourierCoeff (T := π) g 0 - fourierCoeff (T := π) f 0‖ := norm_add_le _ _
      _ ≤ ‖avg m f n - avg m g n‖+‖avg m g n - fourierCoeff (T := π) g 0‖ +
            ‖fourierCoeff (T := π) g 0 - fourierCoeff (T := π) f 0‖ := by
          gcongr; exact norm_add_le _ _
  linarith

noncomputable def lP (f : ℝ → ℂ) (hper : Function.Periodic f π)
    (hcont : Continuous f) : C(AddCircle π,ℂ) :=
  ⟨Quotient.lift f (fun x y h => by
    have h' : -x+y ∈ AddSubgroup.zmultiples π := QuotientAddGroup.leftRel_apply.mp h
    rw [AddSubgroup.mem_zmultiples_iff] at h'
    rcases h' with ⟨k,hk⟩
    have hyx : y=x+k*π := by
      have : (k : ℝ)*π=-x+y := by simpa [zsmul_eq_mul] using hk
      linarith
    rw [hyx]
    exact (hper.int_mul k x).symm),
   continuous_quot_lift _ hcont⟩

lemma lPc (f : ℝ → ℂ) (hper : Function.Periodic f π)
    (hcont : Continuous f) (x : ℝ) :
    lP f hper hcont (x : AddCircle π)=f x := rfl

lemma tcp {m : ℤ} (hm : m ≠ 0) (f : ℝ → ℝ)
    (hper : Function.Periodic f π) (hcont : Continuous f) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ))*∑ k ∈ Finset.Icc 1 n,f ((k : ℝ)*(m : ℝ)))
      atTop (𝓝 ((1 / π)*∫ x in (0 : ℝ)..π,f x)) := by
  let g : C(AddCircle π,ℂ) :=
    lP (fun x => (f x : ℂ)) (fun x => by simp [hper x]) (Complex.continuous_ofReal.comp hcont)
  have hg_coe : ∀ x : ℝ,g (x : AddCircle π)=(f x : ℂ) := fun _ => rfl
  have hlim := Complex.continuous_re.continuousAt.tendsto.comp (tac hm g)
  have hfc : (fourierCoeff (T := π) g 0).re=(1 / π)*∫ x in (0 : ℝ)..π,f x := by
    rw [fourierCoeff_eq_intervalIntegral g 0 0]
    simp only [neg_zero,fourier_zero,one_smul,zero_add]
    simp_rw [hg_coe]
    rw [intervalIntegral.integral_ofReal]
    simp [Complex.real_smul]
  rw [hfc] at hlim
  refine hlim.congr (fun n => ?_)
  simp only [Function.comp_apply,avg]
  simp_rw [hg_coe]
  rw [← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_one,
    ← Complex.ofReal_div,← Complex.ofReal_mul,Complex.ofReal_re]

end A
open A in

theorem OMA.solution : type_of% @OMA.S_oeis_a060294.main := by
  intro m hm
  constructor
  · have hlim := tcp hm (fun x => |Real.sin x|)
      (fun x => by simp [Real.sin_add_pi]) (continuous_abs.comp Real.continuous_sin)
    have hint : (1 / π)*∫ x in (0 : ℝ)..π,|Real.sin x|=2 / π := by
      have heq : ∫ x in (0 : ℝ)..π,|Real.sin x|=∫ x in (0 : ℝ)..π,Real.sin x := by
        refine intervalIntegral.integral_congr (fun x hx => ?_)
        rw [Set.uIcc_of_le pi_pos.le] at hx
        exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hx)
      rw [heq,integral_sin,Real.cos_zero,Real.cos_pi]
      ring
    rwa [hint] at hlim
  · have hlim := tcp hm (fun x => |Real.cos x|)
      (fun x => by simp [Real.cos_add_pi]) (continuous_abs.comp Real.continuous_cos)
    have hint : (1 / π)*∫ x in (0 : ℝ)..π,|Real.cos x|=2 / π := by
      have hcont : Continuous (fun x : ℝ => |Real.cos x|) := continuous_abs.comp Real.continuous_cos
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont.intervalIntegrable 0 (π / 2))
        (hcont.intervalIntegrable (π / 2) π)
      have h1 : ∫ x in (0 : ℝ)..(π / 2),|Real.cos x| =
          ∫ x in (0 : ℝ)..(π / 2),Real.cos x := by
        refine intervalIntegral.integral_congr (fun x hx => ?_)
        rw [Set.uIcc_of_le (by linarith [pi_pos])] at hx
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1,pi_pos],hx.2⟩)
      have h2 : ∫ x in (π / 2)..π,|Real.cos x| =
          ∫ x in (π / 2)..π,-Real.cos x := by
        refine intervalIntegral.integral_congr (fun x hx => ?_)
        rw [Set.uIcc_of_le (by linarith [pi_pos])] at hx
        have hle : Real.cos x ≤ 0 := by
          have : Real.cos x=-Real.sin (x - π / 2) := by
            rw [Real.sin_sub_pi_div_two]; ring
          rw [this]
          have hsin : 0 ≤ Real.sin (x - π / 2) :=
            Real.sin_nonneg_of_mem_Icc ⟨by linarith [hx.1],by linarith [hx.2,pi_pos]⟩
          linarith
        exact abs_of_nonpos hle
      rw [← hsplit,h1,h2,intervalIntegral.integral_neg,integral_cos,integral_cos,
        Real.sin_zero,Real.sin_pi_div_two,Real.sin_pi]
      ring
    rwa [hint] at hlim
