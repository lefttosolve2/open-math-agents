import OMAStatements.S_mo_220463

open MeasureTheory Set Filter Real Complex UnitAddTorus AddCircle
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace OMA.S_mo_220463

local instance proofHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance proofHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

section
theorem tone_norm (v t : ℝ) : ‖tone v t‖=1 := by simp [tone,Complex.norm_exp]

theorem tone_mul (v w t : ℝ) : tone v t*tone w t = tone (v+w) t := by
  unfold tone; rw [←Complex.exp_add]; congr 1; push_cast; ring

theorem character_on_flow {d : Type*} [Fintype d] (ω : d → ℝ) (k : d → ℤ) (t : ℝ) :
    mFourier k (flow ω t) = tone (frequency ω k) t := by
  unfold mFourier flow
  simp only [ContinuousMap.coe_mk, fourier_coe_apply,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_one,div_one]
  unfold tone frequency
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem tone_bound (v : ℝ) (hv : v ≠ 0) (T : ℝ) (ht : 0 < T) :
    ‖average (tone v) T‖ ≤ (2/|v|)/T := by
  let c := (v:ℂ)*Complex.I
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hv) Complex.I_ne_zero
  have eq (t:ℝ) : tone v t = Complex.exp (c*t) := by unfold tone c; push_cast; congr 1; ring
  unfold average; simp_rw [eq]
  rw [integral_exp_mul_complex hc,norm_mul,norm_inv,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have h (t:ℝ) : ‖Complex.exp (c*t)‖ = 1 := by rw [← eq,tone_norm]
  have b := norm_sub_le (Complex.exp (c*T)) (Complex.exp (c*(0:ℝ)))
  rw [h,h] at b
  have nc : ‖c‖=|v| := by simp [c,Real.norm_eq_abs]
  rw [nc,div_eq_inv_mul (2/|v|) T]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (abs_nonneg _)) (inv_nonneg.mpr ht.le)

theorem mean_tone (v : ℝ) : Tendsto (average (tone v)) atTop (𝓝 (if v=0 then 1 else 0)) := by
  by_cases h : v=0
  · subst v; simp only [if_pos rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp [average,tone,ht.ne',smul_eq_mul]
  · rw [if_neg h,tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ((tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_div_atTop (2/|v|))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact tone_bound v h t ht
end

section
theorem flow_cont {d : Type*} (ω : d → ℝ) : Continuous (flow ω) := by
  apply continuous_pi; intro i
  exact (AddCircle.continuous_mk' (1:ℝ)).comp (by fun_prop)

theorem sample_cont {d : Type*} [Fintype d] (ω : d → ℝ) (f : C(UnitAddTorus d,ℂ)) (ν : ℝ) :
    Continuous (sample ω f ν) :=
  (f.continuous.comp (flow_cont ω)).mul (by unfold tone; fun_prop)

theorem mono_mean {d : Type*} [Fintype d] (ω : d → ℝ) (k : d → ℤ) (ν : ℝ) :
    Tendsto (bohr ω (mFourier k) ν) atTop (𝓝 (if frequency ω k=ν then 1 else 0)) := by
  have eq : sample ω (mFourier k) ν = tone (frequency ω k - ν) := by
    funext t; rw [sample,character_on_flow,tone_mul,sub_eq_add_neg]
  simp only [bohr,eq]; simpa [sub_eq_zero] using mean_tone (frequency ω k-ν)

theorem bohr_add {d : Type*} [Fintype d] (ω : d → ℝ) (f g : C(UnitAddTorus d,ℂ)) (ν T : ℝ) :
    bohr ω (f+g) ν T = bohr ω f ν T + bohr ω g ν T := by
  have eq (t : ℝ) : sample ω (f+g) ν t = sample ω f ν t+sample ω g ν t := by simp [sample,add_mul]
  unfold bohr average; simp_rw [eq]
  rw [intervalIntegral.integral_add ((sample_cont ω f ν).intervalIntegrable 0 T) ((sample_cont ω g ν).intervalIntegrable 0 T),mul_add]

theorem bohr_smul {d : Type*} [Fintype d] (ω : d → ℝ) (c : ℂ) (f : C(UnitAddTorus d,ℂ)) (ν T : ℝ) :
    bohr ω (c • f) ν T = c * bohr ω f ν T := by
  have eq (t : ℝ) : sample ω (c • f) ν t = c*sample ω f ν t := by simp [sample,mul_assoc]
  unfold bohr average; simp_rw [eq]; rw [intervalIntegral.integral_const_mul]; ring

theorem bohr_bound {d : Type*} [Fintype d] (ω : d → ℝ) (f : C(UnitAddTorus d,ℂ)) (ν T : ℝ) (hT : 0<T) :
    ‖bohr ω f ν T‖ ≤ ‖f‖ := by
  have eq (t : ℝ) : ‖sample ω f ν t‖ ≤ ‖f‖ := by
    rw [sample,norm_mul,tone_norm,mul_one]; exact f.norm_coe_le_norm _
  have th := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=T) (fun t _ => eq t)
  rw [sub_zero,abs_of_pos hT] at th
  unfold bohr average; rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT]
  calc
    _ ≤ T⁻¹*(‖f‖*T) := mul_le_mul_of_nonneg_left th (inv_nonneg.mpr hT.le)
    _ = ‖f‖ := by field_simp
end

section
theorem total_power_series {d : Type*} [Fintype d] (f : C(UnitAddTorus d,ℂ)) :
    HasSum (fun k : d → ℤ => ‖mFourierCoeff f k‖^2) (∫ x, ‖f x‖^2) := by
  have h := hasSum_sq_mFourierCoeff (d:=d) (f.toLp 2 volume ℂ)
  simp_rw [mFourierCoeff_toLp] at h
  have eq : (∫ x, ‖f.toLp 2 volume ℂ x‖^2) = ∫ x, ‖f x‖^2 := by
    apply integral_congr_ae
    have he : ⇑(f.toLp 2 volume ℂ) =ᵐ[volume] ⇑f := ContinuousMap.coeFn_toLp volume f
    filter_upwards [he] with x hx
    rw [hx]
  rwa [eq] at h

theorem line_mass {d : Type*} [Fintype d] (ω : d → ℝ) (hω : Function.Injective (frequency ω))
    (f : C(UnitAddTorus d,ℂ)) (k : d → ℤ) :
    power ω f {frequency ω k} = ENNReal.ofReal (‖mFourierCoeff f k‖^2) := by
  classical
  rw [power,Measure.sum_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_single k]
  · simp [Measure.smul_apply,smul_eq_mul]
  · intro j hj
    simp [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (measurableSet_singleton _),hω.ne hj]

theorem off_support {d : Type*} [Fintype d] (ω : d → ℝ) (f : C(UnitAddTorus d,ℂ)) :
    power ω f (range (frequency ω))ᶜ = 0 := by
  classical
  have h : MeasurableSet (range (frequency ω))ᶜ := (Set.countable_range _).measurableSet.compl
  rw [power,Measure.sum_apply _ h]
  apply ENNReal.tsum_eq_zero.mpr
  intro k
  simp [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ h]
end

section
variable {d : Type*} [Fintype d]

def coeffMap (k : d → ℤ) : C(UnitAddTorus d, ℂ) →ₗ[ℂ] ℂ where
  toFun f := mFourierCoeff f k
  map_add' f g := by
    simp only [mFourierCoeff,ContinuousMap.add_apply, smul_add]
    rw [integral_add]
    all_goals exact (Continuous.smul (mFourier (-k)).continuous (by fun_prop)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  map_smul' c f := by
    simp only [mFourierCoeff,ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm (mFourier (-k) _) c]
    rw [integral_const_mul]

theorem coeff_bound (k : d → ℤ) (f : C(UnitAddTorus d,ℂ)) :
    ‖coeffMap k f‖ ≤ ‖f‖ := by
  have bound (x : UnitAddTorus d) : ‖mFourier (-k) x • f x‖ ≤ ‖f‖ := by
    rw [norm_smul]
    simpa [mFourier_norm] using mul_le_mul ((mFourier (-k)).norm_coe_le_norm x)
      (f.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _)
  simpa [coeffMap,mFourierCoeff] using norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus d))) (Eventually.of_forall bound)

theorem coeff_character (k j : d → ℤ) :
    coeffMap k (mFourier j) = (if k=j then 1 else 0) := by
  change mFourierCoeff (mFourier j) k = _
  rw [← mFourierCoeff_toLp, ← mFourierBasis_repr, HilbertBasis.repr_apply_apply, coe_mFourierBasis]
  exact (orthonormal_iff_ite.mp orthonormal_mFourier) k j
end

section
variable {d : Type*} [Fintype d]

def timeMap (ω : d → ℝ) (ν T : ℝ) : C(UnitAddTorus d, ℂ) →ₗ[ℂ] ℂ where
  toFun f := bohr ω f ν T
  map_add' f g := bohr_add ω f g ν T
  map_smul' c f := bohr_smul ω c f ν T

theorem extend_mean (ω : d → ℝ) (ν : ℝ) (L : C(UnitAddTorus d,ℂ) →ₗ[ℂ] ℂ)
    (bound : ∀ f, ‖L f‖ ≤ ‖f‖)
    (mono : ∀ k, Tendsto (bohr ω (mFourier k) ν) atTop (𝓝 (L (mFourier k))))
    (f : C(UnitAddTorus d,ℂ)) : Tendsto (bohr ω f ν) atTop (𝓝 (L f)) := by
  let S := Submodule.span ℂ (range (mFourier (d := d)))
  have pol (g : C(UnitAddTorus d,ℂ)) (hg : g ∈ S) :
      Tendsto (fun T => timeMap ω ν T g) atTop (𝓝 (L g)) := by
    induction hg using Submodule.span_induction with
    | mem _ h => obtain ⟨k,rfl⟩ := h; exact mono k
    | zero => simp
    | add x y _ _ hx hy => simpa using hx.add hy
    | smul c x _ hx => simpa using hx.const_smul c
  have hf : f ∈ closure (S : Set C(UnitAddTorus d,ℂ)) := by
    rw [← Submodule.topologicalClosure_coe]
    change f ∈ (Submodule.span ℂ (range (mFourier (d:=d)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    trivial
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hf (ε/3) (by linarith)
  filter_upwards [(Metric.tendsto_nhds.mp (pol g hg)) (ε/3) (by linarith),eventually_gt_atTop (0:ℝ)] with T hmid hT
  have left : dist (timeMap ω ν T f) (timeMap ω ν T g) ≤ dist f g := by
    simpa only [dist_eq_norm,← map_sub] using (show ‖timeMap ω ν T (f-g)‖ ≤ ‖f-g‖ from bohr_bound ω (f-g) ν T hT)
  have right : dist (L g) (L f) ≤ dist f g := by
    rw [dist_comm (L g) (L f),dist_eq_norm,← map_sub,dist_eq_norm]
    exact bound _
  change dist (timeMap ω ν T f) (L f) < ε
  linarith [dist_triangle4 (timeMap ω ν T f) (timeMap ω ν T g) (L g) (L f)]

theorem mean_line (ω : d → ℝ) (hω : Function.Injective (frequency ω))
    (f : C(UnitAddTorus d,ℂ)) (k : d → ℤ) :
    Tendsto (bohr ω f (frequency ω k)) atTop (𝓝 (mFourierCoeff f k)) := by
  apply extend_mean ω (frequency ω k) (coeffMap k) (coeff_bound k)
  intro j
  rw [coeff_character]
  simpa [hω.eq_iff,eq_comm] using mono_mean ω j (frequency ω k)

theorem mean_off (ω : d → ℝ) (f : C(UnitAddTorus d,ℂ)) (ν : ℝ) (hν : ν ∉ range (frequency ω)) :
    Tendsto (bohr ω f ν) atTop (𝓝 0) := by
  apply extend_mean ω ν (0 : C(UnitAddTorus d,ℂ) →ₗ[ℂ] ℂ) (by simp)
  intro j
  have h : frequency ω j ≠ ν := fun he => hν ⟨j,he⟩
  simpa [h] using mono_mean ω j ν
end

section
variable {d : Type*} [Fintype d]

theorem unbounded_peak (ω : d → ℝ) (hω : Function.Injective (frequency ω))
    (f : C(UnitAddTorus d,ℂ)) (k : d → ℤ) (hk : mFourierCoeff f k ≠ 0) :
    Tendsto (periodogram ω f (frequency ω k)) atTop atTop := by
  have p : 0 < ‖mFourierCoeff f k‖ ^ 2 := pow_pos (norm_pos_iff.mpr hk) _
  have h := Tendsto.atTop_mul_pos p (tendsto_id : Tendsto (fun T : ℝ => T) atTop atTop) ((mean_line ω hω f k).norm.pow 2)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  simp only [bohr,average,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT,periodogram]
  field_simp <;> rfl
end

section
local instance circleHaarInv : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d]

def shift (f : C(UnitAddTorus d,ℂ)) (y : UnitAddTorus d) : C(UnitAddTorus d,ℂ) :=
  ⟨fun x => f (x+y), f.continuous.comp (continuous_id.add continuous_const)⟩

theorem char_add_arg (k : d → ℤ) (x y : UnitAddTorus d) :
    mFourier k (x+y) = mFourier k x * mFourier k y := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,smul_add,toCircle_add,Circle.coe_mul,Finset.prod_mul_distrib]

theorem coeff_shift (f : C(UnitAddTorus d,ℂ)) (y : UnitAddTorus d) (k : d → ℤ) :
    mFourierCoeff (shift f y) k = mFourier k y * mFourierCoeff f k := by
  have cancel : mFourier k y * mFourier (-k) y = 1 := by rw [← mFourier_add,add_neg_cancel,mFourier_zero]; rfl
  unfold mFourierCoeff
  simp only [smul_eq_mul,shift,ContinuousMap.coe_mk]
  calc
    _ = ∫ x, mFourier k y * (mFourier (-k) (x+y) * f (x+y)) := by
      apply integral_congr_ae; filter_upwards with x
      rw [char_add_arg]
      calc
        _ = (mFourier k y * mFourier (-k) y) * (mFourier (-k) x * f (x+y)) := by rw [cancel,one_mul]
        _ = _ := by ring
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      exact integral_add_right_eq_self (fun x => mFourier (-k) x * f x) y

def correlation (ω : d → ℝ) (f : C(UnitAddTorus d,ℂ)) (s : ℝ) : ℂ :=
  ∫ x, conj (f x) * f (x+flow ω s)

theorem corr_series (ω : d → ℝ) (f : C(UnitAddTorus d,ℂ)) (s : ℝ) :
    HasSum (fun k => (‖mFourierCoeff f k‖^2 : ℝ) * tone (frequency ω k) s) (correlation ω f s) := by
  let g := shift f (flow ω s)
  have h := hasSum_prod_mFourierCoeff (f.toLp 2 volume ℂ) (g.toLp 2 volume ℂ)
  simp_rw [mFourierCoeff_toLp] at h
  have eq : (∫ x, conj (f.toLp 2 volume ℂ x) * g.toLp 2 volume ℂ x) = correlation ω f s := by
    apply integral_congr_ae
    have hf : ⇑(f.toLp 2 volume ℂ) =ᵐ[volume] ⇑f := ContinuousMap.coeFn_toLp volume f
    have hg : ⇑(g.toLp 2 volume ℂ) =ᵐ[volume] ⇑g := ContinuousMap.coeFn_toLp volume g
    filter_upwards [hf,hg] with x hx hy
    rw [hx,hy]; rfl
  rw [eq] at h
  apply h.congr_fun
  intro k
  dsimp only [g]
  rw [coeff_shift,character_on_flow,mul_left_comm,Complex.conj_mul',Complex.ofReal_pow,mul_comm]

theorem flow_add (ω : d → ℝ) (s t : ℝ) : flow ω (s+t) = flow ω s+flow ω t := by
  funext i
  change ((ω i*(s+t)/(2*Real.pi) : ℝ) : UnitAddCircle) = ((ω i*s/(2*Real.pi) : ℝ): UnitAddCircle) + ((ω i*t/(2*Real.pi) : ℝ): UnitAddCircle)
  rw [← QuotientAddGroup.mk_add]
  congr 1
  ring

theorem corr_mean (ω : d → ℝ) (hω : Function.Injective (frequency ω))
    (f : C(UnitAddTorus d,ℂ)) (s : ℝ) :
    Tendsto (average (fun t => conj (f (flow ω t)) * f (flow ω (t+s)))) atTop (𝓝 (correlation ω f s)) := by
  let g : C(UnitAddTorus d,ℂ) := ⟨fun x => conj (f x) * f (x+flow ω s),
    (Complex.continuous_conj.comp f.continuous).mul (shift f (flow ω s)).continuous⟩
  have h := mean_line ω hω g 0
  have e : sample ω g 0 = fun t => conj (f (flow ω t)) * f (flow ω (t+s)) := by
    funext t; simp [sample,g,tone,flow_add]
  simpa [frequency,bohr,e,g,mFourierCoeff,mFourier_zero,correlation] using h
end

section
variable {d : Type*} [Fintype d]

theorem whole_mass (ω : d → ℝ) (f : C(UnitAddTorus d,ℂ)) :
    power ω f univ = ENNReal.ofReal (∫ x, ‖f x‖^2) := by
  classical
  rw [power,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
  rw [← (total_power_series f).tsum_eq]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (total_power_series f).summable).symm

theorem spectral_identity (ω : d → ℝ) (f : C(UnitAddTorus d,ℂ)) (s : ℝ) :
    (∫ ν, tone ν s ∂power ω f) = correlation ω f s := by
  classical
  rw [power, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul] using (corr_series ω f s).tsum_eq

theorem independent (ω : d → ℝ) (h : ∀ k ≠ 0, frequency ω k ≠ 0) :
    Function.Injective (frequency ω) := by
  intro j k he
  by_contra hh
  apply h (j-k) (sub_ne_zero.mpr hh)
  simp [frequency,sub_mul,Finset.sum_sub_distrib] at he ⊢
  linarith
end

section
theorem full :
    ∀ {d : Type} [Fintype d] (ω : d → ℝ) (f : C(UnitAddTorus d,ℂ)),
    (∀ k ≠ 0, frequency ω k ≠ 0) →
    (∀ s, Tendsto (average (fun t => conj (f (flow ω t)) * f (flow ω (t+s)))) atTop
      (𝓝 (∫ ν, tone ν s ∂power ω f))) ∧
    (power ω f univ = ENNReal.ofReal (∫ x, ‖f x‖^2)) ∧
    (power ω f (range (frequency ω))ᶜ = 0) ∧
    (∀ k, power ω f {frequency ω k} = ENNReal.ofReal (‖mFourierCoeff f k‖^2)) ∧
    (∀ k, Tendsto (bohr ω f (frequency ω k)) atTop (𝓝 (mFourierCoeff f k))) ∧
    (∀ ν ∉ range (frequency ω), Tendsto (bohr ω f ν) atTop (𝓝 0)) ∧
    (∀ k, mFourierCoeff f k ≠ 0 → Tendsto (periodogram ω f (frequency ω k)) atTop atTop) := by
  intro d _ ω f hi
  have h := independent ω hi
  refine ⟨?_,whole_mass ω f, off_support ω f,line_mass ω h f,mean_line ω h f,mean_off ω f,unbounded_peak ω h f⟩
  intro s
  rw [spectral_identity]
  exact corr_mean ω h f s
end

end OMA.S_mo_220463

theorem OMA.solution : type_of% @OMA.S_mo_220463.main := by
  exact OMA.S_mo_220463.full
