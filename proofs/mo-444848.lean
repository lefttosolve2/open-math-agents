import OMAStatements.S_mo_444848

open MeasureTheory Set
open scoped InnerProductSpace FourierTransform

open OMA.S_mo_444848

namespace OMA.P_mo_444848

noncomputable section

noncomputable def badCoeff (x : ℝ) : ℂ :=
  (Ioi (1 : ℝ)).indicator (fun y : ℝ => ((y : ℂ)⁻¹)) x

private theorem bad_measurable : Measurable badCoeff := by
  exact (Complex.continuous_ofReal.measurable.inv).indicator measurableSet_Ioi

/-- The coefficient of the zero-frequency plane wave for this vector does not exist. -/
theorem bad_not_integrable : ¬ Integrable badCoeff volume := by
  intro h
  have h₁ : IntegrableOn (fun x : ℝ => ((x : ℂ)⁻¹)) (Ioi 1) volume := by
    exact (integrable_indicator_iff measurableSet_Ioi).mp h
  have h₂ : IntegrableOn (fun x : ℝ => x⁻¹) (Ioi 1) volume := by
    apply h₁.norm.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hp : 0 ≤ x := by have := mem_Ioi.mp hx; linarith
    simp [Real.norm_eq_abs, abs_of_nonneg hp]
  have h₃ : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioi 1) volume := by
    simpa only [Real.rpow_neg_one] using h₂
  have := (integrableOn_Ioi_rpow_iff (s := (-1 : ℝ)) (show (0 : ℝ) < 1 by norm_num)).mp h₃
  linarith

theorem bad_square_integrable : Integrable (fun x => ‖badCoeff x‖ ^ (2 : ℕ)) volume := by
  have h : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hi := (integrable_indicator_iff measurableSet_Ioi).mpr h
  apply hi.congr
  filter_upwards with x
  simp only [badCoeff]
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · have hx₀ : 0 ≤ x := by have := mem_Ioi.mp hx; linarith
    simp [hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx₀, inv_pow]
  · simp [hx]

theorem bad_memLp : MemLp badCoeff 2 volume :=
  (memLp_two_iff_integrable_sq_norm bad_measurable.aestronglyMeasurable).mpr bad_square_integrable

noncomputable def hVector : H := bad_memLp.toLp badCoeff

noncomputable def translateS (t : ℝ) : S →L[ℂ] S :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (Function.HasTemperateGrowth.id.add (Function.HasTemperateGrowth.const t))
    (isometry_add_right t).antilipschitz

noncomputable def translateH (t : ℝ) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => x+t) (measurePreserving_add_right volume t)

noncomputable def L₀ : S →L[ℂ] S := translateS 1 + translateS (-1)
noncomputable def LH : H →L[ℂ] H :=
  (translateH 1).toContinuousLinearMap + (translateH (-1)).toContinuousLinearMap

theorem translateS_apply (t : ℝ) (f : S) (x : ℝ) : (translateS t f) x = f (x+t) := rfl

theorem deriv_translateS (t : ℝ) (f : S) : D (translateS t f) = translateS t (D f) := by
  ext x
  rw [translateS_apply, SchwartzMap.derivCLM_apply, SchwartzMap.derivCLM_apply]
  exact deriv_comp_add_const f t x

theorem L₀_commutes_laplacian (f : S) : D (D (L₀ f)) = L₀ (D (D f)) := by
  simp [L₀, deriv_translateS]

theorem oneWave_acts (f : S) : oneWave f = ∫ x, f x := rfl

theorem oneWave_eigen (f : S) : oneWave (L₀ f) = (2 : ℂ) * oneWave f := by
  simp only [oneWave_acts, L₀, add_apply]
  rw [integral_add (SchwartzMap.integrable _) (SchwartzMap.integrable _)]
  simp only [translateS_apply, integral_add_right_eq_self]
  ring

open scoped InnerProductSpace

theorem translateH_inv (t : ℝ) (u : H) : translateH t (translateH (-t) u) = u := by
  change Lp.compMeasurePreserving (fun x : ℝ => x+t) _
    (Lp.compMeasurePreserving (fun x : ℝ => x + -t) _ u) = u
  rw [← Lp.compMeasurePreserving_comp_apply]
  have hf : (fun x : ℝ => x + -t) ∘ (fun x : ℝ => x+t) = id := by
    ext x; simp
  simp [hf]

theorem translateH_inner (t : ℝ) (u v : H) :
    ⟪translateH t u, v⟫_ℂ = ⟪u, translateH (-t) v⟫_ℂ := by
  simpa only [translateH_inv] using (translateH t).inner_map_map u (translateH (-t) v)

theorem LH_selfAdjoint : IsSelfAdjoint LH := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change ⟪translateH 1 u + translateH (-1) u, v⟫_ℂ =
    ⟪u, translateH 1 v + translateH (-1) v⟫_ℂ
  simp only [inner_add_left, inner_add_right, translateH_inner, neg_neg]
  abel

theorem translateH_on_S (t : ℝ) (f : S) :
    translateH t (f.toLp 2 volume) = (translateS t f).toLp 2 volume := by
  change Lp.compMeasurePreserving (fun x : ℝ => x+t) _ (f.toLp 2 volume) = _
  exact Lp.toLp_compMeasurePreserving _ _

theorem LH_on_S (f : S) : LH (f.toLp 2 volume) = (L₀ f).toLp 2 volume := by
  change translateH 1 (f.toLp 2 volume) + translateH (-1) (f.toLp 2 volume) =
    (SchwartzMap.toLpCLM ℂ ℂ 2 volume) (translateS 1 f + translateS (-1) f)
  rw [map_add, translateH_on_S, translateH_on_S]
  rfl

noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩

noncomputable def positiveTest : S :=
  (bump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    ((Complex.ofRealCLM.contDiff).comp bump.contDiff)

theorem oneWave_nonzero : oneWave ≠ 0 := by
  intro h
  have he : oneWave positiveTest = 0 := by rw [h]; rfl
  rw [oneWave_acts] at he
  change (∫ x, (bump x : ℂ)) = 0 at he
  have hm := integral_ofReal (μ := (volume : Measure ℝ)) (𝕜 := ℂ) (f := fun x : ℝ => (bump x : ℝ))
  exact (ne_of_gt (bump.integral_pos (μ := volume))) (Complex.ofReal_eq_zero.mp (hm.symm.trans he))

private theorem hVector_ae : ⇑hVector =ᵐ[volume] badCoeff := bad_memLp.coeFn_toLp

theorem hVector_ne : hVector ≠ 0 := by
  intro he
  apply bad_not_integrable
  have hzero := Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))
  apply (integrable_zero ℝ ℂ (volume : Measure ℝ)).congr
  exact hzero.symm.trans (by simpa only [he] using hVector_ae)

noncomputable def unitVector : H := (↑‖hVector‖ : ℂ)⁻¹ • hVector

theorem unitVector_norm : ‖unitVector‖ = 1 := by
  have hn : 0 < ‖hVector‖ := norm_pos_iff.mpr hVector_ne
  rw [unitVector, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn,
    inv_mul_cancel₀ hn.ne']

theorem exists_basis : ∃ (w : Set H) (b : HilbertBasis w ℂ H) (i : w), b i = unitVector := by
  classical
  have hs : Orthonormal ℂ (Subtype.val : ({unitVector} : Set H) → H) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val = unitVector := i.property
    have hj : j.val = unitVector := j.property
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    simp [hj,hij,inner_self_eq_norm_sq_to_K,unitVector_norm]
  obtain ⟨w,b,hw,hb⟩ := hs.exists_hilbertBasis_extension
  refine ⟨w,b,⟨unitVector,hw (mem_singleton _)⟩,?_⟩
  exact congrFun hb _

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩

theorem basis_countable {ι : Type} (b : HilbertBasis ι ℂ H) : Countable ι := by
  classical
  let B (i : ι) := Metric.ball (b i) (1/2)
  apply Pairwise.countable_of_isOpen_disjoint (s := B) _ (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i,Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro x hi hj
  have hd : dist (b i) (b j) < 1 := by
    have h₁ := Metric.mem_ball.mp hi
    have h₂ := Metric.mem_ball.mp hj
    have ht := dist_triangle_left (b i) (b j) x
    linarith
  have h₁ := (orthonormal_iff_ite.mp b.orthonormal) i i
  have h₂ := (orthonormal_iff_ite.mp b.orthonormal) j j
  have h₃ := (orthonormal_iff_ite.mp b.orthonormal) i j
  have h₄ := (orthonormal_iff_ite.mp b.orthonormal) j i
  simp only [if_true, if_neg hij, if_neg (Ne.symm hij)] at h₁ h₂ h₃ h₄
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (b i - b j)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h₁,h₂,h₃,h₄] at h
  have hc : (2 : ℂ) = (↑‖b i-b j‖ : ℂ)^2 := by
    convert h using 1 <;> norm_num
  have hn : (2 : ℝ) = ‖b i-b j‖^2 := by exact_mod_cast hc
  rw [dist_eq_norm] at hd
  nlinarith [norm_nonneg (b i - b j)]

private theorem unitVector_ae : ⇑unitVector =ᵐ[volume]
    (fun x => (↑‖hVector‖ : ℂ)⁻¹ * badCoeff x) := by
  filter_upwards [Lp.coeFn_smul (↑‖hVector‖ : ℂ)⁻¹ hVector,hVector_ae] with x h₁ h₂
  simpa only [unitVector, Pi.smul_apply,smul_eq_mul,h₂] using h₁

private theorem badCoeff_conj (x : ℝ) : star (badCoeff x) = badCoeff x := by
  by_cases h : x ∈ Ioi (1 : ℝ) <;> simp [badCoeff,h]

theorem unitVector_pairing_fails : ¬ Integrable (fun x : ℝ => ⟪unitVector x,(2:ℂ)⟫_ℂ) volume := by
  intro hi
  have hn : (↑‖hVector‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.mpr hVector_ne)
  have h₁ : Integrable (fun x : ℝ => (2 * (↑‖hVector‖ : ℂ)⁻¹) * badCoeff x) volume := by
    apply hi.congr
    filter_upwards [unitVector_ae] with x hx
    rw [hx]
    simp [RCLike.inner_apply, show starRingEnd ℂ (badCoeff x) = badCoeff x from badCoeff_conj x]
    ring
  apply bad_not_integrable
  apply (h₁.const_mul (2 * (↑‖hVector‖ : ℂ)⁻¹)⁻¹).congr
  filter_upwards with x
  field_simp

/-- The canonical Hilbert coordinate is the stated integral on Schwartz inputs. -/
theorem coefficient_agrees {ι : Type} (b : HilbertBasis ι ℂ H) (f : S) (j : ι) :
    b.repr (LH (f.toLp 2 volume)) j = ∫ x : ℝ, ⟪b j x, (L₀ f) x⟫_ℂ := by
  rw [HilbertBasis.repr_apply_apply, LH_on_S, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [SchwartzMap.coeFn_toLp (L₀ f) 2 volume] with x hx
  rw [hx]

open scoped FourierTransform

theorem shift_fourier (t : ℝ) (f : S) (ξ : ℝ) : 𝓕 (⇑(translateS t f)) ξ =
    (Real.fourierChar (⟪t,ξ⟫_ℝ) : ℂ) * 𝓕 (⇑f) ξ := by
  exact congrFun
    (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume (innerₗ ℝ) (⇑f) t) ξ

theorem L₀_fourier (f : S) (ξ : ℝ) :
    𝓕 (⇑(L₀ f)) ξ =
    ((Real.fourierChar (⟪(1:ℝ),ξ⟫_ℝ) : ℂ) +
     (Real.fourierChar (⟪(-1:ℝ),ξ⟫_ℝ) : ℂ)) * 𝓕 (⇑f) ξ := by
  rw [← congrFun (SchwartzMap.fourier_coe (L₀ f)) ξ]
  change (SchwartzMap.fourierTransformCLM ℂ (translateS 1 f + translateS (-1) f)) ξ = _
  rw [map_add]
  change (𝓕 (translateS 1 f)) ξ + (𝓕 (translateS (-1) f)) ξ = _
  rw [congrFun (SchwartzMap.fourier_coe _) ξ,congrFun (SchwartzMap.fourier_coe _) ξ,
    shift_fourier,shift_fourier,add_mul]

private theorem bump_outside {x : ℝ} (hx : (1/4 : ℝ) ≤ |x|) : bump x = 0 := by
  by_contra hn
  have hb : x ∈ Function.support bump := hn
  rw [bump.support_eq] at hb
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hb
  exact (not_lt_of_ge hx) hb

theorem L₀_not_scalar : ∃ f : S, f 1 = 0 ∧ L₀ f 1 ≠ 0 := by
  have hb₀ : bump 0 = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by change (0 : ℝ) ≤ 1/8; norm_num))
  have hb₁ : bump 1 = 0 := bump_outside (by norm_num)
  have hb₂ : bump 2 = 0 := bump_outside (by norm_num)
  refine ⟨positiveTest,?_,?_⟩
  · change (bump 1 : ℂ) = 0
    simp [hb₁]
  · change (bump (1+1) : ℂ) + (bump (1+(-1)) : ℂ) ≠ 0
    rw [show (1:ℝ)+1=2 by norm_num,show (1:ℝ)+(-1)=0 by norm_num,hb₂,hb₀]
    norm_num

theorem oneWave_not_L2 : ¬ MemLp (fun _ : ℝ => (1 : ℂ)) 2 volume := by
  rw [memLp_const_iff (by norm_num : (2 : ENNReal) ≠ 0)
    (by norm_num : (2 : ENNReal) ≠ ⊤)]
  simp

end

end OMA.P_mo_444848

open OMA.S_mo_444848 OMA.P_mo_444848 in
theorem OMA.solution : type_of% @OMA.S_mo_444848.main := by
  refine ⟨LH,L₀,fun ξ => (Real.fourierChar (⟪(1:ℝ),ξ⟫_ℝ) : ℂ) +
    (Real.fourierChar (⟪(-1:ℝ),ξ⟫_ℝ) : ℂ),LH_selfAdjoint,LH_on_S,L₀_commutes_laplacian,
    L₀_fourier,L₀_not_scalar,oneWave_nonzero,oneWave_not_L2,oneWave_eigen,?_⟩
  obtain ⟨w,b,i,hi⟩ := exists_basis
  refine ⟨w,b,i,basis_countable b,fun f => b.hasSum_repr _,coefficient_agrees b,?_⟩
  rw [hi]
  exact unitVector_pairing_fails
