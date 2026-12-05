import OMAStatements.S_mo_410402

namespace OMA.S_mo_410402
open Set Real MeasureTheory

lemma area_eq : area = (volume : Measure Plane).restrict (Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
  rw [area, Measure.prod_restrict, Measure.volume_eq_prod]

lemma cont_integrable {g : Scalar} (hg : Continuous g) : Integrable g area := by
  rw [area_eq]
  exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

lemma cont_memLp {g : Scalar} (hg : Continuous g) : MemLp g 2 area := by
  rw [memLp_two_iff_integrable_sq hg.aestronglyMeasurable]
  exact cont_integrable (hg.pow 2)

lemma cs {a b : Scalar} (ha : MemLp a 2 area) (hb : MemLp b 2 area) :
    |∫ z, a z * b z ∂area| ≤ size a * size b := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := area) (p := 2) (q := 2) Real.HolderConjugate.two_two
    (by simpa using ha) (by simpa using hb)
  have e1 : ∀ c : Scalar, (∫ z, ‖c z‖ ^ (2:ℝ) ∂area) ^ (1/(2:ℝ)) = size c := by
    intro c
    rw [size, Real.sqrt_eq_rpow]
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    simp [Real.norm_eq_abs]
  rw [e1, e1] at h
  refine le_trans ?_ h
  refine le_trans (abs_integral_le_integral_abs) ?_
  apply le_of_eq
  congr 1
  funext z
  simp [abs_mul, Real.norm_eq_abs]

lemma integral_snd (h : ℝ → ℝ) : ∫ z, h z.2 ∂area = 2 * ∫ s in (0:ℝ)..1, h s := by
  have := integral_prod_mul (μ := (volume : Measure ℝ).restrict (Icc (-1) 1))
    (ν := (volume : Measure ℝ).restrict (Icc 0 1)) (fun _ => (1:ℝ)) h
  simp only [one_mul] at this
  rw [area, this, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  simp
  norm_num
  rw [integral_Icc_eq_integral_Ioc]

lemma fubini {k : Scalar} (hk : Continuous k) :
    ∫ z, k z ∂area = ∫ x in Icc (-1:ℝ) 1, ∫ s in (0:ℝ)..1, k (x, s) := by
  have hi := cont_integrable hk
  rw [area] at hi
  rw [area, integral_prod _ hi]
  congr 1
  funext x
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

lemma Jint (k : ℕ) : ∫ s in (0:ℝ)..1, (2*s-1)^(2*k) = 1/(2*k+1) := by
  have := intervalIntegral.integral_comp_mul_sub (a := (0:ℝ)) (b := 1) (fun x : ℝ => x^(2*k))
    (by norm_num : (2:ℝ) ≠ 0) 1
  rw [this, integral_pow]
  have h1 : ((2:ℝ)*0-1) = -1 := by norm_num
  have h2 : ((2:ℝ)*1-1) = 1 := by norm_num
  rw [h1, h2, one_pow, show 2*k+1 = (2*k)+1 from rfl, pow_succ, Even.neg_pow ⟨k, by ring⟩, one_pow]
  push_cast
  have : (2*(k:ℝ)+1) ≠ 0 := by positivity
  rw [smul_eq_mul]
  field_simp
  ring

noncomputable def Ff (n : ℕ) (s : ℝ) : ℝ := 1 - (2*s-1)^(2*n)
noncomputable def Gf (n : ℕ) (s : ℝ) : ℝ := -(2*s-1)^(2*n)
noncomputable def ff (n : ℕ) (s : ℝ) : ℝ := -(((2*n:ℕ):ℝ) * (2*s-1)^(2*n-1) * 2)
noncomputable def vf (n : ℕ) (s : ℝ) : ℝ := -s + (2*s-1)^(2*n+1) / (2*(2*n+1))

lemma hasDerivAt_pw (m : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => (2*s-1)^m) ((m:ℝ) * (2*s-1)^(m-1) * 2) s := by
  have h : HasDerivAt (fun s : ℝ => 2*s-1) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1
  exact (hasDerivAt_pow m (2*s-1)).comp s h

lemma hasDerivAt_F (n : ℕ) (s : ℝ) : HasDerivAt (Ff n) (ff n s) s := by
  have := (hasDerivAt_pw (2*n) s).const_sub 1
  unfold Ff ff; exact this

lemma hasDerivAt_G (n : ℕ) (s : ℝ) : HasDerivAt (Gf n) (ff n s) s := by
  have := (hasDerivAt_pw (2*n) s).neg
  unfold Gf ff; exact this

lemma hasDerivAt_v (n : ℕ) (s : ℝ) : HasDerivAt (vf n) (-Ff n s) s := by
  have h := (hasDerivAt_neg' (x := s)).add ((hasDerivAt_pw (2*n+1) s).div_const (2*(2*n+1)))
  have e : (-1 + ((2*n+1 : ℕ):ℝ) * (2*s-1)^(2*n+1-1)*2/(2*(2*n+1)) : ℝ) = -Ff n s := by
    rw [Nat.add_sub_cancel]; unfold Ff; push_cast
    have : (2*(n:ℝ)+1) ≠ 0 := by positivity
    field_simp; ring
  rw [e] at h
  exact h

lemma deriv_v (n : ℕ) : deriv (vf n) = fun s => -Ff n s := funext fun s => (hasDerivAt_v n s).deriv

lemma deriv_deriv_v (n : ℕ) (s : ℝ) : deriv (deriv (vf n)) s = -ff n s := by
  rw [deriv_v]; exact (hasDerivAt_F n s).neg.deriv

lemma F_zero (n : ℕ) : Ff n 0 = 0 := by
  unfold Ff
  have : ((2:ℝ)*0-1) = -1 := by norm_num
  rw [this, Even.neg_one_pow ⟨n, by ring⟩]; norm_num
lemma F_one (n : ℕ) : Ff n 1 = 0 := by unfold Ff; norm_num

lemma cont_F (n : ℕ) : Continuous (Ff n) := by unfold Ff; fun_prop
lemma cont_G (n : ℕ) : Continuous (Gf n) := by unfold Gf; fun_prop
lemma cont_f (n : ℕ) : Continuous (ff n) := by unfold ff; fun_prop

lemma intF2 (n : ℕ) : ∫ s in (0:ℝ)..1, (Ff n s)^2 = 1 - 2/(2*n+1) + 1/(4*n+1) := by
  have e : (fun s => (Ff n s)^2) = fun s : ℝ => (1 - 2*(2*s-1)^(2*n)) + (2*s-1)^(2*(2*n)) := by
    funext s; unfold Ff; ring
  have hc : ∀ m : ℕ, IntervalIntegrable (fun s : ℝ => (2*s-1)^m) volume 0 1 :=
    fun m => (by fun_prop : Continuous fun s : ℝ => (2*s-1)^m).intervalIntegrable _ _
  rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    Jint, Jint]
  · simp; ring
  · exact intervalIntegrable_const
  · exact (hc _).const_mul _
  · exact intervalIntegrable_const.sub ((hc _).const_mul _)
  · exact hc _

lemma intG2 (n : ℕ) : ∫ s in (0:ℝ)..1, (Gf n s)^2 = 1/(4*n+1) := by
  have e : (fun s => (Gf n s)^2) = fun s : ℝ => (2*s-1)^(2*(2*n)) := by
    funext s; unfold Gf; ring
  rw [e, Jint]; push_cast; ring

lemma vert_cont {φ : Scalar} (h : ContDiff ℝ 1 φ) : Continuous (vertical φ) := by
  unfold vertical
  exact (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma vert_hasDeriv {φ : Scalar} (h : ContDiff ℝ 1 φ) (x s : ℝ) :
    HasDerivAt (fun s => φ (x, s)) (vertical φ (x, s)) s := by
  have hd : HasFDerivAt φ (fderiv ℝ φ (x, s)) (x, s) :=
    ((h.differentiable one_ne_zero) (x, s)).hasFDerivAt
  have hp : HasDerivAt (fun s : ℝ => ((x, s) : Plane)) ((0:ℝ), (1:ℝ)) s :=
    (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
  exact hd.comp_hasDerivAt s hp

lemma ibp (n : ℕ) {φ : Scalar} (hφ : Test φ) (h0 : ∀ x : ℝ, φ (x,0) = 0) :
    ∫ z, ff n z.2 * φ z ∂area = ∫ z, -(vertical φ z * Gf n z.2) ∂area := by
  have hc : Continuous φ := hφ.1.continuous
  have hv := vert_cont hφ.1
  rw [fubini (k := fun z => ff n z.2 * φ z) (((cont_f n).comp continuous_snd).mul hc),
    fubini (k := fun z => -(vertical φ z * Gf n z.2)) ((hv.mul ((cont_G n).comp continuous_snd)).neg)]
  congr 1
  funext x
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := fun s => φ (x, s)) (v := Gf n) (u' := fun s => vertical φ (x, s)) (v' := ff n)
    (fun s _ => vert_hasDeriv hφ.1 x s) (fun s _ => hasDerivAt_G n s)
    ((hv.comp (by fun_prop : Continuous fun s : ℝ => ((x, s) : Plane))).intervalIntegrable _ _)
    ((cont_f n).intervalIntegrable _ _)
  simp only [h0, hφ.2.2, zero_mul, sub_zero, zero_sub] at this
  rw [intervalIntegral.integral_neg, ← this]
  congr 1; funext s; ring

lemma size_snd (h : ℝ → ℝ) : size (fun z => h z.2) = sqrt (2 * ∫ s in (0:ℝ)..1, (h s)^2) := by
  rw [size, integral_snd (fun s => (h s)^2)]

lemma lower (n : ℕ) (gx gy : Scalar) (hL : LowerEquation (ff n) gx gy) :
    sqrt (2 * ∫ s in (0:ℝ)..1, (Ff n s)^2) ≤ size gy := by
  set ψ : ℝ → ℝ := fun s => vf n s - vf n 1 with hψ
  set φ : Scalar := fun z => ψ z.2 with hφdef
  have hψd : ∀ s, HasDerivAt ψ (-Ff n s) s := fun s => (hasDerivAt_v n s).sub_const _
  have hφd : ∀ z : Plane, HasFDerivAt φ ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-Ff n z.2)).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    fun z => (hψd z.2).hasFDerivAt.comp z (hasFDerivAt_snd)
  have hT : Test φ := by
    refine ⟨?_, fun x s => rfl, fun x => by simp [hφdef, hψ]⟩
    have : ContDiff ℝ 1 ψ := by rw [hψ]; unfold vf; fun_prop
    exact this.comp contDiff_snd
  have hh : ∀ z, horizontal φ z = 0 := fun z => by
    simp [horizontal, (hφd z).fderiv]
  have hv : ∀ z, vertical φ z = -Ff n z.2 := fun z => by
    simp [vertical, (hφd z).fderiv]
  have eq := hL.2.2 φ hT
  simp only [hh, hv, mul_zero, zero_add] at eq
  rw [integral_snd (fun s => ff n s * ψ s)] at eq
  have ib := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := ψ) (v := Ff n) (u' := fun s => -Ff n s) (v' := ff n)
    (fun s _ => hψd s) (fun s _ => hasDerivAt_F n s)
    ((cont_F n).neg.intervalIntegrable _ _) ((cont_f n).intervalIntegrable _ _)
  have hψ1 : ψ 1 = 0 := by simp [hψ]
  rw [hψ1, F_zero, zero_mul, mul_zero, sub_zero, zero_sub] at ib
  have e2 : (∫ s in (0:ℝ)..1, ff n s * ψ s) = ∫ s in (0:ℝ)..1, (Ff n s)^2 := by
    rw [show (fun s => ff n s * ψ s) = fun s => ψ s * ff n s from funext fun s => mul_comm _ _, ib,
      ← intervalIntegral.integral_neg]
    congr 1; funext s; ring
  rw [e2] at eq
  set P := 2 * ∫ s in (0:ℝ)..1, (Ff n s)^2 with hP
  have hcs := cs hL.2.1 (cont_memLp ((cont_F n).comp continuous_snd))
  have e3 : (∫ z, gy z * (Ff n ∘ Prod.snd) z ∂area) = -P := by
    rw [← eq, ← integral_neg]; congr 1; funext z; simp
  rw [e3, abs_neg] at hcs
  have e4 : size (Ff n ∘ Prod.snd) = sqrt P := size_snd (Ff n)
  rw [e4] at hcs
  have hP0 : 0 ≤ P := by
    rw [hP]; apply mul_nonneg (by norm_num)
    exact intervalIntegral.integral_nonneg zero_le_one (fun s _ => sq_nonneg _)
  rcases hP0.eq_or_lt with h | h
  · rw [← h]; simp; exact sqrt_nonneg _
  · have hs : 0 < sqrt P := sqrt_pos.2 h
    have : sqrt P * sqrt P ≤ size gy * sqrt P := by
      rw [mul_self_sqrt h.le]; exact (le_abs_self P).trans hcs
    exact le_of_mul_le_mul_right this hs

end OMA.S_mo_410402

open OMA.S_mo_410402 Real MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_410402.main := by
  intro C hC
  set n : ℕ := ⌈C^2⌉₊ + 2 with hn
  have hnC : C^2 + 2 ≤ (n:ℝ) := by
    rw [hn]; push_cast; linarith [Nat.le_ceil (C^2)]
  refine ⟨ff n, vf n, sqrt (2 * (1/(4*n+1))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Real.sqrt_pos.2; positivity
  · unfold vf; fun_prop
  · unfold ff; fun_prop
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_F n s)
      ((cont_f n).intervalIntegrable _ _), F_one, F_zero, sub_zero]
  · intro s; rw [deriv_deriv_v, neg_neg]
  · rw [deriv_v]; simp [F_zero]
  · rw [deriv_v]; simp [F_one]
  · intro φ hφ h0
    rw [ibp n hφ h0, integral_neg, abs_neg, ← intG2 n, ← size_snd (Gf n), mul_comm]
    exact cs (cont_memLp (vert_cont hφ.1)) (cont_memLp ((cont_G n).comp continuous_snd))
  · intro gx gy hL
    refine lt_of_lt_of_le ?_ (lower n gx gy hL)
    rw [intF2, ← Real.sqrt_sq hC.le, ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_lt_sqrt (by positivity)
    have h1 : (0:ℝ) < 4*n+1 := by positivity
    have h2 : (0:ℝ) < 2*n+1 := by positivity
    rw [← sub_pos]
    have : 2 * (1 - 2 / (2 * (n:ℝ) + 1) + 1 / (4 * n + 1)) - C ^ 2 * (2 * (1 / (4 * n + 1)))
        = 2 * ((2*n+1)*(4*n+1) - 2*(4*n+1) + (2*n+1) - C^2*(2*n+1)) / ((2*n+1)*(4*n+1)) := by
      field_simp
    rw [this]
    apply div_pos _ (by positivity)
    nlinarith
