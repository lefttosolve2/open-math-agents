import OMAStatements.S_mo_164284
import Mathlib

namespace OMA.P164284

open OMA.S_mo_164284 Filter Topology MeasureTheory ComplexConjugate

noncomputable def K (n : ℕ) (x y : Torus) : ℂ := fourier (n:ℤ) x * conj (fourier (n:ℤ) y)

noncomputable def P (n : ℕ) (a : ℤ → ℂ) : ℤ → ℂ := fun k => if k = (n:ℤ) then a n else 0

theorem kernelOp_eq (n : ℕ) (u : Torus → ℂ) :
    kernelOp (K n) u = fun x => fourierCoeff u (n:ℤ) * fourier (n:ℤ) x := by
  funext x
  unfold kernelOp K
  simp_rw [mul_assoc]
  rw [integral_const_mul, mul_comm]
  congr 1
  unfold fourierCoeff
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [fourier_neg, smul_eq_mul]

theorem coeff_eq (n : ℕ) (u : Torus → ℂ) :
    fourierCoeff (kernelOp (K n) u) = P n (fourierCoeff u) := by
  rw [kernelOp_eq]
  funext k
  rw [fourierCoeff.const_mul, fourierCoeff_fourier]
  unfold P
  by_cases hk : k = (n:ℤ)
  · subst hk; simp
  · simp [hk]

theorem energy_nonneg (s : ℝ) (a : ℤ → ℂ) (k : ℤ) : 0 ≤ energy s a k := by
  unfold energy
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)

theorem energy_P (s : ℝ) (n : ℕ) (a : ℤ → ℂ) :
    energy s (P n a) = fun k => if k = (n:ℤ) then energy s a n else 0 := by
  funext k
  unfold energy P
  by_cases hk : k = (n:ℤ)
  · subst hk; simp
  · simp [hk]

theorem hasSum_P (s : ℝ) (n : ℕ) (a : ℤ → ℂ) : HasSum (energy s (P n a)) (energy s a n) := by
  rw [energy_P]
  exact hasSum_ite_eq _ _

theorem K_zero (n : ℕ) : K n 0 0 = 1 := by
  unfold K
  have h : fourier (n:ℤ) (0 : Torus) = 1 := by
    rw [show (0 : Torus) = ((0:ℝ) : Torus) by simp, fourier_coe_apply]
    simp
  rw [h]
  simp

end OMA.P164284

open OMA.S_mo_164284 OMA.P164284 Filter Topology MeasureTheory ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_164284.main := by
  refine ⟨K, P, fun n => ?_, fun n u => coeff_eq n u, fun n s a ha => ?_, fun s a ha => ?_, ?_⟩
  · have e : (fun z : ℝ × ℝ => K n (z.1 : Torus) (z.2 : Torus)) = fun z =>
        Complex.exp (2 * Real.pi * Complex.I * ((n:ℤ):ℂ) * (z.1:ℂ) / ((1:ℝ):ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((-(n:ℤ):ℤ):ℂ) * (z.2:ℂ) / ((1:ℝ):ℂ)) := by
      funext z
      simp only [K]
      rw [← fourier_neg, fourier_coe_apply, fourier_coe_apply]
    rw [e]
    have hof1 : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => (z.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have hof2 : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => (z.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    fun_prop
  · refine ⟨(hasSum_P s n a).summable, ?_⟩
    unfold normSq
    rw [(hasSum_P s n a).tsum_eq]
    exact ha.le_tsum _ (fun k _ => energy_nonneg s a k)
  · have h1 : Tendsto (fun k : ℤ => energy s a k) cofinite (𝓝 0) := ha.tendsto_cofinite_zero
    have h2 : Tendsto (fun n : ℕ => (n : ℤ)) atTop cofinite := by
      rw [← Nat.cofinite_eq_atTop]
      exact Nat.cast_injective.tendsto_cofinite
    have h3 := h1.comp h2
    refine h3.congr fun n => ?_
    unfold normSq
    rw [(hasSum_P s n a).tsum_eq]
    rfl
  · intro h
    simp only [K_zero] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
