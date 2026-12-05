import OMAStatements.S_mo_164284
import Mathlib

open OMA.S_mo_164284 Filter Topology MeasureTheory

private def proj (n : ℕ) (a : ℤ → ℂ) (k : ℤ) : ℂ :=
  if k = (n : ℤ) then a k else 0

private noncomputable def myKer (n : ℕ) (x y : Torus) : ℂ :=
  fourier (n : ℤ) x * fourier (-(n : ℤ)) y

private theorem energy_same (s : ℝ) (n : ℕ) (a : ℤ → ℂ) :
    energy s (proj n a) n = energy s a n := by
  simp [energy, proj]

private theorem energy_other (s : ℝ) (n : ℕ) (a : ℤ → ℂ) (k : ℤ) (h : k ≠ (n : ℤ)) :
    energy s (proj n a) k = 0 := by
  simp [energy, proj, h]

private theorem proj_norm (s : ℝ) (n : ℕ) (a : ℤ → ℂ) :
    normSq s (proj n a) = energy s a n := by
  rw [normSq, tsum_eq_single (n : ℤ) (fun k hk => energy_other s n a k hk), energy_same]

private theorem smooth_mode (k : ℤ) :
    ContDiff ℝ ⊤ (fun x : ℝ => fourier (T := 1) k (x : Torus)) := by
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one]
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

theorem OMA.solution : type_of% @OMA.S_mo_164284.main := by
  refine ⟨myKer, proj, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ((smooth_mode n).comp contDiff_fst).mul ((smooth_mode (-(n : ℤ))).comp contDiff_snd)
  · intro n u
    have h : kernelOp (myKer n) u = fourierCoeff u n • (⇑(fourier (T := 1) (n : ℤ))) := by
      funext x
      simp only [kernelOp, myKer, mul_assoc, integral_const_mul]
      rw [fourierCoeff]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h]
    funext k
    rw [fourierCoeff.const_smul, fourierCoeff_fourier]
    by_cases hk : k = (n : ℤ)
    · subst k
      simp [proj]
    · simp [proj, hk]
  · intro n s a ha
    refine ⟨summable_of_ne_finset_zero (s := {(n : ℤ)}) (fun k hk => energy_other s n a k (by simpa using hk)), ?_⟩
    rw [proj_norm]
    have hn : ∀ k : ℤ, 0 ≤ energy s a k := by
      intro k
      exact mul_nonneg (Real.rpow_nonneg (by positivity) s) (sq_nonneg _)
    simpa only [Finset.sum_singleton, normSq] using ha.sum_le_tsum {(n : ℤ)} (fun k _ => hn k)
  · intro s a ha
    have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := by
      intro a b hab
      change (a : ℤ) = (b : ℤ) at hab
      exact_mod_cast hab
    have hc : Tendsto (fun n : ℕ => (n : ℤ)) atTop cofinite :=
      hinj.tendsto_cofinite.mono_left atTop_le_cofinite
    simp only [proj_norm]
    exact ha.tendsto_cofinite_zero.comp hc
  · intro h
    have hl : Tendsto (fun n : ℕ => myKer n 0 0) atTop (𝓝 (1 : ℂ)) := by
      simp [myKer]
    exact one_ne_zero (tendsto_nhds_unique hl h)
