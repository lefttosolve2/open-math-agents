import OMAStatements.S_mo_164284
import Mathlib

namespace OMA.Aux164284
open Filter Topology MeasureTheory OMA.S_mo_164284

noncomputable def K (n : ℕ) (x y : Torus) : ℂ := fourier (n : ℤ) x * fourier (-(n : ℤ)) y

noncomputable def P (n : ℕ) (a : ℤ → ℂ) : ℤ → ℂ := Pi.single (n : ℤ) (a n)

theorem smooth (n : ℕ) :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ => K n (z.1 : Torus) (z.2 : Torus)) := by
  have h1 : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => (z.1 : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => (z.2 : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  simp only [K, fourier_coe_apply]
  fun_prop

theorem part2 (n : ℕ) (u : Torus → ℂ) :
    fourierCoeff (kernelOp (K n) u) = P n (fourierCoeff u) := by
  funext k
  have : kernelOp (K n) u = fun x => fourierCoeff u n * fourier (n : ℤ) x := by
    funext x
    show (∫ y, fourier (n : ℤ) x * fourier (-(n : ℤ)) y * u y ∂AddCircle.haarAddCircle) =
      (∫ t, fourier (-(n : ℤ)) t • u t ∂AddCircle.haarAddCircle) * fourier (n : ℤ) x
    simp only [smul_eq_mul, mul_assoc]
    rw [integral_const_mul, mul_comm]
  rw [this, fourierCoeff.const_mul, fourierCoeff_fourier]
  simp [P, Pi.single_apply]

theorem energyP (n : ℕ) (s : ℝ) (a : ℤ → ℂ) :
    energy s (P n a) = Pi.single (n : ℤ) (energy s a n) := by
  funext k
  by_cases hk : k = (n : ℤ)
  · subst hk
    simp [energy, P]
  · simp [energy, P, Pi.single_eq_of_ne hk]


theorem ns (n : ℕ) (s : ℝ) (a : ℤ → ℂ) : normSq s (P n a) = energy s a n := by
  rw [normSq, energyP, tsum_pi_single]

end OMA.Aux164284

open Filter Topology MeasureTheory OMA.S_mo_164284 OMA.Aux164284 in
theorem OMA.solution : type_of% @OMA.S_mo_164284.main := by
  refine ⟨K, P, smooth, part2, fun n s a hs => ⟨?_, ?_⟩, fun s a hs => ?_, fun h => ?_⟩
  · rw [Sobolev, energyP]
    exact (hasSum_pi_single _ _).summable
  · rw [ns]
    exact hs.le_tsum _ fun j _ => mul_nonneg (Real.rpow_nonneg (by positivity) s) (by positivity)
  · simp only [ns]
    rw [← Nat.cofinite_eq_atTop]
    exact hs.tendsto_cofinite_zero.comp (Nat.cast_injective (R := ℤ)).tendsto_cofinite
  · simp [K] at h
