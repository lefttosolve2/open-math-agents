import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H1_R1_H1_R1

open Complex Filter MeasureTheory Set Asymptotics
open scoped Topology
-- The Fricke eigenvalue of the newform gives inversion of its scaled Fourier series.
def H1 : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ (N : ℕ) (ε : ℂ),
  0 < N ∧ (ε = 1 ∨ ε = -1) ∧
  let θ := fun t : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
    (Real.exp (-(2 * Real.pi * n * t / Real.sqrt (N : ℝ))) : ℂ)
  ∀ t : ℝ, 0 < t → θ (1/t) = (ε * (t : ℂ)^2) * θ t

-- Termwise integration of the exponentially smoothed Dirichlet series.
def H2 : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ), 0 < N →
  let θ := fun t : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
    (Real.exp (-(2 * Real.pi * n * t / Real.sqrt (N : ℝ))) : ℂ)
  LocallyIntegrableOn θ (Ioi 0) ∧ (∀ r : ℝ, θ =O[atTop] (fun x : ℝ => x^r)) ∧
    ∀ s : ℂ, 3/2 < s.re → mellin θ s = Complex.exp (Complex.log (N : ℂ) * (s/2)) * (Complex.Gammaℂ s / 2) * E.LSeries s

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro hf hm E _
  obtain ⟨N,ε,hN,hε,hinv⟩ := hf E
  let θ := fun t : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
    (Real.exp (-(2 * Real.pi * n * t / Real.sqrt (N : ℝ))) : ℂ)
  obtain ⟨hi,hdec,hval⟩ := hm E N hN
  let P : WeakFEPair ℂ := {
    f := θ, g := θ, k := 2, ε := ε, f₀ := 0, g₀ := 0
    hf_int := hi, hg_int := hi, hk := by norm_num
    hε := by rcases hε with rfl | rfl <;> norm_num
    hf_top := fun r => by simpa only [sub_zero] using hdec r
    hg_top := fun r => by simpa only [sub_zero] using hdec r
    h_feq := fun t ht => by simpa only [Real.rpow_two, Complex.ofReal_pow, smul_eq_mul] using hinv t ht }
  have hP : IsStrongFEPair P := ⟨rfl,rfl⟩
  let A := fun s : ℂ => Complex.exp (Complex.log (N : ℂ) * (s/2))
  let F := fun s : ℂ => P.Λ s * Complex.exp (-(Complex.log (N : ℂ) * (s/2))) * (2 * (Complex.Gammaℂ s)⁻¹)
  have hD : Differentiable ℂ F := by
    dsimp [F]
    apply Differentiable.mul
    · exact hP.differentiable_Λ.mul (by fun_prop)
    · exact Complex.differentiable_Gammaℂ_inv.const_mul 2
  have hg {s : ℂ} (hs : 0 < s.re) : Complex.Gammaℂ s ≠ 0 := by
    unfold Complex.Gammaℂ
    apply mul_ne_zero
    · apply mul_ne_zero (by norm_num)
      exact Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast (mul_pos (by norm_num : 0 < (2:ℝ)) Real.pi_pos).ne'))
    · exact Complex.Gamma_ne_zero_of_re_pos hs
  have he {s : ℂ} (hs : 0 < s.re) : P.Λ s = A s * (Complex.Gammaℂ s/2) * F s := by
    dsimp [F,A]
    rw [Complex.exp_neg]
    field_simp [hg hs, Complex.exp_ne_zero]
  refine ⟨F,P.Λ,N,ε,⟨fun s => hD.analyticAt s,?_⟩,hN,hε,hP.differentiable_Λ,?_,fun s hs => he hs⟩
  · intro s hs
    have hval' : P.Λ s = A s * (Complex.Gammaℂ s/2) * E.LSeries s :=
      (hP.hasMellin s).2.symm.trans (hval s hs)
    exact mul_left_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (hg (by linarith)) (by norm_num)))
      ((he (by linarith : 0 < s.re)).symm.trans hval')
  · intro s
    have h := P.functional_equation s
    rw [hP.symm_Λ_eq, ← show P.f = P.g from rfl, ← hP.Λ_eq] at h
    simpa [P, smul_eq_mul] using h

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H1_R1_H1_R1
