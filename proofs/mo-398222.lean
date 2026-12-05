import OMAStatements.S_mo_398222
import Mathlib

open Real Set MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace OMA.S_mo_398222

lemma energy_const_right {n : ℕ} (Ω : Set (Space n)) (u : Space n → ℝ) (a : ℝ) :
    energy Ω u (fun _ => a) = 0 := by
  unfold energy
  simp [gradient_fun_const]

lemma energy_const_left {n : ℕ} (Ω : Set (Space n)) (v : Space n → ℝ) (a : ℝ) :
    energy Ω (fun _ => a) v = 0 := by
  unfold energy
  simp [gradient_fun_const]

end OMA.S_mo_398222

open OMA.S_mo_398222

theorem OMA.solution : type_of% @OMA.S_mo_398222.main := by
  intro n hn Ω hO hne hbd d hd T f g
  refine ⟨?_, ?_⟩
  · rintro ⟨y, p, hbdry, hreg, hweak⟩
    obtain ⟨hcA, hcB, hder⟩ := hweak (fun _ => (1:ℝ)) contDiff_const
    have hdA : ∀ t ∈ Ioo 0 T, HasDerivAt (moment Ω y (fun _ => (1:ℝ)))
        (moment Ω p (fun _ => (1:ℝ)) t) t := by
      intro t ht
      have h := (hder t ht).1
      convert h using 1
      rw [energy_const_right]
      simp [moment, f]
    have hdB : ∀ t ∈ Ioo 0 T, HasDerivAt (moment Ω p (fun _ => (1:ℝ)))
        (-(moment Ω y (fun _ => (1:ℝ)) t)) t := by
      intro t ht
      have h := (hder t ht).2
      convert h using 1
      rw [energy_const_right]
      simp [moment, g, integral_neg]
    have hw : ∀ t ∈ Ioo 0 T, HasDerivAt
        (fun s => moment Ω y (fun _ => (1:ℝ)) s * cos s - moment Ω p (fun _ => (1:ℝ)) s * sin s)
        ((fun _ => (0:ℝ)) t) t := by
      intro t ht
      have h1 := (hdA t ht).mul (Real.hasDerivAt_cos t)
      have h2 := (hdB t ht).mul (Real.hasDerivAt_sin t)
      refine (h1.sub h2).congr_deriv ?_
      show _ = (0:ℝ)
      ring
    have hcw : ContinuousOn
        (fun s => moment Ω y (fun _ => (1:ℝ)) s * cos s - moment Ω p (fun _ => (1:ℝ)) s * sin s)
        (Icc 0 T) :=
      (hcA.mul Real.continuous_cos.continuousOn).sub (hcB.mul Real.continuous_sin.continuousOn)
    have hT : (0:ℝ) < T := by
      show (0:ℝ) < π / 2
      positivity
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope _ _ hT hcw hw
    have hceq' : (0:ℝ) = ((moment Ω y (fun _ => (1:ℝ)) T * cos T
        - moment Ω p (fun _ => (1:ℝ)) T * sin T)
        - (moment Ω y (fun _ => (1:ℝ)) 0 * cos 0 - moment Ω p (fun _ => (1:ℝ)) 0 * sin 0))
        / (T - 0) := hceq
    have h2 : (moment Ω y (fun _ => (1:ℝ)) T * cos T
        - moment Ω p (fun _ => (1:ℝ)) T * sin T)
        - (moment Ω y (fun _ => (1:ℝ)) 0 * cos 0 - moment Ω p (fun _ => (1:ℝ)) 0 * sin 0) = 0 := by
      rcases div_eq_zero_iff.mp hceq'.symm with h | h
      · exact h
      · linarith
    have hcos : cos T = 0 := Real.cos_pi_div_two
    have hsin : sin T = 1 := Real.sin_pi_div_two
    have hA0 : moment Ω y (fun _ => (1:ℝ)) 0 = 0 := by
      simp only [moment]
      rw [setIntegral_congr_fun hO.measurableSet (g := fun _ => (0:ℝ))]
      · simp
      · intro x hx
        simp [(hbdry x hx).1]
    have hBT : moment Ω p (fun _ => (1:ℝ)) T = volume.real Ω := by
      simp only [moment]
      rw [setIntegral_congr_fun hO.measurableSet (g := fun _ => (1:ℝ))]
      · simp
      · intro x hx
        simp [(hbdry x hx).2]
    have hpos : 0 < volume.real Ω := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (hO.measure_pos volume hne).ne' hbd.measure_lt_top.ne
    rw [hcos, hsin, hA0, hBT, Real.cos_zero, Real.sin_zero] at h2
    linarith
  · intro A
    unfold NeumannSolution
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      refine ⟨?_, ?_⟩
      · simp
      · show A * cos (π / 2) = 0
        simp
    · intro t ht
      exact ⟨contDiffOn_const, contDiffOn_const⟩
    · intro v hv
      have hmy : moment Ω (fun t _ => A * sin t) v = fun t => A * sin t * ∫ x in Ω, v x := by
        funext t
        simp only [moment]
        rw [integral_const_mul]
      have hmp : moment Ω (fun t _ => A * cos t) v = fun t => A * cos t * ∫ x in Ω, v x := by
        funext t
        simp only [moment]
        rw [integral_const_mul]
      rw [hmy, hmp]
      refine ⟨?_, ?_, ?_⟩
      · exact (by fun_prop : Continuous fun t => A * sin t * ∫ x in Ω, v x).continuousOn
      · exact (by fun_prop : Continuous fun t => A * cos t * ∫ x in Ω, v x).continuousOn
      · intro t ht
        refine ⟨?_, ?_⟩
        · have h := ((Real.hasDerivAt_sin t).const_mul A).mul_const (∫ x in Ω, v x)
          refine h.congr_deriv ?_
          show A * cos t * (∫ x in Ω, v x)
            = (∫ x in Ω, (A * cos t) * v x) - d * energy Ω (fun _ => A * sin t) v
          rw [energy_const_left, integral_const_mul]
          ring
        · have h := ((Real.hasDerivAt_cos t).const_mul A).mul_const (∫ x in Ω, v x)
          refine h.congr_deriv ?_
          show A * (-sin t) * (∫ x in Ω, v x)
            = (∫ x in Ω, (-(A * sin t)) * v x) + d * energy Ω (fun _ => A * cos t) v
          rw [energy_const_left, integral_const_mul]
          ring
