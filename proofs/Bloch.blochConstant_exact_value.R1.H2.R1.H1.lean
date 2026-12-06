import OMAReductions.R_Bloch_blochConstant_exact_value_R1_H2_R1
import Mathlib

/-!
# Bloch.blochConstant_exact_value.R1.H2.R1.H1

Bridge: normalising `f 0 = 0` by subtracting `f 0` translates the schlicht disk, so every
`B` in `(0, K)` lies in the set defining `Bloch.blochConstant`; the set is bounded above by `1`
(take `f = id`), hence `K ≤ sSup`.
-/

namespace BlochBridgePm2

open Metric

theorem bdd :
    BddAbove {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
      ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ Set.InjOn f S} := by
  refine ⟨1, fun B hB => ?_⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨S, -, hS, x, hx, -⟩ := hB id differentiableOn_id (by simp)
  rw [Set.image_id] at hx
  have h1 : x + 1 ∈ ball (0 : ℂ) 1 := hS (hx ▸ (by
    rw [Metric.mem_ball, Complex.dist_eq]; simp; linarith))
  have h2 : x - 1 ∈ ball (0 : ℂ) 1 := hS (hx ▸ (by
    rw [Metric.mem_ball, Complex.dist_eq]; simp; linarith))
  rw [Metric.mem_ball, Complex.dist_eq, sub_zero] at h1 h2
  have h3 : ‖(x + 1) - (x - 1)‖ ≤ ‖x + 1‖ + ‖x - 1‖ := norm_sub_le _ _
  have h4 : (x + 1) - (x - 1) = (2 : ℂ) := by ring
  rw [h4] at h3
  simp at h3
  linarith

end BlochBridgePm2

open Metric BlochBridgePm2 in
theorem OMA.solution : OMA.R_Bloch_blochConstant_exact_value_R1_H2_R1.H1 := by
  intro h
  set K := Real.Gamma (1 / 3) * Real.Gamma (11 / 12) /
      (Real.Gamma (1 / 4) * Real.sqrt (1 + Real.sqrt 3)) with hK
  have hKpos : 0 < K := by
    have a := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
    have b := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 11 / 12)
    have c := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
    have d : 0 < Real.sqrt (1 + Real.sqrt 3) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hmem : ∀ B : ℝ, 0 < B → B < K → B ∈ {B : ℝ | ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
      ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ Set.InjOn f S} := by
    intro B hB hBK f hf hd
    obtain ⟨S, hSo, hS, x, hx, hinj⟩ := h B hB hBK (fun z => f z - f 0) (hf.sub_const (f 0))
      (by simp) (by rw [deriv_sub_const]; exact hd)
    refine ⟨S, hSo, hS, x + f 0, ?_, ?_⟩
    · ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        have : f z - f 0 ∈ ball x B := hx ▸ ⟨z, hz, rfl⟩
        rw [Metric.mem_ball, Complex.dist_eq] at this ⊢
        have e : f z - (x + f 0) = f z - f 0 - x := by ring
        rw [e]; exact this
      · intro hy
        have : y - f 0 ∈ ball x B := by
          rw [Metric.mem_ball, Complex.dist_eq] at hy ⊢
          have e : y - f 0 - x = y - (x + f 0) := by ring
          rw [e]; exact hy
        rw [← hx] at this
        obtain ⟨z, hz, hzy⟩ := this
        exact ⟨z, hz, by simp only at hzy; linear_combination hzy⟩
    · intro a ha b hb hab
      exact hinj ha hb (by simp only [hab])
  show K ≤ Bloch.blochConstant
  unfold Bloch.blochConstant
  by_contra hlt
  push_neg at hlt
  generalize hs : sSup {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
      ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ Set.InjOn f S} = s at hlt
  have hB : 0 < max ((s + K) / 2) (K / 2) := lt_max_of_lt_right (by linarith)
  have hBK : max ((s + K) / 2) (K / 2) < K := max_lt (by linarith) (by linarith)
  have hle := le_csSup bdd (hmem _ hB hBK)
  rw [hs] at hle
  have := le_max_left ((s + K) / 2) (K / 2)
  linarith
