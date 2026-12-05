import OMAStatements.S_mo_252375
import Mathlib
-- Disproof: a = -4, k = 1, t = 1, g = indicator of [1, 2]. The left side is at least 1, the right side is exp (-2).
open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252375.main) := by
  intro h
  have hg : MemLp (Set.indicator (Set.Icc (1:ℝ) 2) (fun _ => (1 : ℂ))) 2 volume :=
    memLp_indicator_const 2 measurableSet_Icc (1 : ℂ) (Or.inr (by simp [Real.volume_Icc]))
  have h1 := h (-4) 1 1 one_pos zero_le_one _ hg
  have e1 : (fun x : ℝ => Real.exp (-2*1*(x^2+(-4)))
        * ‖Set.indicator (Set.Icc (1:ℝ) 2) (fun _ => (1 : ℂ)) x‖^2)
      = Set.indicator (Set.Icc (1:ℝ) 2) (fun x => Real.exp (-2*1*(x^2+(-4)))) := by
    funext x
    by_cases hx : x ∈ Set.Icc (1:ℝ) 2 <;> simp [Set.indicator, hx]
  have e2 : (fun x : ℝ => ‖Set.indicator (Set.Icc (1:ℝ) 2) (fun _ => (1 : ℂ)) x‖^2)
      = Set.indicator (Set.Icc (1:ℝ) 2) (fun _ => (1:ℝ)) := by
    funext x
    by_cases hx : x ∈ Set.Icc (1:ℝ) 2 <;> simp [Set.indicator, hx]
  rw [e1, e2, setIntegral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc] at h1
  have hinter : {x : ℝ | (1:ℝ) ≤ |x|} ∩ Set.Icc (1:ℝ) 2 = Set.Icc 1 2 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · exact fun hx => hx.2
    · intro hx
      exact ⟨by rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.1, hx⟩
  rw [hinter] at h1
  have hlow : (∫ _ in Set.Icc (1:ℝ) 2, (1:ℝ)) ≤ ∫ x in Set.Icc (1:ℝ) 2, Real.exp (-2*1*(x^2+(-4))) := by
    apply setIntegral_mono_on _ _ measurableSet_Icc
    · intro x hx
      apply Real.one_le_exp
      nlinarith [hx.1, hx.2]
    · exact (continuous_const : Continuous fun _ : ℝ => (1:ℝ)).integrableOn_Icc
    · exact (by fun_prop : Continuous fun x : ℝ => Real.exp (-2*1*(x^2+(-4)))).integrableOn_Icc
  have hc : (∫ _ in Set.Icc (1:ℝ) 2, (1:ℝ)) = 1 := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  rw [hc] at hlow h1
  have hlt : Real.exp (-2*1*1^2) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  linarith
