import OMAStatements.S_mo_252375
open MeasureTheory
open OMA.S_mo_252375
namespace OMAAux_S_mo_252375

theorem main_aux : ¬ (∀ (a k t : ℝ), 0 < k → 0 ≤ t → ∀ g : ℝ → ℂ, MemLp g 2 volume →
    (∫ x in {x : ℝ | k ≤ |x|}, Real.exp (-2*t*(x^2+a)) * ‖g x‖^2) ≤
      Real.exp (-2*t*k^2) * ∫ x, ‖g x‖^2) := by
  intro h
  have hm : MemLp (Set.indicator (Set.Icc (1:ℝ) 2) (fun _ => (1:ℂ))) 2 volume :=
    memLp_indicator_const 2 measurableSet_Icc 1 (Or.inr (by simp))
  have main := h (-10) 1 1 one_pos zero_le_one _ hm
  have hn : ∀ x : ℝ, ‖Set.indicator (Set.Icc (1:ℝ) 2) (fun _ => (1:ℂ)) x‖^2
      = Set.indicator (Set.Icc (1:ℝ) 2) (fun _ => (1:ℝ)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (1:ℝ) 2
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; simp
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp
  simp only [hn] at main
  have r : ∫ x : ℝ, Set.indicator (Set.Icc (1:ℝ) 2) (fun _ => (1:ℝ)) x = 1 := by
    rw [integral_indicator measurableSet_Icc]
    simp
    norm_num
  have e : (fun x : ℝ => Real.exp (-2*1*(x^2 + -10)) * Set.indicator (Set.Icc (1:ℝ) 2) (fun _ => (1:ℝ)) x)
      = Set.indicator (Set.Icc (1:ℝ) 2) (fun x => Real.exp (-2*1*(x^2 + -10))) := by
    funext x
    by_cases hx : x ∈ Set.Icc (1:ℝ) 2
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have sub : {x : ℝ | (1:ℝ) ≤ |x|} ∩ Set.Icc (1:ℝ) 2 = Set.Icc (1:ℝ) 2 :=
    Set.inter_eq_right.mpr (fun x hx => le_trans hx.1 (le_abs_self x))
  rw [e, r, setIntegral_indicator measurableSet_Icc, sub] at main
  have low : (1:ℝ) ≤ ∫ x in Set.Icc (1:ℝ) 2, Real.exp (-2*1*(x^2 + -10)) := by
    have hc : Continuous (fun x : ℝ => Real.exp (-2*1*(x^2 + -10))) := by fun_prop
    have h1 : ∫ _ in Set.Icc (1:ℝ) 2, (1:ℝ) ≤ ∫ x in Set.Icc (1:ℝ) 2, Real.exp (-2*1*(x^2 + -10)) :=
      setIntegral_mono_on (continuous_const.integrableOn_Icc) hc.integrableOn_Icc measurableSet_Icc
        (fun x hx => Real.one_le_exp (by nlinarith [hx.1, hx.2]))
    simp at h1
    norm_num at h1 ⊢
    linarith
  have small : Real.exp (-2*1*1^2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith
end OMAAux_S_mo_252375

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252375.main) := by exact @OMAAux_S_mo_252375.main_aux
