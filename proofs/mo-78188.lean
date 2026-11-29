import OMAStatements.S_mo_78188
import Mathlib

open OMA.S_mo_78188

lemma key (s : ℝ) :
    rotations 3 3 ![((0 : Fin 3), (1 : Fin 3)), (0, 2), (1, 2)]
      (![Real.pi / 2, Real.pi / 2, Real.pi / 2] + s • ![1, 0, -1]) =
    rotations 3 3 ![((0 : Fin 3), (1 : Fin 3)), (0, 2), (1, 2)] ![Real.pi / 2, Real.pi / 2, Real.pi / 2] := by
  funext x k
  have h1 : Real.cos (Real.pi / 2 + s) = - Real.sin s := by
    rw [add_comm, Real.cos_add_pi_div_two]
  have h2 : Real.sin (Real.pi / 2 + s) = Real.cos s := by
    rw [add_comm, Real.sin_add_pi_div_two]
  have h3 : Real.cos (Real.pi / 2 + -s) = Real.sin s := by
    rw [← sub_eq_add_neg, Real.cos_pi_div_two_sub]
  have h4 : Real.sin (Real.pi / 2 + -s) = Real.cos s := by
    rw [← sub_eq_add_neg, Real.sin_pi_div_two_sub]
  have hs := Real.sin_sq_add_cos_sq s
  fin_cases k <;>
    simp [rotations, givens, List.ofFn_succ, Real.cos_pi_div_two, Real.sin_pi_div_two, h1, h2, h3, h4] <;>
    first
      | linear_combination (x 2) * hs
      | linear_combination (-(x 2)) * hs
      | linear_combination (x 1) * hs
      | linear_combination (-(x 1)) * hs
      | linear_combination (x 1 + x 2) * hs
      | linear_combination (-(x 1 + x 2)) * hs
      | linear_combination (x 1 - x 2) * hs
      | linear_combination (x 2 - x 1) * hs

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78188.main) := by
  intro H
  have hinj : Function.Injective ![((0 : Fin 3), (1 : Fin 3)), (0, 2), (1, 2)] := by decide
  refine H 3 3 (by norm_num) (by decide) ![((0 : Fin 3), (1 : Fin 3)), (0, 2), (1, 2)]
    (by decide) hinj ![Real.pi / 2, Real.pi / 2, Real.pi / 2] ?_ ?_
  · intro t
    have hp := Real.pi_pos
    fin_cases t <;> simp <;> intro h <;> linarith
  · intro U hU
    let γ : ℝ → (Fin 3 → ℝ) := fun s => ![Real.pi / 2, Real.pi / 2, Real.pi / 2] + s • ![1, 0, -1]
    have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have h0 : γ 0 = ![Real.pi / 2, Real.pi / 2, Real.pi / 2] := by simp [γ]
    have hpre : γ ⁻¹' U ∈ nhds (0 : ℝ) := hγ.continuousAt.preimage_mem_nhds (h0 ▸ hU)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
    refine ⟨γ (ε / 2), hball hmem, ?_, key (ε / 2)⟩
    intro h
    have := congrFun h 0
    simp [γ] at this
    linarith
