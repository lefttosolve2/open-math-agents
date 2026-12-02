import OMAStatements.S_mo_78188
import Mathlib

open OMA.S_mo_78188
theorem OMA.key (t : ℝ) :
    rotations 3 3 ![((0:Fin 3),(1:Fin 3)),(0,2),(1,2)] ![Real.pi/2 + t, Real.pi/2, Real.pi/2 - t]
      = rotations 3 3 ![((0:Fin 3),(1:Fin 3)),(0,2),(1,2)] (fun _ => Real.pi/2) := by
  funext x k
  have h := Real.sin_sq_add_cos_sq t
  fin_cases k <;>
  simp [rotations, givens, List.ofFn_succ, Real.cos_add, Real.sin_add, Real.cos_sub,
    Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two] <;>
  first | ring1 | linear_combination (x 0) * h | linear_combination (x 1) * h | linear_combination (x 2) * h | linear_combination (-(x 0)) * h | linear_combination (-(x 1)) * h | linear_combination (-(x 2)) * h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78188.main) := by
  intro hmain
  have hw : Function.Injective ![((0:Fin 3),(1:Fin 3)),(0,2),(1,2)] := by decide
  refine hmain 3 3 (by norm_num) (by decide) ![((0:Fin 3),(1:Fin 3)),(0,2),(1,2)]
    (by decide) hw (fun _ => Real.pi/2)
    (fun _ => ⟨by positivity, by linarith [Real.pi_pos]⟩) ?_
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨![Real.pi/2 + ε/2, Real.pi/2, Real.pi/2 - ε/2], hball ?_, ?_, OMA.key (ε/2)⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    fin_cases i <;> simp [Real.dist_eq, abs_of_pos hε] <;> (try linarith)
  · intro h
    have := congrFun h 0
    simp at this
    linarith
