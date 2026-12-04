import OMAStatements.S_mo_323880
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_323880.main := by
  intro u p q f rho E hb h0 hq hf
  have e0 : (fun t => u t 0) = fun _ => (0:ℝ) := funext fun t => (hb t).1
  have e1 : (fun t => u t 1) = fun _ => (0:ℝ) := funext fun t => (hb t).2
  have hp : u 0 = p := funext h0
  have hc : deriv (fun _ : ℝ => (0:ℝ)) = fun _ => (0:ℝ) := by
    funext t
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hq 0, e0]
    simp
  · rw [← hq 1, e1]
    simp
  · rw [← hf 0, e0, hp, hc, hc]
    ring
  · rw [← hf 1, e1, hp, hc, hc]
    ring
