import OMAStatements.S_arxiv_2006_11762
import Mathlib

/-!
Proof for arxiv-2006.11762: write `u = |x−y|`, `v = |x+y|`; then `|x|² + |y|² = (u²+v²)/2` and
`⟨x,y⟩ = (v²−u²)/4`, so every claim becomes a rational identity or inequality in `u, v > 0`.
-/

open OMA.S_arxiv_2006_11762 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11762.main := by
  intro d x y hxy hxny
  simp only [tauMinus, calD, calQ, calR]
  have hu : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hv : 0 < ‖x + y‖ := norm_pos_iff.2 (fun h => hxny (eq_neg_of_add_eq_zero_left h))
  have hu2 := norm_sub_sq_real x y
  have hv2 := norm_add_sq_real x y
  set u := ‖x - y‖
  set v := ‖x + y‖
  set p := inner ℝ x y
  have hp : p = (v ^ 2 - u ^ 2) / 4 := by linarith
  have hb : ‖y‖ ^ 2 = (u ^ 2 + v ^ 2) / 2 - ‖x‖ ^ 2 := by linarith
  rw [hb, hp]
  have hS' : ‖x‖ ^ 2 + ((u ^ 2 + v ^ 2) / 2 - ‖x‖ ^ 2) + u * v = (u + v) ^ 2 / 2 := by ring
  rw [hS']
  have huv : 0 < v + u := by linarith
  have huv' : u + v ≠ 0 := by linarith
  have hS : 0 < (u + v) ^ 2 / 2 := by positivity
  refine ⟨fun hp0 => ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, fun hden => ?_⟩
  · rw [div_eq_div_iff hS.ne' (by simpa using hp0)]
    ring
  · have hp1 : v ^ 2 - u ^ 2 ≠ 0 := fun h => hp0 (by rw [h]; simp)
    field_simp
    ring
  · rw [lt_div_iff₀ hS]
    nlinarith [mul_pos huv hv]
  · rw [div_lt_iff₀ hS]
    nlinarith [mul_pos huv hu]
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
  · rw [div_mul_eq_mul_div, eq_div_iff hden]
    field_simp
    ring
