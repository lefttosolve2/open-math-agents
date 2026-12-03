import OMAStatements.S_mo_472231
import Mathlib

namespace OMA.Aux_mo_472231
open OMA.S_mo_472231

lemma hpow_two (s t : ℕ) : hpow 2 s t = (1/2) * ((if s / 2 = 1 ∧ t / 2 = 1 then (-1:ℝ) else 1) * (if s % 2 = 1 ∧ t % 2 = 1 then (-1:ℝ) else 1)) := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1/2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [hpow, h, pow_one, pow_zero, Nat.mod_one, Nat.div_one, mul_one]
  rw [← h2]
  ring

end OMA.Aux_mo_472231

open OMA.S_mo_472231 OMA.Aux_mo_472231 in
theorem OMA.solution : type_of% @OMA.S_mo_472231.main := by
  let w : Fin 2 → Fin 4 → ℝ := ![![1,1,0,0],![0,0,1,-1]]
  refine ⟨1, 2, w, by norm_num, ?_⟩
  have hm : ∀ v : Fin 4 → ℝ, ∀ s : Fin 4, hmul (2*1) v s = ∑ t : Fin 4, hpow 2 s t * v t := fun v s => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · intro h; have := congrFun h 0; simp [w] at this
    · intro h; have := congrFun h 2; simp [w] at this
  · intro j s
    fin_cases j <;> fin_cases s <;> simp [w]
  · intro j s
    rw [hm]
    fin_cases j <;> fin_cases s <;> simp [w, Fin.sum_univ_four, hpow_two] <;> norm_num
  · simp [w, Fin.sum_univ_four]; norm_num
  · constructor
    · intro s
      fin_cases s <;> simp [w, Fin.sum_univ_two] <;> norm_num
    · intro s
      rw [hm]
      fin_cases s <;> simp [w, Fin.sum_univ_two, Fin.sum_univ_four, hpow_two] <;> norm_num
