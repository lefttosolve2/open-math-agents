import OMAStatements.S_mo_262061
import Mathlib

namespace OMA.Aux262061

theorem key7 : ∀ w : ZMod 7, w ^ 2 ≠ ((5 : ℕ) : ZMod 7) := by decide

end OMA.Aux262061

theorem OMA.solution : type_of% @OMA.S_mo_262061.main := by
  intro inst
  have hroot : ∀ x : ℚ_[7], x ^ 2 - 3 * x + 1 ≠ 0 := by
    intro x hx
    have hy : (2 * x - 3) ^ 2 = 5 := by linear_combination 4 * hx
    have h5 : ‖(5 : ℚ_[7])‖ = 1 := by
      have h5' : ‖((5 : ℤ) : ℚ_[7])‖ = 1 := by
        apply le_antisymm (Padic.norm_int_le_one 5)
        by_contra hlt
        have hlt' : ‖((5 : ℤ) : ℚ_[7])‖ < 1 := not_le.mp hlt
        rw [Padic.norm_intCast_lt_one_iff] at hlt'
        omega
      simpa using h5'
    have hnorm : ‖2 * x - 3‖ = 1 := by
      have hsq : ‖2 * x - 3‖ ^ 2 = 1 := by rw [← norm_pow, hy, h5]
      have hnn : 0 ≤ ‖2 * x - 3‖ := norm_nonneg _
      nlinarith
    let z : ℤ_[7] := ⟨2 * x - 3, le_of_eq hnorm⟩
    have hz : z ^ 2 = ((5 : ℕ) : ℤ_[7]) := by
      apply PadicInt.ext
      push_cast
      exact hy
    have h7 := congrArg (PadicInt.toZMod (p := 7)) hz
    rw [map_pow, map_natCast] at h7
    exact OMA.Aux262061.key7 _ h7
  refine ⟨hroot, ?_⟩
  rintro ⟨x, v, hv, hAv⟩
  have h0 : 2 * v 0 + v 1 = x * v 0 := by
    have h := congrFun hAv 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have h1 : v 0 + v 1 = x * v 1 := by
    have h := congrFun hAv 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hx := hroot x
  have e0 : (x ^ 2 - 3 * x + 1) * v 0 = 0 := by linear_combination (-(x - 1)) * h0 - h1
  have e1 : (x ^ 2 - 3 * x + 1) * v 1 = 0 := by linear_combination -h0 - (x - 2) * h1
  have v0 : v 0 = 0 := by
    rcases mul_eq_zero.mp e0 with h | h
    · exact absurd h hx
    · exact h
  have v1 : v 1 = 0 := by
    rcases mul_eq_zero.mp e1 with h | h
    · exact absurd h hx
    · exact h
  apply hv
  funext i
  fin_cases i
  · exact v0
  · exact v1
