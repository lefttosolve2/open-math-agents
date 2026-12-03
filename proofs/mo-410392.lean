import OMAStatements.S_mo_410392
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OMA.P_mo_410392

theorem solution :
    ∃ x : Fin 4 → ℝ × ℝ,
      (∀ k, 0 ≤ (x k).1 ∧ (x k).1 ≤ 1 ∧ 0 ≤ (x k).2 ∧ (x k).2 ≤ 1) ∧
      (∀ k l, k ≠ l →
        1 ≤ Real.sqrt (((x k).1 - (x l).1) ^ 2 + ((x k).2 - (x l).2) ^ 2)) ∧
      Int.floor ((1 + 4 * 1) / (Real.pi * 1 ^ 2)) + 1 < 4 := by
  let x : Fin 4 → ℝ × ℝ := fun
    | 0 => (0, 0)
    | 1 => (1, 0)
    | 2 => (0, 1)
    | 3 => (1, 1)
  refine ⟨x, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> simp [x]
  · intro k l hkl
    have hsq : 1 ≤ ((x k).1 - (x l).1) ^ 2 + ((x k).2 - (x l).2) ^ 2 := by
      fin_cases k <;> fin_cases l <;> simp_all [x] <;> norm_num
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (((x k).1 - (x l).1) ^ 2 + ((x k).2 - (x l).2) ^ 2) :=
          Real.sqrt_le_sqrt hsq
  · have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hlt : (1 + 4 * 1) / (Real.pi * 1 ^ 2) < (3 : ℤ) := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < Real.pi * 1 ^ 2)]
      push_cast
      linarith
    have hfl : Int.floor ((1 + 4 * 1) / (Real.pi * 1 ^ 2)) < 3 :=
      Int.floor_lt.mpr hlt
    omega

end OMA.P_mo_410392

theorem OMA.solution : type_of% @OMA.S_mo_410392.main :=
  OMA.P_mo_410392.solution
