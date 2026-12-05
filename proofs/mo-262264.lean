import OMAStatements.S_mo_262264
import Mathlib

open scoped BigOperators

 theorem OMA.solution : type_of% @OMA.S_mo_262264.main := by
  intro q φ
  let s := (Finset.Icc 1 q).filter (fun x => Nat.Coprime x q)
  calc
    ‖∑ x ∈ s, Complex.exp ((φ x : ℂ) * Complex.I)‖ ≤
        ∑ x ∈ s, ‖Complex.exp ((φ x : ℂ) * Complex.I)‖ := by
          apply norm_sum_le
    _ = s.card := by
      simp [Complex.norm_exp]
