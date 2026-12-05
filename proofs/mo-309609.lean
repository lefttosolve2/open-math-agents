import OMAStatements.S_mo_309609
import Mathlib

open PowerSeries

private noncomputable def sqc {k : Type} [Field k] (a : ℕ → k) : ℕ → k
  | 0 => 1
  | n+1 => (a (n+1) - ∑ i : Fin n, sqc a (i.val+1) * sqc a (n-i.val)) / 2
termination_by n => n
decreasing_by all_goals omega

theorem OMA.solution : type_of% @OMA.S_mo_309609.main := by
  intro k _ h2 u hu
  let c := constantCoeff u
  let a := fun n => coeff n u / c
  let v : PowerSeries k := mk (sqc a)
  have h0 : sqc a 0 = 1 := by rw [sqc]
  refine ⟨v, ?_, ?_⟩
  · simpa [v, ← coeff_zero_eq_constantCoeff_apply] using h0
  ext n
  rw [coeff_C_mul, pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [v, coeff_mk]
  cases n with
  | zero => simp [h0, c, coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, Nat.sub_zero, h0, mul_one, one_mul, Nat.succ_sub_succ_eq_sub]
    rw [← Fin.sum_univ_eq_sum_range]
    have hn : sqc a (n+1) = _ := sqc.eq_2 a n
    rw [hn]
    change coeff (n+1) u = c * _
    have hc : c ≠ 0 := hu
    dsimp only [a]
    field_simp [hc, h2]  
    <;> ring
