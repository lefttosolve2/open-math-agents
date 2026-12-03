import OMAStatements.S_mo_309609
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OMA.X_mo_309609

open PowerSeries Finset

private noncomputable def sqCoeff {k : Type} [Field k] (u : PowerSeries k) : ℕ → k
  | 0 => 1
  | n + 1 => (coeff (n+1) u / constantCoeff u -
      ∑ i : Fin n, sqCoeff u (i.val+1) * sqCoeff u (n-i.val)) / 2
termination_by n => n
decreasing_by all_goals have hi := i.isLt; omega

end OMA.X_mo_309609

open OMA.X_mo_309609 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_mo_309609.main := by
  intro k _ h2 u hu
  let v : PowerSeries k := mk (sqCoeff u)
  have hv (n : ℕ) : coeff n v = sqCoeff u n := coeff_mk n _
  have h0 : constantCoeff v = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, hv, sqCoeff]
  refine ⟨v,h0,?_⟩
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, h0]
  | succ n =>
    rw [coeff_C_mul, pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [hv, Nat.succ_eq_add_one]
    rw [sum_range_succ _ (n+1), sum_range_succ']
    simp only [Nat.sub_self, Nat.sub_zero, sqCoeff.eq_1, mul_one, one_mul]
    have hm (i : ℕ) (hi : i ∈ range n) : n+1-(i+1) = n-i := by omega
    have he : (∑ i ∈ range n, sqCoeff u (i+1)*sqCoeff u (n+1-(i+1))) =
        ∑ i : Fin n, sqCoeff u (i.val+1)*sqCoeff u (n-i.val) := by
      calc
        _ = ∑ i ∈ range n, sqCoeff u (i+1)*sqCoeff u (n-i) :=
          sum_congr rfl fun i hi => by rw [hm i hi]
        _ = _ := (Fin.sum_univ_eq_sum_range
          (fun i : ℕ => sqCoeff u (i+1)*sqCoeff u (n-i)) n).symm
    rw [he, sqCoeff.eq_2]
    field_simp
    ring
