import OMAStatements.S_mo_183138
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_183138.main := by
  intro s hsum hnonneg hanti n
  have h1 : ∑ k ∈ Finset.range (n + 1), s n ≤ ∑ k ∈ Finset.range (n + 1), s k := by
    apply Finset.sum_le_sum
    intro k hk
    exact hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have h2 : ∑ k ∈ Finset.range (n + 1), s k ≤ ∑' k, s k :=
    Summable.sum_le_tsum (Finset.range (n + 1)) (fun k _ => hnonneg k) hsum
  have h3 : ∑ k ∈ Finset.range (n + 1), s n = s n * ((n : ℝ) + 1) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hpos]
  linarith
