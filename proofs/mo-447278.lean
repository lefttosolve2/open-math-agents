import OMAStatements.S_mo_447278
import Mathlib

namespace OMA.B447278

open OMA.S_mo_447278 Finset

def c (n : ℕ) : ℚ := ((∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (T n k : ℤ) : ℤ) : ℚ) /
      (((Finset.range (n + 1)).lcm fun k => k + 1 : ℕ) : ℚ)

theorem key : ∀ n ∈ Finset.range (30 + 1),
    c n = 1 - ∑ k ∈ range n, (n.choose k : ℚ) / ((n : ℚ) - k + 1) * c k := by
  decide +kernel

theorem agree : ∀ n : ℕ, n ≤ 30 → bernoulli' n = c n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [bernoulli'_def, key n (Finset.mem_range.mpr (by omega))]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [ih k hk' (by omega)]

end OMA.B447278

theorem OMA.solution : type_of% @OMA.S_mo_447278.main := by
  intro n hn
  exact OMA.B447278.agree n hn
