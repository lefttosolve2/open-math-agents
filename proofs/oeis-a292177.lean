import OMAStatements.S_oeis_a292177
import Mathlib

/-! Proof. For an odd prime `p` the divisors are `1` and `p`.
* `d = 1`, `q = p`: the positive term carries the factor `C(0, p - 2) = 0` (as `p - 2 ≥ 1`), and
  the negative term carries the factor `(1 - 1 : ℕ) = 0`.
* `d = p`, `q = 1`: the positive term needs `2 ≤ 1` and the negative term needs `p - 1 ≤ 1`;
  both fail, since `p ≥ 3`.
So every summand vanishes. -/

namespace OMA.P_a292177
open OMA.S_oeis_a292177

theorem result : type_of% @OMA.S_oeis_a292177.main := by
  intro p hp hodd
  have h3 : 3 ≤ p := by
    obtain ⟨k, rfl⟩ := hodd
    have := hp.two_le
    omega
  unfold coefficient
  rw [Nat.Prime.divisors hp, Finset.sum_pair (Ne.symm hp.one_lt.ne'), Nat.div_one,
    Nat.div_self hp.pos]
  simp only [positiveCoefficient, negativeCoefficient]
  rw [if_pos (show 2 ≤ p by omega), if_pos (show 1 - 1 ≤ p by omega),
    if_neg (show ¬ 2 ≤ 1 by omega), if_neg (show ¬ p - 1 ≤ 1 by omega),
    Nat.choose_eq_zero_of_lt (show 1 - 1 < p - 2 by omega)]
  simp

end OMA.P_a292177

theorem OMA.solution : type_of% @OMA.S_oeis_a292177.main := OMA.P_a292177.result
