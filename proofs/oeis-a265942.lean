import OMAStatements.S_oeis_a265942

open OMA.S_oeis_a265942

-- Moving forward four places preserves all the old coefficients modulo four.
-- The four new summands have residues 2, 0, 2, 0.
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a265942.main := by
  suffices H : ∀ n, (a (n+3) : ZMod 4) = 2 by
    rintro (_|_|_|n) hn <;> try omega
    exact (ZMod.intCast_eq_intCast_iff' _ 2 4).mp (by simpa using H n)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain _|_|_|_|n := n
    all_goals try norm_num [a, Fin.sum_univ_castSucc] <;> decide
    conv_rhs => rw [← ih n (by omega)]
    conv_lhs => rw [a]
    conv_rhs => rw [a]
    iterate 4 rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    push_cast
    have odd (j : ℕ) : (3 : ZMod 4)^j * 2 = 2 := by
      induction j with
      | zero => simp
      | succ j h => rw [pow_succ, mul_assoc, show (3:ZMod 4)*2=2 by decide, h]
    rw [ih n (by omega), ih (n+1) (by omega), ih (n+2) (by omega), ih (n+3) (by omega)]
    norm_num [Nat.add_sub_cancel_left, show (4:ZMod 4)=0 by decide,
      show (5:ZMod 4)=1 by decide, show (2:ZMod 4)^(n+6)=0 by
        rw [pow_add, show (2:ZMod 4)^6=0 by decide, mul_zero], mul_assoc, odd]
    rw [show (5:ZMod 4)=1 by decide, show (4:ZMod 4)=0 by decide, one_pow, zero_pow (by omega), zero_mul, add_zero, one_mul, add_assoc, show -(2:ZMod 4) + -2 = 0 by decide, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show n+6+1-k.val+1 = (n+2+1-k.val+1)+4 by omega, pow_add,
      show (-1:ZMod 4)^4=1 by decide, mul_one,
      show n+6+1-k.val = n+2+1-k.val+4 by omega, Nat.cast_add, Nat.cast_ofNat,
      show (4:ZMod 4)=0 by decide, add_zero, Nat.cast_sub (by omega)]
    push_cast
    rfl
