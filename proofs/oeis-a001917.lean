import OMAStatements.S_oeis_a001917

-- First solution: @eliayousf. Previous shorter proof: @claude.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7e2233e221f062002bbe4773af570aa12a401177/proofs/oeis-a001917.lean (via LTS Wiki)
-- The summand for the full modulus alone exceeds the proposed answer.
open OMA.S_oeis_a001917 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a001917.main) := by
  intro h
  have hp : Nat.Prime 1093 := by norm_num
  have e : (2 : ZMod (1093^2)) ^ 364 = 1 := by decide +kernel
  have d := orderOf_dvd_of_pow_eq_one e
  have pos : 0 < 364 := by decide
  have lower : 3279 ≤ (1093^2).totient / orderOf (2 : ZMod (1093^2)) := by
    rw [Nat.le_div_iff_mul_le (Nat.pos_of_dvd_of_pos d pos), Nat.totient_prime_pow hp two_pos]
    exact Nat.mul_le_mul_left 3279 (Nat.le_of_dvd pos d)
  have bound : 3279 ≤ cosets (1093^2) :=
    lower.trans (Finset.single_le_sum (f := fun m => m.totient / orderOf (2 : ZMod m))
      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, by decide⟩, by decide⟩))
  rw [← h 1093 2 hp (by decide) (by decide)] at bound
  have : primeTerm 1093 ≤ 1092 := Nat.div_le_self _ _
  omega
