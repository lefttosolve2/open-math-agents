import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1_H2_R2

/-!
# The odd predecessor of a dyadic power of two

The Fermat factorization `2^(2^(j+1)) - 1 = (2^(2^j) - 1) * (2^(2^j) + 1)` gives the bound by
induction on `j`: the factor `2^(2^j) + 1` costs `2 * 2^j + 1` ones, since `2^(2^j)` costs
`2 * 2^j` ones.
-/

open Mathoverflow75792

theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R2.H1 := by
  intro j
  induction j with
  | zero => exact ⟨1, by simpa using Reachable.one, by norm_num⟩
  | succ j ih =>
    obtain ⟨b, hb, hble⟩ := ih
    have hpos : 0 < 2 ^ j := by positivity
    have hpow : Reachable (2 ^ (2 ^ j)) (2 * 2 ^ j) := Reachable.pow 2 (2 ^ j) (by norm_num) hpos
    have hplus : Reachable (2 ^ (2 ^ j) + 1) (2 * 2 ^ j + 1) := hpow.add Reachable.one
    have hprod := hb.mul hplus
    obtain ⟨y, hy⟩ : ∃ y, 2 ^ (2 ^ j) = y + 1 :=
      ⟨2 ^ (2 ^ j) - 1, (Nat.sub_add_cancel (Nat.one_le_two_pow)).symm⟩
    have hsq : 2 ^ (2 ^ (j + 1)) = (y + 1) ^ 2 := by
      rw [pow_succ, pow_mul, hy]
    have hfac : 2 ^ (2 ^ (j + 1)) - 1 = (2 ^ (2 ^ j) - 1) * (2 ^ (2 ^ j) + 1) := by
      rw [hsq, hy, show (y + 1) ^ 2 = y * (y + 2) + 1 by ring]
      simp
    refine ⟨b + (2 * 2 ^ j + 1), hfac ▸ hprod, ?_⟩
    rw [pow_succ]
    omega
