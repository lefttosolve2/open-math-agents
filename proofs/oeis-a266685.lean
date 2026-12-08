import OMAStatements.S_oeis_a266685
import Mathlib

open OMA.S_oeis_a266685 in
theorem OMA.solution : type_of% @OMA.S_oeis_a266685.main := by
  intro n k hk
  have hg : (2 * n + 3 + k).gcd (2 * (n + 1)) = gcdAntidiagonal (2 * n + 2) (k + 1) := by
    unfold gcdAntidiagonal
    rw [Nat.gcd_sub_self_left (by omega : k + 1 ≤ 2 * n + 2),
      show 2 * n + 3 + k = (k + 1) + 2 * (n + 1) by ring, Nat.gcd_add_self_left,
      show 2 * (n + 1) = 2 * n + 2 by ring, Nat.gcd_comm]
  have h1 := (AddSubgroup.zmultiples ((2 * (n + 1) : ℕ) : ZMod (2 * n + 3 + k))).card_mul_index
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ (by omega), Nat.card_zmod] at h1
  show (AddSubgroup.zmultiples ((2 * (n + 1) : ℕ) : ZMod (2 * n + 3 + k))).index = _
  rw [← hg]
  generalize (AddSubgroup.zmultiples ((2 * (n + 1) : ℕ) : ZMod (2 * n + 3 + k))).index = I at h1 ⊢
  have hdvd := Nat.gcd_dvd_left (2 * n + 3 + k) (2 * (n + 1))
  exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd (by omega) hdvd)
    (Nat.gcd_pos_of_pos_left _ (by omega))) (h1.trans (Nat.div_mul_cancel hdvd).symm)
