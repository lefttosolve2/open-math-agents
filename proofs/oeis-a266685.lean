import OMAStatements.S_oeis_a266685
import Mathlib

namespace OMA.Proof_oeis_a266685

open OMA.S_oeis_a266685

private lemma loops_eq_gcd (N j : ℕ) (hN : 0 < N) : loops N j = Nat.gcd N (2 * j) := by
  haveI : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
  unfold loops
  let H : AddSubgroup (ZMod N) := AddSubgroup.zmultiples ((2 * j : ℕ) : ZMod N)
  have hlag : Nat.card (ZMod N ⧸ H) * Nat.card H = Nat.card (ZMod N) := by
    have h1 := AddSubgroup.index_mul_card H
    rwa [AddSubgroup.index_eq_card] at h1
  have hcard_G : Nat.card (ZMod N) = N := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hcard_H : Nat.card H = N / Nat.gcd N (2 * j) := by
    change Nat.card (AddSubgroup.zmultiples ((2 * j : ℕ) : ZMod N)) = N / Nat.gcd N (2 * j)
    rw [Nat.card_zmultiples, ZMod.addOrderOf_coe (2 * j) (Nat.pos_iff_ne_zero.mp hN)]
  rw [hcard_G, hcard_H] at hlag
  have hdvd : Nat.gcd N (2 * j) ∣ N := Nat.gcd_dvd_left N (2 * j)
  have hmul : Nat.gcd N (2 * j) * (N / Nat.gcd N (2 * j)) = N := Nat.mul_div_cancel' hdvd
  have hpos : 0 < N / Nat.gcd N (2 * j) := by
    apply Nat.div_pos (Nat.le_of_dvd hN hdvd)
    exact Nat.gcd_pos_of_pos_left _ hN
  exact Nat.eq_of_mul_eq_mul_right hpos (hlag.trans hmul.symm)

private lemma main_proof : ∀ n k : ℕ, k ≤ 2 * n + 1 →
    loops (2 * n + 3 + k) (n + 1) = gcdAntidiagonal (2 * n + 2) (k + 1) := by
  intro n k hk
  rw [loops_eq_gcd (2 * n + 3 + k) (n + 1) (by omega)]
  unfold gcdAntidiagonal
  have h1 : 2 * n + 3 + k = (k + 1) + (2 * (n + 1)) := by omega
  have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
  rw [h1, Nat.gcd_add_self_left, h2, Nat.gcd_comm]
  have h3 : (2 * n + 2 - (k + 1)) + (k + 1) = 2 * n + 2 := by omega
  conv_lhs => rw [← h3]
  rw [Nat.gcd_add_self_left]

end OMA.Proof_oeis_a266685

theorem OMA.solution : type_of% @OMA.S_oeis_a266685.main :=
  OMA.Proof_oeis_a266685.main_proof
