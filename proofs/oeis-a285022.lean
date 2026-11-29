import OMAStatements.S_oeis_a285022
import Mathlib

/-!
Disproof of Sylvester's conjecture A002088(n) > 3n^2/Pi^2 (OEIS A285022) at n = 820,
the first counterexample (Sarma, 1936): Sum_{k=1..820} phi(k) = 204376, while
3*820^2/Pi^2 > 3*820^2/3.1416^2 > 204384.
The totient sum is computed in 20 blocks of 41 terms with a list-based totient `tot`,
proved equal to `Nat.totient`.
-/

namespace OMA.A285022Disproof

open OMA.S_oeis_a285022

def tot (n : ℕ) : ℕ := (List.range n).countP (fun k => Nat.gcd n k == 1)

theorem tot_eq (n : ℕ) : Nat.totient n = tot n := by
  rw [Nat.totient, ← Nat.count_eq_card_filter_range, Nat.count, tot]
  apply List.countP_congr
  intro x _
  simp [Nat.Coprime]

/-- T a m = Sum_{k=a+1..a+m} tot k. -/
def T (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => T a m + tot (a + m + 1)

theorem sum_split (a m : ℕ) : sumTotient (a + m) = sumTotient a + T a m := by
  induction m with
  | zero => simp [T]
  | succ m ih =>
    rw [show a + (m + 1) = (a + m) + 1 by omega, sumTotient,
      Finset.sum_Icc_succ_top (by omega), ← sumTotient, ih, T, tot_eq, Nat.add_assoc]

theorem c0 : T 0 41 = 530 := by
  decide +kernel

theorem c1 : T 41 41 = 1530 := by
  decide +kernel

theorem c2 : T 82 41 = 2576 := by
  decide +kernel

theorem c3 : T 123 41 = 3598 := by
  decide +kernel

theorem c4 : T 164 41 = 4622 := by
  decide +kernel

theorem c5 : T 205 41 = 5568 := by
  decide +kernel

theorem c6 : T 246 41 = 6734 := by
  decide +kernel

theorem c7 : T 287 41 = 7592 := by
  decide +kernel

theorem c8 : T 328 41 = 8780 := by
  decide +kernel

theorem c9 : T 369 41 = 9680 := by
  decide +kernel

theorem c10 : T 410 41 = 10824 := by
  decide +kernel

theorem c11 : T 451 41 = 11656 := by
  decide +kernel

theorem c12 : T 492 41 = 12900 := by
  decide +kernel

theorem c13 : T 533 41 = 13674 := by
  decide +kernel

theorem c14 : T 574 41 = 14876 := by
  decide +kernel

theorem c15 : T 615 41 = 15854 := by
  decide +kernel

theorem c16 : T 656 41 = 16972 := by
  decide +kernel

theorem c17 : T 697 41 = 17688 := by
  decide +kernel

theorem c18 : T 738 41 = 19206 := by
  decide +kernel

theorem c19 : T 779 41 = 19516 := by
  decide +kernel

theorem s820 : sumTotient 820 = 204376 := by
  have h0 : sumTotient 0 = 0 := rfl
  have h1 : sumTotient 41 = sumTotient 0 + T 0 41 := sum_split 0 41
  have h2 : sumTotient 82 = sumTotient 41 + T 41 41 := sum_split 41 41
  have h3 : sumTotient 123 = sumTotient 82 + T 82 41 := sum_split 82 41
  have h4 : sumTotient 164 = sumTotient 123 + T 123 41 := sum_split 123 41
  have h5 : sumTotient 205 = sumTotient 164 + T 164 41 := sum_split 164 41
  have h6 : sumTotient 246 = sumTotient 205 + T 205 41 := sum_split 205 41
  have h7 : sumTotient 287 = sumTotient 246 + T 246 41 := sum_split 246 41
  have h8 : sumTotient 328 = sumTotient 287 + T 287 41 := sum_split 287 41
  have h9 : sumTotient 369 = sumTotient 328 + T 328 41 := sum_split 328 41
  have h10 : sumTotient 410 = sumTotient 369 + T 369 41 := sum_split 369 41
  have h11 : sumTotient 451 = sumTotient 410 + T 410 41 := sum_split 410 41
  have h12 : sumTotient 492 = sumTotient 451 + T 451 41 := sum_split 451 41
  have h13 : sumTotient 533 = sumTotient 492 + T 492 41 := sum_split 492 41
  have h14 : sumTotient 574 = sumTotient 533 + T 533 41 := sum_split 533 41
  have h15 : sumTotient 615 = sumTotient 574 + T 574 41 := sum_split 574 41
  have h16 : sumTotient 656 = sumTotient 615 + T 615 41 := sum_split 615 41
  have h17 : sumTotient 697 = sumTotient 656 + T 656 41 := sum_split 656 41
  have h18 : sumTotient 738 = sumTotient 697 + T 697 41 := sum_split 697 41
  have h19 : sumTotient 779 = sumTotient 738 + T 738 41 := sum_split 738 41
  have h20 : sumTotient 820 = sumTotient 779 + T 779 41 := sum_split 779 41
  rw [c0] at h1
  rw [c1] at h2
  rw [c2] at h3
  rw [c3] at h4
  rw [c4] at h5
  rw [c5] at h6
  rw [c6] at h7
  rw [c7] at h8
  rw [c8] at h9
  rw [c9] at h10
  rw [c10] at h11
  rw [c11] at h12
  rw [c12] at h13
  rw [c13] at h14
  rw [c14] at h15
  rw [c15] at h16
  rw [c16] at h17
  rw [c17] at h18
  rw [c18] at h19
  rw [c19] at h20
  omega

theorem bound : (204376 : ℝ) < 3 * (820 : ℝ) ^ 2 / Real.pi ^ 2 := by
  have hp := Real.pi_lt_d4
  have hp0 := Real.pi_pos
  have hsq : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

end OMA.A285022Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285022.main) := by
  intro h
  have h1 := h 820 (by norm_num)
  rw [OMA.A285022Disproof.s820] at h1
  have h2 := OMA.A285022Disproof.bound
  push_cast at h1 h2
  linarith
