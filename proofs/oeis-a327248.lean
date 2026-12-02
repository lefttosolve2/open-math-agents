import OMAStatements.S_oeis_a327248
import Mathlib

open OMA.S_oeis_a327248

namespace OMA.P_oeis_a327248

lemma pell_step (n : ℕ) : pell (n + 2) = 2 * pell (n + 1) + pell n := rfl

lemma x_succ (n : ℕ) : x (n + 1) = 2 * z n + 3 * x n := by
  unfold x z
  have h1 : pell (2 * n + 3) = 2 * pell (2 * n + 2) + pell (2 * n + 1) := by
    simpa [Nat.add_assoc] using pell_step (2 * n + 1)
  have h2 : pell (2 * n + 2) = 2 * pell (2 * n + 1) + pell (2 * n) := by
    simpa [Nat.add_assoc] using pell_step (2 * n)
  rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega, h1, h2]
  ring

lemma z_succ (n : ℕ) : z (n + 1) = 3 * z n + 4 * x n := by
  unfold z x
  have h1 : pell (2 * n + 3) = 2 * pell (2 * n + 2) + pell (2 * n + 1) := by
    simpa [Nat.add_assoc] using pell_step (2 * n + 1)
  have h2 : pell (2 * n + 2) = 2 * pell (2 * n + 1) + pell (2 * n) := by
    simpa [Nat.add_assoc] using pell_step (2 * n)
  rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
      show 2 * (n + 1) = 2 * n + 2 by omega, h1, h2]
  ring

lemma invariants (n : ℕ) :
    z n ^ 2 = 2 * x n ^ 2 - 1 ∧ Odd (x n) ∧ 0 < x n ∧ 0 < z n ∧
      4 * (n : ℤ) + 1 ≤ x n := by
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [x, z, pell]
  | succ n ih =>
      obtain ⟨hpell, hxodd, hxpos, hzpos, hxlower⟩ := ih
      have hxs := x_succ n
      have hzs := z_succ n
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hzs, hxs]
        nlinarith [hpell]
      · rw [hxs]
        obtain ⟨r, hr⟩ := hxodd
        use z n + 3 * r + 1
        rw [hr]
        ring
      · rw [hxs]
        nlinarith
      · rw [hzs]
        nlinarith
      · have hzge1 : 1 ≤ z n := by omega
        have hn1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by norm_num
        rw [hxs, hn1]
        nlinarith

end OMA.P_oeis_a327248

theorem OMA.solution : type_of% @OMA.S_oeis_a327248.main := by
  intro n hn
  obtain ⟨hpell, hxodd, hxpos, hzpos, hxlower⟩ := OMA.P_oeis_a327248.invariants n
  have hsquare : (4 : ℤ) ∣ x n ^ 2 - 1 := by
    obtain ⟨r, hr⟩ := hxodd
    use r * (r + 1)
    rw [hr]
    ring
  obtain ⟨d, hd⟩ := hsquare
  refine ⟨d, 2, ?_, by norm_num, ?_, ?_⟩
  · have hnz : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have hxge5 : 5 ≤ x n := by nlinarith
    have hsqpos : 0 < x n ^ 2 - 1 := by nlinarith
    nlinarith [hd, hsqpos]
  · nlinarith [hd]
  · nlinarith [hd, hpell]
