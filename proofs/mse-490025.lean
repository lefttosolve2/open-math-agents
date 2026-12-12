import OMAStatements.S_mse_490025
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_490025.main := by
  intro a h1 hrec
  have claim : ∀ n, 1 ≤ n → 1 ≤ a n ∧ 5 ^ n ∣ a n ∧ 2 ^ (n + 1) ∣ a n - 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [h1]; norm_num
    | succ n hn ih =>
      obtain ⟨hpos, h5, h2⟩ := ih
      rw [hrec n hn]
      refine ⟨Nat.one_le_pow _ _ hpos, ?_, ?_⟩
      · rw [sq]
        have h55 : 5 ^ (n + 1) ∣ 5 ^ n * 5 ^ n := by
          rw [← pow_add]
          exact Nat.pow_dvd_pow 5 (by omega)
        exact h55.trans (Nat.mul_dvd_mul h5 h5)
      · obtain ⟨k, hk⟩ := h2
        have e : a n = 2 ^ (n + 1) * k + 1 := by omega
        rw [e]
        refine ⟨2 ^ n * k ^ 2 + k, ?_⟩
        have e2 : (2 ^ (n + 1) * k + 1) ^ 2 = 2 ^ (n + 1 + 1) * (2 ^ n * k ^ 2 + k) + 1 := by ring
        rw [e2, Nat.add_sub_cancel]
  intro n hn
  obtain ⟨hpos, h5, h2⟩ := claim n hn
  rw [hrec n hn]
  have hdvd : 10 ^ n ∣ a n ^ 2 - a n := by
    have e : a n ^ 2 - a n = a n * (a n - 1) := by rw [Nat.mul_sub_one, sq]
    rw [e, show (10 : ℕ) ^ n = 5 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow n n (by norm_num)) (h5.mul_right _)
      (((pow_dvd_pow 2 (Nat.le_succ n)).trans h2).mul_left _)
  have hle : a n ≤ a n ^ 2 := by nlinarith
  exact ((Nat.modEq_iff_dvd' hle).mpr hdvd).symm
