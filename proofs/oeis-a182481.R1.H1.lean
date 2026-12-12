import OMAReductions.R_oeis_a182481_R1
namespace OMA.Auto
def pl : ℕ → ℕ → ℕ → Bool
  | 0, x, d => Nat.blt x (d * d)
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 2))
theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro x d h m hm hmx _
    simp only [pl, Nat.blt_eq] at h
    nlinarith [Nat.mul_le_mul hm hm]
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · omega
      · exact ih x (d + 2) h2 m (by omega) hmx (by omega)
def pr (x : ℕ) : Bool := Nat.beq x 2 || (Nat.blt 2 x && Nat.blt 0 (x % 2) && pl x x 3)
theorem pr_prime (x : ℕ) : pr x = true → x.Prime := by
  simp only [pr, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq]
  rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
  · exact Nat.prime_two
  · by_contra hp
    have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
    have hd := Nat.minFac_dvd x
    have hodd : x.minFac % 2 = 1 := by
      rcases h4.eq_two_or_odd with h5 | h5
      · rw [h5] at hd; omega
      · exact h5
    rcases Nat.eq_or_lt_of_le h4.two_le with h5 | h5
    · omega
    · exact pl_sound _ _ _ h3 _ (by omega) (by nlinarith) (by omega) (Nat.mod_eq_zero_of_dvd hd)
end OMA.Auto
open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a182481_R1.H1 := by
  have h1 : ∀ n ≤ 200, 0 < n → ∃ k ∈ [1, 2, 3, 4, 5, 7, 9, 6, 8, 15, 10, 11, 20, 14, 21, 22, 43, 19, 13, 16, 30, 17, 39, 24, 27, 31], 0 < k ∧ pr (6 * k * n - 1) = true ∧ pr (6 * k * n + 1) = true := by decide +kernel
  have h2 : ∀ n ≤ 400, 200 < n → ∃ k ∈ [1, 5, 2, 3, 4, 10, 7, 6, 13, 20, 9, 8, 11, 15, 19, 22, 12, 14, 25, 18, 23, 35, 50, 31, 29, 33, 16, 28, 17, 26, 27, 34, 30], 0 < k ∧ pr (6 * k * n - 1) = true ∧ pr (6 * k * n + 1) = true := by decide +kernel
  have h3 : ∀ n ≤ 600, 400 < n → ∃ k ∈ [1, 2, 3, 5, 7, 10, 4, 6, 12, 14, 11, 15, 8, 13, 20, 30, 9, 28, 24, 19, 23, 27, 36, 22, 26, 66, 42, 25, 37, 16, 50, 35, 18, 32, 44, 134, 40, 78], 0 < k ∧ pr (6 * k * n - 1) = true ∧ pr (6 * k * n + 1) = true := by decide +kernel
  have h4 : ∀ n ≤ 800, 600 < n → ∃ k ∈ [1, 2, 5, 4, 3, 7, 10, 6, 9, 8, 15, 17, 11, 20, 14, 25, 18, 13, 22, 21, 23, 12, 19, 48, 28, 31, 35, 38, 30, 61, 32, 40, 60, 16], 0 < k ∧ pr (6 * k * n - 1) = true ∧ pr (6 * k * n + 1) = true := by decide +kernel
  have h5 : ∀ n ≤ 1000, 800 < n → ∃ k ∈ [1, 5, 2, 7, 3, 4, 10, 6, 8, 12, 20, 15, 13, 17, 9, 11, 14, 16, 22, 21, 18, 39, 25, 23, 24, 38, 29, 58, 30, 54, 34, 27, 33, 19, 70, 47, 37, 55, 31, 40, 28], 0 < k ∧ pr (6 * k * n - 1) = true ∧ pr (6 * k * n + 1) = true := by decide +kernel
  intro n hn0 hn
  by_cases hc : n ≤ 200
  · obtain ⟨k, -, hk0, hp1, hp2⟩ := h1 n hc hn0
    exact ⟨k, hk0, pr_prime _ hp1, pr_prime _ hp2⟩
  by_cases hc : n ≤ 400
  · obtain ⟨k, -, hk0, hp1, hp2⟩ := h2 n hc (by omega)
    exact ⟨k, hk0, pr_prime _ hp1, pr_prime _ hp2⟩
  by_cases hc : n ≤ 600
  · obtain ⟨k, -, hk0, hp1, hp2⟩ := h3 n hc (by omega)
    exact ⟨k, hk0, pr_prime _ hp1, pr_prime _ hp2⟩
  by_cases hc : n ≤ 800
  · obtain ⟨k, -, hk0, hp1, hp2⟩ := h4 n hc (by omega)
    exact ⟨k, hk0, pr_prime _ hp1, pr_prime _ hp2⟩
  · obtain ⟨k, -, hk0, hp1, hp2⟩ := h5 n hn (by omega)
    exact ⟨k, hk0, pr_prime _ hp1, pr_prime _ hp2⟩
