import OMAReductions.R_oeis_a288477_R1_H1_R1_H2_R1

-- Finite witness range from @dreadloop’s parent reduction (#246105).
-- The kernel checks the 64-index blocks and the primality of each witness.

namespace OMA

private def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
      if n < d * d then true
      else if d ∣ n then false else trial n (d + 1) fuel

private theorem trial_sound {n d fuel : ℕ} (h : trial n d fuel = true) :
    ∀ j, d ≤ j → j < d + fuel → j * j ≤ n → ¬ j ∣ n := by
  induction fuel generalizing d with
  | zero => omega
  | succ fuel ih =>
      intro j hd hj hsq
      by_cases stop : n < d * d
      · have hle := Nat.mul_self_le_mul_self hd
        omega
      · by_cases divides : d ∣ n
        · simp [trial, stop, divides] at h
        · rw [trial, if_neg stop, if_neg divides] at h
          by_cases he : j = d
          · simpa only [he] using divides
          · exact ih h j (by omega) (by omega) hsq

private def primeTest (n : ℕ) : Bool := decide (2 ≤ n) && trial n 2 n

private theorem primeTest_sound {n : ℕ} (h : primeTest n = true) : n.Prime := by
  rw [primeTest, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun j hj hsq => trial_sound h.2 j hj ?_ (Nat.le_sqrt.mp hsq)⟩
  have hle := hsq.trans (Nat.sqrt_le_self n)
  omega

private def hit (m k : ℕ) : Bool :=
  primeTest (m + 2 ^ k + 1) || primeTest (m + 2 ^ k - 1)

private def search (m : ℕ) : Bool := (List.range 17).any fun j => hit m (j + 1)

private theorem search_sound {m : ℕ} (h : search m = true) :
    ∃ k : ℕ, 1 ≤ k ∧ ((m + 2 ^ k + 1).Prime ∨ (m + 2 ^ k - 1).Prime) := by
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h
  refine ⟨j + 1, by omega, ?_⟩
  rcases Bool.or_eq_true_iff.mp hj with hp | hp
  · exact Or.inl (primeTest_sound hp)
  · exact Or.inr (primeTest_sound hp)

private def scan (i : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => (decide ((4 * i) % 3 = 0) || search (4 * i)) && scan (i + 1) n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked (b : ℕ) (hb : b < 49) : scan (1024 + 64 * b) 64 = true := by
  interval_cases b <;> decide +kernel

private theorem scan_sound {i n j : ℕ} (h : scan i n = true)
    (hi : i ≤ j) (hj : j < i + n) (hm : (4 * j) % 3 ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ (((4 * j) + 2 ^ k + 1).Prime ∨ ((4 * j) + 2 ^ k - 1).Prime) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      change ((decide ((4 * i) % 3 = 0) || search (4 * i)) && scan (i + 1) n) = true at h
      obtain ⟨hnow, hnext⟩ := Bool.and_eq_true_iff.mp h
      by_cases he : i = j
      · subst i
        exact search_sound (by simpa [hm] using hnow)
      · exact ih hnext (by omega) (by omega)

end OMA

theorem OMA.solution : OMA.R_oeis_a288477_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hhi hfour hthree
  let i := m / 4
  have hm : m = 4 * i := by dsimp [i]; omega
  have hl : 1024 ≤ i := by omega
  have hh : i ≤ 4096 := by omega
  let b := (i - 1024) / 64
  have hb : b < 49 := by dsimp [b]; omega
  rw [hm] at hthree ⊢
  exact OMA.scan_sound (OMA.checked b hb) (by dsimp [b]; omega) (by dsimp [b]; omega) hthree

