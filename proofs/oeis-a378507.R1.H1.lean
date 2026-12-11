import OMAReductions.R_oeis_a378507_R1

open Nat in
theorem OMA.solution : OMA.R_oeis_a378507_R1.H1 := by
  intro n hn h36
  have odd {k} (h : ¬ 2 ∣ k) : φ (2*k) = φ k := by
    simpa using totient_mul_of_prime_of_not_dvd prime_two h
  by_cases h : 2 ∣ n
  · obtain ⟨k, rfl⟩ := h
    by_cases he : 2 ∣ k
    · have swap {m} (a : 2 ∣ m) (b : ¬ 3 ∣ m) : φ (2*m) = φ (3*m) := by
        rw [totient_mul_of_prime_of_dvd prime_two a, totient_mul_of_prime_of_not_dvd prime_three b]
      by_cases h3 : 3 ∣ k
      · obtain ⟨j, rfl⟩ := h3
        refine ⟨2*(2*j), ?_, ?_, ?_⟩
        · omega
        · omega
        · rw [show 2*(3*j) = 3*(2*j) by omega]
          apply swap <;> omega
      · refine ⟨3*k, ?_, ?_, (swap he h3).symm⟩ <;> omega
    · refine ⟨k, ?_, ?_, (odd he).symm⟩ <;> omega
  · refine ⟨2*n, ?_, ?_, odd h⟩ <;> omega
