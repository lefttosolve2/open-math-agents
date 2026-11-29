import OMAStatements.S_oeis_a261958

open OMA.S_oeis_a261958 PowerSeries

private theorem step_eq (n : ℕ) (hn : 3 ≤ n) :
    (a (n) : ℤ) = (a (n-2) : ℤ) + (inc (n) : ℤ) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k+3 := ⟨n-3, by omega⟩
  rw [a, show k+3-2 = k+1 by omega]
  push_cast
  rfl

private theorem recurrent (n : ℕ) (hn : 10 < n) :
    (a (n) : ℤ) = (a (n-2) : ℤ) + (a (n-8) : ℤ) - (a (n-10) : ℤ) := by
  have h8 : n % 8 = (n-8)%8 := by omega
  have h2 : n % 2 = (n-8)%2 := by omega
  have hinc : inc n = inc (n-8) := by unfold inc; rw [h8,h2]
  have h := step_eq n (by omega)
  have h' := step_eq (n-8) (by omega)
  rw [show n-8-2 = n-10 by omega, ← hinc] at h'
  omega

private theorem series_eq :
    PowerSeries.mk (fun i => (a i : ℤ)) *
      ((X - 1)^2 * (X + 1)^2 * (X^2+1) * (X^4+1)) =
    X ^ 10 + 4 * X ^ 9 + 3 * X ^ 8 + 4 * X ^ 7 + 4 * X ^ 6 + 16 * X ^ 5 + 12 * X ^ 4 +
        12 * X ^ 3 + 11 * X ^ 2 + 4 * X + 1 := by
  have den : ((X - 1)^2 * (X + 1)^2 * (X^2+1) * (X^4+1) : PowerSeries ℤ) =
      1 - X^2 - X^8 + X^10 := by ring
  have num : (X ^ 10 + 4 * X ^ 9 + 3 * X ^ 8 + 4 * X ^ 7 + 4 * X ^ 6 + 16 * X ^ 5 + 12 * X ^ 4 +
        12 * X ^ 3 + 11 * X ^ 2 + 4 * X + 1 : PowerSeries ℤ) =
    C (1 : ℤ) * (X : PowerSeries ℤ)^0 + C (4 : ℤ) * (X : PowerSeries ℤ)^1 + C (11 : ℤ) * (X : PowerSeries ℤ)^2 + C (12 : ℤ) * (X : PowerSeries ℤ)^3 + C (12 : ℤ) * (X : PowerSeries ℤ)^4 + C (16 : ℤ) * (X : PowerSeries ℤ)^5 + C (4 : ℤ) * (X : PowerSeries ℤ)^6 + C (4 : ℤ) * (X : PowerSeries ℤ)^7 + C (3 : ℤ) * (X : PowerSeries ℤ)^8 + C (4 : ℤ) * (X : PowerSeries ℤ)^9 + C (1 : ℤ) * (X : PowerSeries ℤ)^10 := by simp; ring
  rw [den,num]
  refine PowerSeries.ext fun n => ?_
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_C]
  by_cases h : n ≤ 10
  · interval_cases n <;> norm_num [a, inc]
  · have hr := recurrent n (by omega)
    have h2 : 2 ≤ n := by omega
    have h8 : 8 ≤ n := by omega
    have h10 : 10 ≤ n := by omega
    simp only [if_pos h2, if_pos h8, if_pos h10]
    have hb : ∀ k ≤ 10, n-k ≠ 0 := by omega
    simp (disch := omega) only [hb, if_false, add_zero, if_pos]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a261958.main := by
  exact ⟨recurrent, series_eq⟩