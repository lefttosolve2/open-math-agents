import OMAStatements.S_oeis_a253062

/-!
Proof of Barker's recurrence and generating function for A253062.

For n = 3k + 10 + j (j = 0, 1, 2) the definition gives 2 a(n) + 1 = c_j * 3^(k+1) with c_j = 23, 33, 47,
so a(n + 3) = 3 a(n) + 1 for n >= 10. Subtracting this relation at n and n - 1 gives the recurrence for
n >= 14; the cases n = 11, 12, 13 are checked by computation. The generating function follows by comparing
coefficients, the first 11 of them by computation.
-/

namespace OMA.A253062Aux

open OMA.S_oeis_a253062

theorem odd3 (k : ℕ) : 3 ^ (k + 1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))

theorem key0 (k : ℕ) : 2 * a (3 * k + 10) + 1 = 23 * 3 ^ (k + 1) := by
  have hs : (if (3 * k + 10) % 3 = 0 then 3 else (3 * k + 10) % 3) = 1 := by
    split_ifs <;> omega
  rw [a]
  unfold g
  rw [hs, show (3 * k + 10 - 1) / 3 - 2 = k + 1 by omega]
  unfold f
  rw [if_pos rfl]
  have h := odd3 k
  generalize 3 ^ (k + 1) = t at *
  omega

theorem key1 (k : ℕ) : 2 * a (3 * k + 11) + 1 = 33 * 3 ^ (k + 1) := by
  have hs : (if (3 * k + 1 + 10) % 3 = 0 then 3 else (3 * k + 1 + 10) % 3) = 2 := by
    split_ifs <;> omega
  rw [show 3 * k + 11 = 3 * k + 1 + 10 by ring, a]
  unfold g
  rw [hs, show (3 * k + 1 + 10 - 2) / 3 - 2 = k + 1 by omega]
  unfold f
  rw [if_neg (by norm_num : (2 : ℕ) ≠ 1), if_pos rfl]
  have h := odd3 k
  generalize 3 ^ (k + 1) = t at *
  omega

theorem key2 (k : ℕ) : 2 * a (3 * k + 12) + 1 = 47 * 3 ^ (k + 1) := by
  have hs : (if (3 * k + 2 + 10) % 3 = 0 then 3 else (3 * k + 2 + 10) % 3) = 3 := by
    split_ifs <;> omega
  rw [show 3 * k + 12 = 3 * k + 2 + 10 by ring, a]
  unfold g
  rw [hs, show (3 * k + 2 + 10 - 3) / 3 - 2 = k + 1 by omega]
  unfold f
  rw [if_neg (by norm_num : (3 : ℕ) ≠ 1), if_neg (by norm_num : (3 : ℕ) ≠ 2)]
  have h := odd3 k
  generalize 3 ^ (k + 1) = t at *
  omega

theorem t3 (m : ℕ) : a (m + 13) = 3 * a (m + 10) + 1 := by
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 3 ∧ m = 3 * k + j :=
    ⟨m / 3, m % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases j
  · have h1 := key0 (k + 1)
    have h2 := key0 k
    rw [show 3 * (k + 1) + 10 = 3 * k + 0 + 13 by ring, pow_succ] at h1
    rw [show 3 * k + 10 = 3 * k + 0 + 10 by ring] at h2
    generalize 3 ^ (k + 1) = t at *
    omega
  · have h1 := key1 (k + 1)
    have h2 := key1 k
    rw [show 3 * (k + 1) + 11 = 3 * k + 1 + 13 by ring, pow_succ] at h1
    rw [show 3 * k + 11 = 3 * k + 1 + 10 by ring] at h2
    generalize 3 ^ (k + 1) = t at *
    omega
  · have h1 := key2 (k + 1)
    have h2 := key2 k
    rw [show 3 * (k + 1) + 12 = 3 * k + 2 + 13 by ring, pow_succ] at h1
    rw [show 3 * k + 12 = 3 * k + 2 + 10 by ring] at h2
    generalize 3 ^ (k + 1) = t at *
    omega

theorem hrec (n : ℕ) (hn : 11 ≤ n) : (a n : ℤ) = a (n - 1) + 3 * a (n - 3) - 3 * a (n - 4) := by
  rcases (by omega : n = 11 ∨ n = 12 ∨ n = 13 ∨ 14 ≤ n) with h | h | h | h
  · subst h
    decide
  · subst h
    decide
  · subst h
    decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    have h1 := t3 (m + 1)
    have h2 := t3 m
    rw [show m + 1 + 13 = m + 14 by omega, show m + 1 + 10 = m + 11 by omega] at h1
    rw [show m + 14 - 1 = m + 13 by omega, show m + 14 - 3 = m + 11 by omega,
      show m + 14 - 4 = m + 10 by omega, h1, h2]
    push_cast
    ring

end OMA.A253062Aux

open PowerSeries OMA.S_oeis_a253062 OMA.A253062Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a253062.main := by
  refine ⟨hrec, ?_⟩
  ext m
  rw [show ((X - 1) * (3 * X ^ 3 - 1) : ℤ⟦X⟧) = X ^ 4 + X ^ 4 + X ^ 4 - X ^ 3 - X ^ 3 - X ^ 3 - X ^ 1 + 1 by ring,
    show (-X ^ 2 * (X ^ 8 - X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 - X - 1) : ℤ⟦X⟧) =
      X ^ 2 + X ^ 3 + X ^ 4 - X ^ 5 - X ^ 6 + X ^ 7 - X ^ 8 + X ^ 9 - X ^ 10 by ring]
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  by_cases h : m < 11
  · interval_cases m <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 11 := ⟨m - 11, by omega⟩
    have := hrec (k + 11) (by omega)
    rw [show k + 11 - 1 = k + 10 by omega, show k + 11 - 3 = k + 8 by omega,
      show k + 11 - 4 = k + 7 by omega] at this
    simp
    linarith
