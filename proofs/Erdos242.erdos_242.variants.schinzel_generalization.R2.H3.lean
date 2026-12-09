import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R2

/-!
# Small numerators of Schinzel's generalization (H3)

For `a = 1, 2, 3` and every `n ≥ 2`, `a / n` is a sum of three distinct unit fractions.
* `1/n = 1/(2n) + 1/(3n) + 1/(6n)`.
* `2/n = 1/n + 1/(n+1) + 1/(n(n+1))`, distinct because `n ≥ 2`.
* `3/n`: for `n = 2m` use `3/(2m) = 1/m + 1/(3m) + 1/(6m)`; for `n = 3k` use
  `1/k = 1/(2k) + 1/(3k) + 1/(6k)`; for `n = 3k + 2`, with `M = (k+1)(3k+2)`,
  `3/n = 1/(k+1) + 1/(M+1) + 1/(M(M+1))`; the remaining odd `n` with `n % 3 = 1` are
  `n = 6j + 1` with `j ≥ 1`, and with `y = 6j^2 + 4j + 1`,
  `3/n = 1/(2j+1) + 1/y + 1/((2j+1)(6j+1)y)`.
-/

namespace OMA.Erdos242Small

theorem case_one (a n : ℕ) (ha : a = 1) (hn : 2 ≤ n) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (a / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  subst ha
  refine ⟨2 * n, 3 * n, 6 * n, by omega, by omega, by omega, ?_⟩
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  push_cast
  field_simp
  ring

theorem case_two (a n : ℕ) (ha : a = 2) (hn : 2 ≤ n) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (a / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  subst ha
  have hyz : n + 1 < n * (n + 1) := by nlinarith
  refine ⟨n, n + 1, n * (n + 1), by omega, by omega, hyz, ?_⟩
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem case_three (a n : ℕ) (ha : a = 3) (hn : 2 ≤ n) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (a / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  subst ha
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
  · subst hm
    refine ⟨m, 3 * m, 6 * m, by omega, by omega, by omega, ?_⟩
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hmm : (m : ℚ) + m ≠ 0 := by exact_mod_cast (show m + m ≠ 0 by omega)
    push_cast
    field_simp
    ring
  · have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases h3 with h | h | h
    · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
      subst hk
      refine ⟨2 * k, 3 * k, 6 * k, by omega, by omega, by omega, ?_⟩
      have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      push_cast
      field_simp
      ring
    · obtain ⟨t, ht⟩ := hodd
      obtain ⟨j, hj⟩ : ∃ j, n = 6 * j + 1 := ⟨n / 6, by omega⟩
      subst hj
      have hj1 : 1 ≤ j := by omega
      have hy : 0 < 6 * j ^ 2 + 4 * j + 1 := by positivity
      have hxy : 2 * j + 1 < 6 * j ^ 2 + 4 * j + 1 := by nlinarith
      have hf : 2 ≤ (2 * j + 1) * (6 * j + 1) := by nlinarith
      have hyz : 6 * j ^ 2 + 4 * j + 1 < (2 * j + 1) * (6 * j + 1) * (6 * j ^ 2 + 4 * j + 1) := by
        generalize (2 * j + 1) * (6 * j + 1) = F at hf ⊢
        generalize 6 * j ^ 2 + 4 * j + 1 = Y at hy ⊢
        nlinarith
      refine ⟨2 * j + 1, 6 * j ^ 2 + 4 * j + 1,
        (2 * j + 1) * (6 * j + 1) * (6 * j ^ 2 + 4 * j + 1), by omega, hxy, hyz, ?_⟩
      have h1 : (2 * (j : ℚ) + 1) ≠ 0 := by positivity
      have h2 : (6 * (j : ℚ) + 1) ≠ 0 := by positivity
      have h4 : (6 * (j : ℚ) ^ 2 + 4 * j + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
      subst hk
      have hM : 2 ≤ (k + 1) * (3 * k + 2) := by nlinarith
      have hxy : k + 1 < (k + 1) * (3 * k + 2) + 1 := by nlinarith
      have hyz : (k + 1) * (3 * k + 2) + 1 <
          (k + 1) * (3 * k + 2) * ((k + 1) * (3 * k + 2) + 1) := by
        generalize (k + 1) * (3 * k + 2) = M at hM ⊢
        nlinarith
      refine ⟨k + 1, (k + 1) * (3 * k + 2) + 1,
        (k + 1) * (3 * k + 2) * ((k + 1) * (3 * k + 2) + 1), by omega, hxy, hyz, ?_⟩
      have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      have h2 : (3 * (k : ℚ) + 2) ≠ 0 := by positivity
      have h4 : ((k : ℚ) + 1) * (3 * k + 2) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring

end OMA.Erdos242Small

open OMA.Erdos242Small in
theorem OMA.solution :
    OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2.H3 := by
  intro a ha1 ha3 n hn
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 by omega) with h | h | h
  · exact case_one a n h hn
  · exact case_two a n h hn
  · exact case_three a n h hn
