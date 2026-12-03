import OMAReductions.R_oeis_a389852_R1_H2_R1

/-!
Reduction oeis-a389852.R1.H2.R1.H2.R1 of step oeis-a389852.R1.H2.R1.H2
(odd cube-free n > 1000 with 3 ∤ n).

1. Eight new linear families derived from (3,4,5,6) and (1,6,8,9) eliminate
   n % 414 = 199, n % 684 = 19, n % 684 = 665, n % 846 = 127, n % 900 = 775,
   n % 1026 = 361, n % 1026 = 665, and n % 1314 = 343 for all n > 1000:
   - n = 414 * t + 1027:  d = 6 * t + 17, x = 3 * t + 3,  y = 4 * t + 10, z = 5 * t + 17
   - n = 684 * t + 1387:  d = 6 * t + 14, x = 3 * t + 9,  y = 4 * t + 3,  z = 5 * t + 15
   - n = 684 * t + 1349:  d = 6 * t + 10, x = 3 * t + 3,  y = 4 * t + 13, z = 5 * t + 5
   - n = 846 * t + 1819:  d = 6 * t + 9,  x = 3 * t + 13, y = 4 * t + 2,  z = 5 * t + 7
   - n = 900 * t + 1675:  d = 6 * t + 12, x = 3 * t + 1,  y = 4 * t + 3,  z = 5 * t + 15
   - n = 1026 * t + 1387: d = 9 * t + 14, x = 1 * t + 2,  y = 6 * t + 3,  z = 8 * t + 16
   - n = 1026 * t + 1691: d = 9 * t + 13, x = 1 * t + 1,  y = 6 * t + 15, z = 8 * t + 8
   - n = 1314 * t + 1657: d = 9 * t + 9,  x = 1 * t + 5,  y = 6 * t + 13, z = 8 * t + 4

2. The remaining odd classes with 3 ∤ n are partitioned mod 6 into
   H1 (n % 6 = 1) and H2 (n % 6 = 5), dropping the vacuous even exclusions
   n % 90 ≠ 26 and n % 90 ≠ 64.
-/

namespace OMA.R_oeis_a389852_R1_H2_R1_H2_R1

private lemma split_mod6_odd {n : ℕ} (h3 : n % 3 ≠ 0) (h2 : n % 2 = 1) :
    n % 6 = 1 ∨ n % 6 = 5 := by
  omega

/-- Remaining odd cube-free n > 1000 with n % 6 = 1. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 6 = 1 →
    n % 18 ≠ 7 → n % 36 ≠ 1 → n % 216 ≠ 91 → n % 414 ≠ 1 → n % 414 ≠ 199 →
    n % 684 ≠ 19 → n % 702 ≠ 91 → n % 846 ≠ 127 → n % 882 ≠ 217 →
    n % 900 ≠ 775 → n % 1026 ≠ 361 → n % 1314 ≠ 343 → n % 2034 ≠ 793 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m]) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

/-- Remaining odd cube-free n > 1000 with n % 6 = 5. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 6 = 5 →
    n % 18 ≠ 11 → n % 36 ≠ 35 → n % 216 ≠ 125 → n % 414 ≠ 215 → n % 414 ≠ 413 →
    n % 630 ≠ 539 → n % 684 ≠ 665 → n % 882 ≠ 665 → n % 1026 ≠ 665 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m]) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a389852_R1_H2_R1.H2 := by
  intro h1 h2 n hn hcf h3 hpar h18_7 h18_11 h36_1 h36_35 h90_26 h90_64
    h216_91 h216_125 h414_1 h414_413 h414_215 h630_539 h882_217 h882_665
    h702_91 h2034_793 hloc
  by_cases c414 : n % 414 = 199
  · obtain ⟨t, rfl⟩ : ∃ t, n = 414 * t + 1027 := ⟨(n - 1027) / 414, by omega⟩
    exact ⟨6 * t + 17, 3 * t + 3, 4 * t + 10, 5 * t + 17,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c684a : n % 684 = 19
  · obtain ⟨t, rfl⟩ : ∃ t, n = 684 * t + 1387 := ⟨(n - 1387) / 684, by omega⟩
    exact ⟨6 * t + 14, 3 * t + 9, 4 * t + 3, 5 * t + 15,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c684b : n % 684 = 665
  · obtain ⟨t, rfl⟩ : ∃ t, n = 684 * t + 1349 := ⟨(n - 1349) / 684, by omega⟩
    exact ⟨6 * t + 10, 3 * t + 3, 4 * t + 13, 5 * t + 5,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c846 : n % 846 = 127
  · obtain ⟨t, rfl⟩ : ∃ t, n = 846 * t + 1819 := ⟨(n - 1819) / 846, by omega⟩
    exact ⟨6 * t + 9, 3 * t + 13, 4 * t + 2, 5 * t + 7,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c900 : n % 900 = 775
  · obtain ⟨t, rfl⟩ : ∃ t, n = 900 * t + 1675 := ⟨(n - 1675) / 900, by omega⟩
    exact ⟨6 * t + 12, 3 * t + 1, 4 * t + 3, 5 * t + 15,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c1026a : n % 1026 = 361
  · obtain ⟨t, rfl⟩ : ∃ t, n = 1026 * t + 1387 := ⟨(n - 1387) / 1026, by omega⟩
    exact ⟨9 * t + 14, 1 * t + 2, 6 * t + 3, 8 * t + 16,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c1026b : n % 1026 = 665
  · obtain ⟨t, rfl⟩ : ∃ t, n = 1026 * t + 1691 := ⟨(n - 1691) / 1026, by omega⟩
    exact ⟨9 * t + 13, 1 * t + 1, 6 * t + 15, 8 * t + 8,
      by omega, by omega, by omega, by omega, by ring⟩
  by_cases c1314 : n % 1314 = 343
  · obtain ⟨t, rfl⟩ : ∃ t, n = 1314 * t + 1657 := ⟨(n - 1657) / 1314, by omega⟩
    exact ⟨9 * t + 9, 1 * t + 5, 6 * t + 13, 8 * t + 4,
      by omega, by omega, by omega, by omega, by ring⟩
  rcases split_mod6_odd h3 hpar with hm6 | hm6
  · exact h1 n hn hcf hm6 h18_7 h36_1 h216_91 h414_1 c414 c684a h702_91 c846
      h882_217 c900 c1026a c1314 h2034_793 hloc
  · exact h2 n hn hcf hm6 h18_11 h36_35 h216_125 h414_215 h414_413 h630_539 c684b
      h882_665 c1026b hloc

end OMA.R_oeis_a389852_R1_H2_R1_H2_R1
