import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1_H2_R1

/-!
Proof of `PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H4.R1.H2.R1.H1`.

Exact Euclidean division by `4` splits even `n > 200` into `n = 4 * (n / 4) + 2` (with `50 ≤ n / 4`)
or `n = 4 * (n / 4)` (with `51 ≤ n / 4`). Since `192 = 4 * 48`, `(4 * m) % 192 = 4 * (m % 48)`,
translating `n % 192 ∉ {72, 144, 168}` into `m % 48 ∉ {18, 36, 42}`. Moreover, `8 ∣ 72, 144, 168`
excludes both `4 * m + 2` and `4 * m` for odd `m` from hitting `{72, 144, 168} (mod 192)`.
-/

namespace OMA.P_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1_H2_R1_H1

private lemma part_even :
    ∀ n : ℕ, n > 200 → n % 2 = 0 →
      n % 192 ≠ 72 → n % 192 ≠ 144 → n % 192 ≠ 168 →
      (∃ m : ℕ, 50 ≤ m ∧ n = 4 * m + 2) ∨
      (∃ m : ℕ, 51 ≤ m ∧ n = 4 * m ∧ m % 48 ≠ 18 ∧ m % 48 ≠ 36 ∧ m % 48 ≠ 42) := by
  intro n hn heven h72 h144 h168
  by_cases h4 : n % 4 = 2
  · left
    exact ⟨n / 4, by omega, by omega⟩
  · right
    refine ⟨n / 4, by omega, by omega, ?_, ?_, ?_⟩ <;> omega

end OMA.P_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1_H2_R1.H1 := by
  refine ⟨OMA.P_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1_H2_R1_H1.part_even,
    ?_, ?_⟩
  · intro m; omega
  · intro m hm; omega
