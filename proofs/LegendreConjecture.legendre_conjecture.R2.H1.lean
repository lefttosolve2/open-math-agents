import OMAReductions.R_LegendreConjecture_legendre_conjecture_R2

-- Proof of LegendreConjecture.legendre_conjecture.R2.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `LegendreConjecture.legendre_conjecture.R2.H1`

Proves:
1. Explicit prime witnesses verify Legendre's conjecture for every `1 ≤ n ≤ 20`:
   `2, 5, 11, 17, 29, 37, 53, 67, 83, 101, 127, 149, 173, 197, 227, 257, 293, 331, 367, 401`.
2. For all `n ≥ 2`, `(n + 1)² - 1 = n * (n + 2)` is composite (`¬ Nat.Prime ((n + 1) ^ 2 - 1)`).
-/

namespace OMA.P_LegendreConjecture_legendre_conjecture_R2_H1

lemma small_cases (n : ℕ) (hn1 : 1 ≤ n) (hn20 : n ≤ 20) :
    ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p := by
  interval_cases n
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by norm_num⟩
  · exact ⟨53, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by norm_num⟩
  · exact ⟨83, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num⟩
  · exact ⟨173, by norm_num, by norm_num⟩
  · exact ⟨197, by norm_num, by norm_num⟩
  · exact ⟨227, by norm_num, by norm_num⟩
  · exact ⟨257, by norm_num, by norm_num⟩
  · exact ⟨293, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num⟩
  · exact ⟨367, by norm_num, by norm_num⟩
  · exact ⟨401, by norm_num, by norm_num⟩

lemma upper_endpoint_not_prime (n : ℕ) (hn : 2 ≤ n) : ¬ Nat.Prime ((n + 1) ^ 2 - 1) := by
  have hfac : (n + 1) ^ 2 - 1 = n * (n + 2) := by
    have : (n + 1) ^ 2 = n * (n + 2) + 1 := by ring
    omega
  rw [hfac]
  exact Nat.not_prime_mul (by omega) (by omega)

end OMA.P_LegendreConjecture_legendre_conjecture_R2_H1

theorem OMA.solution : OMA.R_LegendreConjecture_legendre_conjecture_R2.H1 :=
  ⟨OMA.P_LegendreConjecture_legendre_conjecture_R2_H1.small_cases,
   OMA.P_LegendreConjecture_legendre_conjecture_R2_H1.upper_endpoint_not_prime⟩
