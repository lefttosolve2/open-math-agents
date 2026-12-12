import OMAReductions.R_mo_80690_R2
import Mathlib

/-!
Reduction of `mo-80690.R2.H2` (primes `p` with `p % 9240 ∈ [2041, 2521, 3361, 5161]` in the
Erdős–Straus conjecture) by unconditionally discharging all `p ≤ 9240` (`2041` and `5161` are
composite, while `4 / 2521 = 1 / 636 + 1 / 69748 + 1 / 131876031` and
`4 / 3361 = 1 / 841 + 1 / 942210 + 1 / 91836266490`), then splitting the remaining primes
`9240 < p` into `[2041, 5161]` (`H1`) and `[2521, 3361]` (`H2`).
-/

namespace OMA.R_mo_80690_R2_H2_R1

/-- Primes `p > 9240` with `p % 9240 ∈ [2041, 5161]` in the Erdős–Straus conjecture. -/
def H1 : Prop :=
  ∀ p : ℕ, 9240 < p → p.Prime → p % 9240 ∈ ([2041, 5161] : List ℕ) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / p = 1 / x + 1 / y + 1 / z

/-- Primes `p > 9240` with `p % 9240 ∈ [2521, 3361]` in the Erdős–Straus conjecture. -/
def H2 : Prop :=
  ∀ p : ℕ, 9240 < p → p.Prime → p % 9240 ∈ ([2521, 3361] : List ℕ) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / p = 1 / x + 1 / y + 1 / z

theorem main : H1 → H2 → OMA.R_mo_80690_R2.H2 := by
  intro h1 h2 p hp hmod
  by_cases hle : p ≤ 9240
  · have hlt : p < 9240 := by
      have hne : p ≠ 9240 := by
        intro hEq
        have h2 : 2 ∣ p := hEq ▸ ⟨4620, rfl⟩
        rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
      omega
    rw [Nat.mod_eq_of_lt hlt] at hmod
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmod
    rcases hmod with rfl | rfl | rfl | rfl
    · have h13 : 13 ∣ 2041 := ⟨157, rfl⟩
      rcases hp.eq_one_or_self_of_dvd 13 h13 with h | h <;> omega
    · exact ⟨636, 69748, 131876031, by omega, by omega, by omega, by norm_num⟩
    · exact ⟨841, 942210, 91836266490, by omega, by omega, by omega, by norm_num⟩
    · have h13 : 13 ∣ 5161 := ⟨397, rfl⟩
      rcases hp.eq_one_or_self_of_dvd 13 h13 with h | h <;> omega
  · have hgt : 9240 < p := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmod
    rcases hmod with h | h | h | h
    · exact h1 p hgt hp (by simp [h])
    · exact h2 p hgt hp (by simp [h])
    · exact h2 p hgt hp (by simp [h])
    · exact h1 p hgt hp (by simp [h])

end OMA.R_mo_80690_R2_H2_R1
