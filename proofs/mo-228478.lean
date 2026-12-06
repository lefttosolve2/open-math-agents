import OMAStatements.S_mo_228478
import Mathlib

/-!
# Proof for MathOverflow 228478

Proves `OMA.S_mo_228478.main` by exhibiting the LLL-reduced basis
`b₁ = (1, 0)`, `b₂ = (1/2, 4/5)` of `ℝ²` and the point `z = (9/20) • b₁ + (9/20) • b₂`:
- `max (nrm b₁) (nrm b₂) = 1`, so `(1/2) * √2 * max = √(1/2)`.
- Both `⌊9/20⌋ = 0` and `round (9/20) = 0`, so both floor and rounding yield `v = 0`.
- `nrm (0 - z) = √(23409 / 40000) > √(1 / 2)`.
-/

namespace OMA.P_mo_228478

open OMA.S_mo_228478

private theorem proof_main :
    ∃ (b₁ b₂ z : ℝ × ℝ) (c₁ c₂ : ℝ), LLLReduced b₁ b₂ ∧ z = c₁ • b₁ + c₂ • b₂ ∧
      1 / 2 * Real.sqrt 2 * max (nrm b₁) (nrm b₂) <
        nrm ((⌊c₁⌋ : ℝ) • b₁ + (⌊c₂⌋ : ℝ) • b₂ - z) ∧
      1 / 2 * Real.sqrt 2 * max (nrm b₁) (nrm b₂) <
        nrm ((round c₁ : ℝ) • b₁ + (round c₂ : ℝ) • b₂ - z) := by
  let b₁ : ℝ × ℝ := (1, 0)
  let b₂ : ℝ × ℝ := (1 / 2, 4 / 5)
  let c : ℝ := 9 / 20
  let z : ℝ × ℝ := c • b₁ + c • b₂
  have hn1 : nrm b₁ = 1 := by norm_num [nrm, dot, b₁]
  have hn2 : nrm b₂ ≤ 1 := by
    dsimp [nrm, dot, b₂]
    rw [Real.sqrt_le_one]
    norm_num
  have hmax : max (nrm b₁) (nrm b₂) = 1 := (max_eq_left (hn2.trans hn1.symm.le)).trans hn1
  have hbound : 1 / 2 * Real.sqrt 2 * max (nrm b₁) (nrm b₂) = Real.sqrt (1 / 2) := by
    rw [hmax, mul_one]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_mul (by norm_num)]
    norm_num
  refine ⟨b₁, b₂, z, c, c, ?_, rfl, ?_, ?_⟩
  · refine ⟨by norm_num [b₁, b₂], ?_, ?_⟩
    · norm_num [dot, b₁, b₂]
    · norm_num [dot, b₁, b₂]
  · have hfl : ⌊c⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by norm_num [c], by norm_num [c]⟩
    have hz : nrm ((⌊c⌋ : ℝ) • b₁ + (⌊c⌋ : ℝ) • b₂ - z) = Real.sqrt (23409 / 40000) := by
      rw [hfl]
      dsimp [nrm, dot, z, b₁, b₂, c]
      norm_num
    rw [hbound, hz]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · have hrnd : round c = 0 := by
      have hab := abs_le.mp (abs_sub_round c)
      dsimp [c] at hab ⊢
      have h1 : (-1 : ℝ) < (round (9 / 20 : ℝ) : ℝ) := by linarith [hab.1]
      have h2 : (round (9 / 20 : ℝ) : ℝ) < 1 := by linarith [hab.2]
      have h1' : (-1 : ℤ) < round (9 / 20 : ℝ) := by exact_mod_cast h1
      have h2' : round (9 / 20 : ℝ) < (1 : ℤ) := by exact_mod_cast h2
      omega
    have hz : nrm ((round c : ℝ) • b₁ + (round c : ℝ) • b₂ - z) = Real.sqrt (23409 / 40000) := by
      rw [hrnd]
      dsimp [nrm, dot, z, b₁, b₂, c]
      norm_num
    rw [hbound, hz]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end OMA.P_mo_228478

/-- Proves `OMA.S_mo_228478.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_228478.main :=
  OMA.P_mo_228478.proof_main
