import OMAReductions.R_Green86_green_86_R1_H2_R1

/-!
# Integer moments ⟹ arbitrary real exponent `c ≤ 1/2` (Green 86, step `R1.H2.R1.H1`)

The step: if for every `k ≥ 2` some threshold `n₀` gives `numInInterval A θ t ^ k ≤ |A|` for all `t`
and all `|A| ≥ n₀`, then for every `0 < c ≤ 1/2` there is a threshold with
`numInInterval A θ t ≤ |A| ^ c`.

Proof: given `c`, take `k ≥ 2` with `1/k ≤ c`.  The integer hypothesis at that `k` gives `n₀`; take
`max n₀ 1` so that `|A| ≥ 1`.  For the witness `θ` and each `t`,
`(numInInterval)^k ≤ |A|` gives `numInInterval = ((numInInterval)^k)^(1/k) ≤ |A|^(1/k) ≤ |A|^c`,
the last step because `|A| ≥ 1` and `1/k ≤ c`.
-/

namespace OMA.BGreen86Bridge

open Filter Green86

/-- Integer moments give every real exponent up to `1/2`. -/
theorem bridge
    (h : ∀ k : ℕ, 2 ≤ k → ∃ n₀ : ℕ, ∀ A : Finset ℤ, n₀ ≤ A.card →
      ∃ θ : ℝ, ∀ t : ℝ, numInInterval A θ t ^ k ≤ A.card) :
    ∀ c : ℝ, 0 < c → c ≤ 1 / 2 → ∃ n₀ : ℕ, ∀ A : Finset ℤ, n₀ ≤ A.card →
      ∃ θ : ℝ, ∀ t : ℝ, (numInInterval A θ t : ℝ) ≤ (A.card : ℝ) ^ c := by
  intro c hc hc2
  -- an integer moment `k ≥ 2` with `1/k ≤ c`
  obtain ⟨k, hk2, hk⟩ : ∃ k : ℕ, 2 ≤ k ∧ (1 : ℝ) / (k : ℝ) ≤ c := by
    have hcpos : (0 : ℝ) < c := hc
    refine ⟨max 2 ⌈1 / c⌉₊, le_max_left _ _, ?_⟩
    have hkpos : (0 : ℝ) < ((max 2 ⌈1 / c⌉₊ : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hkpos]
    have h1 : 1 / c ≤ ((⌈1 / c⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈1 / c⌉₊ : ℕ) : ℝ) ≤ ((max 2 ⌈1 / c⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast le_max_right 2 ⌈1 / c⌉₊
    have h3 : 1 / c * c ≤ ((max 2 ⌈1 / c⌉₊ : ℕ) : ℝ) * c :=
      mul_le_mul_of_nonneg_right (le_trans h1 h2) hcpos.le
    have h4 : (1 : ℝ) / c * c = 1 := by field_simp
    linarith [h3, h4]
  obtain ⟨n₀, hn₀⟩ := h k hk2
  refine ⟨max n₀ 1, ?_⟩
  intro A hA
  have hAn : n₀ ≤ A.card := le_trans (le_max_left _ _) hA
  have hA1 : 1 ≤ A.card := le_trans (le_max_right _ _) hA
  obtain ⟨θ, hθ⟩ := hn₀ A hAn
  refine ⟨θ, ?_⟩
  intro t
  have hpos : (0 : ℝ) ≤ (numInInterval A θ t : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA1
  have hN0 : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  -- cast the integer inequality
  have hcast : ((numInInterval A θ t : ℝ)) ^ k ≤ (A.card : ℝ) := by
    have := hθ t
    exact_mod_cast this
  -- `m = (m^k)^(1/k) ≤ |A|^(1/k) ≤ |A|^c`
  have hm : (numInInterval A θ t : ℝ) = (((numInInterval A θ t : ℝ)) ^ k) ^ ((1 : ℝ) / (k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
    have hk0 : ((k : ℕ) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (k : ℝ) := by positivity
      exact ne_of_gt this
    rw [mul_one_div, div_self hk0, Real.rpow_one]
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hroot : (((numInInterval A θ t : ℝ)) ^ k) ^ ((1 : ℝ) / (k : ℝ)) ≤
      (A.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hcast (by positivity)
  have hmono : (A.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (A.card : ℝ) ^ c :=
    Real.rpow_le_rpow_of_exponent_le hN1 hk
  calc (numInInterval A θ t : ℝ)
      = (((numInInterval A θ t : ℝ)) ^ k) ^ ((1 : ℝ) / (k : ℝ)) := hm
    _ ≤ (A.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := hroot
    _ ≤ (A.card : ℝ) ^ c := hmono

end OMA.BGreen86Bridge

/- The step itself. -/
open OMA.BGreen86Bridge in
theorem OMA.solution : OMA.R_Green86_green_86_R1_H2_R1.H1 := bridge
