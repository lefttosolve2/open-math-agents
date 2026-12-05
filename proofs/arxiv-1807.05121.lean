import OMAStatements.S_arxiv_1807_05121
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_05121.main := by
  intro k i hi hk
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = j + m + 3 + 1 := ⟨k - (j + 4), by omega⟩
  have e1 : j + m + 3 + 1 - 2 = j + m + 2 := by omega
  have e2 : j + m + 3 + 1 - 4 = j + m := by omega
  have e3 : j + 1 - 1 = j := by omega
  have a1 := Nat.add_one_mul_choose_eq (j + m + 3) (j + 1)
  have a2 := Nat.add_one_mul_choose_eq (j + m + 2) j
  have b1 := Nat.choose_mul_succ_eq (j + m + 1) j
  have b2 := Nat.choose_mul_succ_eq (j + m) j
  have e4 : j + m + 1 + 1 - j = m + 2 := by omega
  have e5 : j + m + 1 - j = m + 1 := by omega
  rw [e4] at b1
  rw [e5] at b2
  have hj : (0 : ℚ) ≤ j := Nat.cast_nonneg j
  have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  have A1 : ((j : ℚ) + m + 4) * ((j + m + 3).choose (j + 1) : ℚ) =
      ((j + m + 3 + 1).choose (j + 1 + 1) : ℚ) * (j + 2) := by
    have := congrArg (Nat.cast : ℕ → ℚ) a1
    push_cast at this
    linarith
  have A2 : ((j : ℚ) + m + 3) * ((j + m + 2).choose j : ℚ) =
      ((j + m + 3).choose (j + 1) : ℚ) * (j + 1) := by
    have := congrArg (Nat.cast : ℕ → ℚ) a2
    push_cast at this
    linarith
  have B1 : ((j + m + 1).choose j : ℚ) * ((j : ℚ) + m + 2) =
      ((j + m + 2).choose j : ℚ) * (m + 2) := by
    have := congrArg (Nat.cast : ℕ → ℚ) b1
    push_cast at this
    linarith
  have B2 : ((j + m).choose j : ℚ) * ((j : ℚ) + m + 1) =
      ((j + m + 1).choose j : ℚ) * (m + 1) := by
    have := congrArg (Nat.cast : ℕ → ℚ) b2
    push_cast at this
    linarith
  unfold OMA.S_arxiv_1807_05121.betaSchreyer OMA.S_arxiv_1807_05121.rankN OMA.S_arxiv_1807_05121.coeffA
  rw [e1, e2, e3]
  generalize ((j + m + 3 + 1).choose (j + 1 + 1) : ℚ) = X at *
  generalize ((j + m + 3).choose (j + 1) : ℚ) = Y at *
  generalize ((j + m + 2).choose j : ℚ) = Z at *
  generalize ((j + m + 1).choose j : ℚ) = W at *
  generalize ((j + m).choose j : ℚ) = U at *
  push_cast
  have d1 : (j : ℚ) + m + 3 + 1 - 1 = j + m + 3 := by ring
  have d2 : (j : ℚ) + m + 3 + 1 - 2 - (j + 1) = m + 1 := by ring
  have d3 : (j : ℚ) + m + 3 + 1 - (j + 1) - 1 = m + 2 := by ring
  have d4 : (j : ℚ) + m + 3 + 1 - 2 = j + m + 2 := by ring
  have d5 : (j : ℚ) + m + 3 + 1 - 3 = j + m + 1 := by ring
  rw [d1, d2, d3, d4, d5]
  have hW : W = U * ((j : ℚ) + m + 1) / (m + 1) := by
    rw [eq_div_iff (by positivity)]
    linarith
  have hZ : Z = W * ((j : ℚ) + m + 2) / (m + 2) := by
    rw [eq_div_iff (by positivity)]
    linarith
  have hY : Y = ((j : ℚ) + m + 3) * Z / (j + 1) := by
    rw [eq_div_iff (by positivity)]
    linarith
  have hX : X = ((j : ℚ) + m + 4) * Y / (j + 2) := by
    rw [eq_div_iff (by positivity)]
    linarith
  rw [hX, hY, hZ, hW]
  constructor
  · field_simp
    ring
  · field_simp
