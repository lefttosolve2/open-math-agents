import OMAStatements.S_arxiv_2002_03417
import Mathlib

/-!
Write `g = k + 2`, `n = m + 2`, `A = C(m, k + 1)`, `B = C(m, k)` and `D = C(m + 1, k + 1)`.
Pascal's rule gives `D = B + A`, so the numerator is `2 D + B`, and the absorption identity
`(m + 1) B = (k + 1) D` gives `B / D = (k + 1) / (m + 1) = (g - 1) / (n - 1)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_03417.main := by
  intro g n hg hgn
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hD : (0 : ℚ) < ((m + 1).choose (k + 1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : k + 1 ≤ m + 1)
  have h1 : ((m + 1).choose (k + 1) : ℚ) = (m.choose k : ℚ) + (m.choose (k + 1) : ℚ) := by
    exact_mod_cast Nat.choose_succ_succ' m k
  have h2 : ((m : ℚ) + 1) * (m.choose k : ℚ) =
      ((m + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m k
  have hm : (0 : ℚ) < (m : ℚ) + 1 := by positivity
  have key : ((k : ℚ) + 1) / ((m : ℚ) + 1) * ((m + 1).choose (k + 1) : ℚ) =
      (m.choose k : ℚ) := by
    rw [div_mul_eq_mul_div, div_eq_iff hm.ne']
    linarith
  have ek : (((k + 2 : ℕ) : ℚ) - 1) = (k : ℚ) + 1 := by
    rw [Nat.cast_add, Nat.cast_ofNat]
    ring
  have em : (((m + 2 : ℕ) : ℚ) - 1) = (m : ℚ) + 1 := by
    rw [Nat.cast_add, Nat.cast_ofNat]
    ring
  show (2 * ((m.choose (k + 1) : ℕ) : ℚ) + 3 * ((m.choose k : ℕ) : ℚ)) /
      (((m + 1).choose (k + 1) : ℕ) : ℚ) =
    2 + (((k + 2 : ℕ) : ℚ) - 1) / (((m + 2 : ℕ) : ℚ) - 1)
  rw [div_eq_iff hD.ne', ek, em, add_mul, key, h1]
  ring
