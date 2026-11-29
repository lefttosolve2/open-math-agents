import OMAStatements.S_mo_242802

/-!
# The spectral norm of the truncated exponential of a dissipative matrix

Source: https://mathoverflow.net/questions/242802

We prove that for `n ∈ {1, 2}`, there is no constant `c > 0` such that the truncated exponential
`p_n(t) = ∑_{j ≤ n} (tʲ / j!) Aʲ` satisfies `‖p_n(t)‖₂ ≤ 1` for all dissipative real matrices
`A` (`A + Aᵀ ≤ 0`) and all `t ≥ 0` with `t ‖A‖₂ ≤ c`.

## Proof Overview

We specialize to the `2 × 2` skew-symmetric rotation matrix `A = ![![0, -1], ![1, 0]]`, time
`t = c`, and unit vector `v = ![1, 0]`. Since `A + Aᵀ = 0` and `‖A w‖₂ = ‖w‖₂` for all `w`,
all hypotheses hold. Meanwhile `A v = ![0, 1]` and `A² v = ![-1, 0]`, so
`‖p₁(c) v‖₂² = 1 + c² > 1` and `‖p₂(c) v‖₂² = (1 - c² / 2)² + c² = 1 + c⁴ / 4 > 1`,
contradicting `‖p_n(c) v‖₂² ≤ 1` for `c > 0`.
-/

open Matrix OMA.S_mo_242802

theorem OMA.solution : type_of% @OMA.S_mo_242802.main := by
  intro n hn ⟨c, hc, h⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![0, -1], ![1, 0]]
  have hA_skew : A + Aᵀ = 0 := by
    ext i j
    rw [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp [A]
  have hA : ∀ w : Fin 2 → ℝ, w ⬝ᵥ ((A + Aᵀ) *ᵥ w) ≤ 0 := by
    intro w
    simp [hA_skew]
  have hbound : ∀ w : Fin 2 → ℝ, c ^ 2 * ((A *ᵥ w) ⬝ᵥ (A *ᵥ w)) ≤ c ^ 2 * (w ⬝ᵥ w) := by
    intro w
    have hw : (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ w := by
      simp [A, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hw]
  have hAv : A *ᵥ ![1, 0] = ![0, 1] := by
    ext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hspec := h 2 A hA c hc.le hbound ![1, 0]
  rcases Finset.mem_insert.mp hn with rfl | hn
  · simp only [truncExp, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, Nat.factorial, Nat.cast_one, div_one, one_smul, add_mulVec, one_mulVec,
      smul_mulVec, hAv] at hspec
    simp [dotProduct, Fin.sum_univ_two] at hspec
    nlinarith
  · rw [Finset.mem_singleton.mp hn] at hspec
    have hA2v : A ^ 2 *ᵥ ![1, 0] = ![-1, 0] := by
      rw [pow_two, ← mulVec_mulVec, hAv]
      ext i
      fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
    simp only [truncExp, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, Nat.factorial, Nat.cast_one, div_one, one_smul, add_mulVec, one_mulVec,
      smul_mulVec, hAv, hA2v] at hspec
    simp [dotProduct, Fin.sum_univ_two] at hspec
    nlinarith [sq_pos_of_pos hc]
