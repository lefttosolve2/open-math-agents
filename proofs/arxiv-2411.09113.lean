import OMAStatements.S_arxiv_2411_09113
import Mathlib

/-!
Let `M` be the largest of `a 0, ..., a k`, attained at `j0 ≤ k`. The hypothesis at `j0` and the
monotonicity of `b` give `M ^ 2 ≤ b k ^ 2 + c * k * M`, which forces `M ≤ b k + c * k`, and
`a k ≤ M`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_09113.main := by
  intro a b c ha hb hc hmono h k
  obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image (Finset.range (k + 1)) a
    ⟨k, Finset.self_mem_range_succ k⟩
  have hj0k : j0 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj0)
  have hak : a k ≤ a j0 := hmax k (Finset.self_mem_range_succ k)
  have hsum : ∑ j ∈ Finset.range j0, a j ≤ (k : ℝ) * a j0 := by
    calc ∑ j ∈ Finset.range j0, a j ≤ ∑ _j ∈ Finset.range j0, a j0 :=
          Finset.sum_le_sum fun j hj => hmax j (Finset.mem_range.mpr (by
            have hj' := Finset.mem_range.mp hj
            omega))
      _ = (j0 : ℝ) * a j0 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (k : ℝ) * a j0 := mul_le_mul_of_nonneg_right (by exact_mod_cast hj0k) (ha j0)
  have hb' : b j0 ≤ b k := hmono hj0k
  have h1 := h j0
  have h2 : a j0 ^ 2 ≤ b k ^ 2 + c * ((k : ℝ) * a j0) := by
    have e1 : b j0 ^ 2 ≤ b k ^ 2 := pow_le_pow_left₀ (hb j0) hb' 2
    have e2 : c * ∑ j ∈ Finset.range j0, a j ≤ c * ((k : ℝ) * a j0) :=
      mul_le_mul_of_nonneg_left hsum hc
    linarith
  have h3 : a j0 ≤ b k + c * k := by
    by_contra hcon
    have hcon' : b k + c * k < a j0 := not_le.mp hcon
    have hK : 0 ≤ c * (k : ℝ) := mul_nonneg hc (Nat.cast_nonneg k)
    have hM : 0 < a j0 := by linarith [hb k]
    have p1 : 0 < a j0 * (a j0 - c * k - b k) := mul_pos hM (by linarith)
    have p2 : 0 ≤ b k * (a j0 - b k) := mul_nonneg (hb k) (by linarith)
    nlinarith [p1, p2, h2]
  linarith
