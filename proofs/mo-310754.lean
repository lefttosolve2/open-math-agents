import OMAStatements.S_mo_310754
import Mathlib

namespace OMA.X_mo_310754

lemma tail (α : ℝ) (X : ℕ → ℝ) (hα : 0 < α)
    (hrec : ∀ t, X (t + 2) = Real.sqrt (α * X (t + 1) ^ 2 +
        (X (t + 1) ^ 2 - α * X t ^ 2) * (2 - X (t + 1)) ^ 2 / X (t + 1) ^ 2))
    (k : ℕ) (hk : X (k + 1) = 2) :
    ∀ j : ℕ, X (k + 1 + j) = 2 * Real.sqrt α ^ j ∧
      X (k + 1 + (j + 1)) = 2 * Real.sqrt α ^ (j + 1) := by
  have hs : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have hs0 : 0 ≤ Real.sqrt α := Real.sqrt_nonneg α
  intro j
  induction j with
  | zero =>
    refine ⟨by simpa using hk, ?_⟩
    have := hrec k
    rw [show k + 2 = k + 1 + (0 + 1) by ring, hk] at this
    rw [this]
    have h0 : (2 : ℝ) - 2 = 0 := by norm_num
    rw [h0]
    rw [show α * (2:ℝ) ^ 2 + ((2:ℝ) ^ 2 - α * X k ^ 2) * 0 ^ 2 / (2:ℝ) ^ 2 =
      (2 * Real.sqrt α) ^ 2 by rw [mul_pow, hs]; ring]
    rw [Real.sqrt_sq (by positivity)]
    ring
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    have := hrec (k + 1 + j)
    rw [show k + 1 + j + 2 = k + 1 + (j + 1 + 1) by ring,
      show k + 1 + j + 1 = k + 1 + (j + 1) by ring, ih.1, ih.2] at this
    rw [this]
    have gen1 : ∀ s : ℝ, s ^ 2 = α → (2 * s ^ (j + 1)) ^ 2 - α * (2 * s ^ j) ^ 2 = 0 := by
      intro s h; rw [← h]; ring
    have gen2 : ∀ s : ℝ, s ^ 2 = α → α * (2 * s ^ (j + 1)) ^ 2 = (2 * s ^ (j + 1 + 1)) ^ 2 := by
      intro s h; rw [← h]; ring
    have hz := gen1 _ hs
    rw [hz, zero_mul, zero_div, add_zero]
    rw [gen2 _ hs]
    rw [Real.sqrt_sq (by positivity)]

end OMA.X_mo_310754

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_310754.main := by
  intro α X hα hα1 hX0 hX1 hrec hk
  obtain ⟨k, hk⟩ := hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := by
    rcases k with _ | k
    · rw [hX0] at hk; norm_num at hk
    · exact ⟨k, rfl⟩
  have htail := OMA.X_mo_310754.tail α X hα hrec k hk
  rw [← Filter.tendsto_add_atTop_iff_nat (k + 1)]
  have h1 : (fun j => X (j + (k + 1))) = fun j => 2 * Real.sqrt α ^ j := by
    funext j
    rw [add_comm]
    exact (htail j).1
  rw [h1]
  have hlt : Real.sqrt α < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hα1
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg α) hlt).const_mul 2
  simpa using this
