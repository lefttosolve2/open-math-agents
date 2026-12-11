import OMAReductions.R_oeis_a333308_R1

/-! Step `H1` of `oeis-a333308`: consecutive sums of two distinct terms of A003622 differ by a
Fibonacci number. With `b n = ⌊n φ²⌋` and `w n = b n - 1`, the sum `w i + w j` lies 2 or 3 below
`b (i + j) = w 1 + w (i + j)`, which is itself such a sum, so every gap is 1, 2 or 3.
Adapted from the merged root proof (credit: @weizj99), keeping only what this step uses. -/

namespace A333308

open OMA.S_oeis_a333308

noncomputable def alpha : ℝ := Real.goldenRatio ^ 2

noncomputable def b (n : ℕ) : ℕ := ⌊(n : ℝ) * alpha⌋₊

theorem alpha_bounds : 2 < alpha ∧ alpha < 3 := by
  unfold alpha
  rw [Real.goldenRatio_sq]
  constructor <;> linarith [Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]

theorem floor_bounds (n : ℕ) :
    (b n : ℝ) ≤ (n : ℝ) * alpha ∧ (n : ℝ) * alpha < (b n : ℝ) + 1 := by
  have ha : 0 ≤ alpha := by linarith [alpha_bounds.1]
  exact ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) ha), Nat.lt_floor_add_one _⟩

theorem b_one : b 1 = 2 := by
  obtain ⟨hl, hu⟩ := alpha_bounds
  unfold b
  apply (Nat.floor_eq_iff' (by decide)).2
  norm_num
  constructor <;> linarith

theorem b_mono : Monotone b := by
  apply Nat.floor_mono.comp
  intro i j hij
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by linarith [alpha_bounds.1])

theorem w_eq (n : ℕ) : w n = b n - 1 := rfl

theorem sum_band (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    w i + w j + 2 ≤ b (i + j) ∧ b (i + j) ≤ w i + w j + 3 := by
  obtain ⟨il, iu⟩ := floor_bounds i
  obtain ⟨jl, ju⟩ := floor_bounds j
  obtain ⟨ql, qu⟩ := floor_bounds (i + j)
  rw [Nat.cast_add] at ql qu
  have lo : (b i : ℝ) + (b j : ℝ) < (b (i + j) : ℝ) + 1 := by nlinarith
  have high : (b (i + j) : ℝ) < (b i : ℝ) + (b j : ℝ) + 2 := by nlinarith
  have lo' : b i + b j < b (i + j) + 1 := by exact_mod_cast lo
  have high' : b (i + j) < b i + b j + 2 := by exact_mod_cast high
  have hi' := b_mono hi
  have hj' := b_mono (show 1 ≤ j by omega)
  rw [w_eq, w_eq, b_one] at *
  omega

theorem floor_mem (r : ℕ) (hr : 2 ≤ r) : b r ∈ S := by
  refine ⟨1, r, le_rfl, hr, ?_⟩
  have h := b_mono (show 1 ≤ r by omega)
  rw [w_eq, w_eq, b_one] at *
  omega

theorem s_gaps : FibGaps S := by
  intro x y hx _ hxy hcon
  obtain ⟨i, j, hi, hij, rfl⟩ := hx
  have hb := sum_band i j hi hij
  have hy : y ≤ b (i + j) := by
    by_contra! h
    exact hcon _ (by omega) h (floor_mem (i + j) (by omega))
  rcases (by omega : y - (w i + w j) = 1 ∨ y - (w i + w j) = 2 ∨ y - (w i + w j) = 3)
    with h | h | h <;> rw [h]
  exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]

end A333308

theorem OMA.solution : OMA.R_oeis_a333308_R1.H1 := A333308.s_gaps
