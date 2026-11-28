import OMAStatements.S_oeis_a132616

namespace OMA.P132616

open OMA.S_oeis_a132616

private def agrees (n : ℕ) (v w : ℕ → ℕ) : Prop :=
  ∀ i, i ≤ n → v i = w i

private theorem iterate_agrees {n : ℕ} {f : (ℕ → ℕ) → ℕ → ℕ}
    (hf : ∀ v w, agrees n v w → agrees n (f v) (f w))
    (k : ℕ) (v w : ℕ → ℕ) (h : agrees n v w) :
    agrees n (f^[k] v) (f^[k] w) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact hf _ _ ih

private theorem upper (n : ℕ) (v : ℕ → ℕ) {i : ℕ} (hi : i ≤ n) :
    matrix (n+1) v i = matrix n v i := by
  simp [matrix, show i ≠ n+1 by omega]

private theorem bottom (n : ℕ) (v : ℕ → ℕ) :
    matrix (n+1) v (n+1) = v (n+1) + ((matrix n)^[exponent n] v) n := by
  simp [matrix]

private theorem matrix_agrees (n : ℕ) :
    ∀ v w, agrees n v w → agrees n (matrix n v) (matrix n w) := by
  induction n with
  | zero => intro v w h; exact h
  | succ n ih =>
    intro v w h i hi
    have lower : agrees n v w := fun j hj => h j (by omega)
    by_cases he : i = n+1
    · subst i
      rw [bottom, bottom, h (n+1) (by omega),
        iterate_agrees ih (exponent n) v w lower n (by omega)]
    · have hlow : i ≤ n := by omega
      rw [upper n v hlow, upper n w hlow]
      exact ih v w lower i hlow

private theorem leading_block (n k : ℕ) (v : ℕ → ℕ) :
    agrees n ((matrix (n+1))^[k] v) ((matrix n)^[k] v) := by
  induction k with
  | zero => intro i hi; rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    intro i hi
    rw [upper n _ hi]
    exact matrix_agrees n _ _ ih i hi

private theorem bottom_power (n k : ℕ) (v : ℕ → ℕ) :
    ((matrix (n+1))^[k] v) (n+1) =
      v (n+1) + ∑ j ∈ Finset.range k, ((matrix n)^[exponent n + j] v) n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', bottom, ih, Finset.sum_range_succ]
    have h := iterate_agrees (matrix_agrees n) (exponent n) _ _
      (leading_block n k v) n (by omega)
    rw [h, ← Function.iterate_add_apply]
    omega

private def column (n k : ℕ) : ℕ := ((matrix n)^[k] first) n

private theorem column_zero (k : ℕ) : column 0 k = 1 := by
  simp [column, matrix, first]

private theorem column_step (n k : ℕ) :
    column (n+1) k = ∑ j ∈ Finset.range k, column n (exponent n + j) := by
  simpa [column, first] using bottom_power n k first

private theorem sums_equal (r bound : ℕ) :
    nested (r+2) bound = column (r+1) (bound + 2*r) := by
  induction r generalizing bound with
  | zero => simp [nested, column_step, column_zero]
  | succ r ih =>
    change (∑ j ∈ Finset.range (bound + 2*(r+1)), nested (r+2) (j+1)) =
      column ((r+1)+1) (bound + 2*(r+1))
    rw [column_step]
    apply Finset.sum_congr rfl
    intro j hj
    rw [ih]
    congr 1
    unfold exponent
    omega

private theorem value (n : ℕ) : a n = nested n 1 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | r+2 =>
    change column ((r+1)+1) 1 = nested (r+2) 1
    rw [sums_equal, column_step]
    simp [show exponent (r+1) = 1+2*r by unfold exponent; omega]

private theorem controls : [a 0, a 1, a 2, a 3, a 4, a 5, a 6] =
    [1, 1, 1, 6, 80, 1666, 47232] := by
  simp only [value]
  decide

theorem solution : type_of% @OMA.S_oeis_a132616.main := value

end OMA.P132616

theorem OMA.solution : type_of% @OMA.S_oeis_a132616.main := OMA.P132616.solution
