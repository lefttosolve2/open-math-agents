import OMAStatements.S_mo_410423

theorem OMA.solution : type_of% @OMA.S_mo_410423.main := by
  intro n A b δ hA hδ
  let B := Matrix.diagonal (fun i => (b i : ℂ))
  let C : Matrix (Fin n) (Fin n) ℂ :=
    fun i j => if |b j - b i| ≤ δ then A i j else 0
  have comm (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
      ‖(M * B - B * M) i j‖ = |b j - b i| * ‖M i j‖ := by
    have h : (M * B - B * M) i j = ((b j : ℂ) - (b i : ℂ)) * M i j := by
      simp only [Matrix.sub_apply, B, Matrix.mul_diagonal, Matrix.diagonal_mul]
      ring
    rw [h, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨C, Matrix.IsHermitian.ext ?_, ?_, ?_⟩
  · intro i j
    change star (if |b i - b j| ≤ δ then A j i else 0) =
      if |b j - b i| ≤ δ then A i j else 0
    rw [abs_sub_comm (b i) (b j)]
    split <;> simp [hA.apply]
  · simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    rw [comm, mul_pow]
    by_cases h : |b j - b i| ≤ δ
    · change |b j - b i| ^ 2 * ‖if |b j - b i| ≤ δ then A i j else 0‖ ^ 2 ≤ _
      rw [if_pos h]
      gcongr
    · change |b j - b i| ^ 2 * ‖if |b j - b i| ≤ δ then A i j else 0‖ ^ 2 ≤ _
      simp [h]
      positivity
  · simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    rw [comm, mul_pow]
    change δ ^ 2 * ‖A i j - (if |b j - b i| ≤ δ then A i j else 0)‖ ^ 2 ≤ _
    by_cases h : |b j - b i| ≤ δ
    · simp [h]
      positivity
    · simp only [if_neg h, sub_zero]
      gcongr
      exact le_of_lt (lt_of_not_ge h)
