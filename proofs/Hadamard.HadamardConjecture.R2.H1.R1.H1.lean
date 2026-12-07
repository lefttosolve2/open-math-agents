import OMAReductions.R_Hadamard_HadamardConjecture_R2_H1_R1

-- Step Hadamard.HadamardConjecture.R2.H1.R1.H1: hypothesis H1 of reduction Hadamard.HadamardConjecture.R2.H1.R1
-- Credit: @yidakra

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R2_H1_R1.H1 := by
  rintro n hn ⟨M, h1, h2⟩
  have s : ∀ {x : ℝ}, x ∈ ({1, -1} : Finset ℝ) → x * x = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl | rfl) <;> norm_num
  have p : ∀ {x y : ℝ}, x ∈ ({1, -1} : Finset ℝ) → y ∈ ({1, -1} : Finset ℝ) →
      x * y ∈ ({1, -1} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x y (rfl | rfl) (rfl | rfl) <;> norm_num
  let a : Fin n := ⟨0, hn⟩
  refine ⟨Matrix.of fun i j => M i a * M i j * (M a a * M a j), ⟨fun i j =>
    p (p (h1 _ _) (h1 _ _)) (p (h1 _ _) (h1 _ _)), ?_⟩, fun i j hi => ?_, fun i j hj => ?_⟩
  · ext j k
    have e : ∀ i, M i a * M i j * (M a a * M a j) * (M i a * M i k * (M a a * M a k)) =
        M a j * M a k * (M i j * M i k) := fun i => by
      linear_combination (M a a * M a a * (M a j * M a k * (M i j * M i k))) * s (h1 i a) +
        (M a j * M a k * (M i j * M i k)) * s (h1 a a)
    have := congrFun (congrFun h2 j) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, e,
      ← Finset.mul_sum] at this ⊢
    rw [this, Matrix.natCast_apply]
    split_ifs with h
    · rw [h, s (h1 a k), one_mul]
    · ring
  · obtain rfl : i = a := Fin.ext hi
    exact s (p (h1 _ _) (h1 _ _))
  · obtain rfl : j = a := Fin.ext hj
    rw [Matrix.of_apply, s (h1 i a), s (h1 a a), one_mul]
