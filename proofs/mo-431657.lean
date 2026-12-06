import OMAStatements.S_mo_431657

 theorem OMA.solution : type_of% @OMA.S_mo_431657.main := by
  intro n a b ha x y
  let t : ℝ := (∑ j, a j * b j) / (∑ j, (a j)^2)
  have hA : (∑ j, (a j)^2) ≠ 0 := ne_of_gt ha
  have hzero : (∑ i, a i * (b i - a i * t)) = 0 := by
    simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change (∑ i, a i * b i) - (∑ i, a i * a i) * t = 0
    dsimp [t]
    simp only [← pow_two]
    field_simp
    ring
  have heq : (∑ i, (b i - a i * (x*y))^2) =
      (∑ i, (b i - a i * t)^2) + (∑ i, (a i)^2) * (x*y-t)^2 := by
    have hp : ∀ i, (b i - a i * (x*y))^2 =
      (b i - a i * t)^2 + (a i)^2*(x*y-t)^2 - 2*(x*y-t)*(a i*(b i-a i*t)) := by
      intro i
      ring
    simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hzero]
    ring
  change (∑ i, (b i - a i * t)^2) ≤ _
  rw [heq]
  have hp : 0 ≤ (∑ i, (a i)^2) * (x*y-t)^2 := mul_nonneg (le_of_lt ha) (sq_nonneg _)
  linarith