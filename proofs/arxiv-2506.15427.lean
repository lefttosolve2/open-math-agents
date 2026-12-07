import OMAStatements.S_arxiv_2506_15427

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_15427.main := by
  intro n f a
  ext d
  unfold OMA.S_arxiv_2506_15427.period
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, add_comm f, add_pow]
  have key : ∀ m ∈ Finset.range (d + 1),
      (algebraMap ℂ (AddMonoidAlgebra ℂ (Fin n → ℤ)) a ^ m * f ^ (d - m) * (d.choose m : AddMonoidAlgebra ℂ (Fin n → ℤ)))
        = (a ^ m * (d.choose m : ℂ)) • f ^ (d - m) := by
    intro m _
    rw [← map_pow, ← map_natCast (algebraMap ℂ (AddMonoidAlgebra ℂ (Fin n → ℤ))) (d.choose m),
      mul_right_comm, ← map_mul, Algebra.smul_def]
  rw [Finset.sum_congr rfl key]
  have h2 : (∑ m ∈ Finset.range (d + 1), (a ^ m * (d.choose m : ℂ)) • f ^ (d - m)).coeff 0
      = ∑ m ∈ Finset.range (d + 1), (a ^ m * (d.choose m : ℂ)) * (f ^ (d - m)).coeff 0 := by
    simp
  rw [h2, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m hm
  have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  simp only [PowerSeries.coeff_mk]
  rw [Nat.cast_choose ℂ hmd]
  have h1 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : ((d - m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
