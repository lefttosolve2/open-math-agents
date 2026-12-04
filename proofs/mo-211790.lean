import OMAStatements.S_mo_211790

theorem OMA.solution : type_of% @OMA.S_mo_211790.main := by
  intro n w m i₀ hm hw₀ hw
  constructor
  · intro x hx hnorm
    have hsquares : ∀ i, x i ^ 2 ≤ x i := by
      intro i
      have hsquare : x i ^ 2 ≤ 1 := by
        rw [← hnorm]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      have hi : x i ≤ 1 := (sq_le_one_iff₀ (hx i)).mp hsquare
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hi (hx i)
    have hsum : 1 ≤ ∑ i, x i := by
      rw [← hnorm]
      exact Finset.sum_le_sum (fun i _ => hsquares i)
    calc
      m = m * 1 := (mul_one m).symm
      _ ≤ m * ∑ i, x i := mul_le_mul_of_nonneg_left hsum hm
      _ = ∑ i, m * x i := Finset.mul_sum _ _ _
      _ ≤ ∑ i, w i * x i :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hw i) (hx i))
  · refine ⟨fun i => if i = i₀ then 1 else 0, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = i₀ <;> simp [hi]
    · simp [ite_pow]
    · simp [mul_ite, hw₀]
