import OMAStatements.S_mo_267261

theorem OMA.solution : type_of% @OMA.S_mo_267261.main := by
  intro t ht
  have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_nn : 0 ≤ Real.exp (-t) := (Real.exp_pos (-t)).le
  have h1m : 1 - Real.exp (-t) ≠ 0 := by linarith
  have hhalf : Real.exp (t / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hden2 : Real.exp (t / 2) - Real.exp (-(t / 2)) ≠ 0 := by
    intro h
    have heq : Real.exp (t / 2) = Real.exp (-(t / 2)) := sub_eq_zero.mp h
    have hinj := Real.exp_injective heq
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hsum : HasSum (fun n : ℕ => (Real.exp (-t)) ^ n) (1 - Real.exp (-t))⁻¹ :=
      hasSum_geometric_of_lt_one hexp_nn hexp_lt
    refine hsum.congr_fun (fun n => ?_) |> fun h => by
      simpa only [one_div] using h
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  · have hmul : Real.exp (-(t / 2)) = Real.exp (-t) * Real.exp (t / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hmul2 : Real.exp (t / 2) * (1 - Real.exp (-t)) =
        Real.exp (t / 2) - Real.exp (-(t / 2)) := by
      rw [mul_sub, mul_one, mul_comm (Real.exp (t / 2)), ← hmul]
    field_simp
    linarith
  · rw [Real.sinh_eq]
    have hmul : Real.exp (-(t / 2)) = Real.exp (-t) * Real.exp (t / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hmul2 : Real.exp (t / 2) * (1 - Real.exp (-t)) =
        Real.exp (t / 2) - Real.exp (-(t / 2)) := by
      rw [mul_sub, mul_one, mul_comm (Real.exp (t / 2)), ← hmul]
    have h2s : 2 * ((Real.exp (t / 2) - Real.exp (-(t / 2))) / 2) =
        Real.exp (t / 2) - Real.exp (-(t / 2)) := by ring
    rw [h2s]
    field_simp
    linarith
