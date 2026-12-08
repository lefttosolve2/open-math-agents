import OMAStatements.S_mo_469165

open OMA.S_mo_469165 in
theorem OMA.solution : type_of% @OMA.S_mo_469165.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n f hf T
    calc (∑ p ∈ T, f p.1 p.2) = ∑ p : Fin n × Fin n, if p ∈ T then f p.1 p.2 else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ i : Fin n, rectangle f {i} (Finset.univ.filter (fun j => (i, j) ∈ T)) := by
          rw [Fintype.sum_prod_type]
          simp [rectangle, Finset.sum_filter]
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => le_of_abs_le (hf.2 {i} _)
      _ = n := by simp
  · let f_int : Fin 4 → Fin 4 → ℤ := fun i j =>
      match i, j with
      | 0, 0 => 1  | 0, 1 => -1 | 0, 2 => -1 | 0, 3 => 1
      | 1, 0 => 1  | 1, 1 => 1  | 1, 2 => 0  | 1, 3 => -2
      | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => 2  | 2, 3 => 0
      | 3, 0 => -1 | 3, 1 => 1  | 3, 2 => -1 | 3, 3 => 1
    have h : ∀ S T : Finset (Fin 4), |∑ i ∈ S, ∑ j ∈ T, f_int i j| ≤ 2 := by decide +kernel
    have e : ∀ S T, rectangle (fun i j => (f_int i j : ℝ) / 2) S T =
        (∑ i ∈ S, ∑ j ∈ T, f_int i j : ℤ) / 2 := fun S T => by
      simp only [rectangle, ← Finset.sum_div, ← Int.cast_sum]
    refine ⟨fun i j => (f_int i j : ℝ) / 2,
      {(0,0), (0,3), (1,0), (1,1), (2,2), (3,1), (3,3)}, ⟨?_, fun S T => ?_⟩, ?_⟩
    · norm_num [e, Fin.sum_univ_four, f_int]
    · have : |((∑ i ∈ S, ∑ j ∈ T, f_int i j : ℤ) : ℝ)| ≤ 2 := by exact_mod_cast h S T
      rw [e, abs_div, abs_two]
      linarith
    · simp [Finset.sum_insert, f_int]
      norm_num
  · intro f hf
    have k := fun S T => le_of_abs_le (hf.2 S T)
    have := hf.1
    have := k {0, 1} {0, 1}
    have := k {0, 2} {0, 2}
    have := k {0, 3} {0, 3}
    have := k {1, 2} {1, 2}
    have := k {1, 3} {1, 3}
    have := k {2, 3} {2, 3}
    simp [rectangle, Fin.sum_univ_four, Finset.sum_pair] at *
    linarith
