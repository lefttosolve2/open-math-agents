import OMAStatements.S_mo_321862

theorem OMA.solution : type_of% @OMA.S_mo_321862.main := by
  constructor
  · intro n hn
    obtain ⟨hn1, hn40⟩ := Finset.mem_Icc.mp hn
    interval_cases n <;> norm_num
  · have hmono : StrictMonoOn (fun n : ℕ => n ^ 2 - n + 41) (Set.Icc 1 40) := by
      intro m hm n hn hmn
      have hm1 := hm.1
      have hn1 := hn.1
      have hsub (t : ℕ) (ht : 1 ≤ t) : t ^ 2 - t = t * (t - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, pow_two]
      dsimp only
      rw [hsub m hm1, hsub n hn1]
      have hle : m * (m - 1) ≤ m * (n - 1) :=
        Nat.mul_le_mul_left m (by omega)
      have hlt : m * (n - 1) < n * (n - 1) :=
        Nat.mul_lt_mul_of_pos_right hmn (by omega)
      omega
    exact hmono.injOn
