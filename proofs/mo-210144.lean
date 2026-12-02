import OMAStatements.S_mo_210144

theorem OMA.solution : type_of% @OMA.S_mo_210144.main := by
  have hlcm : (Finset.Icc 1 4).lcm id = 12 := rfl
  have hcomp : ((Nat.divisors 12).image (fun d => 1 + d)).filter Nat.Prime =
      ({2, 3, 5, 7, 13} : Finset ℕ) := by decide
  rw [hlcm, ← hcomp]
  ext q
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hqprime, d, hdvd, rfl⟩
    refine ⟨⟨d, ?_, rfl⟩, hqprime⟩
    exact Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩
  · rintro ⟨⟨d, hdmem, hqe⟩, hqprime⟩
    exact ⟨hqprime, d, Nat.dvd_of_mem_divisors hdmem, hqe.symm⟩
