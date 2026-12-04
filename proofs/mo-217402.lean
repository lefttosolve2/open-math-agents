import OMAStatements.S_mo_217402

theorem OMA.solution : type_of% @OMA.S_mo_217402.main := by
  intro R _ q n m f hq hn heq
  have h : IsCoprime (q * n) f := hq.mul_left hn
  have hd : f ∣ q * n := ⟨m, by rw [heq]; ring⟩
  exact h.symm.isUnit_of_dvd hd