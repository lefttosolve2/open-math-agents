import OMAStatements.S_mo_79322

open Finset OMA.S_mo_79322

theorem OMA.solution : type_of% @OMA.S_mo_79322.main := by
  intro n m hn
  have hmem (d : ℕ) : d ∈ pairedDivisors n ↔ d ∣ n := by
    unfold pairedDivisors
    simp only [mem_union, mem_filter, mem_Icc, mem_image]
    constructor
    · rintro (⟨_, hd⟩ | ⟨q, ⟨_, hq⟩, rfl⟩)
      · exact hd
      · exact Nat.div_dvd_of_dvd hq
    · intro hd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
      by_cases hsmall : d ≤ n.sqrt
      · exact Or.inl ⟨⟨hdpos, hsmall⟩, hd⟩
      · let q := n / d
        have hprod : q * d = n := Nat.div_mul_cancel hd
        have hqpos : 0 < q := by
          apply Nat.pos_of_ne_zero
          intro h
          simp [h] at hprod
          omega
        have hqsmall : q ≤ n.sqrt := by
          by_contra! h
          have hle : (n.sqrt + 1) ^ 2 ≤ q * d := by
            simpa [pow_two] using Nat.mul_le_mul (show n.sqrt + 1 ≤ q by omega)
              (show n.sqrt + 1 ≤ d by omega)
          rw [hprod] at hle
          exact (Nat.lt_succ_sqrt' n).not_ge hle
        have hqd : q ∣ n := ⟨d, hprod.symm⟩
        refine Or.inr ⟨q, ⟨⟨hqpos, hqsmall⟩, hqd⟩, ?_⟩
        rw [← hprod, Nat.mul_div_cancel_left d hqpos]
  refine ⟨hmem, ?_, ?_⟩
  · intro h
    have hmax := Finset.mem_filter.mp (Finset.max'_mem _ h)
    exact ⟨⟨(hmem _).mp hmax.1, hmax.2⟩, fun d hd =>
      Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨(hmem d).mpr hd.1, hd.2⟩)⟩
  · intro h
    have hmin := Finset.mem_filter.mp (Finset.min'_mem _ h)
    exact ⟨⟨(hmem _).mp hmin.1, hmin.2⟩, fun d hd =>
      Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨(hmem d).mpr hd.1, hd.2⟩)⟩
