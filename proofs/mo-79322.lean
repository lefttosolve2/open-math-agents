import OMAStatements.S_mo_79322

open OMA.S_mo_79322

theorem OMA.solution : type_of% @OMA.S_mo_79322.main := by
  intro n m hn
  have hd : ∀ d, d ∈ pairedDivisors n ↔ d ∣ n := by
    intro d
    simp only [pairedDivisors, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_image]
    constructor
    · rintro (⟨_, h⟩ | ⟨k, ⟨_, hk⟩, rfl⟩)
      · exact h
      · exact Nat.div_dvd_of_dvd hk
    · intro h
      have dp : 0 < d := Nat.pos_of_dvd_of_pos h hn
      have he : n = d * (n / d) := (Nat.mul_div_cancel' h).symm
      rcases Nat.le_sqrt_of_eq_mul he with hs | hs
      · exact Or.inl ⟨⟨dp, hs⟩, h⟩
      · have hk : n / d ∣ n := Nat.div_dvd_of_dvd h
        have kp : 0 < n / d := Nat.pos_of_dvd_of_pos hk hn
        exact Or.inr ⟨n / d, ⟨⟨kp, hs⟩, hk⟩, by
          calc
            n / (n / d) = (d * (n / d)) / (n / d) :=
              congrArg (· / (n / d)) he
            _ = d := Nat.mul_div_cancel _ kp⟩
  refine ⟨hd, ?_, ?_⟩
  · intro h
    simpa only [Finset.coe_filter, Finset.mem_coe, hd, Set.ofPred_mem_eq] using
      (Finset.isGreatest_max' _ h)
  · intro h
    simpa only [Finset.coe_filter, Finset.mem_coe, hd, Set.ofPred_mem_eq] using
      (Finset.isLeast_min' _ h)
