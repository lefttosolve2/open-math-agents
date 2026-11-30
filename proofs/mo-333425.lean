import OMAStatements.S_mo_333425

-- Credit: @Oceanswave
/-! Direct proof of `mo-333425`: period-1 base circle flow with irrational slope `√2` has no periodic lifted orbit. -/

theorem OMA.solution : type_of% @OMA.S_mo_333425.main := by
  refine ⟨fun p => ?_, fun p t ht h => ?_⟩
  · dsimp only [OMA.S_mo_333425.flow]; rw [AddCircle.coe_period, add_zero]
  · obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp (add_eq_left.mp (congr_arg Prod.fst h : p.1 + _ = p.1))
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp (add_eq_left.mp (congr_arg Prod.snd h : p.2 + _ = p.2))
    rw [zsmul_eq_mul, mul_one] at hm hn
    have hm0 : m ≠ 0 := fun h0 => by rw [h0, Int.cast_zero] at hm; linarith
    exact (irrational_iff_ne_rational _).mp irrational_sqrt_two n m hm0
      ((eq_div_iff (Int.cast_ne_zero.mpr hm0)).mpr (by rw [hm, hn]))
