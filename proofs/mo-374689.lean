import OMAStatements.S_mo_374689

/-- At modulus zero, the character takes each integer unit to itself in ℂ. -/
private noncomputable def integerCharacter : DirichletCharacter ℂ 0 := by
  classical
  exact
    { toFun := fun x => if IsUnit x then ((show ℤ from x) : ℂ) else 0
      map_one' := by
        rw [if_pos isUnit_one]
        change ((1 : ℤ) : ℂ) = 1
        simp
      map_mul' := by
        intro a b
        simp only [IsUnit.mul_iff]
        by_cases ha : IsUnit a <;> by_cases hb : IsUnit b
        · simp only [ha, hb, and_self, if_true]
          exact Int.cast_mul (show ℤ from a) (show ℤ from b)
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
      map_nonunit' := by
        intro a ha
        rw [if_neg ha] }

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374689.main) := by
  classical
  intro h
  have hneg : integerCharacter (-1) = -1 := by
    change (if IsUnit (-1 : ZMod 0) then ((-1 : ℤ) : ℂ) else 0) = -1
    rw [if_pos (isUnit_one.neg)]
    norm_num
  have hnonprincipal : integerCharacter ≠ 1 := by
    intro heq
    rw [heq, MulChar.one_apply (isUnit_one.neg)] at hneg
    norm_num at hneg
  obtain ⟨n, hzero, hone⟩ := h 0 integerCharacter
    (DirichletCharacter.conductor_eq_zero_iff_level_eq_zero.mpr rfl) hnonprincipal
  have hu : IsUnit (Nat.fib n : ZMod 0) := MulChar.apply_ne_zero_iff.mp hzero
  have huInt : IsUnit (Nat.fib n : ℤ) := hu
  have hf : (Nat.fib n : ℤ) = 1 := by
    rcases Int.isUnit_eq_one_or huInt with hp | hm
    · exact hp
    · omega
  have hz : (Nat.fib n : ZMod 0) = 1 := hf
  exact hone (hz ▸ map_one integerCharacter)
