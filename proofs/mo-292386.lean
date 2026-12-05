import OMAStatements.S_mo_292386

theorem OMA.solution : type_of% @OMA.S_mo_292386.main := by
  intro K V G _ _ _ _ ρ hρ hadd g h hg hh hgg hhh
  have only (x : G) (hx : x ≠ 1) (hxx : x * x = 1) :
      (↑(ρ x) : Module.End K V) = -1 := by
    let T : Module.End K V := ρ x
    have hSq : T * T = 1 := by
      simpa only [T, map_mul, map_one, Units.val_mul, Units.val_one]
        using congrArg (fun y : G => (↑(ρ y) : Module.End K V)) hxx
    have hNotOne : T ≠ 1 := by
      intro he
      apply hx
      apply hρ
      apply Units.ext
      simpa only [T, map_one, Units.val_one] using he
    obtain ⟨c, k, hc⟩ := hadd 1 x
    change T = -1
    rw [map_one, Units.val_one] at hc
    by_cases hZero : c = 0
    · rw [hZero, zero_smul] at hc
      exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hc)
    · have hz : (1 + T) * (1 - T) = 0 := by
        simp only [add_mul, mul_sub, one_mul, mul_one, hSq]
        abel
      change 1 + T = c • (↑(ρ k) : Module.End K V) at hc
      rw [hc, smul_mul_assoc, smul_eq_zero_iff_right hZero] at hz
      have he := congrArg (fun s : Module.End K V => ↑((ρ k)⁻¹) * s) hz
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_zero] at he
      exact (hNotOne ((sub_eq_zero.mp he).symm)).elim
  exact hρ (Units.ext ((only g hg hgg).trans (only h hh hhh).symm))
