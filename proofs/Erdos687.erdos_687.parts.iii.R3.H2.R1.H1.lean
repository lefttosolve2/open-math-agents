import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R1.H1 := by
  intro P hmon h ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let j : ℕ := k + 1
  have hj : 1 ≤ j := Nat.succ_pos _
  have hjR : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hd : 1 / (j : ℝ) < ε := by simpa [j] using hk
  filter_upwards [h j hj, eventually_ge_atTop 1] with x hx hx₁
  let a := (x : ℝ) ^ (1 + 1 / (j : ℝ))
  let L := ⌈a⌉₊
  have ha : 0 ≤ a := by positivity
  have hp := pow_le_pow_left₀ ha (Nat.le_ceil a) j
  have he : (1 + 1 / (j : ℝ)) * (j : ℝ) = ((j + 1 : ℕ) : ℝ) := by
    push_cast
    rw [add_mul, one_mul, div_mul_cancel₀ _ hjR.ne']
  change ((x : ℝ) ^ (1 + 1 / (j : ℝ))) ^ j ≤ (L : ℝ) ^ j at hp
  rw [← Real.rpow_mul_natCast (by positivity), he, Real.rpow_natCast] at hp
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx₁
  have hL : L ≤ ⌈(x : ℝ) ^ (1 + ε)⌉₊ :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hxR (by linarith))
  exact hmon x L _ hL (hx L (by exact_mod_cast hp))
