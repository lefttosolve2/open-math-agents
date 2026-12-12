import OMAStatements.S_mo_482338

open Real in
lemma OMA.abs_sin_shift (y : ℝ) (a : ℤ) : |sin (y * π)| = |sin ((y - a) * π)| := by
  rw [sub_mul, Real.sin_sub_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]

open Real in
lemma OMA.part1 (x : ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ (q : ℕ), 0 < q → ∀ a : ℤ, c ≤ (q : ℝ) ^ 2 * |x - (a : ℝ) / q|) :
    Summable (fun n => |OMA.S_mo_482338.term x n|) := by
  have hs : Summable (fun n : ℕ => (1 / (2 * c)) * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) hs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [OMA.S_mo_482338.term]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set y : ℝ := n * x
  set a : ℤ := round y
  have h1 := h n hn a
  have h2 : |y - a| ≤ 1 / 2 := abs_sub_round y
  have h3 : c / n ≤ |y - a| := by
    have : (n : ℝ) ^ 2 * |x - a / n| = n * |y - a| := by
      have : y - a = n * (x - a / n) := by simp only [y]; field_simp
      rw [this, abs_mul, abs_of_pos hnr]; ring
    rw [div_le_iff₀ hnr]; nlinarith
  have h4 : 2 * |y - a| ≤ |sin ((y - a) * π)| := by
    have := Real.mul_abs_le_abs_sin (x := (y - a) * π) (by
      rw [abs_mul, abs_of_pos pi_pos]; nlinarith [pi_pos])
    rwa [abs_mul, abs_of_pos pi_pos, show 2 / π * (|y - ↑a| * π) = 2 * |y - a| by
      field_simp] at this
  have h5 : |sin (n * π * x)| = |sin ((y - a) * π)| := by
    rw [← OMA.abs_sin_shift y a, show y * π = n * π * x by simp only [y]; ring]
  have hpos : 0 < 2 * c / n := by positivity
  have h6 : 2 * c / n ≤ |sin (n * π * x)| := by
    rw [h5]; have : 2*c/n = 2*(c/n) := by ring
    linarith
  unfold OMA.S_mo_482338.term
  rw [abs_div, abs_one, abs_mul, abs_pow, abs_of_pos hnr]
  rw [div_le_iff₀ (mul_pos (by positivity) (lt_of_lt_of_le hpos h6))]
  calc (1:ℝ) = 1 / (2 * c) * (1 / n ^ 2) * (n ^ 3 * (2 * c / n)) := by field_simp
    _ ≤ _ := by gcongr

open Real in
lemma OMA.part2 (x : ℝ) (hx : Liouville x) : ¬ Summable (OMA.S_mo_482338.term x) := by
  intro hS
  have hA := (summable_abs_iff.mpr hS)
  set M := ∑' n, |OMA.S_mo_482338.term x n|
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (π * M) (one_lt_two (α := ℝ))
  obtain ⟨a, b, hb, hne, hlt⟩ := hx (k + 4)
  lift b to ℕ using (by omega)
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast (show (2:ℤ) ≤ b by omega)
  have hbpos : (0:ℝ) < b := by linarith
  have hle : |OMA.S_mo_482338.term x b| ≤ M := hA.le_tsum b (fun _ _ => abs_nonneg _)
  set s := |sin (b * π * x)|
  have hs0 : 0 < s := by
    apply abs_pos.mpr
    intro h0
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0
    apply hx.irrational
    refine ⟨(m : ℚ) / b, ?_⟩
    push_cast
    field_simp
    nlinarith [pi_pos]
  have hs1 : s ≤ π * (b * |x - a / b|) := by
    have : s = |sin ((b * x - a) * π)| := by
      rw [← OMA.abs_sin_shift]; simp only [s]; ring_nf
    rw [this]
    refine (Real.abs_sin_le_abs).trans ?_
    rw [abs_mul, abs_of_pos pi_pos]
    have : b * x - a = b * (x - a / b) := by field_simp
    rw [this, abs_mul, abs_of_pos hbpos]; ring_nf; rfl
  have hs2 : s < π * b / (b:ℝ) ^ (k + 4) := by
    calc s ≤ π * (b * |x - a / b|) := hs1
      _ < π * (b * (1 / (b:ℝ) ^ (k+4))) := by
          gcongr
          have := hlt
          push_cast at this
          exact this
      _ = _ := by ring
  have hterm : |OMA.S_mo_482338.term x b| = 1 / ((b:ℝ) ^ 3 * s) := by
    unfold OMA.S_mo_482338.term
    rw [abs_div, abs_one, abs_mul, abs_pow, abs_of_pos hbpos]
  rw [hterm] at hle
  have hbk : (2:ℝ) ^ k ≤ (b:ℝ) ^ k := by gcongr
  have : (b:ℝ) ^ k / π < 1 / ((b:ℝ) ^ 3 * s) := by
    rw [div_lt_div_iff₀ pi_pos (mul_pos (by positivity) hs0)]
    rw [lt_div_iff₀ (by positivity)] at hs2
    calc (b:ℝ) ^ k * ((b:ℝ) ^ 3 * s) = s * b ^ (k+4) / b := by field_simp; ring
      _ < π * b / b := by gcongr
      _ = 1 * π := by field_simp
  have : (2:ℝ) ^ k / π ≤ M := by
    calc (2:ℝ) ^ k / π ≤ (b:ℝ) ^ k / π := by gcongr
      _ ≤ M := by linarith
  rw [div_le_iff₀ pi_pos] at this
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_482338.main := by
  intro x
  refine ⟨fun ⟨c, hc, h⟩ => OMA.part1 x c hc h, OMA.part2 x⟩
