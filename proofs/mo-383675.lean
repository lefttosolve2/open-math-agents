import OMAStatements.S_mo_383675

open OMA.S_mo_383675 Real

private theorem foldDoublings (a x : ℕ) : (List.replicate a true).foldl step x = 2 ^ a * x := by
  induction a generalizing x with
  | zero => simp
  | succ a ih => simp [List.replicate_succ, step, ih, pow_succ, mul_assoc]

private theorem foldDivisions (b x : ℕ) : (List.replicate b false).foldl step x = x / 3 ^ b := by
  induction b generalizing x with
  | zero => simp
  | succ b ih => simp [List.replicate_succ, step, ih, Nat.div_div_eq_div_mul, pow_succ, mul_comm]

-- The rotation by log 2 on the circle of circumference log 3 has infinite order.
private theorem infiniteRotation : addOrderOf (↑(log 2) : AddCircle (log 3)) = 0 := by
  by_contra h
  let q := addOrderOf (↑(log 2) : AddCircle (log 3))
  have hz := addOrderOf_nsmul_eq_zero (↑(log 2) : AddCircle (log 3))
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hz
  obtain ⟨b, hb⟩ := hz
  change b • log 3 = q • log 2 at hb
  rw [zsmul_eq_mul, nsmul_eq_mul] at hb
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hb0 : 0 ≤ b := by
    exact_mod_cast (nonneg_of_mul_nonneg_left (hb ▸ mul_nonneg (Nat.cast_nonneg q) h2.le) h3)
  lift b to ℕ using hb0
  norm_cast at hb
  have hlogs : log ((2 : ℝ) ^ q) = log ((3 : ℝ) ^ b) := by simpa only [log_pow] using hb.symm
  have hreals := log_injOn_pos (Set.mem_Ioi.mpr (by positivity : 0 < (2 : ℝ) ^ q))
    (Set.mem_Ioi.mpr (by positivity : 0 < (3 : ℝ) ^ b)) hlogs
  have hnat : (2 : ℕ) ^ q = 3 ^ b := by exact_mod_cast hreals
  exact (by decide : ¬ (2 : ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow (hnat ▸ dvd_pow_self 2 h))

private theorem betweenPowers (n : ℕ) (hn : 0 < n) :
    ∃ a b : ℕ, 0 < a ∧ n * 3 ^ b ≤ 2 ^ a ∧ 2 ^ a < (n + 1) * 3 ^ b := by
  let L := log 3
  let α : AddCircle L := ↑(log 2)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hL : 0 < L := log_pos (by norm_num)
  let : Fact (0 < L) := ⟨hL⟩
  have hd : DenseRange (fun a : ℕ => a • α) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_iff.mpr infiniteRotation)
  have hd' : Dense {x : ℝ | (x : AddCircle L) ∈ Set.range (fun a : ℕ => a • α)} :=
    QuotientAddGroup.dense_preimage_mk.mpr hd
  have hwidth : log n < log ((n : ℝ) + 1) := log_lt_log (by exact_mod_cast hn) (by linarith)
  -- Shift the whole target interval below zero so the recovered number of divisions is nonnegative.
  have hshift : log ((n : ℝ) + 1) ≤ n * log 2 := by
    rw [← log_pow]
    apply log_le_log (by positivity)
    exact_mod_cast (show n + 1 ≤ 2 ^ n from Nat.lt_two_pow_self)
  obtain ⟨x, ⟨a, ha⟩, hx, hx'⟩ := hd'.exists_between (sub_lt_sub_right hwidth (n * log 2))
  change a • α = (x : AddCircle L) at ha
  have hz : (↑(a • log 2 - x) : AddCircle L) = 0 := by
    change a • α - (x : AddCircle L) = 0
    rw [ha, sub_self]
  obtain ⟨b, hb⟩ := (AddCircle.coe_eq_zero_iff L).mp hz
  rw [zsmul_eq_mul, nsmul_eq_mul] at hb
  have hb0 : 0 ≤ b := by
    have hmul : 0 ≤ (b : ℝ) * L := by rw [hb]; nlinarith [mul_nonneg (Nat.cast_nonneg a) h2.le]
    exact_mod_cast nonneg_of_mul_nonneg_left hmul hL
  lift b to ℕ using hb0
  norm_cast at hb
  dsimp [L] at hb
  refine ⟨a + n, b, by omega, ?_, ?_⟩
  · apply_mod_cast (log_le_log_iff (by positivity : 0 < (n : ℝ) * 3 ^ b)
      (by positivity : 0 < (2 : ℝ) ^ (a + n))).mp
    push_cast
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, Nat.cast_add]
    linarith
  · apply_mod_cast (log_lt_log_iff (by positivity : 0 < (2 : ℝ) ^ (a + n))
      (by positivity : 0 < ((n : ℝ) + 1) * 3 ^ b)).mp
    push_cast
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, Nat.cast_add]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_383675.main := by
  intro n
  cases n with
  | zero => exact ⟨[false], by simp, rfl⟩
  | succ n =>
    obtain ⟨a, b, ha, hl, hu⟩ := betweenPowers (n + 1) (Nat.succ_pos _)
    refine ⟨List.replicate a true ++ List.replicate b false, by simp [ha.ne'], ?_⟩
    rw [run, List.foldl_append, foldDoublings, foldDivisions, mul_one]
    exact Nat.div_eq_of_lt_le hl hu
