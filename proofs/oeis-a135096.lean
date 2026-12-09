import OMAStatements.S_oeis_a135096

private theorem floor_bounds (m : ℕ) :
    let q := ⌊(m : ℝ) ^ (4 / 3 : ℝ)⌋₊
    q ^ 3 ≤ m ^ 4 ∧ m ^ 4 < (q + 1) ^ 3 := by
  let r := (m : ℝ) ^ (4 / 3 : ℝ)
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hc : r ^ (3 : ℕ) = (m : ℝ) ^ (4 : ℕ) := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg m),
      show (4 / 3 : ℝ) * (↑(3 : ℕ) : ℝ) = (↑(4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  change ⌊r⌋₊ ^ 3 ≤ m ^ 4 ∧ m ^ 4 < (⌊r⌋₊ + 1) ^ 3
  constructor
  · have h := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) ⌊r⌋₊) (Nat.floor_le hr) 3
    rw [hc] at h
    exact_mod_cast h
  · have h := pow_lt_pow_left₀ (Nat.lt_floor_add_one r) hr (by decide : (3 : ℕ) ≠ 0)
    rw [hc] at h
    exact_mod_cast h

private theorem finite_obstruction : ∀ m : Fin 10, ∀ p : Fin 23,
    p.val.Prime → (22 - p.val) ^ 3 ≤ m.val ^ 4 →
      m.val ^ 4 < (22 - p.val + 1) ^ 3 → False := by
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a135096.main := by
  intro L U hL hU
  refine ⟨4 / 3, ⟨hL.trans (by norm_num), (by norm_num : (4 / 3 : ℝ) ≤ 136 / 100).trans hU⟩,
    22, by decide, ?_⟩
  rintro ⟨m, p, hp, heq⟩
  let q := ⌊(m : ℝ) ^ (4 / 3 : ℝ)⌋₊
  change 22 = q + p at heq
  obtain ⟨hl, hu⟩ := floor_bounds m
  change q ^ 3 ≤ m ^ 4 at hl
  change m ^ 4 < (q + 1) ^ 3 at hu
  have hp2 := hp.two_le
  have hq : q + 1 ≤ 21 := by omega
  have hm : m < 10 := by
    by_contra! hm
    have hlo : 10 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
    have hhi : m ^ 4 < 21 ^ 3 := hu.trans_le (Nat.pow_le_pow_left hq 3)
    norm_num at hlo hhi
    omega
  have hsub : q = 22 - p := by omega
  rw [hsub] at hl hu
  exact finite_obstruction ⟨m, hm⟩ ⟨p, by omega⟩ hp hl hu
