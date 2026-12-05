import OMAStatements.S_oeis_a135096

open OMA.S_oeis_a135096

private theorem noSmallWitness :
    ∀ m p : Fin 17, p.val.Prime →
      ¬ ((16 - p.val) ^ 16 ≤ m.val ^ 21 ∧ m.val ^ 21 < (17 - p.val) ^ 16) := by
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a135096.main) := by
  rintro ⟨L, U, hL, hU, h⟩
  let c : ℝ := 21 / 16
  obtain ⟨m, p, hp, hfloor⟩ :=
    h c (by dsimp [c]; linarith [hL.2]) (by dsimp [c]; linarith [hU.1]) 16 (by decide)
  have hz : 0 ≤ (m : ℝ) ^ c := Real.rpow_nonneg (Nat.cast_nonneg m) _
  have hple : p ≤ 16 := by
    have := Int.floor_nonneg.mpr hz
    omega
  let q := 16 - p
  have hq : (q : ℤ) = ⌊(m : ℝ) ^ c⌋ := by dsimp [q]; omega
  have hlo : (q : ℝ) ≤ (m : ℝ) ^ c := by
    exact_mod_cast hq ▸ Int.floor_le ((m : ℝ) ^ c)
  have hhi : (m : ℝ) ^ c < (q : ℝ) + 1 := by
    have hh := Int.lt_floor_add_one ((m : ℝ) ^ c)
    rw [← hq] at hh
    exact_mod_cast hh
  have hpow : ((m : ℝ) ^ c) ^ (16 : ℕ) = (m : ℝ) ^ (21 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    norm_num [c, Real.rpow_natCast]
  have h1 : q ^ 16 ≤ m ^ 21 := by
    have hreal : (q : ℝ) ^ (16 : ℕ) ≤ ((m : ℝ) ^ c) ^ (16 : ℕ) := by gcongr
    rw [hpow] at hreal
    exact_mod_cast hreal
  have h2 : m ^ 21 < (q + 1) ^ 16 := by
    have hreal : ((m : ℝ) ^ c) ^ (16 : ℕ) < ((q : ℝ) + 1) ^ (16 : ℕ) := by gcongr
    rw [hpow] at hreal
    exact_mod_cast hreal
  have hmle : m ≤ 16 := by
    by_contra! hbad
    have hleft : 17 ^ 21 ≤ m ^ 21 := Nat.pow_le_pow_left (by omega) _
    have hright : (q + 1) ^ 16 ≤ 17 ^ 16 := Nat.pow_le_pow_left (by dsimp [q]; omega) _
    have hc : (17 : ℕ) ^ 16 ≤ 17 ^ 21 := by decide
    omega
  have he : q + 1 = 17 - p := by dsimp [q]; omega
  exact noSmallWitness ⟨m, by omega⟩ ⟨p, by omega⟩ hp ⟨h1, he ▸ h2⟩
