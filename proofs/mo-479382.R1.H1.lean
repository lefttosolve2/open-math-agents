import OMAReductions.R_mo_479382_R1

-- Step mo-479382.R1.H1: hypothesis H1 of reduction mo-479382.R1
-- Credit: @para1lel
-- H1 := ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →     let W : ℕ → ℤ := fun p => ⌊((p : ℝ) ^ (1 - min (ε / 2) (1 / 8)) - 1) / 2⌋     let L : ℕ := ⌊(bigM k : ℝ) ^ ε / 2⌋.toNat     (∀ p ∈ bigPrimes k, 1 ≤ W p ∧ W p < (p : ℤ)) ∧ 1 ≤ L ∧ 2 * (L : ℝ) ≤ (bigM k : ℝ) ^ ε

open OMA.S_mo_479382 OMA.R_mo_479382_R1

private lemma bigPrimes_nonempty {k : ℕ} (hk : 9 ≤ k) : (bigPrimes k).Nonempty := by
  let n := (k - 1) / 2
  have hlo : 3 ≤ n := by dsimp [n]; omega
  have hhi : 2 * n < k := by dsimp [n]; omega
  have hk' : k ≤ 2 * n + 2 := by dsimp [n]; omega
  obtain ⟨p, hp, hnp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hp2.trans_lt hhi), hp, ?_⟩⟩
  have hsq : (n + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith

theorem OMA.solution : OMA.R_mo_479382_R1.H1 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) ^ ε⁻¹)
  refine ⟨max 81 (N ^ 2), fun k hk => ?_⟩
  dsimp only
  have hk81 : 81 ≤ k := (le_max_left _ _).trans hk
  have hkN : N ^ 2 ≤ k := (le_max_right _ _).trans hk
  have δpos : 0 < min (ε / 2) (1 / 8 : ℝ) := lt_min (by positivity) (by norm_num)
  have δle : min (ε / 2) (1 / 8 : ℝ) ≤ 1 / 8 := min_le_right _ _
  have hp_big {p : ℕ} (hp : p ∈ bigPrimes k) : k < p ^ 2 := (Finset.mem_filter.mp hp).2.2
  have hp_nine {p : ℕ} (hp : p ∈ bigPrimes k) : 9 ≤ p := by
    by_contra! h
    have hsq : p ^ 2 ≤ 9 ^ 2 := Nat.pow_le_pow_left h.le 2
    exact (not_lt_of_ge hk81) ((hp_big hp).trans_le hsq)
  obtain ⟨p, hp⟩ := bigPrimes_nonempty (by omega : 9 ≤ k)
  have hpN : N < p := by
    by_contra! h
    exact (not_lt_of_ge hkN) ((hp_big hp).trans_le (Nat.pow_le_pow_left h 2))
  have hprod : p ≤ bigM k := Finset.single_le_prod' (fun q hq => (hp_nine hq).trans' (by decide)) hp
  have hM : (2 : ℝ) ^ ε⁻¹ ≤ (bigM k : ℝ) := hN.le.trans (by exact_mod_cast hpN.le.trans hprod)
  have hpow : 2 ≤ (bigM k : ℝ) ^ ε := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ) ^ ε⁻¹) hM hε.le
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), inv_mul_cancel₀ hε.ne', Real.rpow_one] at h
  have hfloor : (1 : ℤ) ≤ ⌊(bigM k : ℝ) ^ ε / 2⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have hcast : (⌊(bigM k : ℝ) ^ ε / 2⌋.toNat : ℤ) = ⌊(bigM k : ℝ) ^ ε / 2⌋ :=
    Int.toNat_of_nonneg (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    have hq9 : (9 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hp_nine hq
    have hq_sq : (3 : ℝ) ^ 2 ≤ (q : ℝ) := by linarith
    have hsqrt : (3 : ℝ) ≤ Real.sqrt (q : ℝ) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr hq_sq
    rw [Real.sqrt_eq_rpow] at hsqrt
    have hqpow := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ q)
      (show (1 / 2 : ℝ) ≤ 1 - min (ε / 2) (1 / 8) by linarith)
    constructor
    · exact Int.le_floor.mpr (by push_cast; linarith [hsqrt.trans hqpow])
    · have h := (W_spec_ceil (min (ε / 2) (1 / 8)) q).trans
        (ceil_le_self _ δpos q (by have := hp_nine hq; omega))
      omega
  · omega
  · have hfloor_le := Int.floor_le ((bigM k : ℝ) ^ ε / 2)
    have hreal : (⌊(bigM k : ℝ) ^ ε / 2⌋.toNat : ℝ) = (⌊(bigM k : ℝ) ^ ε / 2⌋ : ℤ) := by
      exact_mod_cast hcast
    rw [hreal]
    linarith

