import OMAStatements.S_mo_360317

open OMA.S_mo_360317 Finset Filter Real in
theorem OMA.solution : type_of% @OMA.S_mo_360317.main := by
  have evalQ : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) → 2 ∈ s →
      quarter s = modulus s * density s * 2 ^ s.card / 4 := fun s hp h₂ => by
    classical
    have hf : (∏ p ∈ ∅, weightA p) * ∏ p ∈ s \ ∅, weightB p = 0 := by
      simpa using prod_eq_zero h₂ (by norm_num [weightB])
    have hs : ∑ t ∈ s.powerset.erase ∅, (∏ p ∈ t, weightA p) * ∏ p ∈ s \ t, weightB p =
        ∏ p ∈ s, (weightA p + weightB p) := by
      rw [Finset.prod_add, ← Finset.sum_erase_add s.powerset _ (by simp : ∅ ∈ s.powerset), hf, add_zero]
    have hprod : density s * ∏ p ∈ s, (weightA p + weightB p) = 2 ^ s.card := by
      rw [density, ← prod_mul_distrib, ← prod_const]
      refine prod_congr rfl fun p h => ?_
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      unfold weightA weightB; field_simp; ring
    rw [quarter, hs, show modulus s * density s ^ 2 / 4 * ∏ p ∈ s, (weightA p + weightB p) =
      modulus s * density s * (density s * ∏ p ∈ s, (weightA p + weightB p)) / 4 by ring, hprod]
  refine ⟨evalQ, ?_, ?_⟩
  · intro c hc _
    let L := Real.log 2
    have hL : 0 < L := Real.log_pos (by norm_num)
    let K := 1 + 1 / c
    have hK : 0 < K := by dsimp [K]; positivity
    have hpow := tendsto_rpow_atTop hc
    have hroot := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hpow
    filter_upwards [eventually_ge_atTop (1 : ℝ), hpow.eventually (eventually_ge_atTop (16 : ℝ)),
      hroot.eventually (eventually_gt_atTop (max (16 / L) (64 * K / L ^ 2)))] with h hh hx hroot'
    let x := h ^ c
    let n := ⌊x⌋₊
    let s := primesFor h c
    change 16 ≤ x at hx
    change max (16 / L) (64 * K / L ^ 2) < x ^ (1 / 2 : ℝ) at hroot'
    have hx0 : 0 < x := by linarith
    have hn16 : 16 ≤ n := Nat.le_floor (by norm_num; linarith)
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hnhi : (n : ℝ) ≤ x := Nat.floor_le hx0.le
    have hnlo : x / 2 ≤ n := by linarith [Nat.lt_floor_add_one x]
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogn : 0 < Real.log n := Real.log_pos hn1
    have hm : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by rw [← Real.rpow_add hx0]; norm_num
    have hsq14 : (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul_natCast hx0.le]; norm_num
    have hpi := Chebyshev.pi_ge n
    rw [div_le_iff₀ hlogn, ← Nat.primesLE_card_eq_primeCounting] at hpi
    have hlogn1 : Real.log ((n : ℝ) + 1) ≤ L + 2 * x ^ (1 / 2 : ℝ) := by
      have h1 : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * x) := Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) hx0.ne'] at h1
      linarith [Real.log_le_rpow_div hx0.le (show (0 : ℝ) < 1 / 2 by norm_num)]
    have h16L : 16 / L < x ^ (1 / 2 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hroot'
    have h64K : 64 * K / L ^ 2 < x ^ (1 / 2 : ℝ) := lt_of_le_of_lt (le_max_right _ _) hroot'
    rw [div_lt_iff₀ hL] at h16L
    rw [div_lt_iff₀ (sq_pos_of_pos hL)] at h64K
    have hi : x / 4 * L ≤ (s.card : ℝ) * Real.log x := by
      change (n : ℝ) * L - Real.log ((n : ℝ) + 1) ≤ (s.card : ℝ) * Real.log n at hpi
      have h1 : Real.log n ≤ Real.log x := Real.log_le_log (by positivity) hnhi
      have h2 : (s.card : ℝ) * Real.log n ≤ (s.card : ℝ) * Real.log x :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      have hrp : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
      nlinarith [mul_lt_mul_of_pos_right h16L hrp, mul_le_mul_of_nonneg_right hnlo hL.le,
        mul_le_mul_of_nonneg_right hx hL.le]
    have hlsq : (Real.log x) ^ 2 ≤ 16 * x ^ (1 / 2 : ℝ) := by
      have hlo : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
        linarith [Real.log_le_rpow_div hx0.le (show (0 : ℝ) < 1 / 4 by norm_num)]
      have := pow_le_pow_left₀ hlogx.le hlo 2
      rw [mul_pow, hsq14] at this; linarith
    have hlog4h : Real.log (4 * h) ≤ K * Real.log x := by
      rw [Real.log_mul (by norm_num) (by linarith),
        show Real.log h = Real.log x / c from (eq_div_iff hc.ne').2 (by rw [Real.log_rpow (by linarith)]; ring)]
      have : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
      dsimp [K]; linarith [show Real.log x / c = 1 / c * Real.log x by ring]
    have hlt : 4 * h < (2 : ℝ) ^ s.card := by
      apply (Real.log_lt_log_iff (by linarith) (by positivity)).mp
      rw [Real.log_pow]
      have hrp : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
      have hkey : Real.log (4 * h) * Real.log x < (s.card : ℝ) * L * Real.log x := by
        nlinarith [mul_lt_mul_of_pos_right h64K hrp, mul_le_mul_of_nonneg_right hi hL.le]
      exact lt_of_mul_lt_mul_right hkey hlogx.le
    have hp : ∀ p ∈ s, Nat.Prime p := fun p h => (Nat.mem_primesLE.mp h).2
    have hd : 0 < density s := prod_pos fun p h => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
      exact div_pos (by linarith) (by linarith)
    have hq : 0 < modulus s := prod_pos fun p h => by exact_mod_cast (hp p h).pos
    rw [evalQ s hp (Nat.mem_primesLE.mpr ⟨by change 2 ≤ n; omega, Nat.prime_two⟩)]
    nlinarith [mul_pos hq hd]
  · intro c hc h hh
    have hs : primesFor h c = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
      obtain ⟨h1, h2⟩ := Nat.mem_primesLE.mp hp
      have : ⌊h ^ c⌋₊ ≤ 1 := (Nat.floor_mono (Real.rpow_le_one_of_one_le_of_nonpos hh hc)).trans (by norm_num)
      have := h2.two_le; omega
    simp [hs, quarter, modulus, density]; linarith
