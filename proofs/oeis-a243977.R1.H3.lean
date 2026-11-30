import OMAReductions.R_oeis_a243977_R1

open OMA.S_oeis_a243977

lemma linear_pow (q c : ℤ) (n : ℕ) :
    q ^ 2 ∣ (1 + q * c) ^ n - (1 + (n : ℤ) * q * c) := by
  have h := sq_dvd_add_pow_sub_sub (q * c) (1 : ℤ) n
  have hd : q ^ 2 ∣ (q * c) ^ 2 := ⟨c ^ 2, by ring⟩
  simp only [one_pow, one_mul] at h
  have he : (1 + q * c) ^ n - (1 + (n : ℤ) * q * c) =
      (1 + q * c) ^ n - q * c * (n : ℤ) - 1 := by ring
  rw [he]
  exact hd.trans h

lemma linear_mod (q c : ℤ) (n : ℕ) (h : 10 ∣ q) :
    (1 + q * c) ^ n ≡ 1 + (n : ℤ) * q * c [ZMOD 10 * q] := by
  apply Int.modEq_iff_dvd.mpr
  have hd : 10 * q ∣ q ^ 2 := by
    rcases h with ⟨z, rfl⟩
    exact ⟨z, by ring⟩
  simpa only [neg_sub] using (hd.trans (linear_pow q c n)).neg_right

lemma lift_period (q a : ℤ) (hq : 100 ∣ q)
    (ha : a ≡ 1 + 3 * q [ZMOD 10 * q]) :
    a ^ 10 ≡ 1 + 3 * (10 * q) [ZMOD 10 * (10 * q)] := by
  obtain ⟨z, hz⟩ := Int.modEq_iff_add_fac.mp ha.symm
  have he : a = 1 + q * (3 + 10 * z) := by rw [hz]; ring
  rw [he]
  have hd : 100 * q ∣ q ^ 2 := by
    rcases hq with ⟨w, rfl⟩
    exact ⟨w, by ring⟩
  have hl : (1 + q * (3 + 10 * z)) ^ 10 ≡
      1 + 10 * q * (3 + 10 * z) [ZMOD 100 * q] := by
    apply Int.modEq_iff_dvd.mpr
    simpa only [neg_sub, Nat.cast_ofNat] using
      (hd.trans (linear_pow q (3 + 10 * z) 10)).neg_right
  have hr : 1 + 10 * q * (3 + 10 * z) ≡ 1 + 3 * (10 * q) [ZMOD 100 * q] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-z, by ring⟩
  convert hl.trans hr using 1
  ring

set_option maxRecDepth 4096 in
lemma period (n : ℕ) :
    (77 : ℤ) ^ (500 * 10 ^ n) ≡ 1 + 3 * 10 ^ (n + 4) [ZMOD 10 ^ (n + 5)] := by
  induction n with
  | zero =>
    change (77 : ℤ) ^ 500 % 100000 = 30001
    decide
  | succ n ih =>
    have hq : (100 : ℤ) ∣ 10 ^ (n + 4) := by
      exact ⟨10 ^ (n + 2), by ring⟩
    have h := lift_period (10 ^ (n + 4)) ((77 : ℤ) ^ (500 * 10 ^ n)) hq (by
      convert ih using 1
      ring)
    have he : 500 * 10 ^ (n + 1) = (500 * 10 ^ n) * 10 := by ring
    rw [he, pow_mul]
    convert h using 1 <;> ring

lemma lift_run (q a b r : ℤ) (hq : 10 ∣ q)
    (ha : a ≡ r [ZMOD q]) (hr : r ≡ 3 [ZMOD 10])
    (hb : b ≡ 1 + 3 * q [ZMOD 10 * q]) :
    ∃ j : ℕ, a * b ^ j ≡ r + 3 * q [ZMOD 10 * q] := by
  obtain ⟨z, hz⟩ := Int.modEq_iff_add_fac.mp ha.symm
  let j : ℕ := ((z - 3) % 10).toNat
  have hj : (j : ℤ) ≡ z - 3 [ZMOD 10] := by
    dsimp [j]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num : (10 : ℤ) ≠ 0))]
    exact Int.mod_modEq _ _
  have ham : a ≡ 3 [ZMOD 10] := (ha.of_dvd hq).trans hr
  have hc : z + 3 * (j : ℤ) * a - 3 ≡ 0 [ZMOD 10] := by
    calc
      z + 3 * (j : ℤ) * a - 3 ≡ z + 3 * (z - 3) * 3 - 3 [ZMOD 10] :=
        ((hj.mul_left 3).mul ham).add_left z |>.sub_right 3
      _ ≡ 0 [ZMOD 10] := Int.modEq_iff_dvd.mpr ⟨3 - z, by ring⟩
  obtain ⟨w, hw⟩ := Int.modEq_zero_iff_dvd.mp hc
  have hl : b ^ j ≡ 1 + (j : ℤ) * q * 3 [ZMOD 10 * q] :=
    (hb.pow j).trans (by simpa only [mul_comm q 3] using linear_mod q 3 j hq)
  refine ⟨j, (hl.mul_left a).trans ?_⟩
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-w, ?_⟩
  calc
    r + 3 * q - a * (1 + (j : ℤ) * q * 3) =
        -q * (z + 3 * (j : ℤ) * a - 3) := by rw [hz]; ring
    _ = 10 * q * -w := by rw [hw]; ring

lemma repunit_identity (m : ℕ) : 9 * repunit m + 1 = 10 ^ m := by
  induction m with
  | zero => norm_num [repunit]
  | succ m ih => simp only [repunit, pow_succ]; omega

lemma repunit_step (m : ℕ) : repunit (m + 1) = repunit m + 10 ^ m := by
  have h := repunit_identity m
  simp only [repunit]
  omega

lemma runs (n : ℕ) : ∃ k : ℕ, 0 < k ∧
    (77 : ℤ) ^ k ≡ 3 * (repunit (n + 4) : ℤ) [ZMOD 10 ^ (n + 4)] := by
  induction n with
  | zero => refine ⟨163, by norm_num, ?_⟩; norm_num [repunit, Int.ModEq]
  | succ n ih =>
    obtain ⟨k, hk, ha⟩ := ih
    have hq : (10 : ℤ) ∣ 10 ^ (n + 4) := by
      exact ⟨10 ^ (n + 3), by ring⟩
    have hr : 3 * (repunit (n + 4) : ℤ) ≡ 3 [ZMOD 10] := by
      have h : (3 * repunit (n + 4)) % 10 = 3 := by
        simp [repunit, Nat.add_mod, Nat.mul_mod]
      exact Int.natCast_modEq_iff.mpr (by simpa [Nat.ModEq] using h)
    obtain ⟨j, hj⟩ := lift_run (10 ^ (n + 4)) ((77 : ℤ) ^ k)
      ((77 : ℤ) ^ (500 * 10 ^ n)) (3 * (repunit (n + 4) : ℤ)) hq ha hr (by
        convert period n using 1
        ring)
    refine ⟨k + (500 * 10 ^ n) * j, by omega, ?_⟩
    have he : repunit (n + 1 + 4) = repunit (n + 4) + 10 ^ (n + 4) := by
      convert repunit_step (n + 4) using 1
    rw [he]
    push_cast
    convert hj using 1 <;> simp only [pow_add, pow_mul] <;> ring

lemma hasRun_large (n : ℕ) : HasRun 77 (n + 4) := by
  obtain ⟨k, hk, h⟩ := runs n
  have hid := repunit_identity (n + 4)
  have hlt : 3 * repunit (n + 4) < 10 ^ (n + 4) := by omega
  have hmod : 77 ^ k % 10 ^ (n + 4) = 3 * repunit (n + 4) := by
    have hn : 77 ^ k ≡ 3 * repunit (n + 4) [MOD 10 ^ (n + 4)] := by
      exact_mod_cast h
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt] using hn
  have hlen : 10 ^ (n + 4 - 1) ≤ 3 * repunit (n + 4) := by
    have hi := repunit_identity (n + 3)
    have he : n + 4 - 1 = n + 3 := by omega
    rw [he]
    have hr : repunit (n + 4) = 1 + 10 * repunit (n + 3) := rfl
    omega
  refine ⟨by omega, k, 3, hk, by norm_num, ?_, hmod⟩
  have hm := Nat.mod_le (77 ^ k) (10 ^ (n + 4))
  omega

theorem OMA.solution : OMA.R_oeis_a243977_R1.H3 := by
  change sSup {m | HasRun 77 m} = 0
  apply Nat.sSup_of_not_bddAbove
  rintro ⟨b, hb⟩
  have h : b + 4 ≤ b := hb (hasRun_large b)
  omega
