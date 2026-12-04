import OMAStatements.S_mo_461904
import Mathlib

instance OMA.fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The automorphism of positive rationals swapping the primes 3 and 5 (extended to all of ℚ). -/
noncomputable def OMA.th (x : ℚ) : ℚ := x * (5 / 3 : ℚ) ^ (padicValRat 3 x - padicValRat 5 x)

theorem OMA.v3_3 : padicValRat 3 (3 : ℚ) = 1 := by
  have := padicValRat.self (p := 3) (by norm_num)
  exact_mod_cast this

theorem OMA.v5_5 : padicValRat 5 (5 : ℚ) = 1 := by
  have := padicValRat.self (p := 5) (by norm_num)
  exact_mod_cast this

theorem OMA.v3_5 : padicValRat 3 (5 : ℚ) = 0 := by
  have h := padicValRat.of_nat (p := 3) (n := 5)
  rw [padicValNat.eq_zero_of_not_dvd (by norm_num)] at h
  exact_mod_cast h

theorem OMA.v5_3 : padicValRat 5 (3 : ℚ) = 0 := by
  have h := padicValRat.of_nat (p := 5) (n := 3)
  rw [padicValNat.eq_zero_of_not_dvd (by norm_num)] at h
  exact_mod_cast h

theorem OMA.v3_2 : padicValRat 3 (2 : ℚ) = 0 := by
  have h := padicValRat.of_nat (p := 3) (n := 2)
  rw [padicValNat.eq_zero_of_not_dvd (by norm_num)] at h
  exact_mod_cast h

theorem OMA.v5_2 : padicValRat 5 (2 : ℚ) = 0 := by
  have h := padicValRat.of_nat (p := 5) (n := 2)
  rw [padicValNat.eq_zero_of_not_dvd (by norm_num)] at h
  exact_mod_cast h

theorem OMA.v3_c : padicValRat 3 (5 / 3 : ℚ) = -1 := by
  rw [padicValRat.div (by norm_num) (by norm_num), OMA.v3_5, OMA.v3_3]; norm_num

theorem OMA.v5_c : padicValRat 5 (5 / 3 : ℚ) = 1 := by
  rw [padicValRat.div (by norm_num) (by norm_num), OMA.v5_5, OMA.v5_3]; norm_num

theorem OMA.th_mul (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) : OMA.th (x * y) = OMA.th x * OMA.th y := by
  unfold OMA.th
  rw [padicValRat.mul hx hy, padicValRat.mul hx hy]
  have : (padicValRat 3 x + padicValRat 3 y - (padicValRat 5 x + padicValRat 5 y))
      = (padicValRat 3 x - padicValRat 5 x) + (padicValRat 3 y - padicValRat 5 y) := by ring
  rw [this, zpow_add₀ (by norm_num)]
  ring

theorem OMA.th_pos (x : ℚ) (hx : 0 < x) : 0 < OMA.th x := by
  unfold OMA.th; positivity

theorem OMA.th_th (x : ℚ) (hx : x ≠ 0) : OMA.th (OMA.th x) = x := by
  have hc : ((5 / 3 : ℚ) ^ (padicValRat 3 x - padicValRat 5 x)) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have h3 : padicValRat 3 (OMA.th x) = padicValRat 5 x := by
    unfold OMA.th
    rw [padicValRat.mul hx hc, padicValRat.zpow, OMA.v3_c]; ring
  have h5 : padicValRat 5 (OMA.th x) = padicValRat 3 x := by
    unfold OMA.th
    rw [padicValRat.mul hx hc, padicValRat.zpow, OMA.v5_c]; ring
  have : OMA.th (OMA.th x) = OMA.th x * (5 / 3 : ℚ) ^ (padicValRat 3 (OMA.th x) - padicValRat 5 (OMA.th x)) := rfl
  rw [this, h3, h5]
  unfold OMA.th
  rw [mul_assoc, ← zpow_add₀ (by norm_num)]
  simp

theorem OMA.th_two : OMA.th 2 = 2 := by
  unfold OMA.th; rw [OMA.v3_2, OMA.v5_2]; simp

theorem OMA.th_nat (q : ℕ) (hq : 0 < q) :
    OMA.th ((q * 15 ^ (padicValNat 3 q + padicValNat 5 q) : ℕ) : ℚ)
      = (q : ℚ) * 25 ^ padicValNat 3 q * 9 ^ padicValNat 5 q := by
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have h15 : OMA.th 15 = 15 := by
    have e : (15 : ℚ) = 3 * 5 := by norm_num
    unfold OMA.th
    rw [e, padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num),
      OMA.v3_3, OMA.v3_5, OMA.v5_3, OMA.v5_5]
    simp
  have hpow : ∀ t : ℕ, OMA.th ((15 : ℚ) ^ t) = 15 ^ t := by
    intro t
    induction t with
    | zero => simp [OMA.th]
    | succ t ih => rw [pow_succ, OMA.th_mul _ _ (by positivity) (by norm_num), ih, h15]
  push_cast
  rw [OMA.th_mul _ _ hq' (by positivity), hpow]
  unfold OMA.th
  rw [padicValRat.of_nat, padicValRat.of_nat, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast,
    pow_add]
  have e1 : (25 : ℚ) ^ padicValNat 3 q = (5 / 3) ^ padicValNat 3 q * 15 ^ padicValNat 3 q := by
    rw [← mul_pow]; norm_num
  have e2 : (15 : ℚ) ^ padicValNat 5 q = (5 / 3) ^ padicValNat 5 q * 9 ^ padicValNat 5 q := by
    rw [← mul_pow]; norm_num
  rw [e1, e2]
  have : ((5 / 3 : ℚ) ^ padicValNat 5 q) ≠ 0 := by positivity
  field_simp

/-- The involution of ℚ: identity on nonnegatives, the prime swap on negatives. -/
noncomputable def OMA.ff (x : ℚ) : ℚ := if 0 ≤ x then x else -OMA.th (-x)

theorem OMA.ff_nonneg {x : ℚ} (h : 0 ≤ x) : OMA.ff x = x := if_pos h

theorem OMA.ff_neg {x : ℚ} (h : x < 0) : OMA.ff x = -OMA.th (-x) := if_neg (not_le.mpr h)

theorem OMA.ff_neg_lt {x : ℚ} (h : x < 0) : OMA.ff x < 0 := by
  rw [OMA.ff_neg h]; have := OMA.th_pos (-x) (by linarith); linarith

theorem OMA.ff_ff (x : ℚ) : OMA.ff (OMA.ff x) = x := by
  rcases le_or_gt 0 x with h | h
  · rw [OMA.ff_nonneg h, OMA.ff_nonneg h]
  · rw [OMA.ff_neg (OMA.ff_neg_lt h), OMA.ff_neg h, neg_neg, OMA.th_th _ (by linarith)]; ring

theorem OMA.key {x z : ℚ} (hx : x < 0) (hz : 0 < z) : OMA.ff (OMA.ff x * z) = x * OMA.th z := by
  have h1 : OMA.ff x * z < 0 := mul_neg_of_neg_of_pos (OMA.ff_neg_lt hx) hz
  have hp := OMA.th_pos (-x) (by linarith)
  rw [OMA.ff_neg h1, OMA.ff_neg hx]
  have e : -(-OMA.th (-x) * z) = OMA.th (-x) * z := by ring
  rw [e, OMA.th_mul _ _ hp.ne' hz.ne', OMA.th_th _ (by linarith)]
  ring

-- Counterexample: transport ordinary multiplication along the involution ff.
theorem OMA.solution : type_of% @OMA.S_mo_461904.main := by
  refine ⟨fun a b => OMA.ff (OMA.ff a * OMA.ff b), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    show OMA.ff (OMA.ff x * OMA.ff 1) = x
    rw [OMA.ff_nonneg (by norm_num : (0 : ℚ) ≤ 1), mul_one, OMA.ff_ff]
  · intro x y
    show OMA.ff (OMA.ff x * OMA.ff y) = OMA.ff (OMA.ff y * OMA.ff x)
    rw [mul_comm]
  · intro x y z
    show OMA.ff (OMA.ff (OMA.ff (OMA.ff x * OMA.ff y)) * OMA.ff z)
      = OMA.ff (OMA.ff x * OMA.ff (OMA.ff (OMA.ff y * OMA.ff z)))
    rw [OMA.ff_ff, OMA.ff_ff, mul_assoc]
  · intro a b
    refine ⟨a * b, ?_⟩
    show OMA.ff (OMA.ff (a : ℚ) * OMA.ff (b : ℚ)) = ((a * b : ℕ) : ℚ)
    rw [OMA.ff_nonneg (Nat.cast_nonneg a), OMA.ff_nonneg (Nat.cast_nonneg b),
      OMA.ff_nonneg (mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b))]
    push_cast; ring
  · intro x
    show OMA.ff (OMA.ff x * OMA.ff 2) = x + x
    rw [OMA.ff_nonneg (by norm_num : (0 : ℚ) ≤ 2)]
    rcases le_or_gt 0 x with h | h
    · rw [OMA.ff_nonneg h, OMA.ff_nonneg (by positivity)]; ring
    · rw [OMA.key h (by norm_num), OMA.th_two]; ring
  · intro x
    exact ⟨x / 2, by ring⟩
  · intro x y z hxy hz
    show OMA.ff (OMA.ff x * OMA.ff z) < OMA.ff (OMA.ff y * OMA.ff z)
    rw [OMA.ff_nonneg hz.le]
    have hth := OMA.th_pos z hz
    rcases le_or_gt 0 x with hx | hx
    · have hy : 0 ≤ y := by linarith
      rw [OMA.ff_nonneg hx, OMA.ff_nonneg hy, OMA.ff_nonneg (by positivity),
        OMA.ff_nonneg (by positivity)]
      exact mul_lt_mul_of_pos_right hxy hz
    · rcases le_or_gt 0 y with hy | hy
      · rw [OMA.key hx hz, OMA.ff_nonneg hy, OMA.ff_nonneg (by positivity)]
        have : x * OMA.th z < 0 := mul_neg_of_neg_of_pos hx hth
        have : 0 ≤ y * z := by positivity
        linarith
      · rw [OMA.key hx hz, OMA.key hy hz]
        exact mul_lt_mul_of_pos_right hxy hth
  · intro x
    rcases le_or_gt 0 x with h | h
    · refine ⟨x.den, x.num.toNat, x.den_pos, Or.inl ?_⟩
      show OMA.ff (OMA.ff x * OMA.ff (x.den : ℚ)) = _
      have hnum : 0 ≤ x.num := Rat.num_nonneg.mpr h
      rw [OMA.ff_nonneg h, OMA.ff_nonneg (Nat.cast_nonneg x.den),
        OMA.ff_nonneg (mul_nonneg h (Nat.cast_nonneg x.den)), Rat.mul_den_eq_num]
      have : ((x.num.toNat : ℤ) : ℚ) = (x.num : ℚ) := by rw [Int.toNat_of_nonneg hnum]
      exact_mod_cast this.symm
    · have hq : 0 < x.den := x.den_pos
      have hnum : x.num < 0 := Rat.num_neg.mpr h
      refine ⟨x.den * 15 ^ (padicValNat 3 x.den + padicValNat 5 x.den),
        (-x.num).toNat * 25 ^ padicValNat 3 x.den * 9 ^ padicValNat 5 x.den, by positivity,
        Or.inr ?_⟩
      show OMA.ff (OMA.ff x * OMA.ff ((x.den * 15 ^ (padicValNat 3 x.den + padicValNat 5 x.den) : ℕ) : ℚ)) + _ = 0
      have hk : (0 : ℚ) < ((x.den * 15 ^ (padicValNat 3 x.den + padicValNat 5 x.den) : ℕ) : ℚ) := by
        positivity
      rw [OMA.ff_nonneg hk.le, OMA.key h hk, OMA.th_nat _ hq]
      have e1 : x * ((x.den : ℚ) * 25 ^ padicValNat 3 x.den * 9 ^ padicValNat 5 x.den)
          = (x.num : ℚ) * 25 ^ padicValNat 3 x.den * 9 ^ padicValNat 5 x.den := by
        rw [← Rat.mul_den_eq_num]; ring
      have e2 : (((-x.num).toNat : ℕ) : ℚ) = -(x.num : ℚ) := by
        have : (((-x.num).toNat : ℤ) : ℚ) = ((-x.num : ℤ) : ℚ) := by
          rw [Int.toNat_of_nonneg (by omega)]
        push_cast at this
        exact_mod_cast this
      rw [e1]
      push_cast
      rw [e2]
      ring
  · refine ⟨-1, ?_⟩
    show OMA.ff (OMA.ff (-1) * OMA.ff 3) ≠ -1 + -1 + -1
    rw [OMA.ff_nonneg (by norm_num : (0 : ℚ) ≤ 3), OMA.key (by norm_num) (by norm_num)]
    have : OMA.th 3 = 5 := by
      unfold OMA.th
      rw [OMA.v3_3, OMA.v5_3]; norm_num
    rw [this]; norm_num
