import OMAReductions.R_mse_4553718_R1

open OMA.S_mse_4553718

private lemma outShuffle_last (n : ℕ) (hn : 0 < n) : outShuffle n (2 * n - 1) = 2 * n - 1 := by
  unfold outShuffle
  rw [if_neg (by omega)]
  omega

private lemma outShuffle_lt {n i : ℕ} (hi : i < 2 * n - 1) : outShuffle n i < 2 * n - 1 := by
  unfold outShuffle
  split_ifs <;> omega

private lemma outShuffle_zmod {n i : ℕ} (hi : i < 2 * n - 1) :
    ((outShuffle n i : ℕ) : ZMod (2 * n - 1)) = (2 : ZMod (2 * n - 1)) * (i : ZMod (2 * n - 1)) := by
  unfold outShuffle
  by_cases h : i < n
  · rw [if_pos h]; push_cast; rfl
  · rw [if_neg h]
    have hadd : (2 * (i - n) + 1) + (2 * n - 1) = 2 * i := by omega
    have hcast : ((2 * (i - n) + 1 : ℕ) : ZMod (2 * n - 1)) + ((2 * n - 1 : ℕ) : ZMod (2 * n - 1)) =
        ((2 * i : ℕ) : ZMod (2 * n - 1)) := by rw [← Nat.cast_add, hadd]
    rw [ZMod.natCast_self, add_zero] at hcast
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hcast

private lemma iter_outShuffle_lt (n : ℕ) : ∀ k i, i < 2 * n - 1 → (outShuffle n)^[k] i < 2 * n - 1 := by
  intro k
  induction k with
  | zero => intro i hi; simpa using hi
  | succ k ih =>
    intro i hi
    rw [Function.iterate_succ_apply']
    exact outShuffle_lt (ih i hi)

private lemma iter_outShuffle_zmod (n : ℕ) : ∀ k i, i < 2 * n - 1 →
    (((outShuffle n)^[k] i : ℕ) : ZMod (2 * n - 1)) =
      (2 : ZMod (2 * n - 1)) ^ k * (i : ZMod (2 * n - 1)) := by
  intro k
  induction k with
  | zero => intro i _; simp
  | succ k ih =>
    intro i hi
    rw [Function.iterate_succ_apply', outShuffle_zmod (iter_outShuffle_lt n k i hi), ih i hi,
      pow_succ', mul_assoc]

private lemma iter_outShuffle_last (n : ℕ) (hn : 0 < n) :
    ∀ k, (outShuffle n)^[k] (2 * n - 1) = 2 * n - 1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, outShuffle_last n hn]

theorem OMA.solution : OMA.R_mse_4553718_R1.H1 := by
  intro n hn
  set m := 2 * n - 1
  have hm_pos : 0 < m := by omega
  haveI : NeZero m := ⟨hm_pos.ne'⟩
  have hcop : Nat.Coprime 2 m := by
    rw [Nat.coprime_two_left]
    exact ⟨n - 1, by omega⟩
  have hunit : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr hcop
  rcases hunit with ⟨u, hu⟩
  have hfin : IsOfFinOrder (2 : ZMod m) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨orderOf u, orderOf_pos u, ?_⟩
    rw [← hu, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  have hord_pos : 0 < orderOf (2 : ZMod m) := orderOf_pos_iff.mpr hfin
  refine ⟨hord_pos, fun i hi => ?_⟩
  have hfix : (outShuffle n)^[orderOf (2 : ZMod m)] i = i := by
    by_cases hlast : i = m
    · rw [hlast]; exact iter_outShuffle_last n hn _
    · have hilt : i < m := by omega
      have hlt' : (outShuffle n)^[orderOf (2 : ZMod m)] i < m := iter_outShuffle_lt n _ i hilt
      have hz := iter_outShuffle_zmod n (orderOf (2 : ZMod m)) i hilt
      rw [pow_orderOf_eq_one, one_mul] at hz
      have hval := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hlt', ZMod.val_natCast_of_lt hilt] at hval
      exact hval
  rw [hfix]
