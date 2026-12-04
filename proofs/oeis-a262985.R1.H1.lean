import OMAReductions.R_oeis_a262985_R1

-- Target and representation predicate from the merged A262985.R1 reduction
-- and A262985 statement, open-math-agents (Apache-2.0).
open OMA.S_oeis_a262985

private theorem totient_square {y : ℕ} (hy : 0 < y) :
    (y ^ 2).totient = y.totient * y := by
  have h := Nat.totient_gcd_mul_totient_mul y y
  rw [Nat.gcd_self, mul_assoc, ← sq] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hy) h

private theorem representations_finite (n : ℕ) :
    {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite := by
  refine ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))).subset ?_
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz, he⟩
  change 2 ^ x + (y ^ 2).totient + z * (z + 1) / 2 = n at he
  change 0 < y at hy
  change 0 < z at hz
  change x ≤ n ∧ y ≤ n ∧ z ≤ n
  have h₁ := @Nat.lt_two_pow_self x
  have h₂ := Nat.le_mul_of_pos_left y (Nat.totient_pos.mpr hy)
  rw [totient_square hy] at he
  have h₃ : 2 * z ≤ z * (z + 1) := by nlinarith
  omega

-- Bit n records a sum obtained by shifting a previously represented value
-- by one of f 1, ..., f k.
private def shifts (base : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => shifts base f k ||| (base <<< f (k + 1))

private theorem shifts_sound {base : ℕ} {f : ℕ → ℕ} {k n : ℕ}
    (h : (shifts base f k).testBit n = true) :
    ∃ i, 0 < i ∧ ∃ m, base.testBit m = true ∧ m + f i = n := by
  induction k with
  | zero => simp [shifts] at h
  | succ k ih =>
    simp only [shifts, Nat.testBit_or, Bool.or_eq_true,
      Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle, hbit⟩
    · exact ih h
    · exact ⟨k + 1, Nat.succ_pos _, _, hbit, Nat.sub_add_cancel hle⟩

private def powers : ℕ := shifts 1 (fun x ↦ 2 ^ x) 13
private def pairs : ℕ := shifts powers (fun y ↦ y.totient * y) 74
private def sums : ℕ := shifts pairs (fun z ↦ z * (z + 1) / 2) 140

private theorem sums_sound {n : ℕ} (h : sums.testBit n = true) : 0 < a n := by
  obtain ⟨z, hz, m, hm, hn⟩ := shifts_sound h
  obtain ⟨y, hy, l, hl, he⟩ := shifts_sound hm
  obtain ⟨x, hx, j, hj, hd⟩ := shifts_sound hl
  have hj0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hj
  apply (Set.ncard_pos (representations_finite n)).2
  refine ⟨(x, y, z), hx, hy, hz, ?_⟩
  simp only [hj0, zero_add] at hd
  simpa only [totient_square hy, ← hd, ← he] using hn

set_option maxHeartbeats 800000 in
private theorem covered : (sums >>> 4) % 2 ^ 9997 = 2 ^ 9997 - 1 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a262985_R1.H1 := by
  intro n hn hmax
  obtain ⟨i, rfl⟩ : ∃ i, n = 4 + i := ⟨n - 4, by omega⟩
  have hi : i < 9997 := by omega
  have h := congrArg (fun b : ℕ ↦ b.testBit i) covered
  apply sums_sound
  simpa only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight, decide_eq_true hi, Bool.true_and] using h
