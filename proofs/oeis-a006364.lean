import OMAStatements.S_oeis_a006364

open OMA.S_oeis_a006364

theorem OMA.solution : type_of% @OMA.S_oeis_a006364.main := fun n hn => by
  letI : DecidablePred Qualifies := fun m => inferInstanceAs (Decidable (bitCount (m / 2) % 2 = 0))
  have bcb (b r : ℕ) (hr : r < 2) : bitCount (2 * b + r) = bitCount b + r := by
    by_cases h : 2 * b + r = 0
    · simp [show b = 0 by omega, show r = 0 by omega]
    · unfold bitCount
      rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) h, List.sum_cons,
        show (2 * b + r) % 2 = r by omega, show (2 * b + r) / 2 = b by omega, Nat.add_comm]
  have qiff (b i : ℕ) (hi : i < 4) : Qualifies (4 * b + i) ↔ i / 2 = bitCount b % 2 := by
    unfold Qualifies; rw [show (4 * b + i) / 2 = 2 * b + i / 2 by omega, bcb b (i / 2) (by omega)]; omega
  have cb (b i : ℕ) (hi : i ≤ 4) : Nat.count Qualifies (4 * b + i) = Nat.count Qualifies (4 * b) + min 2 (i - 2 * (bitCount b % 2)) := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.add_succ, Nat.count_succ, ih (by omega)]; simp only [qiff b i (by omega)]; split <;> omega
  have cbs (b : ℕ) : Nat.count Qualifies (4 * b) = 2 * b := by
    induction b with | zero => simp | succ b ih => rw [Nat.mul_succ, cb b 4 (by decide), ih]; omega
  have np (b r : ℕ) (hr : r < 2) : Nat.nth Qualifies (2 * b + r) = 4 * b + (2 * (bitCount b % 2) + r) := by
    let i := 2 * (bitCount b % 2) + r
    have hq := (qiff b i (by dsimp [i]; omega)).2 (by dsimp [i]; omega)
    have hc := cb b i (by omega); rw [cbs] at hc
    rw [← (show Nat.count Qualifies (4 * b + i) = 2 * b + r by dsimp [i] at hc ⊢; omega)]
    exact Nat.nth_count hq
  have sp (e : ℕ) : (-1 : ℤ) ^ e = if e % 2 = 0 then 1 else -1 := by
    induction e with | zero => decide | succ e ih => rw [pow_succ, ih]; split <;> split <;> omega
  obtain ⟨b, r, hr, rfl⟩ : ∃ b r : ℕ, r < 2 ∧ n = 2 * b + r + 1 := ⟨(n - 1) / 2, (n - 1) % 2, by omega, by omega⟩
  simp only [a, Nat.add_sub_cancel, np b r hr, bcb b r hr]
  have hle : bitCount b ≤ b := Nat.digit_sum_le 2 b
  rw [sp, sp]; split <;> split <;> omega
