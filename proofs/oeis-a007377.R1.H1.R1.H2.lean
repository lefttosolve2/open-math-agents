import OMAReductions.R_oeis_a007377_R1_H1_R1

namespace OMA.A007377DecimalDigits

-- Once the exponent reaches four, both numbers in the starting congruence
-- have a factor of sixteen. Multiplication extends it to all later exponents.
private theorem shift {a : ℕ} (ha : 4 ≤ a) : 2 ^ (a + 500) ≡ 2 ^ a [MOD 10000] := by
  have h0 : 2 ^ (4 + 500) ≡ 2 ^ 4 [MOD 10000] := by decide +kernel
  have h := h0.mul_left (2 ^ (a - 4))
  rw [← pow_add, ← pow_add, show a - 4 + (4 + 500) = a + 500 by omega,
    Nat.sub_add_cancel ha] at h
  exact h

private theorem repeatShift (q a : ℕ) (ha : 4 ≤ a) :
    2 ^ (a + 500 * q) ≡ 2 ^ a [MOD 10000] := by
  induction q with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    exact Nat.ModEq.refl _
  | succ q ih =>
    rw [Nat.mul_succ, ← add_assoc]
    exact (shift (a := a + 500 * q) (by omega)).trans ih

private theorem reduce (k : ℕ) (hk : 4 ≤ k) :
    2 ^ k % 10000 = 2 ^ (k % 500 + 500) % 10000 := by
  have h := repeatShift (k / 500) (k % 500 + 500) (by omega)
  rw [show k % 500 + 500 + 500 * (k / 500) = k + 500 * 1 by omega] at h
  exact (repeatShift 1 k hk).symm.trans h

private theorem mod_digit (n i : ℕ) (hi : i < 4) :
    (n % 10000) / 10 ^ i % 10 = n / 10 ^ i % 10 := by
  interval_cases i <;> norm_num <;> omega

private theorem digit_mem (k i : ℕ) (hk : 10 ≤ k) (hi : i < 4)
    (h : 2 ^ k / 10 ^ i % 10 = 0) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have hbound : 10 ^ i ≤ 2 ^ k := calc
    10 ^ i ≤ 10 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2 ^ 10 := by decide
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hlen := (Nat.lt_digits_length_iff (by decide : 1 < 10) (2 ^ k)).mpr hbound
  have hval := (Nat.getD_digits (2 ^ k) i (by decide : 2 ≤ 10)).trans h
  rw [List.getD_eq_getElem _ _ hlen] at hval
  rw [← hval]
  exact List.getElem_mem hlen

private def check (rs : List ℕ) : Bool :=
  rs.all (fun r => (List.range 4).any (fun i => (2 ^ (r + 500) % 10000) / 10 ^ i % 10 == 0))

private theorem table : check [7, 8, 9, 29, 48, 52, 53, 87, 96, 97, 101, 113, 114, 115, 138, 144, 145, 166, 167, 177, 178, 199, 218, 219, 220, 250, 284, 325, 326, 333, 371, 435, 436, 460, 474, 480, 481, 489, 490, 491, 492] = true := by
  decide +kernel

theorem solve : OMA.R_oeis_a007377_R1_H1_R1.H2 := by
  intro k hk _ hr
  obtain ⟨i, hi, hd⟩ := List.any_eq_true.mp (List.all_eq_true.mp table _ hr)
  have hir := List.mem_range.mp hi
  apply digit_mem k i (by omega) hir
  rw [← mod_digit _ _ hir, reduce k (by omega)]
  exact beq_iff_eq.mp hd

end OMA.A007377DecimalDigits

theorem OMA.solution : OMA.R_oeis_a007377_R1_H1_R1.H2 :=
  OMA.A007377DecimalDigits.solve
