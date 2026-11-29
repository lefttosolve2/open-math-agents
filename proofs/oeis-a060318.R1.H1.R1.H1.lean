import OMAReductions.R_oeis_a060318_R1_H1_R1

/-! The allowed exponent residues force a digit two in a fixed ternary suffix. -/

namespace OMA.A060318Suffix1

private def checked (rs : List ℕ) : Bool :=
  rs.all fun r => (List.range 5).any fun i =>
    ((2 ^ r - 1) % 243) / 3 ^ i % 3 == 2

private theorem pow_mod (n : ℕ) : 2 ^ n ≡ 2 ^ (n % 162) [MOD 243] := by
  have hper : 2 ^ 162 ≡ 1 [MOD 243] := by decide +kernel
  have h := (hper.pow (n / 162)).mul_right (2 ^ (n % 162))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at h
  exact h

private theorem suffix_eq (n : ℕ) :
    (2 ^ n - 1) % 243 = (2 ^ (n % 162) - 1) % 243 := by
  have lo : 1 ≤ (2 : ℕ) ^ n := Nat.succ_le_iff.mpr (by positivity)
  have hi : 1 ≤ (2 : ℕ) ^ (n % 162) := Nat.succ_le_iff.mpr (by positivity)
  exact (pow_mod n).sub lo hi Nat.ModEq.rfl

private theorem digit_mem (n i : ℕ) (h : n / 3 ^ i % 3 = 2) : 2 ∈ Nat.digits 3 n := by
  have hval : (Nat.digits 3 n).getD i 0 = 2 := (Nat.getD_digits n i (by decide)).trans h
  by_cases hi : i < (Nat.digits 3 n).length
  · rw [List.getD_eq_getElem _ _ hi] at hval
    rw [← hval]
    exact List.getElem_mem hi
  · rw [List.getD_eq_getElem?_getD, getElem?_neg (Nat.digits 3 n) i hi] at hval
    simp at hval

private theorem digit_from_suffix (n i : ℕ) (hi : i < 5) :
    (n % 243) / 3 ^ i % 3 = n / 3 ^ i % 3 := by
  interval_cases i <;> norm_num <;> omega

private theorem table : checked [
  3, 7, 9, 11, 13, 15, 19, 21, 25, 27, 29, 31, 33, 35, 39, 41,
  43, 45, 47, 49, 51, 55, 57, 59, 61, 63, 65, 69, 73, 75, 77, 79,
  81, 83, 85, 87, 89, 91, 93, 95, 97, 99, 101, 105, 107, 111, 115, 117,
  119, 123, 125, 127, 129, 133, 135, 137, 139, 141, 143, 147, 149, 151, 153, 155,
  159] = true := by
  decide +kernel

theorem solve : OMA.R_oeis_a060318_R1_H1_R1.H1 := by
  intro n _ _ _ h
  obtain ⟨i, hi, hd⟩ := List.any_eq_true.mp (List.all_eq_true.mp table _ h)
  apply digit_mem (i := i)
  rw [← digit_from_suffix _ _ (List.mem_range.mp hi), suffix_eq]
  exact beq_iff_eq.mp hd

end OMA.A060318Suffix1

theorem OMA.solution : OMA.R_oeis_a060318_R1_H1_R1.H1 := OMA.A060318Suffix1.solve
