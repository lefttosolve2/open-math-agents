import OMAReductions.R_oeis_a060318_R1_H1_R1

/-! The allowed exponent residues force a digit two in a fixed ternary suffix. -/

namespace OMA.A060318Suffix2

private def checked (rs : List ℕ) : Bool :=
  rs.all fun r => (List.range 6).any fun i =>
    ((2 ^ r - 1) % 729) / 3 ^ i % 3 == 2

private theorem pow_mod (n : ℕ) : 2 ^ n ≡ 2 ^ (n % 486) [MOD 729] := by
  have hper : 2 ^ 486 ≡ 1 [MOD 729] := by decide +kernel
  have h := (hper.pow (n / 486)).mul_right (2 ^ (n % 486))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at h
  exact h

private theorem suffix_eq (n : ℕ) :
    (2 ^ n - 1) % 729 = (2 ^ (n % 486) - 1) % 729 := by
  have lo : 1 ≤ (2 : ℕ) ^ n := Nat.succ_le_iff.mpr (by positivity)
  have hi : 1 ≤ (2 : ℕ) ^ (n % 486) := Nat.succ_le_iff.mpr (by positivity)
  exact (pow_mod n).sub lo hi Nat.ModEq.rfl

private theorem digit_mem (n i : ℕ) (h : n / 3 ^ i % 3 = 2) : 2 ∈ Nat.digits 3 n := by
  have hval : (Nat.digits 3 n).getD i 0 = 2 := (Nat.getD_digits n i (by decide)).trans h
  by_cases hi : i < (Nat.digits 3 n).length
  · rw [List.getD_eq_getElem _ _ hi] at hval
    rw [← hval]
    exact List.getElem_mem hi
  · rw [List.getD_eq_getElem?_getD, getElem?_neg (Nat.digits 3 n) i hi] at hval
    simp at hval

private theorem digit_from_suffix (n i : ℕ) (hi : i < 6) :
    (n % 729) / 3 ^ i % 3 = n / 3 ^ i % 3 := by
  interval_cases i <;> norm_num <;> omega

private theorem table : checked [
  17, 67, 71, 103, 113, 131, 163, 167, 185, 271, 323, 361, 377, 445, 469, 481] = true := by
  decide +kernel

theorem solve : OMA.R_oeis_a060318_R1_H1_R1.H2 := by
  intro n _ _ _ h
  obtain ⟨i, hi, hd⟩ := List.any_eq_true.mp (List.all_eq_true.mp table _ h)
  apply digit_mem (i := i)
  rw [← digit_from_suffix _ _ (List.mem_range.mp hi), suffix_eq]
  exact beq_iff_eq.mp hd

end OMA.A060318Suffix2

theorem OMA.solution : OMA.R_oeis_a060318_R1_H1_R1.H2 := OMA.A060318Suffix2.solve
