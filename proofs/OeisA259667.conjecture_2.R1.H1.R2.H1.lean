import OMAReductions.R_OeisA259667_conjecture_2_R1_H1_R2

namespace OMA.A259667TernaryDigits

private def checked (modulus digits : ℕ) (rs : List ℕ) : Bool :=
  rs.all (fun r => (List.range digits).any (fun i => (4 ^ r % modulus) / 3 ^ i % 3 == 2))

private theorem pow_mod (j period modulus : ℕ) (hper : 4 ^ period ≡ 1 [MOD modulus]) :
    4 ^ j ≡ 4 ^ (j % period) [MOD modulus] := by
  have h := (hper.pow (j / period)).mul_right (4 ^ (j % period))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at h
  exact h

private theorem digit_mem (n i : ℕ) (h : n / 3 ^ i % 3 = 2) : 2 ∈ Nat.digits 3 n := by
  have hval : (Nat.digits 3 n).getD i 0 = 2 := (Nat.getD_digits n i (by decide)).trans h
  by_cases hi : i < (Nat.digits 3 n).length
  · rw [List.getD_eq_getElem _ _ hi] at hval
    rw [← hval]
    exact List.getElem_mem hi
  · rw [List.getD_eq_getElem?_getD, getElem?_neg (Nat.digits 3 n) i hi] at hval
    simp at hval

private theorem mod_digit (n i : ℕ) (h : i < 5) :
    (n % 243) / 3 ^ i % 3 = n / 3 ^ i % 3 := by
  interval_cases i <;> norm_num <;> omega


private theorem table : checked 243 5 [2, 3, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 33, 34, 35, 38, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80] = true := by
  decide +kernel

theorem solve : OMA.R_OeisA259667_conjecture_2_R1_H1_R2.H1 := by
  intro j _ _ h
  obtain ⟨i, hi, hd⟩ := List.any_eq_true.mp (List.all_eq_true.mp table _ h)
  have hmod : 4 ^ j % 243 = 4 ^ (j % 81) % 243 :=
    pow_mod j 81 243 (by decide +kernel)
  apply digit_mem (i := i)
  rw [← mod_digit _ _ (List.mem_range.mp hi), hmod]
  exact beq_iff_eq.mp hd

end OMA.A259667TernaryDigits

theorem OMA.solution : OMA.R_OeisA259667_conjecture_2_R1_H1_R2.H1 :=
  OMA.A259667TernaryDigits.solve
