import OMAReductions.R_oeis_a131617_R1_H2_R1

namespace OMA.A131617DecimalDigits

private def checked (modulus digits : ℕ) (rs : List ℕ) : Bool :=
  rs.all (fun r => (List.range digits).any (fun i => (3 ^ r % modulus) / 10 ^ i % 10 == 5))

private theorem pow_mod (j period modulus : ℕ) (hper : 3 ^ period ≡ 1 [MOD modulus]) :
    3 ^ j ≡ 3 ^ (j % period) [MOD modulus] := by
  have h := (hper.pow (j / period)).mul_right (3 ^ (j % period))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at h
  exact h

private theorem digit_mem (n i : ℕ) (h : n / 10 ^ i % 10 = 5) : 5 ∈ Nat.digits 10 n := by
  have hval : (Nat.digits 10 n).getD i 0 = 5 := (Nat.getD_digits n i (by decide)).trans h
  by_cases hi : i < (Nat.digits 10 n).length
  · rw [List.getD_eq_getElem _ _ hi] at hval
    rw [← hval]
    exact List.getElem_mem hi
  · rw [List.getD_eq_getElem?_getD, getElem?_neg (Nat.digits 10 n) i hi] at hval
    simp at hval

private theorem mod_digit (n i : ℕ) (h : i < 3) :
    (n % 1000) / 10 ^ i % 10 = n / 10 ^ i % 10 := by
  interval_cases i <;> norm_num <;> omega


private theorem table : checked 1000 3 [8, 33, 34, 55, 56, 57, 66, 67, 71] = true := by
  decide +kernel

theorem solve : OMA.R_oeis_a131617_R1_H2_R1.H1 := by
  intro j _ h
  obtain ⟨i, hi, hd⟩ := List.any_eq_true.mp (List.all_eq_true.mp table _ h)
  have hmod : 3 ^ j % 1000 = 3 ^ (j % 100) % 1000 :=
    pow_mod j 100 1000 (by decide +kernel)
  apply digit_mem (i := i)
  rw [← mod_digit _ _ (List.mem_range.mp hi), hmod]
  exact beq_iff_eq.mp hd

end OMA.A131617DecimalDigits

theorem OMA.solution : OMA.R_oeis_a131617_R1_H2_R1.H1 :=
  OMA.A131617DecimalDigits.solve
