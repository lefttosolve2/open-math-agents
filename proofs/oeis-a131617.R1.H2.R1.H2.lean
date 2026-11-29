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

private theorem mod_digit (n i : ℕ) (h : i < 4) :
    (n % 10000) / 10 ^ i % 10 = n / 10 ^ i % 10 := by
  interval_cases i <;> norm_num <;> omega


private theorem table : checked 10000 4 [46, 69, 70, 78, 79, 83, 84, 109, 119, 125, 148, 159, 160, 161, 175, 176, 192, 193, 194, 210, 211, 212, 221, 222, 232, 242, 243, 247, 268, 331, 336, 337, 364, 365, 373, 385, 386, 387, 390, 435, 458, 474, 477, 480] = true := by
  decide +kernel

theorem solve : OMA.R_oeis_a131617_R1_H2_R1.H2 := by
  intro j _ h
  obtain ⟨i, hi, hd⟩ := List.any_eq_true.mp (List.all_eq_true.mp table _ h)
  have hmod : 3 ^ j % 10000 = 3 ^ (j % 500) % 10000 :=
    pow_mod j 500 10000 (by decide +kernel)
  apply digit_mem (i := i)
  rw [← mod_digit _ _ (List.mem_range.mp hi), hmod]
  exact beq_iff_eq.mp hd

end OMA.A131617DecimalDigits

theorem OMA.solution : OMA.R_oeis_a131617_R1_H2_R1.H2 :=
  OMA.A131617DecimalDigits.solve
