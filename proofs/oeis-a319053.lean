import OMAStatements.S_oeis_a319053

-- Cubic step from @oh-meh (#20600). Track odd quotients by strong induction.
open OMA.S_oeis_a319053 Matrix Finset

private theorem factor (n : ℕ) (h : ¬ 3 ∣ n) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℤ, M^n = (2:ℤ)^(n-1) • B ∧ ∀ i j, Odd (B i j) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 3 => omega
    | 1 | 2 =>
      first | exact ⟨M, by decide, by simp only [Int.odd_iff]; decide⟩ | exact ⟨!![5,1;1,1], by decide, by simp only [Int.odd_iff]; decide⟩
    | n+4 =>
      obtain ⟨B,e,o⟩ := ih (n+1) (by omega) (by omega)
      refine ⟨!![4,1;1,0] * B, ?_, ?_⟩
      · rw [show n+4=3+(n+1) by omega,pow_add,e,show M^3 = (8:ℤ) • !![4,1;1,0] by decide,
          smul_mul_assoc,mul_smul_comm,smul_smul,show 3+(n+1)-1=3+(n+1-1) by omega,pow_add]
        norm_num
      · intro i j
        have x := o 0 j
        have y := o 1 j
        fin_cases i <;> simp [mul_apply,Fin.sum_univ_two,Int.odd_iff] at x y ⊢ <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a319053.main := by
  intro n _ h
  obtain ⟨B,e,o⟩ := factor n h
  unfold a
  rw [e]
  refine Eq.trans ?_ (sup_const (s := (univ : Finset (Fin 2 × Fin 2))) univ_nonempty (n-1))
  apply sup_congr rfl
  rintro ⟨i,j⟩ _
  have t := Int.odd_iff.mp (o i j)
  change padicValInt 2 ((2:ℤ)^(n-1)*B i j) = n-1
  rw [padicValInt.mul (by positivity) (by omega),padicValInt.eq_zero_of_not_dvd (z := B i j) (by norm_num; omega),
    add_zero,padicValInt,Int.natAbs_pow]
  simpa using padicValNat.prime_pow (p := 2) (n-1)
