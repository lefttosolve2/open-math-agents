import OMAStatements.S_oeis_a108317

open OMA.S_oeis_a108317 in
theorem OMA.solution : type_of% @OMA.S_oeis_a108317.main := by
  intro n hn
  have test : ∃ d : ℕ, 1 < d ∧ d < n+1 ∧ (n+1)%d = 0 ∧ (10 ^ (Nat.digits 10 n).length)%d = 1 := by
    fin_cases hn <;> first | exact ⟨3,by decide⟩ | exact ⟨11,by decide⟩
  obtain ⟨d,hd,hdn,hn,hb⟩ := test
  let b := 10 ^ (Nat.digits 10 n).length
  have stepEq (k : ℕ) : repeatDigits n (k+1) = n + b*repeatDigits n k := by
    simp [repeatDigits,List.replicate_succ,Nat.ofDigits_append,Nat.ofDigits_digits,b]
  have cong (k : ℕ) : (repeatDigits n k + k)%d = 0 := by
    induction k with
    | zero => simp [repeatDigits]
    | succ k ih =>
      have eb : b ≡ 1 [MOD d] := by simpa [Nat.ModEq,b,Nat.mod_eq_of_lt hd] using hb
      have eq : n+b*repeatDigits n k+(k+1) ≡ (n+1)+(repeatDigits n k+k) [MOD d] := by
        have hh := (eb.mul_right (repeatDigits n k)).add_left (n+k+1)
        simpa [add_assoc,add_left_comm,add_comm] using hh
      rw [stepEq,eq,Nat.add_mod,hn,ih]; simp
  intro k hk hp
  have dv : d ∣ repeatDigits n k + k := Nat.dvd_of_mod_eq_zero (cong k)
  have e := (Nat.dvd_prime hp).mp dv
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [stepEq] at e
  omega
