import OMAStatements.S_oeis_a147800

open UniqueFactorizationMonoid OMA.S_oeis_a147800 in
theorem OMA.solution : type_of% @OMA.S_oeis_a147800.main := by
  intro n hn
  let s : Set ℕ := {r | ∃ m : ℕ, m.Coprime 5 ∧ m < 5^n ∧ radical (m*(5^n-m)) = r}
  change Even (sInf s)
  have hs : s.Nonempty := ⟨_, 1, by decide, Nat.one_lt_pow (by omega) (by decide), rfl⟩
  obtain ⟨m, hm, hlt, hr⟩ := Nat.sInf_mem hs
  rw [← hr]
  have hm0 : m ≠ 0 := by rintro rfl; norm_num at hm
  apply even_iff_two_dvd.mpr
  apply (dvd_radical_iff_of_irreducible (Nat.prime_iff.mp Nat.prime_two).irreducible
    (Nat.mul_ne_zero hm0 (by omega))).mpr
  rcases Nat.even_or_odd m with he | ho
  · exact (even_iff_two_dvd.mp he).mul_right _
  · exact (even_iff_two_dvd.mp (Nat.Odd.sub_odd (Odd.pow (by decide)) ho)).mul_left _
