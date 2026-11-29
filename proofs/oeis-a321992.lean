import OMAStatements.S_oeis_a321992

open OMA.S_oeis_a321992 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321992.main) := fun h => by
  have h2 := h 2 le_rfl
  rw [a, A014664, show prime 2 = 3 from Nat.nth_prime_one_eq_three,
    show orderOf (2 : ZMod 3) = 2 from orderOf_eq_prime (by decide) (by decide)] at h2
  obtain ⟨hq, hq3, hmod⟩ := Nat.sInf_mem (s := {q : ℕ | q.Prime ∧ q ≠ 3 ∧ 2 ^ (q - 1) ≡ 1 [MOD 3]})
    ⟨5, by norm_num, by norm_num, by decide⟩
  generalize (sInf _ : ℕ) = q at h2 hq hq3 hmod
  interval_cases q <;> revert hq hq3 hmod <;> decide
