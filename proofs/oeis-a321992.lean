import OMAStatements.S_oeis_a321992

-- Problem: A321992, Ordowski's strong conjecture a(n) < A014664(n)^2 fails at n = 2.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! prime(2) = 3. The primes q ≠ 3 with 2^(q-1) ≡ 1 (mod 3) are the odd primes other than 3, the
least of which is 5, so a(2) = 5; and 2 has order 2 modulo 3, so A014664(2)^2 = 4 < 5. -/

namespace OMA_A321992_Proof

open OMA.S_oeis_a321992

theorem p2 : prime 2 = 3 := Nat.nth_prime_one_eq_three

theorem a2 : a 2 = 5 := by
  unfold a
  rw [p2]
  have h5 : 5 ∈ {q : ℕ | q.Prime ∧ q ≠ 3 ∧ 2 ^ (q - 1) ≡ 1 [MOD 3]} :=
    ⟨by norm_num, by norm_num, by decide⟩
  have hlt : ∀ q < 5, q ∉ {q : ℕ | q.Prime ∧ q ≠ 3 ∧ 2 ^ (q - 1) ≡ 1 [MOD 3]} := by
    intro q hq hmem
    obtain ⟨hp, hne, hmod⟩ := hmem
    interval_cases q
    · norm_num at hp
    · norm_num at hp
    · revert hmod
      decide
    · exact hne rfl
    · norm_num at hp
  apply le_antisymm (Nat.sInf_le h5)
  by_contra hc
  push_neg at hc
  exact hlt _ hc (Nat.sInf_mem ⟨5, h5⟩)

theorem o2 : A014664 2 = 2 := by
  unfold A014664
  rw [p2]
  rw [orderOf_eq_iff (by norm_num)]
  decide

end OMA_A321992_Proof

open OMA.S_oeis_a321992 OMA_A321992_Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321992.main) := by
  intro h
  have h2 := h 2 (le_refl 2)
  rw [a2, o2] at h2
  norm_num at h2
