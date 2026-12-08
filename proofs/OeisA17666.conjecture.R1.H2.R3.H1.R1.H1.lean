import OMAReductions.R_OeisA17666_conjecture_R1_H2_R3_H1_R1

-- Step OeisA17666.conjecture.R1.H2.R3.H1.R1.H1
-- Credit: @shingokmg
-- Method: induction over prime powers and coprime products. For an odd prime p, σ(p^n) is a sum
-- of n + 1 odd terms, so it is odd only for even n; σ is multiplicative and odd products have
-- odd factors; products of squares are squares.

namespace OMA.P_OeisA17666_R1_H2_R3_H1_R1_H1

open ArithmeticFunction

lemma geom_mod (p : ℕ) (hp : Odd p) : ∀ n : ℕ,
    (∑ i ∈ Finset.range (n + 1), p ^ i) % 2 = (n + 1) % 2 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp hp.pow]
    omega

end OMA.P_OeisA17666_R1_H2_R3_H1_R1_H1

open ArithmeticFunction OMA.P_OeisA17666_R1_H2_R3_H1_R1_H1 in
theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R3_H1_R1.H1 := by
  intro b
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ b
  · intro h; exact absurd h (by decide)
  · intro p n hp hodd hs
    rcases n with _ | n
    · exact ⟨1, by simp⟩
    have hp2 : Odd p := by
      rcases hp.eq_two_or_odd' with h | h
      · subst h
        exfalso
        have := Nat.odd_iff.mp hodd
        rw [pow_succ, Nat.mul_mod_left] at this
        omega
      · exact h
    rw [sigma_one_apply_prime_pow hp] at hs
    have hm := geom_mod p hp2 (n + 1)
    have h1 := Nat.odd_iff.mp hs
    obtain ⟨m, hm'⟩ : ∃ m, n + 1 = m + m := ⟨(n + 1) / 2, by omega⟩
    exact ⟨p ^ m, by rw [hm', pow_add]⟩
  · intro a c _ _ hac iha ihc hodd hs
    rw [isMultiplicative_sigma.map_mul_of_coprime hac] at hs
    obtain ⟨hsa, hsc⟩ := Nat.odd_mul.mp hs
    obtain ⟨hoa, hoc⟩ := Nat.odd_mul.mp hodd
    exact (iha hoa hsa).mul (ihc hoc hsc)
