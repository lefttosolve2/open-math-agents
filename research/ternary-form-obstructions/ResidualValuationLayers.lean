import ResidualPrimePool

namespace TernaryObstructions

/-- An odd prime valuation cannot terminate at any even layer of the congruence
tower. Taking t=0 gives the root congruence, and t=1 excludes valuation two. -/
theorem odd_valuation_lifts_even_layer {p a n : ℕ} (pp : p.Prime) (fits : a≤n)
    (h : Odd (padicValNat p (n-a))) (t : ℕ) (hit : n ≡ a [MOD p^(2*t)]) :
    n ≡ a [MOD p^(2*t+1)] := by
  have nz : n-a ≠ 0 := by rintro z; simp [z,padicValNat_zero_right] at h
  have low : 2*t ≤ (n-a).factorization p :=
    (pp.pow_dvd_iff_le_factorization nz).mp ((Nat.modEq_iff_dvd' fits).mp hit.symm)
  rw [← Nat.factorization_def _ pp] at h
  obtain ⟨j,hj⟩ := h
  exact ((Nat.modEq_iff_dvd' fits).mpr ((pp.pow_dvd_iff_le_factorization nz).mpr (by omega))).symm

/-- The first 21 odd choices of z each meet at least two primes, even if the
test at 3 discards the class of differences having valuation exactly two. -/
theorem local_obstruction_rows {n : ℕ} {P : Finset ℕ} (large : 210125 ≤ n)
    (double : DoublyObstructs n P) (i : ℕ) (hi : i < 21) :
    2 ≤ (P.filter fun p => n%p = 125*(2*i+1)^2%p ∧
      (p≠3 ∨ n%9 ≠ 125*(2*i+1)^2%9 ∨ n%27 = 125*(2*i+1)^2%27)).card := by
  let a := 125*(2*i+1)^2
  have fit : a≤n := (Nat.mul_le_mul_left 125 (Nat.pow_le_pow_left
    (show 2*i+1≤41 by omega) 2)).trans large
  obtain ⟨p,hp,q,hq,ne,op,oq⟩ := double.2 (2*i+1) ⟨i,rfl⟩ fit
  have mem (p) (hp : p∈P) (o : Odd (padicValNat p (n-a))) :
      p∈P.filter fun p => n%p = a%p ∧ (p≠3 ∨ n%9≠a%9 ∨ n%27=a%27) := by
    apply Finset.mem_filter.mpr
    refine ⟨hp,?_,?_⟩
    · have one := odd_valuation_lifts_even_layer (double.1 p hp).1 fit o 0 (by change n%1=a%1; omega)
      simpa [Nat.ModEq] using one
    · by_cases neq : p≠3
      · exact Or.inl neq
      · have eq : p=3 := by omega
        subst p
        by_cases hit : n%9=a%9
        · exact Or.inr (Or.inr (odd_valuation_lifts_even_layer Nat.prime_three fit o 1 hit))
        · exact Or.inr (Or.inl hit)
  exact Finset.one_lt_card.mpr ⟨p,mem p hp op,q,mem q hq oq,ne⟩

end TernaryObstructions
