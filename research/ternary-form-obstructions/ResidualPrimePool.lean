import ResidualObstructions
import ObstructionPrimes

namespace TernaryObstructions

/-- All inert primes actually occurring to odd valuation in an eligible residual.
The third coordinate ranges over the finite interval up to the square root. -/
def oddValuationPrimes (n : ℕ) : Finset ℕ :=
  (Nat.primesLE n).filter fun p => p%4=3 ∧
    ∃ z : Fin ((n/125).sqrt+1), Odd z.val ∧ Odd (padicValNat p (n-125*z.val^2))

private theorem primeFactor_of_odd_valuation {p m : ℕ} (pp : p.Prime) (h : Odd (padicValNat p m)) :
    p∈m.primeFactors := by
  apply Nat.mem_primeFactors.mpr
  refine ⟨pp,?_,?_⟩
  · by_contra no
    simp [padicValNat.eq_zero_of_not_dvd no] at h
  · rintro rfl
    simp [padicValNat_zero_right] at h

theorem mem_oddValuationPrimes {n p : ℕ} : p∈oddValuationPrimes n ↔
    p.Prime ∧ p%4=3 ∧ ∃ z : ℕ, Odd z ∧ 125*z^2≤n ∧ Odd (padicValNat p (n-125*z^2)) := by
  rw [oddValuationPrimes,Finset.mem_filter]
  constructor
  · rintro ⟨hp,mod4,z,odd,occurs⟩
    have le : z.val ≤ (n/125).sqrt := by have := z.isLt; omega
    have square := Nat.le_sqrt.mp le
    exact ⟨Nat.prime_of_mem_primesLE hp,mod4,z,odd,
      by simpa only [pow_two,mul_comm] using (Nat.le_div_iff_mul_le (by decide : 0<125)).mp square,
      occurs⟩
  · rintro ⟨pp,mod4,z,odd,fit,occurs⟩
    have factor := primeFactor_of_odd_valuation pp occurs
    have ple := (Nat.le_of_mem_primeFactors factor).trans (Nat.sub_le ..)
    have square : z*z ≤ n/125 := (Nat.le_div_iff_mul_le (by decide : 0<125)).mpr
      (by simpa only [pow_two,mul_comm 125] using fit)
    refine ⟨Nat.mem_primesLE.mpr ⟨ple,pp⟩,mod4,⟨z,Nat.lt_succ_of_le (Nat.le_sqrt.mpr square)⟩,odd,occurs⟩

/-- The finite pool of actual odd-valuation primes obstructs every eligible
third coordinate in at least two distinct ways, exactly in the exceptional case. -/
theorem doubly_obstructs_iff_nonrepresentation {n : ℕ} (hn : n%8=7) :
    DoublyObstructs n (oddValuationPrimes n) ↔ ¬∃ x y z : ℕ, n=x^2+y^2+125*z^2 := by
  constructor
  · intro h
    apply (nonrepresentation_iff_odd_obstructions hn).2
    intro z odd fit
    obtain ⟨p,hp,_,_,_,op,_⟩ := h.2 z odd fit
    obtain ⟨pp,mod4,_⟩ := mem_oddValuationPrimes.mp hp
    exact ⟨p,primeFactor_of_odd_valuation pp op,mod4,op⟩
  · intro bad
    refine ⟨fun p hp => ⟨(mem_oddValuationPrimes.mp hp).1,(mem_oddValuationPrimes.mp hp).2.1⟩,?_⟩
    intro z odd fit
    obtain ⟨p,hp,q,hq,ne,p3,q3,op,oq⟩ := two_residual_obstructions hn bad odd fit
    exact ⟨p,mem_oddValuationPrimes.mpr ⟨Nat.prime_of_mem_primeFactors hp,p3,z,odd,fit,op⟩,
      q,mem_oddValuationPrimes.mpr ⟨Nat.prime_of_mem_primeFactors hq,q3,z,odd,fit,oq⟩,ne,op,oq⟩

/-- An exceptional number bounds below the number of distinct primes that
actually occur in its eligible residuals. -/
theorem nonrepresentation_size_bounds {n : ℕ} (hn : n%8=7)
    (bad : ¬∃ x y z : ℕ, n=x^2+y^2+125*z^2) :
    n < 125*((2*(oddValuationPrimes n).card+1)*primorial ((oddValuationPrimes n).card+1))^2 ∧
    n < 8000*64^(oddValuationPrimes n).card := by
  have obstruction := (doubly_obstructs_iff_nonrepresentation hn).2 bad
  exact ⟨doubly_obstructs_size obstruction,doubly_obstructs_exp obstruction⟩

end TernaryObstructions
