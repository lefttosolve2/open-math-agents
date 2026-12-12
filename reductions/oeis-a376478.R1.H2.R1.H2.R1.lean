import OMAReductions.R_oeis_a376478_R1_H2_R1

/-!
For a squarefree cofactor with two primes q and r, the proper divisors are
1, q and r. The resulting equation factors using B = 3^(a+1)-1.
For the general two-prime factorization see M. Alekseyev, section 3.1,
https://arxiv.org/html/2601.17832v1#S3.SS1.
Credit: @Tina-Sprant
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace OMA.R_oeis_a376478_R1_H2_R1_H2_R1

def H1 : Prop := ∀ B q r : ℕ, B % 3 = 2 → B < q → B < r →
    q.Prime → r.Prime → q ≠ 3 → r ≠ 3 → B*(1+q+r)+1 ≠ q*r

def H2 : Prop := ∀ a m : ℕ, 0 < a → 1 < m → Odd m → ¬ 3 ∣ m →
    2 ≤ m.primeFactors.card → (∀ p ∈ m.primeFactors, 3*3^a < p) →
    (∀ q r : ℕ, q.Prime → r.Prime → q ≠ r → m ≠ q*r) →
    (3*3^a-1)*(∑ d ∈ m.properDivisors, d) + 1 ≠ m

private theorem semiprime_sum {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) :
    (∑ d ∈ (q*r).properDivisors, d) = 1+q+r := by
  have positive := Nat.mul_pos hq.pos hr.pos
  have prime_sum {p : ℕ} (hp : p.Prime) : σ 1 p = p+1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (sigma_one_apply_prime_pow (i := 1) hp)
  have full : σ 1 (q*r) = (q+1)*(r+1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes hq hr).mpr hne),
      prime_sum hq, prime_sum hr]
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors positive.ne',
    sum_insert Nat.self_notMem_properDivisors] at full
  nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a376478_R1_H2_R1.H2 := by
  intro noPair rest a m ha hm odd h3 hcard hlarge
  by_cases other : ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r → m ≠ q*r
  · exact rest a m ha hm odd h3 hcard hlarge other
  push_neg at other
  obtain ⟨q,r,hq,hr,hne,hmqr⟩ := other
  subst m
  have qdiv : q ∣ q*r := dvd_mul_right _ _
  have rdiv : r ∣ q*r := dvd_mul_left _ _
  have nq : q ≠ 3 := by rintro rfl; exact h3 qdiv
  have nr : r ≠ 3 := by rintro rfl; exact h3 rdiv
  have qlo := hlarge q (Nat.mem_primeFactors.mpr ⟨hq,qdiv,by positivity⟩)
  have rlo := hlarge r (Nat.mem_primeFactors.mpr ⟨hr,rdiv,by positivity⟩)
  have positive : 0 < 3^a := by positivity
  rw [semiprime_sum hq hr hne]
  exact noPair _ q r (by omega) (by omega) (by omega) hq hr nq nr

end OMA.R_oeis_a376478_R1_H2_R1_H2_R1
