import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-!
# A congruence criterion for arbitrary divisors
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

Put m = dx and φ(d)φ(m) = dy. When x is odd and y even,
a counterexample below x = 2y forces both x+y and 2y−x to
be supported on primes dividing d but not y. Their sum 3y
then rules out any modulus in H1.

For example take an odd m with 105 dividing both m and φ(m).
Then y = 48φ(m)/105 is a multiple of 48. The only possible
supporting primes are 5 and 7. Modulo 24 they generate the
classes 1,5,7,11, no two of which sum to zero. This gives a
witness whenever m < 96φ(m).
-/

namespace OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ m d x y r : ℕ, ∀ S : Finset ℕ,
    m=d*x → d*y=d.totient*m.totient → Odd x → 2 ∣ y →
    r ∣ 3*y → 1%r ∈ S →
    (∀ a ∈ S, ∀ b ∈ S, (a*b)%r ∈ S ∧ ¬ r ∣ a+b) →
    (∀ p : ℕ, p.Prime → p ∣ d → ¬ p ∣ y → p%r ∈ S) →
    x < 2*y → ∃ n : ℕ, 0 < n ∧ (m+n) ∣ m.totient*n.totient

def H2 : Prop := ∀ m : ℕ, 42 < m → Odd m → 3 ≤ m.primeFactors.card →
    8*m.totient ≤ m → (m < 16*m.totient → 15 ∣ m → ¬ 15 ∣ m.totient) →
    (∀ p : ℕ, p.Prime → 7 ≤ p → 3*p ∣ m → 3*p ∣ m.totient → 4*(p-1)*m.totient ≤ m) →
    (∀ p q : ℕ, p.Prime → q.Prime → 5 ≤ p → p < q → p*q ∣ m → p*q ∣ m.totient →
      2*((p-1)*(q-1))*m.totient ≤ m) →
    (∀ d x y r : ℕ, ∀ S : Finset ℕ,
      m=d*x → d*y=d.totient*m.totient → Odd x → 2 ∣ y →
      r ∣ 3*y → 1%r ∈ S →
      (∀ a ∈ S, ∀ b ∈ S, (a*b)%r ∈ S ∧ ¬ r ∣ a+b) →
      (∀ p : ℕ, p.Prime → p ∣ d → ¬ p ∣ y → p%r ∈ S) → 2*y ≤ x) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p^(k+1) ∣ m → p ∣ m.totient →
      2*(p^(k+1)).totient*m.totient ≤ m) →
    (∀ p ∈ (m + m.totient).primeFactors, (p-1)*m.totient ≤ m) →
    (∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m) →
    (∀ d : ℕ, d ∣ m → d ∣ d.totient * m.totient → d.totient * m.totient ≤ m) →
    (∀ s : ℕ, s ∣ m.totient * (m + 1) → m < s → ¬ (s - m).Prime) →
    ∃ n : ℕ, 0 < n ∧ ¬ n.Prime ∧ (m+n) ∣ m.totient * n.totient

open private OMA.R_mo_303516_R1.prime_witness from OMAReductions.R_mo_303516_R1

theorem main : H1 → H2 → OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro good rest m hm ho many lo fifteen triple pairs limit first second hd hs
  by_contra none
  apply none
  refine rest m hm ho many lo fifteen triple pairs ?_ limit first second hd hs
  intro d x y r S eq scale odd even dv one closed small
  by_contra! lt
  apply none
  obtain ⟨n,hn,test⟩ := good m d x y r S eq scale odd even dv one closed small lt
  refine ⟨n,hn,?_,test⟩
  intro prime
  have raw := (OMA.R_mo_303516_R1.prime_witness prime).mp test
  exact hs (m+n) raw (by omega) (by simpa using prime)

end OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
