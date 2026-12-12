import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
# At least three distinct supporting primes
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

Suppose m = dx and φ(d)φ(m) = 2dt. For x odd and t divisible
by both 8 and φ(d), assume 3 divides either d or t. Failure
below x = 4t forces at least three distinct primes dividing
d but not t.

For instance, let m be odd and suppose d divides both m and
φ(m). If 8 divides φ(d) and 3 divides dφ(d), then
t = φ(d)φ(m)/(2d) satisfies the divisibility conditions. So whenever at most two primes
of d fail to divide φ(d), the bound m < 2φ(d)φ(m) suffices.
For distinct primes p,q greater than 3 this includes every
d = 9pq. It includes d = 3pq if p or q is 1 modulo 3 or if
one divides the other minus 1.
-/

namespace OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ m d x t : ℕ,
    m=d*x → d*(2*t)=d.totient*m.totient → Odd x → 8 ∣ t → (3 ∣ d ∨ 3 ∣ t) →
    d.totient ∣ t → (d.primeFactors.filter (fun p => ¬ p ∣ t)).card ≤ 2 →
    x < 4*t → ∃ n : ℕ, 0 < n ∧ (m+n) ∣ m.totient*n.totient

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
    (∀ d x t : ℕ,
      m=d*x → d*(2*t)=d.totient*m.totient → Odd x → 8 ∣ t → (3 ∣ d ∨ 3 ∣ t) →
      d.totient ∣ t → (d.primeFactors.filter (fun p => ¬ p ∣ t)).card ≤ 2 → 4*t ≤ x) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p^(k+1) ∣ m → p ∣ m.totient →
      2*(p^(k+1)).totient*m.totient ≤ m) →
    (∀ p ∈ (m + m.totient).primeFactors, (p-1)*m.totient ≤ m) →
    (∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m) →
    (∀ d : ℕ, d ∣ m → d ∣ d.totient * m.totient → d.totient * m.totient ≤ m) →
    (∀ s : ℕ, s ∣ m.totient * (m + 1) → m < s → ¬ (s - m).Prime) →
    ∃ n : ℕ, 0 < n ∧ ¬ n.Prime ∧ (m+n) ∣ m.totient * n.totient

open private OMA.R_mo_303516_R1.prime_witness from OMAReductions.R_mo_303516_R1

theorem main : H1 → H2 → OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro good rest m hm ho many lo fifteen triple pairs modular limit first second hd hs
  by_contra none
  apply none
  refine rest m hm ho many lo fifteen triple pairs modular ?_ limit first second hd hs
  intro d x t eq scale odd eight three phi few
  by_contra! lt
  apply none
  obtain ⟨n,hn,test⟩ := good m d x t eq scale odd eight three phi few lt
  refine ⟨n,hn,?_,test⟩
  intro prime
  have raw := (OMA.R_mo_303516_R1.prime_witness prime).mp test
  exact hs (m+n) raw (by omega) (by simpa using prime)

end OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
