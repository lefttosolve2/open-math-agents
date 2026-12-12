import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1

/-!
# A shared factor 3p, for any prime p ≥ 7
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

When both 3 and p are common divisors, the single prime
threshold 2(p−1) can be doubled to 4(p−1). The case p=5
was handled separately because one determinant vanishes
modulo 5.
-/

namespace OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop := ∀ m p : ℕ, p.Prime → 7 ≤ p → 3*p ∣ m → 3*p ∣ m.totient →
    m < 4*(p-1)*m.totient → ∃ n : ℕ, 0 < n ∧ (m+n) ∣ m.totient*n.totient

def H2 : Prop := ∀ m : ℕ, 42 < m → Odd m → 3 ≤ m.primeFactors.card →
    8*m.totient ≤ m → (m < 16*m.totient → 15 ∣ m → ¬ 15 ∣ m.totient) →
    (∀ p : ℕ, p.Prime → 7 ≤ p → 3*p ∣ m → 3*p ∣ m.totient → 4*(p-1)*m.totient ≤ m) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p^(k+1) ∣ m → p ∣ m.totient →
      2*(p^(k+1)).totient*m.totient ≤ m) →
    (∀ p ∈ (m + m.totient).primeFactors, (p-1)*m.totient ≤ m) →
    (∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m) →
    (∀ d : ℕ, d ∣ m → d ∣ d.totient * m.totient → d.totient * m.totient ≤ m) →
    (∀ s : ℕ, s ∣ m.totient * (m + 1) → m < s → ¬ (s - m).Prime) →
    ∃ n : ℕ, 0 < n ∧ ¬ n.Prime ∧ (m+n) ∣ m.totient * n.totient

open private OMA.R_mo_303516_R1.prime_witness from OMAReductions.R_mo_303516_R1

theorem main : H1 → H2 → OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro power rest m hm ho many lo fifteen limit first second hd hs
  by_cases no : ∀ p : ℕ, p.Prime → 7 ≤ p → 3*p ∣ m → 3*p ∣ m.totient →
      4*(p-1)*m.totient ≤ m
  · exact rest m hm ho many lo fifteen no limit first second hd hs
  push Not at no
  obtain ⟨p,pr,big,dm,df,lt⟩ := no
  obtain ⟨n,hn,dv⟩ := power m p pr big dm df lt
  refine ⟨n,hn,?_,dv⟩
  intro prime
  have raw := (OMA.R_mo_303516_R1.prime_witness prime).mp dv
  exact hs (m+n) raw (by omega) (by simpa using prime)

end OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
