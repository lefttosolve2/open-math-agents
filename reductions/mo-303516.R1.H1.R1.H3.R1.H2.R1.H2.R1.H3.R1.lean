import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
# A shared factor of fifteen
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

For m < 16φ(m), every m with 15 dividing both m and φ(m)
admits a witness. H2 retains exactly the complementary cases
of the current problem.
-/

namespace OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop := ∀ m : ℕ, m < 16*m.totient → 15 ∣ m → 15 ∣ m.totient →
    ∃ n : ℕ, 0 < n ∧ (m+n) ∣ m.totient*n.totient

def H2 : Prop := ∀ m : ℕ, 42 < m → Odd m → 3 ≤ m.primeFactors.card →
    8*m.totient ≤ m → (m < 16*m.totient → 15 ∣ m → ¬ 15 ∣ m.totient) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p^(k+1) ∣ m → p ∣ m.totient →
      2*(p^(k+1)).totient*m.totient ≤ m) →
    (∀ p ∈ (m + m.totient).primeFactors, (p-1)*m.totient ≤ m) →
    (∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m) →
    (∀ d : ℕ, d ∣ m → d ∣ d.totient * m.totient → d.totient * m.totient ≤ m) →
    (∀ s : ℕ, s ∣ m.totient * (m + 1) → m < s → ¬ (s - m).Prime) →
    ∃ n : ℕ, 0 < n ∧ ¬ n.Prime ∧ (m+n) ∣ m.totient * n.totient

open private OMA.R_mo_303516_R1.prime_witness from OMAReductions.R_mo_303516_R1

theorem main : H1 → H2 → OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro shared rest m hm ho many lo limit first second hd hs
  by_cases no : m < 16*m.totient → 15 ∣ m → ¬ 15 ∣ m.totient
  · exact rest m hm ho many lo no limit first second hd hs
  push Not at no
  obtain ⟨lt,dm,df⟩ := no
  obtain ⟨n,hn,dv⟩ := shared m lt dm df
  refine ⟨n,hn,?_,dv⟩
  intro prime
  have raw := (OMA.R_mo_303516_R1.prime_witness prime).mp dv
  exact hs (m+n) raw (by omega) (by simpa using prime)

end OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
