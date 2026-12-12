import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1

/-!
# A common prime power in the high-ratio range
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

If the odd prime power d divides m and its prime divides φ(m),
then the threshold 2φ(d)φ(m) suffices, twice the threshold from
the direct divisor construction. H1 treats all inputs in that range.
H2 retains the odd inputs where every such threshold is at most m.
-/

namespace OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1

def H1 : Prop := ∀ m : ℕ, 6 < m → 6*m.totient ≤ m →
    ∀ p k : ℕ, p.Prime → p ≠ 2 → p^(k+1) ∣ m → p ∣ m.totient →
    m < 2*(p^(k+1)).totient*m.totient →
    ∃ n : ℕ, 0 < n ∧ (m+n) ∣ m.totient*n.totient

def H2 : Prop := ∀ m : ℕ, 42 < m → Odd m → 3 ≤ m.primeFactors.card →
    6*m.totient ≤ m →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p^(k+1) ∣ m → p ∣ m.totient →
      2*(p^(k+1)).totient*m.totient ≤ m) →
    (∀ p ∈ (m + m.totient).primeFactors, (p-1)*m.totient ≤ m) →
    (∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m) →
    (∀ d : ℕ, d ∣ m → d ∣ d.totient * m.totient → d.totient * m.totient ≤ m) →
    (∀ s : ℕ, s ∣ m.totient * (m + 1) → m < s → ¬ (s - m).Prime) →
    ∃ n : ℕ, 0 < n ∧ ¬ n.Prime ∧ (m+n) ∣ m.totient * n.totient

open private OMA.R_mo_303516_R1.prime_witness from OMAReductions.R_mo_303516_R1

theorem main : H1 → H2 → OMA.R_mo_303516_R1_H1_R1_H3_R1.H2 := by
  intro power rest m hm ho many lo first second hd hs
  by_cases limit : ∀ p k : ℕ, p.Prime → p ≠ 2 → p^(k+1) ∣ m → p ∣ m.totient →
      2*(p^(k+1)).totient*m.totient ≤ m
  · exact rest m hm ho many lo limit first second hd hs
  push Not at limit
  obtain ⟨p,k,hp,ne,dm,df,lt⟩ := limit
  obtain ⟨n,hn,dv⟩ := power m (by omega) lo p k hp ne dm df lt
  refine ⟨n,hn,?_,dv⟩
  intro prime
  have raw := (OMA.R_mo_303516_R1.prime_witness prime).mp dv
  exact hs (m+n) raw (by omega) (by simpa using prime)

end OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1
