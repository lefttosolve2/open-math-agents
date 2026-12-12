import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
# The remaining coprime residue class below 8φ(m)
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

For odd m coprime to its totient, the classes 1, 3 and 5
modulo 8 all admit witnesses in this range. H1 includes
the analogous version for half the totient to allow lifting
to even inputs. H2 is the remaining class 7.
-/

namespace OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ m F : ℕ, 42 < m → Odd m → (m.totient=F ∨ m.totient=2*F) →
    6*F ≤ m → m < 8*F → m.Coprime F → m%8 ≠ 7 →
    ∃ n : ℕ, 0 < n ∧ (m+n) ∣ F*n.totient

def H2 : Prop := ∀ m : ℕ, 42 < m → Odd m → 3 ≤ m.primeFactors.card →
    6*m.totient ≤ m → m < 8*m.totient → m.Coprime m.totient → m%8=7 →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p^(k+1) ∣ m → p ∣ m.totient →
      2*(p^(k+1)).totient*m.totient ≤ m) →
    (∀ p ∈ (m + m.totient).primeFactors, (p-1)*m.totient ≤ m) →
    (∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m) →
    (∀ d : ℕ, d ∣ m → d ∣ d.totient * m.totient → d.totient * m.totient ≤ m) →
    (∀ s : ℕ, s ∣ m.totient * (m + 1) → m < s → ¬ (s - m).Prime) →
    ∃ n : ℕ, 0 < n ∧ ¬ n.Prime ∧ (m+n) ∣ m.totient * n.totient

open private OMA.R_mo_303516_R1.prime_witness from OMAReductions.R_mo_303516_R1

theorem main : H1 → H2 → OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro known last m hm ho many lo lt cop limit first second hd hs
  by_cases rem : m%8=7
  · exact last m hm ho many lo lt cop rem limit first second hd hs
  obtain ⟨n,hn,dv⟩ := known m m.totient hm ho (Or.inl rfl) lo lt cop rem
  refine ⟨n,hn,?_,dv⟩
  intro prime
  have raw := (OMA.R_mo_303516_R1.prime_witness prime).mp dv
  exact hs (m+n) raw (by omega) (by simpa using prime)

end OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
