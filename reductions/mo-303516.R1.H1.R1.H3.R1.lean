import OMAReductions.R_mo_303516_R1_H1_R1

/-!
# Odd inputs with large totient ratio
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

The main step treats the full interval 4φ(m) ≤ m < 6φ(m).
The proof handles even m by removing factors of two before
applying the same argument as for odd inputs. The residual
step retains the original hypotheses for odd m ≥ 6φ(m).
-/

namespace OMA.R_mo_303516_R1_H1_R1_H3_R1

/-- The complete intermediate interval, including even inputs. -/
def H1 : Prop := ∀ m : ℕ, 6 < m → 4*m.totient ≤ m → m < 6*m.totient →
    ∃ n : ℕ, 0 < n ∧ (m+n) ∣ m.totient*n.totient

def H2 : Prop := ∀ m : ℕ, 42 < m → Odd m → 3 ≤ m.primeFactors.card →
    6*m.totient ≤ m →
    (∀ p ∈ (m + m.totient).primeFactors, (p-1)*m.totient ≤ m) →
    (∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m) →
    (∀ d : ℕ, d ∣ m → d ∣ d.totient * m.totient → d.totient * m.totient ≤ m) →
    (∀ s : ℕ, s ∣ m.totient * (m + 1) → m < s → ¬ (s - m).Prime) →
    ∃ n : ℕ, 0 < n ∧ ¬ n.Prime ∧ (m+n) ∣ m.totient * n.totient

open private OMA.R_mo_303516_R1.prime_witness from OMAReductions.R_mo_303516_R1

theorem main : H1 → H2 → OMA.R_mo_303516_R1_H1_R1.H3 := by
  intro small large m hm ho many lo first second hd hs
  rcases lt_or_ge m (6*m.totient) with lt | ge
  · obtain ⟨n, hn, dv⟩ := small m (by omega) lo lt
    refine ⟨n, hn, ?_, dv⟩
    intro prime
    have raw := (OMA.R_mo_303516_R1.prime_witness prime).mp dv
    exact hs (m+n) raw (by omega) (by simpa using prime)
  · exact large m hm ho many ge first second hd hs

end OMA.R_mo_303516_R1_H1_R1_H3_R1
