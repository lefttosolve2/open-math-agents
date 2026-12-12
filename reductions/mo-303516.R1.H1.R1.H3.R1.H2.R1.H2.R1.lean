import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1_H2_R1

/-!
# The shared factor three below 8φ(m)
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

By the previous step, any common prime larger than three or any
repeated factor three would already settle the interval. The next
step treats the remaining possibility of a shared factor three.
-/

namespace OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop := ∀ m : ℕ, 6 < m → 6*m.totient ≤ m → m < 8*m.totient →
    3 ∣ m → 3 ∣ m.totient → ¬ 9 ∣ m →
    ∃ n : ℕ, 0 < n ∧ (m+n) ∣ m.totient*n.totient

def H2 : Prop := ∀ m : ℕ, 42 < m → Odd m → 3 ≤ m.primeFactors.card →
    6*m.totient ≤ m → m < 8*m.totient → m.Coprime m.totient →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p^(k+1) ∣ m → p ∣ m.totient →
      2*(p^(k+1)).totient*m.totient ≤ m) →
    (∀ p ∈ (m + m.totient).primeFactors, (p-1)*m.totient ≤ m) →
    (∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m) →
    (∀ d : ℕ, d ∣ m → d ∣ d.totient * m.totient → d.totient * m.totient ≤ m) →
    (∀ s : ℕ, s ∣ m.totient * (m + 1) → m < s → ¬ (s - m).Prime) →
    ∃ n : ℕ, 0 < n ∧ ¬ n.Prime ∧ (m+n) ∣ m.totient * n.totient

def H3 : Prop := ∀ m : ℕ, 42 < m → Odd m → 3 ≤ m.primeFactors.card →
    8*m.totient ≤ m →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p^(k+1) ∣ m → p ∣ m.totient →
      2*(p^(k+1)).totient*m.totient ≤ m) →
    (∀ p ∈ (m + m.totient).primeFactors, (p-1)*m.totient ≤ m) →
    (∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m) →
    (∀ d : ℕ, d ∣ m → d ∣ d.totient * m.totient → d.totient * m.totient ≤ m) →
    (∀ s : ℕ, s ∣ m.totient * (m + 1) → m < s → ¬ (s - m).Prime) →
    ∃ n : ℕ, 0 < n ∧ ¬ n.Prime ∧ (m+n) ∣ m.totient * n.totient

open private OMA.R_mo_303516_R1.prime_witness from OMAReductions.R_mo_303516_R1

theorem main : H1 → H2 → H3 → OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro shared coprime large m hm ho many lo limit first second hd hs
  rcases lt_or_ge m (8*m.totient) with lt|ge
  · by_cases c : m.Coprime m.totient
    · exact coprime m hm ho many lo lt c limit first second hd hs
    obtain ⟨p,pr,dm,df⟩ := Nat.Prime.not_coprime_iff_dvd.mp c
    have odd : ¬ 2 ∣ p := fun d => ho.not_two_dvd_nat (d.trans dm)
    have ne : p ≠ 2 := by omega
    have bound := limit p 0 pr ne (by simpa using dm) df
    rw [pow_one,Nat.totient_prime pr] at bound
    have small : 2*(p-1)<8 := by
      by_contra! le
      exact lt.not_ge ((Nat.mul_le_mul_right _ le).trans bound)
    have low := pr.two_le
    have eq : p=3 := by omega
    subst p
    have n9 : ¬ 9 ∣ m := by
      intro d
      have bad := limit 3 1 pr ne d df
      change 2*(Nat.totient 9)*m.totient ≤ m at bad
      rw [show Nat.totient 9=6 by decide] at bad
      omega
    obtain ⟨n,hn,dv⟩ := shared m (by omega) lo lt dm df n9
    refine ⟨n,hn,?_,dv⟩
    intro prime
    have raw := (OMA.R_mo_303516_R1.prime_witness prime).mp dv
    exact hs (m+n) raw (by omega) (by simpa using prime)
  · exact large m hm ho many ge limit first second hd hs

end OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1
