import OMAReductions.R_oeis_a248189_R1

/-!
Adding powers of p to an input of the divisor-sum function leaves
its p-adic valuation unchanged. A common p-power in a witness pair
must therefore be supported by the divisor sum after division by
that common power.
-/

namespace OMA.R_oeis_a248189_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  (∀ p k a b : ℕ, p.Prime → 0 < a → 0 < b →
    (p^k*a)*(p^k*b) ∣ sigma 1 ((p^k*a)^2+(p^k*b)^2) →
    p^(2*k+(a*b).factorization p) ∣ sigma 1 (a^2+b^2)) ∧
  ∀ p k : ℕ, p.Prime → 0 < k →
    ¬ p^k*p^k ∣ sigma 1 ((p^k)^2+(p^k)^2)

def H2 : Prop :=
  ∀ n : ℕ, 15 < n → ∃ m : ℕ, 0 < m ∧ m*n ∣ sigma 1 (m^2+n^2) ∧
    ∀ p k : ℕ, p.Prime → p^k ∣ m → p^k ∣ n →
      p^(2*k+((m/p^k)*(n/p^k)).factorization p) ∣
        sigma 1 ((m/p^k)^2+(n/p^k)^2)

theorem complete_filter (h1 : H1) (h : OMA.R_oeis_a248189_R1.H2) : H2 := by
  intro n hn
  obtain ⟨m,hm,hw⟩ := h n hn
  refine ⟨m,hm,hw,?_⟩
  intro p k hp hpm hpn
  have hmEq : p^k*(m/p^k) = m := Nat.mul_div_cancel' hpm
  have hnEq : p^k*(n/p^k) = n := Nat.mul_div_cancel' hpn
  have ha : 0 < m/p^k := Nat.div_pos (Nat.le_of_dvd hm hpm) (pow_pos hp.pos _)
  have hn0 : 0 < n := by omega
  have hb : 0 < n/p^k := Nat.div_pos (Nat.le_of_dvd hn0 hpn) (pow_pos hp.pos _)
  apply h1.1 p k (m/p^k) (n/p^k) hp ha hb
  rwa [hmEq,hnEq]

theorem main : H1 → H2 → OMA.R_oeis_a248189_R1.H2 := by
  intro _ h2 n hn
  obtain ⟨m,hm,hw,_⟩ := h2 n hn
  exact ⟨m,hm,hw⟩

end OMA.R_oeis_a248189_R1_H2_R1
