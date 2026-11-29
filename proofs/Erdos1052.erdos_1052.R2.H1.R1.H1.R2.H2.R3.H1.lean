import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R3

-- Proof of Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R3.H1
-- Credit: @hambone230

open scoped BigOperators

private lemma gcd_mul_eq_mul_gcd {a b k : ℕ} (hab : Nat.Coprime a b) :
    Nat.gcd (a * b) k = Nat.gcd a k * Nat.gcd b k := by
  apply Nat.dvd_antisymm
  · have h1 : Nat.gcd (a * b) k ∣
        Nat.gcd (Nat.gcd (a * b) k) a * Nat.gcd (Nat.gcd (a * b) k) b :=
      Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_left (a * b) k)
    refine h1.trans (Nat.mul_dvd_mul ?_ ?_)
    · exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  · have hcop : Nat.Coprime (Nat.gcd a k) (Nat.gcd b k) :=
      (hab.coprime_dvd_left (Nat.gcd_dvd_left a k)).coprime_dvd_right (Nat.gcd_dvd_left b k)
    exact hcop.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a k) b) (Nat.gcd_dvd_right a k))
      (Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left b k) a) (Nat.gcd_dvd_right b k))

private lemma gcd_prod_eq_prod_gcd {s : Finset ℕ} {f : ℕ → ℕ} {Q : ℕ}
    (hcop : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Nat.Coprime (f p) (f q)) :
    Nat.gcd (∏ p ∈ s, f p) Q = ∏ p ∈ s, Nat.gcd (f p) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (f a) (∏ p ∈ s, f p) :=
      Nat.Coprime.prod_right fun p hp =>
        hcop a (Finset.mem_insert_self a s) p (Finset.mem_insert_of_mem hp) (fun h => ha (h ▸ hp))
    rw [gcd_mul_eq_mul_gcd hcop_a]
    congr 1
    exact ih fun p hp q hq hpq =>
      hcop p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq) hpq

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R3.H1 := by
  intro n Q
  refine gcd_prod_eq_prod_gcd fun p hp q hq hpq => ?_
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hq' : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  exact ((Nat.coprime_primes hp' hq').mpr hpq).pow _ _
