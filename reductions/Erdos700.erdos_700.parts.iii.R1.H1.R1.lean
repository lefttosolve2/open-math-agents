import OMAReductions.R_Erdos700_erdos_700_parts_iii_R1

-- Reduction Erdos700.erdos_700.parts.iii.R1.H1.R1 of step Erdos700.erdos_700.parts.iii.R1.H1
-- Credit: @MacChan1203

namespace OMA.R_Erdos700_erdos_700_parts_iii_R1_H1_R1

open Erdos700

/-!
Write w for the number of distinct prime factors of n. The split separates
growth of w from a simultaneous digit problem involving only natural numbers.
In the latter, one index k must work for every prime dividing the chosen d.
The index can be on either side of n / 2. We prove the transfer from digits
to a bound on f unconditionally, even without squarefreeness.
-/

/-- On the flat squarefree range a power of w dominates the requested scale. -/
def H1 : Prop :=
  ∀ A : ℝ, 1 < A → ∃ r : ℕ, ∀ n : ℕ, ¬ n.Prime → 1 < n → Squarefree n →
    (Q n : ℝ) < Real.log n ^ A → Real.log n ^ A ≤ (n.primeFactors.card : ℝ) ^ r

/-- Find a sufficiently large divisor and one common base-p digit submask.
The only size parameter is the number of distinct prime factors. -/
def H2 : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, ¬ n.Prime → 1 < n → Squarefree n →
    Q n ≤ n.primeFactors.card ^ r →
    ∃ d k : ℕ, d ∣ n ∧ n.primeFactors.card ^ r ≤ M * d ∧ 1 < k ∧ k + 1 < n ∧
      ∀ p : ℕ, p.Prime → p ∣ d → ∀ i : ℕ, k / p ^ i % p ≤ n / p ^ i % p

/-- Lucas gives nonvanishing when every digit fits. -/
lemma avoids_prime {n k p : ℕ} (hp : p.Prime) (hk : k ≤ n)
    (digits : ∀ i : ℕ, k / p ^ i % p ≤ n / p ^ i % p) :
    ¬ p ∣ n.choose k := by
  letI : Fact p.Prime := ⟨hp⟩
  have hn : n < p ^ n := Nat.lt_pow_self hp.one_lt
  have h := Choose.choose_modEq_prod_range_choose_nat hn (hk.trans_lt hn)
  intro bad
  obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp ((h.dvd_iff dvd_rfl).mp bad)
  have hd : p ∣ (n / p ^ i % p).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial (digits i)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hi _) _
  exact (Nat.mod_lt _ hp.pos).not_ge (hp.dvd_factorial.mp hd)

/-- The saving is the whole divisor, including all its prime powers. -/
lemma digit_saving {n d k : ℕ} (hn : 1 < n) (hd : d ∣ n)
    (hl : 1 < k) (hu : k + 1 < n)
    (digits : ∀ p : ℕ, p.Prime → p ∣ d → ∀ i : ℕ, k / p ^ i % p ≤ n / p ^ i % p) :
    f n * d ≤ n := by
  have hf : f n ≤ Nat.gcd n (n.choose k) := by
    by_cases h : k ≤ n / 2
    · exact f_le n k hl h
    · have h' := f_le n (n-k) (by omega) (by omega)
      rwa [Nat.choose_symm (by omega : k ≤ n)] at h'
  have co : Nat.Coprime (Nat.gcd n (n.choose k)) d := by
    by_contra h
    obtain ⟨p, hp, hpg, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact avoids_prime hp (by omega : k ≤ n) (digits p hp hpd)
      (hpg.trans (Nat.gcd_dvd_right _ _))
  exact (Nat.mul_le_mul_right d hf).trans (Nat.le_of_dvd (by omega)
    (co.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) hd))

theorem main : H1 → H2 → OMA.R_Erdos700_erdos_700_parts_iii_R1.H1 := by
  intro growth masks A hA
  obtain ⟨r, hr⟩ := growth A hA
  obtain ⟨M, hM, hm⟩ := masks r
  refine ⟨M, by exact_mod_cast hM, ?_⟩
  intro n hnp hn hsf hflat
  have hw := hr n hnp hn hsf hflat
  have hq : Q n ≤ n.primeFactors.card ^ r := by
    exact_mod_cast (hflat.le.trans hw)
  obtain ⟨d,k,hd,hs,hl,hu,hk⟩ := hm n hnp hn hsf hq
  have hmul : f n * n.primeFactors.card ^ r ≤ M * n :=
    calc
      _ ≤ f n * (M * d) := Nat.mul_le_mul_left _ hs
      _ = M * (f n * d) := by ac_rfl
      _ ≤ M * n := Nat.mul_le_mul_left _ (digit_saving hn hd hl hu hk)
  have hlog := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlog A)).mpr
  exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (f n : ℝ))).trans
    (by exact_mod_cast hmul)

end OMA.R_Erdos700_erdos_700_parts_iii_R1_H1_R1
