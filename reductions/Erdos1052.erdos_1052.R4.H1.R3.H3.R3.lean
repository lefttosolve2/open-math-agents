import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3

-- Reduction Erdos1052.erdos_1052.R4.H1.R3.H3.R3 of step Erdos1052.erdos_1052.R4.H1.R3.H3
-- Credit: @tsik2011-dev

/-!
# 2-adic parity dichotomy for simple primes `p = 1 (mod 3)` in Erdős 1052

Orthogonal reduction `Erdos1052.erdos_1052.R4.H1.R3.H3.R3` of
`OMA.R_Erdos1052_erdos_1052_R4_H1_R3.H3` (orthogonal to `.R1` Cunningham chains and
`.R2` 5-adic / mod-12 split).

For every simple odd prime `p ∣ n` with `p % 3 = 1`:
1. **Even `2`-adic valuation (`Even ((1 + p).factorization 2)`):**
   Since `(1 + p) % 3 = 2` and `2 ^ (1 + p).factorization 2 % 3 = 1`, the odd part
   `ordCompl[2] (1 + p)` is `2 (mod 3)` and therefore has an odd prime factor `q % 3 = 2`.
   In `H1`, the number of such primes `p` is bounded by the total `n.factorization q` sum
   over odd primes `q % 3 = 2` dividing `n`.
2. **Odd `2`-adic valuation (`Odd ((1 + p).factorization 2)`):**
   Either `ordCompl[2] (1 + p) = 1` (forcing `3 ≤ (1 + p).factorization 2` and `1 + p = 2 ^ v`,
   a Mersenne-type prime) or `1 < ordCompl[2] (1 + p)`, in which case `balance_eq` forces an
   odd prime factor `r ∈ n.primeFactors` dividing `1 + p`.

We prove unconditionally that this splits `R4.H1.R3.H3` into:
- `H1`: the 3-adic parity transfer bound for `Even ((1 + p).factorization 2)`;
- `H2`: uniform bound on `∑ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ q % 3 = 2), n.factorization q`;
- `H3`: uniform bound on the remaining `Odd ((1 + p).factorization 2)` primes under the
  Mersenne / internal-divisor dichotomy.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3

open scoped BigOperators

lemma even_pow_two_mod_three {k : ℕ} : (2 ^ (2 * k)) % 3 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, Nat.mul_mod, ih]
    norm_num

lemma pow_mod_three_eq_one {w : ℕ} (hw : w % 3 = 1) (e : ℕ) : (w ^ e) % 3 = 1 := by
  induction e with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hw]

lemma prod_mod_three_eq_one (A : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ w ∈ A, f w % 3 = 1) :
    (∏ w ∈ A, f w) % 3 = 1 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert w A hwA ih =>
    rw [Finset.prod_insert hwA, Nat.mul_mod,
      hf w (Finset.mem_insert_self w A),
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

lemma exists_odd_prime_mod3_eq2_of_odd_mod3_eq2 {r : ℕ} (hr_odd : Odd r) (hr3 : r % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ r ∧ q % 3 = 2 := by
  by_contra hnone
  push Not at hnone
  have hr_ne0 : r ≠ 0 := by omega
  have hnot3 : ¬ 3 ∣ r := by omega
  have hnot2 : ¬ 2 ∣ r := by obtain ⟨k, rfl⟩ := hr_odd; omega
  have hmod1 : ∀ w ∈ r.primeFactors, (w ^ r.factorization w) % 3 = 1 := by
    intro w hw
    have hw_p := Nat.prime_of_mem_primeFactors hw
    have hw_d := Nat.dvd_of_mem_primeFactors hw
    have hw2 : w ≠ 2 := fun heq => hnot2 (heq ▸ hw_d)
    have hw3 : w ≠ 3 := fun heq => hnot3 (heq ▸ hw_d)
    have hw3_ne0 : w % 3 ≠ 0 := fun h0 =>
      hw3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hw_p).mp (Nat.dvd_iff_mod_eq_zero.mpr h0)).symm
    have hw3_ne2 : w % 3 ≠ 2 := fun h2 => hnone w hw_p hw2 hw_d h2
    have hw1 : w % 3 = 1 := by omega
    exact pow_mod_three_eq_one hw1 (r.factorization w)
  have hprod : (∏ w ∈ r.primeFactors, w ^ r.factorization w) % 3 = 1 :=
    prod_mod_three_eq_one r.primeFactors (fun w => w ^ r.factorization w) hmod1
  rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hr_ne0] at hprod
  omega

lemma even_val_two_has_odd_prime_mod3_eq2 {p : ℕ} (hp3 : p % 3 = 1)
    (hev : Even ((1 + p).factorization 2)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q % 3 = 2 ∧ q ∣ 1 + p := by
  let v := (1 + p).factorization 2
  let r := ordCompl[2] (1 + p)
  have hv_split : 2 ^ v * r = 1 + p := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  obtain ⟨k, hk⟩ := hev
  have hv2k : v = 2 * k := by omega
  have h2v3 : 2 ^ v % 3 = 1 := hv2k ▸ even_pow_two_mod_three
  have hr3 : r % 3 = 2 := by
    have h1p3 : (1 + p) % 3 = 2 := by omega
    have hmul : (2 ^ v * r) % 3 = 2 := hv_split ▸ h1p3
    rw [Nat.mul_mod, h2v3, one_mul, Nat.mod_mod] at hmul
    exact hmul
  have hr_odd : Odd r := Nat.not_even_iff_odd.mp fun he =>
    Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0) (even_iff_two_dvd.mp he)
  obtain ⟨q, hq, hq2, hqr, hq3⟩ := exists_odd_prime_mod3_eq2_of_odd_mod3_eq2 hr_odd hr3
  exact ⟨q, hq, hq2, hq3, hqr.trans (Nat.ordCompl_dvd (1 + p) 2)⟩

lemma odd_branch_dichotomy {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hod : Odd ((1 + p).factorization 2)) :
    (ordCompl[2] (1 + p) = 1 ∧ 3 ≤ (1 + p).factorization 2 ∧ 1 + p = 2 ^ (1 + p).factorization 2) ∨
      (1 < ordCompl[2] (1 + p) ∧ ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ 1 + p) := by
  let r := ordCompl[2] (1 + p)
  let v := (1 + p).factorization 2
  have hr_pos : 0 < r := Nat.ordCompl_pos 2 (by omega : 1 + p ≠ 0)
  by_cases hr1 : r = 1
  · left
    have hv_eq : 1 + p = 2 ^ v := by
      simpa [r, v, hr1] using (Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2).symm
    have hp3 : 3 ≤ p := by
      have hge2 := hp.two_le
      omega
    have hv_ne0 : v ≠ 0 := by
      intro hv0
      rw [hv0, pow_zero] at hv_eq
      omega
    have hv_ne1 : v ≠ 1 := by
      intro hv1
      rw [hv1, pow_one] at hv_eq
      omega
    have hv3 : 3 ≤ v := by
      obtain ⟨k, hk⟩ := hod
      omega
    exact ⟨hr1, hv3, hv_eq⟩
  · right
    have hr_gt1 : 1 < r := by omega
    have hr_odd : Odd r := Nat.not_even_iff_odd.mp fun he =>
      Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0) (even_iff_two_dvd.mp he)
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : r ≠ 1)
    have hq2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hr_odd
      rw [hk] at hqd
      omega
    exact ⟨hr_gt1, q, hqp, hq2, hqd.trans (Nat.ordCompl_dvd (1 + p) 2)⟩

lemma odd_branch_mem_filter {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp_mem : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp1 : n.factorization p = 1)
    (hod : Odd ((1 + p).factorization 2)) :
    (ordCompl[2] (1 + p) = 1 ∧ 3 ≤ (1 + p).factorization 2 ∧ 1 + p = 2 ^ (1 + p).factorization 2) ∨
      (1 < ordCompl[2] (1 + p) ∧ ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ∣ 1 + p) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  rcases odd_branch_dichotomy hp_prime hp2 hod with hmers | ⟨hr_gt1, r, hrp, hr2, hrd⟩
  · exact Or.inl hmers
  · right
    have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
    have hrd_2n : r ∣ 2 * n := by
      rw [← hbal]
      have hterm : r ∣ 1 + p ^ n.factorization p := by
        simpa [hp1] using hrd
      exact hterm.trans (Finset.dvd_prod_of_mem _ hp_mem)
    have hrd_n : r ∣ n := by
      rcases hrp.dvd_mul.mp hrd_2n with hr2d | hrn
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hr2d) hr2
      · exact hrn
    have hr_mem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrd_n, hn.2.ne'⟩
    exact ⟨hr_gt1, r, hr_mem, hr2, hrd⟩

/-- Stage 1 (`H1`): simple odd primes `p ≡ 1 (mod 3)` with `Even (v_2(1 + p))` are bounded by
the sum of exponents of odd primes `q ≡ 2 (mod 3)` dividing `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1 ∧ Even ((1 + p).factorization 2))).card ≤
      ∑ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ q % 3 = 2), n.factorization q

/-- Stage 2 (`H2`): the exponent sum of odd primes `q ≡ 2 (mod 3)` in `n` is uniformly bounded. -/
def H2 : Prop :=
  ∃ E₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∑ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ q % 3 = 2), n.factorization q ≤ E₂

/-- Stage 3 (`H3`): simple odd primes `p ≡ 1 (mod 3)` with `Odd (v_2(1 + p))` satisfy the
Mersenne vs internal odd-divisor dichotomy and are uniformly bounded. -/
def H3 : Prop :=
  ∃ K₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1 ∧ Odd ((1 + p).factorization 2) ∧
        ((ordCompl[2] (1 + p) = 1 ∧ 3 ≤ (1 + p).factorization 2 ∧ 1 + p = 2 ^ (1 + p).factorization 2) ∨
         (1 < ordCompl[2] (1 + p) ∧ ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ∣ 1 + p)))).card ≤ K₁

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3.H3 := by
  intro h1 h2 h3
  obtain ⟨E₂, hE₂⟩ := h2
  obtain ⟨K₁, hK₁⟩ := h3
  refine ⟨E₂ + K₁, fun n hn => ?_⟩
  set S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1)
  set Se := n.primeFactors.filter
    (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1 ∧ Even ((1 + p).factorization 2))
  set So := n.primeFactors.filter
    (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1 ∧ Odd ((1 + p).factorization 2) ∧
      ((ordCompl[2] (1 + p) = 1 ∧ 3 ≤ (1 + p).factorization 2 ∧ 1 + p = 2 ^ (1 + p).factorization 2) ∨
       (1 < ordCompl[2] (1 + p) ∧ ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ∣ 1 + p)))
  have hsub : S₁ ⊆ Se ∪ So := by
    intro p hp
    obtain ⟨hpm, hp2, hp1, hp3⟩ := Finset.mem_filter.mp hp
    rcases Nat.even_or_odd ((1 + p).factorization 2) with hev | hod
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpm, hp2, hp1, hp3, hev⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hpm, hp2, hp1, hp3, hod, odd_branch_mem_filter hn hpm hp2 hp1 hod⟩)
  have hcard_le : S₁.card ≤ Se.card + So.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le Se So)
  have h1n : Se.card ≤ E₂ := (h1 n hn).trans (hE₂ n hn)
  have h3n : So.card ≤ K₁ := hK₁ n hn
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3
