import OMAReductions.R_oeis_a227759_R1_H2_R1_H1_R1_H2_R1

namespace A227759OddSigma

open ArithmeticFunction OMA.S_oeis_a227759

private theorem sum_powers_mod_two {q : ℕ} (hq : q % 2 = 1) (k : ℕ) :
    (∑ i ∈ Finset.range k, q ^ i) % 2 = k % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hpow : q ^ k % 2 = 1 := by
        rw [Nat.pow_mod, hq, one_pow]
        rfl
      rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow]
      exact (Nat.add_mod k 1 2).symm

private theorem odd_prime_factor {n q : ℕ} (hn : Odd n) (hq : q ∈ n.primeFactors) :
    q % 2 = 1 := by
  rcases Odd.of_dvd_nat hn (Nat.dvd_of_mem_primeFactors hq) with ⟨k, hk⟩
  omega

private theorem square_of_odd_sigma {n : ℕ} (hn : Odd n) (hs : Odd (sigma 1 n)) : IsSquare n := by
  have hn0 : n ≠ 0 := by obtain ⟨k, hk⟩ := hn; omega
  have hσ := Nat.odd_iff.mp hs
  have factor : n = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
    Nat.prod_primeFactors_pow_factorization hn0
  rw [factor]
  apply Finset.isSquare_prod
  intro q hq
  have heven : Even (n.factorization q) := by
    apply Nat.even_iff.mpr
    by_contra he
    have hsum : (∑ i ∈ Finset.range (n.factorization q + 1), q ^ i) % 2 = 0 := by
      rw [sum_powers_mod_two (odd_prime_factor hn hq)]
      omega
    have hd : (∑ i ∈ Finset.range (n.factorization q + 1), q ^ i) ∣ sigma 1 n := by
      rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn0]
      simp only [mul_one]
      exact Finset.dvd_prod_of_mem _ hq
    have hz := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero hsum).trans hd)
    omega
  obtain ⟨k, hk⟩ := heven
  exact ⟨q ^ k, by rw [hk, pow_add]⟩

private theorem odd_sigma_of_square {n : ℕ} (hn : Odd n) (hs : IsSquare n) :
    Odd (sigma 1 n) := by
  have hn0 : n ≠ 0 := by obtain ⟨k, hk⟩ := hn; omega
  obtain ⟨r, hr⟩ := hs
  have hr' : n = r^2 := by simpa [pow_two] using hr
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn0]
  simp only [mul_one]
  refine Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) (by decide) ?_
  intro q hq
  apply Nat.odd_iff.mpr
  rw [sum_powers_mod_two (odd_prime_factor hn hq), hr', Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul]
  omega

private theorem sigma_ge_three {m d : ℕ} (hd : d ∣ m) (h1 : 1 < d) (hm : d < m) :
    m + d + 1 ≤ sigma 1 m := by
  have hm0 : m ≠ 0 := by omega
  have hs : ({m, d, 1} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors_self _ hm0
    · exact Nat.mem_divisors.mpr ⟨hd, hm0⟩
    · exact Nat.one_mem_divisors.mpr hm0
  rw [sigma_one_apply]
  have hsum : (∑ x ∈ ({m, d, 1} : Finset ℕ), x) ≤ ∑ x ∈ m.divisors, x :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  simpa [Finset.sum_insert, Nat.add_assoc, show m ≠ d by omega,
    show m ≠ 1 by omega, show d ≠ 1 by omega] using hsum

private theorem sigma_two_pow (a : ℕ) : sigma 1 (2^a) + 1 = 2 * 2^a := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction a with
  | zero => decide
  | succ a ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega

private theorem even_case {n s : ℕ} (hn : 1 < n) (hsn : n + 1 < s)
    (he : Even s) (hσ : Odd (sigma 1 s)) (hz : sigma 1 s = s + n) :
    ∃ a r : ℕ, 0 < a ∧ Odd r ∧ 2 * 2^a < r ∧
      s = 2^a * r^2 ∧ n + 1 < s ∧ s < 2*n ∧
      (2 * 2^a - 1) * (r^2 + r + 1) ≤ n + s := by
  have hs0 : s ≠ 0 := by omega
  let a := s.factorization 2
  let m := 2^a
  let v := ordCompl[2] s
  have hfact : m*v = s := Nat.ordProj_mul_ordCompl_eq_self s 2
  have ha : 0 < a :=
    (Nat.prime_two.dvd_iff_one_le_factorization hs0).mp (even_iff_two_dvd.mp he)
  have hm : 2 ≤ m := by
    change 2^1 ≤ 2^a
    exact Nat.pow_le_pow_right (by decide) ha
  have hv : Odd v := Nat.not_even_iff_odd.mp
    (fun h => Nat.not_dvd_ordCompl Nat.prime_two hs0 (even_iff_two_dvd.mp h))
  have hc : m.Coprime v := (Nat.coprime_ordCompl Nat.prime_two hs0).pow_left _
  let c := 2*m - 1
  have hcpos : 0 < c := by dsimp [c]; omega
  have hm2 : sigma 1 m = c := by
    have := sigma_two_pow a
    dsimp [m, c]
    omega
  have hmσ : c * sigma 1 v = s + n := by
    rw [← hz, ← hfact, isMultiplicative_sigma.map_mul_of_coprime hc, hm2]
  have hvσ : Odd (sigma 1 v) := by
    rw [← hfact, isMultiplicative_sigma.map_mul_of_coprime hc, hm2] at hσ
    exact (Nat.odd_mul.mp hσ).2
  obtain ⟨r, hrv⟩ := square_of_odd_sigma hv hvσ
  have hrv' : v = r^2 := by simpa [pow_two] using hrv
  have hs : s = m*r^2 := by rw [← hfact, hrv']
  have hr : Odd r := Odd.of_dvd_nat hv ⟨r, hrv⟩
  have hr1 : 1 < r := by
    by_contra! hr1
    have h1 : r = 1 := by
      have := Nat.odd_iff.mp hr
      omega
    have hv1 : v = 1 := by rw [hrv', h1]; decide
    rw [hv1, sigma_one, mul_one] at hmσ
    simp [h1] at hs
    dsimp [c] at hmσ
    omega
  have lower : r^2 + r + 1 ≤ sigma 1 (r^2) :=
    sigma_ge_three ⟨r, by ring⟩ hr1 (by nlinarith)
  have hbound : c*(r^2+r+1) ≤ s+n := by
    rw [← hmσ, hrv']
    exact Nat.mul_le_mul_left c lower
  have hstrict : c*r^2 < c*(r^2+r+1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hcpos
  have hs3 : 3*s ≤ 2*(c*r^2) := calc
    3*s = (3*m)*r^2 := by rw [hs]; ring
    _ ≤ (2*c)*r^2 := Nat.mul_le_mul_right _ (by dsimp [c]; omega)
    _ = _ := by ring
  have hlarge : 2*m < r := by
    by_contra! hsmall
    have hrc : r ≤ c := by
      have hodd := Nat.odd_iff.mp hr
      dsimp [c]
      omega
    have hsq : r^2 ≤ c*r := by
      simpa [pow_two] using Nat.mul_le_mul_right r hrc
    have hdouble : c*r^2 + r^2 = 2*s := calc
      _ = (c+1)*r^2 := by ring
      _ = 2*s := by
        rw [show c+1 = 2*m by dsimp [c]; omega, hs]
        ring
    have hexpand : c*(r^2+r+1) = c*r^2 + c*r + c := by ring
    omega
  refine ⟨a, r, ha, hr, hlarge, hs, hsn, by omega, ?_⟩
  change c * (r^2 + r + 1) ≤ n + s
  simpa [Nat.add_comm n s] using hbound

end A227759OddSigma

open ArithmeticFunction OMA.S_oeis_a227759 A227759OddSigma in
theorem OMA.solution : OMA.R_oeis_a227759_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn ho hnp hz
  let s := sigma 1 n
  change (IsSquare n ∧ Odd s ∧ ¬ IsSquare s ∧ ¬ s.Prime) ∨
    (∃ a r : ℕ, 0 < a ∧ Odd r ∧ 2 * 2^a < r ∧
      s = 2^a * r^2 ∧ n + 1 < s ∧ s < 2*n ∧
      (2 * 2^a - 1) * (r^2 + r + 1) ≤ n + s)
  have hσ : sigma 1 s = s + n := by
    change ((sigma 1 s : ℕ) : ℤ) - (s : ℤ) - n = 0 at hz
    omega
  have hfac := Nat.minFac_prime (show n ≠ 1 by omega)
  have hproper := (Nat.not_prime_iff_minFac_lt (show 2 ≤ n by omega)).mp hnp
  have hlower : n + 1 < s := by
    have h := sigma_ge_three (Nat.minFac_dvd n) hfac.one_lt hproper
    change n + n.minFac + 1 ≤ s at h
    have := hfac.two_le
    omega
  rcases Nat.even_or_odd s with he | hs
  · right
    exact even_case hn hlower he (by rw [hσ]; exact he.add_odd ho) hσ
  · left
    refine ⟨square_of_odd_sigma ho hs, hs, ?_, ?_⟩
    · intro hsq
      have h1 := (Nat.odd_iff.mp (odd_sigma_of_square hs hsq))
      have h2 := Nat.odd_iff.mp hs
      have h3 := Nat.odd_iff.mp ho
      omega
    · intro hp
      have h := sigma_one_apply_prime_pow (i := 1) hp
      simp [Finset.sum_range_succ] at h
      omega
