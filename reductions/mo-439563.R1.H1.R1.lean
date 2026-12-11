import OMAReductions.R_mo_439563_R1

/-!
# Carmichael witnesses and forced prime powers when five divides an odd perfect number

The seven squarefree triple products below already give proper witnesses. For the
remaining numbers, multiplicativity of the divisor sum forces either a fourth
power of five, or an exact square of five and a fourth power of thirty-one.
-/

namespace OMA.R_mo_439563_R1_H1_R1

open ArithmeticFunction

private def remaining (n : ℕ) : Prop :=
  ∀ m ∈ [1045, 1615, 3895, 5945, 26245, 54385, 48505], ¬ m ∣ n

private def initial (n : ℕ) : Prop :=
  Odd n ∧ sigma 1 n = 2*n ∧ ¬ 3 ∣ n ∧ ¬ 35 ∣ n ∧ ¬ 65 ∣ n ∧ ¬ 119 ∣ n ∧ ¬ 377 ∣ n

private def witness (n : ℕ) : Prop :=
  ∃ m : ℕ, m ∣ n ∧ 1 < m ∧ m < n ∧ carmichael m ∣ sigma 1 m

private lemma sig_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simpa [Finset.sum_range_succ, Nat.add_comm] using (sigma_one_apply_prime_pow (i := 1) hp)

private lemma lam_prime {p : ℕ} (hp : p.Prime) (h : 3 ≤ p) : carmichael p = p-1 := by
  simpa [Nat.totient_prime hp] using (carmichael_pow_of_prime_ne_two 1 hp (by omega))

private lemma triple {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h3p : 3 ≤ p) (h3q : 3 ≤ q)
    (hc : Nat.Coprime 5 p) (hc' : Nat.Coprime (5*p) q)
    (hd : Nat.lcm (Nat.lcm 4 (p-1)) (q-1) ∣ 6*(p+1)*(q+1))
    (hne : 6*(p+1)*(q+1) ≠ 2*(5*p*q)) :
    carmichael (5*p*q) ∣ sigma 1 (5*p*q) ∧ sigma 1 (5*p*q) ≠ 2*(5*p*q) := by
  have h5 : Nat.Prime 5 := by decide
  simp only [carmichael_mul hc', carmichael_mul hc, lam_prime hp h3p, lam_prime hq h3q,
    lam_prime h5 (by decide), (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc',
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc, sig_prime hp, sig_prime hq,
    sig_prime h5]
  exact ⟨hd, hne⟩

private lemma known {m : ℕ} (hm : m ∈ [1045, 1615, 3895, 5945, 26245, 54385, 48505]) :
    1 < m ∧ carmichael m ∣ sigma 1 m ∧ sigma 1 m ≠ 2*m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, triple (p := 11) (q := 19) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide, triple (p := 17) (q := 19) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide, triple (p := 19) (q := 41) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide, triple (p := 29) (q := 41) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide, triple (p := 29) (q := 181) (by norm_num) (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide, triple (p := 73) (q := 149) (by norm_num) (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide, triple (p := 89) (q := 109) (by norm_num) (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private lemma sigma_dvd {p k n : ℕ} (hp : p.Prime) (perf : sigma 1 n = 2*n)
    (hd : p^k ∣ n) (miss : ¬ p^(k+1) ∣ n) : sigma 1 (p^k) ∣ 2*n := by
  obtain ⟨r, hr⟩ := hd
  have hpr : ¬ p ∣ r := by
    rintro ⟨s, hs⟩
    exact miss ⟨s, by rw [hr, hs, pow_succ, Nat.mul_assoc]⟩
  have hc := (hp.coprime_iff_not_dvd.mpr hpr).pow_left k
  rw [← perf, hr, (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc]
  exact dvd_mul_right _ _

private lemma factors {n : ℕ} (ho : Odd n) (perf : sigma 1 n = 2*n)
    (h3 : ¬ 3 ∣ n) (h5 : 5 ∣ n) (h625 : ¬ 625 ∣ n) :
    25 ∣ n ∧ ¬ 125 ∣ n ∧ 31^4 ∣ n := by
  have p : Nat.Prime 5 := by decide
  have q : Nat.Prime 31 := by decide
  have no3 : ¬ 3 ∣ 2*n := fun h =>
    h3 (((show Nat.Prime 3 by decide).dvd_mul.mp h).resolve_left (by decide))
  have no4 : ¬ 4 ∣ 2*n := by
    obtain ⟨a, ha⟩ := ho
    omega
  have d25 : 25 ∣ n := by
    by_contra miss
    have t := sigma_dvd (k := 1) p perf (by simpa using h5) miss
    rw [sigma_one_apply_prime_pow p] at t
    norm_num [Finset.sum_range_succ] at t
    exact no3 ((show 3 ∣ 6 by decide).trans t)
  have m125 : ¬ 125 ∣ n := by
    intro d
    have t := sigma_dvd (k := 3) p perf d h625
    rw [sigma_one_apply_prime_pow p] at t
    norm_num [Finset.sum_range_succ] at t
    exact no3 ((show 3 ∣ 156 by decide).trans t)
  have d31 : 31 ∣ n := by
    have t := sigma_dvd (k := 2) p perf d25 m125
    rw [sigma_one_apply_prime_pow p] at t
    norm_num [Finset.sum_range_succ] at t
    exact (q.dvd_mul.mp t).resolve_left (by decide)
  have d2 : 31^2 ∣ n := by
    by_contra miss
    have t := sigma_dvd (k := 1) q perf (by simpa using d31) miss
    rw [sigma_one_apply_prime_pow q] at t
    norm_num [Finset.sum_range_succ] at t
    exact no4 ((show 4 ∣ 32 by decide).trans t)
  have d3 : 31^3 ∣ n := by
    by_contra miss
    have t := sigma_dvd (k := 2) q perf d2 miss
    rw [sigma_one_apply_prime_pow q] at t
    norm_num [Finset.sum_range_succ] at t
    exact no3 ((show 3 ∣ 993 by decide).trans t)
  refine ⟨d25, m125, ?_⟩
  by_contra miss
  have t := sigma_dvd (k := 3) q perf d3 miss
  rw [sigma_one_apply_prime_pow q] at t
  norm_num [Finset.sum_range_succ] at t
  exact no4 ((show 4 ∣ 30784 by decide).trans t)

/-- The branch where the exponent of five is at least four. -/
def H1 : Prop := ∀ n : ℕ, initial n → remaining n → 625 ∣ n → witness n

/-- The branch where five occurs exactly twice and thirty-one at least four times. -/
def H2 : Prop := ∀ n : ℕ, initial n → remaining n →
  25 ∣ n → ¬ 125 ∣ n → 31^4 ∣ n → witness n

theorem main : H1 → H2 → OMA.R_mo_439563_R1.H1 := by
  intro high low n ho perf hb h5
  have hi : initial n := ⟨ho, perf, hb⟩
  have hw : witness n := by
    by_cases hr : remaining n
    · by_cases hd : 625 ∣ n
      · exact high n hi hr hd
      · obtain ⟨d25, m125, d31⟩ := factors ho perf hb.1 h5 hd
        exact low n hi hr d25 m125 d31
    · unfold remaining at hr
      push Not at hr
      obtain ⟨m, hm, hd⟩ := hr
      obtain ⟨hm1, hg, hne⟩ := known hm
      have hn : 0 < n := by obtain ⟨a, ha⟩ := ho; omega
      exact ⟨m, hd, hm1, lt_of_le_of_ne (Nat.le_of_dvd hn hd) (by rintro rfl; exact hne perf), hg⟩
  obtain ⟨m, hd, hm1, hmn, hg⟩ := hw
  exact ⟨m, hd, hm1, hmn, hg, OMA.R_mo_439563_R1.no_simple_witness ho hb hd hg⟩

end OMA.R_mo_439563_R1_H1_R1
