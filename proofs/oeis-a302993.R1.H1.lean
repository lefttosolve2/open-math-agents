import OMAReductions.R_oeis_a302993_R1

-- Step oeis-a302993.R1.H1: hypothesis H1 of reduction oeis-a302993.R1
-- Credit: @semyonfox
-- H1: usigma m / m = ∏_{p | m} (1 + 1/p^{v_p(m)}) for m > 0.
-- usigma is multiplicative with usigma(p^e) = p^e + 1. The multiplicativity lemmas below are taken
-- from proofs/oeis-a325977.lean on main (credit @Jakeybakeypants), which uses the same usigma definition.

namespace OEISA302993Step

open OMA.S_oeis_a302993

private lemma eq_gcd_mul_gcd {a b d : ℕ} (hcop : Nat.Coprime a b) (hdvd : d ∣ a * b) :
    d = d.gcd a * d.gcd b := by
  by_cases hd0 : d = 0
  · subst hd0
    have hab : a * b = 0 := zero_dvd_iff.mp hdvd
    rcases mul_eq_zero.mp hab with rfl | rfl <;> simp
  · refine Nat.dvd_antisymm ?_ ?_
    · have hgd_pos : 0 < d.gcd a := Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hd0)
      have hcop_div : Nat.Coprime (d / d.gcd a) (a / d.gcd a) :=
        Nat.coprime_div_gcd_div_gcd hgd_pos
      have hdvd_ab : d / d.gcd a ∣ (a / d.gcd a) * b := by
        have h1 : d.gcd a * (d / d.gcd a) ∣ d.gcd a * ((a / d.gcd a) * b) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d a), ← mul_assoc,
            Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)]
          exact hdvd
        exact (Nat.mul_dvd_mul_iff_left hgd_pos).mp h1
      have hdvd_b : d / d.gcd a ∣ b := hcop_div.dvd_of_dvd_mul_left hdvd_ab
      have hdvd_d : d / d.gcd a ∣ d := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d a)
      have hdvd_gb : d / d.gcd a ∣ d.gcd b := Nat.dvd_gcd hdvd_d hdvd_b
      have hmul := Nat.mul_dvd_mul_left (d.gcd a) hdvd_gb
      rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)] at hmul
    · have hcop_g : Nat.Coprime (d.gcd a) (d.gcd b) :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
      exact hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)

private lemma usigma_mul_of_coprime {a b : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hcop : Nat.Coprime a b) : usigma (a * b) = usigma a * usigma b := by
  unfold usigma
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun d _ => (d.gcd a, d.gcd b)) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdvd, _⟩, hcopd⟩ := hd
    have hd1 : d.gcd a ∣ a := Nat.gcd_dvd_right d a
    have hd2 : d.gcd b ∣ b := Nat.gcd_dvd_right d b
    have hdecomp : d = d.gcd a * d.gcd b := eq_gcd_mul_gcd hcop hdvd
    have hq : (a * b) / d = (a / d.gcd a) * (b / d.gcd b) := by
      have hd_pos : 0 < d :=
        Nat.pos_of_dvd_of_pos hdvd (Nat.mul_pos (Nat.pos_of_ne_zero ha0) (Nat.pos_of_ne_zero hb0))
      apply Nat.eq_of_mul_eq_mul_left hd_pos
      rw [Nat.mul_div_cancel' hdvd]
      symm
      calc d * ((a / d.gcd a) * (b / d.gcd b))
          = (d.gcd a * d.gcd b) * ((a / d.gcd a) * (b / d.gcd b)) := by nth_rw 1 [hdecomp]
        _ = (d.gcd a * (a / d.gcd a)) * (d.gcd b * (b / d.gcd b)) := by ring
        _ = a * b := by rw [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
    rw [hq] at hcopd
    have hc1 : Nat.Coprime (d.gcd a) (a / d.gcd a) :=
      (hcopd.coprime_dvd_left (Nat.gcd_dvd_left d a)).coprime_dvd_right (dvd_mul_right _ _)
    have hc2 : Nat.Coprime (d.gcd b) (b / d.gcd b) :=
      (hcopd.coprime_dvd_left (Nat.gcd_dvd_left d b)).coprime_dvd_right (dvd_mul_left _ _)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd1, ha0⟩, hc1⟩,
       Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd2, hb0⟩, hc2⟩⟩
  · intro d1 hd1 d2 hd2 heq
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
    have h1 : d1 = d1.gcd a * d1.gcd b := eq_gcd_mul_gcd hcop hd1.1.1
    have h2 : d2 = d2.gcd a * d2.gcd b := eq_gcd_mul_gcd hcop hd2.1.1
    rcases Prod.mk.inj heq with ⟨heq1, heq2⟩
    rw [h1, h2, heq1, heq2]
  · rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hxy
    obtain ⟨⟨⟨hx, _⟩, hcx⟩, ⟨⟨hy, _⟩, hcy⟩⟩ := hxy
    refine ⟨x * y, ?_, ?_⟩
    · simp only [Finset.mem_filter, Nat.mem_divisors]
      have hdvd : x * y ∣ a * b := mul_dvd_mul hx hy
      have hq : a * b / (x * y) = (a / x) * (b / y) := by
        have hxy_pos : 0 < x * y := Nat.mul_pos
          (Nat.pos_of_dvd_of_pos hx (Nat.pos_of_ne_zero ha0))
          (Nat.pos_of_dvd_of_pos hy (Nat.pos_of_ne_zero hb0))
        apply Nat.eq_of_mul_eq_mul_left hxy_pos
        rw [Nat.mul_div_cancel' hdvd]
        symm
        calc x * y * (a / x * (b / y))
            = (x * (a / x)) * (y * (b / y)) := by ring
          _ = a * b := by rw [Nat.mul_div_cancel' hx, Nat.mul_div_cancel' hy]
      refine ⟨⟨hdvd, mul_ne_zero ha0 hb0⟩, ?_⟩
      rw [hq]
      have hcx_b : Nat.Coprime x (b / y) :=
        (hcop.coprime_dvd_left hx).coprime_dvd_right (Nat.div_dvd_of_dvd hy)
      have hcy_a : Nat.Coprime y (a / x) :=
        (hcop.symm.coprime_dvd_left hy).coprime_dvd_right (Nat.div_dvd_of_dvd hx)
      exact (hcx.mul_right hcx_b).mul_left (hcy_a.mul_right hcy)
    · ext
      · have h1 : Nat.Coprime y a := hcop.symm.coprime_dvd_left hy
        rw [Nat.Coprime.gcd_mul_right_cancel x h1, Nat.gcd_eq_left hx]
      · have h2 : Nat.Coprime x b := hcop.coprime_dvd_left hx
        rw [Nat.Coprime.gcd_mul_left_cancel y h2, Nat.gcd_eq_left hy]
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact eq_gcd_mul_gcd hcop hd.1.1

private lemma usigma_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    usigma (p ^ e) = p ^ e + 1 := by
  have hpe0 : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  unfold usigma
  have hfilt : (p ^ e).divisors.filter (fun d => Nat.Coprime d (p ^ e / d)) = {1, p ^ e} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, hcd⟩
      rw [Nat.dvd_prime_pow hp] at hd
      obtain ⟨i, hi, rfl⟩ := hd
      by_cases hi0 : i = 0
      · left; simp [hi0]
      · by_cases hie : i = e
        · right; simp [hie]
        · exfalso
          have hdiv_eq : p ^ e / p ^ i = p ^ (e - i) := Nat.pow_div hi hp.pos
          rw [hdiv_eq] at hcd
          have hp1 : p ∣ p ^ i := dvd_pow_self p hi0
          have hp2 : p ∣ p ^ (e - i) := dvd_pow_self p (by omega)
          have hpg : p ∣ Nat.gcd (p ^ i) (p ^ (e - i)) := Nat.dvd_gcd hp1 hp2
          rw [hcd] at hpg
          exact hp.not_dvd_one hpg
    · rintro (rfl | rfl)
      · exact ⟨⟨one_dvd _, hpe0⟩, Nat.coprime_one_left _⟩
      · exact ⟨⟨dvd_rfl, hpe0⟩, by
          rw [Nat.div_self (Nat.pos_of_ne_zero hpe0)]; exact Nat.coprime_one_right _⟩
  rw [hfilt, Finset.sum_pair]
  · ring
  · have hgt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
    omega

private lemma usigma_eq_prod_primeFactors : ∀ n : ℕ, n ≠ 0 →
    usigma n = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p) + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; simp [usigma]; decide
    · have hn2 : 2 ≤ n := by omega
      set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      set e := n.factorization p
      have he : 0 < e := hp.factorization_pos_of_dvd hn hpdvd
      have hpedvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      set u := n / p ^ e
      have hmul : p ^ e * u = n := Nat.mul_div_cancel' hpedvd
      have hpe0 : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
      have hu0 : u ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmul; exact hn hmul.symm
      have hnd : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hn
      have hcop : Nat.Coprime (p ^ e) u := (hp.coprime_iff_not_dvd.mpr hnd).pow_left e
      have hu_lt : u < n := by
        have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        calc u = 1 * u := (one_mul u).symm
          _ < p ^ e * u := Nat.mul_lt_mul_of_pos_right hpe_gt1 (Nat.pos_of_ne_zero hu0)
          _ = n := hmul
      rw [← hmul, usigma_mul_of_coprime hpe0 hu0 hcop, usigma_prime_pow hp he, ih u hu_lt hu0]
      have hpf : (p ^ e * u).primeFactors = insert p u.primeFactors := by
        rw [Nat.primeFactors_mul hpe0 hu0, Nat.primeFactors_pow p (by omega),
          Nat.Prime.primeFactors hp]
        ext x; simp
      have hp_not_mem : p ∉ u.primeFactors := by
        simp [Nat.mem_primeFactors, hnd]
      rw [hpf, Finset.prod_insert hp_not_mem]
      have hfac_p : (p ^ e * u).factorization p = e := by
        rw [Nat.factorization_mul hpe0 hu0, Finsupp.add_apply, hp.factorization_pow,
          Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
      rw [hfac_p]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrne : r ≠ p := by rintro rfl; exact hp_not_mem hr
      have hfac_r : (p ^ e * u).factorization r = u.factorization r := by
        rw [Nat.factorization_mul hpe0 hu0, Finsupp.add_apply, hp.factorization_pow,
          Finsupp.single_eq_of_ne hrne, zero_add]
      rw [hfac_r]

end OEISA302993Step

open OEISA302993Step OMA.S_oeis_a302993

theorem OMA.solution : OMA.R_oeis_a302993_R1.H1 := by
  intro m hm
  have hm0 : m ≠ 0 := hm.ne'
  have hu : (usigma m : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) ^ m.factorization p + 1) := by
    rw [usigma_eq_prod_primeFactors m hm0]
    push_cast
    rfl
  have hmprod : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast
    rfl
  rw [hu, hmprod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m.factorization p := by
    have : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  field_simp
