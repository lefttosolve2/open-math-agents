import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1

-- Problem: Erdos1052.erdos_1052.R3.H2.R1.H1
-- Credit: @mijuny (reusing sum_udiv_eq_prod from @adammcarter in Erdos1052.erdos_1052.R1)

namespace Aux_45050

-- Membership in the set of all unitary divisors of n (n itself included).
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm


-- Balance equation: for a unitary perfect n the product of (1 + p^a) over p^a || n is 2 * n.
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs


lemma solve_three_ordered {a b c : ℕ}
    (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (hcop_ab : Nat.Coprime a b)
    (heq : (1 + a) * (1 + b) * (1 + c) = 2 * a * b * c) :
    a * b * c = 60 ∨ a * b * c = 90 := by
  have ha3 : a ≤ 3 := by
    by_contra! hgt
    have ha4 : 4 ≤ a := hgt
    have hb5 : 5 ≤ b := by omega
    have hc6 : 6 ≤ c := by omega
    have h1 : 4 * (1 + a) ≤ 5 * a := by omega
    have h2 : 5 * (1 + b) ≤ 6 * b := by omega
    have h3 : 6 * (1 + c) ≤ 7 * c := by omega
    have h12 : (4 * (1 + a)) * (5 * (1 + b)) ≤ (5 * a) * (6 * b) := Nat.mul_le_mul h1 h2
    have h123 : (4 * (1 + a)) * (5 * (1 + b)) * (6 * (1 + c)) ≤ (5 * a) * (6 * b) * (7 * c) :=
      Nat.mul_le_mul h12 h3
    have habc_pos : 0 < a * b * c := by positivity
    nlinarith
  interval_cases a
  · have hb6 : b ≤ 6 := by
      by_contra! hgt
      have : 7 ≤ b := hgt
      have : 8 ≤ c := by omega
      nlinarith
    interval_cases b
    · omega
    · norm_num at hcop_ab
    · have hc9 : c = 9 := by omega
      right; omega
    · norm_num at hcop_ab
  · have hb4 : b ≤ 4 := by
      by_contra! hgt
      have : 5 ≤ b := hgt
      have : 6 ≤ c := by omega
      nlinarith
    have hb_eq : b = 4 := by omega
    subst hb_eq
    have hc5 : c = 5 := by omega
    left; omega

lemma solve_three {x y z : ℕ}
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcxy : Nat.Coprime x y) (hcxz : Nat.Coprime x z) (hcyz : Nat.Coprime y z)
    (heq : (1 + x) * (1 + y) * (1 + z) = 2 * (x * y * z)) :
    x * y * z = 60 ∨ x * y * z = 90 := by
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
  rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
  rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact solve_three_ordered hx h1 h3 hcxy (by linarith)
  · have := solve_three_ordered hx h2 h3 hcxz (by linarith)
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  · omega
  · have := solve_three_ordered hz h2 h1 hcxz.symm (by linarith)
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  · have := solve_three_ordered hy h1 h2 hcxy.symm (by linarith)
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  · omega
  · have := solve_three_ordered hy h3 h2 hcyz (by linarith)
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  · have := solve_three_ordered hz h3 h1 hcyz.symm (by linarith)
    simpa [mul_comm, mul_left_comm, mul_assoc] using this

end Aux_45050

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1.H1 := by
  intro n hn hcard
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    Aux_45050.prod_eq_two_mul hn
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Aux_45050.prod_primeFactors_pow_self hn0
  have hq_ge2 : ∀ p ∈ n.primeFactors, 2 ≤ p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hexp : 1 ≤ n.factorization p :=
      hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    calc 2 ≤ p := hpp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos hexp
  have hq_cop : ∀ p₁ ∈ n.primeFactors, ∀ p₂ ∈ n.primeFactors, p₁ ≠ p₂ →
      Nat.Coprime (p₁ ^ n.factorization p₁) (p₂ ^ n.factorization p₂) := by
    intro p₁ hp₁ p₂ hp₂ hne
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp₁)
      (Nat.prime_of_mem_primeFactors hp₂)).mpr hne).pow _ _
  have hq_ne : ∀ p₁ ∈ n.primeFactors, ∀ p₂ ∈ n.primeFactors, p₁ ≠ p₂ →
      p₁ ^ n.factorization p₁ ≠ p₂ ^ n.factorization p₂ := by
    intro p₁ hp₁ p₂ hp₂ hne heq
    have hc := hq_cop p₁ hp₁ p₂ hp₂ hne
    rw [heq, Nat.coprime_self] at hc
    have := hq_ge2 p₂ hp₂
    omega
  interval_cases hc : n.primeFactors.card
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc
    rw [hemp, Finset.prod_empty] at hself hprod
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    have hp_mem : p ∈ n.primeFactors := by rw [hp]; simp
    have h2 := hq_ge2 p hp_mem
    rw [hp, Finset.prod_singleton] at hself hprod
    omega
  · obtain ⟨p₁, p₂, h12, hset⟩ := Finset.card_eq_two.mp hc
    have hp₁ : p₁ ∈ n.primeFactors := by rw [hset]; simp
    have hp₂ : p₂ ∈ n.primeFactors := by rw [hset]; simp
    have ha := hq_ge2 p₁ hp₁
    have hb := hq_ge2 p₂ hp₂
    rw [hset, Finset.prod_pair h12] at hself hprod
    set a := p₁ ^ n.factorization p₁
    set b := p₂ ^ n.factorization p₂
    have heq : (1 + a) * (1 + b) = 2 * (a * b) := by rw [hself]; exact hprod
    have ha3 : a ≤ 3 := by nlinarith
    have hb3 : b ≤ 3 := by nlinarith
    left
    interval_cases a <;> interval_cases b <;> omega
  · obtain ⟨p₁, p₂, p₃, h12, h13, h23, hset⟩ := Finset.card_eq_three.mp hc
    have hp₁ : p₁ ∈ n.primeFactors := by rw [hset]; simp
    have hp₂ : p₂ ∈ n.primeFactors := by rw [hset]; simp
    have hp₃ : p₃ ∈ n.primeFactors := by rw [hset]; simp
    have hself' : p₁ ^ n.factorization p₁ * p₂ ^ n.factorization p₂ * p₃ ^ n.factorization p₃ = n := by
      rw [hset, Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23] at hself
      linarith
    have hprod' : (1 + p₁ ^ n.factorization p₁) * (1 + p₂ ^ n.factorization p₂) *
        (1 + p₃ ^ n.factorization p₃) =
        2 * (p₁ ^ n.factorization p₁ * p₂ ^ n.factorization p₂ * p₃ ^ n.factorization p₃) := by
      rw [hset, Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23] at hprod
      rw [hself']
      linarith
    have hres := Aux_45050.solve_three
      (hq_ge2 p₁ hp₁) (hq_ge2 p₂ hp₂) (hq_ge2 p₃ hp₃)
      (hq_ne p₁ hp₁ p₂ hp₂ h12) (hq_ne p₁ hp₁ p₃ hp₃ h13) (hq_ne p₂ hp₂ p₃ hp₃ h23)
      (hq_cop p₁ hp₁ p₂ hp₂ h12) (hq_cop p₁ hp₁ p₃ hp₃ h13) (hq_cop p₂ hp₂ p₃ hp₃ h23)
      hprod'
    rw [hself'] at hres
    exact Or.inr hres
