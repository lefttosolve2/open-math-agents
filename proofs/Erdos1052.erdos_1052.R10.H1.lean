import OMAReductions.R_Erdos1052_erdos_1052_R10

/-!
# Proof of `Erdos1052.erdos_1052.R8.H1` (Subbarao–Warren 1966: `v_2(n) ≤ 3`)

Every unitary perfect number with `padicValNat 2 n ≤ 3` is `6`, `60`, or `90`.
-/

open Finset

private lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ Nat.Coprime d (n / d) := by
  simp [Nat.mem_divisors, and_assoc]

private lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv]
  exact ⟨dvd_refl n, hn, by rw [Nat.div_self (Nat.pos_of_ne_zero hn)]; exact Nat.coprime_one_right n⟩

private lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd1, hdn⟩, hdvd, hcop⟩
    exact ⟨Nat.ne_of_lt hdn, ⟨hdvd, by omega⟩, hcop⟩
  · rintro ⟨hne, ⟨hdvd, hn0⟩, hcop⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn0 (zero_dvd_iff.mp hdvd)
    have hdle : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
    exact ⟨⟨Nat.pos_of_ne_zero hd0, lt_of_le_of_ne hdle hne⟩, hdvd, hcop⟩

private lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

private lemma factorization_of_mem_udiv {n d : ℕ}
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

private lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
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

private lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

private lemma unitary_product_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n ∧
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  obtain ⟨hsum, hpos⟩ := hn
  have hne : n ≠ 0 := hpos.ne'
  have htot : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    have h1 : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
        (∑ d ∈ Erdos1052.properUnitaryDivisors n, d) + n := by
      rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hne)]
    omega
  have hprod : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
      (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hne))
      (fun S hS => ppart_mem_udiv hne (Finset.mem_powerset.mp hS))
      (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
      (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
      (fun d hd => eq_ppart_of_mem_udiv hd)
  refine ⟨hpos, hprod.symm.trans htot, (eq_ppart_of_mem_udiv (self_mem_udiv hne)).symm⟩

private lemma two_mem_primeFactors_of_up {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  obtain ⟨hpos, hprod, hself⟩ := unitary_product_eq hn
  by_contra h2
  have hfac2 : n.factorization 2 = 0 := by
    by_contra hne
    exact h2 (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hne)
  have h2n_fac : (2 * n).factorization 2 = 1 := by
    rw [Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, hfac2]
  have hcard_le : n.primeFactors.card ≤ 1 := by
    have hfac_eq := congrArg (fun m => m.factorization 2) hprod
    have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply, h2n_fac] at hfac_eq
    have hge : n.primeFactors.card ≤
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
      calc n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
        _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hp)
          have hodd : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp2
          have hpow : p ^ n.factorization p % 2 = 1 := by rw [Nat.pow_mod, hodd]; norm_num
          have h2d : 2 ∣ 1 + p ^ n.factorization p := Nat.dvd_of_mod_eq_zero (by omega)
          exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 h2d
    omega
  have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by omega
  rcases hcases with hc0 | hc1
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc0
    rw [hemp, Finset.prod_empty] at hprod hself
    omega
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
    rw [hp_eq, Finset.prod_singleton] at hprod hself
    have hmem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hpp := Nat.prime_of_mem_primeFactors hmem
    have he1 : 1 ≤ n.factorization p := by
      have : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hmem)
      omega
    have hge2 : 2 ≤ p ^ n.factorization p := by
      calc 2 ≤ p := hpp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos he1
    omega

private lemma odd_prime_pow_ge {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    3 ≤ p ^ e ∧ p ^ e % 2 = 1 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hge : 3 ≤ p ^ e := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hpow : p ^ e % 2 = 1 := by rw [Nat.pow_mod, hodd]; norm_num
  exact ⟨hge, hpow⟩

private lemma prime_pow_ne_of_prime_ne {p q ep eq : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hep : 1 ≤ ep) (heq : 1 ≤ eq) : p ^ ep ≠ q ^ eq := by
  intro h
  have h1 : p ∣ q ^ eq := h ▸ dvd_pow_self p (by omega)
  have h2 : p ∣ q := hp.dvd_of_dvd_pow h1
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h2)

private lemma case_card1 {a Q : ℕ} (ha1 : 1 ≤ a) (hQ3 : 3 ≤ Q)
    (hprod : (1 + 2 ^ a) * (1 + Q) = 2 ^ (a + 1) * Q) :
    a = 1 ∧ Q = 3 := by
  have h2a_ge2 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
  have h1 : (1 + 2 ^ a) * (1 + Q) = 2 * 2 ^ a * Q := by
    simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hprod
  have hrel : (2 ^ a - 1) * Q = 1 + 2 ^ a := by
    have h2 : (2 ^ a - 1) * Q + Q = 2 ^ a * Q := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
    nlinarith
  have ha_eq1 : a = 1 := by
    by_contra hne1
    have ha2 : 2 ≤ a := by omega
    have h4 : 4 ≤ 2 ^ a := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha2
    have hsub : 3 ≤ 2 ^ a - 1 := by omega
    nlinarith
  rw [ha_eq1] at hrel
  exact ⟨ha_eq1, by omega⟩

private lemma case_card2 {a P Q : ℕ} (ha1 : 1 ≤ a) (hP3 : 3 ≤ P) (hQ3 : 3 ≤ Q)
    (hPodd : P % 2 = 1) (hQodd : Q % 2 = 1) (hPneQ : P ≠ Q)
    (hprod : (1 + 2 ^ a) * ((1 + P) * (1 + Q)) = 2 ^ (a + 1) * (P * Q)) :
    2 ^ a * (P * Q) = 60 ∨ 2 ^ a * (P * Q) = 90 := by
  have h15 : 15 * ((1 + P) * (1 + Q)) ≤ 24 * (P * Q) := by
    rcases lt_or_gt_of_ne hPneQ with hlt | hgt
    · have hQ5 : 5 ≤ Q := by omega
      have h1 : 3 * (1 + P) ≤ 4 * P := by omega
      have h2 : 5 * (1 + Q) ≤ 6 * Q := by omega
      calc 15 * ((1 + P) * (1 + Q)) = (3 * (1 + P)) * (5 * (1 + Q)) := by ring
        _ ≤ (4 * P) * (6 * Q) := Nat.mul_le_mul h1 h2
        _ = 24 * (P * Q) := by ring
    · have hP5 : 5 ≤ P := by omega
      have h1 : 5 * (1 + P) ≤ 6 * P := by omega
      have h2 : 3 * (1 + Q) ≤ 4 * Q := by omega
      calc 15 * ((1 + P) * (1 + Q)) = (5 * (1 + P)) * (3 * (1 + Q)) := by ring
        _ ≤ (6 * P) * (4 * Q) := Nat.mul_le_mul h1 h2
        _ = 24 * (P * Q) := by ring
  have ha_le2 : a ≤ 2 := by
    by_contra hgt2
    have ha3 : 3 ≤ a := by omega
    have h8 : 8 ≤ 2 ^ a := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha3
    have hle : 15 * (2 ^ (a + 1) * (P * Q)) ≤ 24 * (1 + 2 ^ a) * (P * Q) := by
      calc 15 * (2 ^ (a + 1) * (P * Q))
          = (1 + 2 ^ a) * (15 * ((1 + P) * (1 + Q))) := by rw [← hprod]; ring
        _ ≤ (1 + 2 ^ a) * (24 * (P * Q)) := Nat.mul_le_mul_left _ h15
        _ = 24 * (1 + 2 ^ a) * (P * Q) := by ring
    have h2a1 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
    rw [h2a1] at hle
    have hposPQ : 0 < P * Q := by positivity
    have hcancel : 30 * 2 ^ a ≤ 24 * (1 + 2 ^ a) :=
      Nat.le_of_mul_le_mul_right (by linarith) hposPQ
    omega
  have ha12 : a = 1 ∨ a = 2 := by omega
  rcases ha12 with rfl | rfl
  · have h1 : 3 * ((1 + P) * (1 + Q)) = 4 * (P * Q) := by simpa using hprod
    have hP' : P = (P - 3) + 3 := (Nat.sub_add_cancel hP3).symm
    have hQ' : Q = (Q - 3) + 3 := (Nat.sub_add_cancel hQ3).symm
    have heq12 : (P - 3) * (Q - 3) = 12 := by
      set x := P - 3
      set y := Q - 3
      rw [hP', hQ'] at h1
      nlinarith
    have hy_pos : 1 ≤ Q - 3 := by
      by_contra hy0
      have hyz : Q - 3 = 0 := by omega
      rw [hyz, mul_zero] at heq12
      omega
    have hx_le : P - 3 ≤ 12 := by
      calc P - 3 = (P - 3) * 1 := (mul_one _).symm
        _ ≤ (P - 3) * (Q - 3) := Nat.mul_le_mul_left _ hy_pos
        _ = 12 := heq12
    have hP_cases : P = 3 ∨ P = 5 ∨ P = 7 ∨ P = 9 ∨ P = 11 ∨ P = 13 ∨ P = 15 := by omega
    have hPQ45 : P * Q = 45 := by
      rcases hP_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    right; omega
  · have h1 : 5 * ((1 + P) * (1 + Q)) = 8 * (P * Q) := by simpa using hprod
    have hP' : 3 * P = (3 * P - 5) + 5 := (Nat.sub_add_cancel (by omega)).symm
    have hQ' : 3 * Q = (3 * Q - 5) + 5 := (Nat.sub_add_cancel (by omega)).symm
    have heq40 : (3 * P - 5) * (3 * Q - 5) = 40 := by
      set x := 3 * P - 5
      set y := 3 * Q - 5
      have h9 : 9 * (5 * ((1 + P) * (1 + Q))) = 9 * (8 * (P * Q)) := congrArg (9 * ·) h1
      have hsub1 : (3 * P - 5) + 5 = 3 * P := hP'.symm
      have hsub2 : (3 * Q - 5) + 5 = 3 * Q := hQ'.symm
      nlinarith
    have hy4 : 4 ≤ 3 * Q - 5 := by omega
    have hx_le : 3 * P - 5 ≤ 10 := by
      have : (3 * P - 5) * 4 ≤ 40 := by
        calc (3 * P - 5) * 4 ≤ (3 * P - 5) * (3 * Q - 5) := Nat.mul_le_mul_left _ hy4
          _ = 40 := heq40
      omega
    have hP_cases : P = 3 ∨ P = 5 := by omega
    have hPQ15 : P * Q = 15 := by
      rcases hP_cases with rfl | rfl <;> omega
    left; omega

private lemma case_card3_a2 {P Q R : ℕ} (hP5 : 5 ≤ P) (hQ5 : 5 ≤ Q) (hR5 : 5 ≤ R)
    (hP4 : P % 4 = 1) (hQ4 : Q % 4 = 1) (hR4 : R % 4 = 1)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hprod : 5 * ((1 + P) * ((1 + Q) * (1 + R))) = 8 * (P * (Q * R))) : False := by
  have haux : ∀ u v w : ℕ, 5 ≤ u → u < v → v < w → u % 4 = 1 → v % 4 = 1 → w % 4 = 1 →
      585 * ((1 + u) * ((1 + v) * (1 + w))) ≤ 840 * (u * (v * w)) := by
    intro u v w hu huv hvw hu4 hv4 hw4
    have hv9 : 9 ≤ v := by omega
    have hw13 : 13 ≤ w := by omega
    have h1 : 5 * (1 + u) ≤ 6 * u := by omega
    have h2 : 9 * (1 + v) ≤ 10 * v := by omega
    have h3 : 13 * (1 + w) ≤ 14 * w := by omega
    have h12 : 45 * ((1 + u) * (1 + v)) ≤ 60 * (u * v) := by
      calc 45 * ((1 + u) * (1 + v)) = (5 * (1 + u)) * (9 * (1 + v)) := by ring
        _ ≤ (6 * u) * (10 * v) := Nat.mul_le_mul h1 h2
        _ = 60 * (u * v) := by ring
    calc 585 * ((1 + u) * ((1 + v) * (1 + w)))
        = (45 * ((1 + u) * (1 + v))) * (13 * (1 + w)) := by ring
      _ ≤ (60 * (u * v)) * (14 * w) := Nat.mul_le_mul h12 h3
      _ = 840 * (u * (v * w)) := by ring
  have h585 : 585 * ((1 + P) * ((1 + Q) * (1 + R))) ≤ 840 * (P * (Q * R)) := by
    rcases lt_or_gt_of_ne hPQ with h1 | h1
    · rcases lt_or_gt_of_ne hQR with h2 | h2
      · exact haux P Q R hP5 h1 h2 hP4 hQ4 hR4
      · rcases lt_or_gt_of_ne hPR with h3 | h3
        · have := haux P R Q hP5 h3 h2 hP4 hR4 hQ4; linarith
        · have := haux R P Q hR5 h3 h1 hR4 hP4 hQ4; linarith
    · rcases lt_or_gt_of_ne hPR with h2 | h2
      · have := haux Q P R hQ5 h1 h2 hQ4 hP4 hR4; linarith
      · rcases lt_or_gt_of_ne hQR with h3 | h3
        · have := haux Q R P hQ5 h3 h2 hQ4 hR4 hP4; linarith
        · have := haux R Q P hR5 h3 h1 hR4 hQ4 hP4; linarith
  have hposPQR : 0 < P * (Q * R) := by positivity
  have hcontra : 4680 * (P * (Q * R)) ≤ 4200 * (P * (Q * R)) := by
    calc 4680 * (P * (Q * R))
        = 585 * (8 * (P * (Q * R))) := by ring
      _ = 5 * (585 * ((1 + P) * ((1 + Q) * (1 + R)))) := by rw [← hprod]; ring
      _ ≤ 5 * (840 * (P * (Q * R))) := Nat.mul_le_mul_left 5 h585
      _ = 4200 * (P * (Q * R)) := by ring
  have := Nat.le_of_mul_le_mul_right hcontra hposPQR
  omega

private lemma case_card3_a3_bound {x y z : ℕ} (hx9 : 9 ≤ x) (hy5 : 5 ≤ y) (hz7 : 7 ≤ z)
    (heq : 9 * ((1 + x) * ((1 + y) * (1 + z))) = 16 * (x * (y * z))) : False := by
  have h1 : 9 * (1 + x) ≤ 10 * x := by omega
  have h2 : 5 * (1 + y) ≤ 6 * y := by omega
  have h3 : 7 * (1 + z) ≤ 8 * z := by omega
  have h12 : 45 * ((1 + x) * (1 + y)) ≤ 60 * (x * y) := by
    calc 45 * ((1 + x) * (1 + y)) = (9 * (1 + x)) * (5 * (1 + y)) := by ring
      _ ≤ (10 * x) * (6 * y) := Nat.mul_le_mul h1 h2
      _ = 60 * (x * y) := by ring
  have h315 : 315 * ((1 + x) * ((1 + y) * (1 + z))) ≤ 480 * (x * (y * z)) := by
    calc 315 * ((1 + x) * ((1 + y) * (1 + z)))
        = (45 * ((1 + x) * (1 + y))) * (7 * (1 + z)) := by ring
      _ ≤ (60 * (x * y)) * (8 * z) := Nat.mul_le_mul h12 h3
      _ = 480 * (x * (y * z)) := by ring
  have hposxyz : 0 < x * (y * z) := by positivity
  have hcontra : 5040 * (x * (y * z)) ≤ 4320 * (x * (y * z)) := by
    calc 5040 * (x * (y * z))
        = 315 * (16 * (x * (y * z))) := by ring
      _ = 9 * (315 * ((1 + x) * ((1 + y) * (1 + z)))) := by rw [← heq]; ring
      _ ≤ 9 * (480 * (x * (y * z))) := Nat.mul_le_mul_left 9 h315
      _ = 4320 * (x * (y * z)) := by ring
  have := Nat.le_of_mul_le_mul_right hcontra hposxyz
  omega

private lemma case_card3_a3_prime {b' c' ea eb ec : ℕ}
    (hb' : b'.Prime) (hc' : c'.Prime) (hab : 3 ≠ b') (hac : 3 ≠ c') (hbc : b' ≠ c')
    (hb2 : b' ≠ 2) (hc2 : c' ≠ 2) (heb : 1 ≤ eb) (hec : 1 ≤ ec)
    (h9d : 9 ∣ 3 ^ ea * (b' ^ eb * c' ^ ec))
    (heq : 9 * ((1 + 3 ^ ea) * ((1 + b' ^ eb) * (1 + c' ^ ec))) =
      16 * (3 ^ ea * (b' ^ eb * c' ^ ec))) : False := by
  have hcop_b : Nat.Coprime 9 (b' ^ eb) :=
    ((Nat.prime_three.coprime_iff_not_dvd.2 (fun h => hab ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hb').1 h))).pow_left 2).pow_right eb
  have hcop_c : Nat.Coprime 9 (c' ^ ec) :=
    ((Nat.prime_three.coprime_iff_not_dvd.2 (fun h => hac ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hc').1 h))).pow_left 2).pow_right ec
  have h9a : 9 ∣ 3 ^ ea := (hcop_b.mul_right hcop_c).dvd_of_dvd_mul_right h9d
  have hge9 : 9 ≤ 3 ^ ea := Nat.le_of_dvd (by positivity) h9a
  have hb5 : 5 ≤ b' := by
    have := hb'.two_le
    have : b' ≠ 4 := by intro h4; rw [h4] at hb'; norm_num at hb'
    omega
  have hc5 : 5 ≤ c' := by
    have := hc'.two_le
    have : c' ≠ 4 := by intro h4; rw [h4] at hc'; norm_num at hc'
    omega
  rcases lt_or_gt_of_ne hbc with hlt | hgt
  · have hc7 : 7 ≤ c' := by
      have : c' ≠ 6 := by intro h6; rw [h6] at hc'; norm_num at hc'
      omega
    have hB5 : 5 ≤ b' ^ eb := by
      calc 5 ≤ b' := hb5
        _ = b' ^ 1 := (pow_one b').symm
        _ ≤ b' ^ eb := Nat.pow_le_pow_right hb'.pos heb
    have hC7 : 7 ≤ c' ^ ec := by
      calc 7 ≤ c' := hc7
        _ = c' ^ 1 := (pow_one c').symm
        _ ≤ c' ^ ec := Nat.pow_le_pow_right hc'.pos hec
    exact case_card3_a3_bound hge9 hB5 hC7 heq
  · have hb7 : 7 ≤ b' := by
      have : b' ≠ 6 := by intro h6; rw [h6] at hb'; norm_num at hb'
      omega
    have hC5 : 5 ≤ c' ^ ec := by
      calc 5 ≤ c' := hc5
        _ = c' ^ 1 := (pow_one c').symm
        _ ≤ c' ^ ec := Nat.pow_le_pow_right hc'.pos hec
    have hB7 : 7 ≤ b' ^ eb := by
      calc 7 ≤ b' := hb7
        _ = b' ^ 1 := (pow_one b').symm
        _ ≤ b' ^ eb := Nat.pow_le_pow_right hb'.pos heb
    exact case_card3_a3_bound hge9 hC5 hB7 (by linarith)

private lemma case_card4_a3_bound {x u v w : ℕ} (hx9 : 9 ≤ x)
    (hu5 : 5 ≤ u) (hv5 : 5 ≤ v) (hw5 : 5 ≤ w)
    (hu4 : u % 4 = 1) (hv4 : v % 4 = 1) (hw4 : w % 4 = 1)
    (hu9 : u ≠ 9) (hv9 : v ≠ 9) (hw9 : w ≠ 9)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (heq : 9 * ((1 + x) * ((1 + u) * ((1 + v) * (1 + w)))) = 16 * (x * (u * (v * w)))) : False := by
  have hord : ∀ a b c : ℕ, 5 ≤ a → a < b → b < c → a % 4 = 1 → b % 4 = 1 → c % 4 = 1 →
      a ≠ 9 → b ≠ 9 → c ≠ 9 →
      1105 * ((1 + a) * ((1 + b) * (1 + c))) ≤ 1512 * (a * (b * c)) := by
    intro a b c ha hab hbc ha4 hb4 hc4 ha9 hb9 hc9
    have hb13 : 13 ≤ b := by omega
    have hc17 : 17 ≤ c := by omega
    have h1 : 5 * (1 + a) ≤ 6 * a := by omega
    have h2 : 13 * (1 + b) ≤ 14 * b := by omega
    have h3 : 17 * (1 + c) ≤ 18 * c := by omega
    have h12 : 65 * ((1 + a) * (1 + b)) ≤ 84 * (a * b) := by
      calc 65 * ((1 + a) * (1 + b)) = (5 * (1 + a)) * (13 * (1 + b)) := by ring
        _ ≤ (6 * a) * (14 * b) := Nat.mul_le_mul h1 h2
        _ = 84 * (a * b) := by ring
    calc 1105 * ((1 + a) * ((1 + b) * (1 + c)))
        = (65 * ((1 + a) * (1 + b))) * (17 * (1 + c)) := by ring
      _ ≤ (84 * (a * b)) * (18 * c) := Nat.mul_le_mul h12 h3
      _ = 1512 * (a * (b * c)) := by ring
  have h1105 : 1105 * ((1 + u) * ((1 + v) * (1 + w))) ≤ 1512 * (u * (v * w)) := by
    rcases lt_or_gt_of_ne huv with h1 | h1
    · rcases lt_or_gt_of_ne hvw with h2 | h2
      · exact hord u v w hu5 h1 h2 hu4 hv4 hw4 hu9 hv9 hw9
      · rcases lt_or_gt_of_ne huw with h3 | h3
        · have := hord u w v hu5 h3 h2 hu4 hw4 hv4 hu9 hw9 hv9; linarith
        · have := hord w u v hw5 h3 h1 hw4 hu4 hv4 hw9 hu9 hv9; linarith
    · rcases lt_or_gt_of_ne huw with h2 | h2
      · have := hord v u w hv5 h1 h2 hv4 hu4 hw4 hv9 hu9 hw9; linarith
      · rcases lt_or_gt_of_ne hvw with h3 | h3
        · have := hord v w u hv5 h3 h2 hv4 hw4 hu4 hv9 hw9 hu9; linarith
        · have := hord w v u hw5 h3 h1 hw4 hv4 hu4 hw9 hv9 hu9; linarith
  have hx : 9 * (1 + x) ≤ 10 * x := by omega
  have h9945 : 9945 * ((1 + x) * ((1 + u) * ((1 + v) * (1 + w)))) ≤ 15120 * (x * (u * (v * w))) := by
    calc 9945 * ((1 + x) * ((1 + u) * ((1 + v) * (1 + w))))
        = (9 * (1 + x)) * (1105 * ((1 + u) * ((1 + v) * (1 + w)))) := by ring
      _ ≤ (10 * x) * (1512 * (u * (v * w))) := Nat.mul_le_mul hx h1105
      _ = 15120 * (x * (u * (v * w))) := by ring
  have hpos : 0 < x * (u * (v * w)) := by positivity
  have hcontra : 159120 * (x * (u * (v * w))) ≤ 136080 * (x * (u * (v * w))) := by
    calc 159120 * (x * (u * (v * w)))
        = 9945 * (16 * (x * (u * (v * w)))) := by ring
      _ = 9 * (9945 * ((1 + x) * ((1 + u) * ((1 + v) * (1 + w))))) := by rw [← heq]; ring
      _ ≤ 9 * (15120 * (x * (u * (v * w)))) := Nat.mul_le_mul_left 9 h9945
      _ = 136080 * (x * (u * (v * w))) := by ring
  have := Nat.le_of_mul_le_mul_right hcontra hpos
  omega

private lemma ne_nine_of_prime_ne_three {p e : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) : p ^ e ≠ 9 := by
  intro h
  have h1 : p ^ e = 3 ^ 2 := by simpa using h
  have h3d : 3 ∣ p ^ e := by rw [h1]; exact dvd_pow_self 3 (by norm_num)
  have h3p : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow h3d
  exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3p).symm

private lemma up_padic2_le3 : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n ≤ 3 → n = 6 ∨ n = 60 ∨ n = 90 := by
  intro n hn ha_padic
  obtain ⟨hpos, hprod, hself⟩ := unitary_product_eq hn
  have h2mem : 2 ∈ n.primeFactors := two_mem_primeFactors_of_up hn
  set O := n.primeFactors.erase 2
  set a := n.factorization 2
  have ha_le3 : a ≤ 3 := by
    have : a = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    omega
  have ha1 : 1 ≤ a := by
    have : a ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ h2mem)
    omega
  have hself_split : 2 ^ a * ∏ p ∈ O, p ^ n.factorization p = n := by
    have := Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem
    rwa [hself] at this
  have hprod_split :
      (1 + 2 ^ a) * ∏ p ∈ O, (1 + p ^ n.factorization p) =
      2 ^ (a + 1) * ∏ p ∈ O, p ^ n.factorization p := by
    have h1 := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
    calc (1 + 2 ^ a) * ∏ p ∈ O, (1 + p ^ n.factorization p)
        = 2 * n := h1.trans hprod
      _ = 2 * (2 ^ a * ∏ p ∈ O, p ^ n.factorization p) := by rw [hself_split]
      _ = 2 ^ (a + 1) * ∏ p ∈ O, p ^ n.factorization p := by ring
  have hO_info : ∀ p ∈ O, p.Prime ∧ p ≠ 2 ∧ 1 ≤ n.factorization p := by
    intro p hp
    obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
    have hne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hpm)
    exact ⟨Nat.prime_of_mem_primeFactors hpm, hp2, by omega⟩
  have hO_v2 : ∑ p ∈ O, (1 + p ^ n.factorization p).factorization 2 = a + 1 := by
    have hfac_eq := congrArg (fun m => m.factorization 2) hprod
    have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at hfac_eq
    have hsum_split := Finset.add_sum_erase n.primeFactors
      (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem
    have h2odd : (1 + 2 ^ a).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have h2a_even : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      intro h2d
      have : 2 ∣ 1 := (Nat.dvd_add_iff_left h2a_even).2 h2d
      norm_num at this
    rw [h2odd, zero_add] at hsum_split
    change ∑ p ∈ O, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 at hsum_split
    omega
  have hO_le_a1 : O.card ≤ a + 1 := by
    calc O.card = ∑ _p ∈ O, 1 := by simp
      _ ≤ ∑ p ∈ O, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hpp, hp2, hep⟩ := hO_info p hp
        have hodd := (odd_prime_pow_ge hpp hp2 hep).2
        have h2d : 2 ∣ 1 + p ^ n.factorization p := Nat.dvd_of_mod_eq_zero (by omega)
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 h2d
      _ = a + 1 := hO_v2
  have hcases : O.card = 0 ∨ O.card = 1 ∨ O.card = 2 ∨ O.card = 3 ∨ O.card = 4 := by omega
  rcases hcases with hc0 | hc1 | hc2 | hc3 | hc4
  · have hemp : O = ∅ := Finset.card_eq_zero.mp hc0
    rw [hemp, Finset.prod_empty, Finset.prod_empty, mul_one, mul_one, pow_succ] at hprod_split
    have : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
    omega
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
    have hpmem : p ∈ O := by rw [hp_eq]; exact Finset.mem_singleton_self p
    obtain ⟨hpp, hp2, hep⟩ := hO_info p hpmem
    rw [hp_eq, Finset.prod_singleton, Finset.prod_singleton] at hprod_split
    rw [hp_eq, Finset.prod_singleton] at hself_split
    obtain ⟨ha_eq1, hQeq⟩ := case_card1 ha1 (odd_prime_pow_ge hpp hp2 hep).1 hprod_split
    left
    rw [← hself_split, ha_eq1, hQeq]
    norm_num
  · obtain ⟨p, q, hpq, hOeq⟩ := Finset.card_eq_two.mp hc2
    have hpmem : p ∈ O := by rw [hOeq]; simp
    have hqmem : q ∈ O := by rw [hOeq]; simp
    obtain ⟨hpp, hp2, hep⟩ := hO_info p hpmem
    obtain ⟨hqp, hq2, heq⟩ := hO_info q hqmem
    rw [hOeq, Finset.prod_pair hpq, Finset.prod_pair hpq] at hprod_split
    rw [hOeq, Finset.prod_pair hpq] at hself_split
    obtain ⟨hP3, hPodd⟩ := odd_prime_pow_ge hpp hp2 hep
    obtain ⟨hQ3, hQodd⟩ := odd_prime_pow_ge hqp hq2 heq
    have hPneQ := prime_pow_ne_of_prime_ne hpp hqp hpq hep heq
    rcases case_card2 ha1 hP3 hQ3 hPodd hQodd hPneQ hprod_split with h60 | h90
    · right; left; rw [← hself_split]; exact h60
    · right; right; rw [← hself_split]; exact h90
  · obtain ⟨p, q, r, hpq, hpr, hqr, hOeq⟩ := Finset.card_eq_three.mp hc3
    have hpmem : p ∈ O := by rw [hOeq]; simp
    have hqmem : q ∈ O := by rw [hOeq]; simp
    have hrmem : r ∈ O := by rw [hOeq]; simp
    obtain ⟨hpp, hp2, hep⟩ := hO_info p hpmem
    obtain ⟨hqp, hq2, heq⟩ := hO_info q hqmem
    obtain ⟨hrp, hr2, her⟩ := hO_info r hrmem
    have hprod3 : ∏ x ∈ O, (1 + x ^ n.factorization x) =
        (1 + p ^ n.factorization p) * ((1 + q ^ n.factorization q) * (1 + r ^ n.factorization r)) := by
      rw [hOeq, Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_pair hqr]
    have hself3 : ∏ x ∈ O, x ^ n.factorization x =
        p ^ n.factorization p * (q ^ n.factorization q * r ^ n.factorization r) := by
      rw [hOeq, Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_pair hqr]
    rw [hprod3, hself3] at hprod_split
    obtain ⟨hP3, hPodd⟩ := odd_prime_pow_ge hpp hp2 hep
    obtain ⟨hQ3, hQodd⟩ := odd_prime_pow_ge hqp hq2 heq
    obtain ⟨hR3, hRodd⟩ := odd_prime_pow_ge hrp hr2 her
    have hPQ := prime_pow_ne_of_prime_ne hpp hqp hpq hep heq
    have hPR := prime_pow_ne_of_prime_ne hpp hrp hpr hep her
    have hQR := prime_pow_ne_of_prime_ne hqp hrp hqr heq her
    have ha23 : a = 2 ∨ a = 3 := by omega
    exfalso
    rcases ha23 with ha2_eq | ha3_eq
    · have hsum3 : (1 + p ^ n.factorization p).factorization 2 +
          ((1 + q ^ n.factorization q).factorization 2 + (1 + r ^ n.factorization r).factorization 2) = 3 := by
        rw [hOeq, Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_pair hqr, ha2_eq] at hO_v2
        exact hO_v2
      have hv_ge1 : ∀ x : ℕ, x % 2 = 1 → 1 ≤ (1 + x).factorization 2 := fun x hx =>
        (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 (Nat.dvd_of_mod_eq_zero (by omega))
      have hvP1 : (1 + p ^ n.factorization p).factorization 2 = 1 := by
        have := hv_ge1 _ hPodd; have := hv_ge1 _ hQodd; have := hv_ge1 _ hRodd; omega
      have hvQ1 : (1 + q ^ n.factorization q).factorization 2 = 1 := by
        have := hv_ge1 _ hPodd; have := hv_ge1 _ hQodd; have := hv_ge1 _ hRodd; omega
      have hvR1 : (1 + r ^ n.factorization r).factorization 2 = 1 := by
        have := hv_ge1 _ hPodd; have := hv_ge1 _ hQodd; have := hv_ge1 _ hRodd; omega
      have hmod4 : ∀ x : ℕ, 3 ≤ x → x % 2 = 1 → (1 + x).factorization 2 = 1 → 5 ≤ x ∧ x % 4 = 1 := by
        intro x hx3 hxodd hv1
        have hnot4 : ¬ 4 ∣ 1 + x := by
          intro h4
          have : 2 ≤ (1 + x).factorization 2 :=
            (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1 (by simpa using h4)
          omega
        omega
      obtain ⟨hP5, hP4⟩ := hmod4 _ hP3 hPodd hvP1
      obtain ⟨hQ5, hQ4⟩ := hmod4 _ hQ3 hQodd hvQ1
      obtain ⟨hR5, hR4⟩ := hmod4 _ hR3 hRodd hvR1
      rw [ha2_eq] at hprod_split
      exact case_card3_a2 hP5 hQ5 hR5 hP4 hQ4 hR4 hPQ hPR hQR (by simpa using hprod_split)
    · rw [ha3_eq] at hprod_split
      have heq16 : 9 * ((1 + p ^ n.factorization p) * ((1 + q ^ n.factorization q) * (1 + r ^ n.factorization r))) =
          16 * (p ^ n.factorization p * (q ^ n.factorization q * r ^ n.factorization r)) := by
        simpa using hprod_split
      have h9dvd : 9 ∣ p ^ n.factorization p * (q ^ n.factorization q * r ^ n.factorization r) := by
        have h9_16 : 9 ∣ 16 * (p ^ n.factorization p * (q ^ n.factorization q * r ^ n.factorization r)) :=
          ⟨(1 + p ^ n.factorization p) * ((1 + q ^ n.factorization q) * (1 + r ^ n.factorization r)), heq16.symm⟩
        exact (show Nat.Coprime 9 16 by decide).dvd_of_dvd_mul_left h9_16
      have h3dvd : 3 ∣ p ^ n.factorization p * (q ^ n.factorization q * r ^ n.factorization r) :=
        dvd_trans (by decide : 3 ∣ 9) h9dvd
      have h3_one : p = 3 ∨ q = 3 ∨ r = 3 := by
        rcases Nat.prime_three.dvd_mul.mp h3dvd with h3P | h3QR
        · left; exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).1 (Nat.prime_three.dvd_of_dvd_pow h3P)).symm
        · rcases Nat.prime_three.dvd_mul.mp h3QR with h3Q | h3R
          · right; left; exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).1 (Nat.prime_three.dvd_of_dvd_pow h3Q)).symm
          · right; right; exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hrp).1 (Nat.prime_three.dvd_of_dvd_pow h3R)).symm
      rcases h3_one with hp3 | hq3 | hr3
      · subst hp3
        exact case_card3_a3_prime (ea := n.factorization 3) hqp hrp hpq hpr hqr hq2 hr2 heq her h9dvd heq16
      · subst hq3
        exact case_card3_a3_prime (ea := n.factorization 3) hpp hrp hpq.symm hqr hpr hp2 hr2 hep her
          (by convert h9dvd using 1; ring) (by convert heq16 using 1 <;> ring)
      · subst hr3
        exact case_card3_a3_prime (ea := n.factorization 3) hpp hqp hpr.symm hqr.symm hpq hp2 hq2 hep heq
          (by convert h9dvd using 1; ring) (by convert heq16 using 1 <;> ring)
  · -- O.card = 4 -> forces a = 3, 9 ∣ n (so 3 ∈ O and 9 ≤ 3^(v_3 n)), and all 4 odd prime powers ≡ 1 (mod 4)
    exfalso
    have ha3 : a = 3 := by omega
    rw [ha3] at hprod_split hO_v2
    have h9dvd_prod : 9 ∣ ∏ p ∈ O, p ^ n.factorization p := by
      have h9_16 : 9 ∣ 16 * ∏ p ∈ O, p ^ n.factorization p :=
        ⟨∏ p ∈ O, (1 + p ^ n.factorization p), by simpa using hprod_split.symm⟩
      exact (show Nat.Coprime 9 16 by decide).dvd_of_dvd_mul_left h9_16
    have h3dvd_prod : 3 ∣ ∏ p ∈ O, p ^ n.factorization p := dvd_trans (by decide : 3 ∣ 9) h9dvd_prod
    obtain ⟨p3, hp3_mem, h3dvd_p3⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h3dvd_prod
    obtain ⟨hp3_prime, _, _⟩ := hO_info p3 hp3_mem
    have hp3_eq : p3 = 3 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp3_prime).1 (Nat.prime_three.dvd_of_dvd_pow h3dvd_p3)).symm
    have h3mem : 3 ∈ O := hp3_eq ▸ hp3_mem
    set O' := O.erase 3
    have hO'_card : O'.card = 3 := by
      have hce : O'.card = O.card - 1 := Finset.card_erase_of_mem h3mem
      omega
    obtain ⟨q, r, s, hqr, hqs, hrs, hO'eq⟩ := Finset.card_eq_three.mp hO'_card
    have hq_mem' : q ∈ O' := by rw [hO'eq]; simp
    have hr_mem' : r ∈ O' := by rw [hO'eq]; simp
    have hs_mem' : s ∈ O' := by rw [hO'eq]; simp
    have hq3 : q ≠ 3 := (Finset.mem_erase.mp hq_mem').1
    have hr3 : r ≠ 3 := (Finset.mem_erase.mp hr_mem').1
    have hs3 : s ≠ 3 := (Finset.mem_erase.mp hs_mem').1
    have hq_mem : q ∈ O := (Finset.mem_erase.mp hq_mem').2
    have hr_mem : r ∈ O := (Finset.mem_erase.mp hr_mem').2
    have hs_mem : s ∈ O := (Finset.mem_erase.mp hs_mem').2
    obtain ⟨hqp, hq2, heq⟩ := hO_info q hq_mem
    obtain ⟨hrp, hr2, her⟩ := hO_info r hr_mem
    obtain ⟨hsp, hs2, hes⟩ := hO_info s hs_mem
    have hO_eq_ins : O = insert 3 O' := (Finset.insert_erase h3mem).symm
    have hprod_O : ∏ x ∈ O, (1 + x ^ n.factorization x) =
        (1 + 3 ^ n.factorization 3) * ((1 + q ^ n.factorization q) *
          ((1 + r ^ n.factorization r) * (1 + s ^ n.factorization s))) := by
      rw [← Finset.mul_prod_erase O (fun x => 1 + x ^ n.factorization x) h3mem]
      change (1 + 3 ^ n.factorization 3) * ∏ x ∈ O', (1 + x ^ n.factorization x) = _
      rw [hO'eq, Finset.prod_insert (by simp [hqr, hqs]), Finset.prod_pair hrs]
    have hself_O : ∏ x ∈ O, x ^ n.factorization x =
        3 ^ n.factorization 3 * (q ^ n.factorization q * (r ^ n.factorization r * s ^ n.factorization s)) := by
      rw [← Finset.mul_prod_erase O (fun x => x ^ n.factorization x) h3mem]
      change 3 ^ n.factorization 3 * ∏ x ∈ O', x ^ n.factorization x = _
      rw [hO'eq, Finset.prod_insert (by simp [hqr, hqs]), Finset.prod_pair hrs]
    rw [hprod_O, hself_O] at hprod_split
    have heq16 : 9 * ((1 + 3 ^ n.factorization 3) * ((1 + q ^ n.factorization q) *
        ((1 + r ^ n.factorization r) * (1 + s ^ n.factorization s)))) =
        16 * (3 ^ n.factorization 3 * (q ^ n.factorization q * (r ^ n.factorization r * s ^ n.factorization s))) := by
      simpa using hprod_split
    -- 9 ∣ 3^(n.factorization 3)
    have h9_3 : 9 ≤ 3 ^ n.factorization 3 := by
      rw [hself_O] at h9dvd_prod
      have hcop_q : Nat.Coprime 9 (q ^ n.factorization q) :=
        ((Nat.prime_three.coprime_iff_not_dvd.2 (fun h => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).1 h).symm)).pow_left 2).pow_right _
      have hcop_r : Nat.Coprime 9 (r ^ n.factorization r) :=
        ((Nat.prime_three.coprime_iff_not_dvd.2 (fun h => hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hrp).1 h).symm)).pow_left 2).pow_right _
      have hcop_s : Nat.Coprime 9 (s ^ n.factorization s) :=
        ((Nat.prime_three.coprime_iff_not_dvd.2 (fun h => hs3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hsp).1 h).symm)).pow_left 2).pow_right _
      have h9d3 : 9 ∣ 3 ^ n.factorization 3 :=
        (hcop_q.mul_right (hcop_r.mul_right hcop_s)).dvd_of_dvd_mul_right h9dvd_prod
      exact Nat.le_of_dvd (by positivity) h9d3
    -- All four odd prime powers have v_2(1 + x) = 1, so q^e, r^e, s^e ≥ 5 and ≡ 1 (mod 4)
    have hsum4 : (1 + 3 ^ n.factorization 3).factorization 2 +
        ((1 + q ^ n.factorization q).factorization 2 +
          ((1 + r ^ n.factorization r).factorization 2 + (1 + s ^ n.factorization s).factorization 2)) = 4 := by
      rw [← Finset.add_sum_erase O (fun x => (1 + x ^ n.factorization x).factorization 2) h3mem] at hO_v2
      change (1 + 3 ^ n.factorization 3).factorization 2 +
        ∑ x ∈ O', (1 + x ^ n.factorization x).factorization 2 = 4 at hO_v2
      rw [hO'eq, Finset.sum_insert (by simp [hqr, hqs]), Finset.sum_pair hrs] at hO_v2
      exact hO_v2
    obtain ⟨_, h3odd⟩ := odd_prime_pow_ge Nat.prime_three (by norm_num) (hO_info 3 h3mem).2.2
    obtain ⟨hQ3, hQodd⟩ := odd_prime_pow_ge hqp hq2 heq
    obtain ⟨hR3, hRodd⟩ := odd_prime_pow_ge hrp hr2 her
    obtain ⟨hS3, hSodd⟩ := odd_prime_pow_ge hsp hs2 hes
    have hv_ge1 : ∀ x : ℕ, x % 2 = 1 → 1 ≤ (1 + x).factorization 2 := fun x hx =>
      (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 (Nat.dvd_of_mod_eq_zero (by omega))
    have hvQ1 : (1 + q ^ n.factorization q).factorization 2 = 1 := by
      have := hv_ge1 _ h3odd; have := hv_ge1 _ hQodd; have := hv_ge1 _ hRodd; have := hv_ge1 _ hSodd; omega
    have hvR1 : (1 + r ^ n.factorization r).factorization 2 = 1 := by
      have := hv_ge1 _ h3odd; have := hv_ge1 _ hQodd; have := hv_ge1 _ hRodd; have := hv_ge1 _ hSodd; omega
    have hvS1 : (1 + s ^ n.factorization s).factorization 2 = 1 := by
      have := hv_ge1 _ h3odd; have := hv_ge1 _ hQodd; have := hv_ge1 _ hRodd; have := hv_ge1 _ hSodd; omega
    have hmod4 : ∀ x : ℕ, 3 ≤ x → x % 2 = 1 → (1 + x).factorization 2 = 1 → 5 ≤ x ∧ x % 4 = 1 := by
      intro x hx3 hxodd hv1
      have hnot4 : ¬ 4 ∣ 1 + x := by
        intro h4
        have : 2 ≤ (1 + x).factorization 2 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1 (by simpa using h4)
        omega
      omega
    obtain ⟨hQ5, hQ4⟩ := hmod4 _ hQ3 hQodd hvQ1
    obtain ⟨hR5, hR4⟩ := hmod4 _ hR3 hRodd hvR1
    obtain ⟨hS5, hS4⟩ := hmod4 _ hS3 hSodd hvS1
    exact case_card4_a3_bound h9_3 hQ5 hR5 hS5 hQ4 hR4 hS4
      (ne_nine_of_prime_ne_three hqp hq3)
      (ne_nine_of_prime_ne_three hrp hr3)
      (ne_nine_of_prime_ne_three hsp hs3)
      (prime_pow_ne_of_prime_ne hqp hrp hqr heq her)
      (prime_pow_ne_of_prime_ne hqp hsp hqs heq hes)
      (prime_pow_ne_of_prime_ne hrp hsp hrs her hes)
      heq16


private lemma a4_card3_caseA {x y z : ℕ} (hx3 : 3 ≤ x) (hy5 : 5 ≤ y) (hz5 : 5 ≤ z)
    (hy4 : y % 4 = 1) (hz4 : z % 4 = 1) (hy9 : y ≠ 9) (hz9 : z ≠ 9) (hyz : y ≠ z)
    (hineq : 16 * (x * (y * z)) ≤ 9 * ((1 + x) * ((1 + y) * (1 + z)))) : False := by
  have hord : ∀ u v : ℕ, 5 ≤ u → u < v → u % 4 = 1 → v % 4 = 1 → u ≠ 9 → v ≠ 9 →
      65 * ((1 + u) * (1 + v)) ≤ 84 * (u * v) := by
    intro u v hu huv hu4 hv4 hu9 hv9
    have hv13 : 13 ≤ v := by omega
    have h1 : 5 * (1 + u) ≤ 6 * u := by omega
    have h2 : 13 * (1 + v) ≤ 14 * v := by omega
    calc 65 * ((1 + u) * (1 + v)) = (5 * (1 + u)) * (13 * (1 + v)) := by ring
      _ ≤ (6 * u) * (14 * v) := Nat.mul_le_mul h1 h2
      _ = 84 * (u * v) := by ring
  have h65 : 65 * ((1 + y) * (1 + z)) ≤ 84 * (y * z) := by
    rcases lt_or_gt_of_ne hyz with hlt | hgt
    · exact hord y z hy5 hlt hy4 hz4 hy9 hz9
    · have := hord z y hz5 hgt hz4 hy4 hz9 hy9; linarith
  have hx : 3 * (1 + x) ≤ 4 * x := by omega
  have h195 : 195 * ((1 + x) * ((1 + y) * (1 + z))) ≤ 336 * (x * (y * z)) := by
    calc 195 * ((1 + x) * ((1 + y) * (1 + z))) = (3 * (1 + x)) * (65 * ((1 + y) * (1 + z))) := by ring
      _ ≤ (4 * x) * (84 * (y * z)) := Nat.mul_le_mul hx h65
      _ = 336 * (x * (y * z)) := by ring
  have hpos : 0 < x * (y * z) := by positivity
  have hcontra : 3120 * (x * (y * z)) ≤ 3024 * (x * (y * z)) := by
    calc 3120 * (x * (y * z)) = 195 * (16 * (x * (y * z))) := by ring
      _ ≤ 195 * (9 * ((1 + x) * ((1 + y) * (1 + z)))) := Nat.mul_le_mul_left 195 hineq
      _ = 9 * (195 * ((1 + x) * ((1 + y) * (1 + z)))) := by ring
      _ ≤ 9 * (336 * (x * (y * z))) := Nat.mul_le_mul_left 9 h195
      _ = 3024 * (x * (y * z)) := by ring
  have := Nat.le_of_mul_le_mul_right hcontra hpos
  omega

private lemma a4_card3_caseB {x y z : ℕ} (hx11 : 11 ≤ x) (hy5 : 5 ≤ y) (hz5 : 5 ≤ z)
    (hy4 : y % 4 = 1) (hz4 : z % 4 = 1) (hyz : y ≠ z)
    (hineq : 16 * (x * (y * z)) ≤ 9 * ((1 + x) * ((1 + y) * (1 + z)))) : False := by
  have hord : ∀ u v : ℕ, 5 ≤ u → u < v → u % 4 = 1 → v % 4 = 1 →
      45 * ((1 + u) * (1 + v)) ≤ 60 * (u * v) := by
    intro u v hu huv hu4 hv4
    have hv9 : 9 ≤ v := by omega
    have h1 : 5 * (1 + u) ≤ 6 * u := by omega
    have h2 : 9 * (1 + v) ≤ 10 * v := by omega
    calc 45 * ((1 + u) * (1 + v)) = (5 * (1 + u)) * (9 * (1 + v)) := by ring
      _ ≤ (6 * u) * (10 * v) := Nat.mul_le_mul h1 h2
      _ = 60 * (u * v) := by ring
  have h45 : 45 * ((1 + y) * (1 + z)) ≤ 60 * (y * z) := by
    rcases lt_or_gt_of_ne hyz with hlt | hgt
    · exact hord y z hy5 hlt hy4 hz4
    · have := hord z y hz5 hgt hz4 hy4; linarith
  have hx : 11 * (1 + x) ≤ 12 * x := by omega
  have h495 : 495 * ((1 + x) * ((1 + y) * (1 + z))) ≤ 720 * (x * (y * z)) := by
    calc 495 * ((1 + x) * ((1 + y) * (1 + z))) = (11 * (1 + x)) * (45 * ((1 + y) * (1 + z))) := by ring
      _ ≤ (12 * x) * (60 * (y * z)) := Nat.mul_le_mul hx h45
      _ = 720 * (x * (y * z)) := by ring
  have hpos : 0 < x * (y * z) := by positivity
  have hcontra : 7920 * (x * (y * z)) ≤ 6480 * (x * (y * z)) := by
    calc 7920 * (x * (y * z)) = 495 * (16 * (x * (y * z))) := by ring
      _ ≤ 495 * (9 * ((1 + x) * ((1 + y) * (1 + z)))) := Nat.mul_le_mul_left 495 hineq
      _ = 9 * (495 * ((1 + x) * ((1 + y) * (1 + z)))) := by ring
      _ ≤ 9 * (720 * (x * (y * z))) := Nat.mul_le_mul_left 9 h495
      _ = 6480 * (x * (y * z)) := by ring
  have := Nat.le_of_mul_le_mul_right hcontra hpos
  omega

private lemma a4_card4_contra {a b c d : ℕ}
    (ha5 : 5 ≤ a) (hb5 : 5 ≤ b) (hc5 : 5 ≤ c) (hd5 : 5 ≤ d)
    (ha4 : a % 4 = 1) (hb4 : b % 4 = 1) (hc4 : c % 4 = 1) (hd4 : d % 4 = 1)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hineq : 16 * (a * (b * (c * d))) ≤ 9 * ((1 + a) * ((1 + b) * ((1 + c) * (1 + d))))) : False := by
  have hord4 : ∀ u v w z : ℕ, 5 ≤ u → u < v → v < w → w < z →
      u % 4 = 1 → v % 4 = 1 → w % 4 = 1 → z % 4 = 1 →
      9945 * ((1 + u) * ((1 + v) * ((1 + w) * (1 + z)))) ≤ 15120 * (u * (v * (w * z))) := by
    intro u v w z hu huv hvw hwz hu4 hv4 hw4 hz4
    have hv9 : 9 ≤ v := by omega
    have hw13 : 13 ≤ w := by omega
    have hz17 : 17 ≤ z := by omega
    have h1 : 5 * (1 + u) ≤ 6 * u := by omega
    have h2 : 9 * (1 + v) ≤ 10 * v := by omega
    have h3 : 13 * (1 + w) ≤ 14 * w := by omega
    have h4 : 17 * (1 + z) ≤ 18 * z := by omega
    have h12 : 45 * ((1 + u) * (1 + v)) ≤ 60 * (u * v) := by
      calc 45 * ((1 + u) * (1 + v)) = (5 * (1 + u)) * (9 * (1 + v)) := by ring
        _ ≤ (6 * u) * (10 * v) := Nat.mul_le_mul h1 h2
        _ = 60 * (u * v) := by ring
    have h34 : 221 * ((1 + w) * (1 + z)) ≤ 252 * (w * z) := by
      calc 221 * ((1 + w) * (1 + z)) = (13 * (1 + w)) * (17 * (1 + z)) := by ring
        _ ≤ (14 * w) * (18 * z) := Nat.mul_le_mul h3 h4
        _ = 252 * (w * z) := by ring
    calc 9945 * ((1 + u) * ((1 + v) * ((1 + w) * (1 + z))))
        = (45 * ((1 + u) * (1 + v))) * (221 * ((1 + w) * (1 + z))) := by ring
      _ ≤ (60 * (u * v)) * (252 * (w * z)) := Nat.mul_le_mul h12 h34
      _ = 15120 * (u * (v * (w * z))) := by ring
  -- Sort {a, b, c, d} via Finset.sort or simple min/max? Even simpler: sort 4 distinct elements via List.mergeSort!
  set S : Finset ℕ := {a, b, c, d}
  have hScard : S.card = 4 := by
    simp [S, Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
  have hSprod : ∏ x ∈ S, x = a * (b * (c * d)) := by
    rw [Finset.prod_insert (by simp [hab, hac, had]),
      Finset.prod_insert (by simp [hbc, hbd]), Finset.prod_pair hcd]
  have hSprod1 : ∏ x ∈ S, (1 + x) = (1 + a) * ((1 + b) * ((1 + c) * (1 + d))) := by
    rw [Finset.prod_insert (by simp [hab, hac, had]),
      Finset.prod_insert (by simp [hbc, hbd]), Finset.prod_pair hcd]
  set L := S.sort (· ≤ ·)
  have hLlen : L.length = 4 := by rw [Finset.length_sort, hScard]
  have hLnd : L.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hLsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  match hL : L with
  | [u, v, w, z] =>
    have hmem_all : ∀ x ∈ ([u, v, w, z] : List ℕ), 5 ≤ x ∧ x % 4 = 1 := by
      intro x hx
      have hxS : x ∈ S := (Finset.mem_sort (· ≤ ·)).mp (hL ▸ hx)
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
      rcases hxS with rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
    have hnd := hL ▸ hLnd
    have hps := hL ▸ hLsorted
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hps
    have huv : u < v := lt_of_le_of_ne (hps.1 v (Or.inl rfl)) hnd.1.1
    have hvw : v < w := lt_of_le_of_ne (hps.2.1 w (Or.inl rfl)) hnd.2.1.1
    have hwz : w < z := lt_of_le_of_ne (hps.2.2.1 z rfl) hnd.2.2.1
    have hprod_eq : u * (v * (w * z)) = a * (b * (c * d)) := by
      rw [← hSprod, ← Finset.prod_toList]
      have hperm : S.toList.Perm [u, v, w, z] := by
        rw [← hL]
        exact (Finset.sort_perm_toList S (· ≤ ·)).symm
      simpa [mul_assoc] using hperm.prod_eq.symm
    have hprod1_eq : (1 + u) * ((1 + v) * ((1 + w) * (1 + z))) = (1 + a) * ((1 + b) * ((1 + c) * (1 + d))) := by
      rw [← hSprod1, ← Finset.prod_toList]
      have hperm : S.toList.Perm [u, v, w, z] := by
        rw [← hL]
        exact (Finset.sort_perm_toList S (· ≤ ·)).symm
      have hmp := (hperm.map (fun x => 1 + x)).prod_eq.symm
      simpa [mul_assoc] using hmp
    have h9945 := hord4 u v w z (hmem_all u (by simp)).1 huv hvw hwz
      (hmem_all u (by simp)).2 (hmem_all v (by simp)).2 (hmem_all w (by simp)).2 (hmem_all z (by simp)).2
    rw [hprod_eq, hprod1_eq] at h9945
    have hpos : 0 < a * (b * (c * d)) := by positivity
    have hcontra : 159120 * (a * (b * (c * d))) ≤ 136080 * (a * (b * (c * d))) := by
      calc 159120 * (a * (b * (c * d))) = 9945 * (16 * (a * (b * (c * d)))) := by ring
        _ ≤ 9945 * (9 * ((1 + a) * ((1 + b) * ((1 + c) * (1 + d))))) := Nat.mul_le_mul_left 9945 hineq
        _ = 9 * (9945 * ((1 + a) * ((1 + b) * ((1 + c) * (1 + d))))) := by ring
        _ ≤ 9 * (15120 * (a * (b * (c * d)))) := Nat.mul_le_mul_left 9 h9945
        _ = 136080 * (a * (b * (c * d))) := by ring
    have := Nat.le_of_mul_le_mul_right hcontra hpos
    omega
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp [hL] at hLlen

private lemma a4_card3_dispatch {p q r ep eq er : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hep : 1 ≤ ep) (heq : 1 ≤ eq) (her : 1 ≤ er)
    (hv_p : (1 + p ^ ep).factorization 2 = 2)
    (hv_q : (1 + q ^ eq).factorization 2 = 1)
    (hv_r : (1 + r ^ er).factorization 2 = 1)
    (hineq : 16 * (p ^ ep * (q ^ eq * r ^ er)) ≤ 9 * ((1 + p ^ ep) * ((1 + q ^ eq) * (1 + r ^ er)))) : False := by
  have hmod4 : ∀ x : ℕ, 3 ≤ x → x % 2 = 1 → (1 + x).factorization 2 = 1 → 5 ≤ x ∧ x % 4 = 1 := by
    intro x hx3 hxodd hv1
    have hnot4 : ¬ 4 ∣ 1 + x := by
      intro h4
      have : 2 ≤ (1 + x).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1 (by simpa using h4)
      omega
    omega
  obtain ⟨hP3, hPodd⟩ := odd_prime_pow_ge hp hp2 hep
  obtain ⟨hQ3, hQodd⟩ := odd_prime_pow_ge hq hq2 heq
  obtain ⟨hR3, hRodd⟩ := odd_prime_pow_ge hr hr2 her
  obtain ⟨hQ5, hQ4⟩ := hmod4 _ hQ3 hQodd hv_q
  obtain ⟨hR5, hR4⟩ := hmod4 _ hR3 hRodd hv_r
  have hQR := prime_pow_ne_of_prime_ne hq hr hqr heq her
  by_cases hp3 : p = 3
  · subst hp3
    exact a4_card3_caseA hP3 hQ5 hR5 hQ4 hR4
      (ne_nine_of_prime_ne_three hq hpq.symm) (ne_nine_of_prime_ne_three hr hpr.symm) hQR hineq
  · have h4dvd : 4 ∣ 1 + p ^ ep := by
      have : 2 ^ 2 ∣ 1 + p ^ ep := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).2 (by omega)
      simpa using this
    have hnot8 : ¬ 8 ∣ 1 + p ^ ep := by
      intro h8
      have : 3 ≤ (1 + p ^ ep).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1 (by simpa using h8)
      omega
    have hPne3 : p ^ ep ≠ 3 := by
      intro h3
      have h3d : p ∣ 3 := h3 ▸ dvd_pow_self p (by omega)
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h3d)
    have hP11 : 11 ≤ p ^ ep := by omega
    exact a4_card3_caseB hP11 hQ5 hR5 hQ4 hR4 hQR hineq

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R10.H1 := by
  intro n hn ha_padic
  by_cases hle3 : padicValNat 2 n ≤ 3
  · exact up_padic2_le3 n hn hle3
  · exfalso
    obtain ⟨hpos, hprod, hself⟩ := unitary_product_eq hn
    have h2mem : 2 ∈ n.primeFactors := two_mem_primeFactors_of_up hn
    set O := n.primeFactors.erase 2
    set a := n.factorization 2
    have ha4 : a = 4 := by
      have : a = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
      omega
    have hself_split : 2 ^ a * ∏ p ∈ O, p ^ n.factorization p = n := by
      have := Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem
      rwa [hself] at this
    have hprod_split :
        (1 + 2 ^ a) * ∏ p ∈ O, (1 + p ^ n.factorization p) =
        2 ^ (a + 1) * ∏ p ∈ O, p ^ n.factorization p := by
      have h1 := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
      calc (1 + 2 ^ a) * ∏ p ∈ O, (1 + p ^ n.factorization p)
          = 2 * n := h1.trans hprod
        _ = 2 * (2 ^ a * ∏ p ∈ O, p ^ n.factorization p) := by rw [hself_split]
        _ = 2 ^ (a + 1) * ∏ p ∈ O, p ^ n.factorization p := by ring
    have hO_info : ∀ p ∈ O, p.Prime ∧ p ≠ 2 ∧ 1 ≤ n.factorization p := by
      intro p hp
      obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
      have hne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hpm)
      exact ⟨Nat.prime_of_mem_primeFactors hpm, hp2, by omega⟩
    have hO_v2 : ∑ p ∈ O, (1 + p ^ n.factorization p).factorization 2 = 5 := by
      have hfac_eq := congrArg (fun m => m.factorization 2) hprod
      have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
      rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply,
        Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two] at hfac_eq
      have hsum_split := Finset.add_sum_erase n.primeFactors
        (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem
      have h2odd : (1 + 2 ^ a).factorization 2 = 0 := by
        rw [ha4]; apply Nat.factorization_eq_zero_of_not_dvd; decide
      rw [h2odd, zero_add] at hsum_split
      change ∑ p ∈ O, (1 + p ^ n.factorization p).factorization 2 =
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 at hsum_split
      omega
    rw [ha4] at hprod_split
    have h17prime : Nat.Prime 17 := by decide
    have h17dvd_prod : 17 ∣ ∏ p ∈ O, p ^ n.factorization p := by
      have h17_32 : 17 ∣ 32 * ∏ p ∈ O, p ^ n.factorization p :=
        ⟨∏ p ∈ O, (1 + p ^ n.factorization p), by simpa using hprod_split.symm⟩
      exact (show Nat.Coprime 17 32 by decide).dvd_of_dvd_mul_left h17_32
    obtain ⟨p17, hp17_mem, h17dvd_p⟩ := (h17prime.prime.dvd_finsetProd_iff _).mp h17dvd_prod
    have hp17_eq : p17 = 17 :=
      ((Nat.prime_dvd_prime_iff_eq h17prime (hO_info p17 hp17_mem).1).1 (h17prime.dvd_of_dvd_pow h17dvd_p)).symm
    have h17mem : 17 ∈ O := hp17_eq ▸ hp17_mem
    set O' := O.erase 17
    have hv17 : (1 + 17 ^ n.factorization 17).factorization 2 = 1 := by
      have hmod4 : 17 ^ n.factorization 17 % 4 = 1 := by
        rw [Nat.pow_mod]; norm_num
      have h2d : 2 ∣ 1 + 17 ^ n.factorization 17 := Nat.dvd_of_mod_eq_zero (by omega)
      have hnot4 : ¬ 4 ∣ 1 + 17 ^ n.factorization 17 := by omega
      have hge1 : 1 ≤ (1 + 17 ^ n.factorization 17).factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 h2d
      have hlt2 : ¬ 2 ≤ (1 + 17 ^ n.factorization 17).factorization 2 := by
        intro h2
        exact hnot4 (by simpa using (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).2 h2)
      omega
    have hO'_v2 : ∑ p ∈ O', (1 + p ^ n.factorization p).factorization 2 = 4 := by
      have hs := Finset.add_sum_erase O (fun p => (1 + p ^ n.factorization p).factorization 2) h17mem
      change (1 + 17 ^ n.factorization 17).factorization 2 +
        ∑ p ∈ O', (1 + p ^ n.factorization p).factorization 2 = 5 at hs
      omega
    have hO'_le4 : O'.card ≤ 4 := by
      calc O'.card = ∑ _p ∈ O', 1 := by simp
        _ ≤ ∑ p ∈ O', (1 + p ^ n.factorization p).factorization 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hpp, hp2, hep⟩ := hO_info p (Finset.mem_erase.mp hp).2
          have hodd := (odd_prime_pow_ge hpp hp2 hep).2
          exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 (Nat.dvd_of_mod_eq_zero (by omega))
        _ = 4 := hO'_v2
    -- Key inequality: 16 * ∏_{p ∈ O'} p^e ≤ 9 * ∏_{p ∈ O'} (1 + p^e)
    have h16_9 : 16 * ∏ p ∈ O', p ^ n.factorization p ≤ 9 * ∏ p ∈ O', (1 + p ^ n.factorization p) := by
      have hsplit1 : ∏ p ∈ O, (1 + p ^ n.factorization p) =
          (1 + 17 ^ n.factorization 17) * ∏ p ∈ O', (1 + p ^ n.factorization p) :=
        (Finset.mul_prod_erase O (fun p => 1 + p ^ n.factorization p) h17mem).symm
      have hsplit2 : ∏ p ∈ O, p ^ n.factorization p =
          17 ^ n.factorization 17 * ∏ p ∈ O', p ^ n.factorization p :=
        (Finset.mul_prod_erase O (fun p => p ^ n.factorization p) h17mem).symm
      rw [hsplit1, hsplit2] at hprod_split
      have h17_ge : 17 ≤ 17 ^ n.factorization 17 := by
        calc 17 = 17 ^ 1 := (pow_one 17).symm
          _ ≤ 17 ^ n.factorization 17 := Nat.pow_le_pow_right (by norm_num) (hO_info 17 h17mem).2.2
      have h17_ub : 17 * (1 + 17 ^ n.factorization 17) ≤ 18 * 17 ^ n.factorization 17 := by omega
      have hmul_ineq : 32 * 17 ^ n.factorization 17 * ∏ p ∈ O', p ^ n.factorization p ≤
          18 * 17 ^ n.factorization 17 * ∏ p ∈ O', (1 + p ^ n.factorization p) := by
        calc 32 * 17 ^ n.factorization 17 * ∏ p ∈ O', p ^ n.factorization p
            = 2 ^ (4 + 1) * (17 ^ n.factorization 17 * ∏ p ∈ O', p ^ n.factorization p) := by ring
          _ = (1 + 2 ^ 4) * ((1 + 17 ^ n.factorization 17) * ∏ p ∈ O', (1 + p ^ n.factorization p)) := hprod_split.symm
          _ = (17 * (1 + 17 ^ n.factorization 17)) * ∏ p ∈ O', (1 + p ^ n.factorization p) := by ring
          _ ≤ (18 * 17 ^ n.factorization 17) * ∏ p ∈ O', (1 + p ^ n.factorization p) := Nat.mul_le_mul_right _ h17_ub
      have hpos17 : 0 < 2 * 17 ^ n.factorization 17 := by positivity
      have hcancel : (16 * ∏ p ∈ O', p ^ n.factorization p) * (2 * 17 ^ n.factorization 17) ≤
          (9 * ∏ p ∈ O', (1 + p ^ n.factorization p)) * (2 * 17 ^ n.factorization 17) := by
        linarith
      exact Nat.le_of_mul_le_mul_right hcancel hpos17
    have hO'_cases : O'.card = 0 ∨ O'.card = 1 ∨ O'.card = 2 ∨ O'.card = 3 ∨ O'.card = 4 := by omega
    rcases hO'_cases with hc0 | hc1 | hc2 | hc3 | hc4
    · have hemp : O' = ∅ := Finset.card_eq_zero.mp hc0
      rw [hemp, Finset.prod_empty, Finset.prod_empty] at h16_9
      omega
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
      have hpmem : p ∈ O := (Finset.mem_erase.mp (hp_eq ▸ Finset.mem_singleton_self p)).2
      obtain ⟨hpp, hp2, hep⟩ := hO_info p hpmem
      rw [hp_eq, Finset.prod_singleton, Finset.prod_singleton] at h16_9
      have hP3 := (odd_prime_pow_ge hpp hp2 hep).1
      omega
    · obtain ⟨p, q, hpq, hO'eq⟩ := Finset.card_eq_two.mp hc2
      have hpmem : p ∈ O := (Finset.mem_erase.mp (hO'eq ▸ by simp)).2
      have hqmem : q ∈ O := (Finset.mem_erase.mp (hO'eq ▸ by simp)).2
      obtain ⟨hpp, hp2, hep⟩ := hO_info p hpmem
      obtain ⟨hqp, hq2, heq⟩ := hO_info q hqmem
      rw [hO'eq, Finset.prod_pair hpq, Finset.prod_pair hpq] at h16_9
      obtain ⟨hP3, hPodd⟩ := odd_prime_pow_ge hpp hp2 hep
      obtain ⟨hQ3, hQodd⟩ := odd_prime_pow_ge hqp hq2 heq
      have hPQ := prime_pow_ne_of_prime_ne hpp hqp hpq hep heq
      have h15 : 15 * ((1 + p ^ n.factorization p) * (1 + q ^ n.factorization q)) ≤
          24 * (p ^ n.factorization p * q ^ n.factorization q) := by
        rcases lt_or_gt_of_ne hPQ with hlt | hgt
        · have hQ5 : 5 ≤ q ^ n.factorization q := by omega
          have h1 : 3 * (1 + p ^ n.factorization p) ≤ 4 * p ^ n.factorization p := by omega
          have h2 : 5 * (1 + q ^ n.factorization q) ≤ 6 * q ^ n.factorization q := by omega
          calc 15 * ((1 + p ^ n.factorization p) * (1 + q ^ n.factorization q))
              = (3 * (1 + p ^ n.factorization p)) * (5 * (1 + q ^ n.factorization q)) := by ring
            _ ≤ (4 * p ^ n.factorization p) * (6 * q ^ n.factorization q) := Nat.mul_le_mul h1 h2
            _ = 24 * (p ^ n.factorization p * q ^ n.factorization q) := by ring
        · have hP5 : 5 ≤ p ^ n.factorization p := by omega
          have h1 : 5 * (1 + p ^ n.factorization p) ≤ 6 * p ^ n.factorization p := by omega
          have h2 : 3 * (1 + q ^ n.factorization q) ≤ 4 * q ^ n.factorization q := by omega
          calc 15 * ((1 + p ^ n.factorization p) * (1 + q ^ n.factorization q))
              = (5 * (1 + p ^ n.factorization p)) * (3 * (1 + q ^ n.factorization q)) := by ring
            _ ≤ (6 * p ^ n.factorization p) * (4 * q ^ n.factorization q) := Nat.mul_le_mul h1 h2
            _ = 24 * (p ^ n.factorization p * q ^ n.factorization q) := by ring
      have hposPQ : 0 < p ^ n.factorization p * q ^ n.factorization q := by positivity
      have hcontra : 240 * (p ^ n.factorization p * q ^ n.factorization q) ≤
          216 * (p ^ n.factorization p * q ^ n.factorization q) := by
        calc 240 * (p ^ n.factorization p * q ^ n.factorization q)
            = 15 * (16 * (p ^ n.factorization p * q ^ n.factorization q)) := by ring
          _ ≤ 15 * (9 * ((1 + p ^ n.factorization p) * (1 + q ^ n.factorization q))) := Nat.mul_le_mul_left 15 h16_9
          _ = 9 * (15 * ((1 + p ^ n.factorization p) * (1 + q ^ n.factorization q))) := by ring
          _ ≤ 9 * (24 * (p ^ n.factorization p * q ^ n.factorization q)) := Nat.mul_le_mul_left 9 h15
          _ = 216 * (p ^ n.factorization p * q ^ n.factorization q) := by ring
      have := Nat.le_of_mul_le_mul_right hcontra hposPQ
      omega
    · obtain ⟨p, q, r, hpq, hpr, hqr, hO'eq⟩ := Finset.card_eq_three.mp hc3
      have hpmem : p ∈ O := (Finset.mem_erase.mp (hO'eq ▸ by simp)).2
      have hqmem : q ∈ O := (Finset.mem_erase.mp (hO'eq ▸ by simp)).2
      have hrmem : r ∈ O := (Finset.mem_erase.mp (hO'eq ▸ by simp)).2
      obtain ⟨hpp, hp2, hep⟩ := hO_info p hpmem
      obtain ⟨hqp, hq2, heq⟩ := hO_info q hqmem
      obtain ⟨hrp, hr2, her⟩ := hO_info r hrmem
      have hprod3 : ∏ x ∈ O', (1 + x ^ n.factorization x) =
          (1 + p ^ n.factorization p) * ((1 + q ^ n.factorization q) * (1 + r ^ n.factorization r)) := by
        rw [hO'eq, Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_pair hqr]
      have hself3 : ∏ x ∈ O', x ^ n.factorization x =
          p ^ n.factorization p * (q ^ n.factorization q * r ^ n.factorization r) := by
        rw [hO'eq, Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_pair hqr]
      rw [hprod3, hself3] at h16_9
      have hsum3 : (1 + p ^ n.factorization p).factorization 2 +
          ((1 + q ^ n.factorization q).factorization 2 + (1 + r ^ n.factorization r).factorization 2) = 4 := by
        rw [hO'eq, Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_pair hqr] at hO'_v2
        exact hO'_v2
      have hv_ge1 : ∀ x : ℕ, x % 2 = 1 → 1 ≤ (1 + x).factorization 2 := fun x hx =>
        (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 (Nat.dvd_of_mod_eq_zero (by omega))
      have hvP := hv_ge1 _ (odd_prime_pow_ge hpp hp2 hep).2
      have hvQ := hv_ge1 _ (odd_prime_pow_ge hqp hq2 heq).2
      have hvR := hv_ge1 _ (odd_prime_pow_ge hrp hr2 her).2
      have hsplit : ((1 + p ^ n.factorization p).factorization 2 = 2 ∧
          (1 + q ^ n.factorization q).factorization 2 = 1 ∧ (1 + r ^ n.factorization r).factorization 2 = 1) ∨
        ((1 + q ^ n.factorization q).factorization 2 = 2 ∧
          (1 + p ^ n.factorization p).factorization 2 = 1 ∧ (1 + r ^ n.factorization r).factorization 2 = 1) ∨
        ((1 + r ^ n.factorization r).factorization 2 = 2 ∧
          (1 + p ^ n.factorization p).factorization 2 = 1 ∧ (1 + q ^ n.factorization q).factorization 2 = 1) := by omega
      rcases hsplit with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact a4_card3_dispatch hpp hqp hrp hp2 hq2 hr2 hpq hpr hqr hep heq her h1 h2 h3 h16_9
      · exact a4_card3_dispatch hqp hpp hrp hq2 hp2 hr2 hpq.symm hqr hpr heq hep her h1 h2 h3 (by linarith)
      · exact a4_card3_dispatch hrp hpp hqp hr2 hp2 hq2 hpr.symm hqr.symm hpq her hep heq h1 h2 h3 (by linarith)
    · -- O'.card = 4: all four have v_2(1 + x) = 1, hence ≥ 5 and ≡ 1 (mod 4)
      have hne4 : O'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p, hpm⟩ := hne4
      set O1 := O'.erase p
      have hO1c : O1.card = 3 := by have hce : O1.card = O'.card - 1 := Finset.card_erase_of_mem hpm; omega
      obtain ⟨q, r, s, hqr, hqs, hrs, hO1eq⟩ := Finset.card_eq_three.mp hO1c
      have hq1 : q ∈ O1 := hO1eq ▸ by simp
      have hr1 : r ∈ O1 := hO1eq ▸ by simp
      have hs1 : s ∈ O1 := hO1eq ▸ by simp
      have hpq : p ≠ q := (Finset.mem_erase.mp hq1).1.symm
      have hpr : p ≠ r := (Finset.mem_erase.mp hr1).1.symm
      have hps : p ≠ s := (Finset.mem_erase.mp hs1).1.symm
      obtain ⟨hpp, hp2, hep⟩ := hO_info p (Finset.mem_erase.mp hpm).2
      obtain ⟨hqp, hq2, heq⟩ := hO_info q (Finset.mem_erase.mp (Finset.mem_erase.mp hq1).2).2
      obtain ⟨hrp, hr2, her⟩ := hO_info r (Finset.mem_erase.mp (Finset.mem_erase.mp hr1).2).2
      obtain ⟨hsp, hs2, hes⟩ := hO_info s (Finset.mem_erase.mp (Finset.mem_erase.mp hs1).2).2
      have hprod4 : ∏ x ∈ O', (1 + x ^ n.factorization x) =
          (1 + p ^ n.factorization p) * ((1 + q ^ n.factorization q) *
            ((1 + r ^ n.factorization r) * (1 + s ^ n.factorization s))) := by
        rw [← Finset.mul_prod_erase O' (fun x => 1 + x ^ n.factorization x) hpm]
        change (1 + p ^ n.factorization p) * ∏ x ∈ O1, (1 + x ^ n.factorization x) = _
        rw [hO1eq, Finset.prod_insert (by simp [hqr, hqs]), Finset.prod_pair hrs]
      have hself4 : ∏ x ∈ O', x ^ n.factorization x =
          p ^ n.factorization p * (q ^ n.factorization q * (r ^ n.factorization r * s ^ n.factorization s)) := by
        rw [← Finset.mul_prod_erase O' (fun x => x ^ n.factorization x) hpm]
        change p ^ n.factorization p * ∏ x ∈ O1, x ^ n.factorization x = _
        rw [hO1eq, Finset.prod_insert (by simp [hqr, hqs]), Finset.prod_pair hrs]
      rw [hprod4, hself4] at h16_9
      have hsum4 : (1 + p ^ n.factorization p).factorization 2 +
          ((1 + q ^ n.factorization q).factorization 2 +
            ((1 + r ^ n.factorization r).factorization 2 + (1 + s ^ n.factorization s).factorization 2)) = 4 := by
        rw [← Finset.add_sum_erase O' (fun x => (1 + x ^ n.factorization x).factorization 2) hpm] at hO'_v2
        change (1 + p ^ n.factorization p).factorization 2 +
          ∑ x ∈ O1, (1 + x ^ n.factorization x).factorization 2 = 4 at hO'_v2
        rw [hO1eq, Finset.sum_insert (by simp [hqr, hqs]), Finset.sum_pair hrs] at hO'_v2
        exact hO'_v2
      obtain ⟨hP3, hPodd⟩ := odd_prime_pow_ge hpp hp2 hep
      obtain ⟨hQ3, hQodd⟩ := odd_prime_pow_ge hqp hq2 heq
      obtain ⟨hR3, hRodd⟩ := odd_prime_pow_ge hrp hr2 her
      obtain ⟨hS3, hSodd⟩ := odd_prime_pow_ge hsp hs2 hes
      have hv_ge1 : ∀ x : ℕ, x % 2 = 1 → 1 ≤ (1 + x).factorization 2 := fun x hx =>
        (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 (Nat.dvd_of_mod_eq_zero (by omega))
      have hvP1 : (1 + p ^ n.factorization p).factorization 2 = 1 := by
        have := hv_ge1 _ hPodd; have := hv_ge1 _ hQodd; have := hv_ge1 _ hRodd; have := hv_ge1 _ hSodd; omega
      have hvQ1 : (1 + q ^ n.factorization q).factorization 2 = 1 := by
        have := hv_ge1 _ hPodd; have := hv_ge1 _ hQodd; have := hv_ge1 _ hRodd; have := hv_ge1 _ hSodd; omega
      have hvR1 : (1 + r ^ n.factorization r).factorization 2 = 1 := by
        have := hv_ge1 _ hPodd; have := hv_ge1 _ hQodd; have := hv_ge1 _ hRodd; have := hv_ge1 _ hSodd; omega
      have hvS1 : (1 + s ^ n.factorization s).factorization 2 = 1 := by
        have := hv_ge1 _ hPodd; have := hv_ge1 _ hQodd; have := hv_ge1 _ hRodd; have := hv_ge1 _ hSodd; omega
      have hmod4 : ∀ x : ℕ, 3 ≤ x → x % 2 = 1 → (1 + x).factorization 2 = 1 → 5 ≤ x ∧ x % 4 = 1 := by
        intro x hx3 hxodd hv1
        have hnot4 : ¬ 4 ∣ 1 + x := by
          intro h4
          have : 2 ≤ (1 + x).factorization 2 :=
            (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1 (by simpa using h4)
          omega
        omega
      obtain ⟨hP5, hP4⟩ := hmod4 _ hP3 hPodd hvP1
      obtain ⟨hQ5, hQ4⟩ := hmod4 _ hQ3 hQodd hvQ1
      obtain ⟨hR5, hR4⟩ := hmod4 _ hR3 hRodd hvR1
      obtain ⟨hS5, hS4⟩ := hmod4 _ hS3 hSodd hvS1
      exact a4_card4_contra hP5 hQ5 hR5 hS5 hP4 hQ4 hR4 hS4
        (prime_pow_ne_of_prime_ne hpp hqp hpq hep heq)
        (prime_pow_ne_of_prime_ne hpp hrp hpr hep her)
        (prime_pow_ne_of_prime_ne hpp hsp hps hep hes)
        (prime_pow_ne_of_prime_ne hqp hrp hqr heq her)
        (prime_pow_ne_of_prime_ne hqp hsp hqs heq hes)
        (prime_pow_ne_of_prime_ne hrp hsp hrs her hes)
        h16_9
