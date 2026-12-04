import OMAReductions.R_mo_509919_R1_H1_R1

open OMA.S_mo_509919

private lemma sort_eq_of_list {s : Finset ℕ} {L : List ℕ}
    (hnd : L.Nodup) (hpair : L.Pairwise (· ≤ ·)) (hset : ∀ x, x ∈ s ↔ x ∈ L) :
    s.sort (· ≤ ·) = L := by
  have heq : L.toFinset = s := by
    ext x; simp [List.mem_toFinset, hset]
  rw [← heq]
  exact (List.toFinset_sort (· ≤ ·) hnd).2 hpair

private lemma divisors_prime {p : ℕ} (hp : p.Prime) :
    p.divisors.sort (· ≤ ·) = [1, p] := by
  have hp2 := hp.two_le
  apply sort_eq_of_list
  · simp; omega
  · simp; omega
  · intro x
    rw [Nat.mem_divisors]
    simp only [hp.ne_zero, ne_eq, not_false_eq_true, and_true, Nat.dvd_prime hp,
      List.mem_cons, List.not_mem_nil, or_false]

private lemma divisors_prime_sq {p : ℕ} (hp : p.Prime) :
    (p ^ 2).divisors.sort (· ≤ ·) = [1, p, p ^ 2] := by
  have hp2 := hp.two_le
  have h1 : 1 < p := by omega
  have h2 : p < p ^ 2 := by nlinarith
  apply sort_eq_of_list
  · simp; omega
  · simp; omega
  · intro x
    rw [Nat.mem_divisors]
    have hne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
    simp only [hne, ne_eq, not_false_eq_true, and_true, Nat.dvd_prime_pow hp,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨1, by omega, by simp⟩
      · exact ⟨2, by omega, by simp⟩

private lemma divisors_prime_cube {p : ℕ} (hp : p.Prime) :
    (p ^ 3).divisors.sort (· ≤ ·) = [1, p, p ^ 2, p ^ 3] := by
  have hp2 := hp.two_le
  have h1 : 1 < p := by omega
  have h2 : p < p ^ 2 := by nlinarith
  have h3 : p ^ 2 < p ^ 3 := by nlinarith
  apply sort_eq_of_list
  · simp; omega
  · simp; omega
  · intro x
    rw [Nat.mem_divisors]
    have hne : p ^ 3 ≠ 0 := pow_ne_zero 3 hp.ne_zero
    simp only [hne, ne_eq, not_false_eq_true, and_true, Nat.dvd_prime_pow hp,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨1, by omega, by simp⟩
      · exact ⟨2, by omega, by simp⟩
      · exact ⟨3, by omega, by simp⟩

private lemma divisors_mul_coprime_mem {a b x : ℕ} (hab : a.Coprime b) (ha : a ≠ 0) (hb : b ≠ 0) :
    x ∈ (a * b).divisors ↔ ∃ d₁ ∈ a.divisors, ∃ d₂ ∈ b.divisors, x = d₁ * d₂ := by
  rw [Nat.divisors_mul, Finset.mem_mul]
  constructor
  · rintro ⟨d₁, h1, d₂, h2, rfl⟩; exact ⟨d₁, h1, d₂, h2, rfl⟩
  · rintro ⟨d₁, h1, d₂, h2, rfl⟩; exact ⟨d₁, h1, d₂, h2, rfl⟩

private lemma divisors_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (p * q).divisors.sort (· ≤ ·) = [1, p, q, p * q] := by
  have hp2 := hp.two_le
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).2 (by omega)
  have h1 : q < p * q := by nlinarith
  apply sort_eq_of_list
  · simp; omega
  · simp; omega
  · intro x
    rw [divisors_mul_coprime_mem hcop hp.ne_zero hq.ne_zero]
    simp only [Nat.mem_divisors, hp.ne_zero, hq.ne_zero, ne_eq, not_false_eq_true, and_true,
      Nat.dvd_prime hp, Nat.dvd_prime hq, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨d₁, rfl | rfl, d₂, rfl | rfl, rfl⟩ <;> simp
    · rintro (hx | hx | hx | hx) <;> rw [hx]
      · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by ring⟩
      · exact ⟨p, Or.inr rfl, 1, Or.inl rfl, by ring⟩
      · exact ⟨1, Or.inl rfl, q, Or.inr rfl, (one_mul q).symm⟩
      · exact ⟨p, Or.inr rfl, q, Or.inr rfl, rfl⟩

private lemma mem_divisors_p2r {p r x : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) :
    x ∈ (p ^ 2 * r).divisors ↔ x = 1 ∨ x = p ∨ x = p ^ 2 ∨ x = r ∨ x = p * r ∨ x = p ^ 2 * r := by
  have hcop : (p ^ 2).Coprime r := ((Nat.coprime_primes hp hr).2 hne).pow_left 2
  rw [divisors_mul_coprime_mem hcop (pow_ne_zero 2 hp.ne_zero) hr.ne_zero]
  simp only [Nat.mem_divisors, pow_ne_zero 2 hp.ne_zero, hr.ne_zero, ne_eq, not_false_eq_true,
    and_true, Nat.dvd_prime_pow hp, Nat.dvd_prime hr]
  constructor
  · rintro ⟨d₁, ⟨i, hi, rfl⟩, d₂, rfl | rfl, rfl⟩ <;> interval_cases i <;> simp
  · rintro (hx | hx | hx | hx | hx | hx) <;> rw [hx]
    · exact ⟨1, ⟨0, by omega, by simp⟩, 1, Or.inl rfl, by ring⟩
    · exact ⟨p, ⟨1, by omega, by simp⟩, 1, Or.inl rfl, by ring⟩
    · exact ⟨p ^ 2, ⟨2, by omega, by simp⟩, 1, Or.inl rfl, by ring⟩
    · exact ⟨1, ⟨0, by omega, by simp⟩, r, Or.inr rfl, (one_mul r).symm⟩
    · exact ⟨p, ⟨1, by omega, by simp⟩, r, Or.inr rfl, rfl⟩
    · exact ⟨p ^ 2, ⟨2, by omega, by simp⟩, r, Or.inr rfl, rfl⟩

private lemma mem_divisors_pqr {p q r x : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) :
    x ∈ (p * q * r).divisors ↔
      x = 1 ∨ x = p ∨ x = q ∨ x = r ∨ x = p * q ∨ x = p * r ∨ x = q * r ∨ x = p * q * r := by
  have hcop1 : p.Coprime q := (Nat.coprime_primes hp hq).2 (by omega)
  have hcop2 : (p * q).Coprime r :=
    ((Nat.coprime_primes hp hr).2 (by omega)).mul_left ((Nat.coprime_primes hq hr).2 (by omega))
  rw [divisors_mul_coprime_mem hcop2 (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero]
  constructor
  · rintro ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    rw [divisors_mul_coprime_mem hcop1 hp.ne_zero hq.ne_zero] at hd₁
    rcases hd₁ with ⟨a, ha, b, hb, rfl⟩
    rw [Nat.mem_divisors, Nat.dvd_prime hp] at ha
    rw [Nat.mem_divisors, Nat.dvd_prime hq] at hb
    rw [Nat.mem_divisors, Nat.dvd_prime hr] at hd₂
    rcases ha.1 with rfl | rfl <;> rcases hb.1 with rfl | rfl <;> rcases hd₂.1 with rfl | rfl <;> simp
  · rintro (hx | hx | hx | hx | hx | hx | hx | hx) <;> rw [hx]
    · exact ⟨1, by simp [hp.ne_zero, hq.ne_zero], 1, by simp [hr.ne_zero], by ring⟩
    · exact ⟨p, Nat.mem_divisors.2 ⟨dvd_mul_right p q, mul_ne_zero hp.ne_zero hq.ne_zero⟩,
        1, by simp [hr.ne_zero], by ring⟩
    · exact ⟨q, Nat.mem_divisors.2 ⟨dvd_mul_left q p, mul_ne_zero hp.ne_zero hq.ne_zero⟩,
        1, by simp [hr.ne_zero], by ring⟩
    · exact ⟨1, Nat.mem_divisors.2 ⟨one_dvd _, mul_ne_zero hp.ne_zero hq.ne_zero⟩,
        r, Nat.mem_divisors.2 ⟨dvd_refl r, hr.ne_zero⟩, (one_mul r).symm⟩
    · exact ⟨p * q, Nat.mem_divisors.2 ⟨dvd_refl _, mul_ne_zero hp.ne_zero hq.ne_zero⟩,
        1, by simp [hr.ne_zero], by ring⟩
    · exact ⟨p, Nat.mem_divisors.2 ⟨dvd_mul_right p q, mul_ne_zero hp.ne_zero hq.ne_zero⟩,
        r, Nat.mem_divisors.2 ⟨dvd_refl r, hr.ne_zero⟩, rfl⟩
    · exact ⟨q, Nat.mem_divisors.2 ⟨dvd_mul_left q p, mul_ne_zero hp.ne_zero hq.ne_zero⟩,
        r, Nat.mem_divisors.2 ⟨dvd_refl r, hr.ne_zero⟩, rfl⟩
    · exact ⟨p * q, Nat.mem_divisors.2 ⟨dvd_refl _, mul_ne_zero hp.ne_zero hq.ne_zero⟩,
        r, Nat.mem_divisors.2 ⟨dvd_refl r, hr.ne_zero⟩, rfl⟩

private lemma pairwise_le_of_chain : ∀ {L : List ℕ},
    L.IsChain (· < ·) → L.Nodup ∧ L.Pairwise (· ≤ ·) := by
  intro L h
  have hlt : L.Pairwise (· < ·) := List.IsChain.pairwise h
  exact ⟨hlt.imp (fun h => Nat.ne_of_lt h), hlt.imp (fun h => Nat.le_of_lt h)⟩

private lemma sort_p2r_lt {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p < r) (hcmp : p ^ 2 < r) :
    (p ^ 2 * r).divisors.sort (· ≤ ·) = [1, p, p ^ 2, r, p * r, p ^ 2 * r] := by
  have hp2 := hp.two_le
  have hpr_pos : 0 < p * r := Nat.mul_pos (by omega) (by omega)
  have hch : [1, p, p ^ 2, r, p * r, p ^ 2 * r].IsChain (· < ·) := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨by omega, by nlinarith, hcmp, by nlinarith, by nlinarith [show p ^ 2 * r = p * (p * r) by ring]⟩
  obtain ⟨hnd, hpw⟩ := pairwise_le_of_chain hch
  apply sort_eq_of_list hnd hpw
  intro x; rw [mem_divisors_p2r hp hr (by omega)]
  simp only [List.mem_cons, List.not_mem_nil, or_false]

private lemma sort_p2r_gt {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p < r) (hcmp : r < p ^ 2) :
    (p ^ 2 * r).divisors.sort (· ≤ ·) = [1, p, r, p ^ 2, p * r, p ^ 2 * r] := by
  have hp2 := hp.two_le
  have hpr_pos : 0 < p * r := Nat.mul_pos (by omega) (by omega)
  have hch : [1, p, r, p ^ 2, p * r, p ^ 2 * r].IsChain (· < ·) := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨by omega, hpr, hcmp, by nlinarith, by nlinarith [show p ^ 2 * r = p * (p * r) by ring]⟩
  obtain ⟨hnd, hpw⟩ := pairwise_le_of_chain hch
  apply sort_eq_of_list hnd hpw
  intro x; rw [mem_divisors_p2r hp hr (by omega)]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

private lemma sort_pq2 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (q ^ 2 * p).divisors.sort (· ≤ ·) = [1, p, q, p * q, q ^ 2, q ^ 2 * p] := by
  have hp2 := hp.two_le
  have hq2_pos : 0 < q ^ 2 := pow_pos hq.pos 2
  have hch : [1, p, q, p * q, q ^ 2, q ^ 2 * p].IsChain (· < ·) := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨by omega, hpq, by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨hnd, hpw⟩ := pairwise_le_of_chain hch
  apply sort_eq_of_list hnd hpw
  intro x; rw [mem_divisors_p2r hq hp (by omega)]
  simp only [List.mem_cons, List.not_mem_nil, or_false, mul_comm q p]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

private lemma sort_pqr_lt {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hcmp : r < p * q) :
    (p * q * r).divisors.sort (· ≤ ·) = [1, p, q, r, p * q, p * r, q * r, p * q * r] := by
  have hp2 := hp.two_le
  have hqr_pos : 0 < q * r := Nat.mul_pos (by omega) (by omega)
  have hch : [1, p, q, r, p * q, p * r, q * r, p * q * r].IsChain (· < ·) := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨by omega, hpq, hqr, hcmp, by nlinarith, by nlinarith, by nlinarith [show p * q * r = p * (q * r) by ring]⟩
  obtain ⟨hnd, hpw⟩ := pairwise_le_of_chain hch
  apply sort_eq_of_list hnd hpw
  intro x; rw [mem_divisors_pqr hp hq hr hpq hqr]
  simp only [List.mem_cons, List.not_mem_nil, or_false]

private lemma sort_pqr_gt {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hcmp : p * q < r) :
    (p * q * r).divisors.sort (· ≤ ·) = [1, p, q, p * q, r, p * r, q * r, p * q * r] := by
  have hp2 := hp.two_le
  have hqr_pos : 0 < q * r := Nat.mul_pos (by omega) (by omega)
  have hch : [1, p, q, p * q, r, p * r, q * r, p * q * r].IsChain (· < ·) := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨by omega, hpq, by nlinarith, hcmp, by nlinarith, by nlinarith, by nlinarith [show p * q * r = p * (q * r) by ring]⟩
  obtain ⟨hnd, hpw⟩ := pairwise_le_of_chain hch
  apply sort_eq_of_list hnd hpw
  intro x; rw [mem_divisors_pqr hp hq hr hpq hqr]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

private lemma sum_sq_take_mono (L : List ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ((L.take k₁).map (fun d => d ^ 2)).sum ≤ ((L.take k₂).map (fun d => d ^ 2)).sum := by
  have htake : L.take k₂ = L.take k₁ ++ (L.drop k₁).take (k₂ - k₁) := by
    have h1 := List.take_add (l := L) (i := k₁) (j := k₂ - k₁)
    rwa [Nat.add_sub_cancel' h] at h1
  rw [htake, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

private lemma case_p2r {p r k : ℕ} (hp : p.Prime) (hr : r.Prime) (hlt : p < r)
    (hsum : p ^ 2 * r = sumSqSmallestDivisors k (p ^ 2 * r)) : False := by
  have hp2 := hp.two_le; have hr2 := hr.two_le
  unfold sumSqSmallestDivisors at hsum
  have hne_sq : p ^ 2 ≠ r := by
    intro hsq
    have hdvd : p ∣ r := ⟨p, by nlinarith⟩
    rcases (Nat.dvd_prime hr).1 hdvd with h1 | h2 <;> omega
  by_cases hcmp : p ^ 2 < r
  · rw [sort_p2r_lt hp hr hlt hcmp] at hsum
    by_cases hk4 : 4 ≤ k
    · have hge := sum_sq_take_mono [1, p, p ^ 2, r, p * r, p ^ 2 * r] hk4
      rw [← hsum] at hge; simp at hge
      have hsq : 2 * (p ^ 2 * r) ≤ (p ^ 2) ^ 2 + r ^ 2 := by
        zify; nlinarith [sq_nonneg ((p : ℤ) ^ 2 - (r : ℤ))]
      omega
    · interval_cases k <;> simp at hsum
      · rcases hsum with rfl | rfl <;> omega
      · nlinarith
      · have : 1 + p ^ 2 < p ^ 2 * r := by
          have : 2 * p ^ 2 ≤ p ^ 2 * r := by nlinarith
          nlinarith
        omega
      · have hdvd : p ∣ 1 := by
          have h1 : p ∣ p ^ 2 * r := ⟨p * r, by ring⟩
          have h2 : p ∣ p ^ 2 + (p ^ 2) ^ 2 := ⟨p + p ^ 3, by ring⟩
          rw [hsum] at h1
          exact (Nat.dvd_add_left h2).1 h1
        have := Nat.le_of_dvd one_pos hdvd; omega
  · have hlt2 : r < p ^ 2 := by omega
    rw [sort_p2r_gt hp hr hlt hlt2] at hsum
    by_cases hk4 : 4 ≤ k
    · have hge := sum_sq_take_mono [1, p, r, p ^ 2, p * r, p ^ 2 * r] hk4
      rw [← hsum] at hge; simp at hge
      have : p ^ 2 * r < (p ^ 2) ^ 2 := by nlinarith
      omega
    · interval_cases k <;> simp at hsum
      · rcases hsum with rfl | rfl <;> omega
      · nlinarith
      · have : 2 * p ^ 2 ≤ p ^ 2 * r := by nlinarith
        nlinarith
      · have hdiv : (r - 1) ∣ 2 := by
          have h1 : (r - 1) * p ^ 2 = (r - 1) * (r + 1) + 2 := by
            have hr1 : r = (r - 1) + 1 := by omega
            zify [show 1 ≤ r by omega] at hsum ⊢; nlinarith
          have hd1 : (r - 1) ∣ (r - 1) * p ^ 2 := dvd_mul_right _ _
          have hd2 : (r - 1) ∣ (r - 1) * (r + 1) := dvd_mul_right _ _
          rw [h1] at hd1
          exact (Nat.dvd_add_right hd2).1 hd1
        have hle2 : r - 1 ≤ 2 := Nat.le_of_dvd (by decide) hdiv
        have hr3 : r = 3 := by omega
        subst hr3; nlinarith

private lemma case_pq2 {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hsum : q ^ 2 * p = sumSqSmallestDivisors k (q ^ 2 * p)) : False := by
  have hp2 := hp.two_le; have hq2 := hq.two_le
  unfold sumSqSmallestDivisors at hsum
  rw [sort_pq2 hp hq hlt] at hsum
  by_cases hk4 : 4 ≤ k
  · have hge := sum_sq_take_mono [1, p, q, p * q, q ^ 2, q ^ 2 * p] hk4
    rw [← hsum] at hge; simp at hge
    have h1 : q ^ 2 * p < (p * q) ^ 2 := by
      have : q ^ 2 * p < q ^ 2 * p ^ 2 := Nat.mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
      linarith [show (p * q) ^ 2 = q ^ 2 * p ^ 2 by ring]
    omega
  · interval_cases k <;> simp at hsum
    · rcases hsum with rfl | rfl <;> omega
    · nlinarith
    · have hdvd : p ∣ 1 := by
        have h1 : p ∣ q ^ 2 * p := dvd_mul_left p (q ^ 2)
        have h2 : p ∣ p ^ 2 := ⟨p, by ring⟩
        rw [hsum, add_comm] at h1
        exact (Nat.dvd_add_right h2).1 h1
      have := Nat.le_of_dvd one_pos hdvd; omega
    · have h1 : 2 * q ^ 2 ≤ q ^ 2 * p := by nlinarith
      have h2 : 1 + p ^ 2 < q ^ 2 := by nlinarith
      omega

private lemma case_pqr {p q r k : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hlt1 : p < q) (hlt2 : q < r)
    (hsum : p * q * r = sumSqSmallestDivisors k (p * q * r)) : p * q * r = 130 := by
  have hp2 := hp.two_le; have hq2 := hq.two_le; have hr2 := hr.two_le
  unfold sumSqSmallestDivisors at hsum
  have hne_pq_r : p * q ≠ r := by
    intro h
    have hdvd : p ∣ r := ⟨q, h.symm⟩
    rcases (Nat.dvd_prime hr).1 hdvd with h1 | h2 <;> omega
  have hlt_k3 : 1 + p ^ 2 + q ^ 2 < p * q * r := by
    have h1 : 2 * q * (q + 1) ≤ p * q * r := by
      calc 2 * q * (q + 1) ≤ p * q * (q + 1) := Nat.mul_le_mul_right (q + 1) (Nat.mul_le_mul_right q hp2)
        _ ≤ p * q * r := Nat.mul_le_mul_left (p * q) (by omega)
    nlinarith
  by_cases hcmp : r < p * q
  · rw [sort_pqr_lt hp hq hr hlt1 hlt2 hcmp] at hsum
    by_cases hk5 : 5 ≤ k
    · have hge := sum_sq_take_mono [1, p, q, r, p * q, p * r, q * r, p * q * r] hk5
      rw [← hsum] at hge; simp at hge
      have hsq : 2 * (p * q * r) ≤ r ^ 2 + (p * q) ^ 2 := by
        zify; nlinarith [sq_nonneg ((r : ℤ) - (p : ℤ) * (q : ℤ))]
      omega
    · interval_cases k <;> simp at hsum
      · rcases hsum with (rfl | rfl) | rfl <;> omega
      · nlinarith
      · have hdvd : p ∣ 1 := by
          have h1 : p ∣ p * q * r := ⟨q * r, by ring⟩
          have h2 : p ∣ p ^ 2 := ⟨p, by ring⟩
          rw [hsum, add_comm] at h1
          exact (Nat.dvd_add_right h2).1 h1
        have := Nat.le_of_dvd one_pos hdvd; omega
      · omega
      · exfalso
        by_cases hp_eq2 : p = 2
        · subst hp_eq2
          zify at hsum; nlinarith [sq_nonneg ((r : ℤ) - (q : ℤ))]
        · have hp_odd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp_eq2
          have hq_odd : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left (by omega)
          have hr_odd : r % 2 = 1 := (hr.eq_two_or_odd).resolve_left (by omega)
          have hmod_l : (1 + p ^ 2 + q ^ 2 + r ^ 2) % 2 = 0 := by
            simp [sq, Nat.add_mod, Nat.mul_mod, hp_odd, hq_odd, hr_odd]
          have hmod_r : (p * q * r) % 2 = 1 := by
            simp [Nat.mul_mod, hp_odd, hq_odd, hr_odd]
          omega
  · have hlt_pqr : p * q < r := by omega
    rw [sort_pqr_gt hp hq hr hlt1 hlt2 hlt_pqr] at hsum
    by_cases hk5 : 5 ≤ k
    · have hge := sum_sq_take_mono [1, p, q, p * q, r, p * r, q * r, p * q * r] hk5
      rw [← hsum] at hge; simp at hge
      have hsq : 2 * (p * q * r) ≤ (p * q) ^ 2 + r ^ 2 := by
        zify; nlinarith [sq_nonneg ((p : ℤ) * (q : ℤ) - (r : ℤ))]
      omega
    · interval_cases k <;> simp at hsum
      · rcases hsum with (rfl | rfl) | rfl <;> omega
      · nlinarith
      · have hdvd : p ∣ 1 := by
          have h1 : p ∣ p * q * r := ⟨q * r, by ring⟩
          have h2 : p ∣ p ^ 2 := ⟨p, by ring⟩
          rw [hsum, add_comm] at h1
          exact (Nat.dvd_add_right h2).1 h1
        have := Nat.le_of_dvd one_pos hdvd; omega
      · omega
      · by_cases hp_eq2 : p = 2
        · subst hp_eq2
          have h5 : 5 * (q ^ 2 + 1) = 2 * q * r := by linarith
          have hqdvd : q ∣ 5 := by
            have h1 : q ∣ 5 * (q ^ 2 + 1) := ⟨2 * r, by linarith⟩
            have h2 : q ∣ 5 * q ^ 2 := ⟨5 * q, by ring⟩
            have h3 : 5 * (q ^ 2 + 1) = 5 * q ^ 2 + 5 := by ring
            rw [h3] at h1
            exact (Nat.dvd_add_right h2).1 h1
          rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).1 hqdvd with h1 | hq5
          · omega
          · subst hq5
            have hr13 : r = 13 := by omega
            subst hr13
            norm_num
        · exfalso
          have hp_odd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp_eq2
          have hq_odd : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left (by omega)
          have hr_odd : r % 2 = 1 := (hr.eq_two_or_odd).resolve_left (by omega)
          have hmod_l : (1 + p ^ 2 + q ^ 2 + (p * q) ^ 2) % 2 = 0 := by
            simp [sq, Nat.add_mod, Nat.mul_mod, hp_odd, hq_odd]
          have hmod_r : (p * q * r) % 2 = 1 := by
            simp [Nat.mul_mod, hp_odd, hq_odd, hr_odd]
          omega

theorem OMA.solution : OMA.R_mo_509919_R1_H1_R1.H1 := by
  intro n k hlen hk hsum
  by_cases hn0 : n = 0
  · exact Or.inl hn0
  by_cases hn1 : n = 1
  · exact Or.inr (Or.inl hn1)
  right; right
  have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList hn0
  have hsorted : n.primeFactorsList.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted n).pairwise
  have hpr : ∀ x ∈ n.primeFactorsList, x.Prime := fun x hx => Nat.prime_of_mem_primeFactorsList hx
  have hne_nil : n.primeFactorsList ≠ [] := by
    intro hnil
    rw [hnil, List.prod_nil] at hprod
    exact hn1 hprod.symm
  rcases hl : n.primeFactorsList with _ | ⟨p, _ | ⟨q, _ | ⟨r, rest⟩⟩⟩
  · exact absurd hl hne_nil
  · -- n = p
    rw [hl, List.prod_cons, List.prod_nil, mul_one] at hprod
    have hp : p.Prime := hpr p (by rw [hl]; simp)
    have hp2 := hp.two_le
    subst hprod
    unfold sumSqSmallestDivisors at hsum
    rw [divisors_prime hp] at hsum
    have hk2 : k ≤ 2 := by
      have := congrArg List.length (divisors_prime hp)
      rw [Finset.length_sort] at this
      simp at this; omega
    interval_cases k <;> simp at hsum <;> nlinarith
  · -- n = p * q, p ≤ q
    rw [hl, List.prod_cons, List.prod_cons, List.prod_nil, mul_one] at hprod
    have hp : p.Prime := hpr p (by rw [hl]; simp)
    have hq : q.Prime := hpr q (by rw [hl]; simp)
    have hpq : p ≤ q := by rw [hl] at hsorted; exact (List.pairwise_cons.1 hsorted).1 q (by simp)
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    subst hprod
    unfold sumSqSmallestDivisors at hsum
    by_cases heq : p = q
    · subst heq
      rw [← sq, divisors_prime_sq hp] at hsum
      have hk3 : k ≤ 3 := by
        have := congrArg List.length (divisors_prime_sq hp)
        rw [Finset.length_sort, sq] at this
        simp at this; omega
      interval_cases k <;> simp at hsum <;> nlinarith
    · have hlt : p < q := by omega
      rw [divisors_pq hp hq hlt] at hsum
      have hk4 : k ≤ 4 := by
        have := congrArg List.length (divisors_pq hp hq hlt)
        rw [Finset.length_sort] at this
        simp at this; omega
      interval_cases k <;> simp at hsum
      · rcases hsum with rfl | rfl <;> omega
      · nlinarith
      · have hdvd : p ∣ 1 := by
          have : p * q = 1 + p * p := by nlinarith
          have h1 : p ∣ p * q := dvd_mul_right p q
          have h2 : p ∣ p * p := dvd_mul_right p p
          rw [this] at h1
          exact (Nat.dvd_add_left h2).1 h1
        have := Nat.le_of_dvd one_pos hdvd; omega
      · nlinarith
      · nlinarith
  · -- n = p * q * r, p ≤ q ≤ r
    have hrest : rest = [] := by
      rw [hl] at hlen; simp at hlen; exact List.eq_nil_of_length_eq_zero (by omega)
    subst hrest
    rw [hl, List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc] at hprod
    have hp : p.Prime := hpr p (by rw [hl]; simp)
    have hq : q.Prime := hpr q (by rw [hl]; simp)
    have hr : r.Prime := hpr r (by rw [hl]; simp)
    have hpq : p ≤ q := by rw [hl] at hsorted; exact (List.pairwise_cons.1 hsorted).1 q (by simp)
    have hqr : q ≤ r := by
      rw [hl] at hsorted
      exact (List.pairwise_cons.1 (List.pairwise_cons.1 hsorted).2).1 r (by simp)
    have hp2 := hp.two_le; have hq2 := hq.two_le; have hr2 := hr.two_le
    subst hprod
    by_cases hpq_eq : p = q
    · subst hpq_eq
      by_cases hpr_eq : p = r
      · subst hpr_eq
        unfold sumSqSmallestDivisors at hsum
        have heq3 : p * p * p = p ^ 3 := by ring
        rw [heq3, divisors_prime_cube hp] at hsum
        have hk4 : k ≤ 4 := by
          have := congrArg List.length (divisors_prime_cube hp)
          rw [Finset.length_sort, ← heq3] at this
          simp at this; omega
        interval_cases k <;> simp at hsum <;> nlinarith
      · exfalso
        have heq : p * p * r = p ^ 2 * r := by ring
        rw [heq] at hsum
        exact case_p2r hp hr (by omega) hsum
    · by_cases hqr_eq : q = r
      · subst hqr_eq
        exfalso
        have heq : p * q * q = q ^ 2 * p := by ring
        rw [heq] at hsum
        exact case_pq2 hp hq (by omega) hsum
      · exact case_pqr hp hq hr (by omega) (by omega) hsum
