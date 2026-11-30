import OMAReductions.R_oeis_a294730_R1

namespace A9S294730

lemma card_pp {p a : ℕ} (hp : p.Prime) : (p ^ a).divisors.card = a + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

lemma split (m p : ℕ) (hp : p.Prime) (hm : m ≠ 0) :
    p ^ m.factorization p * (m / p ^ m.factorization p) = m ∧
    ¬ p ∣ m / p ^ m.factorization p ∧
    (m / p ^ m.factorization p).divisors.card * (m.factorization p + 1) = m.divisors.card := by
  refine ⟨Nat.ordProj_mul_ordCompl_eq_self m p, Nat.not_dvd_ordCompl hp hm, ?_⟩
  have hc : Nat.Coprime (p ^ m.factorization p) (m / p ^ m.factorization p) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hm)
  conv_rhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
  rw [Nat.Coprime.card_divisors_mul hc, card_pp hp, mul_comm]

lemma card_one {r : ℕ} (h : r.divisors.card = 1) : r = 1 := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at h
  have h1 : 1 ∈ r.divisors := Nat.one_mem_divisors.mpr hr0
  have h2 : r ∈ r.divisors := Nat.mem_divisors_self r hr0
  rw [hx, Finset.mem_singleton] at h1 h2
  omega

lemma arith (n x y c : ℕ) (hn : 0 < n) (hy : 2 ≤ y) (hc : 1 ≤ c) (hx : n ∣ x)
    (h : x * (y * c) = 2 * n) : x = n ∧ y = 2 ∧ c = 1 := by
  obtain ⟨s, rfl⟩ := hx
  have h' : s * (y * c) = 2 := by
    have : n * (s * (y * c)) = n * 2 := by rw [← mul_assoc, h, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left hn this
  have hs : s ≠ 0 := by rintro rfl; simp at h'
  have hyc : 2 ≤ y * c := le_trans hy (Nat.le_mul_of_pos_right y hc)
  have hs1 : s = 1 := by
    by_contra hne
    have : 2 * 2 ≤ s * (y * c) := Nat.mul_le_mul (by omega) hyc
    omega
  subst hs1
  rw [one_mul] at h'
  have hy2 : y = 2 := by
    have := Nat.le_mul_of_pos_right y hc
    omega
  subst hy2
  refine ⟨by ring, rfl, by omega⟩

end A9S294730

theorem OMA.solution : OMA.R_oeis_a294730_R1.H1 := by
  intro m n hm h6 hn hcard
  have hm0 : m ≠ 0 := by omega
  obtain ⟨e2, nd2, c2⟩ := A9S294730.split m 2 Nat.prime_two hm0
  set a := m.factorization 2
  set m1 := m / 2 ^ a
  have hm1 : m1 ≠ 0 := by
    rintro h
    rw [h, mul_zero] at e2
    exact hm0 e2.symm
  obtain ⟨e3, nd3, c3⟩ := A9S294730.split m1 3 Nat.prime_three hm1
  set b := m1.factorization 3
  set r := m1 / 3 ^ b
  have ha : 1 ≤ a := by
    by_contra h0
    have : a = 0 := by omega
    rw [this, pow_zero, one_mul] at e2
    rw [e2] at nd2
    exact nd2 (dvd_trans (by norm_num) h6)
  have hb : 1 ≤ b := by
    by_contra h0
    have : b = 0 := by omega
    rw [this, pow_zero, one_mul] at e3
    rw [e3] at nd3
    have h3m : 3 ∣ 2 ^ a * m1 := by rw [e2]; exact dvd_trans (by norm_num) h6
    exact nd3 ((Nat.Coprime.pow_right a (by norm_num : Nat.Coprime 3 2)).dvd_of_dvd_mul_left h3m)
  have hr0 : r ≠ 0 := by
    rintro h
    rw [h, mul_zero] at e3
    exact hm1 e3.symm
  have hcpos : 1 ≤ r.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hr0⟩
  have heq : (a + 1) * ((b + 1) * r.divisors.card) = 2 * n := by
    rw [← hcard, ← c2, ← c3]
    ring
  have hnd : n ∣ (a + 1) * ((b + 1) * r.divisors.card) := ⟨2, by rw [heq]; ring⟩
  rcases (Nat.Prime.dvd_mul hn).mp hnd with hx | hx
  · obtain ⟨h1, h2, h3⟩ := A9S294730.arith n (a + 1) (b + 1) r.divisors.card hn.pos (by omega)
      hcpos hx heq
    have hr1 := A9S294730.card_one h3
    left
    rw [← e2, ← e3, hr1]
    have : a = n - 1 := by omega
    have hb1 : b = 1 := by omega
    rw [this, hb1]
    ring
  · rcases (Nat.Prime.dvd_mul hn).mp hx with hy | hy
    · have heq' : (b + 1) * ((a + 1) * r.divisors.card) = 2 * n := by rw [← heq]; ring
      obtain ⟨h1, h2, h3⟩ := A9S294730.arith n (b + 1) (a + 1) r.divisors.card hn.pos (by omega)
        hcpos hy heq'
      have hr1 := A9S294730.card_one h3
      right
      rw [← e2, ← e3, hr1]
      have : b = n - 1 := by omega
      have ha1 : a = 1 := by omega
      rw [this, ha1]
      ring
    · exfalso
      have hle : n ≤ r.divisors.card := Nat.le_of_dvd (by omega) hy
      have : 2 * 2 * n ≤ (a + 1) * ((b + 1) * r.divisors.card) := by
        calc 2 * 2 * n = 2 * (2 * n) := by ring
          _ ≤ (a + 1) * ((b + 1) * r.divisors.card) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hle)
      have := hn.pos
      omega
