import OMAStatements.S_oeis_a363657
import Mathlib

namespace OMA.W221

lemma dpow {x : ℕ} (hx : x.Prime) (k : ℕ) : (x ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hx, Finset.card_map, Finset.card_range]

lemma dpm {x k r : ℕ} (hx : x.Prime) (h : ¬ x ∣ r) :
    (x ^ k * r).divisors.card = (k + 1) * r.divisors.card := by
  rw [Nat.Coprime.card_divisors_mul (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hx).2 h)),
    dpow hx]

lemma ndvd {x y k r : ℕ} (hx : x.Prime) (hy : y.Prime) (hxy : x ≠ y) (hr : ¬ x ∣ r) :
    ¬ x ∣ y ^ k * r := by
  rw [hx.dvd_mul]
  rintro (h | h)
  · exact hxy ((Nat.prime_dvd_prime_iff_eq hx hy).1 (hx.dvd_of_dvd_pow h))
  · exact hr h

lemma dvd_rest {x y k r : ℕ} (hx : x.Prime) (hy : y.Prime) (hxy : x ≠ y) (h : x ∣ y ^ k * r) :
    x ∣ r := by
  rcases hx.dvd_mul.1 h with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hx hy).1 (hx.dvd_of_dvd_pow h)) hxy
  · exact h

lemma peel (n x : ℕ) (hx : x.Prime) (hn : n ≠ 0) :
    ∃ k r, n = x ^ k * r ∧ ¬ x ∣ r ∧ r ≠ 0 := by
  refine ⟨n.factorization x, n / x ^ (n.factorization x),
    (Nat.ordProj_mul_ordCompl_eq_self n x).symm, Nat.not_dvd_ordCompl hx hn, ?_⟩
  intro h0
  have := Nat.ordProj_mul_ordCompl_eq_self n x
  rw [h0, mul_zero] at this
  exact hn this.symm

lemma par {x k r : ℕ} (hx : x.Prime) (hxr : ¬ x ∣ r) (hodd : Odd (x ^ k * r).divisors.card) :
    Even k ∧ Odd r.divisors.card := by
  rw [dpm hx hxr, Nat.odd_mul] at hodd
  obtain ⟨⟨t, ht⟩, h2⟩ := hodd
  exact ⟨⟨t, by omega⟩, h2⟩

lemma two_le {x k r : ℕ} (_hx : x.Prime) (hxr : ¬ x ∣ r) (hd : x ∣ x ^ k * r) (he : Even k) :
    2 ≤ k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp at hd; exact absurd hd hxr
  · obtain ⟨t, ht⟩ := he; omega

lemma key {n m A B : ℕ} (hA : 0 < A) (hm : 0 < m) (h1 : n ^ A ≤ m ^ B)
    (h2 : B * n.divisors.card ≤ A * m.divisors.card) :
    n ^ n.divisors.card ≤ m ^ m.divisors.card := by
  have hm1 : 1 ≤ m := hm
  have : (n ^ n.divisors.card) ^ A ≤ (m ^ m.divisors.card) ^ A := by
    calc (n ^ n.divisors.card) ^ A = (n ^ A) ^ n.divisors.card := by
          rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (m ^ B) ^ n.divisors.card := Nat.pow_le_pow_left h1 _
      _ = m ^ (B * n.divisors.card) := by rw [← pow_mul]
      _ ≤ m ^ (A * m.divisors.card) := Nat.pow_le_pow_right hm h2
      _ = (m ^ m.divisors.card) ^ A := by rw [← pow_mul, mul_comm]
  exact (Nat.pow_le_pow_iff_left (by omega)).1 this

lemma pw {u v K A B : ℕ} (hAB : A ≤ B) (h : u ^ A ≤ v ^ B * K ^ (B - A)) :
    (u * K) ^ A ≤ (v * K) ^ B := by
  rw [mul_pow, mul_pow]
  calc u ^ A * K ^ A ≤ v ^ B * K ^ (B - A) * K ^ A := Nat.mul_le_mul_right _ h
    _ = v ^ B * K ^ B := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hAB]

lemma caseA (p q e r : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hpr : ¬ p ∣ r)
    (hqr : ¬ q ∣ r) (he : 2 ≤ e) (hr : r ≠ 0) :
    ∃ m, 0 < m ∧ m < p ^ e * r ∧
      (p ^ e * r) ^ (p ^ e * r).divisors.card ≤ m ^ m.divisors.card := by
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 2 := ⟨e - 2, by omega⟩
  set j := Nat.log q p with hjdef
  have hq1 := hq.one_lt
  have hj1 : 1 ≤ j := Nat.le_log_of_pow_le hq1 (by simpa using hqp.le)
  have hlow : q ^ j ≤ p := Nat.pow_log_le_self q hp.ne_zero
  have hhigh : p < q ^ (j + 1) := Nat.lt_pow_succ_log_self hq1 p
  have hne : q ^ j ≠ p := by
    intro h
    have : q ∣ p := h ▸ dvd_pow_self q (by omega)
    exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).1 this) (by omega)
  have hlt : q ^ j < p := lt_of_le_of_ne hlow hne
  set K := p ^ (f + 1) * r with hK
  have hKpos : 0 < K := Nat.mul_pos (Nat.pow_pos (n := _) hp.pos) (Nat.pos_of_ne_zero hr)
  have hpK : p ≤ K := by
    have : p ≤ p ^ (f + 1) := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (f + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    calc p ≤ p ^ (f + 1) := this
      _ ≤ p ^ (f + 1) * r := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hr)
  have hn : p ^ (f + 2) * r = p * K := by rw [hK]; ring
  have hqK : ¬ q ∣ p ^ (f + 1) * r := ndvd hq hp (by omega) hqr
  refine ⟨q ^ j * K, Nat.mul_pos (Nat.pow_pos (n := _) hq.pos) hKpos, ?_, ?_⟩
  · rw [hn]; exact Nat.mul_lt_mul_of_pos_right hlt hKpos
  have hdn : (p ^ (f + 2) * r).divisors.card = (f + 3) * r.divisors.card := by
    rw [dpm hp hpr]
  have hdm : (q ^ j * K).divisors.card = (j + 1) * ((f + 2) * r.divisors.card) := by
    rw [hK, dpm hq hqK, dpm hp hpr]
  have hR : 0 < r.divisors.card := Finset.card_pos.2 ⟨1, by simp [hr]⟩
  rcases Nat.lt_or_ge j 2 with hj | hj
  · have hj' : j = 1 := by omega
    rw [hj'] at hhigh hdm ⊢
    apply key (A := 3) (B := 4) (by norm_num) (Nat.mul_pos (by simpa using hq.pos) hKpos)
    · rw [hn]
      apply pw (by norm_num)
      have h1 : p ^ 2 ≤ q ^ 4 := by
        have : p ≤ q ^ 2 := by simpa using hhigh.le
        calc p ^ 2 ≤ (q ^ 2) ^ 2 := Nat.pow_le_pow_left this 2
          _ = q ^ 4 := by ring
      simp only [pow_one, Nat.reduceSub]
      calc p ^ 3 = p ^ 2 * p := by ring
        _ ≤ q ^ 4 * K := Nat.mul_le_mul h1 hpK
    · rw [hdn, hdm]
      have : 4 * (f + 3) ≤ 3 * ((1 + 1) * (f + 2)) := by nlinarith
      calc 4 * ((f + 3) * r.divisors.card) = (4 * (f + 3)) * r.divisors.card := by ring
        _ ≤ (3 * ((1 + 1) * (f + 2))) * r.divisors.card := Nat.mul_le_mul_right _ this
        _ = 3 * ((1 + 1) * ((f + 2) * r.divisors.card)) := by ring
  · apply key (A := 1) (B := 2) (by norm_num) (Nat.mul_pos (Nat.pow_pos (n := _) hq.pos) hKpos)
    · rw [hn]
      apply pw (by norm_num)
      have h1 : p ≤ q ^ (2 * j) := by
        calc p ≤ q ^ (j + 1) := hhigh.le
          _ ≤ q ^ (2 * j) := Nat.pow_le_pow_right hq.pos (by omega)
      simp only [pow_one, Nat.reduceSub]
      calc p ≤ q ^ (2 * j) := h1
        _ = (q ^ j) ^ 2 := by ring
        _ ≤ (q ^ j) ^ 2 * K := Nat.le_mul_of_pos_right _ hKpos
    · rw [hdn, hdm]
      have : 2 * (f + 3) ≤ 1 * ((j + 1) * (f + 2)) := by nlinarith
      calc 2 * ((f + 3) * r.divisors.card) = (2 * (f + 3)) * r.divisors.card := by ring
        _ ≤ (1 * ((j + 1) * (f + 2))) * r.divisors.card := Nat.mul_le_mul_right _ this
        _ = 1 * ((j + 1) * ((f + 2) * r.divisors.card)) := by ring

lemma fin {n m u v K A B α β R : ℕ} (hn : n = u * K) (hm : m = v * K) (hK : 0 < K) (hvu : v < u)
    (hv : 0 < v) (hA : 0 < A) (hAB : A ≤ B) (h1 : u ^ A ≤ v ^ B * K ^ (B - A))
    (hdn : n.divisors.card = α * R) (hdm : m.divisors.card = β * R) (hab : B * α ≤ A * β) :
    ∃ m', 0 < m' ∧ m' < n ∧ n ^ n.divisors.card ≤ m' ^ m'.divisors.card := by
  refine ⟨m, ?_, ?_, ?_⟩
  · rw [hm]; exact Nat.mul_pos hv hK
  · rw [hm, hn]; exact Nat.mul_lt_mul_of_pos_right hvu hK
  · apply key hA (by rw [hm]; exact Nat.mul_pos hv hK)
    · rw [hn, hm]; exact pw hAB h1
    · rw [hdn, hdm]
      calc B * (α * R) = (B * α) * R := by ring
        _ ≤ (A * β) * R := Nat.mul_le_mul_right _ hab
        _ = A * (β * R) := by ring

lemma P2 : Nat.Prime 2 := Nat.prime_two
lemma P3 : Nat.Prime 3 := Nat.prime_three
lemma P5 : Nat.Prime 5 := Nat.prime_five
lemma P7 : Nat.Prime 7 := by norm_num

lemma rpos {r : ℕ} (hr : r ≠ 0) : 1 ≤ r := Nat.one_le_iff_ne_zero.2 hr

lemma caseP2 (a r : ℕ) (hr2 : ¬ 2 ∣ r) (hr3 : ¬ 3 ∣ r) (hr : r ≠ 0) :
    ∃ m, 0 < m ∧ m < 2 ^ (a + 4) * r ∧
      (2 ^ (a + 4) * r) ^ (2 ^ (a + 4) * r).divisors.card ≤ m ^ m.divisors.card := by
  have hK : 4 ≤ 2 ^ (a + 2) * r := by
    have : 2 ^ 2 ≤ 2 ^ (a + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith [rpos hr]
  refine fin (m := 3 ^ 1 * (2 ^ (a + 2) * r)) (u := 4) (v := 3) (K := 2 ^ (a + 2) * r)
    (A := 5) (B := 6) (α := a + 5) (β := 2 * (a + 3)) (R := r.divisors.card)
    (by ring) (by ring) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    (by rw [dpm P2 hr2]) (by rw [dpm P3 (ndvd P3 P2 (by norm_num) hr3), dpm P2 hr2]; ring) (by omega)
  simp only [Nat.reduceSub, pow_one]
  nlinarith

lemma caseP3 (a b r : ℕ) (hr2 : ¬ 2 ∣ r) (hr3 : ¬ 3 ∣ r) (hr5 : ¬ 5 ∣ r) (hr : r ≠ 0)
    (hab : 2 ≤ a ∨ 2 ≤ b) :
    ∃ m, 0 < m ∧ m < 2 ^ (a + 2) * (3 ^ (b + 2) * r) ∧
      (2 ^ (a + 2) * (3 ^ (b + 2) * r)) ^ (2 ^ (a + 2) * (3 ^ (b + 2) * r)).divisors.card
        ≤ m ^ m.divisors.card := by
  have hK : 6 ≤ 2 ^ (a + 1) * (3 ^ (b + 1) * r) := by
    have h1 : 2 ^ 1 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 3 ^ 1 ≤ 3 ^ (b + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 := rpos hr
    have : 3 ≤ 3 ^ (b + 1) * r := by nlinarith
    nlinarith
  have hc : ¬ 2 ∣ 3 ^ (b + 2) * r := ndvd P2 P3 (by norm_num) hr2
  have hc' : ¬ 2 ∣ 3 ^ (b + 1) * r := ndvd P2 P3 (by norm_num) hr2
  have h5 : ¬ 5 ∣ 2 ^ (a + 1) * (3 ^ (b + 1) * r) :=
    ndvd P5 P2 (by norm_num) (ndvd P5 P3 (by norm_num) hr5)
  refine fin (m := 5 ^ 1 * (2 ^ (a + 1) * (3 ^ (b + 1) * r))) (u := 6) (v := 5)
    (K := 2 ^ (a + 1) * (3 ^ (b + 1) * r))
    (A := 15) (B := 16) (α := (a + 3) * (b + 3)) (β := 2 * (a + 2) * (b + 2)) (R := r.divisors.card)
    (by ring) (by ring) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    (by rw [dpm P2 hc, dpm P3 hr3]; ring) (by rw [dpm P5 h5, dpm P2 hc', dpm P3 hr3]; ring) ?_
  · simp only [Nat.reduceSub, pow_one]
    nlinarith
  · rcases hab with h | h <;> nlinarith

lemma caseP5a (b c r : ℕ) (hr2 : ¬ 2 ∣ r) (hr3 : ¬ 3 ∣ r) (hr5 : ¬ 5 ∣ r) (hr7 : ¬ 7 ∣ r)
    (hr : r ≠ 0) :
    ∃ m, 0 < m ∧ m < 2 ^ 2 * (3 ^ (b + 2) * (5 ^ (c + 2) * r)) ∧
      (2 ^ 2 * (3 ^ (b + 2) * (5 ^ (c + 2) * r))) ^
        (2 ^ 2 * (3 ^ (b + 2) * (5 ^ (c + 2) * r))).divisors.card ≤ m ^ m.divisors.card := by
  have hK : 1 ≤ 2 ^ 2 * (3 ^ (b + 1) * (5 ^ (c + 1) * r)) :=
    Nat.one_le_iff_ne_zero.2 (by positivity)
  have hn2 : ∀ k, ¬ 2 ∣ 3 ^ k * (5 ^ (c + 2) * r) := fun k =>
    ndvd P2 P3 (by norm_num) (ndvd P2 P5 (by norm_num) hr2)
  have hn2' : ¬ 2 ∣ 3 ^ (b + 1) * (5 ^ (c + 1) * r) :=
    ndvd P2 P3 (by norm_num) (ndvd P2 P5 (by norm_num) hr2)
  have hn3 : ∀ k, ¬ 3 ∣ 5 ^ k * r := fun k => ndvd P3 P5 (by norm_num) hr3
  have h7 : ¬ 7 ∣ 2 ^ 3 * (3 ^ (b + 1) * (5 ^ (c + 1) * r)) :=
    ndvd P7 P2 (by norm_num) (ndvd P7 P3 (by norm_num) (ndvd P7 P5 (by norm_num) hr7))
  refine fin (m := 7 ^ 1 * (2 ^ 3 * (3 ^ (b + 1) * (5 ^ (c + 1) * r)))) (u := 15) (v := 14)
    (K := 2 ^ 2 * (3 ^ (b + 1) * (5 ^ (c + 1) * r)))
    (A := 27) (B := 32) (α := 3 * (b + 3) * (c + 3)) (β := 2 * 4 * (b + 2) * (c + 2))
    (R := r.divisors.card)
    (by ring) (by ring) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    (by rw [dpm P2 (hn2 _), dpm P3 (hn3 _), dpm P5 hr5]; ring)
    (by rw [dpm P7 h7, dpm P2 hn2', dpm P3 (hn3 _), dpm P5 hr5]; ring) (by nlinarith)
  simp only [Nat.reduceSub]
  calc 15 ^ 27 ≤ 14 ^ 32 * 1 := by norm_num
    _ ≤ 14 ^ 32 * (2 ^ 2 * (3 ^ (b + 1) * (5 ^ (c + 1) * r))) ^ 5 :=
        Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hK)

lemma caseP5b (a b c r : ℕ) (hr2 : ¬ 2 ∣ r) (hr3 : ¬ 3 ∣ r) (hr5 : ¬ 5 ∣ r) (hr7 : ¬ 7 ∣ r)
    (hr : r ≠ 0) :
    ∃ m, 0 < m ∧ m < 2 ^ (a + 4) * (3 ^ b * (5 ^ (c + 2) * r)) ∧
      (2 ^ (a + 4) * (3 ^ b * (5 ^ (c + 2) * r))) ^
        (2 ^ (a + 4) * (3 ^ b * (5 ^ (c + 2) * r))).divisors.card ≤ m ^ m.divisors.card := by
  have hK : 40 ≤ 2 ^ (a + 3) * (3 ^ b * (5 ^ (c + 1) * r)) := by
    have h1 : 2 ^ 3 ≤ 2 ^ (a + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ 3 ^ b := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 5 ^ 1 ≤ 5 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 := rpos hr
    have : 5 ≤ 5 ^ (c + 1) * r := by nlinarith
    have : 5 ≤ 3 ^ b * (5 ^ (c + 1) * r) := by nlinarith
    nlinarith
  have hn2 : ∀ k, ¬ 2 ∣ 3 ^ b * (5 ^ k * r) := fun k =>
    ndvd P2 P3 (by norm_num) (ndvd P2 P5 (by norm_num) hr2)
  have hn3 : ∀ k, ¬ 3 ∣ 5 ^ k * r := fun k => ndvd P3 P5 (by norm_num) hr3
  have h7 : ¬ 7 ∣ 2 ^ (a + 3) * (3 ^ b * (5 ^ (c + 1) * r)) :=
    ndvd P7 P2 (by norm_num) (ndvd P7 P3 (by norm_num) (ndvd P7 P5 (by norm_num) hr7))
  refine fin (m := 7 ^ 1 * (2 ^ (a + 3) * (3 ^ b * (5 ^ (c + 1) * r)))) (u := 10) (v := 7)
    (K := 2 ^ (a + 3) * (3 ^ b * (5 ^ (c + 1) * r)))
    (A := 15) (B := 16) (α := (a + 5) * (b + 1) * (c + 3)) (β := 2 * (a + 4) * (b + 1) * (c + 2))
    (R := r.divisors.card)
    (by ring) (by ring) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    (by rw [dpm P2 (hn2 _), dpm P3 (hn3 _), dpm P5 hr5]; ring)
    (by rw [dpm P7 h7, dpm P2 (hn2 _), dpm P3 (hn3 _), dpm P5 hr5]; ring) ?_
  · simp only [Nat.reduceSub, pow_one]
    nlinarith
  · have h0 : 16 * ((a + 5) * (c + 3)) ≤ 30 * ((a + 4) * (c + 2)) := by nlinarith
    calc 16 * ((a + 5) * (b + 1) * (c + 3)) = (16 * ((a + 5) * (c + 3))) * (b + 1) := by ring
      _ ≤ (30 * ((a + 4) * (c + 2))) * (b + 1) := Nat.mul_le_mul_right _ h0
      _ = 15 * (2 * (a + 4) * (b + 1) * (c + 2)) := by ring

lemma caseP7a (p q b c e r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq : q.Prime) (hpq : p < q)
    (hq2 : q < 2 * p) (hr2 : ¬ 2 ∣ r) (hr3 : ¬ 3 ∣ r) (hr5 : ¬ 5 ∣ r) (hrp : ¬ p ∣ r)
    (hrq : ¬ q ∣ r) (hr : r ≠ 0) :
    ∃ m, 0 < m ∧ m < 2 ^ 2 * (3 ^ b * (5 ^ (c + 2) * (p ^ (e + 2) * r))) ∧
      (2 ^ 2 * (3 ^ b * (5 ^ (c + 2) * (p ^ (e + 2) * r)))) ^
        (2 ^ 2 * (3 ^ b * (5 ^ (c + 2) * (p ^ (e + 2) * r)))).divisors.card
          ≤ m ^ m.divisors.card := by
  have hK : 20 * p ≤ 2 ^ 2 * (3 ^ b * (5 ^ (c + 1) * (p ^ (e + 1) * r))) := by
    have h2 : 1 ≤ 3 ^ b := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 5 ^ 1 ≤ 5 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3' : p ^ 1 ≤ p ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 := rpos hr
    simp only [pow_one] at h3 h3'
    have : p ≤ p ^ (e + 1) * r := by nlinarith
    have : 5 * p ≤ 5 ^ (c + 1) * (p ^ (e + 1) * r) := by nlinarith
    have : 5 * p ≤ 3 ^ b * (5 ^ (c + 1) * (p ^ (e + 1) * r)) := by nlinarith
    nlinarith
  have p2 : p ≠ 2 := by omega
  have p3 : p ≠ 3 := by omega
  have p5 : p ≠ 5 := by omega
  have hn2 : ∀ k l, ¬ 2 ∣ 3 ^ b * (5 ^ k * (p ^ l * r)) := fun k l =>
    ndvd P2 P3 (by norm_num) (ndvd P2 P5 (by norm_num) (ndvd P2 hp (Ne.symm p2) hr2))
  have hn3 : ∀ k l, ¬ 3 ∣ 5 ^ k * (p ^ l * r) := fun k l =>
    ndvd P3 P5 (by norm_num) (ndvd P3 hp (Ne.symm p3) hr3)
  have hn5 : ∀ l, ¬ 5 ∣ p ^ l * r := fun l => ndvd P5 hp (Ne.symm p5) hr5
  have hq' : ¬ q ∣ 2 ^ 3 * (3 ^ b * (5 ^ (c + 1) * (p ^ (e + 1) * r))) :=
    ndvd hq P2 (by omega) (ndvd hq P3 (by omega) (ndvd hq P5 (by omega) (ndvd hq hp (by omega) hrq)))
  refine fin (m := q ^ 1 * (2 ^ 3 * (3 ^ b * (5 ^ (c + 1) * (p ^ (e + 1) * r))))) (u := 5 * p)
    (v := 2 * q) (K := 2 ^ 2 * (3 ^ b * (5 ^ (c + 1) * (p ^ (e + 1) * r))))
    (A := 27) (B := 32) (α := 3 * (b + 1) * (c + 3) * (e + 3))
    (β := 2 * 4 * (b + 1) * (c + 2) * (e + 2)) (R := r.divisors.card)
    (by ring) (by ring) (by omega) (by omega) (by omega) (by norm_num) (by norm_num) ?_
    (by rw [dpm P2 (hn2 _ _), dpm P3 (hn3 _ _), dpm P5 (hn5 _), dpm hp hrp]; ring)
    (by rw [dpm hq hq', dpm P2 (hn2 _ _), dpm P3 (hn3 _ _), dpm P5 (hn5 _), dpm hp hrp]; ring) ?_
  · simp only [Nat.reduceSub]
    calc (5 * p) ^ 27 = 5 ^ 27 * p ^ 27 := by ring
      _ ≤ (2 ^ 32 * 20 ^ 5 * 7 ^ 10) * p ^ 27 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ (2 ^ 32 * 20 ^ 5 * p ^ 10) * p ^ 27 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp7 _))
      _ = (2 * p) ^ 32 * (20 * p) ^ 5 := by ring
      _ ≤ (2 * q) ^ 32 * (2 ^ 2 * (3 ^ b * (5 ^ (c + 1) * (p ^ (e + 1) * r)))) ^ 5 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left hK _)
  · have h0 : 4 * ((c + 3) * (e + 3)) ≤ 9 * ((c + 2) * (e + 2)) := by nlinarith
    calc 32 * (3 * (b + 1) * (c + 3) * (e + 3)) = (24 * (4 * ((c + 3) * (e + 3)))) * (b + 1) := by
          ring
      _ ≤ (24 * (9 * ((c + 2) * (e + 2)))) * (b + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h0)
      _ = 27 * (2 * 4 * (b + 1) * (c + 2) * (e + 2)) := by ring

lemma caseP7b (p q a b c e r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq : q.Prime) (hpq : p < q)
    (hq2 : q < 2 * p) (hb : 2 ≤ b) (hc : 2 ≤ c) (hr2 : ¬ 2 ∣ r) (hr3 : ¬ 3 ∣ r) (hr5 : ¬ 5 ∣ r)
    (hrp : ¬ p ∣ r) (hrq : ¬ q ∣ r) (hr : r ≠ 0) :
    ∃ m, 0 < m ∧ m < 2 ^ (a + 4) * (3 ^ b * (5 ^ c * (p ^ (e + 2) * r))) ∧
      (2 ^ (a + 4) * (3 ^ b * (5 ^ c * (p ^ (e + 2) * r)))) ^
        (2 ^ (a + 4) * (3 ^ b * (5 ^ c * (p ^ (e + 2) * r)))).divisors.card
          ≤ m ^ m.divisors.card := by
  have hK : 1800 * p ≤ 2 ^ (a + 3) * (3 ^ b * (5 ^ c * (p ^ (e + 1) * r))) := by
    have h1 : 2 ^ 3 ≤ 2 ^ (a + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 3 ^ 2 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    have h3 : 5 ^ 2 ≤ 5 ^ c := Nat.pow_le_pow_right (by norm_num) hc
    have h3' : p ^ 1 ≤ p ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 := rpos hr
    simp only [pow_one] at h3'
    norm_num at h1 h2 h3
    have : p ≤ p ^ (e + 1) * r := by nlinarith
    have : 25 * p ≤ 5 ^ c * (p ^ (e + 1) * r) := by nlinarith
    have : 225 * p ≤ 3 ^ b * (5 ^ c * (p ^ (e + 1) * r)) := by nlinarith
    nlinarith
  have p2 : p ≠ 2 := by omega
  have p3 : p ≠ 3 := by omega
  have p5 : p ≠ 5 := by omega
  have hn2 : ∀ l, ¬ 2 ∣ 3 ^ b * (5 ^ c * (p ^ l * r)) := fun l =>
    ndvd P2 P3 (by norm_num) (ndvd P2 P5 (by norm_num) (ndvd P2 hp (Ne.symm p2) hr2))
  have hn3 : ∀ l, ¬ 3 ∣ 5 ^ c * (p ^ l * r) := fun l =>
    ndvd P3 P5 (by norm_num) (ndvd P3 hp (Ne.symm p3) hr3)
  have hn5 : ∀ l, ¬ 5 ∣ p ^ l * r := fun l => ndvd P5 hp (Ne.symm p5) hr5
  have hq' : ¬ q ∣ 2 ^ (a + 3) * (3 ^ b * (5 ^ c * (p ^ (e + 1) * r))) :=
    ndvd hq P2 (by omega) (ndvd hq P3 (by omega) (ndvd hq P5 (by omega) (ndvd hq hp (by omega) hrq)))
  refine fin (m := q ^ 1 * (2 ^ (a + 3) * (3 ^ b * (5 ^ c * (p ^ (e + 1) * r))))) (u := 2 * p)
    (v := q) (K := 2 ^ (a + 3) * (3 ^ b * (5 ^ c * (p ^ (e + 1) * r))))
    (A := 15) (B := 16) (α := (a + 5) * (b + 1) * (c + 1) * (e + 3))
    (β := 2 * (a + 4) * (b + 1) * (c + 1) * (e + 2)) (R := r.divisors.card)
    (by ring) (by ring) (by omega) hq2 (by omega) (by norm_num) (by norm_num) ?_
    (by rw [dpm P2 (hn2 _), dpm P3 (hn3 _), dpm P5 (hn5 _), dpm hp hrp]; ring)
    (by rw [dpm hq hq', dpm P2 (hn2 _), dpm P3 (hn3 _), dpm P5 (hn5 _), dpm hp hrp]; ring) ?_
  · simp only [Nat.reduceSub, pow_one]
    calc (2 * p) ^ 15 = 2 ^ 15 * p ^ 15 := by ring
      _ ≤ (1800 * 7 * 7) * p ^ 15 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ (1800 * p * p) * p ^ 15 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp7) hp7)
      _ = p ^ 16 * (1800 * p) := by ring
      _ ≤ q ^ 16 * (2 ^ (a + 3) * (3 ^ b * (5 ^ c * (p ^ (e + 1) * r)))) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hpq.le _) hK
  · have h0 : 16 * ((a + 5) * (e + 3)) ≤ 30 * ((a + 4) * (e + 2)) := by nlinarith
    calc 16 * ((a + 5) * (b + 1) * (c + 1) * (e + 3))
        = (16 * ((a + 5) * (e + 3))) * ((b + 1) * (c + 1)) := by ring
      _ ≤ (30 * ((a + 4) * (e + 2))) * ((b + 1) * (c + 1)) := Nat.mul_le_mul_right _ h0
      _ = 15 * (2 * (a + 4) * (b + 1) * (c + 1) * (e + 2)) := by ring

lemma eq_one_of {r : ℕ} (h : ∀ l, l.Prime → l ∣ r → False) : r = 1 := by
  by_contra hne
  exact h _ (Nat.minFac_prime hne) (Nat.minFac_dvd r)

lemma ev24 {a : ℕ} (h : Even a) (h2 : 2 ≤ a) : a = 2 ∨ 4 ≤ a := by
  obtain ⟨t, ht⟩ := h; omega

lemma core (n : ℕ) (hn : 1 < n) (h4 : n ≠ 4) (h36 : n ≠ 36) (hodd : Odd n.divisors.card) :
    ∃ m, 0 < m ∧ m < n ∧ n ^ n.divisors.card ≤ m ^ m.divisors.card := by
  have hn0 : n ≠ 0 := by omega
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 hn
  obtain ⟨p, hpmem, hmax'⟩ : ∃ p ∈ n.primeFactors, ∀ l ∈ n.primeFactors, l ≤ p :=
    ⟨_, Finset.max'_mem _ hne, fun l hl => Finset.le_max' _ l hl⟩
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hpmem
  have hmax : ∀ l, l.Prime → l ∣ n → l ≤ p := fun l hl hld =>
    hmax' l (Nat.mem_primeFactors.2 ⟨hl, hld, hn0⟩)
  have hbig : ∀ l, l.Prime → p < l → ¬ l ∣ n := fun l hl hlt hd =>
    absurd (hmax l hl hd) (by omega)
  by_cases hA : ∃ q, q.Prime ∧ q < p ∧ ¬ q ∣ n
  · obtain ⟨q, hq, hqp, hqn⟩ := hA
    obtain ⟨e, r, rfl, hpr, hr0⟩ := peel n p hp hn0
    have hev := (par hp hpr hodd).1
    have he := two_le hp hpr hpn hev
    exact caseA p q e r hp hq hqp hpr (fun h => hqn (Dvd.dvd.mul_left h _)) he hr0
  push Not at hA
  have hp2 := hp.two_le
  obtain ⟨q, hq, hpq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hq2' : q < 2 * p := by
    refine lt_of_le_of_ne hq2 (fun h => ?_)
    have := hq.eq_one_or_self_of_dvd 2 (h ▸ dvd_mul_right 2 p)
    omega
  have hqn := hbig q hq hpq
  have h2n : 2 ∣ n := by
    rcases (show p = 2 ∨ 2 < p by omega) with h | h
    · exact h ▸ hpn
    · exact hA 2 P2 h
  have hpc : p = 2 ∨ p = 3 ∨ p = 5 ∨ 7 ≤ p := by
    rcases (show p < 7 ∨ 7 ≤ p by omega) with h | h
    · interval_cases p <;> first | omega | norm_num at hp
    · omega
  obtain ⟨a, r1, rfl, h2r1, hr10⟩ := peel n 2 P2 hn0
  obtain ⟨hae, hodd1⟩ := par P2 h2r1 hodd
  have ha := two_le P2 h2r1 h2n hae
  rcases hpc with hp' | hp' | hp' | hp'
  · subst hp'
    have h3 : ¬ 3 ∣ r1 := fun h => hbig 3 P3 (by norm_num) (Dvd.dvd.mul_left h _)
    rcases ev24 hae ha with h | h
    · exfalso
      subst h
      have : r1 = 1 := eq_one_of fun l hl hld => by
        have := hmax l hl (Dvd.dvd.mul_left hld _)
        have : l = 2 := by have := hl.two_le; omega
        exact h2r1 (this ▸ hld)
      subst this
      exact h4 (by norm_num)
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 4 := ⟨a - 4, by omega⟩
      exact caseP2 a' r1 h2r1 h3 hr10
  · subst hp'
    have h3r1 : 3 ∣ r1 := dvd_rest P3 P2 (by norm_num) hpn
    obtain ⟨b, r, rfl, h3r, hr0⟩ := peel r1 3 P3 hr10
    obtain ⟨hbe, _⟩ := par P3 h3r hodd1
    have hb := two_le P3 h3r h3r1 hbe
    have h2r : ¬ 2 ∣ r := fun h => h2r1 (Dvd.dvd.mul_left h _)
    have h5r : ¬ 5 ∣ r := fun h => hbig 5 P5 (by norm_num)
      (Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _)
    by_cases hab : a = 2 ∧ b = 2
    · exfalso
      obtain ⟨rfl, rfl⟩ := hab
      have : r = 1 := eq_one_of fun l hl hld => by
        have := hmax l hl (Dvd.dvd.mul_left (Dvd.dvd.mul_left hld _) _)
        have hl2 := hl.two_le
        rcases (show l = 2 ∨ l = 3 by omega) with h | h
        · exact h2r (h ▸ hld)
        · exact h3r (h ▸ hld)
      subst this
      exact h36 (by norm_num)
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
      have : 2 ≤ a' ∨ 2 ≤ b' := by
        rcases ev24 hae ha with h | h
        · rcases ev24 hbe hb with h' | h'
          · exact absurd ⟨h, h'⟩ hab
          · right; omega
        · left; omega
      exact caseP3 a' b' r h2r h3r h5r hr0 this
  · subst hp'
    have h3r1 : 3 ∣ r1 := dvd_rest P3 P2 (by norm_num) (hA 3 P3 (by norm_num))
    obtain ⟨b, r2, rfl, h3r2, hr20⟩ := peel r1 3 P3 hr10
    obtain ⟨hbe, hodd2⟩ := par P3 h3r2 hodd1
    have hb := two_le P3 h3r2 h3r1 hbe
    have h5r2 : 5 ∣ r2 := dvd_rest P5 P3 (by norm_num) (dvd_rest P5 P2 (by norm_num) hpn)
    obtain ⟨c, r, rfl, h5r, hr0⟩ := peel r2 5 P5 hr20
    obtain ⟨hce, _⟩ := par P5 h5r hodd2
    have hc := two_le P5 h5r h5r2 hce
    have h2r : ¬ 2 ∣ r := fun h => h2r1 (Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _)
    have h3r : ¬ 3 ∣ r := fun h => h3r2 (Dvd.dvd.mul_left h _)
    have h7r : ¬ 7 ∣ r := fun h => hbig 7 P7 (by norm_num)
      (Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _) _)
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
    rcases ev24 hae ha with h | h
    · subst h
      exact caseP5a b' c' r h2r h3r h5r h7r hr0
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 4 := ⟨a - 4, by omega⟩
      exact caseP5b a' (b' + 2) c' r h2r h3r h5r h7r hr0
  · have p2 : p ≠ 2 := by omega
    have p3 : p ≠ 3 := by omega
    have p5 : p ≠ 5 := by omega
    have h3r1 : 3 ∣ r1 := dvd_rest P3 P2 (by norm_num) (hA 3 P3 (by omega))
    obtain ⟨b, r2, rfl, h3r2, hr20⟩ := peel r1 3 P3 hr10
    obtain ⟨hbe, hodd2⟩ := par P3 h3r2 hodd1
    have hb := two_le P3 h3r2 h3r1 hbe
    have h5r2 : 5 ∣ r2 :=
      dvd_rest P5 P3 (by norm_num) (dvd_rest P5 P2 (by norm_num) (hA 5 P5 (by omega)))
    obtain ⟨c, r3, rfl, h5r3, hr30⟩ := peel r2 5 P5 hr20
    obtain ⟨hce, hodd3⟩ := par P5 h5r3 hodd2
    have hc := two_le P5 h5r3 h5r2 hce
    have hpr3 : p ∣ r3 :=
      dvd_rest hp P5 p5 (dvd_rest hp P3 p3 (dvd_rest hp P2 p2 hpn))
    obtain ⟨e, r, rfl, hpr, hr0⟩ := peel r3 p hp hr30
    obtain ⟨hee, _⟩ := par hp hpr hodd3
    have he := two_le hp hpr hpr3 hee
    have h2r : ¬ 2 ∣ r := fun h =>
      h2r1 (Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _) _)
    have h3r : ¬ 3 ∣ r := fun h => h3r2 (Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _)
    have h5r : ¬ 5 ∣ r := fun h => h5r3 (Dvd.dvd.mul_left h _)
    have hqr : ¬ q ∣ r := fun h => hqn
      (Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _) _) _)
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
    rcases ev24 hae ha with h | h
    · subst h
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
      exact caseP7a p q b c' e' r hp hp' hq hpq hq2' h2r h3r h5r hpr hqr hr0
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 4 := ⟨a - 4, by omega⟩
      exact caseP7b p q a' b c e' r hp hp' hq hpq hq2' hb hc h2r h3r h5r hpr hqr hr0

end OMA.W221

theorem OMA.solution : type_of% @OMA.S_oeis_a363657.main := by
  intro n hn h1 h4 h36 hneg _
  have hodd : Odd n.divisors.card := by
    by_contra h
    rw [Nat.not_odd_iff_even] at h
    unfold OMA.S_oeis_a363657.signedDivisorProduct at hneg
    exact absurd hneg (not_lt.2 (Even.pow_nonneg h _))
  obtain ⟨m, hm0, hmn, hle⟩ := OMA.W221.core n (by omega) h4 h36 hodd
  refine ⟨m, hm0, hmn, ?_⟩
  unfold OMA.S_oeis_a363657.signedDivisorProduct
  rw [abs_pow, abs_pow, abs_neg, abs_neg, Nat.abs_cast, Nat.abs_cast]
  exact_mod_cast hle
