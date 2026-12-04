import OMAReductions.R_oeis_a145376_R2
import Mathlib

open OMA.S_oeis_a145376

private lemma a145376_divisors {m q : ℕ} (hq : q.Prime) (h : m ∣ 2 * q) :
    m = 1 ∨ m = 2 ∨ m = q ∨ m = 2 * q := by
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp h
  rcases (Nat.dvd_prime Nat.prime_two).mp hy with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp hz with rfl | rfl <;> simp

/-- The factor-pair core: `a * (a + 2j + 1) = 2qP` with the nearest-triangle bound `j^2 < 2a + j`. -/
private lemma a145376_core {a j q P : ℕ} (hq : q.Prime) (hP : P.Prime) (hP3 : 3 ≤ P)
    (hab : a * (a + 2 * j + 1) = 2 * q * P) (hj : j * j < 2 * a + j) :
    (P - (2 * q + 2)) ^ 2 < 16 * q + 1 := by
  have hq2 := hq.two_le
  by_cases hle : P ≤ 2 * q + 2
  · rw [Nat.sub_eq_zero_of_le hle]; omega
  push Not at hle
  have hdvd : P ∣ a * (a + 2 * j + 1) := ⟨2 * q, by rw [hab]; ring⟩
  have hPq : 0 < q * P := Nat.mul_pos (by omega) (by omega)
  rcases (Nat.Prime.dvd_mul hP).mp hdvd with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- `a = P m`, so `m (a + 2j + 1) = 2q`
    have hm2 : m * (a + 2 * j + 1) = 2 * q := by
      have : P * (m * (a + 2 * j + 1)) = P * (2 * q) := by
        rw [← mul_assoc, ← hm, hab]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    rcases a145376_divisors hq ⟨a + 2 * j + 1, hm2.symm⟩ with h | h | h | h
    · have e1 : a = P := by rw [hm, h, mul_one]
      have e2 : a + 2 * j + 1 = 2 * q := by rw [h, one_mul] at hm2; exact hm2
      omega
    · have e1 : a = 2 * P := by rw [hm, h, mul_comm]
      have e2 : a + 2 * j + 1 = q := by rw [h] at hm2; omega
      omega
    · have e2 : a + 2 * j + 1 = 2 :=
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (by rw [h] at hm2; linarith)
      have e1 : a = P * q := by rw [hm, h]
      have : P * q ≥ 3 * 2 := Nat.mul_le_mul hP3 hq2
      omega
    · have e2 : a + 2 * j + 1 = 1 :=
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * q) (by rw [h] at hm2; linarith)
      have e1 : a = 0 := by omega
      rw [e1] at hab; simp at hab; omega
  · -- `a + 2j + 1 = P m`, so `a m = 2q`
    have hm2 : a * m = 2 * q := by
      have : P * (a * m) = P * (2 * q) := by
        have h1 : P * (a * m) = a * (P * m) := by ring
        rw [h1, ← hm, hab]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    rcases a145376_divisors hq ⟨a, by rw [← hm2, mul_comm]⟩ with h | h | h | h
    · -- a = 2q, P = 2q + 2j + 1
      have ha : a = 2 * q := by rw [h, mul_one] at hm2; exact hm2
      have hPj : P = 2 * q + 2 * j + 1 := by rw [h, mul_one] at hm; omega
      rw [ha] at hj
      have hj1 : 1 ≤ j := by omega
      have : P - (2 * q + 2) = 2 * j - 1 := by omega
      rw [this]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have : 2 * (i + 1) - 1 = 2 * i + 1 := by omega
      rw [this]; nlinarith
    · -- a = q, 2P = q + 2j + 1
      have ha : a = q := by rw [h] at hm2; omega
      have hPj : 2 * P = q + 2 * j + 1 := by rw [h] at hm; omega
      rw [ha] at hj
      exfalso
      have h3 : 2 * j > 3 * q + 3 := by omega
      nlinarith
    · -- a = 2, qP = 2j + 3
      have ha : a = 2 :=
        Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) (by rw [h] at hm2; linarith)
      have hPj : P * q = 2 + 2 * j + 1 := by rw [h, ha] at hm; omega
      rw [ha] at hj
      have hj2 : j ≤ 2 := by nlinarith
      have : P * q ≥ 3 * 2 := Nat.mul_le_mul hP3 hq2
      have : P * q ≥ 3 * q := Nat.mul_le_mul_right q hP3
      exfalso
      interval_cases j
      · omega
      · omega
      · have hd : q ∣ 7 := ⟨P, by rw [mul_comm]; omega⟩
        have h7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
        rw [h7] at hPj
        omega
    · -- a = 1, 2qP = 2j + 2
      have ha : a = 1 :=
        Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * q) (by rw [h] at hm2; linarith)
      have hPj : P * (2 * q) = 1 + 2 * j + 1 := by rw [h, ha] at hm; omega
      rw [ha] at hj
      have hj2 : j ≤ 1 := by nlinarith
      have : P * (2 * q) ≥ 3 * (2 * 2) := Nat.mul_le_mul hP3 (by omega)
      exfalso
      interval_cases j <;> omega

/-- The nearest triangle at or above `N > 0` is `k(k+1)/2` with `(k-1)k/2 < N`. -/
private lemma a145376_triCeil {N : ℕ} (hN : 0 < N) :
    ∃ k : ℕ, triCeil N = k * (k + 1) / 2 ∧ N ≤ k * (k + 1) / 2 ∧ k * (k + 1) < 2 * N + 2 * k := by
  have hne : {t : ℕ | IsTriangular t ∧ N ≤ t}.Nonempty := by
    refine ⟨N * (N + 1) / 2, ⟨N, rfl⟩, ?_⟩
    have e : (N * (N + 1)) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self N)
    have : N * (N + 1) = N * N + N := by ring
    have : N ≤ N * N := Nat.le_mul_self N
    omega
  obtain ⟨⟨k, hk⟩, hNk⟩ := Nat.sInf_mem hne
  refine ⟨k, hk, hk ▸ hNk, ?_⟩
  have hTk := hk ▸ hNk
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp at hTk; omega
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  by_contra hcon
  have hmin : triCeil N ≤ m * (m + 1) / 2 := by
    apply Nat.sInf_le
    refine ⟨⟨m, rfl⟩, ?_⟩
    have e1 : (m * (m + 1)) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self m)
    have : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    omega
  simp only [triCeil] at hmin
  rw [hk] at hmin
  have e1 : (m * (m + 1)) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self m)
  have : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
  omega

theorem OMA.solution : OMA.R_oeis_a145376_R2.H2 := by
  intro P q hP hP3 hq htri
  have hq2 := hq.two_le
  have hN : 0 < q * P := Nat.mul_pos (by omega) (by omega)
  obtain ⟨k, hk, hNk, hmin⟩ := a145376_triCeil hN
  obtain ⟨j, hj⟩ := htri
  rw [hk] at hj
  have ek : (k * (k + 1)) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self k)
  have ej : (j * (j + 1)) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self j)
  have hsum : k * (k + 1) = 2 * (q * P) + j * (j + 1) := by omega
  have hjk : j * (j + 1) < 2 * k := by omega
  have hjlt : j < k := by nlinarith
  obtain ⟨a, rfl⟩ : ∃ a, k = a + j := ⟨k - j, by omega⟩
  apply a145376_core hq hP hP3 (j := j) (a := a)
  · nlinarith
  · nlinarith
