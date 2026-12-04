import OMAStatements.S_mo_378402
import Mathlib

-- Parity of a geometric sum with odd ratio.
theorem OMA.geom_parity (q : ℕ) (hq : q % 2 = 1) :
    ∀ m : ℕ, (∑ i ∈ Finset.range m, q ^ i) % 2 = m % 2 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : q ^ m % 2 = 1 := by rw [Nat.pow_mod, hq]; simp
    rw [Finset.sum_range_succ, Nat.add_mod, ih, hp]
    omega

-- A geometric sum is 1 mod its ratio.
theorem OMA.geom_coprime (q : ℕ) (m : ℕ) : Nat.Coprime (∑ i ∈ Finset.range (m + 1), q ^ i) q := by
  rw [Finset.sum_range_succ', pow_zero]
  have : ∑ i ∈ Finset.range m, q ^ (i + 1) = q * ∑ i ∈ Finset.range m, q ^ i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  have h : Nat.Coprime q (1 + q * ∑ i ∈ Finset.range m, q ^ i) := by simp
  rw [add_comm]; exact h.symm

theorem OMA.solution : type_of% @OMA.S_mo_378402.main := by
  intro q k n hq hq4 hk4 hcop hodd hperf hdiv
  obtain ⟨hqk_odd, hn2_odd⟩ := Nat.odd_mul.mp hodd
  have hn_odd : Odd n := Nat.Odd.of_mul_right (by rw [← sq]; exact hn2_odd)
  have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
  set A := ArithmeticFunction.sigma 1 (q ^ k) with hA
  set B := ArithmeticFunction.sigma 1 (n ^ 2) with hB
  have hAsum : A = ∑ i ∈ Finset.range (k + 1), q ^ i := by
    rw [hA, ArithmeticFunction.sigma_one_apply_prime_pow hq]
  have hAB : A * B = 2 * (q ^ k * n ^ 2) := by
    rw [← hperf, hA, hB]
    exact (ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (Nat.Coprime.pow k 2 hcop)).symm
  have hAq : Nat.Coprime A (q ^ k) := by
    rw [hAsum]; exact Nat.Coprime.pow_right k (OMA.geom_coprime q k)
  have hAeven : A % 2 = 0 := by
    rw [hAsum, OMA.geom_parity q (Nat.odd_iff.mp hq_odd)]; omega
  have hn_pos : 0 < n := hn_odd.pos
  have hqk_pos : 0 < q ^ k := hqk_odd.pos
  obtain ⟨c, hc⟩ := hdiv
  have h1 : A * c = 2 * q ^ k * n := by
    have : n * (A * c) = n * (2 * q ^ k * n) := by
      calc n * (A * c) = A * (n * c) := by ring
        _ = A * B := by rw [hc]
        _ = 2 * (q ^ k * n ^ 2) := hAB
        _ = n * (2 * q ^ k * n) := by ring
    exact Nat.eq_of_mul_eq_mul_left hn_pos this
  have h2 : q ^ k ∣ c := by
    have : q ^ k ∣ A * c := ⟨2 * n, by rw [h1]; ring⟩
    exact (Nat.Coprime.dvd_mul_left hAq.symm).mp this
  obtain ⟨e, he⟩ := h2
  have h3 : A * e = 2 * n := by
    have : q ^ k * (A * e) = q ^ k * (2 * n) := by
      calc q ^ k * (A * e) = A * (q ^ k * e) := by ring
        _ = A * c := by rw [he]
        _ = 2 * q ^ k * n := h1
        _ = q ^ k * (2 * n) := by ring
    exact Nat.eq_of_mul_eq_mul_left hqk_pos this
  obtain ⟨a, ha⟩ : ∃ a, A = a * 2 := ⟨A / 2, by omega⟩
  have h4 : a * e = n := by
    have : 2 * (a * e) = 2 * n := by rw [← h3, ha]; ring
    omega
  have hae : Odd (a * e) := h4 ▸ hn_odd
  have he_odd : Odd e := Nat.Odd.of_mul_right hae
  have hBval : B = a * (e * q ^ k * e) := by rw [hc, he, ← h4]; ring
  have hX : Odd (e * q ^ k * e) := (he_odd.mul hqk_odd).mul he_odd
  rw [ha, hBval, Nat.gcd_mul_left, Nat.coprime_two_left.mpr hX, mul_one]
  omega
