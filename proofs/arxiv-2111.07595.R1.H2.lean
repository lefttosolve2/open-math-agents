import OMAReductions.R_arxiv_2111_07595_R1
import Mathlib

/-!
# Proof of Wei Theorem 1.1 (arXiv:2111.07595, Hypothesis H2)

We prove that for every positive integer `n` with `n % 4 = 3`,
`qint n * (cyclotomic n ℤ) ^ 3` divides `Ntil n` in `ℤ[X]`.

Proof overview:
1. Establish the terminating Gasper-Rahman quadratic summation formula
   via an explicit WZ telescoping pair `(grF, grG)`.
2. Deduce two polynomial vanishing identities by specialization at
   infinitely many points `Q ^ (-2 * M)`:
   - At `c = Q ^ (-m)` (for all `m ≥ 1`, arbitrary `b, d`), the cleared sum vanishes.
   - At `b = Q ^ (-m)` (for odd `m`, `d = c`), the sum vanishes.
3. Combine with creative microscoping (`a`, `d`) to prove `(cyclotomic n ℚ) ^ 4 ∣ Ntil n`,
   and elementary termwise divisibility for proper divisors `d ∣ n` (`1 < d < n`).
-/

namespace OMA.P_arxiv_2111_07595_R1_H2

open Polynomial

/-- The `q`-shifted factorial `(x; base)_k = ∏_{j < k} (1 - x * base ^ j)`. -/
def qPoch {R : Type*} [CommRing R] (x base : R) (k : ℕ) : R :=
  ∏ j ∈ Finset.range k, (1 - x * base ^ j)

lemma qPoch_zero {R : Type*} [CommRing R] (x base : R) : qPoch x base 0 = 1 := by
  simp [qPoch]

lemma qPoch_succ {R : Type*} [CommRing R] (x base : R) (k : ℕ) :
    qPoch x base (k + 1) = qPoch x base k * (1 - x * base ^ k) := by
  simp [qPoch, Finset.prod_range_succ]

lemma qPoch_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x base : R) (k : ℕ) :
    f (qPoch x base k) = qPoch (f x) (f base) k := by
  simp [qPoch, map_prod, map_sub, map_one, map_mul, map_pow]

lemma qPoch_eq_zero_of_exists {R : Type*} [CommRing R] (x base : R) (k : ℕ)
    (j : ℕ) (hj : j < k) (h0 : 1 - x * base ^ j = 0) : qPoch x base k = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hj) h0

/-! ## Section 1: Terminating Gasper-Rahman quadratic summation via WZ telescoping -/

section GasperRahmanWZ

variable {K : Type*} [Field K]

noncomputable def grTerm (Q c b : K) (M k : ℕ) : K :=
  (1 - c * Q ^ (3 * k)) / (1 - c) *
    (qPoch c Q k * qPoch b Q k * qPoch (Q / b) Q k * qPoch (Q ^ (-(2 * (M : ℤ)))) (Q ^ 2) k) /
    (qPoch (Q ^ 2) (Q ^ 2) k * qPoch (c * Q ^ 2 / b) (Q ^ 2) k *
      qPoch (c * b * Q) (Q ^ 2) k * qPoch (c * Q ^ (2 * M + 1)) Q k) *
    (c * Q ^ (2 * M)) ^ k * Q ^ (k * (k + 1) / 2)

noncomputable def grR (Q c b : K) (M : ℕ) : K :=
  qPoch (c * Q) Q (2 * M) / (qPoch (c * Q ^ 2 / b) (Q ^ 2) M * qPoch (c * b * Q) (Q ^ 2) M)

noncomputable def grF (Q c b : K) (M k : ℕ) : K :=
  grTerm Q c b M k / grR Q c b M

noncomputable def grG (Q c b : K) (M : ℕ) : ℕ → K
  | 0 => 0
  | k + 1 =>
    (1 / grR Q c b M) * (1 / (1 - c)) *
      (qPoch c Q (k + 1) * qPoch b Q (k + 1) * qPoch (Q / b) Q (k + 1) *
        qPoch (Q ^ (-(2 * (M : ℤ)))) (Q ^ 2) k) /
      (qPoch (Q ^ 2) (Q ^ 2) k * qPoch (c * Q ^ 2 / b) (Q ^ 2) k *
        qPoch (c * b * Q) (Q ^ 2) k * qPoch (c * Q ^ (2 * M + 1)) Q (k + 2)) *
      (c * Q ^ (2 * M)) ^ (k + 1) * Q ^ ((k + 1) * (k + 2) / 2)

/-- Nonvanishing conditions on `(Q, c, b)` up to `M` for the WZ identity. -/
structure GRGood (Q c b : K) (M : ℕ) : Prop where
  hQ : Q ≠ 0
  hb : b ≠ 0
  hc1 : 1 - c ≠ 0
  hQ2 : ∀ j < M, 1 - Q ^ (2 * (j + 1)) ≠ 0
  hcb1 : ∀ j < M, 1 - c * Q ^ 2 / b * (Q ^ 2) ^ j ≠ 0
  hcb2 : ∀ j < M, 1 - c * b * Q * (Q ^ 2) ^ j ≠ 0
  hcQ : ∀ j < 3 * M, 1 - c * Q ^ (j + 1) ≠ 0

lemma GRGood.mono {Q c b : K} {M N : ℕ} (h : GRGood Q c b N) (hMN : M ≤ N) :
    GRGood Q c b M where
  hQ := h.hQ
  hb := h.hb
  hc1 := h.hc1
  hQ2 j hj := h.hQ2 j (lt_of_lt_of_le hj hMN)
  hcb1 j hj := h.hcb1 j (lt_of_lt_of_le hj hMN)
  hcb2 j hj := h.hcb2 j (lt_of_lt_of_le hj hMN)
  hcQ j hj := h.hcQ j (by omega)

lemma qPoch_ne_zero {x base : K} {k : ℕ} (h : ∀ j < k, 1 - x * base ^ j ≠ 0) :
    qPoch x base k ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun j hj => h j (Finset.mem_range.mp hj)

lemma GRGood.grR_ne_zero {Q c b : K} {M : ℕ} (h : GRGood Q c b M) :
    grR Q c b M ≠ 0 := by
  unfold grR
  apply div_ne_zero
  · apply qPoch_ne_zero
    intro j hj
    have h1 := h.hcQ j (by omega)
    convert h1 using 1
    ring
  · apply mul_ne_zero
    · exact qPoch_ne_zero h.hcb1
    · exact qPoch_ne_zero h.hcb2

lemma qPoch_mul_shift {R : Type*} [CommRing R] (x base : R) (k : ℕ) :
    qPoch x base (k + 1) = (1 - x) * qPoch (x * base) base k := by
  induction k with
  | zero => simp [qPoch]
  | succ k ih =>
    rw [qPoch_succ, ih, qPoch_succ]
    ring

lemma qPoch_mul_shift2 {R : Type*} [CommRing R] (x base : R) (k : ℕ) :
    qPoch x base (k + 2) = (1 - x) * (1 - x * base) * qPoch (x * base ^ 2) base k := by
  rw [qPoch_mul_shift, qPoch_mul_shift]
  have : x * base * base = x * base ^ 2 := by ring
  rw [this]
  ring

lemma grR_succ {Q c b : K} {M : ℕ} (h : GRGood Q c b (M + 1)) :
    grR Q c b (M + 1) =
      grR Q c b M * ((1 - c * Q ^ (2 * M + 1)) * (1 - c * Q ^ (2 * M + 2))) /
        ((1 - c * Q ^ 2 / b * (Q ^ 2) ^ M) * (1 - c * b * Q * (Q ^ 2) ^ M)) := by
  unfold grR
  have h1 : 2 * (M + 1) = 2 * M + 1 + 1 := by omega
  rw [h1, qPoch_succ, qPoch_succ, qPoch_succ, qPoch_succ]
  have hcb1 : qPoch (c * Q ^ 2 / b) (Q ^ 2) M ≠ 0 :=
    qPoch_ne_zero fun j hj => h.hcb1 j (by omega)
  have hcb2 : qPoch (c * b * Q) (Q ^ 2) M ≠ 0 :=
    qPoch_ne_zero fun j hj => h.hcb2 j (by omega)
  have hcb1' : 1 - c * Q ^ 2 / b * (Q ^ 2) ^ M ≠ 0 := h.hcb1 M (by omega)
  have hcb2' : 1 - c * b * Q * (Q ^ 2) ^ M ≠ 0 := h.hcb2 M (by omega)
  field_simp
  ring

lemma gr_wz_step_zero {Q c b : K} {M : ℕ} (h : GRGood Q c b (M + 1)) :
    grF Q c b (M + 1) 0 - grF Q c b M 0 = grG Q c b M 1 - grG Q c b M 0 := by
  have hRM : grR Q c b M ≠ 0 := (h.mono (Nat.le_succ M)).grR_ne_zero
  have hQ : Q ≠ 0 := h.hQ
  have hb : b ≠ 0 := h.hb
  have hc1 : 1 - c ≠ 0 := h.hc1
  have hcM1 : 1 - c * Q ^ (2 * M + 1) ≠ 0 := by
    have := h.hcQ (2 * M) (by omega); convert this using 1
  have hcM2 : 1 - c * Q ^ (2 * M + 1) * Q ≠ 0 := by
    have := h.hcQ (2 * M + 1) (by omega); convert this using 1; ring
  have hcM2' : 1 - c * Q ^ (2 * M + 2) ≠ 0 := by
    have := h.hcQ (2 * M + 1) (by omega); convert this using 1
  have hcb1' : 1 - c * Q ^ 2 / b * (Q ^ 2) ^ M ≠ 0 := h.hcb1 M (by omega)
  have hcb2' : 1 - c * b * Q * (Q ^ 2) ^ M ≠ 0 := h.hcb2 M (by omega)
  simp only [grF, grG, grTerm, qPoch_zero, mul_zero, zero_add, pow_zero, mul_one,
    one_mul, div_one, sub_zero]
  rw [grR_succ h]
  simp only [qPoch_succ, qPoch_zero, pow_zero, mul_one, one_mul, pow_one]
  have hpowM : (Q ^ 2) ^ M = Q ^ (2 * M) := by ring
  have hpowM2 : Q ^ (2 * M + 2) = Q ^ (2 * M + 1) * Q := by ring
  rw [hpowM2]
  field_simp
  rw [hpowM]
  ring

lemma gr_wz_step_succ {Q c b : K} {M k : ℕ} (hk : k < M) (h : GRGood Q c b (M + 1)) :
    grF Q c b (M + 1) (k + 1) - grF Q c b M (k + 1) =
      grG Q c b M (k + 2) - grG Q c b M (k + 1) := by
  have hQ : Q ≠ 0 := h.hQ
  have hb : b ≠ 0 := h.hb
  have hc1 : 1 - c ≠ 0 := h.hc1
  have hRM : grR Q c b M ≠ 0 := (h.mono (Nat.le_succ M)).grR_ne_zero
  have hQ2k : qPoch (Q ^ 2) (Q ^ 2) k ≠ 0 :=
    qPoch_ne_zero fun j hj => by
      have := h.hQ2 j (by omega); convert this using 1; ring
  have hcb1k : qPoch (c * Q ^ 2 / b) (Q ^ 2) k ≠ 0 :=
    qPoch_ne_zero fun j hj => h.hcb1 j (by omega)
  have hcb2k : qPoch (c * b * Q) (Q ^ 2) k ≠ 0 :=
    qPoch_ne_zero fun j hj => h.hcb2 j (by omega)
  have hcM1 : 1 - c * Q ^ (2 * M + 1) ≠ 0 := by
    have := h.hcQ (2 * M) (by omega); convert this using 1
  have hcM2 : 1 - c * Q ^ (2 * M + 2) ≠ 0 := by
    have := h.hcQ (2 * M + 1) (by omega); convert this using 1
  have hcQk : qPoch (c * Q ^ (2 * M + 1)) Q (k + 1) ≠ 0 :=
    qPoch_ne_zero fun j hj => by
      have := h.hcQ (2 * M + j) (by omega); convert this using 1; ring
  have hshift_neg :
      qPoch (Q ^ (-(2 * ((M + 1 : ℕ) : ℤ)))) (Q ^ 2) (k + 1) =
        (1 - Q ^ (-(2 * ((M + 1 : ℕ) : ℤ)))) * qPoch (Q ^ (-(2 * (M : ℤ)))) (Q ^ 2) k := by
    rw [qPoch_mul_shift]
    congr 1
    have hpow : Q ^ (-(2 * ((M + 1 : ℕ) : ℤ))) * Q ^ 2 = Q ^ (-(2 * (M : ℤ))) := by
      rw [← zpow_natCast Q 2, ← zpow_add₀ hQ]
      congr 1; push_cast; ring
    rw [hpow]
  have hshift_pos :
      qPoch (c * Q ^ (2 * M + 1)) Q (k + 3) =
        (1 - c * Q ^ (2 * M + 1)) * (1 - c * Q ^ (2 * M + 2)) *
          qPoch (c * Q ^ (2 * (M + 1) + 1)) Q (k + 1) := by
    rw [qPoch_mul_shift2]
    have h1 : c * Q ^ (2 * M + 1) * Q = c * Q ^ (2 * M + 2) := by ring
    have h2 : c * Q ^ (2 * M + 1) * Q ^ 2 = c * Q ^ (2 * (M + 1) + 1) := by ring
    rw [h1, h2]
  have hqp_split :
      qPoch (c * Q ^ (2 * M + 1)) Q (k + 3) =
        qPoch (c * Q ^ (2 * M + 1)) Q (k + 1) *
          (1 - c * Q ^ (2 * M + 1) * Q ^ (k + 1)) *
          (1 - c * Q ^ (2 * M + 1) * Q ^ (k + 2)) := by
    rw [qPoch_succ, qPoch_succ]
  have hqp_split2 :
      qPoch (c * Q ^ (2 * M + 1)) Q (k + 2) =
        qPoch (c * Q ^ (2 * M + 1)) Q (k + 1) *
          (1 - c * Q ^ (2 * M + 1) * Q ^ (k + 1)) := by
    rw [qPoch_succ]
  have hqp_M3 :
      qPoch (c * Q ^ (2 * (M + 1) + 1)) Q (k + 1) =
        qPoch (c * Q ^ (2 * M + 1)) Q (k + 1) *
          (1 - c * Q ^ (2 * M + 1) * Q ^ (k + 1)) *
          (1 - c * Q ^ (2 * M + 1) * Q ^ (k + 2)) /
          ((1 - c * Q ^ (2 * M + 1)) * (1 - c * Q ^ (2 * M + 2))) := by
    rw [eq_div_iff (mul_ne_zero hcM1 hcM2), ← hqp_split, hshift_pos]
    ring
  -- Let u = Q^M, v = Q^k and factor out the common prefix C
  set u := Q ^ M
  set v := Q ^ k
  have hu : u ≠ 0 := pow_ne_zero _ hQ
  have hv : v ≠ 0 := pow_ne_zero _ hQ
  have hu2 : Q ^ (2 * M) = u ^ 2 := by dsimp [u]; ring
  have hv2 : (Q ^ 2) ^ k = v ^ 2 := by dsimp [v]; ring
  have hu2' : (Q ^ 2) ^ M = u ^ 2 := by dsimp [u]; ring
  have hneg_M : Q ^ (-(2 * (M : ℤ))) = (u ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_mul, zpow_natCast, zpow_ofNat, hu2']
  have hneg_M1 : Q ^ (-(2 * ((M + 1 : ℕ) : ℤ))) = (Q ^ 2 * u ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_mul, zpow_natCast, zpow_ofNat]
    congr 1; dsimp [u]; ring
  have htri : (k + 2) * (k + 3) / 2 = (k + 1) * (k + 2) / 2 + (k + 2) := by
    have : (k + 2) * (k + 3) = (k + 1) * (k + 2) + 2 * (k + 2) := by ring
    omega
  set C :=
    (qPoch c Q (k + 1) * qPoch b Q (k + 1) * qPoch (Q / b) Q (k + 1) *
      qPoch (Q ^ (-(2 * (M : ℤ)))) (Q ^ 2) k) /
    (grR Q c b M * (1 - c) *
      (qPoch (Q ^ 2) (Q ^ 2) k * qPoch (c * Q ^ 2 / b) (Q ^ 2) k *
        qPoch (c * b * Q) (Q ^ 2) k * qPoch (c * Q ^ (2 * M + 1)) Q (k + 1))) *
    (c * Q ^ (2 * M)) ^ (k + 1) * Q ^ ((k + 1) * (k + 2) / 2)
  have hF1 : grF Q c b (M + 1) (k + 1) = C *
      ((1 - c * Q ^ 3 * v ^ 3) * (1 - (Q ^ 2 * u ^ 2)⁻¹) *
        (1 - c * Q ^ 2 / b * u ^ 2) * (1 - c * b * Q * u ^ 2) * (Q ^ 2 * v ^ 2) /
        ((1 - Q ^ 2 * v ^ 2) * (1 - c * Q ^ 2 / b * v ^ 2) * (1 - c * b * Q * v ^ 2) *
          (1 - c * Q ^ 2 * u ^ 2 * v) * (1 - c * Q ^ 3 * u ^ 2 * v))) := by
    simp only [grF, grTerm]
    rw [grR_succ h, hshift_neg, hqp_M3]
    rw [qPoch_succ (Q ^ 2) (Q ^ 2) k, qPoch_succ (c * Q ^ 2 / b) (Q ^ 2) k,
      qPoch_succ (c * b * Q) (Q ^ 2) k]
    dsimp only [C]
    have hpowc : (c * Q ^ (2 * (M + 1))) ^ (k + 1) = (c * Q ^ (2 * M)) ^ (k + 1) * (Q ^ 2 * v ^ 2) := by
      have h1 : c * Q ^ (2 * (M + 1)) = (c * Q ^ (2 * M)) * Q ^ 2 := by ring
      rw [h1, mul_pow]
      have h2 : (Q ^ 2) ^ (k + 1) = Q ^ 2 * v ^ 2 := by dsimp [v]; ring
      rw [h2]
    have h3k : Q ^ (3 * (k + 1)) = Q ^ 3 * v ^ 3 := by dsimp [v]; ring
    have h2m1k1 : c * Q ^ (2 * M + 1) * Q ^ (k + 1) = c * Q ^ 2 * u ^ 2 * v := by dsimp [u, v]; ring
    have h2m1k2 : c * Q ^ (2 * M + 1) * Q ^ (k + 2) = c * Q ^ 3 * u ^ 2 * v := by dsimp [u, v]; ring
    rw [hpowc, h3k, hneg_M1, hv2, hu2', h2m1k1, h2m1k2]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    have hcancel1 : (1 - c * Q ^ (2 * M + 1)) * (1 - c * Q ^ (2 * M + 1))⁻¹ = 1 :=
      mul_inv_cancel₀ hcM1
    have hcancel2 : (1 - c * Q ^ (2 * M + 2)) * (1 - c * Q ^ (2 * M + 2))⁻¹ = 1 :=
      mul_inv_cancel₀ hcM2
    linear_combination
      ((1 - c * Q ^ 3 * v ^ 3) * (1 - c)⁻¹ *
        (qPoch c Q (k + 1) * qPoch b Q (k + 1) * qPoch (Q * b⁻¹) Q (k + 1) *
          (1 - (Q ^ 2 * u ^ 2)⁻¹) * qPoch (Q ^ (-(2 * (M : ℤ)))) (Q ^ 2) k) *
        ((qPoch (Q ^ 2) (Q ^ 2) k)⁻¹ * (1 - Q ^ 2 * v ^ 2)⁻¹ *
          (qPoch (c * Q ^ 2 * b⁻¹) (Q ^ 2) k)⁻¹ * (1 - c * Q ^ 2 * b⁻¹ * v ^ 2)⁻¹ *
          (qPoch (c * b * Q) (Q ^ 2) k)⁻¹ * (1 - c * b * Q * v ^ 2)⁻¹ *
          (qPoch (c * Q ^ (2 * M + 1)) Q (k + 1))⁻¹ *
          (1 - c * Q ^ 2 * u ^ 2 * v)⁻¹ * (1 - c * Q ^ 3 * u ^ 2 * v)⁻¹) *
        (c * Q ^ (2 * M)) ^ (k + 1) * (Q ^ 2 * v ^ 2) * Q ^ ((k + 1) * (k + 2) / 2) *
        (grR Q c b M)⁻¹ * (1 - c * Q ^ 2 * b⁻¹ * u ^ 2) * (1 - c * b * Q * u ^ 2)) *
      (hcancel1 * (1 - c * Q ^ (2 * M + 2)) * (1 - c * Q ^ (2 * M + 2))⁻¹ + hcancel2)
  have hF0 : grF Q c b M (k + 1) = C *
      ((1 - c * Q ^ 3 * v ^ 3) * (1 - (u ^ 2)⁻¹ * v ^ 2) /
        ((1 - Q ^ 2 * v ^ 2) * (1 - c * Q ^ 2 / b * v ^ 2) * (1 - c * b * Q * v ^ 2))) := by
    simp only [grF, grTerm]
    rw [qPoch_succ (Q ^ (-(2 * (M : ℤ)))) (Q ^ 2) k]
    rw [qPoch_succ (Q ^ 2) (Q ^ 2) k, qPoch_succ (c * Q ^ 2 / b) (Q ^ 2) k,
      qPoch_succ (c * b * Q) (Q ^ 2) k]
    dsimp only [C]
    have h3k : Q ^ (3 * (k + 1)) = Q ^ 3 * v ^ 3 := by dsimp [v]; ring
    rw [h3k, hv2]
    have hneg_factor : 1 - Q ^ (-(2 * (M : ℤ))) * v ^ 2 = 1 - (u ^ 2)⁻¹ * v ^ 2 := by rw [hneg_M]
    rw [hneg_factor]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hG2 : grG Q c b M (k + 2) = C *
      ((1 - c * Q * v) * (1 - b * Q * v) * (1 - Q ^ 2 * v / b) * (1 - (u ^ 2)⁻¹ * v ^ 2) *
        (c * u ^ 2) * (Q ^ 2 * v) /
        ((1 - Q ^ 2 * v ^ 2) * (1 - c * Q ^ 2 / b * v ^ 2) * (1 - c * b * Q * v ^ 2) *
          (1 - c * Q ^ 2 * u ^ 2 * v) * (1 - c * Q ^ 3 * u ^ 2 * v))) := by
    simp only [grG]
    rw [qPoch_succ c Q (k + 1), qPoch_succ b Q (k + 1), qPoch_succ (Q / b) Q (k + 1)]
    rw [qPoch_succ (Q ^ (-(2 * (M : ℤ)))) (Q ^ 2) k]
    rw [qPoch_succ (Q ^ 2) (Q ^ 2) k, qPoch_succ (c * Q ^ 2 / b) (Q ^ 2) k,
      qPoch_succ (c * b * Q) (Q ^ 2) k, hqp_split]
    dsimp only [C]
    rw [htri, pow_add Q ((k + 1) * (k + 2) / 2) (k + 2), hv2]
    have hneg_factor : 1 - Q ^ (-(2 * (M : ℤ))) * v ^ 2 = 1 - (u ^ 2)⁻¹ * v ^ 2 := by rw [hneg_M]
    have hpowc : (c * Q ^ (2 * M)) ^ (k + 2) = (c * Q ^ (2 * M)) ^ (k + 1) * (c * u ^ 2) := by
      rw [pow_succ, hu2]
    have hQk1 : Q ^ (k + 1) = Q * v := by dsimp [v]; ring
    have hQk2 : Q ^ (k + 2) = Q ^ 2 * v := by dsimp [v]; ring
    have h2m1k1 : c * Q ^ (2 * M + 1) * Q ^ (k + 1) = c * Q ^ 2 * u ^ 2 * v := by dsimp [u, v]; ring
    have h2m1k2 : c * Q ^ (2 * M + 1) * Q ^ (k + 2) = c * Q ^ 3 * u ^ 2 * v := by dsimp [u, v]; ring
    rw [hneg_factor, hpowc, h2m1k1, h2m1k2, hQk2]
    rw [show c * Q ^ (k + 1) = c * Q * v by rw [hQk1]; ring,
        show b * Q ^ (k + 1) = b * Q * v by rw [hQk1]; ring,
        show Q / b * Q ^ (k + 1) = Q ^ 2 * v / b by rw [hQk1]; ring]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hG1 : grG Q c b M (k + 1) = C * (1 / (1 - c * Q ^ 2 * u ^ 2 * v)) := by
    simp only [grG]
    rw [hqp_split2]
    dsimp only [C]
    have h2m1k1 : c * Q ^ (2 * M + 1) * Q ^ (k + 1) = c * Q ^ 2 * u ^ 2 * v := by dsimp [u, v]; ring
    rw [h2m1k1]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hF1, hF0, hG2, hG1, ← mul_sub, ← mul_sub]
  congr 1
  have h3 : 1 - Q ^ 2 * v ^ 2 ≠ 0 := by have := h.hQ2 k (by omega); convert this using 1; dsimp [v]; ring
  have h4 : 1 - c * Q ^ 2 / b * v ^ 2 ≠ 0 := by rw [← hv2]; exact h.hcb1 k (by omega)
  have h5 : 1 - c * b * Q * v ^ 2 ≠ 0 := by rw [← hv2]; exact h.hcb2 k (by omega)
  have h6 : 1 - c * Q ^ 2 * u ^ 2 * v ≠ 0 := by
    have := h.hcQ (2 * M + k + 1) (by omega); convert this using 1; dsimp [u, v]; ring
  have h7 : 1 - c * Q ^ 3 * u ^ 2 * v ≠ 0 := by
    have := h.hcQ (2 * M + k + 2) (by omega); convert this using 1; dsimp [u, v]; ring
  set d3 := 1 - Q ^ 2 * v ^ 2
  set d4 := 1 - c * Q ^ 2 / b * v ^ 2
  set d5 := 1 - c * b * Q * v ^ 2
  set d6 := 1 - c * Q ^ 2 * u ^ 2 * v
  set d7 := 1 - c * Q ^ 3 * u ^ 2 * v
  have hD : d3 * d4 * d5 * d6 * d7 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h3 h4) h5) h6) h7
  apply mul_right_cancel₀ hD
  have ht1 :
      (1 - c * Q ^ 3 * v ^ 3) * (1 - (Q ^ 2 * u ^ 2)⁻¹) *
        (1 - c * Q ^ 2 / b * u ^ 2) * (1 - c * b * Q * u ^ 2) * (Q ^ 2 * v ^ 2) /
        (d3 * d4 * d5 * d6 * d7) * (d3 * d4 * d5 * d6 * d7) =
      (1 - c * Q ^ 3 * v ^ 3) * (1 - (Q ^ 2 * u ^ 2)⁻¹) *
        (1 - c * Q ^ 2 / b * u ^ 2) * (1 - c * b * Q * u ^ 2) * (Q ^ 2 * v ^ 2) :=
    div_mul_cancel₀ _ hD
  have ht2 :
      (1 - c * Q ^ 3 * v ^ 3) * (1 - (u ^ 2)⁻¹ * v ^ 2) / (d3 * d4 * d5) *
        (d3 * d4 * d5 * d6 * d7) =
      (1 - c * Q ^ 3 * v ^ 3) * (1 - (u ^ 2)⁻¹ * v ^ 2) * d6 * d7 := by
    have h345 : d3 * d4 * d5 ≠ 0 := mul_ne_zero (mul_ne_zero h3 h4) h5
    rw [show d3 * d4 * d5 * d6 * d7 = (d3 * d4 * d5) * (d6 * d7) by ring,
      ← mul_assoc, div_mul_cancel₀ _ h345]
    ring
  have ht3 :
      (1 - c * Q * v) * (1 - b * Q * v) * (1 - Q ^ 2 * v / b) * (1 - (u ^ 2)⁻¹ * v ^ 2) *
        (c * u ^ 2) * (Q ^ 2 * v) / (d3 * d4 * d5 * d6 * d7) * (d3 * d4 * d5 * d6 * d7) =
      (1 - c * Q * v) * (1 - b * Q * v) * (1 - Q ^ 2 * v / b) * (1 - (u ^ 2)⁻¹ * v ^ 2) *
        (c * u ^ 2) * (Q ^ 2 * v) :=
    div_mul_cancel₀ _ hD
  have ht4 :
      1 / d6 * (d3 * d4 * d5 * d6 * d7) = d3 * d4 * d5 * d7 := by
    rw [show d3 * d4 * d5 * d6 * d7 = d6 * (d3 * d4 * d5 * d7) by ring,
      ← mul_assoc, one_div_mul_cancel h6, one_mul]
  rw [sub_mul _ _ (d3 * d4 * d5 * d6 * d7), sub_mul _ _ (d3 * d4 * d5 * d6 * d7), ht1, ht2, ht3, ht4]
  dsimp only [d3, d4, d5, d6, d7]
  field_simp
  ring

lemma gr_wz_last {Q c b : K} {M : ℕ} (h : GRGood Q c b (M + 1)) :
    grF Q c b (M + 1) (M + 1) = -grG Q c b M (M + 1) := by
  have hQ : Q ≠ 0 := h.hQ
  have hb : b ≠ 0 := h.hb
  have hc1 : 1 - c ≠ 0 := h.hc1
  have hRM : grR Q c b M ≠ 0 := (h.mono (Nat.le_succ M)).grR_ne_zero
  have hcM1 : 1 - c * Q ^ (2 * M + 1) ≠ 0 := by
    have := h.hcQ (2 * M) (by omega); convert this using 1
  have hcM2 : 1 - c * Q ^ (2 * M + 2) ≠ 0 := by
    have := h.hcQ (2 * M + 1) (by omega); convert this using 1
  have hshift_neg :
      qPoch (Q ^ (-(2 * ((M + 1 : ℕ) : ℤ)))) (Q ^ 2) (M + 1) =
        (1 - Q ^ (-(2 * ((M + 1 : ℕ) : ℤ)))) * qPoch (Q ^ (-(2 * (M : ℤ)))) (Q ^ 2) M := by
    rw [qPoch_mul_shift]
    congr 1
    have hpow : Q ^ (-(2 * ((M + 1 : ℕ) : ℤ))) * Q ^ 2 = Q ^ (-(2 * (M : ℤ))) := by
      rw [← zpow_natCast Q 2, ← zpow_add₀ hQ]
      congr 1; push_cast; ring
    rw [hpow]
  have hshift_pos :
      qPoch (c * Q ^ (2 * M + 1)) Q (M + 3) =
        (1 - c * Q ^ (2 * M + 1)) * (1 - c * Q ^ (2 * M + 2)) *
          qPoch (c * Q ^ (2 * (M + 1) + 1)) Q (M + 1) := by
    rw [qPoch_mul_shift2]
    have h1 : c * Q ^ (2 * M + 1) * Q = c * Q ^ (2 * M + 2) := by ring
    have h2 : c * Q ^ (2 * M + 1) * Q ^ 2 = c * Q ^ (2 * (M + 1) + 1) := by ring
    rw [h1, h2]
  have hqp_M3 :
      qPoch (c * Q ^ (2 * (M + 1) + 1)) Q (M + 1) =
        qPoch (c * Q ^ (2 * M + 1)) Q (M + 2) *
          (1 - c * Q ^ (2 * M + 1) * Q ^ (M + 2)) /
          ((1 - c * Q ^ (2 * M + 1)) * (1 - c * Q ^ (2 * M + 2))) := by
    rw [eq_div_iff (mul_ne_zero hcM1 hcM2), ← qPoch_succ, hshift_pos]
    ring
  set u := Q ^ M
  have hu : u ≠ 0 := pow_ne_zero _ hQ
  have hu2' : (Q ^ 2) ^ M = u ^ 2 := by dsimp [u]; ring
  have hneg_M1 : Q ^ (-(2 * ((M + 1 : ℕ) : ℤ))) = (Q ^ 2 * u ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_mul, zpow_natCast, zpow_ofNat]
    congr 1; dsimp [u]; ring
  set C :=
    (qPoch c Q (M + 1) * qPoch b Q (M + 1) * qPoch (Q / b) Q (M + 1) *
      qPoch (Q ^ (-(2 * (M : ℤ)))) (Q ^ 2) M) /
    (grR Q c b M * (1 - c) *
      (qPoch (Q ^ 2) (Q ^ 2) M * qPoch (c * Q ^ 2 / b) (Q ^ 2) M *
        qPoch (c * b * Q) (Q ^ 2) M * qPoch (c * Q ^ (2 * M + 1)) Q (M + 2))) *
    (c * Q ^ (2 * M)) ^ (M + 1) * Q ^ ((M + 1) * (M + 2) / 2)
  have hG : grG Q c b M (M + 1) = C := by
    simp only [grG]; dsimp only [C]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hF : grF Q c b (M + 1) (M + 1) = C *
      ((1 - c * Q ^ 3 * u ^ 3) * (1 - (Q ^ 2 * u ^ 2)⁻¹) *
        (1 - c * Q ^ 2 / b * u ^ 2) * (1 - c * b * Q * u ^ 2) * (Q ^ 2 * u ^ 2) /
        ((1 - Q ^ 2 * u ^ 2) * (1 - c * Q ^ 2 / b * u ^ 2) * (1 - c * b * Q * u ^ 2) *
          (1 - c * Q ^ 3 * u ^ 3))) := by
    simp only [grF, grTerm]
    rw [grR_succ h, hshift_neg, hqp_M3, hneg_M1]
    rw [qPoch_succ (Q ^ 2) (Q ^ 2) M, qPoch_succ (c * Q ^ 2 / b) (Q ^ 2) M,
      qPoch_succ (c * b * Q) (Q ^ 2) M]
    dsimp only [C]
    have hpowc : (c * Q ^ (2 * (M + 1))) ^ (M + 1) =
        (c * Q ^ (2 * M)) ^ (M + 1) * (Q ^ 2 * u ^ 2) := by
      have h1 : c * Q ^ (2 * (M + 1)) = (c * Q ^ (2 * M)) * Q ^ 2 := by ring
      rw [h1, mul_pow]
      have h2 : (Q ^ 2) ^ (M + 1) = Q ^ 2 * u ^ 2 := by dsimp [u]; ring
      rw [h2]
    have h3M : Q ^ (3 * (M + 1)) = Q ^ 3 * u ^ 3 := by dsimp [u]; ring
    have h3M' : c * Q ^ (2 * M + 1) * Q ^ (M + 2) = c * Q ^ 3 * u ^ 3 := by dsimp [u]; ring
    rw [hpowc, h3M, hu2', h3M']
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    have hcancel1 : (1 - c * Q ^ (2 * M + 1)) * (1 - c * Q ^ (2 * M + 1))⁻¹ = 1 :=
      mul_inv_cancel₀ hcM1
    have hcancel2 : (1 - c * Q ^ (2 * M + 2)) * (1 - c * Q ^ (2 * M + 2))⁻¹ = 1 :=
      mul_inv_cancel₀ hcM2
    linear_combination
      ((1 - c * Q ^ 3 * u ^ 3) * (1 - c)⁻¹ *
        (qPoch c Q (M + 1) * qPoch b Q (M + 1) * qPoch (Q * b⁻¹) Q (M + 1) *
          (1 - (Q ^ 2 * u ^ 2)⁻¹) * qPoch (Q ^ (-(2 * (M : ℤ)))) (Q ^ 2) M) *
        ((qPoch (Q ^ 2) (Q ^ 2) M)⁻¹ * (1 - Q ^ 2 * u ^ 2)⁻¹ *
          (qPoch (c * Q ^ 2 * b⁻¹) (Q ^ 2) M)⁻¹ * (1 - c * Q ^ 2 * b⁻¹ * u ^ 2)⁻¹ *
          (qPoch (c * b * Q) (Q ^ 2) M)⁻¹ * (1 - c * b * Q * u ^ 2)⁻¹ *
          (qPoch (c * Q ^ (2 * M + 1)) Q (M + 2))⁻¹ * (1 - c * Q ^ 3 * u ^ 3)⁻¹) *
        (c * Q ^ (2 * M)) ^ (M + 1) * (Q ^ 2 * u ^ 2) * Q ^ ((M + 1) * (M + 2) / 2) *
        (grR Q c b M)⁻¹ * (1 - c * Q ^ 2 * b⁻¹ * u ^ 2) * (1 - c * b * Q * u ^ 2)) *
      (hcancel1 * (1 - c * Q ^ (2 * M + 2)) * (1 - c * Q ^ (2 * M + 2))⁻¹ + hcancel2)
  rw [hF, hG]
  have hQ2M : 1 - Q ^ 2 * u ^ 2 ≠ 0 := by have := h.hQ2 M (by omega); convert this using 1; dsimp [u]; ring
  have hcb1M : 1 - c * Q ^ 2 / b * u ^ 2 ≠ 0 := by rw [← hu2']; exact h.hcb1 M (by omega)
  have hcb2M : 1 - c * b * Q * u ^ 2 ≠ 0 := by rw [← hu2']; exact h.hcb2 M (by omega)
  have hc3M : 1 - c * Q ^ 3 * u ^ 3 ≠ 0 := by
    have := h.hcQ (3 * M + 2) (by omega); convert this using 1; dsimp [u]; ring
  have hval :
      (1 - c * Q ^ 3 * u ^ 3) * (1 - (Q ^ 2 * u ^ 2)⁻¹) *
        (1 - c * Q ^ 2 / b * u ^ 2) * (1 - c * b * Q * u ^ 2) * (Q ^ 2 * u ^ 2) /
        ((1 - Q ^ 2 * u ^ 2) * (1 - c * Q ^ 2 / b * u ^ 2) * (1 - c * b * Q * u ^ 2) *
          (1 - c * Q ^ 3 * u ^ 3)) = -1 := by
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hQ2M hcb1M) hcb2M) hc3M)]
    have hQu : Q ^ 2 * u ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hQ) (pow_ne_zero 2 hu)
    have hinv : (1 - (Q ^ 2 * u ^ 2)⁻¹) * (Q ^ 2 * u ^ 2) = Q ^ 2 * u ^ 2 - 1 := by
      rw [sub_mul, one_mul, inv_mul_cancel₀ hQu]
    linear_combination
      (1 - c * Q ^ 3 * u ^ 3) * (1 - c * Q ^ 2 / b * u ^ 2) * (1 - c * b * Q * u ^ 2) * hinv
  rw [hval, mul_neg_one]

theorem gasper_rahman_sum {Q c b : K} {M : ℕ} (h : GRGood Q c b M) :
    ∑ k ∈ Finset.range (M + 1), grTerm Q c b M k = grR Q c b M := by
  have hF : ∀ N ≤ M, ∑ k ∈ Finset.range (N + 1), grF Q c b N k = 1 := by
    intro N hNM
    induction N with
    | zero =>
      have hc1 : 1 - c ≠ 0 := h.hc1
      simp [grF, grTerm, grR, qPoch_zero, div_self hc1]
    | succ N ih =>
      have hN1 : GRGood Q c b (N + 1) := h.mono hNM
      have ih' := ih (Nat.le_of_succ_le hNM)
      have hdiff :
          ∑ k ∈ Finset.range (N + 2), grF Q c b (N + 1) k -
            ∑ k ∈ Finset.range (N + 1), grF Q c b N k = 0 := by
        rw [Finset.sum_range_succ, add_sub_right_comm, ← Finset.sum_sub_distrib]
        have hsum :
            ∑ k ∈ Finset.range (N + 1), (grF Q c b (N + 1) k - grF Q c b N k) =
              ∑ k ∈ Finset.range (N + 1), (grG Q c b N (k + 1) - grG Q c b N k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          cases k with
          | zero => exact gr_wz_step_zero hN1
          | succ k => exact gr_wz_step_succ (Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hk)) hN1
        rw [hsum, Finset.sum_range_sub (grG Q c b N) (N + 1)]
        rw [gr_wz_last hN1]
        simp [grG]
      rw [eq_of_sub_eq_zero hdiff, ih']
  have hM := hF M le_rfl
  simp only [grF, ← Finset.sum_div] at hM
  rwa [div_eq_one_iff_eq h.grR_ne_zero] at hM

/-! ## Section 2: Polynomial form in `c` and the two vanishing consequences -/

lemma ratFunc_X_ne_zero (F : Type*) [Field F] : (RatFunc.X : RatFunc F) ≠ 0 := by
  intro h
  have h1 : (algebraMap (Polynomial F) (RatFunc F)) Polynomial.X = 0 := by
    rw [RatFunc.algebraMap_X]; exact h
  have h2 : (Polynomial.X : Polynomial F) = 0 :=
    (RatFunc.algebraMap_injective F) (by rw [map_zero]; exact h1)
  exact Polynomial.X_ne_zero h2

lemma ratFunc_one_sub_X_mul_C_ne_zero {F : Type*} [Field F] {u : F} (hu : u ≠ 0) :
    (1 : RatFunc F) - RatFunc.X * RatFunc.C u ≠ 0 := by
  intro h
  have h1 : (algebraMap (Polynomial F) (RatFunc F)) (1 - Polynomial.X * Polynomial.C u) = 0 := by
    rw [map_sub, map_one, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]; exact h
  have h2 : (1 : Polynomial F) - Polynomial.X * Polynomial.C u = 0 :=
    (RatFunc.algebraMap_injective F) (by rw [map_zero]; exact h1)
  have h3 := congrArg (fun p => p.coeff 1) h2
  simp [Polynomial.coeff_one] at h3
  exact hu h3

lemma ratFunc_one_sub_C_mul_X_ne_zero {F : Type*} [Field F] {u : F} (hu : u ≠ 0) :
    (1 : RatFunc F) - RatFunc.C u * RatFunc.X ≠ 0 := by
  rw [mul_comm]; exact ratFunc_one_sub_X_mul_C_ne_zero hu

lemma ratFunc_one_sub_X_ne_zero (F : Type*) [Field F] :
    (1 : RatFunc F) - RatFunc.X ≠ 0 := by
  simpa using ratFunc_one_sub_X_mul_C_ne_zero (u := (1 : F)) one_ne_zero

lemma ratFunc_X_pow_ne_one {F : Type*} [Field F] {n : ℕ} (hn : n ≠ 0) :
    (RatFunc.X : RatFunc F) ^ n ≠ 1 := by
  intro h
  have h1 : (algebraMap (Polynomial F) (RatFunc F)) (Polynomial.X ^ n - 1) = 0 := by
    rw [map_sub, map_pow, RatFunc.algebraMap_X, map_one, h, sub_self]
  have h2 : (Polynomial.X : Polynomial F) ^ n - 1 = 0 :=
    (RatFunc.algebraMap_injective F) (by rw [map_zero]; exact h1)
  have h3 := congrArg (fun p => p.coeff n) h2
  simp [Polynomial.coeff_one, hn] at h3

lemma ratFunc_X_zpow_ne_one {F : Type*} [Field F] {z : ℤ} (hz : z ≠ 0) :
    (RatFunc.X : RatFunc F) ^ z ≠ 1 := by
  cases z with
  | ofNat n =>
    have hn : n ≠ 0 := fun h0 => hz (by simp [h0])
    simpa using ratFunc_X_pow_ne_one (F := F) hn
  | negSucc n =>
    intro h
    have h1 : ((RatFunc.X : RatFunc F) ^ (n + 1))⁻¹ = 1 := by
      simpa [zpow_negSucc] using h
    have h2 : (RatFunc.X : RatFunc F) ^ (n + 1) = 1 := inv_eq_one.mp h1
    exact ratFunc_X_pow_ne_one (F := F) (Nat.succ_ne_zero n) h2

lemma ratFunc_X_zpow_injective (F : Type*) [Field F] :
    Function.Injective (fun z : ℤ => (RatFunc.X : RatFunc F) ^ z) := by
  intro z1 z2 h
  dsimp only at h
  by_contra hne
  have hdiff : z1 - z2 ≠ 0 := sub_ne_zero.mpr hne
  apply ratFunc_X_zpow_ne_one (F := F) hdiff
  rw [zpow_sub₀ (ratFunc_X_ne_zero F), h, div_self (zpow_ne_zero _ (ratFunc_X_ne_zero F))]

lemma poly_eq_zero_of_nat_roots {F : Type*} [Field F] (p : Polynomial F)
    (f : ℕ → F) (hf : Function.Injective f) (m : ℕ)
    (hroot : ∀ M ≥ m, p.eval (f M) = 0) : p = 0 := by
  classical
  by_contra hp
  let S : Finset F := (Finset.range (p.natDegree + 1)).image (fun i => f (m + i))
  have hcard : S.card = p.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ (fun i j hij => by
      have := hf hij; omega), Finset.card_range]
  have hsub : S ⊆ p.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hroot (m + i) (Nat.le_add_right m i)
  have hle := Finset.card_le_card hsub
  have hle2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le p.roots
  have hle3 : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  omega

lemma qPoch_split_tail {R : Type*} [CommRing R] (x base : R) {k M : ℕ} (hk : k ≤ M) :
    qPoch x base M = qPoch x base k * ∏ j ∈ Finset.Ico k M, (1 - x * base ^ j) := by
  unfold qPoch
  rw [← Finset.prod_range_mul_prod_Ico _ hk]

/-- Cleared `k`-th term of the Gasper-Rahman identity as a polynomial in `c` over `K`. -/
noncomputable def grTermPoly (Q c b : K) (M k : ℕ) : K :=
  (1 - c * Q ^ (3 * k)) *
    qPoch c Q k * qPoch b Q k * qPoch (Q / b) Q k *
    qPoch (Q ^ (-(2 * (M : ℤ)))) (Q ^ 2) k *
    (∏ j ∈ Finset.Ico k M, (1 - Q ^ 2 * (Q ^ 2) ^ j)) *
    (∏ j ∈ Finset.Ico k M, (1 - c * Q ^ 2 / b * (Q ^ 2) ^ j)) *
    (∏ j ∈ Finset.Ico k M, (1 - c * b * Q * (Q ^ 2) ^ j)) *
    (∏ j ∈ Finset.Ico k M, (1 - c * Q ^ (2 * M + 1) * Q ^ j)) *
    (c * Q ^ (2 * M)) ^ k * Q ^ (k * (k + 1) / 2)

/-- Cleared polynomial form of `gasper_rahman_sum`: holds for ALL `c : K` with no
nonvanishing assumption on `c`! -/
theorem gasper_rahman_poly {Q b : K} {M : ℕ}
    (hQ : Q ≠ 0) (hb : b ≠ 0) (hQ2 : ∀ j < M, 1 - Q ^ (2 * (j + 1)) ≠ 0) (c : K) :
    ∑ k ∈ Finset.range (M + 1), grTermPoly Q c b M k =
      (1 - c) * qPoch (Q ^ 2) (Q ^ 2) M * qPoch (c * Q ^ (2 * M + 1)) Q M *
        qPoch (c * Q) Q (2 * M) := by
  let lhsP : Polynomial K :=
    ∑ k ∈ Finset.range (M + 1),
      (1 - Polynomial.X * Polynomial.C (Q ^ (3 * k))) *
        qPoch Polynomial.X (Polynomial.C Q) k *
        Polynomial.C (qPoch b Q k * qPoch (Q / b) Q k *
          qPoch (Q ^ (-(2 * (M : ℤ)))) (Q ^ 2) k *
          (∏ j ∈ Finset.Ico k M, (1 - Q ^ 2 * (Q ^ 2) ^ j))) *
        (∏ j ∈ Finset.Ico k M, (1 - Polynomial.X * Polynomial.C (Q ^ 2 / b * (Q ^ 2) ^ j))) *
        (∏ j ∈ Finset.Ico k M, (1 - Polynomial.X * Polynomial.C (b * Q * (Q ^ 2) ^ j))) *
        (∏ j ∈ Finset.Ico k M, (1 - Polynomial.X * Polynomial.C (Q ^ (2 * M + 1) * Q ^ j))) *
        (Polynomial.X * Polynomial.C (Q ^ (2 * M))) ^ k * Polynomial.C (Q ^ (k * (k + 1) / 2))
  let rhsP : Polynomial K :=
    (1 - Polynomial.X) * Polynomial.C (qPoch (Q ^ 2) (Q ^ 2) M) *
      qPoch (Polynomial.X * Polynomial.C (Q ^ (2 * M + 1))) (Polynomial.C Q) M *
      qPoch (Polynomial.X * Polynomial.C Q) (Polynomial.C Q) (2 * M)
  have hpoly : lhsP = rhsP := by
    apply RatFunc.algebraMap_injective K
    set Q' : RatFunc K := RatFunc.C Q
    set b' : RatFunc K := RatFunc.C b
    set c' : RatFunc K := RatFunc.X
    have hQ' : Q' ≠ 0 := by simp [Q', hQ]
    have hb' : b' ≠ 0 := by simp [b', hb]
    have hgood : GRGood Q' c' b' M := {
      hQ := hQ'
      hb := hb'
      hc1 := ratFunc_one_sub_X_ne_zero K
      hQ2 := fun j hj => by
        have h1 := hQ2 j hj
        have h2 : (1 : RatFunc K) - Q' ^ (2 * (j + 1)) = RatFunc.C (1 - Q ^ (2 * (j + 1))) := by
          simp [Q']
        rw [h2]
        exact (map_ne_zero_iff (RatFunc.C : K →+* RatFunc K) (RingHom.injective _)).mpr h1
      hcb1 := fun j _ => by
        have hne : Q ^ 2 / b * (Q ^ 2) ^ j ≠ 0 :=
          mul_ne_zero (div_ne_zero (pow_ne_zero 2 hQ) hb) (pow_ne_zero j (pow_ne_zero 2 hQ))
        have heq : (1 : RatFunc K) - c' * Q' ^ 2 / b' * (Q' ^ 2) ^ j =
            1 - RatFunc.X * RatFunc.C (Q ^ 2 / b * (Q ^ 2) ^ j) := by
          simp only [Q', b', c', map_mul, map_div₀, map_pow]; ring
        rw [heq]; exact ratFunc_one_sub_X_mul_C_ne_zero hne
      hcb2 := fun j _ => by
        have hne : b * Q * (Q ^ 2) ^ j ≠ 0 :=
          mul_ne_zero (mul_ne_zero hb hQ) (pow_ne_zero j (pow_ne_zero 2 hQ))
        have heq : (1 : RatFunc K) - c' * b' * Q' * (Q' ^ 2) ^ j =
            1 - RatFunc.X * RatFunc.C (b * Q * (Q ^ 2) ^ j) := by
          simp only [Q', b', c', map_mul, map_pow]; ring
        rw [heq]; exact ratFunc_one_sub_X_mul_C_ne_zero hne
      hcQ := fun j _ => by
        have hne : Q ^ (j + 1) ≠ 0 := pow_ne_zero _ hQ
        have heq : (1 : RatFunc K) - c' * Q' ^ (j + 1) =
            1 - RatFunc.X * RatFunc.C (Q ^ (j + 1)) := by
          simp only [Q', c', map_pow]
        rw [heq]; exact ratFunc_one_sub_X_mul_C_ne_zero hne
    }
    have hsum := gasper_rahman_sum hgood
    set D : RatFunc K :=
      (1 - c') * qPoch (Q' ^ 2) (Q' ^ 2) M * qPoch (c' * Q' ^ 2 / b') (Q' ^ 2) M *
        qPoch (c' * b' * Q') (Q' ^ 2) M * qPoch (c' * Q' ^ (2 * M + 1)) Q' M
    have hmul := congrArg (fun x => x * D) hsum
    rw [Finset.sum_mul] at hmul
    have hlhs_map : (algebraMap (Polynomial K) (RatFunc K)) lhsP =
        ∑ k ∈ Finset.range (M + 1), grTerm Q' c' b' M k * D := by
      simp only [lhsP, map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hD_split :
          D = (1 - c') *
            (qPoch (Q' ^ 2) (Q' ^ 2) k * qPoch (c' * Q' ^ 2 / b') (Q' ^ 2) k *
              qPoch (c' * b' * Q') (Q' ^ 2) k * qPoch (c' * Q' ^ (2 * M + 1)) Q' k) *
            ((∏ j ∈ Finset.Ico k M, (1 - Q' ^ 2 * (Q' ^ 2) ^ j)) *
              (∏ j ∈ Finset.Ico k M, (1 - c' * Q' ^ 2 / b' * (Q' ^ 2) ^ j)) *
              (∏ j ∈ Finset.Ico k M, (1 - c' * b' * Q' * (Q' ^ 2) ^ j)) *
              (∏ j ∈ Finset.Ico k M, (1 - c' * Q' ^ (2 * M + 1) * Q' ^ j))) := by
        dsimp only [D]
        rw [qPoch_split_tail (Q' ^ 2) (Q' ^ 2) hkM,
          qPoch_split_tail (c' * Q' ^ 2 / b') (Q' ^ 2) hkM,
          qPoch_split_tail (c' * b' * Q') (Q' ^ 2) hkM,
          qPoch_split_tail (c' * Q' ^ (2 * M + 1)) Q' hkM]
        ring
      have hden_ne :
          qPoch (Q' ^ 2) (Q' ^ 2) k * qPoch (c' * Q' ^ 2 / b') (Q' ^ 2) k *
            qPoch (c' * b' * Q') (Q' ^ 2) k * qPoch (c' * Q' ^ (2 * M + 1)) Q' k ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
        · exact qPoch_ne_zero fun j hj => by
            have := hgood.hQ2 j (by omega); convert this using 1; ring
        · exact qPoch_ne_zero fun j hj => hgood.hcb1 j (by omega)
        · exact qPoch_ne_zero fun j hj => hgood.hcb2 j (by omega)
        · exact qPoch_ne_zero fun j hj => by
            have := hgood.hcQ (2 * M + j) (by omega); convert this using 1; ring
      have hc1_ne : 1 - c' ≠ 0 := hgood.hc1
      rw [hD_split]
      unfold grTerm
      have hcancel :
          (1 - c' * Q' ^ (3 * k)) / (1 - c') *
            (qPoch c' Q' k * qPoch b' Q' k * qPoch (Q' / b') Q' k *
              qPoch (Q' ^ (-(2 * (M : ℤ)))) (Q' ^ 2) k) /
            (qPoch (Q' ^ 2) (Q' ^ 2) k * qPoch (c' * Q' ^ 2 / b') (Q' ^ 2) k *
              qPoch (c' * b' * Q') (Q' ^ 2) k * qPoch (c' * Q' ^ (2 * M + 1)) Q' k) *
            (c' * Q' ^ (2 * M)) ^ k * Q' ^ (k * (k + 1) / 2) *
            ((1 - c') *
              (qPoch (Q' ^ 2) (Q' ^ 2) k * qPoch (c' * Q' ^ 2 / b') (Q' ^ 2) k *
                qPoch (c' * b' * Q') (Q' ^ 2) k * qPoch (c' * Q' ^ (2 * M + 1)) Q' k) *
              ((∏ j ∈ Finset.Ico k M, (1 - Q' ^ 2 * (Q' ^ 2) ^ j)) *
                (∏ j ∈ Finset.Ico k M, (1 - c' * Q' ^ 2 / b' * (Q' ^ 2) ^ j)) *
                (∏ j ∈ Finset.Ico k M, (1 - c' * b' * Q' * (Q' ^ 2) ^ j)) *
                (∏ j ∈ Finset.Ico k M, (1 - c' * Q' ^ (2 * M + 1) * Q' ^ j)))) =
          (1 - c' * Q' ^ (3 * k)) *
            (qPoch c' Q' k * qPoch b' Q' k * qPoch (Q' / b') Q' k *
              qPoch (Q' ^ (-(2 * (M : ℤ)))) (Q' ^ 2) k) *
            (c' * Q' ^ (2 * M)) ^ k * Q' ^ (k * (k + 1) / 2) *
            ((∏ j ∈ Finset.Ico k M, (1 - Q' ^ 2 * (Q' ^ 2) ^ j)) *
              (∏ j ∈ Finset.Ico k M, (1 - c' * Q' ^ 2 / b' * (Q' ^ 2) ^ j)) *
              (∏ j ∈ Finset.Ico k M, (1 - c' * b' * Q' * (Q' ^ 2) ^ j)) *
              (∏ j ∈ Finset.Ico k M, (1 - c' * Q' ^ (2 * M + 1) * Q' ^ j))) := by
        set dA := 1 - c'
        set dB := qPoch (Q' ^ 2) (Q' ^ 2) k * qPoch (c' * Q' ^ 2 / b') (Q' ^ 2) k *
            qPoch (c' * b' * Q') (Q' ^ 2) k * qPoch (c' * Q' ^ (2 * M + 1)) Q' k
        set n1 := 1 - c' * Q' ^ (3 * k)
        set n2 := qPoch c' Q' k * qPoch b' Q' k * qPoch (Q' / b') Q' k *
            qPoch (Q' ^ (-(2 * (M : ℤ)))) (Q' ^ 2) k
        set n3 := (c' * Q' ^ (2 * M)) ^ k * Q' ^ (k * (k + 1) / 2)
        set tail := (∏ j ∈ Finset.Ico k M, (1 - Q' ^ 2 * (Q' ^ 2) ^ j)) *
            (∏ j ∈ Finset.Ico k M, (1 - c' * Q' ^ 2 / b' * (Q' ^ 2) ^ j)) *
            (∏ j ∈ Finset.Ico k M, (1 - c' * b' * Q' * (Q' ^ 2) ^ j)) *
            (∏ j ∈ Finset.Ico k M, (1 - c' * Q' ^ (2 * M + 1) * Q' ^ j))
        have hcalc : n1 / dA * n2 / dB * (c' * Q' ^ (2 * M)) ^ k * Q' ^ (k * (k + 1) / 2) *
            (dA * dB * tail) = n1 * n2 * (c' * Q' ^ (2 * M)) ^ k * Q' ^ (k * (k + 1) / 2) * tail := by
          field_simp [hc1_ne, hden_ne]
        exact hcalc
      rw [hcancel]
      simp only [map_mul, map_sub, map_one, map_pow, map_prod, qPoch_map,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      have hQ_map : (RatFunc.C : K →+* RatFunc K) Q = Q' := rfl
      have hb_map : (RatFunc.C : K →+* RatFunc K) b = b' := rfl
      simp only [map_div₀, map_pow, map_zpow₀, hQ_map, hb_map]
      simp only [c']
      have hprod1 : ∏ j ∈ Finset.Ico k M, (1 - RatFunc.X * (Q' ^ 2 / b' * (Q' ^ 2) ^ j)) =
          ∏ j ∈ Finset.Ico k M, (1 - RatFunc.X * Q' ^ 2 / b' * (Q' ^ 2) ^ j) :=
        Finset.prod_congr rfl fun j _ => by ring
      have hprod2 : ∏ j ∈ Finset.Ico k M, (1 - RatFunc.X * (b' * Q' * (Q' ^ 2) ^ j)) =
          ∏ j ∈ Finset.Ico k M, (1 - RatFunc.X * b' * Q' * (Q' ^ 2) ^ j) :=
        Finset.prod_congr rfl fun j _ => by ring
      have hprod3 : ∏ j ∈ Finset.Ico k M, (1 - RatFunc.X * (Q' ^ (2 * M + 1) * Q' ^ j)) =
          ∏ j ∈ Finset.Ico k M, (1 - RatFunc.X * Q' ^ (2 * M + 1) * Q' ^ j) :=
        Finset.prod_congr rfl fun j _ => by ring
      rw [hprod1, hprod2, hprod3]
      ring
    have hrhs_map : (algebraMap (Polynomial K) (RatFunc K)) rhsP = grR Q' c' b' M * D := by
      unfold grR
      dsimp only [D]
      have hden_ne : qPoch (c' * Q' ^ 2 / b') (Q' ^ 2) M * qPoch (c' * b' * Q') (Q' ^ 2) M ≠ 0 :=
        mul_ne_zero (qPoch_ne_zero hgood.hcb1) (qPoch_ne_zero hgood.hcb2)
      have hcancel :
          qPoch (c' * Q') Q' (2 * M) /
              (qPoch (c' * Q' ^ 2 / b') (Q' ^ 2) M * qPoch (c' * b' * Q') (Q' ^ 2) M) *
            ((1 - c') * qPoch (Q' ^ 2) (Q' ^ 2) M * qPoch (c' * Q' ^ 2 / b') (Q' ^ 2) M *
              qPoch (c' * b' * Q') (Q' ^ 2) M * qPoch (c' * Q' ^ (2 * M + 1)) Q' M) =
          (1 - c') * qPoch (Q' ^ 2) (Q' ^ 2) M * qPoch (c' * Q' ^ (2 * M + 1)) Q' M *
            qPoch (c' * Q') Q' (2 * M) := by
        set d1 := qPoch (c' * Q' ^ 2 / b') (Q' ^ 2) M
        set d2 := qPoch (c' * b' * Q') (Q' ^ 2) M
        set n1 := qPoch (c' * Q') Q' (2 * M)
        set n2 := (1 - c') * qPoch (Q' ^ 2) (Q' ^ 2) M
        set n3 := qPoch (c' * Q' ^ (2 * M + 1)) Q' M
        have hcalc : n1 / (d1 * d2) * (n2 * d1 * d2 * n3) = n2 * n3 * n1 := by
          have hd : d1 * d2 ≠ 0 := hden_ne
          rw [show n2 * d1 * d2 * n3 = (d1 * d2) * (n2 * n3) by ring,
            ← mul_assoc, div_mul_cancel₀ _ hd]
          ring
        exact hcalc
      rw [hcancel]
      simp only [rhsP, map_mul, map_sub, map_one, map_pow, qPoch_map,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      rfl
    rw [hlhs_map, hrhs_map, hmul]
  have hev := congrArg (Polynomial.eval c) hpoly
  simp only [lhsP, rhsP, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_prod] at hev
  have hqpe : ∀ (x base : Polynomial K) (k : ℕ),
      (qPoch x base k).eval c = qPoch (x.eval c) (base.eval c) k := by
    intro x base k
    simp [qPoch, Polynomial.eval_prod]
  simp only [hqpe, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at hev
  convert hev using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold grTermPoly
  have h1 : ∏ j ∈ Finset.Ico k M, (1 - c * (Q ^ 2 / b * (Q ^ 2) ^ j)) =
      ∏ j ∈ Finset.Ico k M, (1 - c * Q ^ 2 / b * (Q ^ 2) ^ j) :=
    Finset.prod_congr rfl fun j _ => by ring
  have h2 : ∏ j ∈ Finset.Ico k M, (1 - c * (b * Q * (Q ^ 2) ^ j)) =
      ∏ j ∈ Finset.Ico k M, (1 - c * b * Q * (Q ^ 2) ^ j) :=
    Finset.prod_congr rfl fun j _ => by ring
  have h3 : ∏ j ∈ Finset.Ico k M, (1 - c * (Q ^ (2 * M + 1) * Q ^ j)) =
      ∏ j ∈ Finset.Ico k M, (1 - c * Q ^ (2 * M + 1) * Q ^ j) :=
    Finset.prod_congr rfl fun j _ => by ring
  rw [h1, h2, h3]
  ring

end GasperRahmanWZ

/-! ## Section 3: Consequence 2 (`c = Q ^ (-m)`) and Consequence 3 (`b = Q ^ (-m)`, odd `m`) -/

section VanishingConsequences

/-- Cleared numerator of the `k`-th term at `c = Q ^ (-m)`. -/
def cNegMNum {R : Type*} [CommRing R] (Q b d : R) (m k : ℕ) : R :=
  (Q ^ m - Q ^ (3 * k)) *
    (∏ j ∈ Finset.range k, (Q ^ m - Q ^ j)) *
    qPoch b Q k *
    (∏ j ∈ Finset.range k, (b - Q ^ (j + 1))) *
    qPoch d (Q ^ 2) k *
    Q ^ (m * k + k * (k + 1) / 2)

/-- Cleared denominator of the `k`-th term at `c = Q ^ (-m)`. -/
def cNegMDen {R : Type*} [CommRing R] (Q b d : R) (m k : ℕ) : R :=
  qPoch (Q ^ 2) (Q ^ 2) k *
    (∏ j ∈ Finset.range k, (b * Q ^ m - Q ^ (2 * j + 2))) *
    (∏ j ∈ Finset.range k, (Q ^ m - b * Q ^ (2 * j + 1))) *
    (∏ j ∈ Finset.range k, (d * Q ^ m - Q ^ (j + 1)))

/-- Cleared sum over `k ≤ m` at `c = Q ^ (-m)`. -/
def cNegMSum {R : Type*} [CommRing R] (Q b d : R) (m : ℕ) : R :=
  ∑ k ∈ Finset.range (m + 1),
    cNegMNum Q b d m k * ∏ k' ∈ Finset.range (m + 1) \ {k}, cNegMDen Q b d m k'

lemma cNegMNum_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (Q b d : R) (m k : ℕ) :
    f (cNegMNum Q b d m k) = cNegMNum (f Q) (f b) (f d) m k := by
  simp [cNegMNum, map_mul, map_sub, map_pow, map_prod, qPoch_map]

lemma cNegMDen_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (Q b d : R) (m k : ℕ) :
    f (cNegMDen Q b d m k) = cNegMDen (f Q) (f b) (f d) m k := by
  simp [cNegMDen, map_mul, map_sub, map_pow, map_prod, qPoch_map]

lemma cNegMSum_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (Q b d : R) (m : ℕ) :
    f (cNegMSum Q b d m) = cNegMSum (f Q) (f b) (f d) m := by
  simp [cNegMSum, map_sum, map_mul, map_prod, cNegMNum_map, cNegMDen_map]

lemma cNegMSum_eval_at_neg2M {K : Type*} [Field K] {Q b : K} {m M : ℕ}
    (hm : 0 < m) (hM : m ≤ M)
    (hQ : Q ≠ 0) (hb : b ≠ 0)
    (hQ2 : ∀ j < M, 1 - Q ^ (2 * (j + 1)) ≠ 0)
    (hcb1 : ∀ j < M, 1 - Q ^ (-(m : ℤ)) * Q ^ 2 / b * (Q ^ 2) ^ j ≠ 0)
    (hcb2 : ∀ j < M, 1 - Q ^ (-(m : ℤ)) * b * Q * (Q ^ 2) ^ j ≠ 0)
    (hcd : ∀ j < M, 1 - Q ^ (-(m : ℤ)) * Q ^ (2 * M + 1) * Q ^ j ≠ 0) :
    cNegMSum Q b (Q ^ (-(2 * (M : ℤ)))) m = 0 := by
  set c : K := Q ^ (-(m : ℤ))
  set d : K := Q ^ (-(2 * (M : ℤ)))
  have hd : d ≠ 0 := zpow_ne_zero _ hQ
  have hpoly := gasper_rahman_poly hQ hb hQ2 c
  -- RHS vanishes because `qPoch (c * Q) Q (2 * M) = 0` at `j = m - 1 < 2 * M`.
  have hrhs0 : qPoch (c * Q) Q (2 * M) = 0 := by
    refine qPoch_eq_zero_of_exists (c * Q) Q (2 * M) (m - 1) (by omega) ?_
    have hexp : c * Q * Q ^ (m - 1) = 1 := by
      rw [show c * Q * Q ^ (m - 1) = Q ^ (-(m : ℤ)) * Q ^ (1 : ℤ) * Q ^ ((m - 1 : ℕ) : ℤ) by
            simp [c],
          ← zpow_add₀ hQ, ← zpow_add₀ hQ]
      have h0 : -(m : ℤ) + 1 + ((m - 1 : ℕ) : ℤ) = 0 := by omega
      rw [h0, zpow_zero]
    rw [hexp, sub_self]
  rw [hrhs0, mul_zero] at hpoly
  -- Truncate LHS to `k ≤ m` since `qPoch c Q k = 0` for `k > m`.
  have htrunc : ∑ k ∈ Finset.range (M + 1), grTermPoly Q c b M k =
      ∑ k ∈ Finset.range (m + 1), grTermPoly Q c b M k := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hkM hkm => ?_
    have hgt : m < k := by
      simp only [Finset.mem_range] at hkm; omega
    have hq0 : qPoch c Q k = 0 := by
      refine qPoch_eq_zero_of_exists c Q k m hgt ?_
      dsimp only [c]
      rw [← zpow_natCast Q m, ← zpow_add₀ hQ, neg_add_cancel, zpow_zero, sub_self]
    simp [grTermPoly, hq0]
  rw [htrunc] at hpoly
  -- Common M-level denominator D_M ≠ 0
  set DM : K := qPoch (Q ^ 2) (Q ^ 2) M * qPoch (c * Q ^ 2 / b) (Q ^ 2) M *
      qPoch (c * b * Q) (Q ^ 2) M * qPoch (c * Q ^ (2 * M + 1)) Q M
  have hDM : DM ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · exact qPoch_ne_zero fun j hj => by have := hQ2 j hj; convert this using 1; ring
    · exact qPoch_ne_zero hcb1
    · exact qPoch_ne_zero hcb2
    · exact qPoch_ne_zero hcd
  -- Divide `hpoly` by `DM` and relate each term to `cNegMNum / cNegMDen`
  have hsum_div : ∑ k ∈ Finset.range (m + 1), cNegMNum Q b d m k / cNegMDen Q b d m k = 0 := by
    have h1 : ∑ k ∈ Finset.range (m + 1), grTermPoly Q c b M k / DM = 0 := by
      rw [← Finset.sum_div, hpoly, zero_div]
    have hQm : Q ^ m ≠ 0 := pow_ne_zero m hQ
    have h2 : ∑ k ∈ Finset.range (m + 1), Q ^ m * (grTermPoly Q c b M k / DM) = 0 := by
      rw [← Finset.mul_sum, h1, mul_zero]
    rw [← h2]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkM : k ≤ M := le_trans hkm hM
    -- Show `Q ^ m * (grTermPoly / DM) = cNegMNum / cNegMDen`
    have hDM_split : DM =
        (qPoch (Q ^ 2) (Q ^ 2) k * qPoch (c * Q ^ 2 / b) (Q ^ 2) k *
          qPoch (c * b * Q) (Q ^ 2) k * qPoch (c * Q ^ (2 * M + 1)) Q k) *
        ((∏ j ∈ Finset.Ico k M, (1 - Q ^ 2 * (Q ^ 2) ^ j)) *
          (∏ j ∈ Finset.Ico k M, (1 - c * Q ^ 2 / b * (Q ^ 2) ^ j)) *
          (∏ j ∈ Finset.Ico k M, (1 - c * b * Q * (Q ^ 2) ^ j)) *
          (∏ j ∈ Finset.Ico k M, (1 - c * Q ^ (2 * M + 1) * Q ^ j))) := by
      dsimp only [DM]
      rw [qPoch_split_tail (Q ^ 2) (Q ^ 2) hkM,
        qPoch_split_tail (c * Q ^ 2 / b) (Q ^ 2) hkM,
        qPoch_split_tail (c * b * Q) (Q ^ 2) hkM,
        qPoch_split_tail (c * Q ^ (2 * M + 1)) Q hkM]
      ring
    have htail_ne :
        (∏ j ∈ Finset.Ico k M, (1 - Q ^ 2 * (Q ^ 2) ^ j)) *
          (∏ j ∈ Finset.Ico k M, (1 - c * Q ^ 2 / b * (Q ^ 2) ^ j)) *
          (∏ j ∈ Finset.Ico k M, (1 - c * b * Q * (Q ^ 2) ^ j)) *
          (∏ j ∈ Finset.Ico k M, (1 - c * Q ^ (2 * M + 1) * Q ^ j)) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hDM_split
      exact hDM hDM_split
    have hterm_red : grTermPoly Q c b M k / DM =
        (1 - c * Q ^ (3 * k)) * qPoch c Q k * qPoch b Q k * qPoch (Q / b) Q k * qPoch d (Q ^ 2) k *
          (c * Q ^ (2 * M)) ^ k * Q ^ (k * (k + 1) / 2) /
        (qPoch (Q ^ 2) (Q ^ 2) k * qPoch (c * Q ^ 2 / b) (Q ^ 2) k *
          qPoch (c * b * Q) (Q ^ 2) k * qPoch (c * Q ^ (2 * M + 1)) Q k) := by
      rw [hDM_split]
      unfold grTermPoly
      set num := (1 - c * Q ^ (3 * k)) * qPoch c Q k * qPoch b Q k * qPoch (Q / b) Q k *
          qPoch d (Q ^ 2) k * (c * Q ^ (2 * M)) ^ k * Q ^ (k * (k + 1) / 2)
      set den := qPoch (Q ^ 2) (Q ^ 2) k * qPoch (c * Q ^ 2 / b) (Q ^ 2) k *
          qPoch (c * b * Q) (Q ^ 2) k * qPoch (c * Q ^ (2 * M + 1)) Q k
      set tail := (∏ j ∈ Finset.Ico k M, (1 - Q ^ 2 * (Q ^ 2) ^ j)) *
          (∏ j ∈ Finset.Ico k M, (1 - c * Q ^ 2 / b * (Q ^ 2) ^ j)) *
          (∏ j ∈ Finset.Ico k M, (1 - c * b * Q * (Q ^ 2) ^ j)) *
          (∏ j ∈ Finset.Ico k M, (1 - c * Q ^ (2 * M + 1) * Q ^ j))
      have hnum_eq :
          (1 - c * Q ^ (3 * k)) * qPoch c Q k * qPoch b Q k * qPoch (Q / b) Q k *
            qPoch (Q ^ (-(2 * (M : ℤ)))) (Q ^ 2) k *
            (∏ j ∈ Finset.Ico k M, (1 - Q ^ 2 * (Q ^ 2) ^ j)) *
            (∏ j ∈ Finset.Ico k M, (1 - c * Q ^ 2 / b * (Q ^ 2) ^ j)) *
            (∏ j ∈ Finset.Ico k M, (1 - c * b * Q * (Q ^ 2) ^ j)) *
            (∏ j ∈ Finset.Ico k M, (1 - c * Q ^ (2 * M + 1) * Q ^ j)) *
            (c * Q ^ (2 * M)) ^ k * Q ^ (k * (k + 1) / 2) = num * tail := by
        dsimp only [num, tail, d]; ring
      rw [hnum_eq, mul_div_mul_right _ _ htail_ne]
    rw [hterm_red]
    -- Now rewrite each cleared product using `c = (Q^m)⁻¹`, `d = (Q^(2M))⁻¹`
    have hc_eq : c = (Q ^ m)⁻¹ := by simp [c]
    have hd_eq : d = (Q ^ (2 * M))⁻¹ := by
      simp [d, zpow_neg, zpow_mul, zpow_natCast, zpow_ofNat, pow_mul]
    have hQm_mul : Q ^ m * (1 - c * Q ^ (3 * k)) = Q ^ m - Q ^ (3 * k) := by
      rw [hc_eq, mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hQm, one_mul]
    have hpow_prod : ∀ a : K, a ^ k = ∏ _j ∈ Finset.range k, a := fun a => by simp
    have hp1 : ∏ j ∈ Finset.range k, (Q ^ m - Q ^ j) = (Q ^ m) ^ k * qPoch c Q k := by
      rw [qPoch, hpow_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hc_eq, mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hQm, one_mul]
    have hp2 : ∏ j ∈ Finset.range k, (b - Q ^ (j + 1)) = b ^ k * qPoch (Q / b) Q k := by
      rw [qPoch, hpow_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_sub, mul_one, ← mul_assoc, mul_div_cancel₀ _ hb]; ring
    have hd1 : ∏ j ∈ Finset.range k, (b * Q ^ m - Q ^ (2 * j + 2)) =
        (b * Q ^ m) ^ k * qPoch (c * Q ^ 2 / b) (Q ^ 2) k := by
      rw [qPoch, hpow_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hc_eq]; field_simp; ring
    have hd2 : ∏ j ∈ Finset.range k, (Q ^ m - b * Q ^ (2 * j + 1)) =
        (Q ^ m) ^ k * qPoch (c * b * Q) (Q ^ 2) k := by
      rw [qPoch, hpow_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hc_eq]; field_simp; ring
    have hd3 : ∏ j ∈ Finset.range k, (d * Q ^ m - Q ^ (j + 1)) =
        (d * Q ^ m) ^ k * qPoch (c * Q ^ (2 * M + 1)) Q k := by
      rw [qPoch, hpow_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hc_eq, hd_eq]
      have hQ2M : Q ^ (2 * M) ≠ 0 := pow_ne_zero _ hQ
      field_simp
      ring
    unfold cNegMNum cNegMDen
    rw [hp1, hp2, hd1, hd2, hd3, ← hQm_mul]
    have hden_k : qPoch (Q ^ 2) (Q ^ 2) k * qPoch (c * Q ^ 2 / b) (Q ^ 2) k *
        qPoch (c * b * Q) (Q ^ 2) k * qPoch (c * Q ^ (2 * M + 1)) Q k ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hDM_split; exact hDM hDM_split
    have hpow_ne : (b * Q ^ m) ^ k * (Q ^ m) ^ k * (d * Q ^ m) ^ k ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero k (mul_ne_zero hb hQm)) (pow_ne_zero k hQm))
        (pow_ne_zero k (mul_ne_zero hd hQm))
    have hpow_cancel : (c * Q ^ (2 * M)) ^ k * (b * Q ^ m) ^ k * (Q ^ m) ^ k * (d * Q ^ m) ^ k =
        (Q ^ m) ^ k * b ^ k * Q ^ (m * k) := by
      rw [hc_eq, hd_eq]
      have hQ2M : Q ^ (2 * M) ≠ 0 := pow_ne_zero _ hQ
      rw [mul_pow, mul_pow, mul_pow, inv_pow, inv_pow]
      field_simp
      rw [pow_mul]
    have hdenom_eq :
        qPoch (Q ^ 2) (Q ^ 2) k * ((b * Q ^ m) ^ k * qPoch (c * Q ^ 2 / b) (Q ^ 2) k) *
          ((Q ^ m) ^ k * qPoch (c * b * Q) (Q ^ 2) k) *
          ((d * Q ^ m) ^ k * qPoch (c * Q ^ (2 * M + 1)) Q k) =
        ((b * Q ^ m) ^ k * (Q ^ m) ^ k * (d * Q ^ m) ^ k) *
          (qPoch (Q ^ 2) (Q ^ 2) k * qPoch (c * Q ^ 2 / b) (Q ^ 2) k *
            qPoch (c * b * Q) (Q ^ 2) k * qPoch (c * Q ^ (2 * M + 1)) Q k) := by ring
    rw [hdenom_eq, pow_add]
    set Xden := qPoch (Q ^ 2) (Q ^ 2) k * qPoch (c * Q ^ 2 / b) (Q ^ 2) k *
        qPoch (c * b * Q) (Q ^ 2) k * qPoch (c * Q ^ (2 * M + 1)) Q k
    set Xpow := (b * Q ^ m) ^ k * (Q ^ m) ^ k * (d * Q ^ m) ^ k
    rw [div_eq_iff (mul_ne_zero hpow_ne hden_k)]
    have hmul_rhs :
        Q ^ m * ((1 - c * Q ^ (3 * k)) * qPoch c Q k * qPoch b Q k * qPoch (Q / b) Q k *
          qPoch d (Q ^ 2) k * (c * Q ^ (2 * M)) ^ k * Q ^ (k * (k + 1) / 2) / Xden) *
          (Xpow * Xden) =
        Q ^ m * (1 - c * Q ^ (3 * k)) * qPoch c Q k * qPoch b Q k * qPoch (Q / b) Q k *
          qPoch d (Q ^ 2) k * ((c * Q ^ (2 * M)) ^ k * Xpow) * Q ^ (k * (k + 1) / 2) := by
      have h1 : ∀ a : K, a / Xden * (Xpow * Xden) = a * Xpow := fun a => by
        rw [mul_comm Xpow Xden, ← mul_assoc, div_mul_cancel₀ _ hden_k]
      rw [mul_assoc (Q ^ m), h1]
      ring
    rw [hmul_rhs]
    have hpow_c2 : (c * Q ^ (2 * M)) ^ k * Xpow = (Q ^ m) ^ k * b ^ k * Q ^ (m * k) := by
      dsimp only [Xpow]; linear_combination hpow_cancel
    rw [hpow_c2]
    ring
  -- Multiply `hsum_div` by `∏ k' ∈ range (m + 1), cNegMDen Q b d m k'`
  have hden_all : ∀ k ∈ Finset.range (m + 1), cNegMDen Q b d m k ≠ 0 := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkM : k ≤ M := le_trans hkm hM
    unfold cNegMDen
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · exact qPoch_ne_zero fun j hj => by have := hQ2 j (by omega); convert this using 1; ring
    · refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have h1 := hcb1 j (by omega)
      intro h0; apply h1
      have hQm : Q ^ m ≠ 0 := pow_ne_zero m hQ
      rw [show c = (Q ^ m)⁻¹ by simp [c]]
      have : b * Q ^ m = Q ^ (2 * j + 2) := sub_eq_zero.mp h0
      field_simp
      linear_combination this
    · refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have h1 := hcb2 j (by omega)
      intro h0; apply h1
      have hQm : Q ^ m ≠ 0 := pow_ne_zero m hQ
      rw [show c = (Q ^ m)⁻¹ by simp [c]]
      have : Q ^ m = b * Q ^ (2 * j + 1) := sub_eq_zero.mp h0
      field_simp
      linear_combination this
    · refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have h1 := hcd j (by omega)
      intro h0; apply h1
      have hQm : Q ^ m ≠ 0 := pow_ne_zero m hQ
      have hQ2M : Q ^ (2 * M) ≠ 0 := pow_ne_zero _ hQ
      rw [show c = (Q ^ m)⁻¹ by simp [c]]
      have hd_eq : d = (Q ^ (2 * M))⁻¹ := by
        simp [d, zpow_neg, zpow_mul, zpow_natCast, zpow_ofNat, pow_mul]
      rw [hd_eq] at h0
      have h0' : Q ^ m = Q ^ (2 * M) * Q ^ (j + 1) := by
        have hmul0 := congrArg (fun x => x * Q ^ (2 * M)) h0
        simp only [sub_mul, zero_mul] at hmul0
        have : (Q ^ (2 * M))⁻¹ * Q ^ m * Q ^ (2 * M) = Q ^ m := by
          rw [mul_comm _ (Q ^ m), mul_assoc, inv_mul_cancel₀ hQ2M, mul_one]
        rw [this, mul_comm (Q ^ (j + 1))] at hmul0
        exact sub_eq_zero.mp hmul0
      field_simp
      linear_combination h0'
  have hmul := congrArg (fun x => x * ∏ k' ∈ Finset.range (m + 1), cNegMDen Q b d m k') hsum_div
  rw [zero_mul, Finset.sum_mul] at hmul
  rw [← hmul]
  unfold cNegMSum
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.mul_prod_erase (Finset.range (m + 1)) (cNegMDen Q b d m) hk,
    Finset.sdiff_singleton_eq_erase]
  have hd_ne := hden_all k hk
  rw [div_mul_eq_mul_div]
  symm
  rw [div_eq_iff hd_ne]
  ring

/-- Universal polynomial identity: `cNegMSum Q b d m = 0` in ANY commutative ring `R`
for all `m ≥ 1` and all `Q, b, d : R`. -/
theorem cNegMSum_eq_zero {R : Type*} [CommRing R] (Q b d : R) {m : ℕ} (hm : 0 < m) :
    cNegMSum Q b d m = 0 := by
  -- Step 1: prove in `Polynomial (RatFunc (RatFunc ℚ))`
  let K0 := RatFunc ℚ
  let K1 := RatFunc K0
  let Q0 : K0 := RatFunc.X
  let Q1 : K1 := RatFunc.C Q0
  let b1 : K1 := RatFunc.X
  have hQ0 : Q0 ≠ 0 := ratFunc_X_ne_zero ℚ
  have hQ1 : Q1 ≠ 0 := (map_ne_zero_iff (RatFunc.C : K0 →+* K1) (RingHom.injective _)).mpr hQ0
  have hb1 : b1 ≠ 0 := ratFunc_X_ne_zero K0
  let P1 : Polynomial K1 := cNegMSum (Polynomial.C Q1) (Polynomial.C b1) Polynomial.X m
  have hP1 : P1 = 0 := by
    refine poly_eq_zero_of_nat_roots P1 (fun M => Q1 ^ (-(2 * (M : ℤ)))) ?_ m ?_
    · intro M1 M2 h
      have h1 : RatFunc.C (Q0 ^ (-(2 * (M1 : ℤ)))) = RatFunc.C (Q0 ^ (-(2 * (M2 : ℤ)))) := by
        rw [map_zpow₀, map_zpow₀]; exact h
      have h2 : Q0 ^ (-(2 * (M1 : ℤ))) = Q0 ^ (-(2 * (M2 : ℤ))) :=
        (RatFunc.C : K0 →+* K1).injective h1
      have h3 := ratFunc_X_zpow_injective ℚ h2
      omega
    · intro M hM
      have hev : P1.eval (Q1 ^ (-(2 * (M : ℤ)))) = cNegMSum Q1 b1 (Q1 ^ (-(2 * (M : ℤ)))) m := by
        simpa [P1] using cNegMSum_map (Polynomial.evalRingHom (Q1 ^ (-(2 * (M : ℤ)))))
          (Polynomial.C Q1) (Polynomial.C b1) Polynomial.X m
      rw [hev]
      refine cNegMSum_eval_at_neg2M hm hM hQ1 hb1 ?_ ?_ ?_ ?_
      · intro j _ h0
        have h1 : Q0 ^ (2 * (j + 1)) = 1 := by
          apply (RatFunc.C : K0 →+* K1).injective
          rw [map_pow, map_one]
          exact (sub_eq_zero.mp h0).symm
        exact ratFunc_X_pow_ne_one (F := ℚ) (by omega) h1
      · intro j _ h0
        have hmul := congrArg (fun x => x * b1) h0
        rw [sub_mul, one_mul, zero_mul] at hmul
        set u0 : K0 := Q0 ^ (-(m : ℤ)) * Q0 ^ 2 * (Q0 ^ 2) ^ j
        have h1 : b1 - RatFunc.C u0 = 0 := by
          have heq : Q1 ^ (-(m : ℤ)) * Q1 ^ 2 / b1 * (Q1 ^ 2) ^ j * b1 = RatFunc.C u0 := by
            simp only [Q1, u0, map_mul, map_zpow₀, map_pow]
            rw [mul_right_comm _ ((RatFunc.C Q0 ^ 2) ^ j), div_mul_cancel₀ _ hb1]
          rwa [← heq]
        have h2 : (algebraMap (Polynomial K0) K1) (Polynomial.X - Polynomial.C u0) =
            (algebraMap (Polynomial K0) K1) 0 := by
          rw [map_sub, map_zero, RatFunc.algebraMap_X, RatFunc.algebraMap_C]; exact h1
        have h3 : (Polynomial.X : Polynomial K0) - Polynomial.C u0 = 0 :=
          (RatFunc.algebraMap_injective K0) h2
        have h4 := congrArg (fun p => p.coeff 1) h3
        simp at h4
      · intro j _
        have hne : Q0 ^ (-(m : ℤ)) * Q0 * (Q0 ^ 2) ^ j ≠ 0 :=
          mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hQ0) hQ0)
            (pow_ne_zero j (pow_ne_zero 2 hQ0))
        have heq : 1 - Q1 ^ (-(m : ℤ)) * b1 * Q1 * (Q1 ^ 2) ^ j =
            1 - b1 * RatFunc.C (Q0 ^ (-(m : ℤ)) * Q0 * (Q0 ^ 2) ^ j) := by
          simp only [Q1, b1, map_mul, map_zpow₀, map_pow]; ring
        rw [heq]; exact ratFunc_one_sub_X_mul_C_ne_zero hne
      · intro j _ h0
        have h1 : Q0 ^ (-(m : ℤ) + (2 * M + 1 : ℕ) + (j : ℕ)) = 1 := by
          apply (RatFunc.C : K0 →+* K1).injective
          rw [map_zpow₀, map_one]
          have h2 : Q1 ^ (-(m : ℤ)) * Q1 ^ (2 * M + 1) * Q1 ^ j = 1 := (sub_eq_zero.mp h0).symm
          rw [← h2]
          rw [zpow_add₀ hQ1, zpow_add₀ hQ1, zpow_natCast, zpow_natCast]
        exact ratFunc_X_zpow_ne_one (F := ℚ) (by omega) h1
  -- Step 2: pull back to `ℤ[Q][b][d]` via the injective embedding `ℤ[Q][b][d] →+* K1[d]`
  let f0 : Polynomial ℤ →+* K0 :=
    (algebraMap (Polynomial ℚ) K0).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
  have hf0 : Function.Injective f0 :=
    (RatFunc.algebraMap_injective ℚ).comp (Polynomial.map_injective _ Int.cast_injective)
  let f1 : Polynomial (Polynomial ℤ) →+* K1 :=
    (algebraMap (Polynomial K0) K1).comp (Polynomial.mapRingHom f0)
  have hf1 : Function.Injective f1 :=
    (RatFunc.algebraMap_injective K0).comp (Polynomial.map_injective _ hf0)
  let f2 : Polynomial (Polynomial (Polynomial ℤ)) →+* Polynomial K1 :=
    Polynomial.mapRingHom f1
  have hf2 : Function.Injective f2 := Polynomial.map_injective _ hf1
  let P_int : Polynomial (Polynomial (Polynomial ℤ)) :=
    cNegMSum (Polynomial.C (Polynomial.C Polynomial.X)) (Polynomial.C Polynomial.X) Polynomial.X m
  have hP_int : P_int = 0 := by
    apply hf2
    rw [map_zero]
    have hmap : f2 P_int = P1 := by
      dsimp only [P_int, P1]
      simp only [cNegMSum, cNegMNum, cNegMDen, qPoch, map_sum, map_mul, map_sub, map_one,
        map_pow, map_prod]
      have hQ_f2 : f2 (Polynomial.C (Polynomial.C Polynomial.X)) = Polynomial.C Q1 := by
        dsimp only [f2, f1, f0, Q1, Q0]
        simp only [Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_X,
          RingHom.comp_apply]
        rfl
      have hb_f2 : f2 (Polynomial.C Polynomial.X) = Polynomial.C b1 := by
        dsimp only [f2, f1, b1]
        simp only [Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_X,
          RingHom.comp_apply]
        rfl
      have hd_f2 : f2 Polynomial.X = Polynomial.X := by simp [f2]
      rw [hQ_f2, hb_f2, hd_f2]
    rw [hmap, hP1]
  -- Step 3: evaluate `P_int = 0` at `(Q, b, d)` in any `CommRing R`!
  let ev0 : Polynomial ℤ →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) Q
  let ev1 : Polynomial (Polynomial ℤ) →+* R := Polynomial.eval₂RingHom ev0 b
  let ev2 : Polynomial (Polynomial (Polynomial ℤ)) →+* R := Polynomial.eval₂RingHom ev1 d
  have hev := congrArg ev2 hP_int
  rw [map_zero] at hev
  dsimp only [P_int] at hev
  simp only [cNegMSum, cNegMNum, cNegMDen, qPoch, map_sum, map_mul, map_sub, map_one,
    map_pow, map_prod] at hev
  have hQ_ev : ev2 (Polynomial.C (Polynomial.C Polynomial.X)) = Q := by simp [ev2, ev1, ev0]
  have hb_ev : ev2 (Polynomial.C Polynomial.X) = b := by simp [ev2, ev1]
  have hd_ev : ev2 Polynomial.X = d := by simp [ev2]
  rw [hQ_ev, hb_ev, hd_ev] at hev
  exact hev

/-! ### Consequence 3: Vanishing at `b = Q ^ (-m)` (odd `m`) and `d = c` -/

/-- Cleared numerator of the `k`-th term at `b = Q ^ (-m)`, `d = c` (in `RatFunc ℚ`). -/
noncomputable def bNegMNum {K : Type*} [Field K] (Q c : K) (m k : ℕ) : K :=
  (1 - c * Q ^ (3 * k)) * qPoch c Q k * qPoch (Q ^ (-(m : ℤ))) Q k *
    qPoch (Q ^ (m + 1)) Q k * qPoch c (Q ^ 2) k * Q ^ (k * (k + 1) / 2)

/-- Cleared denominator of the `k`-th term at `b = Q ^ (-m)`, `d = c`. -/
noncomputable def bNegMDen {K : Type*} [Field K] (Q c : K) (m k : ℕ) : K :=
  qPoch (Q ^ 2) (Q ^ 2) k * qPoch (c * Q ^ (m + 2)) (Q ^ 2) k *
    qPoch (c * Q ^ (1 - (m : ℤ))) (Q ^ 2) k * qPoch Q Q k

/-- Cleared sum over `k ≤ m` at `b = Q ^ (-m)`, `d = c`. -/
noncomputable def bNegMSum {K : Type*} [Field K] (Q c : K) (m : ℕ) : K :=
  ∑ k ∈ Finset.range (m + 1),
    bNegMNum Q c m k * ∏ k' ∈ Finset.range (m + 1) \ {k}, bNegMDen Q c m k'

/-- For odd `m` (`m % 2 = 1`) and `q = RatFunc.X : RatFunc ℚ`, `Q = q ^ 2`:
`bNegMSum Q q m = 0` in `RatFunc ℚ`. -/
theorem bNegMSum_ratFunc_eq_zero {m : ℕ} (hm_odd : m % 2 = 1) :
    bNegMSum ((RatFunc.X : RatFunc ℚ) ^ 2) (RatFunc.X : RatFunc ℚ) m = 0 := by
  let q : RatFunc ℚ := RatFunc.X
  let Q : RatFunc ℚ := q ^ 2
  have hq : q ≠ 0 := ratFunc_X_ne_zero ℚ
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hQz_ne_one : ∀ z : ℤ, z ≠ 0 → Q ^ z ≠ 1 := fun z hz => by
    dsimp only [Q, q]
    rw [← zpow_natCast (RatFunc.X : RatFunc ℚ) 2, ← zpow_mul]
    exact ratFunc_X_zpow_ne_one (F := ℚ) (by omega)
  have hQ_zpow_inj : Function.Injective (fun M : ℕ => Q ^ (-(2 * (M : ℤ)))) := by
    intro M1 M2 h
    dsimp only [Q, q] at h
    rw [← zpow_natCast (RatFunc.X : RatFunc ℚ) 2, ← zpow_mul, ← zpow_mul] at h
    have := ratFunc_X_zpow_injective ℚ h
    omega
  -- Define the polynomial `P(c) = bNegMSum Q c m` in `Polynomial (RatFunc ℚ)`.
  let numP (k : ℕ) : Polynomial (RatFunc ℚ) :=
    (1 - Polynomial.X * Polynomial.C (Q ^ (3 * k))) *
      qPoch Polynomial.X (Polynomial.C Q) k *
      Polynomial.C (qPoch (Q ^ (-(m : ℤ))) Q k * qPoch (Q ^ (m + 1)) Q k) *
      qPoch Polynomial.X (Polynomial.C (Q ^ 2)) k *
      Polynomial.C (Q ^ (k * (k + 1) / 2))
  let denP (k : ℕ) : Polynomial (RatFunc ℚ) :=
    Polynomial.C (qPoch (Q ^ 2) (Q ^ 2) k) *
      qPoch (Polynomial.X * Polynomial.C (Q ^ (m + 2))) (Polynomial.C (Q ^ 2)) k *
      qPoch (Polynomial.X * Polynomial.C (Q ^ (1 - (m : ℤ)))) (Polynomial.C (Q ^ 2)) k *
      Polynomial.C (qPoch Q Q k)
  let P : Polynomial (RatFunc ℚ) :=
    ∑ k ∈ Finset.range (m + 1), numP k * ∏ k' ∈ Finset.range (m + 1) \ {k}, denP k'
  have hP_eval : ∀ c : RatFunc ℚ, P.eval c = bNegMSum Q c m := by
    intro c
    have hqpe : ∀ (x base : Polynomial (RatFunc ℚ)) (k : ℕ),
        (qPoch x base k).eval c = qPoch (x.eval c) (base.eval c) k := fun x base k => by
      simp [qPoch, Polynomial.eval_prod]
    simp only [P, bNegMSum, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · simp only [numP, bNegMNum, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, Polynomial.eval_C, hqpe]
      ring
    · refine Finset.prod_congr rfl fun k' _ => ?_
      simp only [denP, bNegMDen, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, hqpe]
  have hP : P = 0 := by
    refine poly_eq_zero_of_nat_roots P (fun M => Q ^ (-(2 * (M : ℤ)))) hQ_zpow_inj m ?_
    intro M hM
    rw [hP_eval]
    set b : RatFunc ℚ := Q ^ (-(m : ℤ))
    set c : RatFunc ℚ := Q ^ (-(2 * (M : ℤ)))
    have hb : b ≠ 0 := zpow_ne_zero _ hQ
    have hQ2 : ∀ j < M, 1 - Q ^ (2 * (j + 1)) ≠ 0 := fun j _ h0 =>
      hQz_ne_one ((2 * (j + 1) : ℕ) : ℤ) (by omega)
        (by rw [zpow_natCast]; exact (sub_eq_zero.mp h0).symm)
    have hpoly := gasper_rahman_poly hQ hb hQ2 c
    -- RHS vanishes at `j = 2 * M - 1 < 2 * M` (note `m ≥ 1` since `m % 2 = 1`, so `M ≥ 1`)
    have hrhs0 : qPoch (c * Q) Q (2 * M) = 0 := by
      refine qPoch_eq_zero_of_exists (c * Q) Q (2 * M) (2 * M - 1) (by omega) ?_
      have hexp : c * Q * Q ^ (2 * M - 1) = 1 := by
        rw [show c * Q * Q ^ (2 * M - 1) =
              Q ^ (-(2 * (M : ℤ))) * Q ^ (1 : ℤ) * Q ^ ((2 * M - 1 : ℕ) : ℤ) by simp [c],
            ← zpow_add₀ hQ, ← zpow_add₀ hQ]
        have h0 : -(2 * (M : ℤ)) + 1 + ((2 * M - 1 : ℕ) : ℤ) = 0 := by omega
        rw [h0, zpow_zero]
      rw [hexp, sub_self]
    rw [hrhs0, mul_zero] at hpoly
    -- Truncate LHS to `k ≤ m` since `qPoch b Q k = 0` for `k > m`
    have htrunc : ∑ k ∈ Finset.range (M + 1), grTermPoly Q c b M k =
        ∑ k ∈ Finset.range (m + 1), grTermPoly Q c b M k := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hkm => ?_
      have hgt : m < k := by simp only [Finset.mem_range] at hkm; omega
      have hq0 : qPoch b Q k = 0 := by
        refine qPoch_eq_zero_of_exists b Q k m hgt ?_
        dsimp only [b]
        rw [← zpow_natCast Q m, ← zpow_add₀ hQ, neg_add_cancel, zpow_zero, sub_self]
      simp [grTermPoly, hq0]
    rw [htrunc] at hpoly
    -- Simplify `Q / b`, `c * Q ^ 2 / b`, `c * b * Q`, `c * Q ^ (2 * M + 1)`, `c * Q ^ (2 * M)`
    have hQb : Q / b = Q ^ (m + 1) := by
      dsimp only [b]
      rw [div_eq_mul_inv, ← zpow_neg, neg_neg, zpow_natCast, pow_succ']
    have hcQ2b : c * Q ^ 2 / b = c * Q ^ (m + 2) := by
      dsimp only [b]
      rw [div_eq_mul_inv, ← zpow_neg, neg_neg, zpow_natCast]
      ring
    have hcbQ : c * b * Q = c * Q ^ (1 - (m : ℤ)) := by
      dsimp only [b]
      rw [mul_assoc, sub_eq_add_neg, zpow_add₀ hQ, zpow_one, mul_comm Q]
    have hcQ2M : c * Q ^ (2 * M) = 1 := by
      dsimp only [c]
      rw [← zpow_natCast Q (2 * M), ← zpow_add₀ hQ]
      have : -(2 * (M : ℤ)) + ((2 * M : ℕ) : ℤ) = 0 := by push_cast; ring
      rw [this, zpow_zero]
    have hcQ2M1 : c * Q ^ (2 * M + 1) = Q := by
      rw [pow_succ, ← mul_assoc, hcQ2M, one_mul]
    -- Show M-level denominator `DM ≠ 0` (using `m % 2 = 1`!)
    set DM : RatFunc ℚ :=
      qPoch (Q ^ 2) (Q ^ 2) M * qPoch (c * Q ^ (m + 2)) (Q ^ 2) M *
        qPoch (c * Q ^ (1 - (m : ℤ))) (Q ^ 2) M * qPoch Q Q M
    have hDM : DM ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
      · exact qPoch_ne_zero fun j hj => by have := hQ2 j hj; convert this using 1; ring
      · refine qPoch_ne_zero fun j _ h0 => ?_
        have h1 : Q ^ (-(2 * (M : ℤ)) + ((m + 2 : ℕ) : ℤ) + 2 * (j : ℤ)) = 1 := by
          have := (sub_eq_zero.mp h0).symm
          rw [← this]
          dsimp only [c]
          rw [zpow_add₀ hQ, zpow_add₀ hQ, zpow_natCast, zpow_mul, zpow_ofNat, zpow_natCast]
        exact hQz_ne_one _ (by omega) h1
      · refine qPoch_ne_zero fun j hj h0 => ?_
        have h1 : Q ^ (-(2 * (M : ℤ)) + (1 - (m : ℤ)) + 2 * (j : ℤ)) = 1 := by
          have := (sub_eq_zero.mp h0).symm
          rw [← this]
          dsimp only [c]
          rw [zpow_add₀ hQ, zpow_add₀ hQ, zpow_mul, zpow_ofNat, zpow_natCast]
        exact hQz_ne_one _ (by omega) h1
      · refine qPoch_ne_zero fun j _ h0 => ?_
        have h1 : Q ^ ((j + 1 : ℕ) : ℤ) = 1 := by
          have := (sub_eq_zero.mp h0).symm
          rw [← this, zpow_natCast]; ring
        exact hQz_ne_one _ (by omega) h1
    -- Divide `hpoly` by `DM` to get `∑ k ≤ m, bNegMNum / bNegMDen = 0`
    have hsum_div : ∑ k ∈ Finset.range (m + 1), bNegMNum Q c m k / bNegMDen Q c m k = 0 := by
      have h1 : ∑ k ∈ Finset.range (m + 1), grTermPoly Q c b M k / DM = 0 := by
        rw [← Finset.sum_div, hpoly, zero_div]
      rw [← h1]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkM : k ≤ M := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hM
      have hDM_split : DM = bNegMDen Q c m k *
          ((∏ j ∈ Finset.Ico k M, (1 - Q ^ 2 * (Q ^ 2) ^ j)) *
            (∏ j ∈ Finset.Ico k M, (1 - c * Q ^ (m + 2) * (Q ^ 2) ^ j)) *
            (∏ j ∈ Finset.Ico k M, (1 - c * Q ^ (1 - (m : ℤ)) * (Q ^ 2) ^ j)) *
            (∏ j ∈ Finset.Ico k M, (1 - Q * Q ^ j))) := by
        dsimp only [DM, bNegMDen]
        rw [qPoch_split_tail (Q ^ 2) (Q ^ 2) hkM,
          qPoch_split_tail (c * Q ^ (m + 2)) (Q ^ 2) hkM,
          qPoch_split_tail (c * Q ^ (1 - (m : ℤ))) (Q ^ 2) hkM,
          qPoch_split_tail Q Q hkM]
        ring
      have htail_ne :
          (∏ j ∈ Finset.Ico k M, (1 - Q ^ 2 * (Q ^ 2) ^ j)) *
            (∏ j ∈ Finset.Ico k M, (1 - c * Q ^ (m + 2) * (Q ^ 2) ^ j)) *
            (∏ j ∈ Finset.Ico k M, (1 - c * Q ^ (1 - (m : ℤ)) * (Q ^ 2) ^ j)) *
            (∏ j ∈ Finset.Ico k M, (1 - Q * Q ^ j)) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hDM_split; exact hDM hDM_split
      rw [hDM_split]
      unfold grTermPoly bNegMNum
      rw [hQb, hcQ2b, hcbQ, hcQ2M, hcQ2M1, one_pow, mul_one]
      have hnum_eq :
          (1 - c * Q ^ (3 * k)) * qPoch c Q k * qPoch b Q k * qPoch (Q ^ (m + 1)) Q k *
            qPoch c (Q ^ 2) k *
            (∏ j ∈ Finset.Ico k M, (1 - Q ^ 2 * (Q ^ 2) ^ j)) *
            (∏ j ∈ Finset.Ico k M, (1 - c * Q ^ (m + 2) * (Q ^ 2) ^ j)) *
            (∏ j ∈ Finset.Ico k M, (1 - c * Q ^ (1 - (m : ℤ)) * (Q ^ 2) ^ j)) *
            (∏ j ∈ Finset.Ico k M, (1 - Q * Q ^ j)) *
            Q ^ (k * (k + 1) / 2) =
          ((1 - c * Q ^ (3 * k)) * qPoch c Q k * qPoch (Q ^ (-(m : ℤ))) Q k *
            qPoch (Q ^ (m + 1)) Q k * qPoch c (Q ^ 2) k * Q ^ (k * (k + 1) / 2)) *
          ((∏ j ∈ Finset.Ico k M, (1 - Q ^ 2 * (Q ^ 2) ^ j)) *
            (∏ j ∈ Finset.Ico k M, (1 - c * Q ^ (m + 2) * (Q ^ 2) ^ j)) *
            (∏ j ∈ Finset.Ico k M, (1 - c * Q ^ (1 - (m : ℤ)) * (Q ^ 2) ^ j)) *
            (∏ j ∈ Finset.Ico k M, (1 - Q * Q ^ j))) := by
        dsimp only [b]; ring
      rw [hnum_eq, mul_div_mul_right _ _ htail_ne]
    -- Multiply by `∏ k' ≤ m, bNegMDen Q c m k'`
    have hden_all : ∀ k ∈ Finset.range (m + 1), bNegMDen Q c m k ≠ 0 := by
      intro k hk
      have hkM : k ≤ M := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hM
      intro h0
      apply hDM
      dsimp only [DM]
      rw [qPoch_split_tail (Q ^ 2) (Q ^ 2) hkM,
        qPoch_split_tail (c * Q ^ (m + 2)) (Q ^ 2) hkM,
        qPoch_split_tail (c * Q ^ (1 - (m : ℤ))) (Q ^ 2) hkM,
        qPoch_split_tail Q Q hkM]
      have hfac :
          qPoch (Q ^ 2) (Q ^ 2) k * (∏ j ∈ Finset.Ico k M, (1 - Q ^ 2 * (Q ^ 2) ^ j)) *
            (qPoch (c * Q ^ (m + 2)) (Q ^ 2) k *
              ∏ j ∈ Finset.Ico k M, (1 - c * Q ^ (m + 2) * (Q ^ 2) ^ j)) *
            (qPoch (c * Q ^ (1 - (m : ℤ))) (Q ^ 2) k *
              ∏ j ∈ Finset.Ico k M, (1 - c * Q ^ (1 - (m : ℤ)) * (Q ^ 2) ^ j)) *
            (qPoch Q Q k * ∏ j ∈ Finset.Ico k M, (1 - Q * Q ^ j)) =
          bNegMDen Q c m k *
            ((∏ j ∈ Finset.Ico k M, (1 - Q ^ 2 * (Q ^ 2) ^ j)) *
              (∏ j ∈ Finset.Ico k M, (1 - c * Q ^ (m + 2) * (Q ^ 2) ^ j)) *
              (∏ j ∈ Finset.Ico k M, (1 - c * Q ^ (1 - (m : ℤ)) * (Q ^ 2) ^ j)) *
              (∏ j ∈ Finset.Ico k M, (1 - Q * Q ^ j))) := by
        dsimp only [bNegMDen]; ring
      rw [hfac, h0, zero_mul]
    have hmul := congrArg (fun x => x * ∏ k' ∈ Finset.range (m + 1), bNegMDen Q c m k') hsum_div
    rw [zero_mul, Finset.sum_mul] at hmul
    rw [← hmul]
    unfold bNegMSum
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.mul_prod_erase (Finset.range (m + 1)) (bNegMDen Q c m) hk,
      Finset.sdiff_singleton_eq_erase]
    have hd_ne := hden_all k hk
    rw [div_mul_eq_mul_div]
    symm
    rw [div_eq_iff hd_ne]
    ring
  rw [← hP_eval q, hP, Polynomial.eval_zero]

end VanishingConsequences

/-! ## Section 4: Local definitions, Cyclotomic helpers, and Part B -/

section MainProof

/-- Local copy of `qint` matching `OMA.R_arxiv_2111_07595_R1.qint` definitionally. -/
noncomputable def myQint (m : ℕ) : ℤ[X] := ∑ i ∈ Finset.range m, (X : ℤ[X]) ^ i

/-- Local copy of `atil` matching `OMA.R_arxiv_2111_07595_R1.atil` definitionally. -/
noncomputable def myAtil (k : ℕ) : ℤ[X] :=
  ∏ j ∈ Finset.range k, (myQint (2 * j + 1)) ^ 3 * myQint (4 * j + 1)

/-- Local copy of `dtil` matching `OMA.R_arxiv_2111_07595_R1.dtil` definitionally. -/
noncomputable def myDtil (k : ℕ) : ℤ[X] :=
  ∏ j ∈ Finset.range k, myQint (2 * j + 2) * (myQint (4 * j + 4)) ^ 3

/-- Local copy of `Ntil` matching `OMA.R_arxiv_2111_07595_R1.Ntil` definitionally. -/
noncomputable def myNtil (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range n,
    myQint (6 * k + 1) * myAtil k * (X : ℤ[X]) ^ (k ^ 2 + k) *
      ∏ k' ∈ Finset.range n \ {k}, myDtil k'

lemma myQint_mul_sub_one (m : ℕ) :
    (X - 1 : ℤ[X]) * myQint m = (X : ℤ[X]) ^ m - 1 := by
  unfold myQint
  rw [mul_comm]
  exact geom_sum_mul (X : ℤ[X]) m

lemma myQint_map_mul_sub_one (m : ℕ) :
    (X - 1 : ℚ[X]) * (myQint m).map (Int.castRingHom ℚ) = (X : ℚ[X]) ^ m - 1 := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) (myQint_mul_sub_one m)
  simpa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow] using h

lemma myQint_eq_prod_cyclotomic_int {m : ℕ} (hm : 0 < m) :
    myQint m = ∏ d ∈ m.divisors.erase 1, Polynomial.cyclotomic d ℤ := by
  have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr hm.ne'
  have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm ℤ
  rw [← Finset.mul_prod_erase m.divisors (fun d => Polynomial.cyclotomic d ℤ) h1,
    Polynomial.cyclotomic_one] at hprod
  have hmul : (X - 1 : ℤ[X]) * myQint m =
      (X - 1 : ℤ[X]) * ∏ d ∈ m.divisors.erase 1, Polynomial.cyclotomic d ℤ := by
    rw [myQint_mul_sub_one, hprod]
  exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ℤ)) hmul

lemma myQint_map_eq_prod_cyclotomic_rat {m : ℕ} (hm : 0 < m) :
    (myQint m).map (Int.castRingHom ℚ) = ∏ d ∈ m.divisors.erase 1, Polynomial.cyclotomic d ℚ := by
  rw [myQint_eq_prod_cyclotomic_int hm, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun d _ => ?_
  exact Polynomial.map_cyclotomic_int d ℚ

lemma cyclotomic_dvd_myQint_rat {d m : ℕ} (hd : 1 < d) (hm : 0 < m) (hdm : d ∣ m) :
    Polynomial.cyclotomic d ℚ ∣ (myQint m).map (Int.castRingHom ℚ) := by
  rw [myQint_map_eq_prod_cyclotomic_rat hm]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hdm, hm.ne'⟩⟩)

/-- Part B: For any `n > 0` with `n % 4 = 3` and any proper divisor `d ∣ n` with `1 < d < n`,
`cyclotomic d ℚ` divides `(myNtil n).map (Int.castRingHom ℚ)` term by term! -/
lemma cyclotomic_dvd_myNtil_of_proper_dvd {n d : ℕ} (hn4 : n % 4 = 3)
    (hd1 : 1 < d) (hdn_lt : d < n) (hdn : d ∣ n) :
    Polynomial.cyclotomic d ℚ ∣ (myNtil n).map (Int.castRingHom ℚ) := by
  have hd_odd : d % 2 = 1 := by
    by_contra heven
    have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
    have h2n : 2 ∣ n := dvd_trans h2d hdn
    omega
  unfold myNtil
  rw [Polynomial.map_sum]
  refine Finset.dvd_sum fun k hk => ?_
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_prod]
  by_cases hkd : k = d
  · rw [hkd]
    -- `d` is odd and `1 < d`, so `j = (d - 1) / 2 < d` satisfies `2 * j + 1 = d`.
    have hj_lt : (d - 1) / 2 < d := by omega
    have h2j1 : 2 * ((d - 1) / 2) + 1 = d := by omega
    have hd_atil : Polynomial.cyclotomic d ℚ ∣ (myAtil d).map (Int.castRingHom ℚ) := by
      unfold myAtil
      rw [Polynomial.map_prod]
      have hfac := Finset.dvd_prod_of_mem
        (fun j => ((myQint (2 * j + 1)) ^ 3 * myQint (4 * j + 1)).map (Int.castRingHom ℚ))
        (Finset.mem_range.mpr hj_lt)
      refine dvd_trans ?_ hfac
      rw [Polynomial.map_mul, Polynomial.map_pow, h2j1]
      exact dvd_mul_of_dvd_left
        (dvd_pow (cyclotomic_dvd_myQint_rat hd1 (by omega) dvd_rfl) (by norm_num)) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_atil _) _) _
  · -- `k ≠ d` and `d < n`, so `d ∈ range n \ {k}`, and `qint (2 * d) ∣ dtil d`.
    have hd_mem : d ∈ Finset.range n \ {k} :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hdn_lt, Finset.notMem_singleton.mpr (Ne.symm hkd)⟩
    have hd_dtil : Polynomial.cyclotomic d ℚ ∣ (myDtil d).map (Int.castRingHom ℚ) := by
      unfold myDtil
      rw [Polynomial.map_prod]
      have hj_lt : d - 1 < d := by omega
      have h2j2 : 2 * (d - 1) + 2 = 2 * d := by omega
      have hfac := Finset.dvd_prod_of_mem
        (fun j => (myQint (2 * j + 2) * (myQint (4 * j + 4)) ^ 3).map (Int.castRingHom ℚ))
        (Finset.mem_range.mpr hj_lt)
      refine dvd_trans ?_ hfac
      rw [Polynomial.map_mul, h2j2]
      exact dvd_mul_of_dvd_left
        (cyclotomic_dvd_myQint_rat hd1 (by omega) (dvd_mul_left d 2)) _
    have hd_prod : Polynomial.cyclotomic d ℚ ∣
        ∏ k' ∈ Finset.range n \ {k}, (myDtil k').map (Int.castRingHom ℚ) :=
      dvd_trans hd_dtil (Finset.dvd_prod_of_mem _ hd_mem)
    exact dvd_mul_of_dvd_right hd_prod _

/-- Monic polynomial divisibility descends from `ℚ[X]` to `ℤ[X]` (Gauss's lemma / division algorithm). -/
lemma monic_dvd_int_of_map_rat {g f : ℤ[X]} (hg : g.Monic)
    (hdvd : g.map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ)) : g ∣ f := by
  have hdiv := Polynomial.modByMonic_add_div f g
  set r := f %ₘ g
  set q := f /ₘ g
  have hr_deg : r.degree < g.degree := Polynomial.degree_modByMonic_lt f hg
  have hmap : r.map (Int.castRingHom ℚ) +
      g.map (Int.castRingHom ℚ) * q.map (Int.castRingHom ℚ) =
      f.map (Int.castRingHom ℚ) := by
    have := congrArg (Polynomial.map (Int.castRingHom ℚ)) hdiv
    simpa [Polynomial.map_add, Polynomial.map_mul] using this
  have hr_dvd : g.map (Int.castRingHom ℚ) ∣ r.map (Int.castRingHom ℚ) := by
    have : r.map (Int.castRingHom ℚ) =
        f.map (Int.castRingHom ℚ) - g.map (Int.castRingHom ℚ) * q.map (Int.castRingHom ℚ) := by
      rw [← hmap]; ring
    rw [this]
    exact dvd_sub hdvd (dvd_mul_right _ _)
  have hr_zero_rat : r.map (Int.castRingHom ℚ) = 0 := by
    by_contra hne
    have hle := Polynomial.degree_le_of_dvd hr_dvd hne
    have hdeg_r : (r.map (Int.castRingHom ℚ)).degree = r.degree :=
      Polynomial.degree_map_eq_of_injective Int.cast_injective r
    have hdeg_g : (g.map (Int.castRingHom ℚ)).degree = g.degree :=
      Polynomial.degree_map_eq_of_injective Int.cast_injective g
    rw [hdeg_r, hdeg_g] at hle
    exact not_lt_of_ge hle hr_deg
  have hr_zero : r = 0 := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_zero]
    exact hr_zero_rat
  refine ⟨q, ?_⟩
  rw [← hdiv, hr_zero, zero_add]

/-- Reversed evaluation: `revEval u N f = ∑ i ∈ range (N + 1), f.coeff i * u ^ (N - i)`.
Notice `u ^ N * f.eval 1 - revEval u N f` is divisible by `u - 1`! -/
def revEval {R : Type*} [CommRing R] (u : R) (N : ℕ) (f : Polynomial R) : R :=
  ∑ i ∈ Finset.range (N + 1), f.coeff i * u ^ (N - i)

lemma sub_one_dvd_pow_sub_revEval {R : Type*} [CommRing R] (u : R) (N : ℕ) (f : Polynomial R)
    (hN : f.natDegree ≤ N) :
    (u - 1) ∣ u ^ N * f.eval 1 - revEval u N f := by
  have hev : f.eval 1 = ∑ i ∈ Finset.range (N + 1), f.coeff i := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
    simp
  rw [hev, Finset.mul_sum, revEval, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i hi => ?_
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : u ^ N = u ^ (N - i) * u ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hiN]
  have hterm : u ^ N * f.coeff i - f.coeff i * u ^ (N - i) =
      f.coeff i * u ^ (N - i) * (u ^ i - 1) := by
    rw [hpow]; ring
  rw [hterm]
  exact dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one u i) _

lemma revEval_mul_C {R : Type*} [CommRing R] (u c : R) (N : ℕ) (f : Polynomial R) :
    revEval u N (Polynomial.C c * f) = c * revEval u N f := by
  unfold revEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul]; ring

lemma revEval_map_ratFunc {R : Type*} [CommRing R] {F : Type*} [Field F]
    (φ : R →+* F) (u : R) (hu : φ u ≠ 0) (N : ℕ) (f : Polynomial R) (hN : f.natDegree ≤ N) :
    φ (revEval u N f) = (φ u) ^ N * (f.map φ).eval ((φ u)⁻¹) := by
  have hdeg : (f.map φ).natDegree < N + 1 :=
    lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_of_le hN)
  rw [revEval, map_sum, Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, map_pow, Polynomial.coeff_map]
  have hpow : (φ u) ^ N = (φ u) ^ (N - i) * (φ u) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hiN]
  rw [hpow, inv_pow]
  have hne : (φ u) ^ i ≠ 0 := pow_ne_zero i hu
  rw [mul_assoc ((φ u) ^ (N - i)), mul_left_comm ((φ u) ^ i), mul_inv_cancel₀ hne, mul_one]
  ring

/-! ## Section 5: Part A (`(cyclotomic n ℚ) ^ 4 ∣ myNtil n`) -/

/-- Numerator of the `k`-th term of the `(a, d)`-deformed sum. -/
def ATerm {R : Type*} [CommRing R] (q a d : R) (k : ℕ) : R :=
  (1 - q ^ (6 * k + 1)) * qPoch q (q ^ 2) k * qPoch (a * q) (q ^ 2) k *
    (∏ j ∈ Finset.range k, (a - q ^ (2 * j + 1))) *
    qPoch (d * q) (q ^ 4) k * q ^ (k ^ 2 + k)

/-- Denominator of the `k`-th term of the `(a, d)`-deformed sum. -/
def DTerm {R : Type*} [CommRing R] (q a d : R) (k : ℕ) : R :=
  qPoch (q ^ 4) (q ^ 4) k * qPoch (a * q ^ 4) (q ^ 4) k *
    (∏ j ∈ Finset.range k, (a - q ^ (4 * j + 4))) *
    (∏ j ∈ Finset.range k, (d - q ^ (2 * j + 2)))

/-- Cleared `(a, d)`-deformed sum over `k < n`. -/
def PSum {R : Type*} [CommRing R] (q a d : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range n, ATerm q a d k * ∏ k' ∈ Finset.range n \ {k}, DTerm q a d k'

lemma PSum_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q a d : R) (n : ℕ) :
    f (PSum q a d n) = PSum (f q) (f a) (f d) n := by
  simp [PSum, ATerm, DTerm, qPoch, map_sum, map_mul, map_sub, map_one, map_pow, map_prod]

lemma one_sub_pow_eq_one_sub_mul_qint (m : ℕ) :
    (1 - (X : ℚ[X]) ^ m) = (1 - X) * (myQint m).map (Int.castRingHom ℚ) := by
  have h := myQint_map_mul_sub_one m
  linear_combination h

lemma ATerm_at_one_one (k : ℕ) :
    ATerm (X : ℚ[X]) 1 1 k =
      (1 - X) ^ (4 * k + 1) * (myQint (6 * k + 1)).map (Int.castRingHom ℚ) *
        (myAtil k).map (Int.castRingHom ℚ) * X ^ (k ^ 2 + k) := by
  unfold ATerm myAtil
  rw [Polynomial.map_prod]
  simp only [one_mul, qPoch]
  rw [one_sub_pow_eq_one_sub_mul_qint (6 * k + 1)]
  have h1 : ∏ j ∈ Finset.range k, (1 - (X : ℚ[X]) * (X ^ 2) ^ j) =
      (1 - X) ^ k * ∏ j ∈ Finset.range k, (myQint (2 * j + 1)).map (Int.castRingHom ℚ) := by
    have hpow : (1 - (X : ℚ[X])) ^ k = ∏ _j ∈ Finset.range k, (1 - X) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← one_sub_pow_eq_one_sub_mul_qint]; ring
  have h2 : ∏ j ∈ Finset.range k, (1 - (X : ℚ[X]) ^ (2 * j + 1)) =
      (1 - X) ^ k * ∏ j ∈ Finset.range k, (myQint (2 * j + 1)).map (Int.castRingHom ℚ) := by
    have hpow : (1 - (X : ℚ[X])) ^ k = ∏ _j ∈ Finset.range k, (1 - X) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← one_sub_pow_eq_one_sub_mul_qint]
  have h3 : ∏ j ∈ Finset.range k, (1 - (X : ℚ[X]) * (X ^ 4) ^ j) =
      (1 - X) ^ k * ∏ j ∈ Finset.range k, (myQint (4 * j + 1)).map (Int.castRingHom ℚ) := by
    have hpow : (1 - (X : ℚ[X])) ^ k = ∏ _j ∈ Finset.range k, (1 - X) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← one_sub_pow_eq_one_sub_mul_qint]; ring
  rw [h1, h2, h3]
  have hprod : ∏ j ∈ Finset.range k, ((myQint (2 * j + 1)) ^ 3 * myQint (4 * j + 1)).map
      (Int.castRingHom ℚ) =
      (∏ j ∈ Finset.range k, (myQint (2 * j + 1)).map (Int.castRingHom ℚ)) ^ 3 *
      ∏ j ∈ Finset.range k, (myQint (4 * j + 1)).map (Int.castRingHom ℚ) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => by simp [Polynomial.map_mul, Polynomial.map_pow]
  rw [hprod]
  ring

lemma DTerm_at_one_one (k : ℕ) :
    DTerm (X : ℚ[X]) 1 1 k = (1 - X) ^ (4 * k) * (myDtil k).map (Int.castRingHom ℚ) := by
  unfold DTerm myDtil
  rw [Polynomial.map_prod]
  simp only [one_mul, qPoch]
  have h1 : ∏ j ∈ Finset.range k, (1 - (X : ℚ[X]) ^ 4 * (X ^ 4) ^ j) =
      (1 - X) ^ k * ∏ j ∈ Finset.range k, (myQint (4 * j + 4)).map (Int.castRingHom ℚ) := by
    have hpow : (1 - (X : ℚ[X])) ^ k = ∏ _j ∈ Finset.range k, (1 - X) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← one_sub_pow_eq_one_sub_mul_qint]; ring
  have h2 : ∏ j ∈ Finset.range k, (1 - (X : ℚ[X]) ^ (4 * j + 4)) =
      (1 - X) ^ k * ∏ j ∈ Finset.range k, (myQint (4 * j + 4)).map (Int.castRingHom ℚ) := by
    have hpow : (1 - (X : ℚ[X])) ^ k = ∏ _j ∈ Finset.range k, (1 - X) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← one_sub_pow_eq_one_sub_mul_qint]
  have h3 : ∏ j ∈ Finset.range k, (1 - (X : ℚ[X]) ^ (2 * j + 2)) =
      (1 - X) ^ k * ∏ j ∈ Finset.range k, (myQint (2 * j + 2)).map (Int.castRingHom ℚ) := by
    have hpow : (1 - (X : ℚ[X])) ^ k = ∏ _j ∈ Finset.range k, (1 - X) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← one_sub_pow_eq_one_sub_mul_qint]
  rw [h1, h2, h3]
  have hprod : ∏ j ∈ Finset.range k, (myQint (2 * j + 2) * (myQint (4 * j + 4)) ^ 3).map
      (Int.castRingHom ℚ) =
      (∏ j ∈ Finset.range k, (myQint (2 * j + 2)).map (Int.castRingHom ℚ)) *
      (∏ j ∈ Finset.range k, (myQint (4 * j + 4)).map (Int.castRingHom ℚ)) ^ 3 := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => by simp [Polynomial.map_mul, Polynomial.map_pow]
  rw [hprod]
  ring

lemma PSum_at_one_one (n : ℕ) :
    PSum (X : ℚ[X]) 1 1 n =
      (1 - X) ^ (1 + ∑ k ∈ Finset.range n, 4 * k) * (myNtil n).map (Int.castRingHom ℚ) := by
  unfold PSum myNtil
  rw [Polynomial.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [ATerm_at_one_one]
  have hDprod : ∏ k' ∈ Finset.range n \ {k}, DTerm (X : ℚ[X]) 1 1 k' =
      (1 - X) ^ (∑ k' ∈ Finset.range n \ {k}, 4 * k') *
        ∏ k' ∈ Finset.range n \ {k}, (myDtil k').map (Int.castRingHom ℚ) := by
    simp only [DTerm_at_one_one, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hDprod]
  have hsum_exp : 4 * k + 1 + ∑ k' ∈ Finset.range n \ {k}, 4 * k' =
      1 + ∑ k' ∈ Finset.range n, 4 * k' := by
    have := Finset.add_sum_erase (Finset.range n) (fun k' => 4 * k') hk
    rw [Finset.sdiff_singleton_eq_erase]
    omega
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_prod]
  have hpow : (1 - (X : ℚ[X])) ^ (4 * k + 1) * (1 - X) ^ (∑ k' ∈ Finset.range n \ {k}, 4 * k') =
      (1 - X) ^ (1 + ∑ k' ∈ Finset.range n, 4 * k') := by
    rw [← pow_add, hsum_exp]
  linear_combination
    (myQint (6 * k + 1)).map (Int.castRingHom ℚ) * (myAtil k).map (Int.castRingHom ℚ) *
      X ^ (k ^ 2 + k) * (∏ k' ∈ Finset.range n \ {k}, (myDtil k').map (Int.castRingHom ℚ)) * hpow

/-- Generic ring helper for Step A1: if `ζ ^ n = 1` with `n % 4 = 3`, then `PSum ζ a d n = 0`. -/
lemma PSum_eq_zero_of_root_of_unity {R : Type*} [CommRing R] (ζ a d : R) {n : ℕ}
    (hn4 : n % 4 = 3) (hζn : ζ ^ n = 1) : PSum ζ a d n = 0 := by
  let m : ℕ := (n - 1) / 2
  have hm_pos : 0 < m := by omega
  have h2m1 : 2 * m + 1 = n := by omega
  have hζ_Q : ζ * (ζ ^ 2) ^ m = 1 := by
    rw [← pow_mul, ← pow_succ', h2m1, hζn]
  have hQ_ζ : (ζ ^ 2) ^ m * ζ = 1 := by rw [mul_comm, hζ_Q]
  have htrunc : PSum ζ a d n =
      (∏ k' ∈ Finset.Ico (m + 1) n, DTerm ζ a d k') *
        ∑ k ∈ Finset.range (m + 1),
          ATerm ζ a d k * ∏ k' ∈ Finset.range (m + 1) \ {k}, DTerm ζ a d k' := by
    unfold PSum
    rw [Finset.mul_sum]
    have hsub : ∑ k ∈ Finset.range n, ATerm ζ a d k * ∏ k' ∈ Finset.range n \ {k}, DTerm ζ a d k' =
        ∑ k ∈ Finset.range (m + 1), ATerm ζ a d k * ∏ k' ∈ Finset.range n \ {k}, DTerm ζ a d k' := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hkm => ?_
      have hgt : m < k := by simp only [Finset.mem_range] at hkm; omega
      have hq0 : qPoch ζ (ζ ^ 2) k = 0 :=
        qPoch_eq_zero_of_exists ζ (ζ ^ 2) k m hgt (by rw [hζ_Q, sub_self])
      simp [ATerm, hq0]
    rw [hsub]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hsplit : Finset.range n \ {k} =
        (Finset.range (m + 1) \ {k}) ∪ Finset.Ico (m + 1) n := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, Finset.mem_union,
        Finset.mem_Ico]
      have hk' := Finset.mem_range.mp hk
      omega
    have hdisj : Disjoint (Finset.range (m + 1) \ {k}) (Finset.Ico (m + 1) n) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_sdiff, Finset.mem_range] at hx1
      simp only [Finset.mem_Ico] at hx2
      omega
    rw [hsplit, Finset.prod_union hdisj]
    ring
  rw [htrunc]
  set Q := ζ ^ 2
  have hQm : Q ^ m * ζ = 1 := hQ_ζ
  have hQm' : ζ * Q ^ m = 1 := hζ_Q
  have hnum_rel : ∀ k ≤ m,
      cNegMNum Q (a * ζ) (d * ζ) m k = (Q ^ m) ^ (k + 1) * ATerm ζ a d k := by
    intro k _
    unfold cNegMNum ATerm
    have hf1 : Q ^ m - Q ^ (3 * k) = Q ^ m * (1 - ζ ^ (6 * k + 1)) := by
      have h1 : Q ^ m * ζ ^ (6 * k + 1) = Q ^ (3 * k) := by
        rw [show ζ ^ (6 * k + 1) = ζ * (ζ ^ 2) ^ (3 * k) by ring, ← mul_assoc, hQm, one_mul]
      rw [mul_sub, mul_one, h1]
    have hf2 : ∏ j ∈ Finset.range k, (Q ^ m - Q ^ j) = (Q ^ m) ^ k * qPoch ζ (ζ ^ 2) k := by
      have hpow : (Q ^ m) ^ k = ∏ _j ∈ Finset.range k, Q ^ m := by simp
      rw [qPoch, hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_sub, mul_one, ← mul_assoc, hQm, one_mul]
    have hf3 : ∏ j ∈ Finset.range k, (a * ζ - Q ^ (j + 1)) =
        ζ ^ k * ∏ j ∈ Finset.range k, (a - ζ ^ (2 * j + 1)) := by
      have hpow : ζ ^ k = ∏ _j ∈ Finset.range k, ζ := by simp
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [Q]; ring
    have hf4 : Q ^ (m * k + k * (k + 1) / 2) = (Q ^ m) ^ k * ζ ^ (k ^ 2 + k) := by
      rw [pow_add, pow_mul]
      congr 1
      dsimp only [Q]
      rw [← pow_mul]
      congr 1
      have heven : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
      have hmul2 := Nat.mul_div_cancel' heven
      linarith [show k * (k + 1) = k ^ 2 + k by ring]
    have hf5 : Q ^ 2 = ζ ^ 4 := by dsimp only [Q]; ring
    rw [hf1, hf2, hf3, hf4, hf5]
    have hcancel : (Q ^ m) ^ k * ζ ^ k = 1 := by
      rw [← mul_pow, hQm, one_pow]
    have hpow_k1 : (Q ^ m) ^ (k + 1) = Q ^ m * (Q ^ m) ^ k := by ring
    rw [hpow_k1]
    linear_combination
      (Q ^ m * (1 - ζ ^ (6 * k + 1)) * qPoch ζ (ζ ^ 2) k * qPoch (a * ζ) (ζ ^ 2) k *
        (∏ j ∈ Finset.range k, (a - ζ ^ (2 * j + 1))) * qPoch (d * ζ) (ζ ^ 4) k *
        (Q ^ m) ^ k * ζ ^ (k ^ 2 + k)) * hcancel
  have hden_rel : ∀ k ≤ m,
      cNegMDen Q (a * ζ) (d * ζ) m k = (Q ^ m) ^ k * DTerm ζ a d k := by
    intro k _
    unfold cNegMDen DTerm
    have hf1 : Q ^ 2 = ζ ^ 4 := by dsimp only [Q]; ring
    have hf2 : ∏ j ∈ Finset.range k, (a * ζ * Q ^ m - Q ^ (2 * j + 2)) =
        ∏ j ∈ Finset.range k, (a - ζ ^ (4 * j + 4)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_assoc, hQm', mul_one]
      dsimp only [Q]; ring
    have hf3 : ∏ j ∈ Finset.range k, (Q ^ m - a * ζ * Q ^ (2 * j + 1)) =
        (Q ^ m) ^ k * qPoch (a * ζ ^ 4) (ζ ^ 4) k := by
      have hpow : (Q ^ m) ^ k = ∏ _j ∈ Finset.range k, Q ^ m := by simp
      rw [qPoch, hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_sub, mul_one]
      congr 1
      have h1 : Q ^ m * (a * ζ ^ 4 * (ζ ^ 4) ^ j) = a * (Q ^ m * ζ) * ζ ^ 3 * (ζ ^ 4) ^ j := by ring
      rw [h1, hQm, mul_one]
      dsimp only [Q]; ring
    have hf4 : ∏ j ∈ Finset.range k, (d * ζ * Q ^ m - Q ^ (j + 1)) =
        ∏ j ∈ Finset.range k, (d - ζ ^ (2 * j + 2)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_assoc, hQm', mul_one]
      dsimp only [Q]; ring
    rw [hf1, hf2, hf3, hf4]
    ring
  have hsum_rel :
      cNegMSum Q (a * ζ) (d * ζ) m =
        (Q ^ m) ^ (1 + ∑ k' ∈ Finset.range (m + 1), k') *
          ∑ k ∈ Finset.range (m + 1),
            ATerm ζ a d k * ∏ k' ∈ Finset.range (m + 1) \ {k}, DTerm ζ a d k' := by
    unfold cNegMSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hnum_rel k hkm]
    have hprod : ∏ k' ∈ Finset.range (m + 1) \ {k}, cNegMDen Q (a * ζ) (d * ζ) m k' =
        (Q ^ m) ^ (∑ k' ∈ Finset.range (m + 1) \ {k}, k') *
          ∏ k' ∈ Finset.range (m + 1) \ {k}, DTerm ζ a d k' := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k' hk' => ?_
      exact hden_rel k' (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sdiff.mp hk').1))
    rw [hprod]
    have hexp : k + 1 + ∑ k' ∈ Finset.range (m + 1) \ {k}, k' =
        1 + ∑ k' ∈ Finset.range (m + 1), k' := by
      have := Finset.add_sum_erase (Finset.range (m + 1)) (fun k' => k') hk
      rw [Finset.sdiff_singleton_eq_erase]
      omega
    have hpow : (Q ^ m) ^ (k + 1) * (Q ^ m) ^ (∑ k' ∈ Finset.range (m + 1) \ {k}, k') =
        (Q ^ m) ^ (1 + ∑ k' ∈ Finset.range (m + 1), k') := by
      rw [← pow_add, hexp]
    linear_combination
      (ATerm ζ a d k * ∏ k' ∈ Finset.range (m + 1) \ {k}, DTerm ζ a d k') * hpow
  have hc0 : cNegMSum Q (a * ζ) (d * ζ) m = 0 := cNegMSum_eq_zero Q (a * ζ) (d * ζ) hm_pos
  rw [hsum_rel] at hc0
  have hinner : ∑ k ∈ Finset.range (m + 1),
      ATerm ζ a d k * ∏ k' ∈ Finset.range (m + 1) \ {k}, DTerm ζ a d k' = 0 := by
    have hmul := congrArg (fun x => ζ ^ (1 + ∑ k' ∈ Finset.range (m + 1), k') * x) hc0
    rw [mul_zero, ← mul_assoc, ← mul_pow, hQm', one_pow, one_mul] at hmul
    exact hmul
  rw [hinner, mul_zero]

lemma C_dvd_of_coeff_dvd {R : Type*} [CommRing R] {c : R} {p : Polynomial R}
    (h : ∀ i, c ∣ p.coeff i) : Polynomial.C c ∣ p := by
  classical
  let q : Polynomial R := ∑ i ∈ p.support, Polynomial.monomial i (Classical.choose (h i))
  refine ⟨q, ?_⟩
  ext i
  rw [Polynomial.coeff_C_mul]
  simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hi : i ∈ p.support
  · rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      exact Classical.choose_spec (h i)
    · intro b _ hbi; simp [hbi]
    · intro hni; exact absurd hi hni
  · rw [Polynomial.notMem_support_iff.mp hi]
    rw [Finset.sum_eq_zero]
    · simp
    · intro b hb; simp [show b ≠ i from fun heq => hi (heq ▸ hb)]

lemma C_C_dvd_of_map_adjoinRoot {Φ : ℚ[X]} (P : Polynomial (Polynomial ℚ[X]))
    (h : P.map (Polynomial.mapRingHom (AdjoinRoot.mk Φ)) = 0) :
    Polynomial.C (Polynomial.C Φ) ∣ P := by
  apply C_dvd_of_coeff_dvd
  intro i
  apply C_dvd_of_coeff_dvd
  intro j
  rw [← AdjoinRoot.mk_eq_zero]
  have h1 := congrArg (fun f => (f.coeff i).coeff j) h
  simpa [Polynomial.coeff_map] using h1

/-- Step A1: In `R2 = ℚ[q][a][d]`, `C (C (cyclotomic n ℚ))` divides `PSum q2 a2 d2 n`. -/
lemma cyclotomic_dvd_PSum_R2 {n : ℕ} (hn4 : n % 4 = 3) :
    Polynomial.C (Polynomial.C (Polynomial.cyclotomic n ℚ)) ∣
      PSum (Polynomial.C (Polynomial.C (X : ℚ[X])))
        (Polynomial.C (X : Polynomial ℚ[X])) (X : Polynomial (Polynomial ℚ[X])) n := by
  let Φ : ℚ[X] := Polynomial.cyclotomic n ℚ
  apply C_C_dvd_of_map_adjoinRoot
  let mapL2 : Polynomial (Polynomial ℚ[X]) →+* Polynomial (Polynomial (AdjoinRoot Φ)) :=
    Polynomial.mapRingHom (Polynomial.mapRingHom (AdjoinRoot.mk Φ))
  change mapL2 _ = 0
  have hPmap : mapL2 (PSum (Polynomial.C (Polynomial.C (X : ℚ[X])))
      (Polynomial.C (X : Polynomial ℚ[X])) (X : Polynomial (Polynomial ℚ[X])) n) =
      PSum (Polynomial.C (Polynomial.C (AdjoinRoot.root Φ)))
        (Polynomial.C (X : Polynomial (AdjoinRoot Φ)))
        (X : Polynomial (Polynomial (AdjoinRoot Φ))) n := by
    simp only [PSum, ATerm, DTerm, qPoch, map_sum, map_mul, map_sub, map_one, map_pow, map_prod]
    have h1 : mapL2 (Polynomial.C (Polynomial.C (X : ℚ[X]))) =
        Polynomial.C (Polynomial.C (AdjoinRoot.root Φ)) := by
      simp only [mapL2, Polynomial.coe_mapRingHom, Polynomial.map_C, AdjoinRoot.mk_X]
    have h2 : mapL2 (Polynomial.C (X : Polynomial ℚ[X])) =
        Polynomial.C (X : Polynomial (AdjoinRoot Φ)) := by
      simp only [mapL2, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_X]
    have h3 : mapL2 (X : Polynomial (Polynomial ℚ[X])) =
        (X : Polynomial (Polynomial (AdjoinRoot Φ))) := by
      simp only [mapL2, Polynomial.coe_mapRingHom, Polynomial.map_X]
    rw [h1, h2, h3]
  rw [hPmap]
  apply PSum_eq_zero_of_root_of_unity _ _ _ hn4
  have hroot : (AdjoinRoot.root Φ) ^ n = 1 := by
    have hdvd : Φ ∣ (X : ℚ[X]) ^ n - 1 := Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ
    have h0 : AdjoinRoot.mk Φ ((X : ℚ[X]) ^ n - 1) = 0 := AdjoinRoot.mk_eq_zero.mpr hdvd
    simp only [map_sub, map_pow, map_one, AdjoinRoot.mk_X] at h0
    exact sub_eq_zero.mp h0
  rw [← Polynomial.C_pow, ← Polynomial.C_pow, hroot, map_one, map_one]

/-- Prime-ideal helper: for irreducible `Φ : ℚ[X]`, `Polynomial.C Φ` is prime in `ℚ[q][a]`. -/
lemma prime_C_of_irreducible {Φ : ℚ[X]} (hΦ : Irreducible Φ) :
    Prime (Polynomial.C Φ : Polynomial ℚ[X]) := by
  have : Fact (Irreducible Φ) := ⟨hΦ⟩
  have hiff : ∀ f : Polynomial ℚ[X], Polynomial.C Φ ∣ f ↔ f.map (AdjoinRoot.mk Φ) = 0 := by
    intro f
    constructor
    · rintro ⟨g, rfl⟩
      rw [Polynomial.map_mul, Polynomial.map_C, AdjoinRoot.mk_self, map_zero, zero_mul]
    · intro h0
      apply C_dvd_of_coeff_dvd
      intro i
      rw [← AdjoinRoot.mk_eq_zero]
      have := congrArg (fun p => p.coeff i) h0
      simpa [Polynomial.coeff_map] using this
  refine ⟨?_, ?_, ?_⟩
  · intro h0; exact hΦ.ne_zero (Polynomial.C_eq_zero.mp h0)
  · intro hu
    have h1 : Polynomial.C Φ ∣ (1 : Polynomial ℚ[X]) := hu.dvd
    have h2 := (hiff 1).mp h1
    simp at h2
  · intro a b hab
    rw [hiff] at hab
    rw [Polynomial.map_mul] at hab
    rcases mul_eq_zero.mp hab with ha | hb
    · exact Or.inl ((hiff a).mpr ha)
    · exact Or.inr ((hiff b).mpr hb)

lemma not_C_dvd_of_eval_zero_not_dvd {Φ : ℚ[X]} {f : Polynomial ℚ[X]}
    (h : ¬ Φ ∣ f.eval 0) : ¬ Polynomial.C Φ ∣ f := by
  rintro ⟨g, rfl⟩
  apply h
  exact ⟨g.eval 0, by simp⟩

lemma cyclotomic_not_dvd_X {n : ℕ} (hn : 1 < n) : ¬ Polynomial.cyclotomic n ℚ ∣ (X : ℚ[X]) := by
  intro hdvd
  have h1 : Polynomial.cyclotomic n ℚ ∣ (X : ℚ[X]) ^ n - 1 :=
    Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ
  have h2 : Polynomial.cyclotomic n ℚ ∣ (X : ℚ[X]) ^ n := dvd_pow hdvd (by omega)
  have h3 : Polynomial.cyclotomic n ℚ ∣ (1 : ℚ[X]) := by
    have : (1 : ℚ[X]) = X ^ n - (X ^ n - 1) := by ring
    rw [this]; exact dvd_sub h2 h1
  exact (Polynomial.cyclotomic.irreducible_rat (by omega)).not_isUnit (isUnit_of_dvd_one h3)

lemma cyclotomic_not_dvd_one_sub_X {n : ℕ} (hn : 1 < n) :
    ¬ Polynomial.cyclotomic n ℚ ∣ (1 - X : ℚ[X]) := by
  intro hdvd
  have hdvd' : Polynomial.cyclotomic n ℚ ∣ (X - 1 : ℚ[X]) := by
    have : (X - 1 : ℚ[X]) = -(1 - X) := by ring
    rw [this]; exact dvd_neg.mpr hdvd
  have hirr1 : Irreducible (X - 1 : ℚ[X]) := Polynomial.irreducible_X_sub_C 1
  have hirrPhi : Irreducible (Polynomial.cyclotomic n ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by omega)
  have hassoc : Associated (Polynomial.cyclotomic n ℚ) (X - 1 : ℚ[X]) :=
    hirrPhi.associated_of_dvd hirr1 hdvd'
  have h1 : (Polynomial.cyclotomic n ℚ).eval 1 = 0 := by
    have hX : (X - 1 : ℚ[X]) ∣ Polynomial.cyclotomic n ℚ := hassoc.symm.dvd
    exact Polynomial.dvd_iff_isRoot.mp (by simpa using hX)
  have : NeZero (n : ℚ) := ⟨by exact_mod_cast (by omega : n ≠ 0)⟩
  have hprim : IsPrimitiveRoot (1 : ℚ) n := by
    rw [← Polynomial.isRoot_cyclotomic_iff]
    exact h1
  exact hprim.ne_one (by omega) rfl

lemma prime_pow_dvd_of_dvd_mul_left {R : Type*} [CommRing R] [IsDomain R]
    {p a : R} (hp : Prime p) (hpa : ¬ p ∣ a) :
    ∀ (k : ℕ) (b : R), p ^ k ∣ a * b → p ^ k ∣ b := by
  intro k
  induction k with
  | zero => intro b _; simp
  | succ k ih =>
    intro b h
    have h1 : p ∣ a * b := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) h
    rcases hp.dvd_or_dvd h1 with ha | hb
    · exact absurd ha hpa
    · rcases hb with ⟨b', rfl⟩
      rw [pow_succ'] at h
      have hmul : p * (p ^ k) ∣ p * (a * b') := by
        convert h using 1; ring
      have hcancel : p ^ k ∣ a * b' := (mul_dvd_mul_iff_left hp.ne_zero).mp hmul
      have hih := ih b' hcancel
      rw [pow_succ']
      exact mul_dvd_mul_left p hih

/-- Step A2: In `R1 = ℚ[q][a]`, `C ((cyclotomic n ℚ) ^ 2)` divides `PSum q1 a1 1 n`. -/
lemma cyclotomic_sq_dvd_PSum_d1 {n : ℕ} (hn4 : n % 4 = 3) :
    Polynomial.C ((Polynomial.cyclotomic n ℚ) ^ 2) ∣
      PSum (Polynomial.C (X : ℚ[X])) (X : Polynomial ℚ[X]) 1 n := by
  let Φ : ℚ[X] := Polynomial.cyclotomic n ℚ
  have hn1 : 1 < n := by omega
  have hΦ_irr : Irreducible Φ := Polynomial.cyclotomic.irreducible_rat (by omega)
  have hCΦ_prime : Prime (Polynomial.C Φ : Polynomial ℚ[X]) := prime_C_of_irreducible hΦ_irr
  let q1 : Polynomial ℚ[X] := Polynomial.C (X : ℚ[X])
  let a1 : Polynomial ℚ[X] := (X : Polynomial ℚ[X])
  let q2 : Polynomial (Polynomial ℚ[X]) := Polynomial.C q1
  let a2 : Polynomial (Polynomial ℚ[X]) := Polynomial.C a1
  let d2 : Polynomial (Polynomial ℚ[X]) := (X : Polynomial (Polynomial ℚ[X]))
  set P2 : Polynomial (Polynomial ℚ[X]) := PSum q2 a2 d2 n
  -- From Step A1: `P2 = C (C Φ) * W` in `R2`.
  obtain ⟨W, hW⟩ := cyclotomic_dvd_PSum_R2 hn4
  let Dprod2 : Polynomial (Polynomial ℚ[X]) := ∏ k' ∈ Finset.range n, DTerm q2 a2 d2 k'
  let u : Polynomial ℚ[X] := q1 ^ (3 * n)
  let N : ℕ := max (max P2.natDegree W.natDegree) Dprod2.natDegree
  have hNP2 : P2.natDegree ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hNW : W.natDegree ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hND : Dprod2.natDegree ≤ N := le_max_right _ _
  -- Step A2.1: `C (Φ ^ 2) ∣ u ^ N * PSum q1 a1 1 n - revEval u N P2`
  have hu_dvd : Polynomial.C Φ ∣ u - 1 := by
    have h1 : Φ ∣ (X : ℚ[X]) ^ n - 1 := Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ
    have h2 : (X : ℚ[X]) ^ n - 1 ∣ (X : ℚ[X]) ^ (3 * n) - 1 := by
      have : (X : ℚ[X]) ^ (3 * n) - 1 = ((X : ℚ[X]) ^ n) ^ 3 - 1 := by ring
      rw [this]
      exact sub_one_dvd_pow_sub_one ((X : ℚ[X]) ^ n) 3
    rcases dvd_trans h1 h2 with ⟨c, hc⟩
    refine ⟨Polynomial.C c, ?_⟩
    dsimp only [u, q1]
    rw [← Polynomial.C_pow, ← map_one Polynomial.C, ← map_sub, hc, map_mul]
  have hdiff_dvd : Polynomial.C (Φ ^ 2) ∣ u ^ N * PSum q1 a1 1 n - revEval u N P2 := by
    have hW_sub := sub_one_dvd_pow_sub_revEval u N W hNW
    have hW_phi : Polynomial.C Φ ∣ u ^ N * W.eval 1 - revEval u N W := dvd_trans hu_dvd hW_sub
    have hP2_ev1 : P2.eval 1 = PSum q1 a1 1 n := by
      dsimp only [P2]
      simp only [PSum, ATerm, DTerm, qPoch, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_prod]
      simp [q2, a2, d2]
    have hW' : P2 = Polynomial.C (Polynomial.C Φ) * W := hW
    have hmul : u ^ N * PSum q1 a1 1 n - revEval u N P2 =
        Polynomial.C Φ * (u ^ N * W.eval 1 - revEval u N W) := by
      rw [← hP2_ev1, hW', Polynomial.eval_mul, Polynomial.eval_C, revEval_mul_C]
      ring
    rw [hmul, map_pow, sq]
    exact mul_dvd_mul_left (Polynomial.C Φ) hW_phi
  -- Step A2.2: Prove the Gasper-Rahman divisibility identity for `revEval u N P2` in `R1`
  -- by mapping injectively into `K1 = RatFunc (RatFunc ℚ)`!
  let M : ℕ := (3 * n - 1) / 4
  have h4M : 4 * M = 3 * n - 1 := by omega
  have hM_lt : M < n := by omega
  let K0 := RatFunc ℚ
  let K1 := RatFunc K0
  let φ0 : ℚ[X] →+* K0 := algebraMap ℚ[X] K0
  have hφ0 : Function.Injective φ0 := RatFunc.algebraMap_injective ℚ
  let φ1 : Polynomial ℚ[X] →+* K1 := (algebraMap (Polynomial K0) K1).comp (Polynomial.mapRingHom φ0)
  have hφ1 : Function.Injective φ1 :=
    (RatFunc.algebraMap_injective K0).comp (Polynomial.map_injective _ hφ0)
  let qK : K1 := RatFunc.C (RatFunc.X : K0)
  let aK : K1 := (RatFunc.X : K1)
  have hq0_ne : (RatFunc.X : K0) ≠ 0 := ratFunc_X_ne_zero ℚ
  have hqK_ne : qK ≠ 0 := (map_ne_zero_iff (RatFunc.C : K0 →+* K1) (RingHom.injective _)).mpr hq0_ne
  have haK_ne : aK ≠ 0 := ratFunc_X_ne_zero K0
  have hφ1_q1 : φ1 q1 = qK := by
    dsimp only [φ1, φ0, q1, qK]
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
    rfl
  have hφ1_a1 : φ1 a1 = aK := by
    dsimp only [φ1, a1, aK]
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X]
    rfl
  have hφ1_u : φ1 u = qK ^ (3 * n) := by simp [u, hφ1_q1]
  have hφ1_u_ne : φ1 u ≠ 0 := by rw [hφ1_u]; exact pow_ne_zero _ hqK_ne
  have hrev_id :
      qPoch (a1 * q1 ^ 4) (q1 ^ 4) M * (∏ j ∈ Finset.range M, (a1 - q1 ^ (4 * j + 4))) *
        revEval u N P2 =
      a1 ^ M * (1 - q1) * Polynomial.C (qPoch ((X : ℚ[X]) ^ 3) ((X : ℚ[X]) ^ 2) (2 * M)) *
        revEval u N Dprod2 := by
    apply hφ1
    simp only [map_mul, map_sub, map_one, map_pow, map_prod, qPoch_map, hφ1_q1, hφ1_a1]
    rw [revEval_map_ratFunc φ1 u hφ1_u_ne N P2 hNP2,
      revEval_map_ratFunc φ1 u hφ1_u_ne N Dprod2 hND]
    have hq1_eq : φ1 (Polynomial.C (X : ℚ[X])) = qK := hφ1_q1
    rw [hq1_eq, hφ1_u]
    set dK : K1 := (qK ^ (3 * n))⁻¹
    have hP2_map : (P2.map φ1).eval dK = PSum qK aK dK n := by
      dsimp only [P2]
      simp only [PSum, ATerm, DTerm, qPoch, Polynomial.map_sum, Polynomial.map_mul,
        Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_prod,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_prod]
      simp [q2, a2, d2, hφ1_q1, hφ1_a1]
    have hD_map : (Dprod2.map φ1).eval dK = ∏ k' ∈ Finset.range n, DTerm qK aK dK k' := by
      dsimp only [Dprod2]
      simp only [Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun k' _ => ?_
      simp only [DTerm, qPoch, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_prod]
      simp [q2, a2, d2, hφ1_q1, hφ1_a1]
    rw [hP2_map, hD_map]
    -- Apply `gasper_rahman_sum` in `K1` with `Q = qK ^ 2`, `c = qK`, `b = aK * qK`, `M`!
    set QK : K1 := qK ^ 2
    set bK : K1 := aK * qK
    have hQK_ne : QK ≠ 0 := pow_ne_zero 2 hqK_ne
    have hbK_ne : bK ≠ 0 := mul_ne_zero haK_ne hqK_ne
    have hqK_pow_ne_one : ∀ r : ℕ, 0 < r → qK ^ r ≠ 1 := fun r hr h0 => by
      have h1 : (RatFunc.X : K0) ^ r = 1 := by
        apply (RatFunc.C : K0 →+* K1).injective
        rw [map_pow, map_one]; exact h0
      exact ratFunc_X_pow_ne_one (F := ℚ) (by omega) h1
    have haK_mul_ne : ∀ (r : ℕ), 1 - aK * qK ^ r ≠ 0 := fun r => by
      have hne : (RatFunc.X : K0) ^ r ≠ 0 := pow_ne_zero r hq0_ne
      have heq : 1 - aK * qK ^ r = 1 - aK * RatFunc.C ((RatFunc.X : K0) ^ r) := by
        simp [qK]
      rw [heq]; exact ratFunc_one_sub_X_mul_C_ne_zero hne
    have haK_sub_ne : ∀ (r : ℕ), aK - qK ^ r ≠ 0 := fun r h0 => by
      set ur : K0 := (RatFunc.X : K0) ^ r
      have h1 : (algebraMap (Polynomial K0) K1) (Polynomial.X - Polynomial.C ur) =
          (algebraMap (Polynomial K0) K1) 0 := by
        rw [map_sub, map_zero, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
        simpa [qK, aK, ur] using h0
      have h2 := (RatFunc.algebraMap_injective K0) h1
      have h3 := congrArg (fun p => p.coeff 1) h2
      simp at h3
    have hgood : GRGood QK qK bK M := {
      hQ := hQK_ne
      hb := hbK_ne
      hc1 := fun h0 => hqK_pow_ne_one 1 (by omega) (by simpa using (sub_eq_zero.mp h0).symm)
      hQ2 := fun j _ h0 =>
        hqK_pow_ne_one (4 * (j + 1)) (by omega) (by
          have : QK ^ (2 * (j + 1)) = qK ^ (4 * (j + 1)) := by dsimp only [QK]; ring
          rw [← this]; exact (sub_eq_zero.mp h0).symm)
      hcb1 := fun j _ h0 => by
        apply haK_sub_ne (4 * j + 4)
        have hmul := congrArg (fun x => x * aK) h0
        rw [sub_mul, one_mul, zero_mul] at hmul
        have h1 : qK * QK ^ 2 / bK * (QK ^ 2) ^ j * aK = qK ^ (4 * j + 4) := by
          dsimp only [QK, bK]
          have hne : aK * qK ≠ 0 := mul_ne_zero haK_ne hqK_ne
          rw [show qK * (qK ^ 2) ^ 2 / (aK * qK) * ((qK ^ 2) ^ 2) ^ j * aK =
                qK ^ (4 * j + 4) * (aK * qK) / (aK * qK) by ring,
              mul_div_cancel_right₀ _ hne]
        rwa [← h1]
      hcb2 := fun j _ => by
        have heq : 1 - qK * bK * QK * (QK ^ 2) ^ j = 1 - aK * qK ^ (4 * j + 4) := by
          dsimp only [QK, bK]; ring
        rw [heq]; exact haK_mul_ne (4 * j + 4)
      hcQ := fun j _ h0 =>
        hqK_pow_ne_one (2 * j + 3) (by omega) (by
          have : qK * QK ^ (j + 1) = qK ^ (2 * j + 3) := by dsimp only [QK]; ring
          rw [← this]; exact (sub_eq_zero.mp h0).symm)
    }
    have hgr := gasper_rahman_sum hgood
    -- Show `DTerm qK aK dK k' ≠ 0` for all `k' < n`
    have hDT_ne : ∀ k' ∈ Finset.range n, DTerm qK aK dK k' ≠ 0 := by
      intro k' _
      unfold DTerm
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
      · exact qPoch_ne_zero fun j _ h0 =>
          hqK_pow_ne_one (4 * j + 4) (by omega) (by
            have : qK ^ 4 * (qK ^ 4) ^ j = qK ^ (4 * j + 4) := by ring
            rw [← this]; exact (sub_eq_zero.mp h0).symm)
      · exact qPoch_ne_zero fun j _ => by
          have : 1 - aK * qK ^ 4 * (qK ^ 4) ^ j = 1 - aK * qK ^ (4 * j + 4) := by ring
          rw [this]; exact haK_mul_ne (4 * j + 4)
      · exact Finset.prod_ne_zero_iff.mpr fun j _ => haK_sub_ne (4 * j + 4)
      · exact Finset.prod_ne_zero_iff.mpr fun j _ h0 => by
          have h1 : qK ^ (3 * n + 2 * j + 2) = 1 := by
            have hmul := congrArg (fun x => x * qK ^ (3 * n)) h0
            rw [sub_mul, zero_mul] at hmul
            have hinv : dK * qK ^ (3 * n) = 1 := inv_mul_cancel₀ (pow_ne_zero _ hqK_ne)
            rw [hinv] at hmul
            have h2 : qK ^ (2 * j + 2) * qK ^ (3 * n) = qK ^ (3 * n + 2 * j + 2) := by ring
            rw [h2] at hmul
            exact (sub_eq_zero.mp hmul).symm
          exact hqK_pow_ne_one (3 * n + 2 * j + 2) (by omega) h1
    -- Relate `PSum qK aK dK n / ∏ DTerm` to `(1 - qK) * ∑_{k ≤ M} grTerm QK qK bK M k`
    have hPSum_div : PSum qK aK dK n =
        (∏ k' ∈ Finset.range n, DTerm qK aK dK k') *
          ((1 - qK) * ∑ k ∈ Finset.range (M + 1), grTerm QK qK bK M k) := by
      have hDall_ne : ∏ k' ∈ Finset.range n, DTerm qK aK dK k' ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr hDT_ne
      -- First rewrite `PSum = (∏ DTerm) * ∑_{k < n} ATerm / DTerm`
      have h1 : PSum qK aK dK n =
          (∏ k' ∈ Finset.range n, DTerm qK aK dK k') *
            ∑ k ∈ Finset.range n, ATerm qK aK dK k / DTerm qK aK dK k := by
        unfold PSum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← Finset.mul_prod_erase (Finset.range n) (DTerm qK aK dK) hk,
          Finset.sdiff_singleton_eq_erase]
        have hdk := hDT_ne k hk
        rw [mul_comm (DTerm qK aK dK k), mul_assoc, mul_div_assoc',
          mul_comm (DTerm qK aK dK k), mul_div_cancel_right₀ _ hdk]
        ring
      rw [h1]
      congr 1
      -- Truncate `k < n` to `k ≤ M` since `qPoch (dK * qK) (qK ^ 4) k = 0` for `k > M`
      have hdq_eq : dK * qK = QK ^ (-(2 * (M : ℤ))) := by
        dsimp only [dK, QK]
        rw [zpow_neg, zpow_mul, zpow_natCast, zpow_ofNat, ← pow_mul, ← pow_mul]
        have h1 : 2 * (2 * M) = 3 * n - 1 := by omega
        rw [h1]
        have h2 : qK ^ (3 * n) = qK ^ (3 * n - 1) * qK := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [h2, mul_inv, mul_assoc, inv_mul_cancel₀ hqK_ne, mul_one]
      have htrunc : ∑ k ∈ Finset.range n, ATerm qK aK dK k / DTerm qK aK dK k =
          ∑ k ∈ Finset.range (M + 1), ATerm qK aK dK k / DTerm qK aK dK k := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hkM => ?_
        have hgt : M < k := by simp only [Finset.mem_range] at hkM; omega
        have hq0 : qPoch (dK * qK) (qK ^ 4) k = 0 := by
          refine qPoch_eq_zero_of_exists (dK * qK) (qK ^ 4) k M hgt ?_
          rw [hdq_eq]
          have h4 : (qK ^ 4) ^ M = QK ^ (2 * M) := by dsimp only [QK]; ring
          rw [h4, ← zpow_natCast QK (2 * M), ← zpow_add₀ hQK_ne]
          have h0 : -(2 * (M : ℤ)) + ((2 * M : ℕ) : ℤ) = 0 := by push_cast; ring
          rw [h0, zpow_zero, sub_self]
        simp [ATerm, hq0]
      rw [htrunc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      -- Show `ATerm qK aK dK k / DTerm qK aK dK k = (1 - qK) * grTerm QK qK bK M k`
      have hkm : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      unfold ATerm DTerm grTerm
      rw [hdq_eq]
      have hpow_prod : ∀ x : K1, x ^ k = ∏ _j ∈ Finset.range k, x := fun x => by simp
      have hp_a1 : ∏ j ∈ Finset.range k, (aK - qK ^ (2 * j + 1)) =
          aK ^ k * qPoch (QK / bK) QK k := by
        rw [qPoch, hpow_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [QK, bK]
        rw [mul_sub, mul_one]
        congr 1
        have hne : aK * qK ≠ 0 := mul_ne_zero haK_ne hqK_ne
        rw [show aK * (qK ^ 2 / (aK * qK) * (qK ^ 2) ^ j) =
              qK ^ (2 * j + 1) * (aK * qK) / (aK * qK) by ring,
            mul_div_cancel_right₀ _ hne]
      have hp_a2 : ∏ j ∈ Finset.range k, (aK - qK ^ (4 * j + 4)) =
          aK ^ k * qPoch (qK * QK ^ 2 / bK) (QK ^ 2) k := by
        rw [qPoch, hpow_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [QK, bK]
        rw [mul_sub, mul_one]
        congr 1
        have hne : aK * qK ≠ 0 := mul_ne_zero haK_ne hqK_ne
        rw [show aK * (qK * (qK ^ 2) ^ 2 / (aK * qK) * ((qK ^ 2) ^ 2) ^ j) =
              qK ^ (4 * j + 4) * (aK * qK) / (aK * qK) by ring,
            mul_div_cancel_right₀ _ hne]
      have hp_d : ∏ j ∈ Finset.range k, (dK - qK ^ (2 * j + 2)) =
          dK ^ k * qPoch (qK * QK ^ (2 * M + 1)) QK k := by
        rw [qPoch, hpow_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [dK, QK]
        have h3n : qK ^ (3 * n) ≠ 0 := pow_ne_zero _ hqK_ne
        have hexp : 1 + 2 * (2 * M + 1) + 2 * j = 3 * n + (2 * j + 2) := by omega
        rw [mul_sub, mul_one]
        congr 1
        have hmul : qK * (qK ^ 2) ^ (2 * M + 1) * (qK ^ 2) ^ j =
            qK ^ (3 * n) * qK ^ (2 * j + 2) := by
          calc qK * (qK ^ 2) ^ (2 * M + 1) * (qK ^ 2) ^ j
              = qK ^ (1 + 2 * (2 * M + 1) + 2 * j) := by ring
            _ = qK ^ (3 * n + (2 * j + 2)) := by rw [hexp]
            _ = qK ^ (3 * n) * qK ^ (2 * j + 2) := by rw [pow_add]
        rw [hmul, ← mul_assoc, inv_mul_cancel₀ h3n, one_mul]
      have hq4 : qK ^ 4 = QK ^ 2 := by dsimp only [QK]; ring
      have h6k : qK ^ (6 * k + 1) = qK * QK ^ (3 * k) := by dsimp only [QK]; ring
      have ha4 : aK * qK ^ 4 = qK * bK * QK := by dsimp only [QK, bK]; ring
      have hk2 : qK ^ (k ^ 2 + k) = QK ^ (k * (k + 1) / 2) := by
        dsimp only [QK]; rw [← pow_mul]; congr 1
        have heven : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
        have hmul2 := Nat.mul_div_cancel' heven
        linarith [show k * (k + 1) = k ^ 2 + k by ring]
      have hd_cancel : dK ^ k * (qK * QK ^ (2 * M)) ^ k = 1 := by
        rw [← mul_pow]
        have : dK * (qK * QK ^ (2 * M)) = 1 := by
          dsimp only [dK, QK]
          have h1 : qK * (qK ^ 2) ^ (2 * M) = qK ^ (3 * n) := by
            have : 1 + 2 * (2 * M) = 3 * n := by omega
            calc qK * (qK ^ 2) ^ (2 * M) = qK ^ (1 + 2 * (2 * M)) := by ring
            _ = qK ^ (3 * n) := by rw [this]
          rw [h1, inv_mul_cancel₀ (pow_ne_zero _ hqK_ne)]
        rw [this, one_pow]
      rw [hp_a1, hp_a2, hp_d, ha4, hq4, h6k, hk2]
      have hden_ne : qPoch (QK ^ 2) (QK ^ 2) k * qPoch (qK * QK ^ 2 / bK) (QK ^ 2) k *
          qPoch (qK * bK * QK) (QK ^ 2) k * qPoch (qK * QK ^ (2 * M + 1)) QK k ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
        · exact qPoch_ne_zero fun j hj => by have := hgood.hQ2 j (by omega); convert this using 1; ring
        · exact qPoch_ne_zero fun j hj => hgood.hcb1 j (by omega)
        · exact qPoch_ne_zero fun j hj => hgood.hcb2 j (by omega)
        · exact qPoch_ne_zero fun j hj => by have := hgood.hcQ (2 * M + j) (by omega); convert this using 1; ring
      have hc1_ne : 1 - qK ≠ 0 := hgood.hc1
      have hak_ne : aK ^ k ≠ 0 := pow_ne_zero k haK_ne
      have hdk_ne : dK ^ k ≠ 0 := pow_ne_zero k (inv_ne_zero (pow_ne_zero _ hqK_ne))
      set num1 := (1 - qK * QK ^ (3 * k)) * qPoch qK QK k * qPoch bK QK k *
          qPoch (QK / bK) QK k * qPoch (QK ^ (-(2 * (M : ℤ)))) (QK ^ 2) k
      set den1 := qPoch (QK ^ 2) (QK ^ 2) k * qPoch (qK * QK ^ 2 / bK) (QK ^ 2) k *
          qPoch (qK * bK * QK) (QK ^ 2) k * qPoch (qK * QK ^ (2 * M + 1)) QK k
      have hLHS_eq :
          (1 - qK * QK ^ (3 * k)) * qPoch qK QK k * qPoch bK QK k *
            (aK ^ k * qPoch (QK / bK) QK k) * qPoch (QK ^ (-(2 * (M : ℤ)))) (QK ^ 2) k *
            QK ^ (k * (k + 1) / 2) /
          (qPoch (QK ^ 2) (QK ^ 2) k * qPoch (qK * bK * QK) (QK ^ 2) k *
            (aK ^ k * qPoch (qK * QK ^ 2 / bK) (QK ^ 2) k) *
            (dK ^ k * qPoch (qK * QK ^ (2 * M + 1)) QK k)) =
          (num1 * aK ^ k * QK ^ (k * (k + 1) / 2)) / (den1 * aK ^ k * dK ^ k) := by
        dsimp only [num1, den1]; ring
      have hRHS_eq :
          (1 - qK) * ((1 - qK * QK ^ (3 * k)) / (1 - qK) *
            (qPoch qK QK k * qPoch bK QK k * qPoch (QK / bK) QK k *
              qPoch (QK ^ (-(2 * (M : ℤ)))) (QK ^ 2) k) /
            den1 * (qK * QK ^ (2 * M)) ^ k * QK ^ (k * (k + 1) / 2)) =
          num1 / den1 * (qK * QK ^ (2 * M)) ^ k * QK ^ (k * (k + 1) / 2) := by
        dsimp only [num1]
        rw [show (1 - qK) * ((1 - qK * QK ^ (3 * k)) / (1 - qK) *
              (qPoch qK QK k * qPoch bK QK k * qPoch (QK / bK) QK k *
                qPoch (QK ^ (-(2 * (M : ℤ)))) (QK ^ 2) k) /
              den1 * (qK * QK ^ (2 * M)) ^ k * QK ^ (k * (k + 1) / 2)) =
            ((1 - qK) / (1 - qK)) * ((1 - qK * QK ^ (3 * k)) * qPoch qK QK k * qPoch bK QK k *
              qPoch (QK / bK) QK k * qPoch (QK ^ (-(2 * (M : ℤ)))) (QK ^ 2) k / den1 *
              (qK * QK ^ (2 * M)) ^ k * QK ^ (k * (k + 1) / 2)) by ring,
          div_self hc1_ne, one_mul]
      rw [hLHS_eq, hRHS_eq]
      rw [div_eq_iff (mul_ne_zero (mul_ne_zero hden_ne hak_ne) hdk_ne)]
      have hcalc : num1 / den1 * (qK * QK ^ (2 * M)) ^ k * QK ^ (k * (k + 1) / 2) *
          (den1 * aK ^ k * dK ^ k) =
          num1 * aK ^ k * QK ^ (k * (k + 1) / 2) * (dK ^ k * (qK * QK ^ (2 * M)) ^ k) := by
        rw [show num1 / den1 * (qK * QK ^ (2 * M)) ^ k * QK ^ (k * (k + 1) / 2) *
              (den1 * aK ^ k * dK ^ k) =
            (den1 / den1) * (num1 * aK ^ k * QK ^ (k * (k + 1) / 2) *
              (dK ^ k * (qK * QK ^ (2 * M)) ^ k)) by ring,
          div_self hden_ne, one_mul]
      rw [hcalc, hd_cancel, mul_one]
    rw [hPSum_div, hgr]
    unfold grR
    have hq3 : qK * QK = qK ^ 3 := by dsimp only [QK]; ring
    have ha4 : qK * bK * QK = aK * qK ^ 4 := by dsimp only [QK, bK]; ring
    have hq4 : QK ^ 2 = qK ^ 4 := by dsimp only [QK]; ring
    have hp_aM : ∏ j ∈ Finset.range M, (aK - qK ^ (4 * j + 4)) =
        aK ^ M * qPoch (qK * QK ^ 2 / bK) (QK ^ 2) M := by
      have hpow_prod : aK ^ M = ∏ _j ∈ Finset.range M, aK := by simp
      rw [qPoch, hpow_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [QK, bK]
      rw [mul_sub, mul_one]
      congr 1
      have hne : aK * qK ≠ 0 := mul_ne_zero haK_ne hqK_ne
      rw [show aK * (qK * (qK ^ 2) ^ 2 / (aK * qK) * ((qK ^ 2) ^ 2) ^ j) =
            qK ^ (4 * j + 4) * (aK * qK) / (aK * qK) by ring,
          mul_div_cancel_right₀ _ hne]
    rw [hq3, ha4, hp_aM, hq4]
    have hcb1M : qPoch (qK * qK ^ 4 / bK) (qK ^ 4) M ≠ 0 := by
      rw [← hq4]; exact qPoch_ne_zero hgood.hcb1
    have hcb2M : qPoch (aK * qK ^ 4) (qK ^ 4) M ≠ 0 := by
      rw [← ha4, ← hq4]; exact qPoch_ne_zero hgood.hcb2
    set p1 := qPoch (aK * qK ^ 4) (qK ^ 4) M
    set p2 := qPoch (qK * qK ^ 4 / bK) (qK ^ 4) M
    have h12 : p1 * p2 ≠ 0 := mul_ne_zero hcb2M hcb1M
    have hcalc : p1 * (aK ^ M * p2) * ((qK ^ (3 * n)) ^ N *
        ((∏ k' ∈ Finset.range n, DTerm qK aK dK k') *
          ((1 - qK) * (qPoch (qK ^ 3) QK (2 * M) / (p2 * p1))))) =
        aK ^ M * (1 - qK) * qPoch (qK ^ 3) QK (2 * M) *
          ((qK ^ (3 * n)) ^ N * ∏ k' ∈ Finset.range n, DTerm qK aK dK k') := by
      rw [show p1 * (aK ^ M * p2) * ((qK ^ (3 * n)) ^ N *
            ((∏ k' ∈ Finset.range n, DTerm qK aK dK k') *
              ((1 - qK) * (qPoch (qK ^ 3) QK (2 * M) / (p2 * p1))))) =
            (p1 * p2) / (p1 * p2) * (aK ^ M * (1 - qK) * qPoch (qK ^ 3) QK (2 * M) *
              ((qK ^ (3 * n)) ^ N * ∏ k' ∈ Finset.range n, DTerm qK aK dK k')) by ring,
          div_self h12, one_mul]
    exact hcalc
  -- Step A2.3: Show `Φ ^ 2 ∣ qPoch (X ^ 3) (X ^ 2) (2 * M)` in `ℚ[X]`
  have hPhi2_qPoch : Φ ^ 2 ∣ qPoch ((X : ℚ[X]) ^ 3) ((X : ℚ[X]) ^ 2) (2 * M) := by
    let j1 : ℕ := (n - 3) / 2
    let j2 : ℕ := (3 * n - 3) / 2
    have hj1_lt : j1 < 2 * M := by omega
    have hj2_lt : j2 < 2 * M := by omega
    have hj_ne : j1 ≠ j2 := by omega
    have hsub : ({j1, j2} : Finset ℕ) ⊆ Finset.range (2 * M) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by assumption)
    have hprod_dvd : (∏ j ∈ ({j1, j2} : Finset ℕ), (1 - (X : ℚ[X]) ^ 3 * ((X : ℚ[X]) ^ 2) ^ j)) ∣
        qPoch ((X : ℚ[X]) ^ 3) ((X : ℚ[X]) ^ 2) (2 * M) :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    rw [Finset.prod_pair hj_ne] at hprod_dvd
    have hf1 : (1 - (X : ℚ[X]) ^ 3 * ((X : ℚ[X]) ^ 2) ^ j1) = 1 - X ^ n := by
      have : 3 + 2 * j1 = n := by omega
      calc (1 - (X : ℚ[X]) ^ 3 * ((X : ℚ[X]) ^ 2) ^ j1) = 1 - X ^ (3 + 2 * j1) := by ring
      _ = 1 - X ^ n := by rw [this]
    have hf2 : (1 - (X : ℚ[X]) ^ 3 * ((X : ℚ[X]) ^ 2) ^ j2) = 1 - X ^ (3 * n) := by
      have : 3 + 2 * j2 = 3 * n := by omega
      calc (1 - (X : ℚ[X]) ^ 3 * ((X : ℚ[X]) ^ 2) ^ j2) = 1 - X ^ (3 + 2 * j2) := by ring
      _ = 1 - X ^ (3 * n) := by rw [this]
    rw [hf1, hf2] at hprod_dvd
    have hd1 : Φ ∣ 1 - (X : ℚ[X]) ^ n := by
      have : 1 - (X : ℚ[X]) ^ n = -(X ^ n - 1) := by ring
      rw [this]; exact dvd_neg.mpr (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ)
    have hd2 : Φ ∣ 1 - (X : ℚ[X]) ^ (3 * n) := by
      have : 1 - (X : ℚ[X]) ^ (3 * n) = -(((X : ℚ[X]) ^ n) ^ 3 - 1) := by ring
      rw [this]
      exact dvd_neg.mpr (dvd_trans (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ)
        (sub_one_dvd_pow_sub_one ((X : ℚ[X]) ^ n) 3))
    rw [sq]
    exact dvd_trans (mul_dvd_mul hd1 hd2) hprod_dvd
  -- Step A2.4: Cancel the non-divisible factors using primality of `C Φ` in `ℚ[q][a]`!
  have hPhi2_mul : Polynomial.C Φ ^ 2 ∣
      (qPoch (a1 * q1 ^ 4) (q1 ^ 4) M * (∏ j ∈ Finset.range M, (a1 - q1 ^ (4 * j + 4)))) *
        revEval u N P2 := by
    rw [hrev_id, ← map_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (_root_.map_dvd Polynomial.C hPhi2_qPoch) _) _
  have hnot1 : ¬ Polynomial.C Φ ∣ qPoch (a1 * q1 ^ 4) (q1 ^ 4) M := by
    apply not_C_dvd_of_eval_zero_not_dvd
    have hev : (qPoch (a1 * q1 ^ 4) (q1 ^ 4) M).eval 0 = 1 := by
      simp [qPoch, a1, Polynomial.eval_prod]
    rw [hev]
    exact fun h => hΦ_irr.not_isUnit (isUnit_of_dvd_one h)
  have hnot2 : ¬ Polynomial.C Φ ∣ ∏ j ∈ Finset.range M, (a1 - q1 ^ (4 * j + 4)) := by
    apply not_C_dvd_of_eval_zero_not_dvd
    have hev : (∏ j ∈ Finset.range M, (a1 - q1 ^ (4 * j + 4))).eval 0 =
        ∏ j ∈ Finset.range M, (-(X : ℚ[X]) ^ (4 * j + 4)) := by
      simp [a1, q1, Polynomial.eval_prod]
    rw [hev]
    intro hdvd
    have hprimeΦ : Prime Φ := hΦ_irr.prime
    rcases (hprimeΦ.dvd_finsetProd_iff _).mp hdvd with ⟨j, _, hj⟩
    have hj' : Φ ∣ (X : ℚ[X]) ^ (4 * j + 4) := dvd_neg.mp hj
    exact cyclotomic_not_dvd_X hn1 (hprimeΦ.dvd_of_dvd_pow hj')
  have hnot_prod : ¬ Polynomial.C Φ ∣
      qPoch (a1 * q1 ^ 4) (q1 ^ 4) M * (∏ j ∈ Finset.range M, (a1 - q1 ^ (4 * j + 4))) := fun h =>
    (hCΦ_prime.dvd_or_dvd h).elim hnot1 hnot2
  have hPhi2_rev : Polynomial.C Φ ^ 2 ∣ revEval u N P2 :=
    prime_pow_dvd_of_dvd_mul_left hCΦ_prime hnot_prod 2 _ hPhi2_mul
  have hPhi2_uN : Polynomial.C Φ ^ 2 ∣ u ^ N * PSum q1 a1 1 n := by
    have h1 : u ^ N * PSum q1 a1 1 n = (u ^ N * PSum q1 a1 1 n - revEval u N P2) + revEval u N P2 := by
      ring
    rw [h1]
    exact dvd_add (by rwa [← map_pow]) hPhi2_rev
  have hnot_uN : ¬ Polynomial.C Φ ∣ u ^ N := by
    intro h
    have h1 : Polynomial.C Φ ∣ u := hCΦ_prime.dvd_of_dvd_pow h
    have h2 : Φ ∣ (X : ℚ[X]) ^ (3 * n) := by
      rcases h1 with ⟨g, hg⟩
      have hev := congrArg (Polynomial.eval 0) hg
      simp [u, q1] at hev
      exact ⟨g.eval 0, hev⟩
    exact cyclotomic_not_dvd_X hn1 (hΦ_irr.prime.dvd_of_dvd_pow h2)
  rw [map_pow]
  exact prime_pow_dvd_of_dvd_mul_left hCΦ_prime hnot_uN 2 _ hPhi2_uN

/-! ### Step A3: Symmetry `a ↔ a⁻¹`, vanishing at `a = q ^ (±n)`, and `(cyclotomic n ℚ) ^ 4 ∣ myNtil n` -/

lemma PSum_inv_a {F : Type*} [Field F] (q a : F) (ha : a ≠ 0) (n : ℕ) :
    PSum q a⁻¹ 1 n = (a⁻¹) ^ (2 * ∑ k' ∈ Finset.range n, k') * PSum q a 1 n := by
  have hAT : ∀ k, ATerm q a⁻¹ 1 k = (a⁻¹) ^ (2 * k) * ATerm q a 1 k := by
    intro k
    unfold ATerm
    have hpow : (a⁻¹) ^ k = ∏ _j ∈ Finset.range k, a⁻¹ := by simp
    have h1 : qPoch (a⁻¹ * q) (q ^ 2) k = (a⁻¹) ^ k * ∏ j ∈ Finset.range k, (a - q ^ (2 * j + 1)) := by
      rw [qPoch, hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_sub, inv_mul_cancel₀ ha]; ring
    have h2 : ∏ j ∈ Finset.range k, (a⁻¹ - q ^ (2 * j + 1)) = (a⁻¹) ^ k * qPoch (a * q) (q ^ 2) k := by
      rw [qPoch, hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_sub, mul_one]; ring_nf
      rw [mul_inv_cancel₀ ha, one_mul]; ring
    rw [h1, h2]
    have hpow2 : (a⁻¹) ^ (2 * k) = (a⁻¹) ^ k * (a⁻¹) ^ k := by ring
    rw [hpow2]; ring
  have hDT : ∀ k, DTerm q a⁻¹ 1 k = (a⁻¹) ^ (2 * k) * DTerm q a 1 k := by
    intro k
    unfold DTerm
    have hpow : (a⁻¹) ^ k = ∏ _j ∈ Finset.range k, a⁻¹ := by simp
    have h1 : qPoch (a⁻¹ * q ^ 4) (q ^ 4) k =
        (a⁻¹) ^ k * ∏ j ∈ Finset.range k, (a - q ^ (4 * j + 4)) := by
      rw [qPoch, hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_sub, inv_mul_cancel₀ ha]; ring
    have h2 : ∏ j ∈ Finset.range k, (a⁻¹ - q ^ (4 * j + 4)) =
        (a⁻¹) ^ k * qPoch (a * q ^ 4) (q ^ 4) k := by
      rw [qPoch, hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_sub, mul_one]; ring_nf
      rw [mul_inv_cancel₀ ha, one_mul]; ring
    rw [h1, h2]
    have hpow2 : (a⁻¹) ^ (2 * k) = (a⁻¹) ^ k * (a⁻¹) ^ k := by ring
    rw [hpow2]; ring
  unfold PSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hAT k]
  have hprod : ∏ k' ∈ Finset.range n \ {k}, DTerm q a⁻¹ 1 k' =
      (a⁻¹) ^ (∑ k' ∈ Finset.range n \ {k}, 2 * k') *
        ∏ k' ∈ Finset.range n \ {k}, DTerm q a 1 k' := by
    simp only [hDT, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  have hexp : 2 * k + ∑ k' ∈ Finset.range n \ {k}, 2 * k' = 2 * ∑ k' ∈ Finset.range n, k' := by
    have := Finset.add_sum_erase (Finset.range n) (fun k' => 2 * k') hk
    rw [Finset.sdiff_singleton_eq_erase, Finset.mul_sum]
    omega
  have hpow : (a⁻¹) ^ (2 * k) * (a⁻¹) ^ (∑ k' ∈ Finset.range n \ {k}, 2 * k') =
      (a⁻¹) ^ (2 * ∑ k' ∈ Finset.range n, k') := by
    rw [← pow_add, hexp]
  linear_combination (ATerm q a 1 k * ∏ k' ∈ Finset.range n \ {k}, DTerm q a 1 k') * hpow

lemma PSum_eval_pow_n_eq_zero {n : ℕ} (hn4 : n % 4 = 3) :
    PSum (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ n) 1 n = 0 := by
  let q : RatFunc ℚ := RatFunc.X
  let Q : RatFunc ℚ := q ^ 2
  have hq : q ≠ 0 := ratFunc_X_ne_zero ℚ
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  let m : ℕ := (n - 1) / 2
  have hm_odd : m % 2 = 1 := by omega
  have h2m1 : 2 * m + 1 = n := by omega
  -- For `k > m`, `∏ j < k, (q ^ n - q ^ (2 * j + 1)) = 0` at `j = m`!
  have htrunc : PSum q (q ^ n) 1 n =
      (∏ k' ∈ Finset.Ico (m + 1) n, DTerm q (q ^ n) 1 k') *
        ∑ k ∈ Finset.range (m + 1),
          ATerm q (q ^ n) 1 k * ∏ k' ∈ Finset.range (m + 1) \ {k}, DTerm q (q ^ n) 1 k' := by
    unfold PSum
    rw [Finset.mul_sum]
    have hsub : ∑ k ∈ Finset.range n, ATerm q (q ^ n) 1 k *
          ∏ k' ∈ Finset.range n \ {k}, DTerm q (q ^ n) 1 k' =
        ∑ k ∈ Finset.range (m + 1), ATerm q (q ^ n) 1 k *
          ∏ k' ∈ Finset.range n \ {k}, DTerm q (q ^ n) 1 k' := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hkm => ?_
      have hgt : m < k := by simp only [Finset.mem_range] at hkm; omega
      have hp0 : ∏ j ∈ Finset.range k, (q ^ n - q ^ (2 * j + 1)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hgt) (by rw [h2m1, sub_self])
      simp [ATerm, hp0]
    rw [hsub]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hsplit : Finset.range n \ {k} =
        (Finset.range (m + 1) \ {k}) ∪ Finset.Ico (m + 1) n := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, Finset.mem_union,
        Finset.mem_Ico]
      have hk' := Finset.mem_range.mp hk
      omega
    have hdisj : Disjoint (Finset.range (m + 1) \ {k}) (Finset.Ico (m + 1) n) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_sdiff, Finset.mem_range] at hx1
      simp only [Finset.mem_Ico] at hx2
      omega
    rw [hsplit, Finset.prod_union hdisj]
    ring
  rw [htrunc]
  -- Relate the inner sum to `bNegMSum Q q m = 0`!
  have hnum_rel : ∀ k, ATerm q (q ^ n) 1 k = (q ^ n) ^ k * bNegMNum Q q m k := by
    intro k
    unfold ATerm bNegMNum
    have hpow : (q ^ n) ^ k = ∏ _j ∈ Finset.range k, q ^ n := by simp
    have hf1 : ∏ j ∈ Finset.range k, (q ^ n - q ^ (2 * j + 1)) =
        (q ^ n) ^ k * qPoch (Q ^ (-(m : ℤ))) Q k := by
      rw [qPoch, hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [Q]
      rw [mul_sub, mul_one]
      congr 1
      have h1 : q ^ n * (q ^ 2) ^ (-(m : ℤ)) = q := by
        rw [← zpow_natCast q n, ← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq]
        have : (n : ℤ) + ((2 : ℕ) : ℤ) * -(m : ℤ) = 1 := by push_cast; omega
        rw [this, zpow_one]
      rw [← mul_assoc, h1]; ring
    have hf2 : qPoch (q ^ n * q) (q ^ 2) k = qPoch (Q ^ (m + 1)) Q k := by
      congr 1; dsimp only [Q]; rw [← pow_succ, ← pow_mul]; congr 1; omega
    have hf3 : q ^ (6 * k + 1) = q * Q ^ (3 * k) := by dsimp only [Q]; ring
    have hf4 : q ^ 4 = Q ^ 2 := by dsimp only [Q]; ring
    have hf5 : q ^ (k ^ 2 + k) = Q ^ (k * (k + 1) / 2) := by
      dsimp only [Q]; rw [← pow_mul]; congr 1
      have heven : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
      have hmul2 := Nat.mul_div_cancel' heven
      linarith [show k * (k + 1) = k ^ 2 + k by ring]
    rw [one_mul, hf1, hf2, hf3, hf4, hf5]; ring
  have hden_rel : ∀ k, DTerm q (q ^ n) 1 k = (q ^ n) ^ k * bNegMDen Q q m k := by
    intro k
    unfold DTerm bNegMDen
    have hpow : (q ^ n) ^ k = ∏ _j ∈ Finset.range k, q ^ n := by simp
    have hf1 : ∏ j ∈ Finset.range k, (q ^ n - q ^ (4 * j + 4)) =
        (q ^ n) ^ k * qPoch (q * Q ^ (1 - (m : ℤ))) (Q ^ 2) k := by
      rw [qPoch, hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [Q]
      rw [mul_sub, mul_one]
      congr 1
      have h1 : q ^ n * (q * (q ^ 2) ^ (1 - (m : ℤ))) = q ^ 4 := by
        rw [show q ^ n * (q * (q ^ 2) ^ (1 - (m : ℤ))) =
              q ^ (n : ℤ) * (q ^ (1 : ℤ) * (q ^ (2 : ℤ)) ^ (1 - (m : ℤ))) by simp,
            ← zpow_mul, ← zpow_add₀ hq, ← zpow_add₀ hq]
        have : (n : ℤ) + (1 + 2 * (1 - (m : ℤ))) = 4 := by omega
        rw [this]; rfl
      rw [← mul_assoc, h1]; ring
    have hf2 : qPoch (q ^ n * q ^ 4) (q ^ 4) k = qPoch (q * Q ^ (m + 2)) (Q ^ 2) k := by
      have h1 : q ^ n * q ^ 4 = q * Q ^ (m + 2) := by
        dsimp only [Q]
        have : n + 4 = 1 + 2 * (m + 2) := by omega
        calc q ^ n * q ^ 4 = q ^ (n + 4) := by ring
        _ = q ^ (1 + 2 * (m + 2)) := by rw [this]
        _ = q * (q ^ 2) ^ (m + 2) := by ring
      have h2 : q ^ 4 = Q ^ 2 := by dsimp only [Q]; ring
      rw [h1, h2]
    have hf3 : ∏ j ∈ Finset.range k, (1 - q ^ (2 * j + 2)) = qPoch Q Q k := by
      unfold qPoch; refine Finset.prod_congr rfl fun j _ => by dsimp only [Q]; ring
    have hf4 : q ^ 4 = Q ^ 2 := by dsimp only [Q]; ring
    rw [hf1, hf2, hf3, hf4]; ring
  have hsum_rel :
      ∑ k ∈ Finset.range (m + 1),
        ATerm q (q ^ n) 1 k * ∏ k' ∈ Finset.range (m + 1) \ {k}, DTerm q (q ^ n) 1 k' =
      (q ^ n) ^ (∑ k' ∈ Finset.range (m + 1), k') * bNegMSum Q q m := by
    unfold bNegMSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hnum_rel k]
    have hprod : ∏ k' ∈ Finset.range (m + 1) \ {k}, DTerm q (q ^ n) 1 k' =
        (q ^ n) ^ (∑ k' ∈ Finset.range (m + 1) \ {k}, k') *
          ∏ k' ∈ Finset.range (m + 1) \ {k}, bNegMDen Q q m k' := by
      simp only [hden_rel, Finset.prod_mul_distrib]
      rw [Finset.prod_pow_eq_pow_sum]
    rw [hprod]
    have hexp : k + ∑ k' ∈ Finset.range (m + 1) \ {k}, k' = ∑ k' ∈ Finset.range (m + 1), k' := by
      have := Finset.add_sum_erase (Finset.range (m + 1)) (fun k' => k') hk
      rw [Finset.sdiff_singleton_eq_erase]
      exact this
    have hpow : (q ^ n) ^ k * (q ^ n) ^ (∑ k' ∈ Finset.range (m + 1) \ {k}, k') =
        (q ^ n) ^ (∑ k' ∈ Finset.range (m + 1), k') := by
      rw [← pow_add, hexp]
    linear_combination (bNegMNum Q q m k * ∏ k' ∈ Finset.range (m + 1) \ {k}, bNegMDen Q q m k') * hpow
  rw [hsum_rel, bNegMSum_ratFunc_eq_zero hm_odd, mul_zero, mul_zero]

/-- Part A: For every `n > 0` with `n % 4 = 3`, `(cyclotomic n ℚ) ^ 4` divides `myNtil n` in `ℚ[X]`. -/
lemma cyclotomic_pow_four_dvd_myNtil {n : ℕ} (hn4 : n % 4 = 3) :
    (Polynomial.cyclotomic n ℚ) ^ 4 ∣ (myNtil n).map (Int.castRingHom ℚ) := by
  let Φ : ℚ[X] := Polynomial.cyclotomic n ℚ
  have hn1 : 1 < n := by omega
  have hΦ_irr : Irreducible Φ := Polynomial.cyclotomic.irreducible_rat (by omega)
  let q1 : Polynomial ℚ[X] := Polynomial.C (X : ℚ[X])
  let a1 : Polynomial ℚ[X] := (X : Polynomial ℚ[X])
  set P1 : Polynomial ℚ[X] := PSum q1 a1 1 n
  obtain ⟨G, hG⟩ := cyclotomic_sq_dvd_PSum_d1 hn4
  have hP1_eq : P1 = Polynomial.C (Φ ^ 2) * G := hG
  -- Show `P1.eval (X ^ n) = 0` in `ℚ[X]` via `RatFunc ℚ`
  have hP1_qn : P1.eval ((X : ℚ[X]) ^ n) = 0 := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_zero]
    have hmap : (algebraMap ℚ[X] (RatFunc ℚ)) (P1.eval ((X : ℚ[X]) ^ n)) =
        PSum (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ n) 1 n := by
      dsimp only [P1]
      simp only [PSum, ATerm, DTerm, qPoch, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_prod,
        map_sum, map_mul, map_sub, map_one, map_pow, map_prod]
      simp only [q1, a1, Polynomial.eval_C, Polynomial.eval_X, map_pow, RatFunc.algebraMap_X]
    rw [hmap]
    exact PSum_eval_pow_n_eq_zero hn4
  -- Hence `G.eval (X ^ n) = 0`, so `G = (X - C (X ^ n)) * G1` in `ℚ[q][a]`!
  have hG_qn : G.eval ((X : ℚ[X]) ^ n) = 0 := by
    have hev := congrArg (Polynomial.eval ((X : ℚ[X]) ^ n)) hP1_eq
    rw [hP1_qn, Polynomial.eval_mul, Polynomial.eval_C] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero 2 hΦ_irr.ne_zero)
  obtain ⟨G1, hG1⟩ := Polynomial.dvd_iff_isRoot.mpr hG_qn
  -- Show `revEval (X ^ n) G1.natDegree G1 = 0` in `ℚ[X]` using `PSum_inv_a`!
  have hrev_G1 : revEval ((X : ℚ[X]) ^ n) G1.natDegree G1 = 0 := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_zero]
    let φ : ℚ[X] →+* RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ)
    have hφ_un : φ ((X : ℚ[X]) ^ n) = (RatFunc.X : RatFunc ℚ) ^ n := by
      simp [φ, RatFunc.algebraMap_X]
    have hφ_un_ne : φ ((X : ℚ[X]) ^ n) ≠ 0 := by
      rw [hφ_un]; exact pow_ne_zero n (ratFunc_X_ne_zero ℚ)
    rw [revEval_map_ratFunc φ ((X : ℚ[X]) ^ n) hφ_un_ne G1.natDegree G1 le_rfl, hφ_un]
    -- Show `(G1.map φ).eval ((RatFunc.X ^ n)⁻¹) = 0`
    have hP1_inv : (P1.map φ).eval (((RatFunc.X : RatFunc ℚ) ^ n)⁻¹) = 0 := by
      have hmap : (P1.map φ).eval (((RatFunc.X : RatFunc ℚ) ^ n)⁻¹) =
          PSum (RatFunc.X : RatFunc ℚ) (((RatFunc.X : RatFunc ℚ) ^ n)⁻¹) 1 n := by
        dsimp only [P1]
        simp only [PSum, ATerm, DTerm, qPoch, Polynomial.map_sum, Polynomial.map_mul,
          Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_prod,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_pow, Polynomial.eval_prod]
        simp only [q1, a1, φ, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_C,
          Polynomial.eval_X, RatFunc.algebraMap_X]
      rw [hmap, PSum_inv_a _ _ (pow_ne_zero n (ratFunc_X_ne_zero ℚ)),
        PSum_eval_pow_n_eq_zero hn4, mul_zero]
    have hP1_fac : P1 = Polynomial.C (Φ ^ 2) * ((X - Polynomial.C ((X : ℚ[X]) ^ n)) * G1) := by
      rw [hP1_eq, hG1]
    have hmap_fac := congrArg (fun p => (p.map φ).eval (((RatFunc.X : RatFunc ℚ) ^ n)⁻¹)) hP1_fac
    rw [hP1_inv] at hmap_fac
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] at hmap_fac
    have hΦ_ne : φ (Φ ^ 2) ≠ 0 :=
      (map_ne_zero_iff φ (RatFunc.algebraMap_injective ℚ)).mpr (pow_ne_zero 2 hΦ_irr.ne_zero)
    have hsub_ne : ((RatFunc.X : RatFunc ℚ) ^ n)⁻¹ - φ ((X : ℚ[X]) ^ n) ≠ 0 := by
      rw [hφ_un]
      intro h0
      have h1 : ((RatFunc.X : RatFunc ℚ) ^ n)⁻¹ = (RatFunc.X : RatFunc ℚ) ^ n := sub_eq_zero.mp h0
      have h2 : (RatFunc.X : RatFunc ℚ) ^ (2 * n) = 1 := by
        have hmul := congrArg (fun x => x * (RatFunc.X : RatFunc ℚ) ^ n) h1
        rw [inv_mul_cancel₀ (pow_ne_zero n (ratFunc_X_ne_zero ℚ))] at hmul
        calc (RatFunc.X : RatFunc ℚ) ^ (2 * n) = (RatFunc.X : RatFunc ℚ) ^ n * (RatFunc.X : RatFunc ℚ) ^ n := by ring
        _ = 1 := hmul.symm
      exact ratFunc_X_pow_ne_one (F := ℚ) (by omega) h2
    have hG1_0 : (G1.map φ).eval (((RatFunc.X : RatFunc ℚ) ^ n)⁻¹) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hmap_fac.symm).resolve_left hΦ_ne)).resolve_left hsub_ne
    rw [hG1_0, mul_zero]
  -- By `sub_one_dvd_pow_sub_revEval`: `X ^ n - 1 ∣ (X ^ n) ^ G1.natDegree * G1.eval 1`!
  have hG1_ev1 : Φ ∣ G1.eval 1 := by
    have hsub := sub_one_dvd_pow_sub_revEval ((X : ℚ[X]) ^ n) G1.natDegree G1 le_rfl
    rw [hrev_G1, sub_zero] at hsub
    have hΦ_dvd : Φ ∣ ((X : ℚ[X]) ^ n) ^ G1.natDegree * G1.eval 1 :=
      dvd_trans (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ) hsub
    have hnot : ¬ Φ ∣ ((X : ℚ[X]) ^ n) ^ G1.natDegree := fun h =>
      cyclotomic_not_dvd_X hn1
        (hΦ_irr.prime.dvd_of_dvd_pow (hΦ_irr.prime.dvd_of_dvd_pow h))
    exact (hΦ_irr.prime.dvd_or_dvd hΦ_dvd).resolve_left hnot
  -- Evaluate `P1 = C (Φ ^ 2) * (X - C (X ^ n)) * G1` at `a = 1`!
  have hP1_ev1 : P1.eval 1 = PSum (X : ℚ[X]) 1 1 n := by
    dsimp only [P1]
    simp only [PSum, ATerm, DTerm, qPoch, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_prod]
    simp only [q1, a1, Polynomial.eval_C, Polynomial.eval_X]
  have hPhi4_PSum : Φ ^ 4 ∣ PSum (X : ℚ[X]) 1 1 n := by
    rw [← hP1_ev1, hP1_eq, hG1]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    have h1_sub : Φ ∣ (1 - (X : ℚ[X]) ^ n) := by
      have : (1 - (X : ℚ[X]) ^ n) = -(X ^ n - 1) := by ring
      rw [this]; exact dvd_neg.mpr (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ)
    have h4 : Φ ^ 4 = Φ ^ 2 * Φ * Φ := by ring
    rw [h4, mul_assoc]
    exact mul_dvd_mul_left (Φ ^ 2) (mul_dvd_mul h1_sub hG1_ev1)
  -- Cancel `(1 - X) ^ (...)` using `cyclotomic_not_dvd_one_sub_X`!
  rw [PSum_at_one_one] at hPhi4_PSum
  have hnot_1X : ¬ Φ ∣ (1 - (X : ℚ[X])) ^ (1 + ∑ k ∈ Finset.range n, 4 * k) := fun h =>
    cyclotomic_not_dvd_one_sub_X hn1 (hΦ_irr.prime.dvd_of_dvd_pow h)
  exact prime_pow_dvd_of_dvd_mul_left hΦ_irr.prime hnot_1X 4 _ hPhi4_PSum

/-! ## Section 6: Final assembly for H2 -/

lemma coprime_cyclotomic_of_ne {d1 d2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2) (hne : d1 ≠ d2) :
    IsCoprime (Polynomial.cyclotomic d1 ℚ) (Polynomial.cyclotomic d2 ℚ) := by
  have hirr1 : Irreducible (Polynomial.cyclotomic d1 ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hd1
  have hirr2 : Irreducible (Polynomial.cyclotomic d2 ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hd2
  refine EuclideanDomain.isCoprime_of_dvd (fun h => hirr1.ne_zero h.1) ?_
  intro p hp _ hp1 hp2
  rcases hp1 with ⟨q1, hq1⟩
  have hu1 : IsUnit q1 := (hirr1.isUnit_or_isUnit hq1).resolve_left hp
  have hdvd12 : Polynomial.cyclotomic d1 ℚ ∣ Polynomial.cyclotomic d2 ℚ := by
    rcases hp2 with ⟨q2, hq2⟩
    rcases hu1 with ⟨u1, rfl⟩
    refine ⟨(u1⁻¹ : (ℚ[X])ˣ).val * q2, ?_⟩
    rw [hq1, hq2, mul_assoc, ← mul_assoc (u1 : ℚ[X]), Units.mul_inv, one_mul]
  have hassoc : Associated (Polynomial.cyclotomic d1 ℚ) (Polynomial.cyclotomic d2 ℚ) :=
    hirr1.associated_of_dvd hirr2 hdvd12
  have heq : Polynomial.cyclotomic d1 ℚ = Polynomial.cyclotomic d2 ℚ :=
    Polynomial.eq_of_monic_of_associated (Polynomial.cyclotomic.monic d1 ℚ)
      (Polynomial.cyclotomic.monic d2 ℚ) hassoc
  -- Distinct cyclotomic polynomials cannot be equal (compare roots in `ℂ`)!
  have : NeZero (d1 : ℂ) := ⟨by exact_mod_cast hd1.ne'⟩
  have : NeZero (d2 : ℂ) := ⟨by exact_mod_cast hd2.ne'⟩
  have hprim := Complex.isPrimitiveRoot_exp d1 hd1.ne'
  have hz : Polynomial.IsRoot (Polynomial.cyclotomic d1 ℂ)
      (Complex.exp (2 * Real.pi * Complex.I / d1)) :=
    (Polynomial.isRoot_cyclotomic_iff (n := d1)).mpr hprim
  have heqC : Polynomial.cyclotomic d1 ℂ = Polynomial.cyclotomic d2 ℂ := by
    have := congrArg (Polynomial.map (algebraMap ℚ ℂ)) heq
    simpa [Polynomial.map_cyclotomic] using this
  rw [heqC] at hz
  have hz2 : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / d1)) d2 :=
    (Polynomial.isRoot_cyclotomic_iff (n := d2)).mp hz
  exact hne (hprim.unique hz2)

theorem main_H2 : ∀ n : ℕ, 0 < n → n % 4 = 3 →
    ∃ C : ℤ[X], myNtil n = myQint n * (Polynomial.cyclotomic n ℤ) ^ 3 * C := by
  intro n hn hn4
  have hn1 : 1 < n := by omega
  have hg_monic : (myQint n * (Polynomial.cyclotomic n ℤ) ^ 3).Monic := by
    rw [myQint_eq_prod_cyclotomic_int hn]
    exact (Polynomial.monic_prod_of_monic _ _ fun d _ => Polynomial.cyclotomic.monic d ℤ).mul
      ((Polynomial.cyclotomic.monic n ℤ).pow 3)
  suffices hdvd : (myQint n * (Polynomial.cyclotomic n ℤ) ^ 3).map (Int.castRingHom ℚ) ∣
      (myNtil n).map (Int.castRingHom ℚ) by
    exact monic_dvd_int_of_map_rat hg_monic hdvd
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_cyclotomic_int,
    myQint_map_eq_prod_cyclotomic_rat hn]
  have hn_mem : n ∈ n.divisors.erase 1 :=
    Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩⟩
  rw [← Finset.mul_prod_erase (n.divisors.erase 1) (fun d => Polynomial.cyclotomic d ℚ) hn_mem]
  have hrearr :
      Polynomial.cyclotomic n ℚ *
          (∏ x ∈ (n.divisors.erase 1).erase n, Polynomial.cyclotomic x ℚ) *
        Polynomial.cyclotomic n ℚ ^ 3 =
      (Polynomial.cyclotomic n ℚ ^ 4) *
        ∏ x ∈ (n.divisors.erase 1).erase n, Polynomial.cyclotomic x ℚ := by ring
  rw [hrearr]
  -- Part A: `Φ_n ^ 4 ∣ myNtil n`
  have hA : Polynomial.cyclotomic n ℚ ^ 4 ∣ (myNtil n).map (Int.castRingHom ℚ) :=
    cyclotomic_pow_four_dvd_myNtil hn4
  -- Part B: `∏_{d ∣ n, 1 < d < n} Φ_d ∣ myNtil n`
  have hB : (∏ d ∈ (n.divisors.erase 1).erase n, Polynomial.cyclotomic d ℚ) ∣
      (myNtil n).map (Int.castRingHom ℚ) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro d1 hd1 d2 hd2 hne
      have hd1_pos : 0 < d1 := Nat.pos_of_mem_divisors (Finset.mem_erase.mp (Finset.mem_erase.mp hd1).2).2
      have hd2_pos : 0 < d2 := Nat.pos_of_mem_divisors (Finset.mem_erase.mp (Finset.mem_erase.mp hd2).2).2
      exact coprime_cyclotomic_of_ne hd1_pos hd2_pos hne
    · intro d hd
      have hne_n : d ≠ n := (Finset.mem_erase.mp hd).1
      have hd' := Finset.mem_erase.mp (Finset.mem_erase.mp hd).2
      have hne_1 : d ≠ 1 := hd'.1
      have hdn : d ∣ n := (Nat.mem_divisors.mp hd'.2).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
      have hd_le : d ≤ n := Nat.le_of_dvd hn hdn
      exact cyclotomic_dvd_myNtil_of_proper_dvd hn4 (by omega) (by omega) hdn
  -- Combine Part A and Part B by coprimality!
  have hcop : IsCoprime (Polynomial.cyclotomic n ℚ ^ 4)
      (∏ d ∈ (n.divisors.erase 1).erase n, Polynomial.cyclotomic d ℚ) := by
    refine IsCoprime.prod_right fun d hd => ?_
    have hne_n : d ≠ n := (Finset.mem_erase.mp hd).1
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
    exact (coprime_cyclotomic_of_ne hn hd_pos (Ne.symm hne_n)).pow_left
  exact hcop.mul_dvd hA hB

end MainProof

end OMA.P_arxiv_2111_07595_R1_H2

theorem OMA.solution : OMA.R_arxiv_2111_07595_R1.H2 :=
  OMA.P_arxiv_2111_07595_R1_H2.main_H2
