import OMAStatements.S_oeis_a059777

namespace OMA.A059777Proof

open OMA.S_oeis_a059777
open PowerSeries

/-! ### Part 1: Truncated congruence on `PowerSeries ℚ` -/

private def ModEq (N : ℕ) (f g : PowerSeries ℚ) : Prop :=
  ∀ d ≤ N, coeff d f = coeff d g

private lemma ModEq.refl {N : ℕ} (f : PowerSeries ℚ) : ModEq N f f :=
  fun _ _ => rfl

private lemma ModEq.symm {N : ℕ} {f g : PowerSeries ℚ} (h : ModEq N f g) : ModEq N g f :=
  fun d hd => (h d hd).symm

private lemma ModEq.trans {N : ℕ} {f g h : PowerSeries ℚ}
    (h1 : ModEq N f g) (h2 : ModEq N g h) : ModEq N f h :=
  fun d hd => (h1 d hd).trans (h2 d hd)

private lemma ModEq.of_le {M N : ℕ} (hMN : M ≤ N) {f g : PowerSeries ℚ}
    (h : ModEq N f g) : ModEq M f g :=
  fun d hd => h d (hd.trans hMN)

private lemma ModEq.add {N : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries ℚ}
    (h1 : ModEq N f₁ g₁) (h2 : ModEq N f₂ g₂) : ModEq N (f₁ + f₂) (g₁ + g₂) := by
  intro d hd; simp only [map_add, h1 d hd, h2 d hd]

private lemma ModEq.sub {N : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries ℚ}
    (h1 : ModEq N f₁ g₁) (h2 : ModEq N f₂ g₂) : ModEq N (f₁ - f₂) (g₁ - g₂) := by
  intro d hd; simp only [map_sub, h1 d hd, h2 d hd]

private lemma ModEq.mul {N : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries ℚ}
    (h1 : ModEq N f₁ g₁) (h2 : ModEq N f₂ g₂) : ModEq N (f₁ * f₂) (g₁ * g₂) := by
  intro d hd
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

private lemma ModEq.sum {ι : Type*} {N : ℕ} (s : Finset ι) (f g : ι → PowerSeries ℚ)
    (h : ∀ i ∈ s, ModEq N (f i) (g i)) : ModEq N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro d hd
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi d hd

private lemma ModEq.prod {ι : Type*} {N : ℕ} (s : Finset ι) (f g : ι → PowerSeries ℚ)
    (h : ∀ i ∈ s, ModEq N (f i) (g i)) : ModEq N (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => exact ModEq.refl 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private noncomputable def y : PowerSeries ℚ := -X

private lemma y_pow (m : ℕ) : y ^ m = C ((-1 : ℚ) ^ m) * X ^ m := by
  unfold y
  rw [show (-X : PowerSeries ℚ) = C (-1 : ℚ) * X by simp, mul_pow, map_pow]

private lemma constantCoeff_y : constantCoeff y = 0 := by
  simp [y]

private lemma constantCoeff_y_pow {m : ℕ} (hm : 0 < m) : constantCoeff (y ^ m) = 0 := by
  rw [map_pow, constantCoeff_y, zero_pow hm.ne']

private lemma modEq_zero_of_y_pow_mul {N m : ℕ} (hm : N < m) (f : PowerSeries ℚ) :
    ModEq N (y ^ m * f) 0 := by
  intro d hd
  rw [y_pow, mul_comm (C ((-1 : ℚ) ^ m)), mul_assoc, coeff_X_pow_mul', if_neg (by omega), map_zero]

private lemma cancel_y_pow {E : ℕ} {f g : PowerSeries ℚ}
    (h : y ^ E * f = y ^ E * g) : f = g := by
  ext d
  have h1 := congr_arg (coeff (E + d)) h
  rw [y_pow] at h1
  have hrewrite : ∀ p : PowerSeries ℚ,
      coeff (E + d) (C ((-1 : ℚ) ^ E) * X ^ E * p) = (-1 : ℚ) ^ E * coeff d p := by
    intro p
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left]
  rw [hrewrite f, hrewrite g] at h1
  have hne : (-1 : ℚ) ^ E ≠ 0 := pow_ne_zero E (by norm_num)
  exact mul_left_cancel₀ hne h1

private lemma ps_mul_inv_cancel {u : PowerSeries ℚ} (hu : constantCoeff u ≠ 0) :
    u * u⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel u hu

private lemma ModEq.cancel_unit {N : ℕ} {u f g : PowerSeries ℚ}
    (hu : constantCoeff u ≠ 0) (h : ModEq N (u * f) (u * g)) : ModEq N f g := by
  have hinv := ps_mul_inv_cancel hu
  have h1 := (ModEq.refl u⁻¹).mul h
  rwa [← mul_assoc, ← mul_assoc, mul_comm u⁻¹ u, hinv, one_mul, one_mul] at h1

private lemma ModEq.inv_of_mul {N : ℕ} {u f g : PowerSeries ℚ}
    (hu : constantCoeff u ≠ 0) (h : ModEq N (u * f) g) : ModEq N f (u⁻¹ * g) := by
  have hinv := ps_mul_inv_cancel hu
  have h1 := (ModEq.refl u⁻¹).mul h
  rwa [← mul_assoc, mul_comm u⁻¹ u, hinv, one_mul] at h1

/-! ### Part 2: Generating function of `ways` -/

private noncomputable def W (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (ways k n : ℚ)

private lemma ways_succ (k n : ℕ) :
    ways (k + 1) n =
      if k + 1 = 1 then ways k n
      else if (k + 1) % 2 = 0 then
        ∑ m ∈ Finset.range (n / (k + 1) + 1), ways k (n - m * (k + 1))
      else
        ways k n + if k + 1 ≤ n then ways k (n - (k + 1)) else 0 := rfl

private lemma ways_stable {k n : ℕ} (h : n ≤ k) : ways k n = ways n n := by
  induction k with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ k ih =>
    by_cases hlt : n ≤ k
    · have hstep : ways (k + 1) n = ways k n := by
        rw [ways_succ]
        by_cases h1 : k + 1 = 1
        · rw [if_pos h1]
        · rw [if_neg h1]
          by_cases h2 : (k + 1) % 2 = 0
          · rw [if_pos h2]
            have hdiv : n / (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
            rw [hdiv]; simp
          · rw [if_neg h2, if_neg (by omega), add_zero]
      rw [hstep, ih hlt]
    · have : k + 1 = n := by omega
      rw [this]

private lemma W_one : W 1 = 1 := by
  ext n; simp [W, ways, coeff_one]

private lemma W_succ_even {k : ℕ} (hk : 1 ≤ k) (hev : (k + 1) % 2 = 0) :
    (1 - X ^ (k + 1)) * W (k + 1) = W k := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  simp only [W, coeff_mk]
  have hne1 : k + 1 ≠ 1 := by omega
  have hdef : ∀ m : ℕ, ways (k + 1) m =
      ∑ j ∈ Finset.range (m / (k + 1) + 1), ways k (m - j * (k + 1)) := by
    intro m; rw [ways_succ, if_neg hne1, if_pos hev]
  by_cases hle : k + 1 ≤ n
  · rw [if_pos hle, hdef n, hdef (n - (k + 1))]
    have hdiv : n / (k + 1) = (n - (k + 1)) / (k + 1) + 1 := by
      rw [Nat.div_eq_sub_div (by omega) hle]
    rw [hdiv, Finset.sum_range_succ']
    simp only [zero_mul, Nat.sub_zero, Nat.cast_add, Nat.cast_sum]
    have hsum : ∑ x ∈ Finset.range ((n - (k + 1)) / (k + 1) + 1),
          (ways k (n - (x + 1) * (k + 1)) : ℚ) =
        ∑ x ∈ Finset.range ((n - (k + 1)) / (k + 1) + 1),
          (ways k (n - (k + 1) - x * (k + 1)) : ℚ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 2; rw [Nat.sub_sub]; congr 1; ring
    rw [hsum]; ring
  · rw [if_neg hle, sub_zero, hdef n]
    have hdiv : n / (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv]; simp

private lemma W_succ_odd {k : ℕ} (hk : 1 ≤ k) (hodd : (k + 1) % 2 ≠ 0) :
    W (k + 1) = (1 + X ^ (k + 1)) * W k := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_X_pow_mul']
  simp only [W, coeff_mk]
  have hne1 : k + 1 ≠ 1 := by omega
  rw [ways_succ, if_neg hne1, if_neg hodd]
  split_ifs <;> simp

private lemma W_prod_eq (M : ℕ) :
    (∏ m ∈ Finset.range M, (1 - y ^ (2 * m + 2))) * W (2 * M + 1) =
      ∏ m ∈ Finset.range M, (1 - y ^ (2 * m + 3)) := by
  induction M with
  | zero => simp [W_one]
  | succ M ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hodd : W (2 * (M + 1) + 1) = (1 - y ^ (2 * M + 3)) * W (2 * M + 2) := by
      have h1 := W_succ_odd (k := 2 * M + 2) (by omega) (by omega)
      have hy : (1 - y ^ (2 * M + 3) : PowerSeries ℚ) = 1 + X ^ (2 * M + 3) := by
        rw [y_pow]
        have hs : (-1 : ℚ) ^ (2 * M + 3) = -1 := by
          rw [show 2 * M + 3 = 2 * (M + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
        rw [hs, map_neg, map_one]; ring
      rw [hy]
      simpa [show 2 * (M + 1) + 1 = 2 * M + 2 + 1 by omega] using h1
    have hev : (1 - y ^ (2 * M + 2)) * W (2 * M + 2) = W (2 * M + 1) := by
      have h1 := W_succ_even (k := 2 * M + 1) (by omega) (by omega)
      have hy : (1 - y ^ (2 * M + 2) : PowerSeries ℚ) = 1 - X ^ (2 * M + 2) := by
        rw [y_pow]
        have hs : (-1 : ℚ) ^ (2 * M + 2) = 1 := by
          rw [show 2 * M + 2 = 2 * (M + 1) by omega, pow_mul]; norm_num
        rw [hs, map_one, one_mul]
      rw [hy]
      simpa [show 2 * M + 2 = 2 * M + 1 + 1 by omega] using h1
    calc (∏ m ∈ Finset.range M, (1 - y ^ (2 * m + 2))) * (1 - y ^ (2 * M + 2)) * W (2 * (M + 1) + 1)
        = (∏ m ∈ Finset.range M, (1 - y ^ (2 * m + 2))) * ((1 - y ^ (2 * M + 2)) * W (2 * M + 2)) *
            (1 - y ^ (2 * M + 3)) := by rw [hodd]; ring
      _ = (∏ m ∈ Finset.range M, (1 - y ^ (2 * m + 2))) * W (2 * M + 1) * (1 - y ^ (2 * M + 3)) := by
          rw [hev]
      _ = (∏ m ∈ Finset.range M, (1 - y ^ (2 * m + 3))) * (1 - y ^ (2 * M + 3)) := by rw [ih]

/-! ### Part 3: Gauss's Triangular Number Identity via Finite q-Binomial Theorem -/

private noncomputable def qBin (Q : PowerSeries ℚ) : ℕ → ℕ → PowerSeries ℚ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qBin Q n (k + 1) + Q ^ (n - k) * qBin Q n k

private lemma qBin_zero (Q : PowerSeries ℚ) (n : ℕ) : qBin Q n 0 = 1 := by
  cases n <;> rfl

private lemma qBin_of_gt (Q : PowerSeries ℚ) {n k : ℕ} (h : n < k) : qBin Q n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [qBin, ih (k := k + 1) (by omega), ih (k := k) (by omega), mul_zero, add_zero]

private lemma qBin_self (Q : PowerSeries ℚ) (n : ℕ) : qBin Q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qBin, qBin_of_gt Q (Nat.lt_succ_self n), Nat.sub_self, pow_zero, one_mul, zero_add, ih]

private noncomputable def qPochQ (Q : PowerSeries ℚ) (n : ℕ) : PowerSeries ℚ :=
  ∏ j ∈ Finset.range n, (1 - Q ^ (j + 1))

private lemma qPochQ_zero (Q : PowerSeries ℚ) : qPochQ Q 0 = 1 := by simp [qPochQ]

private lemma qPochQ_succ (Q : PowerSeries ℚ) (n : ℕ) :
    qPochQ Q (n + 1) = qPochQ Q n * (1 - Q ^ (n + 1)) := by
  simp [qPochQ, Finset.prod_range_succ]

private lemma qBin_mul_qPochQ (Q : PowerSeries ℚ) (n k : ℕ) (hk : k ≤ n) :
    qBin Q n k * qPochQ Q k * qPochQ Q (n - k) = qPochQ Q n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; simp [qBin, qPochQ]
  | succ n ih =>
    cases k with
    | zero => simp [qBin, qPochQ_zero]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn
        simp [qBin_self, qPochQ_zero]
      · have hkle : k + 1 ≤ n := by omega
        have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        simp only [qBin]
        have h1 : qBin Q n (k + 1) * qPochQ Q (k + 1) * qPochQ Q (n + 1 - (k + 1)) =
            qPochQ Q n * (1 - Q ^ (n - k)) := by
          rw [hsub, qPochQ_succ Q (n - (k + 1)), ← hsub2, ← mul_assoc, ih (k + 1) hkle]
        have h2 : Q ^ (n - k) * qBin Q n k * qPochQ Q (k + 1) * qPochQ Q (n + 1 - (k + 1)) =
            qPochQ Q n * (Q ^ (n - k) * (1 - Q ^ (k + 1))) := by
          have hsub3 : n + 1 - (k + 1) = n - k := by omega
          rw [hsub3, qPochQ_succ Q k]
          calc Q ^ (n - k) * qBin Q n k * (qPochQ Q k * (1 - Q ^ (k + 1))) * qPochQ Q (n - k)
              = (qBin Q n k * qPochQ Q k * qPochQ Q (n - k)) * (Q ^ (n - k) * (1 - Q ^ (k + 1))) := by ring
            _ = qPochQ Q n * (Q ^ (n - k) * (1 - Q ^ (k + 1))) := by rw [ih k (by omega)]
        rw [add_mul, add_mul, h1, h2, qPochQ_succ]
        have hpow : Q ^ (n - k) * Q ^ (k + 1) = Q ^ (n + 1) := by
          rw [← pow_add]; congr 1; omega
        calc qPochQ Q n * (1 - Q ^ (n - k)) + qPochQ Q n * (Q ^ (n - k) * (1 - Q ^ (k + 1)))
            = qPochQ Q n * (1 - Q ^ (n - k) * Q ^ (k + 1)) := by ring
          _ = qPochQ Q n * (1 - Q ^ (n + 1)) := by rw [hpow]

private lemma finite_q_binomial (Q u v : PowerSeries ℚ) (n : ℕ) :
    ∏ j ∈ Finset.range n, (u + v * Q ^ j) =
      ∑ k ∈ Finset.range (n + 1), qBin Q n k * Q ^ (k * (k - 1) / 2) * u ^ (n - k) * v ^ k := by
  induction n with
  | zero => simp [qBin]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, mul_add, Finset.sum_mul, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [qBin, Nat.sub_zero, pow_zero, mul_one, one_mul, zero_mul, Nat.zero_div]
    conv_lhs =>
      arg 1
      rw [Finset.sum_range_succ']
    simp only [qBin_zero, Nat.sub_zero, pow_zero, mul_one, one_mul, zero_mul, Nat.zero_div]
    have h0 : u ^ n * u = u ^ (n + 1) := by rw [pow_succ]
    rw [h0]
    have hrest :
        (∑ m ∈ Finset.range n, qBin Q n (m + 1) * Q ^ ((m + 1) * m / 2) * u ^ (n - (m + 1)) * v ^ (m + 1) * u) +
        (∑ m ∈ Finset.range (n + 1), qBin Q n m * Q ^ (m * (m - 1) / 2) * u ^ (n - m) * v ^ m * (v * Q ^ n)) =
        ∑ m ∈ Finset.range (n + 1),
          (qBin Q n (m + 1) + Q ^ (n - m) * qBin Q n m) * Q ^ ((m + 1) * m / 2) * u ^ (n - m) * v ^ (m + 1) := by
      have h1 : ∑ m ∈ Finset.range n, qBin Q n (m + 1) * Q ^ ((m + 1) * m / 2) * u ^ (n - (m + 1)) * v ^ (m + 1) * u =
          ∑ m ∈ Finset.range (n + 1), qBin Q n (m + 1) * Q ^ ((m + 1) * m / 2) * u ^ (n - m) * v ^ (m + 1) := by
        conv_rhs => rw [Finset.sum_range_succ, qBin_of_gt Q (Nat.lt_succ_self n)]
        simp only [zero_mul, add_zero]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmn : m < n := Finset.mem_range.mp hm
        have hup : u ^ (n - (m + 1)) * u = u ^ (n - m) := by
          rw [← pow_succ]; congr 1; omega
        calc qBin Q n (m + 1) * Q ^ ((m + 1) * m / 2) * u ^ (n - (m + 1)) * v ^ (m + 1) * u
            = qBin Q n (m + 1) * Q ^ ((m + 1) * m / 2) * (u ^ (n - (m + 1)) * u) * v ^ (m + 1) := by ring
          _ = qBin Q n (m + 1) * Q ^ ((m + 1) * m / 2) * u ^ (n - m) * v ^ (m + 1) := by rw [hup]
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hQpow : Q ^ (m * (m - 1) / 2) * Q ^ n = Q ^ (n - m) * Q ^ ((m + 1) * m / 2) := by
        rw [← pow_add, ← pow_add]
        congr 1
        have htri : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
          cases m with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            have h1 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
              Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)
            have h2 : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) :=
              Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (m + 1))
            have h3 : (m + 1 + 1) * (m + 1) = (m + 1) * (m + 2) := by ring
            have h4 : (m + 1) * m = m * (m + 1) := by ring
            rw [h3, h4]
            nlinarith
        omega
      calc qBin Q n (m + 1) * Q ^ ((m + 1) * m / 2) * u ^ (n - m) * v ^ (m + 1) +
            qBin Q n m * Q ^ (m * (m - 1) / 2) * u ^ (n - m) * v ^ m * (v * Q ^ n)
          = qBin Q n (m + 1) * Q ^ ((m + 1) * m / 2) * u ^ (n - m) * v ^ (m + 1) +
            qBin Q n m * (Q ^ (m * (m - 1) / 2) * Q ^ n) * u ^ (n - m) * (v ^ m * v) := by ring
        _ = qBin Q n (m + 1) * Q ^ ((m + 1) * m / 2) * u ^ (n - m) * v ^ (m + 1) +
            qBin Q n m * (Q ^ (n - m) * Q ^ ((m + 1) * m / 2)) * u ^ (n - m) * v ^ (m + 1) := by
          rw [hQpow, ← pow_succ]
        _ = (qBin Q n (m + 1) + Q ^ (n - m) * qBin Q n m) * Q ^ ((m + 1) * m / 2) * u ^ (n - m) * v ^ (m + 1) := by
          ring
    have hcomm : ∀ a b c : PowerSeries ℚ, a + b + c = (a + c) + b := fun _ _ _ => by ring
    simp only [Nat.add_sub_cancel, Nat.add_sub_add_right]
    rw [hcomm, hrest]

private def gaussExp (M k : ℕ) : ℕ :=
  if M ≤ k then 2 * (k - M) ^ 2 - (k - M) else 2 * (M - k) ^ 2 + (M - k)

private lemma gauss_finite_product (M : ℕ) :
    ∏ m ∈ Finset.range (2 * M), (1 + y ^ (2 * m + 1)) =
      ∑ k ∈ Finset.range (2 * M + 1), qBin (y ^ 4) (2 * M) k * y ^ (gaussExp M k) := by
  have hqb := finite_q_binomial (y ^ 4) (y ^ (4 * M)) y (2 * M)
  set E : ℕ := 2 * M * (3 * M - 1) + M
  have hlhs : ∏ j ∈ Finset.range (2 * M), (y ^ (4 * M) + y * (y ^ 4) ^ j) =
      y ^ E * ∏ m ∈ Finset.range (2 * M), (1 + y ^ (2 * m + 1)) := by
    rw [show 2 * M = M + M by omega, Finset.prod_range_add, Finset.prod_range_add]
    have hpart1 : ∏ j ∈ Finset.range M, (y ^ (4 * M) + y * (y ^ 4) ^ j) =
        y ^ (2 * M * (M - 1) + M) * ∏ j ∈ Finset.range M, (1 + y ^ (4 * (M - 1 - j) + 3)) := by
      have hfac : ∀ j ∈ Finset.range M,
          y ^ (4 * M) + y * (y ^ 4) ^ j = y ^ (4 * j + 1) * (1 + y ^ (4 * (M - 1 - j) + 3)) := by
        intro j hj
        have hjm : j < M := Finset.mem_range.mp hj
        rw [mul_add, mul_one, ← pow_mul, ← pow_add, ← pow_succ']
        have he1 : 4 * j + 1 + (4 * (M - 1 - j) + 3) = 4 * M := by omega
        rw [he1]; ring
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      congr 2
      have hsum : ∀ m : ℕ, ∑ j ∈ Finset.range m, (4 * j + 1) = 2 * m * (m - 1) + m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          cases m with
          | zero => simp
          | succ m => simp only [Nat.add_sub_cancel] at *; ring
      exact hsum M
    have hpart2 : ∏ j ∈ Finset.range M, (y ^ (4 * M) + y * (y ^ 4) ^ (M + j)) =
        y ^ (4 * M * M) * ∏ j ∈ Finset.range M, (1 + y ^ (4 * j + 1)) := by
      have hfac : ∀ j ∈ Finset.range M,
          y ^ (4 * M) + y * (y ^ 4) ^ (M + j) = y ^ (4 * M) * (1 + y ^ (4 * j + 1)) := by
        intro j _
        rw [mul_add, mul_one, ← pow_mul, ← pow_add, ← pow_succ']
        congr 1; congr 1; omega
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]
    have hcombine : (∏ j ∈ Finset.range M, (1 + y ^ (4 * (M - 1 - j) + 3))) *
          (∏ j ∈ Finset.range M, (1 + y ^ (4 * j + 1))) =
        (∏ m ∈ Finset.range M, (1 + y ^ (2 * m + 1))) *
          (∏ m ∈ Finset.range M, (1 + y ^ (2 * (M + m) + 1))) := by
      rw [← Finset.prod_range_add]
      have hodd_even : ∀ m : ℕ, ∏ j ∈ Finset.range (2 * m), (1 + y ^ (2 * j + 1)) =
          (∏ j ∈ Finset.range m, (1 + y ^ (4 * j + 1))) *
            (∏ j ∈ Finset.range m, (1 + y ^ (4 * j + 3))) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
            ih, Finset.prod_range_succ, Finset.prod_range_succ]
          have h1 : 2 * (2 * m) + 1 = 4 * m + 1 := by omega
          have h2 : 2 * (2 * m + 1) + 1 = 4 * m + 3 := by omega
          rw [h1, h2]; ring
      rw [show M + M = 2 * M by omega, hodd_even M, mul_comm]
      congr 1
      refine Finset.prod_bij (fun j _ => M - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 h; simp only [Finset.mem_range] at hj1 hj2; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨M - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
    rw [hpart1, hpart2]
    have hE2 : (2 * M * (M - 1) + M) + 4 * M * M = E := by
      cases M with
      | zero => simp [E]
      | succ m => simp only [E, Nat.add_sub_cancel]; zify [show 1 ≤ 3 * (m + 1) by omega]; ring
    calc y ^ (2 * M * (M - 1) + M) * (∏ j ∈ Finset.range M, (1 + y ^ (4 * (M - 1 - j) + 3))) *
          (y ^ (4 * M * M) * ∏ j ∈ Finset.range M, (1 + y ^ (4 * j + 1)))
        = (y ^ (2 * M * (M - 1) + M) * y ^ (4 * M * M)) *
            ((∏ j ∈ Finset.range M, (1 + y ^ (4 * (M - 1 - j) + 3))) *
              (∏ j ∈ Finset.range M, (1 + y ^ (4 * j + 1)))) := by ring
      _ = y ^ E * ((∏ m ∈ Finset.range M, (1 + y ^ (2 * m + 1))) *
            (∏ m ∈ Finset.range M, (1 + y ^ (2 * (M + m) + 1)))) := by
          rw [← pow_add, hE2, hcombine]
  have hrhs : ∑ k ∈ Finset.range (2 * M + 1),
        qBin (y ^ 4) (2 * M) k * (y ^ 4) ^ (k * (k - 1) / 2) * (y ^ (4 * M)) ^ (2 * M - k) * y ^ k =
      y ^ E * ∑ k ∈ Finset.range (2 * M + 1), qBin (y ^ 4) (2 * M) k * y ^ (gaussExp M k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkM : k ≤ 2 * M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← pow_mul, ← pow_mul]
    have hexp : 4 * (k * (k - 1) / 2) + 4 * M * (2 * M - k) + k = E + gaussExp M k := by
      have h2k : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        cases k with
        | zero => simp
        | succ k' =>
          have := Nat.even_mul_succ_self k'
          rw [Nat.add_sub_cancel, show (k' + 1) * k' = k' * (k' + 1) by ring]
          exact Nat.two_mul_div_two_of_even this
      have h4k : 4 * (k * (k - 1) / 2) = 2 * (k * (k - 1)) := by omega
      rw [h4k]
      unfold gaussExp
      by_cases hMk : M ≤ k
      · rw [if_pos hMk]
        cases M with
        | zero =>
          have : k = 0 := by omega
          subst this; simp [E]
        | succ m =>
          have hk1 : 1 ≤ k := by omega
          have hge : k - (m + 1) ≤ 2 * (k - (m + 1)) ^ 2 := by nlinarith
          simp only [E]
          zify [hk1, hkM, hMk, hge, show 1 ≤ 3 * (m + 1) by omega]
          ring
      · rw [if_neg hMk]
        cases M with
        | zero => omega
        | succ m =>
          cases k with
          | zero =>
            simp only [E, Nat.sub_zero, zero_mul, add_zero]
            zify [show 1 ≤ 3 * (m + 1) by omega]
            ring
          | succ k' =>
            have hk1 : 1 ≤ k' + 1 := by omega
            simp only [E]
            zify [hk1, hkM, show k' + 1 ≤ m + 1 by omega, show 1 ≤ 3 * (m + 1) by omega]
            ring
    calc qBin (y ^ 4) (2 * M) k * y ^ (4 * (k * (k - 1) / 2)) * y ^ (4 * M * (2 * M - k)) * y ^ k
        = qBin (y ^ 4) (2 * M) k * (y ^ (4 * (k * (k - 1) / 2)) * y ^ (4 * M * (2 * M - k)) * y ^ k) := by ring
      _ = qBin (y ^ 4) (2 * M) k * y ^ (E + gaussExp M k) := by rw [← pow_add, ← pow_add, hexp]
      _ = y ^ E * (qBin (y ^ 4) (2 * M) k * y ^ gaussExp M k) := by rw [pow_add]; ring
  rw [hlhs, hrhs] at hqb
  exact cancel_y_pow hqb

private lemma gauss_identity_modEq (N : ℕ) :
    ModEq N
      ((∏ m ∈ Finset.range (4 * N + 4), (1 - y ^ (2 * m + 1))) *
        ∑ j ∈ Finset.range (N + 2), y ^ (j * (j + 1) / 2))
      (∏ m ∈ Finset.range (4 * N + 4), (1 - y ^ (2 * m + 2))) := by
  set M : ℕ := 2 * N + 2
  have hM2 : 2 * M = 4 * N + 4 := by omega
  -- Step 1: Multiply gauss_finite_product M by qPochQ (y^4) M and reduce mod X^(N+1)
  have h1 : ModEq N
      (qPochQ (y ^ 4) M * ∏ m ∈ Finset.range (2 * M), (1 + y ^ (2 * m + 1)))
      (∑ k ∈ Finset.range (2 * M + 1), y ^ (gaussExp M k)) := by
    rw [gauss_finite_product M, Finset.mul_sum]
    refine ModEq.sum _ _ _ fun k hk => ?_
    have hkM : k ≤ 2 * M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hnear : (M ≤ k ∧ k - M ≤ N) ∨ (k < M ∧ M - k ≤ N)
    · have hpoch_triv : ∀ r : ℕ, N + 1 ≤ r → ModEq N (qPochQ (y ^ 4) r) (qPochQ (y ^ 4) (N + 1)) := by
        intro r hr
        unfold qPochQ
        rw [show r = (N + 1) + (r - (N + 1)) by omega, Finset.prod_range_add]
        have htail : ModEq N (∏ x ∈ Finset.range (r - (N + 1)), (1 - (y ^ 4) ^ (N + 1 + x + 1))) 1 := by
          have : (1 : PowerSeries ℚ) = ∏ _x ∈ Finset.range (r - (N + 1)), (1 : PowerSeries ℚ) := by simp
          rw [this]
          refine ModEq.prod _ _ _ fun x _ => ?_
          rw [← pow_mul]
          have h0 : ModEq N (y ^ (4 * (N + 1 + x + 1)) * 1) 0 := modEq_zero_of_y_pow_mul (by omega) 1
          simpa using (ModEq.refl 1).sub h0
        simpa using (ModEq.refl _).mul htail
      have hk_ge : N + 1 ≤ k := by omega
      have h2mk_ge : N + 1 ≤ 2 * M - k := by omega
      have hM_ge : N + 1 ≤ M := by omega
      have h2M_ge : N + 1 ≤ 2 * M := by omega
      have hu : constantCoeff (qPochQ (y ^ 4) (N + 1)) ≠ 0 := by
        unfold qPochQ
        rw [map_prod]
        have : ∏ j ∈ Finset.range (N + 1), constantCoeff (1 - (y ^ 4) ^ (j + 1)) = 1 := by
          refine Finset.prod_eq_one fun j _ => ?_
          rw [← pow_mul, map_sub, map_one, constantCoeff_y_pow (by omega), sub_zero]
        rw [this]; norm_num
      have hqbin_eq : ModEq N (qPochQ (y ^ 4) M * qBin (y ^ 4) (2 * M) k) 1 := by
        have hprod := qBin_mul_qPochQ (y ^ 4) (2 * M) k hkM
        refine ModEq.cancel_unit hu ?_
        rw [mul_one]
        have hA : ModEq N (qPochQ (y ^ 4) (N + 1) * (qPochQ (y ^ 4) M * qBin (y ^ 4) (2 * M) k))
            (qPochQ (y ^ 4) k * qPochQ (y ^ 4) (2 * M - k) * qBin (y ^ 4) (2 * M) k) := by
          have h1 := ((hpoch_triv k hk_ge).symm.mul ((hpoch_triv M hM_ge).trans (hpoch_triv (2 * M - k) h2mk_ge).symm))
          have h2 := h1.mul (ModEq.refl (qBin (y ^ 4) (2 * M) k))
          simpa [mul_assoc] using h2
        have hB : qPochQ (y ^ 4) k * qPochQ (y ^ 4) (2 * M - k) * qBin (y ^ 4) (2 * M) k =
            qPochQ (y ^ 4) (2 * M) := by
          rw [← hprod]; ring
        rw [hB] at hA
        exact hA.trans (hpoch_triv (2 * M) h2M_ge)
      have heq : qPochQ (y ^ 4) M * (qBin (y ^ 4) (2 * M) k * y ^ gaussExp M k) =
          (qPochQ (y ^ 4) M * qBin (y ^ 4) (2 * M) k) * y ^ gaussExp M k := by ring
      rw [heq]
      simpa using hqbin_eq.mul (ModEq.refl (y ^ gaussExp M k))
    · have hgt : N < gaussExp M k := by
        unfold gaussExp
        by_cases hMk : M ≤ k
        · rw [if_pos hMk]
          set t := k - M
          have ht : N + 1 ≤ t := by omega
          have h2 : N + t < 2 * t ^ 2 := by nlinarith
          omega
        · rw [if_neg hMk]
          have : N + 1 ≤ M - k := by omega
          nlinarith
      have hL : ModEq N (qPochQ (y ^ 4) M * (qBin (y ^ 4) (2 * M) k * y ^ gaussExp M k)) 0 := by
        have heq : qPochQ (y ^ 4) M * (qBin (y ^ 4) (2 * M) k * y ^ gaussExp M k) =
            y ^ gaussExp M k * (qPochQ (y ^ 4) M * qBin (y ^ 4) (2 * M) k) := by ring
        rw [heq]
        exact modEq_zero_of_y_pow_mul hgt _
      have hR : ModEq N (y ^ gaussExp M k) 0 := by
        simpa using modEq_zero_of_y_pow_mul hgt 1
      exact hL.trans hR.symm
  -- Step 2: Reindex ∑ k ∈ range (2M+1), y^(gaussExp M k) to ∑ j ∈ range (N+2), y^(j(j+1)/2) mod X^(N+1)
  have h2 : ModEq N (∑ k ∈ Finset.range (2 * M + 1), y ^ (gaussExp M k))
      (∑ j ∈ Finset.range (N + 2), y ^ (j * (j + 1) / 2)) := by
    have hbij : ∑ k ∈ Finset.range (2 * M + 1), y ^ (gaussExp M k) =
        ∑ j ∈ Finset.range (2 * M + 1), y ^ (j * (j + 1) / 2) := by
      refine Finset.sum_bij (fun k _ => if M < k then 2 * (k - M) - 1 else 2 * (M - k)) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk ⊢; split_ifs <;> omega
      · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_range] at hk1 hk2; split_ifs at h <;> omega
      · intro j hj; simp only [Finset.mem_range] at hj
        by_cases hev : j % 2 = 0
        · refine ⟨M - j / 2, Finset.mem_range.mpr (by omega), ?_⟩
          rw [if_neg (by omega)]; omega
        · refine ⟨M + (j + 1) / 2, Finset.mem_range.mpr (by omega), ?_⟩
          rw [if_pos (by omega)]; omega
      · intro k _
        unfold gaussExp
        by_cases hlt : M < k
        · rw [if_pos hlt, if_pos (by omega)]
          congr 1
          set t := k - M
          have ht : 1 ≤ t := by omega
          have h1 : (2 * t - 1) * (2 * t - 1 + 1) = (2 * t - 1) * (2 * t) := by congr 1; omega
          rw [h1, show (2 * t - 1) * (2 * t) = 2 * ((2 * t - 1) * t) by ring,
            Nat.mul_div_cancel_left _ (by norm_num)]
          zify [ht, show 1 ≤ 2 * t by omega, show t ≤ 2 * t ^ 2 by nlinarith]; ring
        · rw [if_neg hlt]
          by_cases hle : M ≤ k
          · have heq : k = M := by omega
            subst heq; simp
          · rw [if_neg hle]
            congr 1
            set t := M - k
            rw [show 2 * t * (2 * t + 1) = 2 * (t * (2 * t + 1)) by ring,
              Nat.mul_div_cancel_left _ (by norm_num)]
            ring
    rw [hbij]
    have hsplit : ∑ j ∈ Finset.range (2 * M + 1), y ^ (j * (j + 1) / 2) =
        (∑ j ∈ Finset.range (N + 2), y ^ (j * (j + 1) / 2)) +
        ∑ j ∈ Finset.range (2 * M + 1 - (N + 2)), y ^ ((N + 2 + j) * (N + 2 + j + 1) / 2) := by
      conv_lhs => rw [show 2 * M + 1 = (N + 2) + (2 * M + 1 - (N + 2)) by omega, Finset.sum_range_add]
    rw [hsplit]
    have htail : ModEq N (∑ j ∈ Finset.range (2 * M + 1 - (N + 2)), y ^ ((N + 2 + j) * (N + 2 + j + 1) / 2)) 0 := by
      have : (0 : PowerSeries ℚ) = ∑ _j ∈ Finset.range (2 * M + 1 - (N + 2)), (0 : PowerSeries ℚ) := by simp
      rw [this]
      refine ModEq.sum _ _ _ fun j _ => ?_
      have hgt : N < (N + 2 + j) * (N + 2 + j + 1) / 2 := by
        have h2e : 2 * ((N + 2 + j) * (N + 2 + j + 1) / 2) = (N + 2 + j) * (N + 2 + j + 1) :=
          Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _)
        nlinarith
      simpa using modEq_zero_of_y_pow_mul hgt 1
    have h0 := (ModEq.refl (∑ j ∈ Finset.range (N + 2), y ^ (j * (j + 1) / 2))).add htail
    rwa [add_zero] at h0
  -- Step 3: Multiply h1.trans h2 by ∏ m ∈ range (2M), (1 - y^(2m+1)) and match Euler's product!
  have h3 := (ModEq.refl (∏ m ∈ Finset.range (2 * M), (1 - y ^ (2 * m + 1)))).mul (h1.trans h2)
  have heuler : ModEq N
      ((∏ m ∈ Finset.range (2 * M), (1 - y ^ (2 * m + 1))) *
        (qPochQ (y ^ 4) M * ∏ m ∈ Finset.range (2 * M), (1 + y ^ (2 * m + 1))))
      (∏ m ∈ Finset.range (2 * M), (1 - y ^ (2 * m + 2))) := by
    have hpair : (∏ m ∈ Finset.range (2 * M), (1 - y ^ (2 * m + 1))) *
          (∏ m ∈ Finset.range (2 * M), (1 + y ^ (2 * m + 1))) =
        ∏ m ∈ Finset.range (2 * M), (1 - y ^ (4 * m + 2)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ => ?_
      have : (1 - y ^ (2 * m + 1)) * (1 + y ^ (2 * m + 1)) = 1 - (y ^ (2 * m + 1)) ^ 2 := by ring
      rw [this, ← pow_mul]; congr 2; omega
    have hrearr : (∏ m ∈ Finset.range (2 * M), (1 - y ^ (2 * m + 1))) *
          (qPochQ (y ^ 4) M * ∏ m ∈ Finset.range (2 * M), (1 + y ^ (2 * m + 1))) =
        (∏ m ∈ Finset.range (2 * M), (1 - y ^ (4 * m + 2))) * qPochQ (y ^ 4) M := by
      rw [← hpair]; ring
    rw [hrearr]
    -- Split range (2M) on LHS into range M and tail M..2M-1 (where 4m+2 > N)
    rw [show 2 * M = M + M by omega, Finset.prod_range_add]
    have htail1 : ModEq N (∏ x ∈ Finset.range M, (1 - y ^ (4 * (M + x) + 2))) 1 := by
      have : (1 : PowerSeries ℚ) = ∏ _x ∈ Finset.range M, (1 : PowerSeries ℚ) := by simp
      rw [this]
      refine ModEq.prod _ _ _ fun x _ => ?_
      have h0 : ModEq N (y ^ (4 * (M + x) + 2) * 1) 0 := modEq_zero_of_y_pow_mul (by omega) 1
      simpa using (ModEq.refl 1).sub h0
    have hmerge : (∏ x ∈ Finset.range M, (1 - y ^ (4 * x + 2))) * qPochQ (y ^ 4) M =
        ∏ m ∈ Finset.range (2 * M), (1 - y ^ (2 * m + 2)) := by
      unfold qPochQ
      induction M with
      | zero => simp
      | succ m ih =>
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
          Finset.prod_range_succ, Finset.prod_range_succ]
        rw [← ih, ← pow_mul]
        have h1 : 2 * (2 * m) + 2 = 4 * m + 2 := by omega
        have h2 : 2 * (2 * m + 1) + 2 = 4 * (m + 1) := by omega
        rw [h1, h2]; ring
    have hmul := ((ModEq.refl (∏ x ∈ Finset.range M, (1 - y ^ (4 * x + 2)))).mul htail1).mul
      (ModEq.refl (qPochQ (y ^ 4) M))
    rw [mul_one, hmerge, show 2 * M = M + M by omega] at hmul
    simpa [mul_assoc, mul_comm (∏ x ∈ Finset.range M, (1 - y ^ (4 * (M + x) + 2)))] using hmul
  rw [hM2] at h3 heuler
  exact h3.symm.trans heuler

/-! ### Part 4: Continued Fraction `q k d` and Final Proof -/

private lemma tri_succ (m : ℕ) : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
  have h1 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)
  have h2 : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (m + 1))
  nlinarith

private lemma tri_ge (m : ℕ) : m ≤ m * (m + 1) / 2 := by
  cases m with
  | zero => simp
  | succ m =>
    have h1 : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 1 + 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (m + 1))
    nlinarith

private noncomputable def F (N k : ℕ) : PowerSeries ℚ :=
  ∑ j ∈ Finset.range (N + 1), y ^ (j * (j + 1) / 2 + k * j) * (1 - y ^ (j + 1))

private lemma constantCoeff_F (N k : ℕ) : constantCoeff (F N k) = 1 := by
  unfold F
  rw [Finset.sum_range_succ', map_add]
  have h0 : constantCoeff (y ^ (0 * (0 + 1) / 2 + k * 0) * (1 - y ^ (0 + 1))) = 1 := by
    simp [constantCoeff_y]
  have hrest : constantCoeff (∑ j ∈ Finset.range N,
      y ^ ((j + 1) * (j + 1 + 1) / 2 + k * (j + 1)) * (1 - y ^ (j + 1 + 1))) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_mul, constantCoeff_y_pow (by have := tri_ge (j + 1); omega), zero_mul]
  rw [h0, hrest, zero_add]

private lemma F_zero_modEq (N : ℕ) : ModEq N (F N 0) 1 := by
  unfold F
  have htel : ∑ j ∈ Finset.range (N + 1), y ^ (j * (j + 1) / 2 + 0 * j) * (1 - y ^ (j + 1)) =
      1 - y ^ ((N + 1) * (N + 2) / 2) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hexp : (N + 1) * (N + 2) / 2 + (N + 2) = (N + 2) * (N + 3) / 2 :=
        (tri_succ (N + 1)).symm
      simp only [zero_mul, add_zero, mul_sub, mul_one, ← pow_add, hexp]
      ring
  rw [htel]
  have hgt : N < (N + 1) * (N + 2) / 2 := by
    have h1 : 2 * ((N + 1) * (N + 2) / 2) = (N + 1) * (N + 2) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (N + 1))
    nlinarith
  have h0 : ModEq N (y ^ ((N + 1) * (N + 2) / 2) * 1) 0 := modEq_zero_of_y_pow_mul hgt 1
  simpa using (ModEq.refl 1).sub h0

private lemma F_rec_modEq (N k : ℕ) (hk : 1 ≤ k) :
    ModEq N (F N (k - 1)) ((1 + y ^ k) * F N k - y ^ (k + 2) * F N (k + 1)) := by
  have h1 : (1 + y ^ k) * F N k - y ^ (k + 2) * F N (k + 1) =
      F N k + (y ^ k * F N k - y ^ (k + 2) * F N (k + 1)) := by ring
  rw [h1]
  unfold F
  -- Split F N (k - 1) and F N k at j = 0, and split the shifted sums at j = N
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs =>
    arg 1
    rw [Finset.sum_range_succ']
  conv_rhs =>
    arg 2
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ]
  -- Match the j = 0 terms and the j = 0..N-1 sums!
  have hsum_eq :
      (∑ j ∈ Finset.range N, y ^ ((j + 1) * (j + 1 + 1) / 2 + k * (j + 1)) * (1 - y ^ (j + 1 + 1))) +
      ((∑ j ∈ Finset.range N, y ^ k * (y ^ (j * (j + 1) / 2 + k * j) * (1 - y ^ (j + 1)))) -
       (∑ j ∈ Finset.range N, y ^ (k + 2) * (y ^ (j * (j + 1) / 2 + (k + 1) * j) * (1 - y ^ (j + 1))))) =
      ∑ j ∈ Finset.range N, y ^ ((j + 1) * (j + 1 + 1) / 2 + (k - 1) * (j + 1)) * (1 - y ^ (j + 1 + 1)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have htri : (j + 1) * (j + 1 + 1) / 2 = j * (j + 1) / 2 + (j + 1) := tri_succ j
    set B : ℕ := (j + 1) * (j + 1 + 1) / 2 + (k - 1) * (j + 1)
    have he1 : (j + 1) * (j + 1 + 1) / 2 + k * (j + 1) = B + (j + 1) := by
      simp only [B]; zify [hk]; ring
    have he2 : k + (j * (j + 1) / 2 + k * j) = B := by
      simp only [B, htri]; zify [hk]; ring
    have he3 : (k + 2) + (j * (j + 1) / 2 + (k + 1) * j) = B + (j + 2) := by
      simp only [B, htri]; zify [hk]; ring
    have ht1 : y ^ ((j + 1) * (j + 1 + 1) / 2 + k * (j + 1)) = y ^ B * y ^ (j + 1) := by
      rw [he1, pow_add]
    have ht2 : y ^ k * (y ^ (j * (j + 1) / 2 + k * j) * (1 - y ^ (j + 1))) =
        y ^ B * (1 - y ^ (j + 1)) := by
      rw [← mul_assoc, ← pow_add, he2]
    have ht3 : y ^ (k + 2) * (y ^ (j * (j + 1) / 2 + (k + 1) * j) * (1 - y ^ (j + 1))) =
        y ^ B * (y ^ (j + 1) * y) * (1 - y ^ (j + 1)) := by
      rw [← mul_assoc, ← pow_add, he3, pow_add, pow_succ]
    have hpow3 : y ^ (j + 1 + 1) = y ^ (j + 1) * y := by rw [pow_succ]
    rw [ht1, ht2, ht3, hpow3]
    ring
  have htail1 : ModEq N (y ^ k * (y ^ (N * (N + 1) / 2 + k * N) * (1 - y ^ (N + 1)))) 0 := by
    rw [← mul_assoc, ← pow_add]
    refine modEq_zero_of_y_pow_mul ?_ _
    have := tri_ge N
    omega
  have htail2 : ModEq N (y ^ (k + 2) * (y ^ (N * (N + 1) / 2 + (k + 1) * N) * (1 - y ^ (N + 1)))) 0 := by
    rw [← mul_assoc, ← pow_add]
    refine modEq_zero_of_y_pow_mul ?_ _
    have := tri_ge N
    omega
  have hrearr :
      ((∑ j ∈ Finset.range N, y ^ ((j + 1) * (j + 1 + 1) / 2 + k * (j + 1)) * (1 - y ^ (j + 1 + 1))) +
        y ^ (0 * (0 + 1) / 2 + k * 0) * (1 - y ^ (0 + 1))) +
      (((∑ j ∈ Finset.range N, y ^ k * (y ^ (j * (j + 1) / 2 + k * j) * (1 - y ^ (j + 1)))) +
          y ^ k * (y ^ (N * (N + 1) / 2 + k * N) * (1 - y ^ (N + 1)))) -
       ((∑ j ∈ Finset.range N, y ^ (k + 2) * (y ^ (j * (j + 1) / 2 + (k + 1) * j) * (1 - y ^ (j + 1)))) +
          y ^ (k + 2) * (y ^ (N * (N + 1) / 2 + (k + 1) * N) * (1 - y ^ (N + 1))))) =
      ((∑ j ∈ Finset.range N, y ^ ((j + 1) * (j + 1 + 1) / 2 + (k - 1) * (j + 1)) * (1 - y ^ (j + 1 + 1))) +
        y ^ (0 * (0 + 1) / 2 + (k - 1) * 0) * (1 - y ^ (0 + 1))) +
      (y ^ k * (y ^ (N * (N + 1) / 2 + k * N) * (1 - y ^ (N + 1))) -
       y ^ (k + 2) * (y ^ (N * (N + 1) / 2 + (k + 1) * N) * (1 - y ^ (N + 1)))) := by
    rw [← hsum_eq]
    simp only [mul_zero, add_zero]
    ring
  rw [hrearr]
  have h0 := (ModEq.refl
    ((∑ j ∈ Finset.range N, y ^ ((j + 1) * (j + 1 + 1) / 2 + (k - 1) * (j + 1)) * (1 - y ^ (j + 1 + 1))) +
      y ^ (0 * (0 + 1) / 2 + (k - 1) * 0) * (1 - y ^ (0 + 1)))).add (htail1.sub htail2)
  rw [sub_self, add_zero] at h0
  exact h0.symm

private lemma constantCoeff_q (k d : ℕ) (hk : 1 ≤ k) : constantCoeff (q k d) = 1 := by
  induction d generalizing k with
  | zero => simp [q]
  | succ d ih =>
    simp only [q]
    have hy : (-X : PowerSeries ℚ) = y := rfl
    rw [hy, map_sub, map_add, map_one, map_mul, constantCoeff_y_pow hk, constantCoeff_y_pow (by omega),
      add_zero, zero_mul, sub_zero]

private lemma q_mul_F_modEq (N d k : ℕ) (hk : 1 ≤ k) (hbound : k + d ≤ N + 1) :
    ModEq (k + d - 1) (q k d * F N k) (F N (k - 1)) := by
  induction d generalizing k with
  | zero =>
    simp only [q, one_mul, add_zero]
    unfold F
    conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ']
    have h0 : y ^ (0 * (0 + 1) / 2 + k * 0) * (1 - y ^ (0 + 1)) =
        y ^ (0 * (0 + 1) / 2 + (k - 1) * 0) * (1 - y ^ (0 + 1)) := by simp
    have hL : ModEq (k - 1) (∑ j ∈ Finset.range N,
        y ^ ((j + 1) * (j + 1 + 1) / 2 + k * (j + 1)) * (1 - y ^ (j + 1 + 1))) 0 := by
      have : (0 : PowerSeries ℚ) = ∑ _j ∈ Finset.range N, (0 : PowerSeries ℚ) := by simp
      rw [this]
      refine ModEq.sum _ _ _ fun j _ => modEq_zero_of_y_pow_mul (by have := tri_ge (j + 1); have : k ≤ k * (j + 1) := Nat.le_mul_of_pos_right k (by omega); omega) _
    have hR : ModEq (k - 1) (∑ j ∈ Finset.range N,
        y ^ ((j + 1) * (j + 1 + 1) / 2 + (k - 1) * (j + 1)) * (1 - y ^ (j + 1 + 1))) 0 := by
      have : (0 : PowerSeries ℚ) = ∑ _j ∈ Finset.range N, (0 : PowerSeries ℚ) := by simp
      rw [this]
      refine ModEq.sum _ _ _ fun j _ => ?_
      have hgt : k - 1 < (j + 1) * (j + 1 + 1) / 2 + (k - 1) * (j + 1) := by
        have := tri_ge (j + 1)
        nlinarith
      exact modEq_zero_of_y_pow_mul hgt _
    rw [h0]
    exact (hL.add (ModEq.refl _)).trans (hR.add (ModEq.refl _)).symm
  | succ d ih =>
    have hih := ih (k + 1) (by omega) (by omega)
    have hdeg : k + 1 + d - 1 = k + (d + 1) - 1 := by omega
    rw [hdeg, Nat.add_sub_cancel] at hih
    have hq_unit : constantCoeff (q (k + 1) d) ≠ 0 := by
      rw [constantCoeff_q (k + 1) d (by omega)]; norm_num
    have hinv : ModEq (k + (d + 1) - 1) (F N (k + 1)) ((q (k + 1) d)⁻¹ * F N k) :=
      ModEq.inv_of_mul hq_unit hih
    simp only [q]
    have hy : (-X : PowerSeries ℚ) = y := rfl
    rw [hy, sub_mul, mul_assoc]
    have h1 := (ModEq.refl ((1 + y ^ k) * F N k)).sub ((ModEq.refl (y ^ (k + 2))).mul hinv.symm)
    have hrec := (F_rec_modEq N k hk).of_le (M := k + (d + 1) - 1) (by omega)
    exact h1.trans hrec.symm

private lemma q0_sub_one_modEq (N : ℕ) :
    ModEq N (q 0 (N + 1) - 1) ((1 - y) * ∑ j ∈ Finset.range (N + 2), y ^ (j * (j + 1) / 2)) := by
  have hq1 := q_mul_F_modEq N N 1 (by omega) (by omega)
  simp only [Nat.add_sub_cancel_left, Nat.sub_self] at hq1
  have hq1_u : constantCoeff (q 1 N) ≠ 0 := by
    rw [constantCoeff_q 1 N (by omega)]; norm_num
  have hinv : ModEq N (F N 1) ((q 1 N)⁻¹ * 1) :=
    ModEq.inv_of_mul hq1_u (hq1.trans (F_zero_modEq N))
  rw [mul_one] at hinv
  have hq0 : q 0 (N + 1) - 1 = 1 - y ^ 2 * (q 1 N)⁻¹ := by
    simp only [q, pow_zero, zero_add]
    have hy : (-X : PowerSeries ℚ) = y := rfl
    rw [hy]; ring
  rw [hq0]
  have hstep1 : ModEq N (1 - y ^ 2 * (q 1 N)⁻¹) (1 - y ^ 2 * F N 1) :=
    (ModEq.refl 1).sub ((ModEq.refl (y ^ 2)).mul hinv.symm)
  -- Exact algebraic identity: 1 - y^2 * F N 1 = (1 - y) * ∑_{j=0}^{N+1} y^(j(j+1)/2) + y^((N+2)(N+3)/2)
  have halg : ∀ M : ℕ, 1 - y ^ 2 * F M 1 =
      (1 - y) * (∑ j ∈ Finset.range (M + 2), y ^ (j * (j + 1) / 2)) + y ^ ((M + 2) * (M + 3) / 2) := by
    intro M
    unfold F
    induction M with
    | zero =>
      simp [Finset.sum_range_succ]
      ring
    | succ M ih =>
      conv_lhs => rw [Finset.sum_range_succ, mul_add, sub_add_eq_sub_sub, ih]
      conv_rhs => rw [Finset.sum_range_succ, mul_add]
      have h1 : 2 + ((M + 1) * (M + 2) / 2 + 1 * (M + 1)) = (M + 2) * (M + 3) / 2 + 1 := by
        have hts := tri_succ (M + 1)
        rw [show M + 1 + 1 = M + 2 by omega, show M + 1 + 2 = M + 3 by omega] at hts
        omega
      have h2 : (M + 2) * (M + 3) / 2 + 1 + (M + 2) = (M + 3) * (M + 4) / 2 := by
        have hts := tri_succ (M + 2)
        rw [show M + 2 + 1 = M + 3 by omega, show M + 2 + 2 = M + 4 by omega] at hts
        omega
      have hsub : y ^ 2 * (y ^ ((M + 1) * (M + 2) / 2 + 1 * (M + 1)) * (1 - y ^ (M + 2))) =
          y ^ ((M + 2) * (M + 3) / 2) * y - y ^ ((M + 3) * (M + 4) / 2) := by
        rw [← mul_assoc, ← pow_add, h1, mul_sub, mul_one, ← pow_add, h2, pow_succ]
      rw [hsub]
      ring
  have htail : ModEq N (y ^ ((N + 2) * (N + 3) / 2)) 0 := by
    have hgt : N < (N + 2) * (N + 3) / 2 := by
      have htg := tri_ge (N + 2)
      rw [show N + 2 + 1 = N + 3 by omega] at htg
      omega
    simpa using modEq_zero_of_y_pow_mul hgt 1
  have hstep2 : ModEq N (1 - y ^ 2 * F N 1) ((1 - y) * ∑ j ∈ Finset.range (N + 2), y ^ (j * (j + 1) / 2)) := by
    rw [halg N]
    have h0 := (ModEq.refl ((1 - y) * ∑ j ∈ Finset.range (N + 2), y ^ (j * (j + 1) / 2))).add htail
    rwa [add_zero] at h0
  exact hstep1.trans hstep2

private lemma solve : ∀ n : ℕ, (a n : ℚ) = coeff n ((q 0 (n + 1) - 1)⁻¹) := by
  intro n
  set K : ℕ := 4 * n + 4
  -- 1. (∏ m ∈ range K, (1 - y^(2m+2))) * W (2*K + 1) = ∏ m ∈ range K, (1 - y^(2m+3))
  have hW := W_prod_eq K
  -- 2. Multiply by (1 - y):
  have hW1 : (1 - y) * (∏ m ∈ Finset.range K, (1 - y ^ (2 * m + 2))) * W (2 * K + 1) =
      ∏ m ∈ Finset.range (K + 1), (1 - y ^ (2 * m + 1)) := by
    conv_rhs => rw [Finset.prod_range_succ']
    simp only [mul_zero, zero_add, pow_one]
    calc (1 - y) * (∏ m ∈ Finset.range K, (1 - y ^ (2 * m + 2))) * W (2 * K + 1)
        = (1 - y) * ((∏ m ∈ Finset.range K, (1 - y ^ (2 * m + 2))) * W (2 * K + 1)) := by ring
      _ = (1 - y) * (∏ m ∈ Finset.range K, (1 - y ^ (2 * m + 3))) := by rw [hW]
      _ = (∏ m ∈ Finset.range K, (1 - y ^ (2 * (m + 1) + 1))) * (1 - y) := by
          rw [mul_comm]
          congr 1
  -- 3. Drop the last factor (1 - y^(2K+1)) mod X^(n+1):
  have hW2 : ModEq n
      ((1 - y) * (∏ m ∈ Finset.range K, (1 - y ^ (2 * m + 2))) * W (2 * K + 1))
      (∏ m ∈ Finset.range K, (1 - y ^ (2 * m + 1))) := by
    rw [hW1, Finset.prod_range_succ]
    have hlast : ModEq n (1 - y ^ (2 * K + 1)) 1 := by
      have h0 : ModEq n (y ^ (2 * K + 1) * 1) 0 := modEq_zero_of_y_pow_mul (by omega) 1
      simpa using (ModEq.refl 1).sub h0
    simpa using (ModEq.refl _).mul hlast
  -- 4. Multiply hW2 by ∑ j ∈ range (n+2), y^(j(j+1)/2) and apply gauss_identity_modEq n!
  have hG := gauss_identity_modEq n
  have hprod_eq : ModEq n
      ((∏ m ∈ Finset.range K, (1 - y ^ (2 * m + 2))) *
        (((1 - y) * ∑ j ∈ Finset.range (n + 2), y ^ (j * (j + 1) / 2)) * W (2 * K + 1)))
      ((∏ m ∈ Finset.range K, (1 - y ^ (2 * m + 2))) * 1) := by
    rw [mul_one]
    have hL : (∏ m ∈ Finset.range K, (1 - y ^ (2 * m + 2))) *
          (((1 - y) * ∑ j ∈ Finset.range (n + 2), y ^ (j * (j + 1) / 2)) * W (2 * K + 1)) =
        ((1 - y) * (∏ m ∈ Finset.range K, (1 - y ^ (2 * m + 2))) * W (2 * K + 1)) *
          (∑ j ∈ Finset.range (n + 2), y ^ (j * (j + 1) / 2)) := by ring
    rw [hL]
    exact (hW2.mul (ModEq.refl _)).trans hG
  -- Cancel unit ∏ m ∈ range K, (1 - y^(2m+2))
  have hunit_P : constantCoeff (∏ m ∈ Finset.range K, (1 - y ^ (2 * m + 2))) ≠ 0 := by
    rw [map_prod]
    have : ∏ m ∈ Finset.range K, constantCoeff (1 - y ^ (2 * m + 2)) = 1 := by
      refine Finset.prod_eq_one fun m _ => ?_
      rw [map_sub, map_one, constantCoeff_y_pow (by omega), sub_zero]
    rw [this]; norm_num
  have hinv_W : ModEq n (((1 - y) * ∑ j ∈ Finset.range (n + 2), y ^ (j * (j + 1) / 2)) * W (2 * K + 1)) 1 :=
    ModEq.cancel_unit hunit_P hprod_eq
  -- Replace (1 - y) * ∑ ... by (q 0 (n + 1) - 1)
  have hq0_mul : ModEq n ((q 0 (n + 1) - 1) * W (2 * K + 1)) 1 :=
    ((q0_sub_one_modEq n).mul (ModEq.refl (W (2 * K + 1)))).trans hinv_W
  -- Cancel unit (q 0 (n + 1) - 1)
  have hq0_u : constantCoeff (q 0 (n + 1) - 1) ≠ 0 := by
    have h0 := (q0_sub_one_modEq n) 0 (Nat.zero_le n)
    rw [coeff_zero_eq_constantCoeff] at h0
    rw [h0, map_mul, map_sub, map_one, constantCoeff_y, sub_zero, one_mul, Finset.sum_range_succ', map_add]
    have hrest : constantCoeff (∑ j ∈ Finset.range (n + 1), y ^ ((j + 1) * (j + 1 + 1) / 2)) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      refine constantCoeff_y_pow ?_
      have := tri_ge (j + 1); omega
    simp [hrest]
  have hW_eq : ModEq n (W (2 * K + 1)) ((q 0 (n + 1) - 1)⁻¹) := by
    have := ModEq.inv_of_mul hq0_u hq0_mul
    rwa [mul_one] at this
  have hcoeff := hW_eq n (le_refl n)
  simp only [W, coeff_mk] at hcoeff
  rw [a, ← ways_stable (k := 2 * K + 1) (n := n) (by omega), hcoeff]

end OMA.A059777Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a059777.main :=
  OMA.A059777Proof.solve
