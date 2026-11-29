import OMAStatements.S_oeis_a262082
import Mathlib

/-!
# Proof of OEIS A262082

We prove both conjectured coefficient formulas for the power series `P(n, x)` satisfying
`P = 1 + X * P ^ n + X ^ 2 * P ^ (2 * n) + X ^ 3 * P ^ (3 * n)` in `PowerSeries ℚ`.

Let `Φ = 1 + X + X ^ 2 + X ^ 3 = (1 + X) ^ 3 - 2 * X * (1 + X)`.
1. Expanding `Φ ^ N` via the binomial theorem gives the double-binomial sum for `coeff k (Φ ^ N)`.
2. Setting `A = Φ ^ n`, `B = A⁻¹`, and `G = X * B`, substitution of `G` into the functional
   equation shows `P.subst G = Φ` by uniqueness of solutions, hence `(P ^ m).subst G = Φ ^ m`.
3. Applying elementary Lagrange inversion in `PowerSeries ℚ` yields
   `coeff k (P ^ m) = m / (n * k + m) * coeff k (Φ ^ (n * k + m)) = B m n k`
   for all `n ≥ 0`, `m > 0`, `k ≥ 0`, which gives both conjuncts immediately.
-/

namespace OMA.P_oeis_a262082

open PowerSeries OMA.S_oeis_a262082

private noncomputable def Φ : PowerSeries ℚ := 1 + X + X ^ 2 + X ^ 3

private lemma coeff_X_pow_mul_lt {R : Type*} [CommSemiring R] (k m : ℕ) (h : m < k)
    (F : PowerSeries R) : coeff m (X ^ k * F) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

private lemma coeff_one_add_X_pow (M k : ℕ) :
    coeff k ((1 + X : PowerSeries ℚ) ^ M) = (M.choose k : ℚ) := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, map_sum]
  have hterm : ∀ j ∈ Finset.range (M + 1),
      coeff k (X ^ j * (M.choose j : PowerSeries ℚ)) = if j = k then (M.choose k : ℚ) else 0 := by
    intro j _
    rw [show (M.choose j : PowerSeries ℚ) = C (M.choose j : ℚ) from (map_natCast C _).symm,
      coeff_X_pow_mul']
    by_cases hjk : j = k
    · subst hjk
      simp [coeff_zero_eq_constantCoeff]
    · rw [if_neg hjk]
      split_ifs with hle
      · rw [coeff_C, if_neg (by omega)]
      · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (M + 1)) k]
  by_cases hk : k ≤ M
  · rw [if_pos (Finset.mem_range.mpr (by omega))]
  · rw [if_neg (by simp [hk]), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private lemma coeff_Phi_pow (N k : ℕ) :
    coeff k (Φ ^ N) = ∑ j ∈ Finset.range (k + 1),
      (-2 : ℚ) ^ j * (N.choose j : ℚ) * ((3 * N - 2 * j).choose (k - j) : ℚ) := by
  have hΦ : Φ = C (-2 : ℚ) * X * (1 + X) + (1 + X) ^ 3 := by
    unfold Φ
    have h2 : C (-2 : ℚ) = (-2 : PowerSeries ℚ) := by
      rw [map_neg, map_ofNat]
    rw [h2]
    ring
  rw [hΦ, add_pow, map_sum]
  have hterm : ∀ j ∈ Finset.range (N + 1),
      coeff k ((C (-2 : ℚ) * X * (1 + X)) ^ j * ((1 + X) ^ 3) ^ (N - j) *
        (N.choose j : PowerSeries ℚ)) =
      if j ≤ k then (-2 : ℚ) ^ j * (N.choose j : ℚ) * ((3 * N - 2 * j).choose (k - j) : ℚ)
      else 0 := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : j + 3 * (N - j) = 3 * N - 2 * j := by omega
    have hrew : (C (-2 : ℚ) * X * (1 + X)) ^ j * ((1 + X) ^ 3) ^ (N - j) *
        (N.choose j : PowerSeries ℚ) =
        C ((-2 : ℚ) ^ j * (N.choose j : ℚ)) * (X ^ j * (1 + X) ^ (3 * N - 2 * j)) := by
      rw [show (N.choose j : PowerSeries ℚ) = C (N.choose j : ℚ) from (map_natCast C _).symm,
        map_mul, map_pow, ← pow_mul, mul_pow, mul_pow]
      calc (C (-2 : ℚ) ^ j * X ^ j * (1 + X) ^ j) * (1 + X) ^ (3 * (N - j)) * C (N.choose j : ℚ)
          = C (-2 : ℚ) ^ j * C (N.choose j : ℚ) * (X ^ j * ((1 + X) ^ j * (1 + X) ^ (3 * (N - j)))) := by ring
        _ = C (-2 : ℚ) ^ j * C (N.choose j : ℚ) * (X ^ j * (1 + X) ^ (3 * N - 2 * j)) := by
            rw [← pow_add, hexp]
    rw [hrew, coeff_C_mul, coeff_X_pow_mul']
    split_ifs with hjk
    · rw [coeff_one_add_X_pow]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm]
  have h1 : ∑ j ∈ Finset.range (N + 1),
      (if j ≤ k then (-2 : ℚ) ^ j * (N.choose j : ℚ) * ((3 * N - 2 * j).choose (k - j) : ℚ) else 0) =
      ∑ j ∈ Finset.range (max N k + 1),
      (if j ≤ k then (-2 : ℚ) ^ j * (N.choose j : ℚ) * ((3 * N - 2 * j).choose (k - j) : ℚ) else 0) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    simp only [Finset.mem_range, not_lt] at hj
    split_ifs
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]
    · rfl
  have h2 : ∑ j ∈ Finset.range (k + 1),
      (-2 : ℚ) ^ j * (N.choose j : ℚ) * ((3 * N - 2 * j).choose (k - j) : ℚ) =
      ∑ j ∈ Finset.range (max N k + 1),
      (if j ≤ k then (-2 : ℚ) ^ j * (N.choose j : ℚ) * ((3 * N - 2 * j).choose (k - j) : ℚ) else 0) := by
    have h2a : ∑ j ∈ Finset.range (k + 1),
        (-2 : ℚ) ^ j * (N.choose j : ℚ) * ((3 * N - 2 * j).choose (k - j) : ℚ) =
        ∑ j ∈ Finset.range (k + 1),
        (if j ≤ k then (-2 : ℚ) ^ j * (N.choose j : ℚ) * ((3 * N - 2 * j).choose (k - j) : ℚ) else 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    rw [h2a]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    simp only [Finset.mem_range, not_lt] at hj
    rw [if_neg (by omega)]
  rw [h1, h2]

private lemma coeff_lagrange_vanish (A : PowerSeries ℚ) (r : ℕ) (hr : 1 ≤ r) :
    coeff r (A ^ (r - 1) * (A - X * derivative ℚ A)) = 0 := by
  have hpow : A ^ (r - 1) * A = A ^ r := by
    rw [← pow_succ, show r - 1 + 1 = r by omega]
  have hd : derivative ℚ (A ^ r) = (r : PowerSeries ℚ) * A ^ (r - 1) * derivative ℚ A :=
    derivative_pow A r
  have hmul : (r : PowerSeries ℚ) * (A ^ (r - 1) * (A - X * derivative ℚ A)) =
      (r : PowerSeries ℚ) * A ^ r - X * derivative ℚ (A ^ r) := by
    rw [mul_sub, hpow, mul_sub, hd]; ring
  have hc := congr_arg (coeff r) hmul
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL : coeff r ((r : PowerSeries ℚ) * (A ^ (r - 1) * (A - X * derivative ℚ A))) =
      (r : ℚ) * coeff r (A ^ (r - 1) * (A - X * derivative ℚ A)) := by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  have hR1 : coeff r ((r : PowerSeries ℚ) * A ^ r) = (r : ℚ) * coeff r (A ^ r) := by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  have hR2 : coeff r (X * derivative ℚ (A ^ r)) = (r : ℚ) * coeff r (A ^ r) := by
    cases r with
    | zero => omega
    | succ m =>
      rw [coeff_succ_X_mul, coeff_derivative]
      push_cast; ring
  rw [hL, map_sub, hR1, hR2, sub_self] at hc
  exact (mul_eq_zero.mp hc).resolve_left hr_ne

private lemma lagrange_inversion_gen (A B Ψ : PowerSeries ℚ) (hAB : A * B = 1)
    (hA0 : coeff 0 A = 1) (f : ℕ → ℚ)
    (hFG : ∀ t : ℕ, ∑ k ∈ Finset.range (t + 1), f k * coeff t ((X * B) ^ k) = coeff t Ψ) :
    ∀ k : ℕ, 1 ≤ k → (k : ℚ) * f k = coeff (k - 1) (derivative ℚ Ψ * A ^ k) := by
  set G : PowerSeries ℚ := X * B
  intro k hk
  let H : PowerSeries ℚ := ∑ j ∈ Finset.range (k + 1), C (f j) * G ^ j
  have hH_agree : ∀ t : ℕ, t ≤ k → coeff t H = coeff t Ψ := by
    intro t ht
    simp only [H, map_sum, coeff_C_mul]
    have hsub : ∑ j ∈ Finset.range (k + 1), f j * coeff t (G ^ j) =
        ∑ j ∈ Finset.range (t + 1), f j * coeff t (G ^ j) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
      simp only [Finset.mem_range, not_lt] at hj
      have h0 : coeff t (G ^ j) = 0 := by
        rw [show G ^ j = X ^ j * B ^ j by simp [G, mul_pow]]
        exact coeff_X_pow_mul_lt j t (by omega) (B ^ j)
      rw [h0, mul_zero]
    rw [hsub]
    exact hFG t
  have hdH_agree : ∀ t : ℕ, t < k → coeff t (derivative ℚ H) = coeff t (derivative ℚ Ψ) := by
    intro t ht
    rw [coeff_derivative, coeff_derivative, hH_agree (t + 1) (by omega)]
  have hmul_rhs : coeff (k - 1) (derivative ℚ H * A ^ k) =
      coeff (k - 1) (derivative ℚ Ψ * A ^ k) := by
    rw [coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (f := fun i j => coeff i (derivative ℚ H) * coeff j (A ^ k)),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (f := fun i j => coeff i (derivative ℚ Ψ) * coeff j (A ^ k))]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hdH_agree i (by omega)]
  have hdH : derivative ℚ H =
      ∑ j ∈ Finset.range (k + 1), C ((j : ℚ) * f j) * G ^ (j - 1) * derivative ℚ G := by
    simp only [H, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, derivative_pow, smul_eq_mul]
    have hCj : (j : PowerSeries ℚ) = C (j : ℚ) := (map_natCast _ j).symm
    rw [hCj, map_mul C (j : ℚ) (f j)]; ring
  have hG'_A2 : derivative ℚ G * A ^ 2 = A - X * derivative ℚ A := by
    have hdAB := congr_arg (derivative ℚ) hAB
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at hdAB
    have hdG : derivative ℚ G = B + X * derivative ℚ B := by
      simp only [G, Derivation.leibniz, smul_eq_mul, derivative_X, mul_one]; ring
    calc derivative ℚ G * A ^ 2
        = B * A ^ 2 + X * (A * (A * derivative ℚ B)) := by rw [hdG]; ring
      _ = (A * B) * A + X * (A * (A * derivative ℚ B)) := by ring
      _ = A + X * (A * (A * derivative ℚ B)) := by rw [hAB, one_mul]
      _ = A + X * (A * (-B * derivative ℚ A)) := by
            have : A * derivative ℚ B = -B * derivative ℚ A := by linear_combination hdAB
            rw [this]
      _ = A - X * ((A * B) * derivative ℚ A) := by ring
      _ = A - X * derivative ℚ A := by rw [hAB, one_mul]
  rw [hdH, Finset.sum_mul, map_sum] at hmul_rhs
  have hterm : ∀ j ∈ Finset.range (k + 1),
      coeff (k - 1) (C ((j : ℚ) * f j) * G ^ (j - 1) * derivative ℚ G * A ^ k) =
      if j = k then (k : ℚ) * f k else 0 := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hj0 : j = 0
    · subst hj0; simp [show (0 : ℕ) ≠ k by omega]
    · by_cases hjeq : j = k
      · subst hjeq
        simp only [↓reduceIte]
        have hrew : C ((j : ℚ) * f j) * G ^ (j - 1) * derivative ℚ G * A ^ j =
            C ((j : ℚ) * f j) *
              (X ^ (j - 1) * (B ^ (j - 1) * A ^ (j - 1)) * (derivative ℚ G * A)) := by
          have hAj : A ^ j = A ^ (j - 1) * A := by rw [← pow_succ, show j - 1 + 1 = j by omega]
          rw [hAj, show G ^ (j - 1) = X ^ (j - 1) * B ^ (j - 1) by simp [G, mul_pow]]; ring
        have hBA_pow : B ^ (j - 1) * A ^ (j - 1) = 1 := by
          rw [← mul_pow, mul_comm B A, hAB, one_pow]
        rw [hrew, hBA_pow, mul_one, coeff_C_mul, coeff_X_pow_mul']
        simp only [le_refl, ↓reduceIte, Nat.sub_self]
        have hGA0 : coeff 0 (derivative ℚ G * A) = 1 := by
          have h0 := congr_arg (coeff 0) hG'_A2
          simp only [pow_two, ← mul_assoc, coeff_zero_eq_constantCoeff, map_mul,
            map_sub, constantCoeff_X, zero_mul, sub_zero] at h0
          rw [coeff_zero_eq_constantCoeff] at hA0
          rw [hA0, mul_one] at h0
          rw [coeff_zero_eq_constantCoeff, map_mul, hA0]
          exact h0
        rw [hGA0, mul_one]
      · simp only [hjeq, ↓reduceIte]
        set r := k - j
        have hr : 1 ≤ r := by omega
        have hrew : C ((j : ℚ) * f j) * G ^ (j - 1) * derivative ℚ G * A ^ k =
            C ((j : ℚ) * f j) *
              (X ^ (j - 1) * (B ^ (j - 1) * A ^ (j - 1)) *
                (A ^ (r - 1) * (derivative ℚ G * A ^ 2))) := by
          have hAk : A ^ k = A ^ (j - 1) * A ^ (r - 1) * A ^ 2 := by
            rw [← pow_add, ← pow_add, show j - 1 + (r - 1) + 2 = k by omega]
          rw [hAk, show G ^ (j - 1) = X ^ (j - 1) * B ^ (j - 1) by simp [G, mul_pow]]; ring
        have hBA_pow : B ^ (j - 1) * A ^ (j - 1) = 1 := by
          rw [← mul_pow, mul_comm B A, hAB, one_pow]
        rw [hrew, hBA_pow, mul_one, hG'_A2, coeff_C_mul, coeff_X_pow_mul']
        simp only [show j - 1 ≤ k - 1 by omega, ↓reduceIte, show k - 1 - (j - 1) = r by omega]
        rw [coeff_lagrange_vanish A r hr, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (k + 1)) k] at hmul_rhs
  simp only [Finset.mem_range, Nat.lt_succ_self, ↓reduceIte] at hmul_rhs
  exact hmul_rhs

private lemma coeff_subst_X_mul_eq_sum (B f : PowerSeries ℚ) (t : ℕ) :
    coeff t (subst (X * B) f) =
      ∑ k ∈ Finset.range (t + 1), coeff k f * coeff t ((X * B) ^ k) := by
  have hg0 : constantCoeff (X * B) = 0 := by simp
  have hSub : HasSubst (X * B) := HasSubst.of_constantCoeff_zero hg0
  rw [coeff_subst' hSub]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  simp only [Function.mem_support, ne_eq] at hk
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  have h0 : coeff t ((X * B) ^ k) = 0 := by
    rw [mul_pow]
    exact coeff_X_pow_mul_lt k t (by omega) (B ^ k)
  exact hk (by rw [h0, mul_zero])

private lemma coeff_pow_eq_of_lt {Y₁ Y₂ : PowerSeries ℚ} {k : ℕ}
    (h : ∀ j < k, coeff j Y₁ = coeff j Y₂) :
    ∀ r : ℕ, ∀ j < k, coeff j (Y₁ ^ r) = coeff j (Y₂ ^ r) := by
  intro r
  induction r with
  | zero => intro j _; rfl
  | succ r ih =>
    intro j hj
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (f := fun a b => coeff a (Y₁ ^ r) * coeff b Y₁),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (f := fun a b => coeff a (Y₂ ^ r) * coeff b Y₂)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ih i (by omega), h (j - i) (by omega)]

private lemma coeff_mul_eq_of_const_zero {G S₁ S₂ : PowerSeries ℚ} {k : ℕ}
    (hG0 : constantCoeff G = 0) (hS : ∀ j < k, coeff j S₁ = coeff j S₂) :
    coeff k (G * S₁) = coeff k (G * S₂) := by
  rw [coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (f := fun a b => coeff a G * coeff b S₁),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (f := fun a b => coeff a G * coeff b S₂)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases hi0 : i = 0
  · rw [hi0, coeff_zero_eq_constantCoeff, hG0, zero_mul, zero_mul]
  · rw [hS (k - i) (by omega)]

private lemma func_eq_unique (n : ℕ) (G Y₁ Y₂ : PowerSeries ℚ) (hG0 : constantCoeff G = 0)
    (h₁ : Y₁ = 1 + G * Y₁ ^ n + G ^ 2 * Y₁ ^ (2 * n) + G ^ 3 * Y₁ ^ (3 * n))
    (h₂ : Y₂ = 1 + G * Y₂ ^ n + G ^ 2 * Y₂ ^ (2 * n) + G ^ 3 * Y₂ ^ (3 * n)) :
    Y₁ = Y₂ := by
  ext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hpow := coeff_pow_eq_of_lt ih
    have hG2 : constantCoeff (G ^ 2) = 0 := by rw [map_pow, hG0]; norm_num
    have hG3 : constantCoeff (G ^ 3) = 0 := by rw [map_pow, hG0]; norm_num
    have h1 := coeff_mul_eq_of_const_zero hG0 (hpow n)
    have h2 := coeff_mul_eq_of_const_zero hG2 (hpow (2 * n))
    have h3 := coeff_mul_eq_of_const_zero hG3 (hpow (3 * n))
    rw [h₁, h₂]
    simp only [map_add, h1, h2, h3]

private lemma coeff_P_pow (n m : ℕ) (hm : 0 < m) (P : PowerSeries ℚ)
    (hP : P = 1 + X * P ^ n + X ^ 2 * P ^ (2 * n) + X ^ 3 * P ^ (3 * n)) :
    ∀ k : ℕ, coeff k (P ^ m) = B m n k := by
  have hΦ0 : constantCoeff Φ = 1 := by
    unfold Φ
    simp only [map_add, map_one, map_pow, constantCoeff_X]
    norm_num
  set A : PowerSeries ℚ := Φ ^ n
  have hA0_const : constantCoeff A = 1 := by
    simp only [A, map_pow, hΦ0, one_pow]
  have hA0 : coeff 0 A = 1 := by
    rw [coeff_zero_eq_constantCoeff, hA0_const]
  set B_ser : PowerSeries ℚ := A⁻¹
  have hAB : A * B_ser = 1 := PowerSeries.mul_inv_cancel A (by rw [hA0_const]; exact one_ne_zero)
  set G : PowerSeries ℚ := X * B_ser
  have hG0 : constantCoeff G = 0 := by simp [G]
  have hSub : HasSubst G := HasSubst.of_constantCoeff_zero hG0
  have hGPhi : G * Φ ^ n = X := by
    calc G * Φ ^ n = X * (A * B_ser) := by simp only [G, A]; ring
      _ = X := by rw [hAB, mul_one]
  have hΦ_eq : Φ = 1 + G * Φ ^ n + G ^ 2 * Φ ^ (2 * n) + G ^ 3 * Φ ^ (3 * n) := by
    have h2 : G ^ 2 * Φ ^ (2 * n) = X ^ 2 := by
      rw [show Φ ^ (2 * n) = (Φ ^ n) ^ 2 by rw [← pow_mul, mul_comm], ← mul_pow, hGPhi]
    have h3 : G ^ 3 * Φ ^ (3 * n) = X ^ 3 := by
      rw [show Φ ^ (3 * n) = (Φ ^ n) ^ 3 by rw [← pow_mul, mul_comm], ← mul_pow, hGPhi]
    rw [hGPhi, h2, h3]; rfl
  have hQ_eq : subst G P = 1 + G * (subst G P) ^ n + G ^ 2 * (subst G P) ^ (2 * n) +
      G ^ 3 * (subst G P) ^ (3 * n) := by
    have hs := congr_arg (subst G) hP
    have h1 : subst G (1 : PowerSeries ℚ) = 1 := by
      change subst G (C 1) = 1
      rw [subst_C]; rfl
    rw [subst_add hSub, subst_add hSub, subst_add hSub, h1,
      subst_mul hSub, subst_mul hSub, subst_mul hSub,
      subst_pow hSub, subst_pow hSub, subst_pow hSub, subst_pow hSub, subst_pow hSub,
      subst_X hSub] at hs
    exact hs
  have hsubst_P : subst G P = Φ := func_eq_unique n G (subst G P) Φ hG0 hQ_eq hΦ_eq
  have hsubst_Pm : subst G (P ^ m) = Φ ^ m := by
    rw [subst_pow hSub, hsubst_P]
  have hFG : ∀ t : ℕ, ∑ j ∈ Finset.range (t + 1),
      coeff j (P ^ m) * coeff t ((X * B_ser) ^ j) = coeff t (Φ ^ m) := by
    intro t
    rw [← coeff_subst_X_mul_eq_sum B_ser (P ^ m) t]
    exact congr_arg (coeff t) hsubst_Pm
  intro k
  by_cases hk0 : k = 0
  · subst hk0
    have hP0 : constantCoeff P = 1 := by
      have h0 := congr_arg constantCoeff hP
      simp only [map_add, map_one, map_mul, map_pow, constantCoeff_X, zero_mul] at h0
      simpa using h0
    rw [coeff_zero_eq_constantCoeff, map_pow, hP0, one_pow]
    unfold B
    simp only [zero_add, Nat.sub_zero, Finset.range_one, Finset.sum_singleton,
      pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, mul_zero]
    have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (div_self hm_ne).symm
  · have hlag := lagrange_inversion_gen A B_ser (Φ ^ m) hAB hA0 (fun j => coeff j (P ^ m)) hFG k (by omega)
    have hAk : A ^ k = Φ ^ (n * k) := by
      simp only [A, ← pow_mul]
    rw [hAk] at hlag
    have hd_rel : ((n * k + m : ℕ) : PowerSeries ℚ) * (derivative ℚ (Φ ^ m) * Φ ^ (n * k)) =
        (m : PowerSeries ℚ) * derivative ℚ (Φ ^ (n * k + m)) := by
      rw [derivative_pow Φ m, derivative_pow Φ (n * k + m)]
      have hpow : Φ ^ (m - 1) * Φ ^ (n * k) = Φ ^ (n * k + m - 1) := by
        rw [← pow_add, show m - 1 + n * k = n * k + m - 1 by omega]
      calc ((n * k + m : ℕ) : PowerSeries ℚ) * ((m : PowerSeries ℚ) * Φ ^ (m - 1) * derivative ℚ Φ * Φ ^ (n * k))
          = (m : PowerSeries ℚ) * (((n * k + m : ℕ) : PowerSeries ℚ) * (Φ ^ (m - 1) * Φ ^ (n * k)) * derivative ℚ Φ) := by ring
        _ = (m : PowerSeries ℚ) * (((n * k + m : ℕ) : PowerSeries ℚ) * Φ ^ (n * k + m - 1) * derivative ℚ Φ) := by rw [hpow]
    have hcoeff_rel := congr_arg (coeff (k - 1)) hd_rel
    have hL : coeff (k - 1) (((n * k + m : ℕ) : PowerSeries ℚ) * (derivative ℚ (Φ ^ m) * Φ ^ (n * k))) =
        ((n * k + m : ℕ) : ℚ) * coeff (k - 1) (derivative ℚ (Φ ^ m) * Φ ^ (n * k)) := by
      rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    have hR : coeff (k - 1) ((m : PowerSeries ℚ) * derivative ℚ (Φ ^ (n * k + m))) =
        (m : ℚ) * ((k : ℚ) * coeff k (Φ ^ (n * k + m))) := by
      rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, coeff_derivative]
      have hk1 : k - 1 + 1 = k := by omega
      have hk_cast : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by exact_mod_cast hk1
      rw [hk1, hk_cast]; ring
    rw [hL, hR, ← hlag] at hcoeff_rel
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    have hden_ne : ((n * k + m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmain : coeff k (P ^ m) = (m : ℚ) / ((n * k + m : ℕ) : ℚ) * coeff k (Φ ^ (n * k + m)) := by
      have h1 : ((n * k + m : ℕ) : ℚ) * coeff k (P ^ m) = (m : ℚ) * coeff k (Φ ^ (n * k + m)) := by
        apply mul_right_cancel₀ hk_ne
        linarith
      field_simp [hden_ne]
      linarith
    rw [hmain, coeff_Phi_pow (n * k + m) k]
    unfold B
    have h3 : 3 * (n * k + m) = 3 * n * k + 3 * m := by ring
    rw [h3]
    push_cast
    rfl

end OMA.P_oeis_a262082

open PowerSeries OMA.S_oeis_a262082 in
theorem OMA.solution : type_of% @OMA.S_oeis_a262082.main := by
  intro n P hP
  refine ⟨fun k => ?_, fun _ m hm k => OMA.P_oeis_a262082.coeff_P_pow n m hm P hP k⟩
  have h1 := OMA.P_oeis_a262082.coeff_P_pow n 1 Nat.one_pos P hP k
  rw [pow_one] at h1
  rw [h1]
  unfold B
  push_cast
  rfl
