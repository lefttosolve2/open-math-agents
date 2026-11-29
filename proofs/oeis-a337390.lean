import OMAStatements.S_oeis_a337390
import Mathlib

/-!
# Proof of OEIS A337390 (Bala's conjecture)

We prove that for every natural number `n`,
`a n = [x^n] ((1 + x^2) * (1 + x)^2 / (1 - x)^2)^n` and equals the double binomial sum.

The proof proceeds in four steps inside `PowerSeries ℚ`:
1. Expanding `F ^ n` via the negative binomial series yields the double sum directly.
2. Any `H : PowerSeries ℚ` with `constantCoeff H = 1` solving
   `R2 ^ 2 * H ^ 4 - (1 - 2 * X) * R2 * H ^ 2 + 2 * X = 0` (where `R2 = 1 - 12 * X + 4 * X ^ 2`)
   is unique.
3. For `B := mk (fun n => coeff n (F ^ n))` and `K := X * F⁻¹`, a residue argument shows
   `B.subst K * (F * derivative ℚ K) = 1`, which turns the quartic after substituting `K` into a
   polynomial identity in `X`.
4. For `A := mk (fun n => (a n : ℚ))` and `Y := (1 / 2 : ℚ) • X ^ 2`, expressing `A.subst Y` as
   the even part of `(1 - X)⁻¹ * Cbin.subst ((1 / 2 : ℚ) • (X ^ 2 * ((1 - X) ^ 2)⁻¹))` (where
   `Cbin` is the central binomial generating function) shows `A` satisfies the exact same quartic.
-/

namespace OMA.A337390Proof

open OMA.S_oeis_a337390 PowerSeries

private lemma ps_mul_inv_cancel {f : PowerSeries ℚ} (hf : constantCoeff f ≠ 0) :
    f * f⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel f hf

private lemma ps_inv_mul_cancel {f : PowerSeries ℚ} (hf : constantCoeff f ≠ 0) :
    f⁻¹ * f = 1 := by
  rw [mul_comm]
  exact ps_mul_inv_cancel hf

private lemma ps_inv_eq_of_mul_eq_one {f g : PowerSeries ℚ} (h : f * g = 1) :
    f⁻¹ = g := by
  have hf : constantCoeff f ≠ 0 := by
    intro h0
    have := congr_arg constantCoeff h
    simp [h0] at this
  calc f⁻¹ = f⁻¹ * (f * g) := by rw [h, mul_one]
    _ = (f⁻¹ * f) * g := by rw [mul_assoc]
    _ = g := by rw [ps_inv_mul_cancel hf, one_mul]

private lemma ps_inv_pow {f : PowerSeries ℚ} (hf : constantCoeff f ≠ 0) (n : ℕ) :
    f⁻¹ ^ n = (f ^ n)⁻¹ := by
  symm
  apply ps_inv_eq_of_mul_eq_one
  rw [← mul_pow, ps_mul_inv_cancel hf, one_pow]

private lemma coeff_X_mul_succ (n : ℕ) (f : PowerSeries ℚ) :
    coeff (n + 1) (X * f) = coeff n f := by
  simp

private lemma one_sub_X_pow_mul_negBinom (M : ℕ) (hM : 1 ≤ M) :
    (1 - X : PowerSeries ℚ) ^ M * mk (fun r => ((M + r - 1).choose r : ℚ)) = 1 := by
  induction M with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      ext r
      cases r with
      | zero => simp
      | succ r =>
        rw [pow_one, sub_mul, one_mul, map_sub, coeff_X_mul_succ, coeff_mk, coeff_mk]
        simp
    | succ m =>
      have hstep : (1 - X : PowerSeries ℚ) *
          mk (fun r => ((m + 2 + r - 1).choose r : ℚ)) =
          mk (fun r => ((m + 1 + r - 1).choose r : ℚ)) := by
        ext r
        cases r with
        | zero => simp
        | succ r =>
          rw [sub_mul, one_mul, map_sub, coeff_X_mul_succ, coeff_mk, coeff_mk, coeff_mk]
          have h1 : m + 2 + (r + 1) - 1 = (m + 1 + r) + 1 := by omega
          have h2 : m + 2 + r - 1 = m + 1 + r := by omega
          have h3 : m + 1 + (r + 1) - 1 = m + 1 + r := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ]
          push_cast
          ring
      calc (1 - X : PowerSeries ℚ) ^ (m + 2) *
            mk (fun r => ((m + 2 + r - 1).choose r : ℚ))
          = (1 - X : PowerSeries ℚ) ^ (m + 1) *
            ((1 - X : PowerSeries ℚ) * mk (fun r => ((m + 2 + r - 1).choose r : ℚ))) := by
              rw [pow_succ, mul_assoc]
        _ = (1 - X : PowerSeries ℚ) ^ (m + 1) *
            mk (fun r => ((m + 1 + r - 1).choose r : ℚ)) := by rw [hstep]
        _ = 1 := ih (by omega)

private lemma inv_one_sub_X_pow (M : ℕ) (hM : 1 ≤ M) :
    ((1 - X : PowerSeries ℚ) ^ M)⁻¹ = mk (fun r => ((M + r - 1).choose r : ℚ)) :=
  ps_inv_eq_of_mul_eq_one (one_sub_X_pow_mul_negBinom M hM)

private lemma one_add_X_pow_mul_negBinom (M : ℕ) (hM : 1 ≤ M) :
    (1 + X : PowerSeries ℚ) ^ M *
      mk (fun r => (-1 : ℚ) ^ r * ((M + r - 1).choose r : ℚ)) = 1 := by
  induction M with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      ext r
      cases r with
      | zero => simp
      | succ r =>
        rw [pow_one, add_mul, one_mul, map_add, coeff_X_mul_succ, coeff_mk, coeff_mk]
        simp [pow_succ]
    | succ m =>
      have hstep : (1 + X : PowerSeries ℚ) *
          mk (fun r => (-1 : ℚ) ^ r * ((m + 2 + r - 1).choose r : ℚ)) =
          mk (fun r => (-1 : ℚ) ^ r * ((m + 1 + r - 1).choose r : ℚ)) := by
        ext r
        cases r with
        | zero => simp
        | succ r =>
          rw [add_mul, one_mul, map_add, coeff_X_mul_succ, coeff_mk, coeff_mk, coeff_mk]
          have h1 : m + 2 + (r + 1) - 1 = (m + 1 + r) + 1 := by omega
          have h2 : m + 2 + r - 1 = m + 1 + r := by omega
          have h3 : m + 1 + (r + 1) - 1 = m + 1 + r := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ, pow_succ]
          push_cast
          ring
      calc (1 + X : PowerSeries ℚ) ^ (m + 2) *
            mk (fun r => (-1 : ℚ) ^ r * ((m + 2 + r - 1).choose r : ℚ))
          = (1 + X : PowerSeries ℚ) ^ (m + 1) *
            ((1 + X : PowerSeries ℚ) *
              mk (fun r => (-1 : ℚ) ^ r * ((m + 2 + r - 1).choose r : ℚ))) := by
              rw [pow_succ, mul_assoc]
        _ = (1 + X : PowerSeries ℚ) ^ (m + 1) *
            mk (fun r => (-1 : ℚ) ^ r * ((m + 1 + r - 1).choose r : ℚ)) := by rw [hstep]
        _ = 1 := ih (by omega)

private lemma inv_one_add_X_pow (M : ℕ) (hM : 1 ≤ M) :
    ((1 + X : PowerSeries ℚ) ^ M)⁻¹ =
      mk (fun r => (-1 : ℚ) ^ r * ((M + r - 1).choose r : ℚ)) :=
  ps_inv_eq_of_mul_eq_one (one_add_X_pow_mul_negBinom M hM)

private lemma coeff_one_add_X_pow (M m : ℕ) :
    coeff m ((1 + X : PowerSeries ℚ) ^ M) = (M.choose m : ℚ) := by
  induction M generalizing m with
  | zero =>
    cases m <;> simp
  | succ M ih =>
    rw [pow_succ, mul_add, mul_one, map_add, mul_comm _ X]
    cases m with
    | zero =>
      simp [ih 0]
    | succ m =>
      rw [coeff_X_mul_succ, ih (m + 1), ih m, Nat.choose_succ_succ]
      push_cast
      ring

private lemma coeff_one_add_X_sq_pow (n m : ℕ) :
    coeff m ((1 + X ^ 2 : PowerSeries ℚ) ^ n) =
      if 2 ∣ m then (n.choose (m / 2) : ℚ) else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m =>
      simp only [pow_zero, coeff_one, Nat.succ_ne_zero, ↓reduceIte]
      split_ifs with h
      · have : (m + 1) / 2 ≠ 0 := by omega
        simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero this)]
      · rfl
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one, map_add, mul_comm _ (X ^ 2), PowerSeries.coeff_X_pow_mul']
    cases m with
    | zero =>
      simp [ih 0]
    | succ m =>
      cases m with
      | zero =>
        simp [ih 1]
      | succ m =>
        have hle : 2 ≤ m + 1 + 1 := by omega
        have hsub : m + 1 + 1 - 2 = m := by omega
        simp only [hle, ↓reduceIte, hsub]
        rw [ih (m + 1 + 1), ih m]
        have hdvd : (2 ∣ m + 1 + 1) ↔ (2 ∣ m) := by omega
        by_cases h : 2 ∣ m
        · have h2 : 2 ∣ m + 1 + 1 := hdvd.2 h
          simp only [h, h2, ↓reduceIte]
          have hdiv : (m + 1 + 1) / 2 = m / 2 + 1 := by omega
          rw [hdiv, Nat.choose_succ_succ]
          push_cast
          ring
        · have h2 : ¬ (2 ∣ m + 1 + 1) := mt hdvd.1 h
          simp [h, h2]

/-- Step 1: `coeff n (F ^ n)` equals the double binomial sum. -/
private lemma coeff_F_pow_eq_double_sum (n : ℕ) :
    coeff n (F ^ n) =
      ((∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - 2 * k),
        n.choose k * (2 * n).choose j * (3 * n - 2 * k - j - 1).choose (n - 2 * k - j) : ℕ) : ℚ) := by
  cases n with
  | zero =>
    simp
  | succ n =>
    set N := n + 1
    have h1mX : constantCoeff ((1 - X : PowerSeries ℚ) ^ 2) ≠ 0 := by simp
    have hFn : F ^ N = (1 + X ^ 2) ^ N * ((1 + X) ^ (2 * N) * ((1 - X) ^ (2 * N))⁻¹) := by
      unfold F
      rw [mul_pow, mul_pow, ps_inv_pow h1mX N, ← pow_mul, ← pow_mul, mul_assoc]
    rw [hFn, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [coeff_one_add_X_sq_pow]
    have hreindex :
        ∑ m ∈ Finset.range (N + 1),
          (if 2 ∣ m then (N.choose (m / 2) : ℚ) else 0) *
            coeff (N - m) ((1 + X) ^ (2 * N) * ((1 - X) ^ (2 * N))⁻¹) =
        ∑ k ∈ Finset.range (N + 1),
          if 2 * k ≤ N then
            (N.choose k : ℚ) *
              coeff (N - 2 * k) ((1 + X) ^ (2 * N) * ((1 - X) ^ (2 * N))⁻¹)
          else 0 := by
      have hite : ∀ m, (if 2 ∣ m then (N.choose (m / 2) : ℚ) else 0) *
            coeff (N - m) ((1 + X) ^ (2 * N) * ((1 - X) ^ (2 * N))⁻¹) =
          if 2 ∣ m then (N.choose (m / 2) : ℚ) *
            coeff (N - m) ((1 + X) ^ (2 * N) * ((1 - X) ^ (2 * N))⁻¹) else 0 := by
        intro m; split_ifs <;> ring
      simp_rw [hite]
      rw [← Finset.sum_filter (p := fun m => 2 ∣ m), ← Finset.sum_filter (p := fun k => 2 * k ≤ N)]
      refine Finset.sum_bij (fun m _ => m / 2) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
        omega
      · intro m₁ hm₁ m₂ hm₂ h
        simp only [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
        omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        refine ⟨2 * k, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        have h2 : 2 * (m / 2) = m := by omega
        simp [h2]
    rw [hreindex]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h2k : 2 * k ≤ N
    · simp only [h2k, ↓reduceIte]
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        inv_one_sub_X_pow (2 * N) (by omega)]
      have hlen : (N - 2 * k).succ = N + 1 - 2 * k := by omega
      rw [hlen, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      rw [coeff_one_add_X_pow, coeff_mk]
      have hsub : 2 * N + (N - 2 * k - j) - 1 = 3 * N - 2 * k - j - 1 := by omega
      rw [hsub]
      ring
    · have hzero : N + 1 - 2 * k = 0 := by omega
      simp [h2k, hzero]

/-- The quadratic factor `1 - 12 * X + 4 * X ^ 2`. -/
private noncomputable def R2 : PowerSeries ℚ := 1 - 12 * X + 4 * X ^ 2

/-- Step 2: Uniqueness of the quartic root with constant term `1`. -/
private lemma quartic_unique {H₁ H₂ : PowerSeries ℚ}
    (h1 : R2 ^ 2 * H₁ ^ 4 - (1 - 2 * X) * R2 * H₁ ^ 2 + 2 * X = 0)
    (h2 : R2 ^ 2 * H₂ ^ 4 - (1 - 2 * X) * R2 * H₂ ^ 2 + 2 * X = 0)
    (hc1 : constantCoeff H₁ = 1) (hc2 : constantCoeff H₂ = 1) :
    H₁ = H₂ := by
  have hdiff : R2 * (H₁ - H₂) * (H₁ + H₂) * (R2 * (H₁ ^ 2 + H₂ ^ 2) - (1 - 2 * X)) = 0 := by
    linear_combination h1 - h2
  have hR2 : R2 ≠ 0 := by
    intro h
    have := congr_arg constantCoeff h
    simp [R2] at this
  have hsum : H₁ + H₂ ≠ 0 := by
    intro h
    have := congr_arg constantCoeff h
    simp [hc1, hc2] at this
  have hfac : R2 * (H₁ ^ 2 + H₂ ^ 2) - (1 - 2 * X) ≠ 0 := by
    intro h
    have := congr_arg constantCoeff h
    simp [R2, hc1, hc2] at this
  rcases mul_eq_zero.mp hdiff with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hR2
      · exact sub_eq_zero.mp h
    · exact absurd h hsum
  · exact absurd h hfac

/-- Step 3: `B := mk (fun n => coeff n (F ^ n))` satisfies the quartic equation. -/
private noncomputable def B : PowerSeries ℚ := mk (fun n => coeff n (F ^ n))

private noncomputable def K : PowerSeries ℚ := X * F⁻¹

private lemma constantCoeff_F : constantCoeff F = 1 := by
  simp [F]

private lemma constantCoeff_F_inv : constantCoeff (F⁻¹) = 1 := by
  simp [constantCoeff_F]

private lemma hasSubst_K : HasSubst K := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero
  change constantCoeff (X * F⁻¹) = 0
  rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]

private lemma coeff_subst_K_mul (f g : PowerSeries ℚ) (n : ℕ) :
    coeff n (f.subst K * g) =
      ∑ j ∈ Finset.range (n + 1), coeff j f * coeff n (K ^ j * g) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hterm : ∀ m ≤ n, coeff m (f.subst K) =
      ∑ j ∈ Finset.range (n + 1), coeff j f * coeff m (K ^ j) := by
    intro m hm
    rw [PowerSeries.coeff_subst' hasSubst_K]
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun j _ => by simp [smul_eq_mul]
    · intro j hj
      simp only [Function.mem_support, smul_eq_mul, ne_eq] at hj
      simp only [Finset.mem_coe, Finset.mem_range]
      by_contra hlt
      push Not at hlt
      have hKj : coeff m (K ^ j) = 0 := by
        rw [K, mul_pow, PowerSeries.coeff_X_pow_mul']
        have : ¬ (j ≤ m) := by omega
        simp [this]
      exact hj (by simp [hKj])
  calc ∑ r ∈ Finset.range (n + 1), coeff r (f.subst K) * coeff (n - r) g
      = ∑ r ∈ Finset.range (n + 1),
          (∑ j ∈ Finset.range (n + 1), coeff j f * coeff r (K ^ j)) * coeff (n - r) g := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [hterm r (by simp only [Finset.mem_range] at hr; omega)]
    _ = ∑ r ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.range (n + 1), coeff j f * (coeff r (K ^ j) * coeff (n - r) g) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j ∈ Finset.range (n + 1),
          ∑ r ∈ Finset.range (n + 1), coeff j f * (coeff r (K ^ j) * coeff (n - r) g) :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.range (n + 1), coeff j f * coeff n (K ^ j * g) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma residue_K (n j : ℕ) (hj : j ≤ n) :
    coeff n (K ^ j * derivative ℚ K * F ^ (n + 1)) = if j = n then 1 else 0 := by
  have hF0 : constantCoeff F ≠ 0 := by simp [constantCoeff_F]
  have hKF : K * F = X := by
    rw [K, mul_assoc, ps_inv_mul_cancel hF0, mul_one]
  have hdKF : derivative ℚ K * F + K * derivative ℚ F = 1 := by
    have := congr_arg (derivative ℚ) hKF
    rw [(derivative ℚ).leibniz, PowerSeries.derivative_X] at this
    simpa [smul_eq_mul, add_comm, mul_comm] using this
  by_cases hjn : j = n
  · subst hjn
    simp only [↓reduceIte]
    have hprod : K ^ j * derivative ℚ K * F ^ (j + 1) = X ^ j * (derivative ℚ K * F) := by
      have : K ^ j * F ^ j = X ^ j := by rw [← mul_pow, hKF]
      calc K ^ j * derivative ℚ K * F ^ (j + 1)
          = (K ^ j * F ^ j) * (derivative ℚ K * F) := by rw [pow_succ]; ring
        _ = X ^ j * (derivative ℚ K * F) := by rw [this]
    rw [hprod, PowerSeries.coeff_X_pow_mul']
    simp only [le_refl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_constantCoeff, map_mul,
      constantCoeff_F, mul_one]
    rw [← coeff_zero_eq_constantCoeff, PowerSeries.coeff_derivative]
    have hK1 : coeff 1 K = 1 := by
      rw [K, coeff_X_mul_succ 0, coeff_zero_eq_constantCoeff, constantCoeff_F_inv]
    simp [hK1]
  · simp only [hjn, ↓reduceIte]
    have hlt : j < n := lt_of_le_of_ne hj hjn
    set m := n - j
    have hm : 1 ≤ m := by omega
    have hprod : K ^ j * derivative ℚ K * F ^ (n + 1) =
        X ^ j * F ^ m - X ^ (j + 1) * F ^ (m - 1) * derivative ℚ F := by
      have hKjFj : K ^ j * F ^ j = X ^ j := by rw [← mul_pow, hKF]
      have hFn : F ^ (n + 1) = F ^ j * F ^ m * F := by
        rw [← pow_add, ← pow_succ]
        congr 1; omega
      have hFm : F ^ m = F ^ (m - 1) * F := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
      calc K ^ j * derivative ℚ K * F ^ (n + 1)
          = (K ^ j * F ^ j) * F ^ m * (derivative ℚ K * F) := by rw [hFn]; ring
        _ = X ^ j * F ^ m * (1 - K * derivative ℚ F) := by
            rw [hKjFj]
            congr 1
            linear_combination hdKF
        _ = X ^ j * F ^ m - X ^ j * (K * F) * F ^ (m - 1) * derivative ℚ F := by
            conv_lhs => rw [mul_sub, mul_one]
            congr 1
            conv_lhs => rw [hFm]
            ring
        _ = X ^ j * F ^ m - X ^ (j + 1) * F ^ (m - 1) * derivative ℚ F := by
            rw [hKF, pow_succ]
    have hmul : (m : PowerSeries ℚ) * (K ^ j * derivative ℚ K * F ^ (n + 1)) =
        (m : PowerSeries ℚ) * (X ^ j * F ^ m) - X ^ (j + 1) * derivative ℚ (F ^ m) := by
      rw [hprod, mul_sub, PowerSeries.derivative_pow]
      ring
    have hcoeff := congr_arg (coeff n) hmul
    have hnat : ∀ (g : PowerSeries ℚ), coeff n ((m : PowerSeries ℚ) * g) = (m : ℚ) * coeff n g := by
      intro g
      have : (m : PowerSeries ℚ) * g = (m : ℚ) • g := by
        rw [Algebra.smul_def, map_natCast]
      rw [this, map_smul, smul_eq_mul]
    rw [hnat, map_sub, hnat, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul'] at hcoeff
    have hle1 : j ≤ n := by omega
    have hle2 : j + 1 ≤ n := by omega
    simp only [hle1, hle2, ↓reduceIte] at hcoeff
    have hsub1 : n - j = m := rfl
    have hsub2 : n - (j + 1) = m - 1 := by omega
    rw [hsub1, hsub2, PowerSeries.coeff_derivative] at hcoeff
    have hm1 : m - 1 + 1 = m := by omega
    have hm1Q : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by
      have : (m - 1 + 1 : ℕ) = m := hm1
      exact_mod_cast this
    rw [hm1, hm1Q] at hcoeff
    have hzero : (m : ℚ) * coeff n (K ^ j * derivative ℚ K * F ^ (n + 1)) = 0 := by
      linarith
    have hmne : (m : ℚ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hzero).resolve_left hmne

private lemma B_subst_K_mul : B.subst K * (F * derivative ℚ K) = 1 := by
  have hF0 : constantCoeff F ≠ 0 := by simp [constantCoeff_F]
  suffices hU : B.subst K * derivative ℚ K - F⁻¹ = 0 by
    have h1 : B.subst K * derivative ℚ K = F⁻¹ := sub_eq_zero.mp hU
    calc B.subst K * (F * derivative ℚ K)
        = F * (B.subst K * derivative ℚ K) := by ring
      _ = F * F⁻¹ := by rw [h1]
      _ = 1 := ps_mul_inv_cancel hF0
  set U := B.subst K * derivative ℚ K - F⁻¹
  have hUF : ∀ n, coeff n (U * F ^ (n + 1)) = 0 := by
    intro n
    have h1 : U * F ^ (n + 1) = B.subst K * (derivative ℚ K * F ^ (n + 1)) - F ^ n := by
      dsimp [U]
      rw [sub_mul, mul_assoc, pow_succ', ← mul_assoc F⁻¹ F, ps_inv_mul_cancel hF0, one_mul]
    rw [h1, map_sub, coeff_subst_K_mul]
    have hsum : ∑ j ∈ Finset.range (n + 1),
        coeff j B * coeff n (K ^ j * (derivative ℚ K * F ^ (n + 1))) = coeff n B := by
      calc ∑ j ∈ Finset.range (n + 1),
            coeff j B * coeff n (K ^ j * (derivative ℚ K * F ^ (n + 1)))
          = ∑ j ∈ Finset.range (n + 1),
              coeff j B * (if j = n then (1 : ℚ) else 0) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [← mul_assoc, residue_K n j (by simp only [Finset.mem_range] at hj; omega)]
        _ = coeff n B := by
            simp
    rw [hsum, B, coeff_mk, sub_self]
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn := hUF n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hn
    rw [Finset.sum_range_succ] at hn
    have hprev : ∑ k ∈ Finset.range n, coeff k U * coeff (n - k) (F ^ (n + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [ih k (Finset.mem_range.mp hk)]
      simp
    rw [hprev, zero_add, Nat.sub_self, coeff_zero_eq_constantCoeff, map_pow,
      constantCoeff_F, one_pow, mul_one] at hn
    simpa using hn

private lemma subst_K_eq_zero_imp {Q : PowerSeries ℚ} (h : Q.subst K = 0) : Q = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn : coeff n (Q.subst K * 1) = 0 := by rw [mul_one, h]; simp
    rw [coeff_subst_K_mul, Finset.sum_range_succ] at hn
    have hprev : ∑ j ∈ Finset.range n, coeff j Q * coeff n (K ^ j * 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [ih j (Finset.mem_range.mp hj)]
      simp
    rw [hprev, zero_add, mul_one] at hn
    have hKn : coeff n (K ^ n) = 1 := by
      rw [K, mul_pow, PowerSeries.coeff_X_pow_mul']
      simp [constantCoeff_F]
    rw [hKn, mul_one] at hn
    simpa using hn

private lemma B_quartic :
    R2 ^ 2 * B ^ 4 - (1 - 2 * X) * R2 * B ^ 2 + 2 * X = 0 := by
  apply subst_K_eq_zero_imp
  set P : PowerSeries ℚ := (1 + X ^ 2) * (1 + X) ^ 2
  set Q : PowerSeries ℚ := (1 - X) ^ 2
  set M : PowerSeries ℚ := 1 - 4 * X - 2 * X ^ 2 - 4 * X ^ 3 + X ^ 4
  have hQ0 : constantCoeff Q ≠ 0 := by simp [Q]
  have hFQ : F * Q = P := by
    rw [F, mul_assoc, ps_inv_mul_cancel hQ0, mul_one]
  have hKP : K * P = X * Q := by
    have hF0 : constantCoeff F ≠ 0 := by simp [constantCoeff_F]
    calc K * P = (X * F⁻¹) * (F * Q) := by rw [K, hFQ]
      _ = X * (F⁻¹ * F) * Q := by ring
      _ = X * Q := by rw [ps_inv_mul_cancel hF0, mul_one]
  have hdP : derivative ℚ P = 2 * (1 + X) * (1 + X + 2 * X ^ 2) := by
    dsimp [P]
    rw [(derivative ℚ).leibniz, PowerSeries.derivative_pow, map_add, PowerSeries.derivative_one,
      map_add, PowerSeries.derivative_one, PowerSeries.derivative_pow, PowerSeries.derivative_X]
    simp only [smul_eq_mul, Nat.cast_ofNat, zero_add, mul_one]
    change ((1 : PowerSeries ℚ) + X ^ 2) * (2 * (1 + X) ^ 1) + (1 + X) ^ 2 * (2 * X ^ 1) = _
    ring
  have hdQ : derivative ℚ Q = -2 * (1 - X) := by
    dsimp [Q]
    rw [PowerSeries.derivative_pow, map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X]
    change 2 * (1 - X) ^ 1 * (0 - 1) = _
    ring
  have hdKP : derivative ℚ K * P + K * derivative ℚ P = Q + X * derivative ℚ Q := by
    have := congr_arg (derivative ℚ) hKP
    rw [(derivative ℚ).leibniz K P, (derivative ℚ).leibniz X Q, PowerSeries.derivative_X] at this
    simp only [smul_eq_mul] at this
    linear_combination this
  have hFK' : F * derivative ℚ K * (1 - X ^ 4) = M := by
    have hmul : (F * derivative ℚ K * (1 - X ^ 4) - M) * (P * Q) = 0 := by
      have h1 : derivative ℚ K * P ^ 2 = (Q + X * derivative ℚ Q) * P - X * Q * derivative ℚ P := by
        calc derivative ℚ K * P ^ 2 = (derivative ℚ K * P) * P := by ring
          _ = (Q + X * derivative ℚ Q - K * derivative ℚ P) * P := by
              congr 1; linear_combination hdKP
          _ = (Q + X * derivative ℚ Q) * P - (K * P) * derivative ℚ P := by ring
          _ = (Q + X * derivative ℚ Q) * P - X * Q * derivative ℚ P := by rw [hKP]
      have h2 : F * derivative ℚ K * (P * Q) =
          (Q + X * derivative ℚ Q) * P - X * Q * derivative ℚ P := by
        calc F * derivative ℚ K * (P * Q) = (F * Q) * (derivative ℚ K * P) := by ring
          _ = P * (derivative ℚ K * P) := by rw [hFQ]
          _ = derivative ℚ K * P ^ 2 := by ring
          _ = (Q + X * derivative ℚ Q) * P - X * Q * derivative ℚ P := h1
      calc (F * derivative ℚ K * (1 - X ^ 4) - M) * (P * Q)
          = (F * derivative ℚ K * (P * Q)) * (1 - X ^ 4) - M * (P * Q) := by ring
        _ = ((Q + X * derivative ℚ Q) * P - X * Q * derivative ℚ P) * (1 - X ^ 4) - M * (P * Q) := by
            rw [h2]
        _ = 0 := by
            rw [hdP, hdQ]
            dsimp [P, Q, M]
            ring
    have hPQ0 : P * Q ≠ 0 := by
      intro h
      have := congr_arg constantCoeff h
      simp [P, Q] at this
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hPQ0)
  have hBK_M : B.subst K * M = 1 - X ^ 4 := by
    calc B.subst K * M = B.subst K * (F * derivative ℚ K * (1 - X ^ 4)) := by rw [hFK']
      _ = (B.subst K * (F * derivative ℚ K)) * (1 - X ^ 4) := by ring
      _ = 1 - X ^ 4 := by rw [B_subst_K_mul, one_mul]
  have hsubst_eq : (R2 ^ 2 * B ^ 4 - (1 - 2 * X) * R2 * B ^ 2 + 2 * X).subst K =
      (R2.subst K) ^ 2 * (B.subst K) ^ 4 - (1 - 2 * K) * (R2.subst K) * (B.subst K) ^ 2 + 2 * K := by
    let hsub := PowerSeries.substAlgHom (R := ℚ) hasSubst_K
    have hcoe : ∀ f : PowerSeries ℚ, hsub f = f.subst K :=
      fun f => congr_fun (PowerSeries.coe_substAlgHom (R := ℚ) hasSubst_K) f
    rw [← hcoe, map_add, map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      map_sub, map_one, map_mul, map_ofNat]
    simp only [hcoe, PowerSeries.subst_X hasSubst_K]
  rw [hsubst_eq]
  have hR2K : R2.subst K = 1 - 12 * K + 4 * K ^ 2 := by
    let hsub := PowerSeries.substAlgHom (R := ℚ) hasSubst_K
    have hcoe : ∀ f : PowerSeries ℚ, hsub f = f.subst K :=
      fun f => congr_fun (PowerSeries.coe_substAlgHom (R := ℚ) hasSubst_K) f
    rw [← hcoe, R2, map_add, map_sub, map_one, map_mul, map_mul, map_pow, map_ofNat, map_ofNat]
    simp only [hcoe, PowerSeries.subst_X hasSubst_K]
  have hR2K_P2 : R2.subst K * P ^ 2 = M ^ 2 := by
    rw [hR2K]
    calc (1 - 12 * K + 4 * K ^ 2) * P ^ 2
        = P ^ 2 - 12 * (K * P) * P + 4 * (K * P) ^ 2 := by ring
      _ = P ^ 2 - 12 * (X * Q) * P + 4 * (X * Q) ^ 2 := by rw [hKP]
      _ = M ^ 2 := by dsimp [P, Q, M]; ring
  have hPM_ne : P ^ 4 * M ^ 4 ≠ 0 := by
    intro h
    have := congr_arg constantCoeff h
    simp [P, M] at this
  refine (mul_eq_zero.mp ?_).resolve_right hPM_ne
  calc ((R2.subst K) ^ 2 * (B.subst K) ^ 4 - (1 - 2 * K) * (R2.subst K) * (B.subst K) ^ 2 + 2 * K) *
        (P ^ 4 * M ^ 4)
      = (R2.subst K * P ^ 2) ^ 2 * (B.subst K * M) ^ 4 -
        (P - 2 * (K * P)) * P * (R2.subst K * P ^ 2) * (B.subst K * M) ^ 2 * M ^ 2 +
        2 * (K * P) * P ^ 3 * M ^ 4 := by ring
    _ = (M ^ 2) ^ 2 * (1 - X ^ 4) ^ 4 -
        (P - 2 * (X * Q)) * P * (M ^ 2) * (1 - X ^ 4) ^ 2 * M ^ 2 +
        2 * (X * Q) * P ^ 3 * M ^ 4 := by rw [hR2K_P2, hBK_M, hKP]
    _ = M ^ 4 * ((1 - X ^ 4) ^ 4 - (P - 2 * X * Q) * P * (1 - X ^ 4) ^ 2 + 2 * X * Q * P ^ 3) := by
        ring
    _ = 0 := by
        have hpoly : (1 - X ^ 4) ^ 4 - (P - 2 * X * Q) * P * (1 - X ^ 4) ^ 2 + 2 * X * Q * P ^ 3 = 0 := by
          dsimp [P, Q]; ring
        rw [hpoly, mul_zero]

/-- Step 4: `A := mk (fun n => (a n : ℚ))` satisfies the exact same quartic equation. -/
private noncomputable def A : PowerSeries ℚ := mk (fun n => (a n : ℚ))

private noncomputable def Cbin : PowerSeries ℚ := mk (fun k => ((2 * k).choose k : ℚ))

private lemma central_binom_succ (k : ℕ) :
    (k + 1) * (2 * (k + 1)).choose (k + 1) = (4 * k + 2) * (2 * k).choose k := by
  have h1 : (2 * k + 2) * (2 * k + 1).choose k = (k + 1) * (2 * k + 2).choose (k + 1) := by
    have := Nat.add_one_mul_choose_eq (2 * k + 1) k
    linarith
  have h2 : (2 * k + 1) * (2 * k).choose k = (k + 1) * (2 * k + 1).choose k := by
    have := Nat.choose_mul_succ_eq (2 * k) k
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub] at this
    linarith
  have h3 : (k + 1) * ((k + 1) * (2 * (k + 1)).choose (k + 1)) =
      (k + 1) * ((4 * k + 2) * (2 * k).choose k) := by
    have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2k]
    nlinarith
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h3

private lemma Cbin_sq : (1 - 4 * X) * Cbin ^ 2 = 1 := by
  have hode : (1 - 4 * X) * derivative ℚ Cbin = 2 * Cbin := by
    ext k
    have h4 : (4 : PowerSeries ℚ) * X * derivative ℚ Cbin =
        (4 : ℚ) • (X * derivative ℚ Cbin) := by
      rw [Algebra.smul_def, map_ofNat, mul_assoc]
    have h2 : (2 : PowerSeries ℚ) * Cbin = (2 : ℚ) • Cbin := by
      rw [Algebra.smul_def, map_ofNat]
    rw [sub_mul, one_mul, map_sub, h4, h2, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    cases k with
    | zero =>
      have hx0 : coeff 0 (X * derivative ℚ Cbin) = 0 := by
        rw [coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
      rw [PowerSeries.coeff_derivative, hx0]
      simp [Cbin]
    | succ k =>
      rw [PowerSeries.coeff_derivative, coeff_X_mul_succ, PowerSeries.coeff_derivative]
      simp only [Cbin, coeff_mk]
      have hcb := central_binom_succ (k + 1)
      have hcbQ : ((k + 1 + 1 : ℕ) : ℚ) * ((2 * (k + 1 + 1)).choose (k + 1 + 1) : ℚ) =
          ((4 * (k + 1) + 2 : ℕ) : ℚ) * ((2 * (k + 1)).choose (k + 1) : ℚ) := by
        exact_mod_cast hcb
      push_cast at hcbQ ⊢
      linarith
  have hd : derivative ℚ ((1 - 4 * X) * Cbin ^ 2) = 0 := by
    rw [(derivative ℚ).leibniz, map_sub, PowerSeries.derivative_one, PowerSeries.derivative_pow]
    have hd4X : derivative ℚ ((4 : PowerSeries ℚ) * X) = 4 := by
      have : (4 : PowerSeries ℚ) * X = C 4 * X := by rw [map_ofNat]
      rw [this, (derivative ℚ).leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X]
      simp [map_ofNat]
    rw [hd4X]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    change (1 - 4 * X) * (2 * Cbin ^ 1 * derivative ℚ Cbin) + Cbin ^ 2 * (0 - 4) = 0
    rw [pow_one]
    calc (1 - 4 * X) * (2 * Cbin * derivative ℚ Cbin) + Cbin ^ 2 * (0 - 4)
        = 2 * Cbin * ((1 - 4 * X) * derivative ℚ Cbin - 2 * Cbin) := by ring
      _ = 0 := by rw [hode, sub_self, mul_zero]
  apply PowerSeries.derivative.ext (R := ℚ)
  · rw [hd, PowerSeries.derivative_one]
  · simp [Cbin]

private lemma coeff_subst_Y (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (f.subst ((1 / 2 : ℚ) • (X ^ 2 : PowerSeries ℚ))) =
      if 2 ∣ m then coeff (m / 2) f * (1 / 2 : ℚ) ^ (m / 2) else 0 := by
  have hY : HasSubst ((1 / 2 : ℚ) • (X ^ 2 : PowerSeries ℚ)) := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero
    change constantCoeff ((1 / 2 : ℚ) • (X ^ 2 : PowerSeries ℚ)) = 0
    rw [← coeff_zero_eq_constantCoeff, map_smul, coeff_zero_eq_constantCoeff, map_pow,
      PowerSeries.constantCoeff_X]
    norm_num
  rw [PowerSeries.coeff_subst' hY]
  have hpow : ∀ k : ℕ, ((1 / 2 : ℚ) • (X ^ 2 : PowerSeries ℚ)) ^ k =
      ((1 / 2 : ℚ) ^ k) • X ^ (2 * k) := by
    intro k
    rw [smul_pow, ← pow_mul]
  by_cases hm : 2 ∣ m
  · simp only [hm, ↓reduceIte]
    rw [finsum_eq_single _ (m / 2)]
    · rw [hpow, map_smul, smul_eq_mul, smul_eq_mul, PowerSeries.coeff_X_pow]
      have h2 : 2 * (m / 2) = m := by omega
      simp [h2, mul_comm]
    · intro k hk
      rw [hpow, map_smul, smul_eq_mul, smul_eq_mul, PowerSeries.coeff_X_pow]
      have hne : m ≠ 2 * k := by omega
      simp [hne]
  · simp only [hm, ↓reduceIte]
    rw [finsum_eq_zero_of_forall_eq_zero]
    intro k
    rw [hpow, map_smul, smul_eq_mul, smul_eq_mul, PowerSeries.coeff_X_pow]
    have hne : m ≠ 2 * k := by omega
    simp [hne]

private lemma subst_Y_eq_zero_imp {Q : PowerSeries ℚ}
    (h : Q.subst ((1 / 2 : ℚ) • (X ^ 2 : PowerSeries ℚ)) = 0) : Q = 0 := by
  ext n
  have hn : coeff (2 * n) (Q.subst ((1 / 2 : ℚ) • (X ^ 2 : PowerSeries ℚ))) = 0 := by
    rw [h]; simp
  rw [coeff_subst_Y] at hn
  simp only [Nat.dvd_mul_right 2 n, ↓reduceIte, Nat.mul_div_right n (by omega : 0 < 2)] at hn
  have hne : (1 / 2 : ℚ) ^ n ≠ 0 := by positivity
  simpa using (mul_eq_zero.mp hn).resolve_right hne

private lemma A_quartic :
    R2 ^ 2 * A ^ 4 - (1 - 2 * X) * R2 * A ^ 2 + 2 * X = 0 := by
  set Y : PowerSeries ℚ := (1 / 2 : ℚ) • X ^ 2
  have hY : HasSubst Y := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero
    change constantCoeff ((1 / 2 : ℚ) • (X ^ 2 : PowerSeries ℚ)) = 0
    rw [← coeff_zero_eq_constantCoeff, map_smul, coeff_zero_eq_constantCoeff, map_pow,
      PowerSeries.constantCoeff_X]
    norm_num
  apply subst_Y_eq_zero_imp
  set U₁ : PowerSeries ℚ := (1 / 2 : ℚ) • (X ^ 2 * ((1 - X) ^ 2)⁻¹)
  set U₂ : PowerSeries ℚ := (1 / 2 : ℚ) • (X ^ 2 * ((1 + X) ^ 2)⁻¹)
  have hU₁ : HasSubst U₁ := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero
    change constantCoeff ((1 / 2 : ℚ) • (X ^ 2 * ((1 - X : PowerSeries ℚ) ^ 2)⁻¹)) = 0
    rw [← coeff_zero_eq_constantCoeff, map_smul, coeff_zero_eq_constantCoeff, map_mul, map_pow,
      PowerSeries.constantCoeff_X]
    norm_num
  have hU₂ : HasSubst U₂ := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero
    change constantCoeff ((1 / 2 : ℚ) • (X ^ 2 * ((1 + X : PowerSeries ℚ) ^ 2)⁻¹)) = 0
    rw [← coeff_zero_eq_constantCoeff, map_smul, coeff_zero_eq_constantCoeff, map_mul, map_pow,
      PowerSeries.constantCoeff_X]
    norm_num
  set P₁ : PowerSeries ℚ := (1 - X)⁻¹ * Cbin.subst U₁
  set P₂ : PowerSeries ℚ := (1 + X)⁻¹ * Cbin.subst U₂
  have h1mX : constantCoeff (1 - X : PowerSeries ℚ) ≠ 0 := by simp
  have h1pX : constantCoeff (1 + X : PowerSeries ℚ) ≠ 0 := by simp
  have h1mX2 : constantCoeff ((1 - X : PowerSeries ℚ) ^ 2) ≠ 0 := by simp
  have h1pX2 : constantCoeff ((1 + X : PowerSeries ℚ) ^ 2) ≠ 0 := by simp
  have hP1_coeff : ∀ m, coeff m P₁ =
      ∑ k ∈ Finset.range (m + 1),
        ((2 * k).choose k : ℚ) * (1 / 2 : ℚ) ^ k * (m.choose (2 * k) : ℚ) := by
    intro m
    dsimp only [P₁]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm : ∀ r ≤ m, coeff r (Cbin.subst U₁) =
        ∑ k ∈ Finset.range (m + 1),
          ((2 * k).choose k : ℚ) * (1 / 2 : ℚ) ^ k *
            coeff r (X ^ (2 * k) * ((1 - X) ^ (2 * k))⁻¹) := by
      intro r hr
      rw [PowerSeries.coeff_subst' hU₁]
      rw [finsum_eq_sum_of_support_subset (s := Finset.range (m + 1))]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hUk : U₁ ^ k = ((1 / 2 : ℚ) ^ k) • (X ^ (2 * k) * ((1 - X) ^ (2 * k))⁻¹) := by
          dsimp [U₁]
          rw [smul_pow, mul_pow, ← pow_mul, ps_inv_pow h1mX2, ← pow_mul]
        rw [hUk, map_smul, smul_eq_mul, smul_eq_mul, Cbin, coeff_mk]
        ring
      · intro k hk
        simp only [Function.mem_support, smul_eq_mul, ne_eq] at hk
        simp only [Finset.mem_coe, Finset.mem_range]
        by_contra hlt
        push Not at hlt
        have hUk : coeff r (U₁ ^ k) = 0 := by
          dsimp [U₁]
          rw [smul_pow, mul_pow, ← pow_mul, map_smul, PowerSeries.coeff_X_pow_mul']
          have : ¬ (2 * k ≤ r) := by omega
          simp [this]
        exact hk (by simp [hUk])
    calc ∑ r ∈ Finset.range (m + 1), coeff r ((1 - X)⁻¹) * coeff (m - r) (Cbin.subst U₁)
        = ∑ r ∈ Finset.range (m + 1),
            coeff r ((1 - X)⁻¹) *
              ∑ k ∈ Finset.range (m + 1),
                ((2 * k).choose k : ℚ) * (1 / 2 : ℚ) ^ k *
                  coeff (m - r) (X ^ (2 * k) * ((1 - X) ^ (2 * k))⁻¹) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [hterm (m - r) (by omega)]
      _ = ∑ k ∈ Finset.range (m + 1),
            ((2 * k).choose k : ℚ) * (1 / 2 : ℚ) ^ k *
              coeff m ((1 - X)⁻¹ * (X ^ (2 * k) * ((1 - X) ^ (2 * k))⁻¹)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ k ∈ Finset.range (m + 1),
            ((2 * k).choose k : ℚ) * (1 / 2 : ℚ) ^ k * (m.choose (2 * k) : ℚ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          have hinv : (1 - X : PowerSeries ℚ)⁻¹ * (X ^ (2 * k) * ((1 - X) ^ (2 * k))⁻¹) =
              X ^ (2 * k) * ((1 - X) ^ (2 * k + 1))⁻¹ := by
            have hmul : (1 - X : PowerSeries ℚ)⁻¹ * ((1 - X) ^ (2 * k))⁻¹ =
                ((1 - X) ^ (2 * k + 1))⁻¹ := by
              rw [← ps_inv_pow h1mX (2 * k), ← ps_inv_pow h1mX (2 * k + 1), pow_succ']
            calc (1 - X : PowerSeries ℚ)⁻¹ * (X ^ (2 * k) * ((1 - X) ^ (2 * k))⁻¹)
                = X ^ (2 * k) * ((1 - X)⁻¹ * ((1 - X) ^ (2 * k))⁻¹) := by ring
              _ = X ^ (2 * k) * ((1 - X) ^ (2 * k + 1))⁻¹ := by rw [hmul]
          rw [hinv, PowerSeries.coeff_X_pow_mul']
          by_cases h2k : 2 * k ≤ m
          · simp only [h2k, ↓reduceIte]
            rw [inv_one_sub_X_pow (2 * k + 1) (by omega), coeff_mk]
            have htop : 2 * k + 1 + (m - 2 * k) - 1 = m := by omega
            rw [htop, Nat.choose_symm h2k]
          · simp only [h2k, ↓reduceIte]
            rw [Nat.choose_eq_zero_of_lt (n := m) (k := 2 * k) (by omega)]
            simp
  have hP2_coeff : ∀ m, coeff m P₂ = (-1 : ℚ) ^ m * coeff m P₁ := by
    intro m
    dsimp only [P₂]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm : ∀ r ≤ m, coeff r (Cbin.subst U₂) =
        ∑ k ∈ Finset.range (m + 1),
          ((2 * k).choose k : ℚ) * (1 / 2 : ℚ) ^ k *
            coeff r (X ^ (2 * k) * ((1 + X) ^ (2 * k))⁻¹) := by
      intro r hr
      rw [PowerSeries.coeff_subst' hU₂]
      rw [finsum_eq_sum_of_support_subset (s := Finset.range (m + 1))]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hUk : U₂ ^ k = ((1 / 2 : ℚ) ^ k) • (X ^ (2 * k) * ((1 + X) ^ (2 * k))⁻¹) := by
          dsimp [U₂]
          rw [smul_pow, mul_pow, ← pow_mul, ps_inv_pow h1pX2, ← pow_mul]
        rw [hUk, map_smul, smul_eq_mul, smul_eq_mul, Cbin, coeff_mk]
        ring
      · intro k hk
        simp only [Function.mem_support, smul_eq_mul, ne_eq] at hk
        simp only [Finset.mem_coe, Finset.mem_range]
        by_contra hlt
        push Not at hlt
        have hUk : coeff r (U₂ ^ k) = 0 := by
          dsimp [U₂]
          rw [smul_pow, mul_pow, ← pow_mul, map_smul, PowerSeries.coeff_X_pow_mul']
          have : ¬ (2 * k ≤ r) := by omega
          simp [this]
        exact hk (by simp [hUk])
    calc ∑ r ∈ Finset.range (m + 1), coeff r ((1 + X)⁻¹) * coeff (m - r) (Cbin.subst U₂)
        = ∑ r ∈ Finset.range (m + 1),
            coeff r ((1 + X)⁻¹) *
              ∑ k ∈ Finset.range (m + 1),
                ((2 * k).choose k : ℚ) * (1 / 2 : ℚ) ^ k *
                  coeff (m - r) (X ^ (2 * k) * ((1 + X) ^ (2 * k))⁻¹) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [hterm (m - r) (by omega)]
      _ = ∑ k ∈ Finset.range (m + 1),
            ((2 * k).choose k : ℚ) * (1 / 2 : ℚ) ^ k *
              coeff m ((1 + X)⁻¹ * (X ^ (2 * k) * ((1 + X) ^ (2 * k))⁻¹)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = (-1 : ℚ) ^ m * coeff m P₁ := by
          rw [hP1_coeff m, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hinv : (1 + X : PowerSeries ℚ)⁻¹ * (X ^ (2 * k) * ((1 + X) ^ (2 * k))⁻¹) =
              X ^ (2 * k) * ((1 + X) ^ (2 * k + 1))⁻¹ := by
            have hmul : (1 + X : PowerSeries ℚ)⁻¹ * ((1 + X) ^ (2 * k))⁻¹ =
                ((1 + X) ^ (2 * k + 1))⁻¹ := by
              rw [← ps_inv_pow h1pX (2 * k), ← ps_inv_pow h1pX (2 * k + 1), pow_succ']
            calc (1 + X : PowerSeries ℚ)⁻¹ * (X ^ (2 * k) * ((1 + X) ^ (2 * k))⁻¹)
                = X ^ (2 * k) * ((1 + X)⁻¹ * ((1 + X) ^ (2 * k))⁻¹) := by ring
              _ = X ^ (2 * k) * ((1 + X) ^ (2 * k + 1))⁻¹ := by rw [hmul]
          rw [hinv, PowerSeries.coeff_X_pow_mul']
          by_cases h2k : 2 * k ≤ m
          · simp only [h2k, ↓reduceIte]
            rw [inv_one_add_X_pow (2 * k + 1) (by omega), coeff_mk]
            have htop : 2 * k + 1 + (m - 2 * k) - 1 = m := by omega
            have hsign : (-1 : ℚ) ^ (m - 2 * k) = (-1 : ℚ) ^ m := by
              have h1 : (-1 : ℚ) ^ m = (-1 : ℚ) ^ (m - 2 * k + 2 * k) := by
                congr 1; omega
              rw [h1, pow_add, pow_mul]
              norm_num
            rw [htop, Nat.choose_symm h2k, hsign]
            ring
          · simp only [h2k, ↓reduceIte]
            rw [Nat.choose_eq_zero_of_lt (n := m) (k := 2 * k) (by omega)]
            simp
  have hAY : A.subst Y = (1 / 2 : ℚ) • (P₁ + P₂) := by
    ext m
    rw [coeff_subst_Y, map_smul, map_add, smul_eq_mul, hP2_coeff m]
    by_cases hm : 2 ∣ m
    · obtain ⟨n, rfl⟩ := hm
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)]
      have hsign : (-1 : ℚ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
      rw [hsign, one_mul, hP1_coeff (2 * n), A, coeff_mk, a]
      have h12 : (1 / 2 : ℚ) * (∑ k ∈ Finset.range (2 * n + 1),
          ((2 * k).choose k : ℚ) * (1 / 2 : ℚ) ^ k * ((2 * n).choose (2 * k) : ℚ) +
          ∑ k ∈ Finset.range (2 * n + 1),
          ((2 * k).choose k : ℚ) * (1 / 2 : ℚ) ^ k * ((2 * n).choose (2 * k) : ℚ)) =
          ∑ k ∈ Finset.range (2 * n + 1),
            ((2 * k).choose k : ℚ) * (1 / 2 : ℚ) ^ k * ((2 * n).choose (2 * k) : ℚ) := by ring
      rw [h12]
      have htrunc : ∑ k ∈ Finset.range (2 * n + 1),
          ((2 * k).choose k : ℚ) * (1 / 2 : ℚ) ^ k * ((2 * n).choose (2 * k) : ℚ) =
          ∑ k ∈ Finset.range (n + 1),
            ((2 * k).choose k : ℚ) * (1 / 2 : ℚ) ^ k * ((2 * n).choose (2 * k) : ℚ) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot => ?_
        simp only [Finset.mem_range] at hk hnot
        rw [Nat.choose_eq_zero_of_lt (n := 2 * n) (k := 2 * k) (by omega)]
        simp
      rw [htrunc]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hk
      have hpow2 : (2 : ℚ) ^ (n - k) * (1 / 2 : ℚ) ^ n = (1 / 2 : ℚ) ^ k := by
        have h1 : (1 / 2 : ℚ) ^ n = (1 / 2 : ℚ) ^ (n - k) * (1 / 2 : ℚ) ^ k := by
          rw [← pow_add]; congr 1; omega
        rw [h1, ← mul_assoc, ← mul_pow]
        norm_num
      calc (2 : ℚ) ^ (n - k) * ((2 * k).choose k : ℚ) * ((2 * n).choose (2 * k) : ℚ) *
            (1 / 2 : ℚ) ^ n
          = ((2 : ℚ) ^ (n - k) * (1 / 2 : ℚ) ^ n) * ((2 * k).choose k : ℚ) *
            ((2 * n).choose (2 * k) : ℚ) := by ring
        _ = ((2 * k).choose k : ℚ) * (1 / 2 : ℚ) ^ k * ((2 * n).choose (2 * k) : ℚ) := by
            rw [hpow2]; ring
    · simp only [hm, ↓reduceIte]
      have hsign : (-1 : ℚ) ^ m = -1 := by
        have hodd : Odd m := Nat.not_even_iff_odd.mp (by simpa [even_iff_two_dvd] using hm)
        exact Odd.neg_one_pow hodd
      rw [hsign]
      ring
  have hP1_sq : (1 - 2 * X - X ^ 2) * P₁ ^ 2 = 1 := by
    let hsub1 := PowerSeries.substAlgHom (R := ℚ) hU₁
    have hcoe1 : ∀ f : PowerSeries ℚ, hsub1 f = f.subst U₁ :=
      fun f => congr_fun (PowerSeries.coe_substAlgHom (R := ℚ) hU₁) f
    have hsub := congr_arg hsub1 Cbin_sq
    simp only [map_mul, map_sub, map_one, map_pow, map_ofNat] at hsub
    simp only [hcoe1, PowerSeries.subst_X hU₁] at hsub
    have hmul : (1 - 4 * U₁) * (1 - X) ^ 2 = 1 - 2 * X - X ^ 2 := by
      dsimp [U₁]
      have h4 : (4 : PowerSeries ℚ) * ((1 / 2 : ℚ) • (X ^ 2 * ((1 - X) ^ 2)⁻¹)) =
          2 * X ^ 2 * ((1 - X) ^ 2)⁻¹ := by
        have : (4 : PowerSeries ℚ) = (4 : ℚ) • (1 : PowerSeries ℚ) := by
          rw [Algebra.smul_def, map_ofNat, mul_one]
        rw [this, smul_mul_smul_comm, one_mul]
        norm_num
        rw [Algebra.smul_def, map_ofNat, mul_assoc]
      rw [sub_mul, one_mul, h4, mul_assoc, ps_inv_mul_cancel h1mX2, mul_one]
      ring
    have hP1' : (1 - X) * P₁ = Cbin.subst U₁ := by
      dsimp [P₁]
      rw [← mul_assoc, ps_mul_inv_cancel h1mX, one_mul]
    calc (1 - 2 * X - X ^ 2) * P₁ ^ 2
        = ((1 - 4 * U₁) * (1 - X) ^ 2) * P₁ ^ 2 := by rw [hmul]
      _ = (1 - 4 * U₁) * ((1 - X) * P₁) ^ 2 := by ring
      _ = (1 - 4 * U₁) * (Cbin.subst U₁) ^ 2 := by rw [hP1']
      _ = 1 := hsub
  have hP2_sq : (1 + 2 * X - X ^ 2) * P₂ ^ 2 = 1 := by
    let hsub2 := PowerSeries.substAlgHom (R := ℚ) hU₂
    have hcoe2 : ∀ f : PowerSeries ℚ, hsub2 f = f.subst U₂ :=
      fun f => congr_fun (PowerSeries.coe_substAlgHom (R := ℚ) hU₂) f
    have hsub := congr_arg hsub2 Cbin_sq
    simp only [map_mul, map_sub, map_one, map_pow, map_ofNat] at hsub
    simp only [hcoe2, PowerSeries.subst_X hU₂] at hsub
    have hmul : (1 - 4 * U₂) * (1 + X) ^ 2 = 1 + 2 * X - X ^ 2 := by
      dsimp [U₂]
      have h4 : (4 : PowerSeries ℚ) * ((1 / 2 : ℚ) • (X ^ 2 * ((1 + X) ^ 2)⁻¹)) =
          2 * X ^ 2 * ((1 + X) ^ 2)⁻¹ := by
        have : (4 : PowerSeries ℚ) = (4 : ℚ) • (1 : PowerSeries ℚ) := by
          rw [Algebra.smul_def, map_ofNat, mul_one]
        rw [this, smul_mul_smul_comm, one_mul]
        norm_num
        rw [Algebra.smul_def, map_ofNat, mul_assoc]
      rw [sub_mul, one_mul, h4, mul_assoc, ps_inv_mul_cancel h1pX2, mul_one]
      ring
    have hP2' : (1 + X) * P₂ = Cbin.subst U₂ := by
      dsimp [P₂]
      rw [← mul_assoc, ps_mul_inv_cancel h1pX, one_mul]
    calc (1 + 2 * X - X ^ 2) * P₂ ^ 2
        = ((1 - 4 * U₂) * (1 + X) ^ 2) * P₂ ^ 2 := by rw [hmul]
      _ = (1 - 4 * U₂) * ((1 + X) * P₂) ^ 2 := by ring
      _ = (1 - 4 * U₂) * (Cbin.subst U₂) ^ 2 := by rw [hP2']
      _ = 1 := hsub
  have hsubst_eq : (R2 ^ 2 * A ^ 4 - (1 - 2 * X) * R2 * A ^ 2 + 2 * X).subst Y =
      (R2.subst Y) ^ 2 * (A.subst Y) ^ 4 - (1 - 2 * Y) * (R2.subst Y) * (A.subst Y) ^ 2 + 2 * Y := by
    let hsub := PowerSeries.substAlgHom (R := ℚ) hY
    have hcoe : ∀ f : PowerSeries ℚ, hsub f = f.subst Y :=
      fun f => congr_fun (PowerSeries.coe_substAlgHom (R := ℚ) hY) f
    rw [← hcoe, map_add, map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      map_sub, map_one, map_mul, map_ofNat]
    simp only [hcoe, PowerSeries.subst_X hY]
  rw [hsubst_eq]
  have h2Y : (2 : PowerSeries ℚ) * Y = X ^ 2 := by
    dsimp [Y]
    have : (2 : PowerSeries ℚ) = (2 : ℚ) • (1 : PowerSeries ℚ) := by
      rw [Algebra.smul_def, map_ofNat, mul_one]
    rw [this, smul_mul_smul_comm, one_mul]
    norm_num
  have hR2Y : R2.subst Y = (1 - 2 * X - X ^ 2) * (1 + 2 * X - X ^ 2) := by
    let hsub := PowerSeries.substAlgHom (R := ℚ) hY
    have hcoe : ∀ f : PowerSeries ℚ, hsub f = f.subst Y :=
      fun f => congr_fun (PowerSeries.coe_substAlgHom (R := ℚ) hY) f
    rw [← hcoe, R2, map_add, map_sub, map_one, map_mul, map_mul, map_pow, map_ofNat, map_ofNat]
    simp only [hcoe, PowerSeries.subst_X hY]
    have : 1 - 12 * Y + 4 * Y ^ 2 = 1 - 6 * (2 * Y) + (2 * Y) ^ 2 := by ring
    rw [this, h2Y]
    ring
  set H := A.subst Y
  have h2H : 2 * H = P₁ + P₂ := by
    rw [hAY]
    have : (2 : PowerSeries ℚ) = (2 : ℚ) • (1 : PowerSeries ℚ) := by
      rw [Algebra.smul_def, map_ofNat, mul_one]
    rw [this, smul_mul_smul_comm, one_mul]
    norm_num
  set D₁ : PowerSeries ℚ := 1 - 2 * X - X ^ 2
  set D₂ : PowerSeries ℚ := 1 + 2 * X - X ^ 2
  set R : PowerSeries ℚ := D₁ * D₂
  have hRH : 2 * R * H ^ 2 - (1 - X ^ 2) = R * P₁ * P₂ := by
    have h1 : 4 * R * H ^ 2 = R * (2 * H) ^ 2 := by ring
    rw [h2H] at h1
    have h2 : R * (P₁ + P₂) ^ 2 = D₂ * (D₁ * P₁ ^ 2) + D₁ * (D₂ * P₂ ^ 2) + 2 * R * P₁ * P₂ := by
      dsimp [R]; ring
    rw [hP1_sq, hP2_sq, mul_one, mul_one] at h2
    have hD12 : D₂ + D₁ = 2 * (1 - X ^ 2) := by dsimp [D₁, D₂]; ring
    have h4 : 4 * R * H ^ 2 = 2 * (1 - X ^ 2) + 2 * R * P₁ * P₂ := by
      rw [h1, h2, hD12]
    have h2eq : (2 : PowerSeries ℚ) * (2 * R * H ^ 2 - (1 - X ^ 2) - R * P₁ * P₂) = 0 := by
      linear_combination h4
    have h2ne : (2 : PowerSeries ℚ) ≠ 0 := by
      intro h; have := congr_arg constantCoeff h; simp [map_ofNat] at this
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2eq).resolve_left h2ne)
  have hsq : (2 * R * H ^ 2 - (1 - X ^ 2)) ^ 2 = R := by
    rw [hRH]
    calc (R * P₁ * P₂) ^ 2 = R * (D₁ * P₁ ^ 2) * (D₂ * P₂ ^ 2) := by dsimp [R]; ring
      _ = R := by rw [hP1_sq, hP2_sq, mul_one, mul_one]
  have h4q : (4 : PowerSeries ℚ) * (R ^ 2 * H ^ 4 - (1 - X ^ 2) * R * H ^ 2 + X ^ 2) = 0 := by
    have hdiff : (1 - X ^ 2) ^ 2 - R = 4 * X ^ 2 := by dsimp [R, D₁, D₂]; ring
    linear_combination hsq - hdiff
  have h4ne : (4 : PowerSeries ℚ) ≠ 0 := by
    intro h; have := congr_arg constantCoeff h; simp [map_ofNat] at this
  have hq : R ^ 2 * H ^ 4 - (1 - X ^ 2) * R * H ^ 2 + X ^ 2 = 0 :=
    (mul_eq_zero.mp h4q).resolve_left h4ne
  rw [hR2Y, h2Y]
  exact hq

private lemma A_eq_B : A = B := by
  refine quartic_unique A_quartic B_quartic ?_ ?_
  · simp [A, a]
  · simp [B]

end OMA.A337390Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a337390.main := by
  intro n
  have h1 : (OMA.S_oeis_a337390.a n : ℚ) = PowerSeries.coeff n (OMA.S_oeis_a337390.F ^ n) := by
    have := congr_arg (PowerSeries.coeff n) OMA.A337390Proof.A_eq_B
    simpa [OMA.A337390Proof.A, OMA.A337390Proof.B] using this
  refine ⟨h1, ?_⟩
  exact Nat.cast_injective (R := ℚ) (h1.trans (OMA.A337390Proof.coeff_F_pow_eq_double_sum n))
