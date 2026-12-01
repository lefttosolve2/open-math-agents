import OMAStatements.S_oeis_a184423

-- Problem: A184423: a(n) = (2*n)!*(3*n)!/n!^5.
-- Upstream: formal-conjectures statements/oeis-a184423.lean:0 (declaration OMA.S_oeis_a184423.main)
-- Credit: @Pez721 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A184423Proof

open PowerSeries OMA.S_oeis_a184423

/-! ## Module 1: Pure Power-Series Logarithmic Lagrange Inversion -/

noncomputable def LSeries (i : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k = 0 then 0 else A i k / k

noncomputable def USeries (i : ℕ) : PowerSeries ℚ :=
  PowerSeries.subst (LSeries i) (PowerSeries.exp ℚ)

lemma A_succ_eq_coeff (i n : ℕ) : A (i + 1) n = coeff n (USeries i ^ n) := rfl

lemma constantCoeff_LSeries (i : ℕ) : constantCoeff (LSeries i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [LSeries]

lemma hasSubst_of_constantCoeff_zero {g : PowerSeries ℚ} (hg : constantCoeff g = 0) :
    HasSubst g :=
  HasSubst.of_constantCoeff_zero' hg

lemma constantCoeff_subst_of_zero {f g : PowerSeries ℚ} (hg : constantCoeff g = 0) :
    constantCoeff (f.subst g) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff, coeff_subst' (hasSubst_of_constantCoeff_zero hg)]
  rw [finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff]
  · intro d hd
    have h0 : coeff 0 (g ^ d) = 0 := by
      rw [coeff_zero_eq_constantCoeff, map_pow, hg, zero_pow hd]
    simp [h0]

lemma constantCoeff_subst_exp {f : PowerSeries ℚ} (hf : constantCoeff f = 0) :
    constantCoeff ((exp ℚ).subst f) = 1 := by
  rw [constantCoeff_subst_of_zero hf, constantCoeff_exp]

lemma constantCoeff_USeries (i : ℕ) : constantCoeff (USeries i) = 1 :=
  constantCoeff_subst_exp (constantCoeff_LSeries i)

lemma inv_mul_cancel_of_constantCoeff_ne_zero {Φ : PowerSeries ℚ} (hΦ : constantCoeff Φ ≠ 0) :
    Φ⁻¹ * Φ = 1 :=
  (PowerSeries.inv_eq_iff_mul_eq_one hΦ).mp rfl

lemma mul_inv_cancel_of_constantCoeff_ne_zero {Φ : PowerSeries ℚ} (hΦ : constantCoeff Φ ≠ 0) :
    Φ * Φ⁻¹ = 1 := by
  rw [mul_comm]
  exact inv_mul_cancel_of_constantCoeff_ne_zero hΦ

lemma subst_inv_eq_inv_subst {Φ g : PowerSeries ℚ} (hΦ : constantCoeff Φ ≠ 0)
    (hg : constantCoeff g = 0) :
    (Φ⁻¹).subst g = (Φ.subst g)⁻¹ := by
  have hΦg : constantCoeff (Φ.subst g) ≠ 0 := by
    rwa [constantCoeff_subst_of_zero hg]
  refine (PowerSeries.eq_inv_iff_mul_eq_one hΦg).mpr ?_
  rw [← subst_mul (hasSubst_of_constantCoeff_zero hg),
    inv_mul_cancel_of_constantCoeff_ne_zero hΦ, show (1 : PowerSeries ℚ) = C 1 from rfl, subst_C]
  rfl

lemma inv_pow_eq_pow_inv {Φ : PowerSeries ℚ} (hΦ : constantCoeff Φ ≠ 0) (k : ℕ) :
    (Φ ^ k)⁻¹ = Φ⁻¹ ^ k := by
  have hΦk : constantCoeff (Φ ^ k) ≠ 0 := by rw [map_pow]; exact pow_ne_zero k hΦ
  symm
  refine (PowerSeries.eq_inv_iff_mul_eq_one hΦk).mpr ?_
  rw [← mul_pow, inv_mul_cancel_of_constantCoeff_ne_zero hΦ, one_pow]

lemma derivative_subst_exp {f : PowerSeries ℚ} (hf : constantCoeff f = 0) :
    d⁄dX ℚ ((exp ℚ).subst f) = (exp ℚ).subst f * d⁄dX ℚ f := by
  rw [derivative_subst (hasSubst_of_constantCoeff_zero hf), derivative_exp]

lemma eq_of_log_deriv_eq {P Q : PowerSeries ℚ} (hP : constantCoeff P = 1)
    (hQ : constantCoeff Q = 1) (hd : d⁄dX ℚ P * Q = P * d⁄dX ℚ Q) : P = Q := by
  have hQ0 : constantCoeff Q ≠ 0 := by rw [hQ]; exact one_ne_zero
  have hQQ : Q⁻¹ * Q = 1 := inv_mul_cancel_of_constantCoeff_ne_zero hQ0
  have hD : d⁄dX ℚ (P * Q⁻¹) = 0 := by
    rw [Derivation.leibniz, derivative_inv', smul_eq_mul, smul_eq_mul]
    calc P * (-Q⁻¹ ^ 2 * d⁄dX ℚ Q) + Q⁻¹ * d⁄dX ℚ P
        = -(Q⁻¹ ^ 2) * (P * d⁄dX ℚ Q) + Q⁻¹ * (Q⁻¹ * Q) * d⁄dX ℚ P := by rw [hQQ]; ring
      _ = -(Q⁻¹ ^ 2) * (d⁄dX ℚ P * Q) + Q⁻¹ * (Q⁻¹ * Q) * d⁄dX ℚ P := by rw [hd]
      _ = 0 := by ring
  have hC : constantCoeff (P * Q⁻¹) = constantCoeff (1 : PowerSeries ℚ) := by
    rw [map_mul, constantCoeff_inv, hP, hQ]; simp
  have h1 : P * Q⁻¹ = 1 := PowerSeries.derivative.ext (by rw [hD, derivative_one]) hC
  calc P = P * (Q⁻¹ * Q) := by rw [hQQ, mul_one]
    _ = (P * Q⁻¹) * Q := by ring
    _ = Q := by rw [h1, one_mul]

lemma subst_exp_add {f g : PowerSeries ℚ} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) :
    (exp ℚ).subst (f + g) = (exp ℚ).subst f * (exp ℚ).subst g := by
  have hfg : constantCoeff (f + g) = 0 := by rw [map_add, hf, hg, add_zero]
  refine eq_of_log_deriv_eq (constantCoeff_subst_exp hfg)
    (by rw [map_mul, constantCoeff_subst_exp hf, constantCoeff_subst_exp hg, mul_one]) ?_
  rw [derivative_subst_exp hfg, Derivation.leibniz, derivative_subst_exp hf,
    derivative_subst_exp hg, map_add, smul_eq_mul, smul_eq_mul]
  ring

lemma subst_exp_nat_smul {f : PowerSeries ℚ} (hf : constantCoeff f = 0) (k : ℕ) :
    (exp ℚ).subst ((k : ℚ) • f) = ((exp ℚ).subst f) ^ k := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_smul, pow_zero]
    rw [subst_zero_eq_C_constantCoeff, constantCoeff_exp]
    rfl
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, pow_succ,
      subst_exp_add (by rw [smul_eq_C_mul, map_mul, constantCoeff_C, hf, mul_zero]) hf, ih]

lemma subst_exp_eq_of_log_deriv {Φ H : PowerSeries ℚ} (hΦ : constantCoeff Φ = 1)
    (hH : constantCoeff H = 0) (hd : d⁄dX ℚ H * Φ = d⁄dX ℚ Φ) :
    (exp ℚ).subst H = Φ := by
  refine eq_of_log_deriv_eq (constantCoeff_subst_exp hH) hΦ ?_
  rw [derivative_subst_exp hH]
  calc (exp ℚ).subst H * d⁄dX ℚ H * Φ = (exp ℚ).subst H * (d⁄dX ℚ H * Φ) := by ring
    _ = (exp ℚ).subst H * d⁄dX ℚ Φ := by rw [hd]

lemma coeff_X_pow_mul_self (k m : ℕ) (f : PowerSeries ℚ) :
    coeff (k + m) (X ^ k * f) = coeff m f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + m = (k + m) + 1 by omega, pow_succ', mul_assoc, coeff_succ_X_mul, ih]

lemma coeff_X_pow_mul_lt {k m : ℕ} (h : m < k) (f : PowerSeries ℚ) :
    coeff m (X ^ k * f) = 0 := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero =>
      rw [pow_succ', mul_assoc, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
    | succ m =>
      rw [pow_succ', mul_assoc, coeff_succ_X_mul]
      exact ih (by omega)

lemma coeff_pow_eq_zero_of_lt {g : PowerSeries ℚ} (hg : constantCoeff g = 0)
    {d m : ℕ} (h : m < d) : coeff m (g ^ d) = 0 := by
  have hgX : ∃ q : PowerSeries ℚ, g = X * q := by
    refine ⟨PowerSeries.mk fun n => coeff (n + 1) g, ?_⟩
    ext n
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul, hg]
    | succ n => rw [coeff_succ_X_mul, coeff_mk]
  obtain ⟨q, rfl⟩ := hgX
  rw [mul_pow]
  exact coeff_X_pow_mul_lt h (q ^ d)

lemma lagrange_basis_zero {Φ : PowerSeries ℚ} (hΦ : constantCoeff Φ = 1)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    coeff (n - 1) ((X * Φ⁻¹) ^ (k - 1) * d⁄dX ℚ (X * Φ⁻¹) * Φ ^ n) = 0 := by
  set g : PowerSeries ℚ := X * Φ⁻¹
  have hΦ0 : constantCoeff Φ ≠ 0 := by rw [hΦ]; exact one_ne_zero
  have hgΦ : g * Φ = X := by
    dsimp only [g]
    rw [mul_assoc, inv_mul_cancel_of_constantCoeff_ne_zero hΦ0, mul_one]
  have hdg : d⁄dX ℚ g * Φ = 1 - g * d⁄dX ℚ Φ := by
    have h1 := congrArg (d⁄dX ℚ) hgΦ
    rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul] at h1
    linear_combination h1
  set d := n - k
  have hd1 : 1 ≤ d := by omega
  have hn_eq : n = (k - 1) + 1 + d := by omega
  have halg : (d : ℚ) • (g ^ (k - 1) * d⁄dX ℚ g * Φ ^ n) =
      (d : ℚ) • (X ^ (k - 1) * Φ ^ d) - X ^ k * d⁄dX ℚ (Φ ^ d) := by
    rw [hn_eq, pow_add, pow_add, pow_one, derivative_pow]
    have hpow_g : g ^ (k - 1) * Φ ^ (k - 1) = X ^ (k - 1) := by rw [← mul_pow, hgΦ]
    have hΦd : Φ ^ d = Φ * Φ ^ (d - 1) := by
      conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    have hXk : X ^ k = X ^ (k - 1) * (g * Φ) := by
      rw [hgΦ]
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [pow_add, pow_one]
    rw [smul_eq_C_mul, smul_eq_C_mul, hXk]
    calc (C (d : ℚ)) * (g ^ (k - 1) * d⁄dX ℚ g * (Φ ^ (k - 1) * Φ * Φ ^ d))
        = (C (d : ℚ)) * ((g ^ (k - 1) * Φ ^ (k - 1)) * (d⁄dX ℚ g * Φ) * Φ ^ d) := by ring
      _ = (C (d : ℚ)) * (X ^ (k - 1) * (1 - g * d⁄dX ℚ Φ) * Φ ^ d) := by rw [hpow_g, hdg]
      _ = (C (d : ℚ)) * (X ^ (k - 1) * Φ ^ d) -
            X ^ (k - 1) * g * (Φ * Φ ^ (d - 1)) * (C (d : ℚ) * d⁄dX ℚ Φ) := by
          rw [← hΦd]; ring
      _ = (C (d : ℚ)) * (X ^ (k - 1) * Φ ^ d) -
            X ^ (k - 1) * (g * Φ) * ((d : PowerSeries ℚ) * Φ ^ (d - 1) * d⁄dX ℚ Φ) := by
          have : (C (d : ℚ) : PowerSeries ℚ) = (d : PowerSeries ℚ) := by simp
          rw [this]; ring
  have hcoeff := congrArg (coeff (n - 1)) halg
  have h1 : coeff (n - 1) ((d : ℚ) • (X ^ (k - 1) * Φ ^ d)) = (d : ℚ) * coeff d (Φ ^ d) := by
    rw [map_smul, show n - 1 = (k - 1) + d by omega, coeff_X_pow_mul_self, smul_eq_mul]
  have h2 : coeff (n - 1) (X ^ k * d⁄dX ℚ (Φ ^ d)) = (d : ℚ) * coeff d (Φ ^ d) := by
    rw [show n - 1 = k + (d - 1) by omega, coeff_X_pow_mul_self, coeff_derivative,
      show (d - 1) + 1 = d by omega]
    have hdc : ((d - 1 : ℕ) : ℚ) + 1 = (d : ℚ) := by exact_mod_cast (show d - 1 + 1 = d by omega)
    rw [hdc, mul_comm]
  rw [map_smul, map_sub, h1, h2, sub_self, smul_eq_mul] at hcoeff
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp hcoeff).resolve_left hd_ne

lemma lagrange_basis_one {Φ : PowerSeries ℚ} (hΦ : constantCoeff Φ = 1)
    {n : ℕ} (hn : 1 ≤ n) :
    coeff (n - 1) ((X * Φ⁻¹) ^ (n - 1) * d⁄dX ℚ (X * Φ⁻¹) * Φ ^ n) = 1 := by
  set g : PowerSeries ℚ := X * Φ⁻¹
  have hΦ0 : constantCoeff Φ ≠ 0 := by rw [hΦ]; exact one_ne_zero
  have hgΦ : g * Φ = X := by
    dsimp only [g]
    rw [mul_assoc, inv_mul_cancel_of_constantCoeff_ne_zero hΦ0, mul_one]
  have hdg : d⁄dX ℚ g * Φ = 1 - g * d⁄dX ℚ Φ := by
    have h1 := congrArg (d⁄dX ℚ) hgΦ
    rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul] at h1
    linear_combination h1
  have halg : g ^ (n - 1) * d⁄dX ℚ g * Φ ^ n = X ^ (n - 1) - X ^ n * (Φ⁻¹ * d⁄dX ℚ Φ) := by
    have hn_eq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn_eq, pow_add, pow_one]
    have hpow_g : g ^ (n - 1) * Φ ^ (n - 1) = X ^ (n - 1) := by rw [← mul_pow, hgΦ]
    have hXn : (X : PowerSeries ℚ) ^ n = X ^ (n - 1) * X := by
      conv_lhs => rw [hn_eq]
      rw [pow_add, pow_one]
    calc g ^ (n - 1) * d⁄dX ℚ g * (Φ ^ (n - 1) * Φ)
        = (g ^ (n - 1) * Φ ^ (n - 1)) * (d⁄dX ℚ g * Φ) := by ring
      _ = X ^ (n - 1) * (1 - g * d⁄dX ℚ Φ) := by rw [hpow_g, hdg]
      _ = X ^ (n - 1) - (X ^ (n - 1) * X) * (Φ⁻¹ * d⁄dX ℚ Φ) := by dsimp only [g]; ring
      _ = X ^ (n - 1) - X ^ n * (Φ⁻¹ * d⁄dX ℚ Φ) := by rw [hXn]
  rw [halg, map_sub, coeff_X_pow_self (R := ℚ), coeff_X_pow_mul_lt (show n - 1 < n by omega), sub_zero]

lemma coeff_mul_eq_zero_of_lt {A B : PowerSeries ℚ} {n : ℕ}
    (hA : ∀ j ≤ n, coeff j A = 0) : coeff n (A * B) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx1 : x.1 ≤ n := by
    have : x.1 + x.2 = n := by simpa using hx
    omega
  rw [hA x.1 hx1, zero_mul]

lemma lagrange_coeff_extract {Φ : PowerSeries ℚ} (hΦ : constantCoeff Φ = 1)
    (F : PowerSeries ℚ) {n : ℕ} (hn : 1 ≤ n) :
    coeff (n - 1) (d⁄dX ℚ (F.subst (X * Φ⁻¹)) * Φ ^ n) = (n : ℚ) * coeff n F := by
  set g : PowerSeries ℚ := X * Φ⁻¹
  have hg0 : constantCoeff g = 0 := by
    dsimp only [g]
    rw [map_mul, constantCoeff_X, zero_mul]
  have hgs : HasSubst g := hasSubst_of_constantCoeff_zero hg0
  set P : PowerSeries ℚ := ∑ k ∈ Finset.range (n + 1), C (coeff k F) * X ^ k
  set R : PowerSeries ℚ := F - P
  have hF_eq : F = P + R := by dsimp only [R]; ring
  have hR_zero : ∀ k ≤ n, coeff k R = 0 := by
    intro k hk
    dsimp only [R, P]
    rw [map_sub, map_sum, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      rw [coeff_C_mul_X_pow, if_neg hbk.symm]
    · intro hk'
      exfalso; exact hk' (Finset.mem_range.mpr (by omega))
  have hR_deriv : ∀ j ≤ n - 1, coeff j ((d⁄dX ℚ R).subst g) = 0 := by
    intro j hj
    rw [coeff_subst' hgs]
    refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    by_cases hdj : d ≤ j
    · have : coeff d (d⁄dX ℚ R) = 0 := by
        rw [coeff_derivative, hR_zero (d + 1) (by omega), zero_mul]
      simp [this]
    · rw [coeff_pow_eq_zero_of_lt hg0 (by omega), smul_zero]
  have hR_term : coeff (n - 1) (d⁄dX ℚ (R.subst g) * Φ ^ n) = 0 := by
    rw [derivative_subst hgs, mul_assoc]
    exact coeff_mul_eq_zero_of_lt hR_deriv
  have hP_subst : P.subst g = ∑ k ∈ Finset.range (n + 1), C (coeff k F) * g ^ k := by
    dsimp only [P]
    rw [← coe_substAlgHom hgs, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, coe_substAlgHom hgs, subst_C, subst_X hgs]
    rfl
  have hP_deriv : d⁄dX ℚ (P.subst g) * Φ ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (coeff k F * (k : ℚ)) • (g ^ (k - 1) * d⁄dX ℚ g * Φ ^ n) := by
    rw [hP_subst, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, derivative_C, derivative_pow, smul_eq_mul, smul_eq_mul,
      mul_zero, add_zero, smul_eq_C_mul, C.map_mul]
    have hCk : (C (k : ℚ) : PowerSeries ℚ) = (k : PowerSeries ℚ) := by simp
    rw [hCk]; ring
  conv_lhs => rw [hF_eq]
  rw [subst_add hgs, map_add, add_mul, map_add, hR_term, add_zero,
    hP_deriv, map_sum, Finset.sum_eq_single n]
  · rw [map_smul, lagrange_basis_one hΦ hn, smul_eq_mul, mul_one, mul_comm]
  · intro k hk hkn
    rw [map_smul, smul_eq_mul]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have hklt : k < n := by have := Finset.mem_range.mp hk; omega
      rw [lagrange_basis_zero hΦ hkpos hklt, mul_zero]
  · intro hn'
    exfalso; exact hn' (Finset.mem_range.mpr (by omega))

lemma subst_lagrange_step {Φ : PowerSeries ℚ} (hΦ : constantCoeff Φ = 1) :
    let L : PowerSeries ℚ := PowerSeries.mk fun k => if k = 0 then 0 else coeff k (Φ ^ k) / k
    let V : PowerSeries ℚ := (exp ℚ).subst L
    V.subst (X * Φ⁻¹) = Φ := by
  intro L V
  set g : PowerSeries ℚ := X * Φ⁻¹
  have hΦ0 : constantCoeff Φ ≠ 0 := by rw [hΦ]; exact one_ne_zero
  have hg0 : constantCoeff g = 0 := by
    dsimp only [g]; rw [map_mul, constantCoeff_X, zero_mul]
  have hL0 : constantCoeff L = 0 := by
    rw [← coeff_zero_eq_constantCoeff]; simp [L]
  have hgs : HasSubst g := hasSubst_of_constantCoeff_zero hg0
  have hLs : HasSubst L := hasSubst_of_constantCoeff_zero hL0
  have hV_eq : V.subst g = (exp ℚ).subst (L.subst g) :=
    subst_comp_subst_apply hLs hgs (exp ℚ)
  rw [hV_eq]
  have hH0 : constantCoeff (L.subst g) = 0 := by
    rw [constantCoeff_subst_of_zero hg0, hL0]
  refine subst_exp_eq_of_log_deriv hΦ hH0 ?_
  set D : PowerSeries ℚ := d⁄dX ℚ (L.subst g) - d⁄dX ℚ Φ * Φ⁻¹
  suffices hD : D = 0 by
    have hsub : d⁄dX ℚ (L.subst g) = d⁄dX ℚ Φ * Φ⁻¹ := sub_eq_zero.mp hD
    rw [hsub, mul_assoc, inv_mul_cancel_of_constantCoeff_ne_zero hΦ0, mul_one]
  have hD_orth : ∀ m : ℕ, coeff m (D * Φ ^ (m + 1)) = 0 := by
    intro m
    set n := m + 1
    have hn : 1 ≤ n := by omega
    have h1 : coeff (n - 1) (d⁄dX ℚ (L.subst g) * Φ ^ n) = coeff n (Φ ^ n) := by
      rw [lagrange_coeff_extract hΦ L hn]
      have hLn : coeff n L = coeff n (Φ ^ n) / n := by
        dsimp only [L]; rw [coeff_mk, if_neg (by omega)]
      rw [hLn]
      have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have h2 : coeff (n - 1) (d⁄dX ℚ Φ * Φ⁻¹ * Φ ^ n) = coeff n (Φ ^ n) := by
      have hpow : Φ⁻¹ * Φ ^ n = Φ ^ (n - 1) := by
        conv_lhs => rw [show n = 1 + (n - 1) by omega]
        rw [pow_add, pow_one, ← mul_assoc,
          inv_mul_cancel_of_constantCoeff_ne_zero hΦ0, one_mul]
      rw [mul_assoc, hpow]
      have hderiv : d⁄dX ℚ (Φ ^ n) = (n : ℚ) • (d⁄dX ℚ Φ * Φ ^ (n - 1)) := by
        rw [derivative_pow, smul_eq_C_mul]
        have hCn : (C (n : ℚ) : PowerSeries ℚ) = (n : PowerSeries ℚ) := by simp
        rw [hCn]; ring
      have hc := congrArg (coeff (n - 1)) hderiv
      rw [coeff_derivative, show n - 1 + 1 = n by omega, map_smul, smul_eq_mul] at hc
      have hnc : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
      rw [hnc] at hc
      have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      nlinarith
    have hDmul : D * Φ ^ n = d⁄dX ℚ (L.subst g) * Φ ^ n - d⁄dX ℚ Φ * Φ⁻¹ * Φ ^ n := by
      dsimp only [D]; ring
    change coeff (n - 1) (D * Φ ^ n) = 0
    rw [hDmul, map_sub, h1, h2, sub_self]
  ext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h0 := hD_orth m
    rw [coeff_mul, Finset.sum_eq_single (m, 0)] at h0
    · rw [coeff_zero_eq_constantCoeff, map_pow, hΦ, one_pow, mul_one] at h0
      exact h0
    · intro x hx hxm
      have hxsum : x.1 + x.2 = m := by simpa using hx
      have hx1 : x.1 < m := by
        rcases eq_or_lt_of_le (show x.1 ≤ m by omega) with heq | hlt
        · exfalso; apply hxm; ext <;> simp <;> omega
        · exact hlt
      rw [ih x.1 hx1, map_zero, zero_mul]
    · intro hmem
      exfalso; exact hmem (by simp)

lemma USeries_subst_inv_pow (i : ℕ) :
    (USeries i).subst (X * (USeries 0)⁻¹ ^ i) = USeries 0 := by
  induction i with
  | zero =>
    simp only [pow_zero, mul_one, X_subst]
  | succ i ih =>
    have hstep : (USeries (i + 1)).subst (X * (USeries i)⁻¹) = USeries i :=
      subst_lagrange_step (constantCoeff_USeries i)
    set z : PowerSeries ℚ := X * (USeries 0)⁻¹ ^ i
    have hz0 : constantCoeff z = 0 := by
      dsimp only [z]; rw [map_mul, constantCoeff_X, zero_mul]
    have hzs : HasSubst z := hasSubst_of_constantCoeff_zero hz0
    have ha0 : constantCoeff (X * (USeries i)⁻¹) = 0 := by
      rw [map_mul, constantCoeff_X, zero_mul]
    have has : HasSubst (X * (USeries i)⁻¹) := hasSubst_of_constantCoeff_zero ha0
    have h1 := congrArg (fun f : PowerSeries ℚ => PowerSeries.subst z f) hstep
    rw [subst_comp_subst_apply has hzs, ih] at h1
    have harg : (X * (USeries i)⁻¹).subst z = X * (USeries 0)⁻¹ ^ (i + 1) := by
      rw [subst_mul hzs, subst_X hzs,
        subst_inv_eq_inv_subst (by rw [constantCoeff_USeries]; exact one_ne_zero) hz0, ih]
      dsimp only [z]
      rw [pow_succ]; ring
    rwa [harg] at h1

theorem mul_A_eq_coeff_U_pow (i m : ℕ) (hi : 1 ≤ i) (hm : 1 ≤ m) :
    (i : ℚ) * A i m = coeff m (USeries 0 ^ (i * m)) := by
  set U := USeries 0
  set Φ := U ^ i
  have hU1 : constantCoeff U = 1 := constantCoeff_USeries 0
  have hU0 : constantCoeff U ≠ 0 := by rw [hU1]; exact one_ne_zero
  have hΦ1 : constantCoeff Φ = 1 := by dsimp only [Φ]; rw [map_pow, hU1, one_pow]
  have hΦ0 : constantCoeff Φ ≠ 0 := by rw [hΦ1]; exact one_ne_zero
  have hΦinv : Φ⁻¹ = U⁻¹ ^ i := inv_pow_eq_pow_inv hU0 i
  set g : PowerSeries ℚ := X * Φ⁻¹
  have hg0 : constantCoeff g = 0 := by
    dsimp only [g]; rw [map_mul, constantCoeff_X, zero_mul]
  have hgs : HasSubst g := hasSubst_of_constantCoeff_zero hg0
  have hg_eq : g = X * U⁻¹ ^ i := by dsimp only [g]; rw [hΦinv]
  set H : PowerSeries ℚ := (i : ℚ) • (LSeries i).subst g
  have hL0 : constantCoeff (LSeries i) = 0 := constantCoeff_LSeries i
  have hLg0 : constantCoeff ((LSeries i).subst g) = 0 := by
    rw [constantCoeff_subst_of_zero hg0, hL0]
  have hH0 : constantCoeff H = 0 := by
    dsimp only [H]; rw [smul_eq_C_mul, map_mul, constantCoeff_C, hLg0, mul_zero]
  have hexpH : (exp ℚ).subst H = Φ := by
    dsimp only [H]
    rw [subst_exp_nat_smul hLg0 i, ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hL0) hgs]
    change ((USeries i).subst g) ^ i = U ^ i
    rw [hg_eq, USeries_subst_inv_pow i]
  have hderivH : d⁄dX ℚ Φ = Φ * d⁄dX ℚ H := by
    rw [← hexpH, derivative_subst_exp hH0]
  have hmul : d⁄dX ℚ H * Φ ^ m = d⁄dX ℚ Φ * Φ ^ (m - 1) := by
    rw [hderivH]
    conv_lhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one]
    ring
  have hc := congrArg (coeff (m - 1)) hmul
  have hlhs : coeff (m - 1) (d⁄dX ℚ H * Φ ^ m) = (i : ℚ) * A i m := by
    dsimp only [H]
    rw [(d⁄dX ℚ).map_smul, smul_mul_assoc, map_smul, lagrange_coeff_extract hΦ1 (LSeries i) hm,
      smul_eq_mul]
    have hLm : coeff m (LSeries i) = A i m / m := by
      dsimp only [LSeries]; rw [coeff_mk, if_neg (by omega)]
    rw [hLm]
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hrhs : coeff (m - 1) (d⁄dX ℚ Φ * Φ ^ (m - 1)) = coeff m (U ^ (i * m)) := by
    have hdp : d⁄dX ℚ (Φ ^ m) = (m : ℚ) • (d⁄dX ℚ Φ * Φ ^ (m - 1)) := by
      rw [derivative_pow, smul_eq_C_mul]
      have hCm : (C (m : ℚ) : PowerSeries ℚ) = (m : PowerSeries ℚ) := by simp
      rw [hCm]; ring
    have hc2 := congrArg (coeff (m - 1)) hdp
    rw [coeff_derivative, show m - 1 + 1 = m by omega, map_smul, smul_eq_mul] at hc2
    have hmc : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by exact_mod_cast (show m - 1 + 1 = m by omega)
    rw [hmc] at hc2
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hEq : coeff (m - 1) (d⁄dX ℚ Φ * Φ ^ (m - 1)) = coeff m (Φ ^ m) := by nlinarith
    rw [hEq]
    dsimp only [Φ]
    rw [← pow_mul]
  rw [hlhs, hrhs] at hc
  exact hc

/- ## Module 2: `VpGe`, Strong Relative Jacobsthal Congruence, and `g_k` Valuation -/

def VpGe (p : ℕ) (e : ℤ) (q : ℚ) : Prop :=
  q = 0 ∨ e ≤ padicValRat p q

lemma vpGe_zero (p : ℕ) (e : ℤ) : VpGe p e 0 := Or.inl rfl

lemma vpGe_mono {p : ℕ} {e₁ e₂ : ℤ} {q : ℚ} (hle : e₁ ≤ e₂) (hq : VpGe p e₂ q) :
    VpGe p e₁ q :=
  hq.elim Or.inl fun h => Or.inr (le_trans hle h)

lemma vpGe_neg {p : ℕ} {e : ℤ} {q : ℚ} (hq : VpGe p e q) : VpGe p e (-q) := by
  rcases hq with rfl | h
  · left; simp
  · right; rwa [padicValRat.neg]

lemma vpGe_add {p : ℕ} [Fact p.Prime] {e : ℤ} {x y : ℚ}
    (hx : VpGe p e x) (hy : VpGe p e y) : VpGe p e (x + y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · rw [add_zero]; exact Or.inr hx
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  · exact Or.inr (le_trans (le_min hx hy) (padicValRat.min_le_padicValRat_add hxy))

lemma vpGe_sub {p : ℕ} [Fact p.Prime] {e : ℤ} {x y : ℚ}
    (hx : VpGe p e x) (hy : VpGe p e y) : VpGe p e (x - y) := by
  rw [sub_eq_add_neg]
  exact vpGe_add hx (vpGe_neg hy)

lemma vpGe_mul {p : ℕ} [Fact p.Prime] {e₁ e₂ : ℤ} {x y : ℚ}
    (hx : VpGe p e₁ x) (hy : VpGe p e₂ y) : VpGe p (e₁ + e₂) (x * y) := by
  rcases hx with rfl | hx
  · left; simp
  rcases hy with rfl | hy
  · left; simp
  by_cases hx0 : x = 0
  · left; simp [hx0]
  by_cases hy0 : y = 0
  · left; simp [hy0]
  right
  rw [padicValRat.mul hx0 hy0]
  omega

lemma vpGe_sum {ι : Type*} {p : ℕ} [Fact p.Prime] {e : ℤ} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, VpGe p e (f i)) : VpGe p e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [vpGe_zero]
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact vpGe_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma vpGe_prod {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (f : ι → ℚ) (e : ι → ℤ)
    (h : ∀ i ∈ s, VpGe p (e i) (f i)) : VpGe p (∑ i ∈ s, e i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    right; simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has]
    exact vpGe_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma vpGe_pow {p : ℕ} [Fact p.Prime] {e : ℤ} {x : ℚ} (hx : VpGe p e x) (k : ℕ) :
    VpGe p ((k : ℤ) * e) (x ^ k) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    right; simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact vpGe_mul ih hx

lemma vpGe_natCast {p : ℕ} (n : ℕ) : VpGe p (padicValNat p n : ℤ) (n : ℚ) := by
  by_cases hn : n = 0
  · subst hn; left; simp
  · right; rw [padicValRat_of_nat]

lemma vpGe_natCast_zero {p : ℕ} (n : ℕ) : VpGe p 0 (n : ℚ) :=
  vpGe_mono (Int.natCast_nonneg _) (vpGe_natCast n)

lemma vpGe_intCast_zero {p : ℕ} (z : ℤ) : VpGe p 0 (z : ℚ) := by
  by_cases hz : 0 ≤ z
  · lift z to ℕ using hz
    simpa using vpGe_natCast_zero (p := p) z
  · have hneg : 0 ≤ -z := by omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hneg
    have hzq : (z : ℚ) = -(n : ℚ) := by
      have : z = -(n : ℤ) := by omega
      rw [this]; push_cast; rfl
    rw [hzq]
    exact vpGe_neg (vpGe_natCast_zero (p := p) n)

lemma vpGe_p_pow {p : ℕ} [hp : Fact p.Prime] (k : ℕ) : VpGe p (k : ℤ) ((p : ℚ) ^ k) := by
  right
  rw [padicValRat.pow, padicValRat.self hp.out.one_lt, mul_one]

lemma vpGe_intCast_of_pow_dvd {p : ℕ} [Fact p.Prime] {z : ℤ} {k : ℕ}
    (h : (p : ℤ) ^ k ∣ z) : VpGe p (k : ℤ) (z : ℚ) := by
  obtain ⟨w, rfl⟩ := h
  push_cast
  simpa using vpGe_mul (vpGe_p_pow (p := p) k) (vpGe_intCast_zero (p := p) w)

lemma vpGe_of_nat_modEq {p : ℕ} [Fact p.Prime] {x y k : ℕ}
    (h : x ≡ y [MOD p ^ k]) : VpGe p (k : ℤ) ((x : ℚ) - (y : ℚ)) := by
  have hdvd : ((p ^ k : ℕ) : ℤ) ∣ (y : ℤ) - (x : ℤ) := Nat.modEq_iff_dvd.mp h
  have hdvd' : (p : ℤ) ^ k ∣ (x : ℤ) - (y : ℤ) := by
    have : (p : ℤ) ^ k ∣ -((y : ℤ) - (x : ℤ)) := dvd_neg.mpr (by simpa using hdvd)
    simpa [neg_sub] using this
  have hq := vpGe_intCast_of_pow_dvd (p := p) hdvd'
  push_cast at hq
  exact hq

lemma vpGe_div_nat {p : ℕ} [Fact p.Prime] {e : ℤ} {q : ℚ} {d : ℕ} (hd : d ≠ 0)
    (hq : VpGe p e q) : VpGe p (e - (padicValNat p d : ℤ)) (q / d) := by
  rcases hq with rfl | hq
  · left; simp
  by_cases hq0 : q = 0
  · left; simp [hq0]
  right
  rw [padicValRat.div hq0 (Nat.cast_ne_zero.mpr hd), ← padicValRat_of_nat]
  omega

lemma vpGe_div_nat_coprime {p : ℕ} [Fact p.Prime] {e : ℤ} {q : ℚ} {d : ℕ}
    (hd : ¬ p ∣ d) (hq : VpGe p e q) : VpGe p e (q / d) := by
  have hd0 : d ≠ 0 := fun h => hd (h ▸ dvd_zero p)
  have hv0 : padicValNat p d = 0 := padicValNat.eq_zero_of_not_dvd hd
  simpa [hv0] using vpGe_div_nat hd0 hq

lemma vpGe_iff_ratCong {p : ℕ} (e : ℕ) (x y : ℚ) :
    RatCong p e x y ↔ VpGe p (e : ℤ) (x - y) := by
  unfold RatCong VpGe
  rw [sub_eq_zero]

lemma prod_one_add_cubic {α R : Type*} [CommRing R] (s : Finset α) (f : α → R)
    {x : R} (hx : x ^ 3 = 0) :
    2 * ∏ r ∈ s, (1 + x * f r) =
      2 + 2 * x * (∑ r ∈ s, f r) + x ^ 2 * ((∑ r ∈ s, f r) ^ 2 - ∑ r ∈ s, (f r) ^ 2) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, Finset.sum_insert has]
    have hmul : 2 * ((1 + x * f a) * ∏ r ∈ s, (1 + x * f r)) =
        (1 + x * f a) * (2 * ∏ r ∈ s, (1 + x * f r)) := by ring
    rw [hmul, ih]
    linear_combination (f a * ((∑ r ∈ s, f r) ^ 2 - ∑ r ∈ s, (f r) ^ 2)) * hx

def QBlock (p u c : ℕ) : ℕ :=
  ∏ r ∈ (Finset.range (p ^ u)).filter (fun r => ¬ p ∣ r), (c * p ^ u + r)

lemma not_dvd_QBlock {p u c : ℕ} (hp : p.Prime) (hu : 1 ≤ u) :
    ¬ p ∣ QBlock p u c := by
  unfold QBlock
  rw [hp.prime.dvd_finsetProd_iff]
  rintro ⟨r, hr, hdvd⟩
  have hrp : ¬ p ∣ r := (Finset.mem_filter.mp hr).2
  have hpM : p ∣ c * p ^ u := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) c
  exact hrp ((Nat.dvd_add_right hpM).mp hdvd)

lemma QBlock_modEq {p u c : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hu : 1 ≤ u) :
    QBlock p u c ≡ QBlock p u 0 [MOD p ^ (3 * u)] := by
  set M := p ^ u
  set N := p ^ (3 * u)
  set U := (Finset.range M).filter (fun r => ¬ p ∣ r)
  have hM_pos : 0 < M := pow_pos hp.pos u
  have hp_dvd_M : p ∣ M := dvd_pow_self p (by omega)
  have hM3 : (M : ZMod N) ^ 3 = 0 := by
    norm_cast
    rw [show M ^ 3 = N by dsimp only [M, N]; rw [← pow_mul, mul_comm]]
    exact ZMod.natCast_self N
  have hcop_N : ∀ r : ℕ, ¬ p ∣ r → Nat.Coprime r N := fun r hr =>
    (hp.coprime_iff_not_dvd.mpr hr).symm.pow_right _
  have hmul_inv : ∀ r : ℕ, ¬ p ∣ r → (r : ZMod N) * (r : ZMod N)⁻¹ = 1 := fun r hr =>
    ZMod.coe_mul_inv_eq_one r (hcop_N r hr)
  have h2_ndvd : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have h3_ndvd : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have h2i : (2 : ZMod N) * (2 : ZMod N)⁻¹ = 1 := by simpa using hmul_inv 2 h2_ndvd
  have h3i : (3 : ZMod N) * (3 : ZMod N)⁻¹ = 1 := by simpa using hmul_inv 3 h3_ndvd
  have hmul_M2 : ∀ a b : ZMod N, (∃ k : ZMod N, a - b = (M : ZMod N) * k) →
      (M : ZMod N) ^ 2 * a = (M : ZMod N) ^ 2 * b := by
    rintro a b ⟨k, hk⟩
    linear_combination (M : ZMod N) ^ 2 * hk + k * hM3
  -- Bijection r ↦ (2 * r) % M on U gives M^2 * ∑ r ∈ U, r⁻¹^2 = 0
  set S2 : ZMod N := ∑ r ∈ U, (r : ZMod N)⁻¹ ^ 2
  have hM2_S2 : (M : ZMod N) ^ 2 * S2 = 0 := by
    let φ : ℕ → ℕ := fun r => (2 * r) % M
    have hφ_mem : ∀ r ∈ U, φ r ∈ U := by
      intro r hr
      have hr' := Finset.mem_filter.mp hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM_pos), ?_⟩
      intro hdvd
      have hd2r : p ∣ 2 * r := by
        have hdiv : 2 * r = M * (2 * r / M) + φ r := (Nat.div_add_mod (2 * r) M).symm
        rw [hdiv]
        exact dvd_add (dvd_mul_of_dvd_left hp_dvd_M _) hdvd
      rcases hp.dvd_mul.mp hd2r with h2 | hr2
      · exact h2_ndvd h2
      · exact hr'.2 hr2
    have hφ_inj : ∀ r₁ ∈ U, ∀ r₂ ∈ U, φ r₁ = φ r₂ → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < M := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
      have h2 : r₂ < M := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      have hmod : 2 * r₁ ≡ 2 * r₂ [MOD M] := heq
      have hcop2M : Nat.Coprime 2 M := (hp.coprime_iff_not_dvd.mpr h2_ndvd).symm.pow_right u
      have hmod' : r₁ ≡ r₂ [MOD M] := Nat.ModEq.cancel_left_of_coprime hcop2M.symm hmod
      rwa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod'
    have hφ_img : U.image φ = U := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
        exact hφ_mem r hr
      · rw [Finset.card_image_of_injOn (fun a ha b hb h => hφ_inj a ha b hb h)]
    have hsum_eq : ∑ r ∈ U, (φ r : ZMod N)⁻¹ ^ 2 = S2 := by
      dsimp only [S2]
      conv_rhs => rw [← hφ_img]
      rw [Finset.sum_image (fun a ha b hb h => hφ_inj a ha b hb h)]
    have hterm_eq : ∀ r ∈ U,
        (M : ZMod N) ^ 2 * (φ r : ZMod N)⁻¹ ^ 2 =
        (M : ZMod N) ^ 2 * ((2 : ZMod N)⁻¹ ^ 2 * (r : ZMod N)⁻¹ ^ 2) := by
      intro r hr
      have hrp : ¬ p ∣ r := (Finset.mem_filter.mp hr).2
      have hφp : ¬ p ∣ φ r := (Finset.mem_filter.mp (hφ_mem r hr)).2
      have hdiff : ((2 * r : ℕ) : ZMod N) - (φ r : ZMod N) =
          (M : ZMod N) * ((2 * r / M : ℕ) : ZMod N) := by
        have hdiv : 2 * r = M * (2 * r / M) + φ r := (Nat.div_add_mod (2 * r) M).symm
        have hcast : ((2 * r : ℕ) : ZMod N) = ((M * (2 * r / M) + φ r : ℕ) : ZMod N) :=
          congrArg Nat.cast hdiv
        push_cast at hcast ⊢
        linear_combination hcast
      have h2r_inv : ((2 * r : ℕ) : ZMod N) * ((2 : ZMod N)⁻¹ * (r : ZMod N)⁻¹) = 1 := by
        push_cast
        have hri := hmul_inv r hrp
        calc (2 : ZMod N) * (r : ZMod N) * ((2 : ZMod N)⁻¹ * (r : ZMod N)⁻¹)
            = ((2 : ZMod N) * (2 : ZMod N)⁻¹) * ((r : ZMod N) * (r : ZMod N)⁻¹) := by ring
          _ = 1 * 1 := by rw [h2i, hri]
          _ = 1 := one_mul 1
      have hφ_inv : (φ r : ZMod N) * (φ r : ZMod N)⁻¹ = 1 := hmul_inv (φ r) hφp
      have hinv_diff : (φ r : ZMod N)⁻¹ - (2 : ZMod N)⁻¹ * (r : ZMod N)⁻¹ =
          (M : ZMod N) * (((2 * r / M : ℕ) : ZMod N) * (φ r : ZMod N)⁻¹ * ((2 : ZMod N)⁻¹ * (r : ZMod N)⁻¹)) := by
        linear_combination
          ((φ r : ZMod N)⁻¹ * ((2 : ZMod N)⁻¹ * (r : ZMod N)⁻¹)) * hdiff
          - (φ r : ZMod N)⁻¹ * h2r_inv + ((2 : ZMod N)⁻¹ * (r : ZMod N)⁻¹) * hφ_inv
      refine hmul_M2 _ _ ⟨(((2 * r / M : ℕ) : ZMod N) * (φ r : ZMod N)⁻¹ *
          ((2 : ZMod N)⁻¹ * (r : ZMod N)⁻¹)) * ((φ r : ZMod N)⁻¹ + (2 : ZMod N)⁻¹ * (r : ZMod N)⁻¹), ?_⟩
      linear_combination ((φ r : ZMod N)⁻¹ + (2 : ZMod N)⁻¹ * (r : ZMod N)⁻¹) * hinv_diff
    have hscaled : (M : ZMod N) ^ 2 * S2 = (2 : ZMod N)⁻¹ ^ 2 * ((M : ZMod N) ^ 2 * S2) := by
      calc (M : ZMod N) ^ 2 * S2
          = (M : ZMod N) ^ 2 * ∑ r ∈ U, (φ r : ZMod N)⁻¹ ^ 2 := by rw [hsum_eq]
        _ = ∑ r ∈ U, (M : ZMod N) ^ 2 * (φ r : ZMod N)⁻¹ ^ 2 := by rw [Finset.mul_sum]
        _ = ∑ r ∈ U, (M : ZMod N) ^ 2 * ((2 : ZMod N)⁻¹ ^ 2 * (r : ZMod N)⁻¹ ^ 2) :=
            Finset.sum_congr rfl hterm_eq
        _ = (2 : ZMod N)⁻¹ ^ 2 * ((M : ZMod N) ^ 2 * S2) := by
            dsimp only [S2]; rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
    have h4 : (4 : ZMod N) * ((M : ZMod N) ^ 2 * S2) = (M : ZMod N) ^ 2 * S2 := by
      calc (4 : ZMod N) * ((M : ZMod N) ^ 2 * S2)
          = (4 : ZMod N) * ((2 : ZMod N)⁻¹ ^ 2 * ((M : ZMod N) ^ 2 * S2)) := by
            conv_lhs => rw [hscaled]
        _ = ((2 : ZMod N) * (2 : ZMod N)⁻¹) ^ 2 * ((M : ZMod N) ^ 2 * S2) := by ring
        _ = (M : ZMod N) ^ 2 * S2 := by rw [h2i]; ring
    have h3 : (3 : ZMod N) * ((M : ZMod N) ^ 2 * S2) = 0 := by linear_combination h4
    calc (M : ZMod N) ^ 2 * S2
        = ((3 : ZMod N) * (3 : ZMod N)⁻¹) * ((M : ZMod N) ^ 2 * S2) := by rw [h3i, one_mul]
      _ = (3 : ZMod N)⁻¹ * ((3 : ZMod N) * ((M : ZMod N) ^ 2 * S2)) := by ring
      _ = 0 := by rw [h3, mul_zero]
  -- Involution r ↦ M - r on U gives M * ∑ r ∈ U, r⁻¹ = 0
  set S1 : ZMod N := ∑ r ∈ U, (r : ZMod N)⁻¹
  have hM_S1 : (M : ZMod N) * S1 = 0 := by
    let ψ : ℕ → ℕ := fun r => M - r
    have hψ_mem : ∀ r ∈ U, ψ r ∈ U := by
      intro r hr
      have hr' := Finset.mem_filter.mp hr
      have hr_lt : r < M := Finset.mem_range.mp hr'.1
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h => hr'.2 (h ▸ dvd_zero p)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [ψ]; omega), ?_⟩
      intro hdvd
      have : p ∣ r := by
        have hsum : M - r + r = M := Nat.sub_add_cancel (le_of_lt hr_lt)
        exact (Nat.dvd_add_right hdvd).mp (hsum ▸ hp_dvd_M)
      exact hr'.2 this
    have hψ_inj : ∀ r₁ ∈ U, ∀ r₂ ∈ U, ψ r₁ = ψ r₂ → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < M := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
      have h2 : r₂ < M := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      dsimp only [ψ] at heq; omega
    have hψ_img : U.image ψ = U := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro y hy; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy; exact hψ_mem r hr
      · rw [Finset.card_image_of_injOn (fun a ha b hb h => hψ_inj a ha b hb h)]
    have hsum_eq : ∑ r ∈ U, (ψ r : ZMod N)⁻¹ = S1 := by
      dsimp only [S1]
      conv_rhs => rw [← hψ_img]
      rw [Finset.sum_image (fun a ha b hb h => hψ_inj a ha b hb h)]
    have h2MS1 : (2 : ZMod N) * ((M : ZMod N) * S1) = -((M : ZMod N) ^ 2 * S2) := by
      have hpair : (2 : ZMod N) * ((M : ZMod N) * S1) =
          ∑ r ∈ U, (M : ZMod N) * ((r : ZMod N)⁻¹ + (ψ r : ZMod N)⁻¹) := by
        have : (2 : ZMod N) * ((M : ZMod N) * S1) = (M : ZMod N) * (S1 + S1) := by ring
        rw [this]
        conv_lhs => rhs; rhs; rw [← hsum_eq]
        dsimp only [S1]
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
      rw [hpair]
      have hrhs : -((M : ZMod N) ^ 2 * S2) = ∑ r ∈ U, -((M : ZMod N) ^ 2 * (r : ZMod N)⁻¹ ^ 2) := by
        dsimp only [S2]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [hrhs]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := Finset.mem_filter.mp hr
      have hr_lt : r < M := Finset.mem_range.mp hr'.1
      have hψp : ¬ p ∣ ψ r := (Finset.mem_filter.mp (hψ_mem r hr)).2
      have hri := hmul_inv r hr'.2
      have hψi := hmul_inv (ψ r) hψp
      have hadd : (r : ZMod N) + (ψ r : ZMod N) = (M : ZMod N) := by
        have hnat : r + ψ r = M := by dsimp only [ψ]; omega
        have hcast : ((r + ψ r : ℕ) : ZMod N) = (M : ZMod N) := congrArg Nat.cast hnat
        simpa using hcast
      have hstep1 : (r : ZMod N)⁻¹ + (ψ r : ZMod N)⁻¹ =
          (M : ZMod N) * ((r : ZMod N)⁻¹ * (ψ r : ZMod N)⁻¹) := by
        linear_combination ((r : ZMod N)⁻¹ * (ψ r : ZMod N)⁻¹) * hadd
          - (r : ZMod N)⁻¹ * hψi - (ψ r : ZMod N)⁻¹ * hri
      rw [hstep1, show (M : ZMod N) * ((M : ZMod N) * ((r : ZMod N)⁻¹ * (ψ r : ZMod N)⁻¹)) =
          (M : ZMod N) ^ 2 * ((r : ZMod N)⁻¹ * (ψ r : ZMod N)⁻¹) by ring]
      have hdiff : (r : ZMod N)⁻¹ * (ψ r : ZMod N)⁻¹ - (-((r : ZMod N)⁻¹ ^ 2)) =
          (M : ZMod N) * ((r : ZMod N)⁻¹ ^ 2 * (ψ r : ZMod N)⁻¹) := by
        linear_combination ((r : ZMod N)⁻¹ ^ 2 * (ψ r : ZMod N)⁻¹) * hadd
          - (r : ZMod N)⁻¹ ^ 2 * hψi - ((r : ZMod N)⁻¹ * (ψ r : ZMod N)⁻¹) * hri
      rw [show -((M : ZMod N) ^ 2 * (r : ZMod N)⁻¹ ^ 2) =
          (M : ZMod N) ^ 2 * (-((r : ZMod N)⁻¹ ^ 2)) by ring]
      exact hmul_M2 _ _ ⟨_, hdiff⟩
    rw [hM2_S2, neg_zero] at h2MS1
    calc (M : ZMod N) * S1
        = ((2 : ZMod N) * (2 : ZMod N)⁻¹) * ((M : ZMod N) * S1) := by rw [h2i, one_mul]
      _ = (2 : ZMod N)⁻¹ * ((2 : ZMod N) * ((M : ZMod N) * S1)) := by ring
      _ = 0 := by rw [h2MS1, mul_zero]
  -- Apply prod_one_add_cubic with x = c * M
  have hprod1 : ∏ r ∈ U, (1 + ((c : ZMod N) * (M : ZMod N)) * (r : ZMod N)⁻¹) = 1 := by
    have hx3 : ((c : ZMod N) * (M : ZMod N)) ^ 3 = 0 := by
      rw [mul_pow, hM3, mul_zero]
    have hcub := prod_one_add_cubic U (fun r => (r : ZMod N)⁻¹) hx3
    have hxS1 : ((c : ZMod N) * (M : ZMod N)) * S1 = 0 := by
      rw [mul_assoc, hM_S1, mul_zero]
    have hx2S1 : ((c : ZMod N) * (M : ZMod N)) ^ 2 * S1 ^ 2 = 0 := by
      rw [← mul_pow, hxS1, zero_pow (by decide)]
    have hx2S2 : ((c : ZMod N) * (M : ZMod N)) ^ 2 * S2 = 0 := by
      rw [mul_pow, mul_assoc, hM2_S2, mul_zero]
    have h2eq : (2 : ZMod N) * ∏ r ∈ U, (1 + ((c : ZMod N) * (M : ZMod N)) * (r : ZMod N)⁻¹) = 2 := by
      change (2 : ZMod N) * ∏ r ∈ U, (1 + ((c : ZMod N) * (M : ZMod N)) * (r : ZMod N)⁻¹) =
          2 + 2 * ((c : ZMod N) * (M : ZMod N)) * S1 +
            ((c : ZMod N) * (M : ZMod N)) ^ 2 * (S1 ^ 2 - S2) at hcub
      linear_combination hcub + 2 * hxS1 + hx2S1 - hx2S2
    calc ∏ r ∈ U, (1 + ((c : ZMod N) * (M : ZMod N)) * (r : ZMod N)⁻¹)
        = (2 : ZMod N)⁻¹ * ((2 : ZMod N) * ∏ r ∈ U, (1 + ((c : ZMod N) * (M : ZMod N)) * (r : ZMod N)⁻¹)) := by
          rw [← mul_assoc, mul_comm (2 : ZMod N)⁻¹, h2i, one_mul]
      _ = (2 : ZMod N)⁻¹ * 2 := by rw [h2eq]
      _ = 1 := by rw [mul_comm, h2i]
  -- Multiply by ∏ r ∈ U, r
  rw [← ZMod.natCast_eq_natCast_iff]
  unfold QBlock
  have hMcast : ((p ^ u : ℕ) : ZMod N) = (M : ZMod N) := rfl
  rw [Nat.cast_prod, Nat.cast_prod]
  simp only [Nat.cast_add, Nat.cast_mul, hMcast]
  change ∏ r ∈ U, ((c : ZMod N) * (M : ZMod N) + (r : ZMod N)) =
      ∏ r ∈ U, (((0 : ℕ) : ZMod N) * (M : ZMod N) + (r : ZMod N))
  calc ∏ r ∈ U, ((c : ZMod N) * (M : ZMod N) + (r : ZMod N))
      = ∏ r ∈ U, ((r : ZMod N) * (1 + ((c : ZMod N) * (M : ZMod N)) * (r : ZMod N)⁻¹)) := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have hri := hmul_inv r (Finset.mem_filter.mp hr).2
        linear_combination (c : ZMod N) * (M : ZMod N) * (-hri)
    _ = (∏ r ∈ U, (r : ZMod N)) * ∏ r ∈ U, (1 + ((c : ZMod N) * (M : ZMod N)) * (r : ZMod N)⁻¹) :=
        Finset.prod_mul_distrib
    _ = ∏ r ∈ U, (((0 : ℕ) : ZMod N) * (M : ZMod N) + (r : ZMod N)) := by
        rw [hprod1, mul_one]
        refine Finset.prod_congr rfl fun r _ => by simp

lemma factorial_block_step (a L : ℕ) :
    (a + L).factorial = a.factorial * ∏ i ∈ Finset.Icc 1 L, (a + i) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show a + (L + 1) = (a + L) + 1 by omega, Nat.factorial_succ, ih,
      Finset.prod_Icc_succ_top (by omega)]
    ring

lemma factorial_eq_mul_QBlock {p u : ℕ} (hp : p.Prime) (hu : 1 ≤ u) (K : ℕ) :
    (p ^ u * K).factorial =
      p ^ (p ^ (u - 1) * K) * (p ^ (u - 1) * K).factorial *
        ∏ c ∈ Finset.range K, QBlock p u c := by
  set M := p ^ u
  set M' := p ^ (u - 1)
  have hM_eq : M = p * M' := by
    dsimp only [M, M']
    conv_lhs => rw [show u = 1 + (u - 1) by omega]
    rw [pow_add, pow_one]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [mul_add, mul_one, mul_add, mul_one,
      factorial_block_step (M * K) M, factorial_block_step (M' * K) M',
      Finset.prod_range_succ, pow_add, ih]
    suffices hblock : ∏ i ∈ Finset.Icc 1 M, (M * K + i) =
        p ^ M' * (∏ j ∈ Finset.Icc 1 M', (M' * K + j)) * QBlock p u K by
      rw [hblock]; ring
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 M) (fun i => p ∣ i)]
    have hmul_part : ∏ i ∈ (Finset.Icc 1 M).filter (fun i => p ∣ i), (M * K + i) =
        p ^ M' * ∏ j ∈ Finset.Icc 1 M', (M' * K + j) := by
      have hset : (Finset.Icc 1 M).filter (fun i => p ∣ i) =
          (Finset.Icc 1 M').image (fun j => p * j) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hi1, hiM⟩, ⟨j, rfl⟩⟩
          refine ⟨j, ⟨?_, ?_⟩, rfl⟩
          · by_contra h0; have : j = 0 := by omega
            subst this; simp at hi1
          · rw [hM_eq] at hiM
            exact Nat.le_of_mul_le_mul_left hiM hp.pos
        · rintro ⟨j, ⟨hj1, hjM'⟩, rfl⟩
          refine ⟨⟨?_, ?_⟩, dvd_mul_right p j⟩
          · have := hp.one_lt; nlinarith
          · rw [hM_eq]; exact Nat.mul_le_mul_left p hjM'
      rw [hset, Finset.prod_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
      calc ∏ j ∈ Finset.Icc 1 M', (M * K + p * j)
          = ∏ j ∈ Finset.Icc 1 M', (p * (M' * K + j)) := by
            refine Finset.prod_congr rfl fun j _ => by rw [hM_eq]; ring
        _ = (∏ _j ∈ Finset.Icc 1 M', p) * ∏ j ∈ Finset.Icc 1 M', (M' * K + j) :=
            Finset.prod_mul_distrib
        _ = p ^ M' * ∏ j ∈ Finset.Icc 1 M', (M' * K + j) := by
            simp [Finset.prod_const, Nat.card_Icc]
    have hcop_part : ∏ i ∈ (Finset.Icc 1 M).filter (fun i => ¬ p ∣ i), (M * K + i) =
        QBlock p u K := by
      unfold QBlock
      have hset : (Finset.Icc 1 M).filter (fun i => ¬ p ∣ i) =
          (Finset.range M).filter (fun r => ¬ p ∣ r) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        constructor
        · rintro ⟨⟨_, hrM⟩, hrp⟩
          refine ⟨lt_of_le_of_ne hrM ?_, hrp⟩
          intro h; subst h; exact hrp (dvd_pow_self p (by omega))
        · rintro ⟨hrM, hrp⟩
          have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr fun h => hrp (h ▸ dvd_zero p)
          exact ⟨⟨hr1, le_of_lt hrM⟩, hrp⟩
      rw [hset]
      refine Finset.prod_congr rfl fun r _ => by ring
    rw [hmul_part, hcop_part]

lemma choose_block_identity {p u : ℕ} (hp : p.Prime) (hu : 1 ≤ u) {A B : ℕ} (hBA : B ≤ A) :
    Nat.choose (p ^ u * A) (p ^ u * B) *
      (∏ c ∈ Finset.range B, QBlock p u c) *
      (∏ c ∈ Finset.range (A - B), QBlock p u c) =
    Nat.choose (p ^ (u - 1) * A) (p ^ (u - 1) * B) *
      (∏ c ∈ Finset.range A, QBlock p u c) := by
  set M := p ^ u
  set M' := p ^ (u - 1)
  have h1 : Nat.choose (M * A) (M * B) * (M * B).factorial * (M * (A - B)).factorial =
      (M * A).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_left M hBA)
    rwa [← Nat.mul_sub_left_distrib] at this
  have h2 : Nat.choose (M' * A) (M' * B) * (M' * B).factorial * (M' * (A - B)).factorial =
      (M' * A).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_left M' hBA)
    rwa [← Nat.mul_sub_left_distrib] at this
  rw [factorial_eq_mul_QBlock hp hu A, factorial_eq_mul_QBlock hp hu B,
      factorial_eq_mul_QBlock hp hu (A - B)] at h1
  set D : ℕ := p ^ (M' * A) * (M' * B).factorial * (M' * (A - B)).factorial
  have hD_pos : 0 < D := by
    dsimp only [D]
    exact mul_pos (mul_pos (pow_pos hp.pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hpow_add : p ^ (M' * B) * p ^ (M' * (A - B)) = p ^ (M' * A) := by
    rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hBA]
  have heq : D * (Nat.choose (M * A) (M * B) *
      (∏ c ∈ Finset.range B, QBlock p u c) *
      (∏ c ∈ Finset.range (A - B), QBlock p u c)) =
      D * (Nat.choose (M' * A) (M' * B) *
      (∏ c ∈ Finset.range A, QBlock p u c)) := by
    have hL : D * (Nat.choose (M * A) (M * B) *
        (∏ c ∈ Finset.range B, QBlock p u c) *
        (∏ c ∈ Finset.range (A - B), QBlock p u c)) =
        p ^ (M' * A) * (M' * A).factorial * ∏ c ∈ Finset.range A, QBlock p u c := by
      rw [← h1]
      dsimp only [D]
      rw [← hpow_add]
      ring
    have hR : D * (Nat.choose (M' * A) (M' * B) *
        (∏ c ∈ Finset.range A, QBlock p u c)) =
        p ^ (M' * A) * (M' * A).factorial * ∏ c ∈ Finset.range A, QBlock p u c := by
      dsimp only [D]
      rw [← h2]
      ring
    rw [hL, hR]
  exact Nat.eq_of_mul_eq_mul_left hD_pos heq

lemma padicValNat_choose_mul_pow {p : ℕ} [hp : Fact p.Prime] (u : ℕ) {A B : ℕ} (hBA : B ≤ A) :
    padicValNat p (Nat.choose (p ^ u * A) (p ^ u * B)) = padicValNat p (Nat.choose A B) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have h1 := choose_block_identity hp.out (show 1 ≤ u + 1 by omega) hBA
    have hndvd : ∀ K, ¬ p ∣ ∏ c ∈ Finset.range K, QBlock p (u + 1) c := fun K hd => by
      rw [hp.out.prime.dvd_finsetProd_iff] at hd
      obtain ⟨c, _, hc⟩ := hd
      exact not_dvd_QBlock hp.out (by omega) hc
    have hpos1 : Nat.choose (p ^ (u + 1) * A) (p ^ (u + 1) * B) ≠ 0 :=
      (Nat.choose_pos (Nat.mul_le_mul_left _ hBA)).ne'
    have hpos2 : Nat.choose (p ^ u * A) (p ^ u * B) ≠ 0 :=
      (Nat.choose_pos (Nat.mul_le_mul_left _ hBA)).ne'
    have hne : ∀ K, (∏ c ∈ Finset.range K, QBlock p (u + 1) c) ≠ 0 := fun K h =>
      hndvd K (h ▸ dvd_zero p)
    have hv := congrArg (padicValNat p) h1
    simp only [Nat.add_sub_cancel] at hv
    rw [padicValNat.mul (mul_ne_zero hpos1 (hne B)) (hne (A - B)),
        padicValNat.mul hpos1 (hne B),
        padicValNat.mul hpos2 (hne A),
        padicValNat.eq_zero_of_not_dvd (hndvd B),
        padicValNat.eq_zero_of_not_dvd (hndvd (A - B)),
        padicValNat.eq_zero_of_not_dvd (hndvd A),
        add_zero, add_zero, add_zero] at hv
    rw [hv, ih]

lemma jacobsthal_choose_ratio {p u : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hu : 1 ≤ u)
    {A B : ℕ} (hBA : B ≤ A) :
    VpGe p (3 * u : ℕ)
      ((Nat.choose (p ^ u * A) (p ^ u * B) : ℚ) /
        (Nat.choose (p ^ (u - 1) * A) (p ^ (u - 1) * B) : ℚ) - 1) := by
  set PA := ∏ c ∈ Finset.range A, QBlock p u c
  set PB := ∏ c ∈ Finset.range B, QBlock p u c
  set PAB := ∏ c ∈ Finset.range (A - B), QBlock p u c
  have hid := choose_block_identity hp.out hu hBA
  have hndvd : ∀ K, ¬ p ∣ ∏ c ∈ Finset.range K, QBlock p u c := fun K hd => by
    rw [hp.out.prime.dvd_finsetProd_iff] at hd
    obtain ⟨c, _, hc⟩ := hd
    exact not_dvd_QBlock hp.out hu hc
  have hden_ndvd : ¬ p ∣ PB * PAB := fun hd =>
    (hp.out.dvd_mul.mp hd).elim (hndvd B) (hndvd (A - B))
  have hPB_ne : (PB : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hndvd B (by dsimp only [PB] at h; rw [h]; exact dvd_zero p))
  have hPAB_ne : (PAB : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hndvd (A - B) (by dsimp only [PAB] at h; rw [h]; exact dvd_zero p))
  have hc_ne : (Nat.choose (p ^ (u - 1) * A) (p ^ (u - 1) * B) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.mul_le_mul_left _ hBA)).ne'
  have hratio : (Nat.choose (p ^ u * A) (p ^ u * B) : ℚ) /
      (Nat.choose (p ^ (u - 1) * A) (p ^ (u - 1) * B) : ℚ) - 1 =
      ((PA : ℚ) - ((PB * PAB : ℕ) : ℚ)) / ((PB * PAB : ℕ) : ℚ) := by
    have hidQ : (Nat.choose (p ^ u * A) (p ^ u * B) : ℚ) * (PB : ℚ) * (PAB : ℚ) =
        (Nat.choose (p ^ (u - 1) * A) (p ^ (u - 1) * B) : ℚ) * (PA : ℚ) := by
      exact_mod_cast hid
    push_cast
    field_simp [hc_ne, hPB_ne, hPAB_ne]
    linear_combination hidQ
  have hprod_mod : ∀ K, (∏ c ∈ Finset.range K, QBlock p u c) ≡ (QBlock p u 0) ^ K [MOD p ^ (3 * u)] := by
    intro K
    induction K with
    | zero => simp [Nat.ModEq]
    | succ K ih =>
      rw [Finset.prod_range_succ, pow_succ]
      exact ih.mul (QBlock_modEq hp.out hp5 hu)
  have hPA_mod : PA ≡ PB * PAB [MOD p ^ (3 * u)] := by
    have h1 := hprod_mod A
    have h2 := (hprod_mod B).mul (hprod_mod (A - B))
    rw [← pow_add, Nat.add_sub_cancel' hBA] at h2
    exact h1.trans h2.symm
  rw [hratio]
  exact vpGe_div_nat_coprime hden_ndvd (vpGe_of_nat_modEq hPA_mod)

lemma a_eq_choose_mul (n : ℕ) :
    a n = (Nat.choose (3 * n) n : ℚ) * (Nat.choose (2 * n) n : ℚ) ^ 2 := by
  unfold a
  have h3 : (Nat.choose (3 * n) n : ℚ) * (n.factorial : ℚ) * ((2 * n).factorial : ℚ) =
      ((3 * n).factorial : ℚ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n by omega)
    rw [show 3 * n - n = 2 * n by omega] at this
    exact_mod_cast this
  have h2 : (Nat.choose (2 * n) n : ℚ) * (n.factorial : ℚ) * (n.factorial : ℚ) =
      ((2 * n).factorial : ℚ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at this
    exact_mod_cast this
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hnf]
  rw [← h3, ← h2]
  ring

def gCoeff (p : ℕ) (k : ℕ) : ℚ :=
  if k = 0 then 0
  else if p ∣ k then (a k - a (k / p)) / k
  else a k / k

lemma vpGe_gCoeff {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (u b : ℕ) (hb : ¬ p ∣ b) :
    VpGe p ((2 * u + 2 * padicValNat p (Nat.choose (2 * b) b) : ℕ) : ℤ)
      (gCoeff p (p ^ u * b)) := by
  have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero p)
  have hpu_ne : p ^ u ≠ 0 := pow_ne_zero u hp.out.ne_zero
  have hk_ne : p ^ u * b ≠ 0 := mul_ne_zero hpu_ne hb0
  have hvk : padicValNat p (p ^ u * b) = u := by
    rw [padicValNat.mul hpu_ne hb0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hb, add_zero]
  cases u with
  | zero =>
    simp only [pow_zero, one_mul, mul_zero, zero_add]
    unfold gCoeff
    rw [if_neg hb0, if_neg hb, a_eq_choose_mul]
    refine vpGe_div_nat_coprime hb ?_
    have h1 : VpGe p 0 (Nat.choose (3 * b) b : ℚ) := vpGe_natCast_zero _
    have h2 : VpGe p ((2 * padicValNat p (Nat.choose (2 * b) b) : ℕ) : ℤ)
        ((Nat.choose (2 * b) b : ℚ) ^ 2) := by
      simpa [Nat.cast_mul] using vpGe_pow (vpGe_natCast (p := p) (Nat.choose (2 * b) b)) 2
    simpa using vpGe_mul h1 h2
  | succ u =>
    have hu1 : 1 ≤ u + 1 := by omega
    have hpdvd : p ∣ p ^ (u + 1) * b := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) b
    have hdiv_eq : p ^ (u + 1) * b / p = p ^ u * b := by
      rw [pow_succ, mul_assoc, mul_comm p b, ← mul_assoc, Nat.mul_div_cancel _ hp.out.pos]
    unfold gCoeff
    rw [if_neg hk_ne, if_pos hpdvd, hdiv_eq]
    set X := (Nat.choose (3 * (p ^ (u + 1) * b)) (p ^ (u + 1) * b) : ℚ) /
             (Nat.choose (3 * (p ^ u * b)) (p ^ u * b) : ℚ) - 1
    set Y := (Nat.choose (2 * (p ^ (u + 1) * b)) (p ^ (u + 1) * b) : ℚ) /
             (Nat.choose (2 * (p ^ u * b)) (p ^ u * b) : ℚ) - 1
    have hX : VpGe p ((3 * (u + 1) : ℕ) : ℤ) X := by
      have := jacobsthal_choose_ratio (p := p) hp5 hu1 (show b ≤ 3 * b by omega)
      simp only [Nat.add_sub_cancel] at this
      have heq1 : p ^ (u + 1) * (3 * b) = 3 * (p ^ (u + 1) * b) := by ring
      have heq2 : p ^ u * (3 * b) = 3 * (p ^ u * b) := by ring
      rwa [heq1, heq2] at this
    have hY : VpGe p ((3 * (u + 1) : ℕ) : ℤ) Y := by
      have := jacobsthal_choose_ratio (p := p) hp5 hu1 (show b ≤ 2 * b by omega)
      simp only [Nat.add_sub_cancel] at this
      have heq1 : p ^ (u + 1) * (2 * b) = 2 * (p ^ (u + 1) * b) := by ring
      have heq2 : p ^ u * (2 * b) = 2 * (p ^ u * b) := by ring
      rwa [heq1, heq2] at this
    have hXY : VpGe p ((3 * (u + 1) : ℕ) : ℤ) ((1 + X) * (1 + Y) ^ 2 - 1) := by
      have hexp : (1 + X) * (1 + Y) ^ 2 - 1 =
          X + 2 * Y + Y ^ 2 + 2 * X * Y + X * Y ^ 2 := by ring
      rw [hexp]
      have hX0 : VpGe p 0 X := vpGe_mono (Int.natCast_nonneg _) hX
      have hY0 : VpGe p 0 Y := vpGe_mono (Int.natCast_nonneg _) hY
      have h2Y : VpGe p ((3 * (u + 1) : ℕ) : ℤ) (2 * Y) := by
        simpa using vpGe_mul (vpGe_natCast_zero (p := p) 2) hY
      have hY2 : VpGe p ((3 * (u + 1) : ℕ) : ℤ) (Y ^ 2) := by
        rw [sq]; simpa using vpGe_mul hY hY0
      have h2XY : VpGe p ((3 * (u + 1) : ℕ) : ℤ) (2 * X * Y) := by
        rw [mul_assoc]
        have hXY' : VpGe p ((3 * (u + 1) : ℕ) : ℤ) (X * Y) := by simpa using vpGe_mul hX hY0
        simpa using vpGe_mul (vpGe_natCast_zero (p := p) 2) hXY'
      have hXY2 : VpGe p ((3 * (u + 1) : ℕ) : ℤ) (X * Y ^ 2) := by
        have hY20 : VpGe p 0 (Y ^ 2) := vpGe_mono (Int.natCast_nonneg _) hY2
        simpa using vpGe_mul hX hY20
      exact vpGe_add (vpGe_add (vpGe_add (vpGe_add hX h2Y) hY2) h2XY) hXY2
    have hdiff_eq : a (p ^ (u + 1) * b) - a (p ^ u * b) =
        a (p ^ u * b) * ((1 + X) * (1 + Y) ^ 2 - 1) := by
      rw [a_eq_choose_mul, a_eq_choose_mul]
      have hc3 : (Nat.choose (3 * (p ^ u * b)) (p ^ u * b) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hc2 : (Nat.choose (2 * (p ^ u * b)) (p ^ u * b) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      dsimp only [X, Y]
      field_simp [hc3, hc2]
      ring
    have ha_val : VpGe p ((2 * padicValNat p (Nat.choose (2 * b) b) : ℕ) : ℤ) (a (p ^ u * b)) := by
      rw [a_eq_choose_mul]
      have h1 : VpGe p 0 (Nat.choose (3 * (p ^ u * b)) (p ^ u * b) : ℚ) := vpGe_natCast_zero _
      have hv2 : padicValNat p (Nat.choose (2 * (p ^ u * b)) (p ^ u * b)) =
          padicValNat p (Nat.choose (2 * b) b) := by
        have heq : 2 * (p ^ u * b) = p ^ u * (2 * b) := by ring
        rw [heq]
        exact padicValNat_choose_mul_pow u (show b ≤ 2 * b by omega)
      have h2 : VpGe p ((2 * padicValNat p (Nat.choose (2 * b) b) : ℕ) : ℤ)
          ((Nat.choose (2 * (p ^ u * b)) (p ^ u * b) : ℚ) ^ 2) := by
        have := vpGe_pow (vpGe_natCast (p := p) (Nat.choose (2 * (p ^ u * b)) (p ^ u * b))) 2
        rw [hv2] at this
        simpa [Nat.cast_mul] using this
      simpa using vpGe_mul h1 h2
    have hnum : VpGe p ((2 * padicValNat p (Nat.choose (2 * b) b) : ℕ) + (3 * (u + 1) : ℕ) : ℤ)
        (a (p ^ (u + 1) * b) - a (p ^ u * b)) := by
      rw [hdiff_eq]
      exact vpGe_mul ha_val hXY
    have hdiv := vpGe_div_nat hk_ne hnum
    rw [hvk] at hdiv
    refine vpGe_mono ?_ hdiv
    omega

/- ## Module 3: Legendre Carries, Per-Boundary Digit Lemma, and Factorial Elimination -/

lemma padicValNat_choose_two_ge_carries {p : ℕ} [hp : Fact p.Prime] (N r : ℕ) :
    ∑ d ∈ Finset.range r, (if p ^ (d + 1) ≤ 2 * (N % p ^ (d + 1)) then 1 else 0) ≤
      padicValNat p (Nat.choose (2 * N) N) := by
  set B := max (Nat.log p (2 * N) + 1) (r + 1)
  have h1 : Nat.log p (2 * N) < B := by omega
  have h2 : Nat.log p N < B := lt_of_le_of_lt (Nat.log_mono_right (by omega)) h1
  have hf2N := padicValNat_factorial (p := p) h1
  have hfN := padicValNat_factorial (p := p) h2
  have hchoose_mul : Nat.choose (2 * N) N * N.factorial * N.factorial = (2 * N).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show N ≤ 2 * N by omega)
    rwa [show 2 * N - N = N by omega] at this
  have hv_eq : padicValNat p (Nat.choose (2 * N) N) + 2 * padicValNat p N.factorial =
      padicValNat p (2 * N).factorial := by
    have := congrArg (padicValNat p) hchoose_mul
    rw [padicValNat.mul (mul_ne_zero (Nat.choose_pos (by omega)).ne' (Nat.factorial_ne_zero N))
          (Nat.factorial_ne_zero N),
        padicValNat.mul (Nat.choose_pos (by omega)).ne' (Nat.factorial_ne_zero N)] at this
    omega
  have hterm : ∀ i ∈ Finset.Ico 1 B,
      2 * (N / p ^ i) + (if p ^ i ≤ 2 * (N % p ^ i) then 1 else 0) ≤ (2 * N) / p ^ i := by
    intro i _
    set q := p ^ i
    have hq_pos : 0 < q := pow_pos hp.out.pos i
    have hdiv := Nat.div_add_mod N q
    have hmod := Nat.mod_lt N hq_pos
    split_ifs with hge
    · refine (Nat.le_div_iff_mul_le hq_pos).mpr ?_
      calc (2 * (N / q) + 1) * q = 2 * (q * (N / q)) + q := by ring
        _ ≤ 2 * (q * (N / q) + N % q) := by omega
        _ = 2 * N := by rw [hdiv]
    · refine (Nat.le_div_iff_mul_le hq_pos).mpr ?_
      calc (2 * (N / q) + 0) * q = 2 * (q * (N / q)) := by ring
        _ ≤ 2 * (q * (N / q) + N % q) := by omega
        _ = 2 * N := by rw [hdiv]
  have hsum_le : ∑ i ∈ Finset.Ico 1 B, (if p ^ i ≤ 2 * (N % p ^ i) then 1 else 0) +
      2 * ∑ i ∈ Finset.Ico 1 B, N / p ^ i ≤ ∑ i ∈ Finset.Ico 1 B, (2 * N) / p ^ i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have := hterm i hi
    omega
  have hsub : ∑ d ∈ Finset.range r, (if p ^ (d + 1) ≤ 2 * (N % p ^ (d + 1)) then 1 else 0) ≤
      ∑ i ∈ Finset.Ico 1 B, (if p ^ i ≤ 2 * (N % p ^ i) then 1 else 0) := by
    have hshift : ∑ d ∈ Finset.range r, (if p ^ (d + 1) ≤ 2 * (N % p ^ (d + 1)) then 1 else 0) =
        ∑ i ∈ Finset.Ico 1 (r + 1), (if p ^ i ≤ 2 * (N % p ^ i) then 1 else 0) := by
      rw [← Finset.sum_Ico_add' (fun i => if p ^ i ≤ 2 * (N % p ^ i) then 1 else 0) 0 r 1]
      simp [Nat.Ico_zero_eq_range]
    rw [hshift]
    refine Finset.sum_le_sum_of_subset ?_
    exact Finset.Ico_subset_Ico_right (by omega)
  omega

lemma three_per_boundary {q : ℕ} (_hq : 1 ≤ q) (L : List ℕ) (hne : L ≠ [])
    (hdvd : q ∣ L.sum) :
    3 ≤ (L.map fun x => if x % q = 0 then 3 else if q ≤ 2 * (x % q) then 3 else 1).sum := by
  by_cases hbig : ∃ x ∈ L, x % q = 0 ∨ q ≤ 2 * (x % q)
  · obtain ⟨x, hxL, hx⟩ := hbig
    have h3 : 3 = (if x % q = 0 then 3 else if q ≤ 2 * (x % q) then 3 else 1) := by
      rcases hx with h0 | h2
      · simp [h0]
      · split_ifs <;> rfl
    conv_lhs => rw [h3]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨x, hxL, rfl⟩)
  · push Not at hbig
    have hlt : ∀ x ∈ L, 0 < x % q ∧ 2 * (x % q) < q := fun x hx =>
      ⟨Nat.pos_of_ne_zero (hbig x hx).1, (hbig x hx).2⟩
    have hlen : 3 ≤ L.length := by
      match L with
      | [] => exact (hne rfl).elim
      | [a] =>
        have ha := hlt a (by simp)
        simp only [List.sum_cons, List.sum_nil, add_zero] at hdvd
        have : a % q = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
        omega
      | [a, b] =>
        have ha := hlt a (by simp)
        have hb := hlt b (by simp)
        simp only [List.sum_cons, List.sum_nil, add_zero] at hdvd
        have hmod : (a % q + b % q) % q = 0 := by
          rw [← Nat.add_mod]; exact Nat.dvd_iff_mod_eq_zero.mp hdvd
        have hlt_q : a % q + b % q < q := by omega
        rw [Nat.mod_eq_of_lt hlt_q] at hmod
        omega
      | _ :: _ :: _ :: _ => simp
    have hge1 : ∀ x ∈ L, 1 ≤ (if x % q = 0 then 3 else if q ≤ 2 * (x % q) then 3 else 1) := by
      intro x _; split_ifs <;> omega
    have hsum_len : L.length ≤ (L.map fun x =>
        if x % q = 0 then 3 else if q ≤ 2 * (x % q) then 3 else 1).sum := by
      clear hne hdvd hbig hlt hlen
      induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have ha := hge1 a (by simp)
        have ht := ih (fun x hx => hge1 x (by simp [hx]))
        omega
    omega

structure UnitItem where
  j : ℕ
  u : ℕ
  b : ℕ

def UnitItem.deg (p : ℕ) (x : UnitItem) : ℕ :=
  x.b * p ^ (x.j + x.u)

def UnitItem.wt (p r : ℕ) (x : UnitItem) : ℕ :=
  (r - x.j) + 2 * x.u + 2 * padicValNat p (Nat.choose (2 * x.b) x.b)

lemma unitItem_wt_ge_boundary_sum {p r : ℕ} [hp : Fact p.Prime] (x : UnitItem)
    (_hj : x.j < r) (hb : ¬ p ∣ x.b) :
    ∑ d ∈ Finset.range r,
      (if x.j ≤ d then
        (if x.deg p % p ^ (d + 1) = 0 then 3
         else if p ^ (d + 1) ≤ 2 * (x.deg p % p ^ (d + 1)) then 3
         else 1)
       else 0) ≤ x.wt p r := by
  have hA : ∑ d ∈ Finset.range r, (if x.j ≤ d then 1 else 0) = r - x.j := by
    have hset : (Finset.range r).filter (fun d => x.j ≤ d) = Finset.Ico x.j r := by
      ext d; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [Finset.sum_boole, hset, Nat.card_Ico]; simp
  have hB : ∑ d ∈ Finset.range r,
      (if x.j ≤ d ∧ x.deg p % p ^ (d + 1) = 0 then 1 else 0) ≤ x.u := by
    have hsub : (Finset.range r).filter (fun d => x.j ≤ d ∧ x.deg p % p ^ (d + 1) = 0) ⊆
        Finset.Ico x.j (x.j + x.u) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      rw [Finset.mem_Ico]
      refine ⟨hd.2.1, ?_⟩
      have hdvd : p ^ (d + 1) ∣ x.b * p ^ (x.j + x.u) :=
        Nat.dvd_iff_mod_eq_zero.mpr hd.2.2
      have hcop : Nat.Coprime (p ^ (d + 1)) x.b :=
        (hp.out.coprime_iff_not_dvd.mpr hb).pow_left _
      have hdvd' : p ^ (d + 1) ∣ p ^ (x.j + x.u) :=
        hcop.dvd_of_dvd_mul_left hdvd
      have hle : d + 1 ≤ x.j + x.u := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hdvd'
      omega
    calc ∑ d ∈ Finset.range r, (if x.j ≤ d ∧ x.deg p % p ^ (d + 1) = 0 then 1 else 0)
        = ((Finset.range r).filter (fun d => x.j ≤ d ∧ x.deg p % p ^ (d + 1) = 0)).card := by
          rw [Finset.sum_boole]; simp
      _ ≤ (Finset.Ico x.j (x.j + x.u)).card := Finset.card_le_card hsub
      _ = x.u := by simp
  have hC : ∑ d ∈ Finset.range r,
      (if p ^ (d + 1) ≤ 2 * (x.deg p % p ^ (d + 1)) then 1 else 0) ≤
      padicValNat p (Nat.choose (2 * x.b) x.b) := by
    have h1 := padicValNat_choose_two_ge_carries (p := p) (x.deg p) r
    have h2 : padicValNat p (Nat.choose (2 * x.deg p) (x.deg p)) =
        padicValNat p (Nat.choose (2 * x.b) x.b) := by
      dsimp only [UnitItem.deg]
      rw [show 2 * (x.b * p ^ (x.j + x.u)) = p ^ (x.j + x.u) * (2 * x.b) by ring,
          show x.b * p ^ (x.j + x.u) = p ^ (x.j + x.u) * x.b by ring]
      exact padicValNat_choose_mul_pow (x.j + x.u) (by omega)
    rwa [h2] at h1
  have hpt : ∀ d ∈ Finset.range r,
      (if x.j ≤ d then
        (if x.deg p % p ^ (d + 1) = 0 then 3
         else if p ^ (d + 1) ≤ 2 * (x.deg p % p ^ (d + 1)) then 3
         else 1)
       else 0) ≤
      (if x.j ≤ d then 1 else 0) +
      2 * (if x.j ≤ d ∧ x.deg p % p ^ (d + 1) = 0 then 1 else 0) +
      2 * (if p ^ (d + 1) ≤ 2 * (x.deg p % p ^ (d + 1)) then 1 else 0) := by
    intro d _
    by_cases h1 : x.j ≤ d <;> by_cases h2 : x.deg p % p ^ (d + 1) = 0 <;>
      by_cases h3 : p ^ (d + 1) ≤ 2 * (x.deg p % p ^ (d + 1)) <;> simp [h1, h2, h3]
  calc ∑ d ∈ Finset.range r,
        (if x.j ≤ d then
          (if x.deg p % p ^ (d + 1) = 0 then 3
           else if p ^ (d + 1) ≤ 2 * (x.deg p % p ^ (d + 1)) then 3
           else 1)
         else 0)
      ≤ ∑ d ∈ Finset.range r,
          ((if x.j ≤ d then 1 else 0) +
           2 * (if x.j ≤ d ∧ x.deg p % p ^ (d + 1) = 0 then 1 else 0) +
           2 * (if p ^ (d + 1) ≤ 2 * (x.deg p % p ^ (d + 1)) then 1 else 0)) :=
        Finset.sum_le_sum hpt
    _ = (∑ d ∈ Finset.range r, (if x.j ≤ d then 1 else 0)) +
        2 * (∑ d ∈ Finset.range r, (if x.j ≤ d ∧ x.deg p % p ^ (d + 1) = 0 then 1 else 0)) +
        2 * (∑ d ∈ Finset.range r, (if p ^ (d + 1) ≤ 2 * (x.deg p % p ^ (d + 1)) then 1 else 0)) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (r - x.j) + 2 * x.u + 2 * padicValNat p (Nat.choose (2 * x.b) x.b) := by omega

lemma unit_list_bound {p r : ℕ} [hp : Fact p.Prime] (L : List UnitItem)
    (hvalid : ∀ x ∈ L, x.j < r ∧ ¬ p ∣ x.b)
    (hj0 : ∃ x ∈ L, x.j = 0)
    (hdvd : p ^ r ∣ (L.map (UnitItem.deg p)).sum) :
    3 * r ≤ (L.map (UnitItem.wt p r)).sum := by
  let f : UnitItem → ℕ → ℕ := fun x d =>
    if x.j ≤ d then
      (if x.deg p % p ^ (d + 1) = 0 then 3
       else if p ^ (d + 1) ≤ 2 * (x.deg p % p ^ (d + 1)) then 3
       else 1)
    else 0
  have h1 : (L.map fun x => ∑ d ∈ Finset.range r, f x d).sum ≤
      (L.map (UnitItem.wt p r)).sum := by
    clear hj0 hdvd
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha : ∑ d ∈ Finset.range r, f a d ≤ UnitItem.wt p r a :=
        unitItem_wt_ge_boundary_sum (p := p) (r := r) a
          (hvalid a (by simp)).1 (hvalid a (by simp)).2
      have ht := ih (fun x hx => hvalid x (by simp [hx]))
      omega
  have hswap : (L.map fun x => ∑ d ∈ Finset.range r, f x d).sum =
      ∑ d ∈ Finset.range r, (L.map fun x => f x d).sum := by
    clear hvalid hj0 hdvd h1
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
  have hbound : ∀ d ∈ Finset.range r, 3 ≤ (L.map fun x => f x d).sum := by
    intro d hd
    have hdr : d < r := Finset.mem_range.mp hd
    set q := p ^ (d + 1)
    have hq1 : 1 ≤ q := Nat.one_le_pow _ _ hp.out.pos
    let Ld := L.filter (fun x => decide (x.j ≤ d))
    have hLd_ne : Ld ≠ [] := by
      obtain ⟨x0, hx0L, hx0j⟩ := hj0
      intro hemp
      have hmem : x0 ∈ Ld := List.mem_filter.mpr ⟨hx0L, by simp [hx0j]⟩
      rw [hemp] at hmem; simp at hmem
    have hLd_dvd : q ∣ (Ld.map (UnitItem.deg p)).sum := by
      have hq_pr : q ∣ p ^ r := pow_dvd_pow p (by omega)
      have hsum_dvd : q ∣ (L.map (UnitItem.deg p)).sum := dvd_trans hq_pr hdvd
      have hsplit : (L.map (UnitItem.deg p)).sum =
          (Ld.map (UnitItem.deg p)).sum +
          ((L.filter (fun x => !decide (x.j ≤ d))).map (UnitItem.deg p)).sum := by
        have aux : ∀ M : List UnitItem, (M.map (UnitItem.deg p)).sum =
            ((M.filter (fun x => decide (x.j ≤ d))).map (UnitItem.deg p)).sum +
            ((M.filter (fun x => !decide (x.j ≤ d))).map (UnitItem.deg p)).sum := by
          intro M
          induction M with
          | nil => simp
          | cons a t ih =>
            by_cases h : a.j ≤ d <;> simp [h] <;> omega
        exact aux L
      have hhi_dvd : q ∣ ((L.filter (fun x => !decide (x.j ≤ d))).map (UnitItem.deg p)).sum := by
        have hall : ∀ y ∈ (L.filter (fun x => !decide (x.j ≤ d))).map (UnitItem.deg p), q ∣ y := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          have hnot : ¬ (x.j ≤ d) := by
            have := (List.mem_filter.mp hx).2
            simpa using this
          dsimp only [UnitItem.deg, q]
          exact dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) x.b
        exact List.dvd_sum hall
      rw [hsplit] at hsum_dvd
      exact (Nat.dvd_add_left hhi_dvd).mp hsum_dvd
    have h3 := three_per_boundary hq1 (Ld.map (UnitItem.deg p))
      (by simpa using hLd_ne) hLd_dvd
    have heq_map : (L.map fun x => f x d).sum =
        ((Ld.map (UnitItem.deg p)).map fun y =>
          if y % q = 0 then 3 else if q ≤ 2 * (y % q) then 3 else 1).sum := by
      have aux : ∀ M : List UnitItem, (M.map fun x => f x d).sum =
          (((M.filter (fun x => decide (x.j ≤ d))).map (UnitItem.deg p)).map fun y =>
            if y % q = 0 then 3 else if q ≤ 2 * (y % q) then 3 else 1).sum := by
        intro M
        induction M with
        | nil => simp
        | cons a t ih =>
          by_cases h : a.j ≤ d <;> simp [f, q, h, ih]
      exact aux L
    rw [heq_map]
    exact h3
  have hsum3 : 3 * r ≤ ∑ d ∈ Finset.range r, (L.map fun x => f x d).sum := by
    calc 3 * r = ∑ _d ∈ Finset.range r, 3 := by simp [mul_comm]
      _ ≤ ∑ d ∈ Finset.range r, (L.map fun x => f x d).sum := Finset.sum_le_sum hbound
  omega

lemma factorial_elim_single {p r : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (j u b : ℕ) (hj : j < r) (hb : ¬ p ∣ b) (e : ℕ) (he : 1 ≤ e) :
    ∃ L : List UnitItem,
      L ≠ [] ∧
      (∀ x ∈ L, x.j = j ∧ ¬ p ∣ x.b) ∧
      (L.map (UnitItem.deg p)).sum = e * (b * p ^ (j + u)) ∧
      (L.map (UnitItem.wt p r)).sum + padicValNat p e.factorial ≤
        e * ((r - j) + 2 * u + 2 * padicValNat p (Nat.choose (2 * b) b)) := by
  induction e using Nat.strong_induction_on generalizing u with
  | _ e ih =>
    set W := (r - j) + 2 * u + 2 * padicValNat p (Nat.choose (2 * b) b)
    have hW1 : 1 ≤ W := by dsimp only [W]; omega
    by_cases hlt : e < p
    · refine ⟨List.replicate e ⟨j, u, b⟩, ?_, ?_, ?_, ?_⟩
      · simp; omega
      · intro x hx
        rw [List.mem_replicate] at hx
        rcases hx with ⟨_, rfl⟩
        exact ⟨rfl, hb⟩
      · simp [UnitItem.deg]
      · have hv0 : padicValNat p e.factorial = 0 := by
          have := padicValNat_factorial_mul_add (p := p) 0 hlt
          simpa using this
        simp [UnitItem.wt, hv0, W]
    · set q := e / p
      set d := e % p
      have hq_pos : 1 ≤ q := Nat.div_pos (not_lt.mp hlt) hp.out.pos
      have hq_lt : q < e := Nat.div_lt_self (by omega) hp.out.one_lt
      have hd_lt : d < p := Nat.mod_lt e hp.out.pos
      have he_eq : e = p * q + d := (Nat.div_add_mod e p).symm
      have hv_fact : padicValNat p e.factorial = padicValNat p q.factorial + q := by
        rw [he_eq, padicValNat_factorial_mul_add (p := p) q hd_lt, padicValNat_factorial_mul]
      obtain ⟨Lq, hLq_ne, hLq_val, hLq_deg, hLq_wt⟩ := ih q hq_lt (u + 1) hq_pos
      refine ⟨List.replicate d ⟨j, u, b⟩ ++ Lq, ?_, ?_, ?_, ?_⟩
      · intro h
        rw [List.append_eq_nil_iff] at h
        exact hLq_ne h.2
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · rw [List.mem_replicate] at hx1; rcases hx1 with ⟨_, rfl⟩; exact ⟨rfl, hb⟩
        · exact hLq_val x hx2
      · rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
            smul_eq_mul, hLq_deg]
        dsimp only [UnitItem.deg]
        rw [he_eq, show j + (u + 1) = (j + u) + 1 by omega, pow_succ]
        ring
      · rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
            smul_eq_mul, hv_fact]
        dsimp only [UnitItem.wt]
        have hWstep : (r - j) + 2 * (u + 1) + 2 * padicValNat p (Nat.choose (2 * b) b) = W + 2 := by
          dsimp only [W]; omega
        rw [hWstep] at hLq_wt
        have h1 : W + 3 ≤ p * W := by nlinarith
        have hpW : q * (W + 2) + q ≤ p * q * W := by
          calc q * (W + 2) + q = q * (W + 3) := by ring
            _ ≤ q * (p * W) := Nat.mul_le_mul_left q h1
            _ = p * q * W := by ring
        have heW : e * W = d * W + p * q * W := by rw [he_eq]; ring
        change d * W + (Lq.map (UnitItem.wt p r)).sum + (padicValNat p q.factorial + q) ≤ e * W
        omega

lemma monomial_valuation_bound {p r : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (_hr : 1 ≤ r)
    (I : Finset (ℕ × ℕ)) (e : ℕ × ℕ → ℕ)
    (hI : ∀ jk ∈ I, jk.1 < r ∧ 1 ≤ jk.2)
    (hj0 : ∃ jk ∈ I, jk.1 = 0 ∧ 1 ≤ e jk)
    (hdvd : p ^ r ∣ ∑ jk ∈ I, e jk * (jk.2 * p ^ jk.1)) :
    (3 * r : ℤ) ≤ ∑ jk ∈ I,
      ((e jk : ℤ) * ((r - jk.1 : ℕ) + 2 * (padicValNat p jk.2 : ℕ) +
        2 * (padicValNat p (Nat.choose (2 * (jk.2 / p ^ padicValNat p jk.2))
                                      (jk.2 / p ^ padicValNat p jk.2)) : ℕ) : ℕ) -
       (padicValNat p (e jk).factorial : ℤ)) := by
  -- Reduce to Nat inequality by splitting each term with e jk ≥ 1 via factorial_elim_single
  have hsingle : ∀ jk ∈ I, ∃ L : List UnitItem,
      (e jk = 0 → L = []) ∧
      (1 ≤ e jk → L ≠ []) ∧
      (∀ x ∈ L, x.j = jk.1 ∧ ¬ p ∣ x.b) ∧
      (L.map (UnitItem.deg p)).sum = e jk * (jk.2 * p ^ jk.1) ∧
      (L.map (UnitItem.wt p r)).sum + padicValNat p (e jk).factorial ≤
        e jk * ((r - jk.1) + 2 * padicValNat p jk.2 +
          2 * padicValNat p (Nat.choose (2 * (jk.2 / p ^ padicValNat p jk.2))
                                        (jk.2 / p ^ padicValNat p jk.2))) := by
    intro jk hjk
    by_cases he0 : e jk = 0
    · refine ⟨[], fun _ => rfl, fun h => by omega, by simp, by simp [he0], by simp [he0]⟩
    · have hjk_pos : 0 < jk.2 := (hI jk hjk).2
      set u := padicValNat p jk.2
      set b := jk.2 / p ^ u
      have hpow_dvd : p ^ u ∣ jk.2 := pow_padicValNat_dvd
      have hkb : b * p ^ u = jk.2 := Nat.div_mul_cancel hpow_dvd
      have hnb : ¬ p ∣ b := by
        intro hpb
        have h1 : p ^ (u + 1) ∣ jk.2 := by
          obtain ⟨c, hc⟩ := hpb
          refine ⟨c, ?_⟩
          rw [← hkb, hc, pow_succ]; ring
        have hle : u + 1 ≤ padicValNat p jk.2 :=
          (padicValNat_dvd_iff_le hjk_pos.ne').mp h1
        omega
      obtain ⟨L, hLne, hLval, hLdeg, hLwt⟩ :=
        factorial_elim_single hp5 jk.1 u b (hI jk hjk).1 hnb (e jk) (by omega)
      refine ⟨L, fun h => (he0 h).elim, fun _ => hLne, hLval, ?_, hLwt⟩
      rw [hLdeg, pow_add]
      calc e jk * (b * (p ^ jk.1 * p ^ u))
          = e jk * ((b * p ^ u) * p ^ jk.1) := by ring
        _ = e jk * (jk.2 * p ^ jk.1) := by rw [hkb]
  choose Lf hL0 hL1 hLval hLdeg hLwt using hsingle
  let Lall : List UnitItem := I.toList.flatMap fun jk =>
    if h : jk ∈ I then Lf jk h else []
  have hLall_valid : ∀ x ∈ Lall, x.j < r ∧ ¬ p ∣ x.b := by
    intro x hx
    rw [List.mem_flatMap] at hx
    obtain ⟨jk, hjk_list, hxL⟩ := hx
    have hjk : jk ∈ I := Finset.mem_toList.mp hjk_list
    rw [dif_pos hjk] at hxL
    have hv := hLval jk hjk x hxL
    exact ⟨hv.1 ▸ (hI jk hjk).1, hv.2⟩
  have hLall_j0 : ∃ x ∈ Lall, x.j = 0 := by
    obtain ⟨jk0, hjk0, hj0eq, he0⟩ := hj0
    have hne := hL1 jk0 hjk0 he0
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    refine ⟨x, ?_, (hLval jk0 hjk0 x hx).1.trans hj0eq⟩
    rw [List.mem_flatMap]
    exact ⟨jk0, Finset.mem_toList.mpr hjk0, by rw [dif_pos hjk0]; exact hx⟩
  have hlist_sum_flatMap : ∀ (l : List (ℕ × ℕ)) (F : ℕ × ℕ → List ℕ),
      (l.flatMap F).sum = (l.map fun a => (F a).sum).sum := by
    intro l F
    induction l with
    | nil => simp
    | cons a t ih => simp [ih]
  have hflat_sum : ∀ (g : UnitItem → ℕ),
      (Lall.map g).sum = ∑ jk ∈ I, if h : jk ∈ I then ((Lf jk h).map g).sum else 0 := by
    intro g
    dsimp only [Lall]
    rw [List.map_flatMap]
    rw [hlist_sum_flatMap I.toList (fun a => (if h : a ∈ I then Lf a h else []).map g)]
    have hsum_toList : ∀ (F : ℕ × ℕ → ℕ), (I.toList.map F).sum = ∑ jk ∈ I, F jk := fun F => by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [← hsum_toList]
    refine congrArg List.sum (List.map_congr_left fun jk _ => ?_)
    split_ifs <;> simp
  have hLall_deg : (Lall.map (UnitItem.deg p)).sum = ∑ jk ∈ I, e jk * (jk.2 * p ^ jk.1) := by
    rw [hflat_sum]
    refine Finset.sum_congr rfl fun jk hjk => ?_
    rw [dif_pos hjk, hLdeg jk hjk]
  have h3r : 3 * r ≤ (Lall.map (UnitItem.wt p r)).sum :=
    unit_list_bound Lall hLall_valid hLall_j0 (hLall_deg ▸ hdvd)
  rw [hflat_sum] at h3r
  have hsum_le : ∑ jk ∈ I, (if h : jk ∈ I then ((Lf jk h).map (UnitItem.wt p r)).sum else 0) +
      ∑ jk ∈ I, padicValNat p (e jk).factorial ≤
      ∑ jk ∈ I, e jk * ((r - jk.1) + 2 * padicValNat p jk.2 +
        2 * padicValNat p (Nat.choose (2 * (jk.2 / p ^ padicValNat p jk.2))
                                      (jk.2 / p ^ padicValNat p jk.2))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun jk hjk => ?_
    rw [dif_pos hjk]
    exact hLwt jk hjk
  have hcast : (3 * r : ℤ) + (∑ jk ∈ I, (padicValNat p (e jk).factorial : ℤ)) ≤
      ∑ jk ∈ I, ((e jk : ℤ) * ((r - jk.1 : ℕ) + 2 * (padicValNat p jk.2 : ℕ) +
        2 * (padicValNat p (Nat.choose (2 * (jk.2 / p ^ padicValNat p jk.2))
                                      (jk.2 / p ^ padicValNat p jk.2)) : ℕ) : ℕ)) := by
    have hnat : 3 * r + ∑ jk ∈ I, padicValNat p (e jk).factorial ≤
        ∑ jk ∈ I, e jk * ((r - jk.1) + 2 * padicValNat p jk.2 +
          2 * padicValNat p (Nat.choose (2 * (jk.2 / p ^ padicValNat p jk.2))
                                        (jk.2 / p ^ padicValNat p jk.2))) := by omega
    exact_mod_cast hnat
  rw [Finset.sum_sub_distrib]
  linarith

/- ## Module 4: Dwork Integrality, Telescoping Factorization, and Exponential Expansion -/

def GSeries (p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (gCoeff p)

lemma constantCoeff_GSeries (p : ℕ) : constantCoeff (GSeries p) = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [GSeries, gCoeff]

lemma expand_subst' {p : ℕ} (hp : p ≠ 0) {f φ : PowerSeries ℚ} (hf : HasSubst f) :
    PowerSeries.expand p hp (PowerSeries.subst f φ) = PowerSeries.subst (PowerSeries.expand p hp f) φ :=
  expand_subst p hp hf φ

lemma expand_congr {m n : ℕ} (h : m = n) (hm : m ≠ 0) (hn : n ≠ 0) (f : PowerSeries ℚ) :
    f.expand m hm = f.expand n hn := by
  subst h; rfl

lemma LSeries_zero_expand_add_G {p : ℕ} (hp : p.Prime) :
    (p : ℚ) • LSeries 0 = (LSeries 0).expand p hp.ne_zero + (p : ℚ) • GSeries p := by
  ext k
  rw [map_smul, map_add, map_smul, coeff_expand, smul_eq_mul, smul_eq_mul]
  simp only [LSeries, GSeries, coeff_mk]
  by_cases hk0 : k = 0
  · subst hk0; simp [gCoeff]
  · rw [if_neg hk0]
    unfold gCoeff
    rw [if_neg hk0]
    by_cases hpk : p ∣ k
    · rw [if_pos hpk, if_pos hpk]
      have hkp0 : k / p ≠ 0 := by
        obtain ⟨q, rfl⟩ := hpk
        have hq0 : q ≠ 0 := fun h => hk0 (by simp [h])
        rw [Nat.mul_div_cancel_left q hp.pos]
        exact hq0
      rw [if_neg hkp0]
      change (p : ℚ) * (a k / (k : ℚ)) = a (k / p) / ((k / p : ℕ) : ℚ) + (p : ℚ) * ((a k - a (k / p)) / (k : ℚ))
      have hk_eq : (k : ℚ) = (p : ℚ) * ((k / p : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hpk).symm
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hkp0' : ((k / p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hkp0
      rw [hk_eq]
      field_simp [hp0, hkp0']
      ring
    · rw [if_neg hpk, if_neg hpk, zero_add]
      rfl

lemma U_pow_p_eq_expand_mul_exp {p : ℕ} (hp : p.Prime) :
    USeries 0 ^ p = (USeries 0).expand p hp.ne_zero * (exp ℚ).subst ((p : ℚ) • GSeries p) := by
  have hL0 : constantCoeff (LSeries 0) = 0 := constantCoeff_LSeries 0
  have hG0 : constantCoeff (GSeries p) = 0 := constantCoeff_GSeries p
  have hLe0 : constantCoeff ((LSeries 0).expand p hp.ne_zero) = 0 := by
    rw [constantCoeff_expand, hL0]
  have hpG0 : constantCoeff ((p : ℚ) • GSeries p) = 0 := by
    rw [smul_eq_C_mul, map_mul, constantCoeff_C, hG0, mul_zero]
  change ((exp ℚ).subst (LSeries 0)) ^ p =
    PowerSeries.expand p hp.ne_zero ((exp ℚ).subst (LSeries 0)) * (exp ℚ).subst ((p : ℚ) • GSeries p)
  rw [← subst_exp_nat_smul hL0 p, LSeries_zero_expand_add_G hp,
    subst_exp_add hLe0 hpG0, expand_subst' hp.ne_zero (hasSubst_of_constantCoeff_zero hL0)]

noncomputable def EFactor (p t r j : ℕ) (hp : p ≠ 0) : PowerSeries ℚ :=
  (exp ℚ).subst ((((t * p ^ (r - j) : ℕ) : ℚ) • GSeries p).expand (p ^ j) (pow_ne_zero j hp))

lemma EFactor_expand {p t r j : ℕ} (hp : p ≠ 0) :
    (EFactor p t r j hp).expand p hp = EFactor p t (r + 1) (j + 1) hp := by
  unfold EFactor
  have hG0 : constantCoeff (GSeries p) = 0 := constantCoeff_GSeries p
  have h0 : constantCoeff ((((t * p ^ (r - j) : ℕ) : ℚ) • GSeries p).expand (p ^ j) (pow_ne_zero j hp)) = 0 := by
    rw [constantCoeff_expand, smul_eq_C_mul, map_mul, constantCoeff_C, hG0, mul_zero]
  rw [expand_subst' hp (hasSubst_of_constantCoeff_zero h0), ← expand_mul,
    expand_congr (show p * p ^ j = p ^ (j + 1) by rw [pow_succ, mul_comm]) _ (pow_ne_zero (j + 1) hp),
    show r + 1 - (j + 1) = r - j by omega]

lemma U_pow_telescoping {p : ℕ} (hp : p.Prime) (t r : ℕ) :
    USeries 0 ^ (t * p ^ r) =
      (USeries 0 ^ t).expand (p ^ r) (pow_ne_zero r hp.ne_zero) *
        ∏ j ∈ Finset.range r, EFactor p t r j hp.ne_zero := by
  induction r with
  | zero =>
    simp only [pow_zero, mul_one, expand_one_apply, Finset.range_zero, Finset.prod_empty]
  | succ r ih =>
    have hpow : t * p ^ (r + 1) = p * (t * p ^ r) := by rw [pow_succ]; ring
    rw [hpow, pow_mul, U_pow_p_eq_expand_mul_exp hp, mul_pow, ← map_pow, ih, map_mul,
      ← expand_mul,
      expand_congr (show p * p ^ r = p ^ (r + 1) by rw [pow_succ, mul_comm]) _ (pow_ne_zero (r + 1) hp.ne_zero),
      map_prod]
    have hprod_eq : ∏ j ∈ Finset.range r, (EFactor p t r j hp.ne_zero).expand p hp.ne_zero =
        ∏ j ∈ Finset.range r, EFactor p t (r + 1) (j + 1) hp.ne_zero :=
      Finset.prod_congr rfl fun j _ => EFactor_expand hp.ne_zero
    have hG0 : constantCoeff (GSeries p) = 0 := constantCoeff_GSeries p
    have hpG0 : constantCoeff ((p : ℚ) • GSeries p) = 0 := by
      rw [smul_eq_C_mul, map_mul, constantCoeff_C, hG0, mul_zero]
    have hj0 : ((exp ℚ).subst ((p : ℚ) • GSeries p)) ^ (t * p ^ r) =
        EFactor p t (r + 1) 0 hp.ne_zero := by
      rw [← subst_exp_nat_smul hpG0 (t * p ^ r)]
      unfold EFactor
      simp only [pow_zero, expand_one_apply, Nat.sub_zero, smul_smul]
      congr 2
      rw [pow_succ]
      push_cast
      ring
    rw [hprod_eq, hj0, mul_assoc, Finset.prod_range_succ' (fun j => EFactor p t (r + 1) j hp.ne_zero) r]

lemma U_pow_diff_factorization {p : ℕ} (hp : p.Prime) (t : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    USeries 0 ^ (t * p ^ r) - (USeries 0 ^ (t * p ^ (r - 1))).expand p hp.ne_zero =
      (USeries 0 ^ t).expand (p ^ r) (pow_ne_zero r hp.ne_zero) *
        (∏ j ∈ Finset.range r, EFactor p t r j hp.ne_zero -
         ∏ j ∈ Finset.Ico 1 r, EFactor p t r j hp.ne_zero) := by
  rw [U_pow_telescoping hp t r, U_pow_telescoping hp t (r - 1), map_mul, ← expand_mul,
    expand_congr (show p * p ^ (r - 1) = p ^ r by
      conv_rhs => rw [show r = 1 + (r - 1) by omega]; rw [pow_add, pow_one]) _ (pow_ne_zero r hp.ne_zero),
    map_prod]
  have hprod : ∏ j ∈ Finset.range (r - 1), (EFactor p t (r - 1) j hp.ne_zero).expand p hp.ne_zero =
      ∏ j ∈ Finset.Ico 1 r, EFactor p t r j hp.ne_zero := by
    set F : ℕ → PowerSeries ℚ := fun j => EFactor p t r j hp.ne_zero
    have h1 : ∏ j ∈ Finset.range (r - 1), (EFactor p t (r - 1) j hp.ne_zero).expand p hp.ne_zero =
        ∏ j ∈ Finset.range (r - 1), F (j + 1) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have := EFactor_expand (p := p) (t := t) (r := r - 1) (j := j) hp.ne_zero
      rwa [show r - 1 + 1 = r by omega] at this
    rw [h1, ← Nat.Ico_zero_eq_range]
    change ∏ j ∈ Finset.Ico 0 (r - 1), F (j + 1) = ∏ j ∈ Finset.Ico 1 r, F j
    have hshift := Finset.prod_Ico_add' F 0 (r - 1) 1
    rw [zero_add, show r - 1 + 1 = r by omega] at hshift
    exact hshift
  rw [hprod, mul_sub]

/- ### p-Integral Subring and Reduction to `ZMod p` for Dwork's Lemma -/

lemma vpGe_zero_iff_not_dvd_den {p : ℕ} [hp : Fact p.Prime] (q : ℚ) :
    VpGe p 0 q ↔ ¬ p ∣ q.den := by
  by_cases hq : q = 0
  · subst hq; simp [vpGe_zero, hp.out.not_dvd_one]
  · unfold VpGe
    rw [or_iff_right hq]
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hnum_ne : (q.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hv : padicValRat p q = (padicValNat p q.num.natAbs : ℤ) - (padicValNat p q.den : ℤ) := by
      conv_lhs => rw [hq_eq]
      rw [padicValRat.div hnum_ne hden_ne, ← padicValRat_of_nat]
      have hnum_v : padicValRat p (q.num : ℚ) = (padicValNat p q.num.natAbs : ℤ) := by
        rw [padicValRat.of_int, padicValInt]
      rw [hnum_v]
    rw [hv]
    constructor
    · intro hle hdvd
      have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
      have hndvd_num : ¬ p ∣ q.num.natAbs := fun h =>
        hp.out.not_dvd_one (hcop ▸ Nat.dvd_gcd h hdvd)
      have hv_num : padicValNat p q.num.natAbs = 0 := padicValNat.eq_zero_of_not_dvd hndvd_num
      have hv_den : 1 ≤ padicValNat p q.den := one_le_padicValNat_of_dvd q.den_nz hdvd
      omega
    · intro hndvd
      have hv_den : padicValNat p q.den = 0 := padicValNat.eq_zero_of_not_dvd hndvd
      omega

lemma vpGe_one_iff_dvd_num {p : ℕ} [hp : Fact p.Prime] {q : ℚ} (hq0 : VpGe p 0 q) :
    VpGe p 1 q ↔ (p : ℤ) ∣ q.num := by
  by_cases hq : q = 0
  · subst hq; simp [vpGe_zero]
  · unfold VpGe
    rw [or_iff_right hq]
    have hndvd_den : ¬ p ∣ q.den := (vpGe_zero_iff_not_dvd_den q).mp hq0
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hnum_ne : (q.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hv : padicValRat p q = (padicValNat p q.num.natAbs : ℤ) := by
      conv_lhs => rw [hq_eq]
      rw [padicValRat.div hnum_ne hden_ne, ← padicValRat_of_nat,
        padicValNat.eq_zero_of_not_dvd hndvd_den, Nat.cast_zero, sub_zero,
        padicValRat.of_int, padicValInt]
    rw [hv, Int.natCast_dvd]
    constructor
    · intro hle
      have h1 : 1 ≤ padicValNat p q.num.natAbs := by omega
      exact (dvd_iff_padicValNat_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq))).mpr (by omega)
    · intro hdvd
      have h1 := one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)) hdvd
      omega

def pIntSubring (p : ℕ) [Fact p.Prime] : Subring ℚ where
  carrier := {q | VpGe p 0 q}
  mul_mem' := fun hx hy => by simpa using vpGe_mul hx hy
  one_mem' := vpGe_natCast_zero 1
  add_mem' := fun hx hy => vpGe_add hx hy
  zero_mem' := vpGe_zero p 0
  neg_mem' := fun hx => vpGe_neg hx

noncomputable def pIntToZMod (p : ℕ) [hp : Fact p.Prime] : pIntSubring p →+* ZMod p := by
  let f : pIntSubring p → ZMod p := fun x => (x.1.num : ZMod p) * (x.1.den : ZMod p)⁻¹
  have hf_char : ∀ (x : pIntSubring p) (a : ℤ) (b : ℕ), ¬ p ∣ b → x.1 = (a : ℚ) / (b : ℚ) →
      f x = (a : ZMod p) * (b : ZMod p)⁻¹ := by
    intro x a b hb hxeq
    have hxden : ¬ p ∣ x.1.den := (vpGe_zero_iff_not_dvd_den x.1).mp x.2
    have hb_ne : (b : ZMod p) ≠ 0 := by
      intro h; exact hb ((ZMod.natCast_eq_zero_iff b p).mp h)
    have hxd_ne : (x.1.den : ZMod p) ≠ 0 := by
      intro h; exact hxden ((ZMod.natCast_eq_zero_iff x.1.den p).mp h)
    have hcrossQ : (x.1.num : ℚ) * (b : ℚ) = (a : ℚ) * (x.1.den : ℚ) := by
      have h1 : (x.1.num : ℚ) / (x.1.den : ℚ) = (a : ℚ) / (b : ℚ) := by
        rw [Rat.num_div_den, hxeq]
      have hxdQ : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_nz
      have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hb (h ▸ dvd_zero p))
      field_simp [hxdQ, hbQ] at h1
      exact h1.trans (mul_comm _ _)
    have hcrossZ : x.1.num * (b : ℤ) = a * (x.1.den : ℤ) := by exact_mod_cast hcrossQ
    have hcrossM : (x.1.num : ZMod p) * (b : ZMod p) = (a : ZMod p) * (x.1.den : ZMod p) := by
      have := congrArg (Int.cast (R := ZMod p)) hcrossZ
      simpa using this
    dsimp only [f]
    calc (x.1.num : ZMod p) * (x.1.den : ZMod p)⁻¹
        = ((x.1.num : ZMod p) * (b : ZMod p)) * (b : ZMod p)⁻¹ * (x.1.den : ZMod p)⁻¹ := by
          rw [mul_assoc (x.1.num : ZMod p), mul_inv_cancel₀ hb_ne, mul_one]
      _ = ((a : ZMod p) * (x.1.den : ZMod p)) * (b : ZMod p)⁻¹ * (x.1.den : ZMod p)⁻¹ := by
          rw [hcrossM]
      _ = (a : ZMod p) * (b : ZMod p)⁻¹ * ((x.1.den : ZMod p) * (x.1.den : ZMod p)⁻¹) := by ring
      _ = (a : ZMod p) * (b : ZMod p)⁻¹ := by rw [mul_inv_cancel₀ hxd_ne, mul_one]
  refine
    { toFun := f
      map_one' := by simp [f]
      map_mul' := fun x y => by
        have hxd : ¬ p ∣ x.1.den := (vpGe_zero_iff_not_dvd_den x.1).mp x.2
        have hyd : ¬ p ∣ y.1.den := (vpGe_zero_iff_not_dvd_den y.1).mp y.2
        have hprod_d : ¬ p ∣ x.1.den * y.1.den := fun hd =>
          (hp.out.dvd_mul.mp hd).elim hxd hyd
        have hmul_eq : (x * y).1 = ((x.1.num * y.1.num : ℤ) : ℚ) / ((x.1.den * y.1.den : ℕ) : ℚ) := by
          change x.1 * y.1 = _
          conv_lhs => rw [← Rat.num_div_den x.1, ← Rat.num_div_den y.1]
          push_cast; ring
        rw [hf_char (x * y) (x.1.num * y.1.num) (x.1.den * y.1.den) hprod_d hmul_eq]
        dsimp only [f]; push_cast; rw [mul_inv]; ring
      map_zero' := by simp [f]
      map_add' := fun x y => by
        have hxd : ¬ p ∣ x.1.den := (vpGe_zero_iff_not_dvd_den x.1).mp x.2
        have hyd : ¬ p ∣ y.1.den := (vpGe_zero_iff_not_dvd_den y.1).mp y.2
        have hprod_d : ¬ p ∣ x.1.den * y.1.den := fun hd =>
          (hp.out.dvd_mul.mp hd).elim hxd hyd
        have hxd_ne : (x.1.den : ZMod p) ≠ 0 := fun h => hxd ((ZMod.natCast_eq_zero_iff _ p).mp h)
        have hyd_ne : (y.1.den : ZMod p) ≠ 0 := fun h => hyd ((ZMod.natCast_eq_zero_iff _ p).mp h)
        have hadd_eq : (x + y).1 =
            ((x.1.num * (y.1.den : ℤ) + y.1.num * (x.1.den : ℤ) : ℤ) : ℚ) /
            ((x.1.den * y.1.den : ℕ) : ℚ) := by
          change x.1 + y.1 = _
          conv_lhs => rw [← Rat.num_div_den x.1, ← Rat.num_div_den y.1]
          have hxQ : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_nz
          have hyQ : (y.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.1.den_nz
          push_cast; field_simp [hxQ, hyQ]
        rw [hf_char (x + y) _ _ hprod_d hadd_eq]
        dsimp only [f]; push_cast
        field_simp [hxd_ne, hyd_ne] }

lemma pIntToZMod_eq_zero_iff {p : ℕ} [hp : Fact p.Prime] (x : pIntSubring p) :
    pIntToZMod p x = 0 ↔ VpGe p 1 x.1 := by
  have hxd : ¬ p ∣ x.1.den := (vpGe_zero_iff_not_dvd_den x.1).mp x.2
  have hxd_ne : (x.1.den : ZMod p) ≠ 0 := fun h => hxd ((ZMod.natCast_eq_zero_iff _ p).mp h)
  change (x.1.num : ZMod p) * (x.1.den : ZMod p)⁻¹ = 0 ↔ VpGe p 1 x.1
  rw [mul_eq_zero, or_iff_left (inv_ne_zero hxd_ne), ZMod.intCast_zmod_eq_zero_iff_dvd,
    vpGe_one_iff_dvd_num x.2]

lemma poly_pow_prime_zmod {p : ℕ} [hp : Fact p.Prime] (m : ℕ) (a : ℕ → ZMod p) :
    (∑ k ∈ Finset.range m, Polynomial.C (a k) * Polynomial.X ^ k) ^ p =
      ∑ k ∈ Finset.range m, Polynomial.C (a k) * Polynomial.X ^ (p * k) := by
  induction m with
  | zero => simp [zero_pow hp.out.ne_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, add_pow_char, ih, Finset.sum_range_succ]
    congr 1
    rw [mul_pow, ← map_pow, ZMod.pow_card, ← pow_mul, mul_comm m p]

lemma vpGe_coeff_exp_pG {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    ∀ m : ℕ, (1 ≤ m → VpGe p 1 (coeff m ((exp ℚ).subst ((p : ℚ) • GSeries p)))) ∧
      VpGe p 0 (coeff m ((exp ℚ).subst ((p : ℚ) • GSeries p))) := by
  have hG_ge0 : ∀ k, VpGe p 0 (coeff k (GSeries p)) := by
    intro k
    dsimp only [GSeries]; rw [coeff_mk]
    by_cases hk0 : k = 0
    · subst hk0; simp [gCoeff, vpGe_zero]
    · set u := padicValNat p k
      set b := k / p ^ u
      have hkb : p ^ u * b = k := Nat.mul_div_cancel' pow_padicValNat_dvd
      have hnb : ¬ p ∣ b := by
        intro hpb
        obtain ⟨c, hc⟩ := hpb
        have h1 : p ^ (u + 1) ∣ k := ⟨c, by rw [← hkb, hc, pow_succ]; ring⟩
        have := (padicValNat_dvd_iff_le hk0).mp h1
        omega
      rw [← hkb]
      exact vpGe_mono (Int.natCast_nonneg _) (vpGe_gCoeff hp5 u b hnb)
  have hpG_ge1 : ∀ k, VpGe p 1 (coeff k ((p : ℚ) • GSeries p)) := by
    intro k
    rw [map_smul, smul_eq_mul]
    have hp1 : VpGe p 1 (p : ℚ) := by simpa using vpGe_p_pow (p := p) 1
    simpa using vpGe_mul hp1 (hG_ge0 k)
  have hpow_ge : ∀ (d m : ℕ), VpGe p (d : ℤ) (coeff m (((p : ℚ) • GSeries p) ^ d)) := by
    intro d
    induction d with
    | zero =>
      intro m
      rw [pow_zero, coeff_one]
      split_ifs
      · exact vpGe_natCast_zero 1
      · exact vpGe_zero p 0
    | succ d ih =>
      intro m
      rw [pow_succ, coeff_mul]
      refine vpGe_sum _ _ fun x _ => ?_
      simpa [Nat.cast_add] using vpGe_mul (ih x.1) (hpG_ge1 x.2)
  have hpG0 : constantCoeff ((p : ℚ) • GSeries p) = 0 := by
    rw [smul_eq_C_mul, map_mul, constantCoeff_C, constantCoeff_GSeries, mul_zero]
  intro m
  have hterm : ∀ d : ℕ, (1 ≤ m → VpGe p 1 (coeff d (exp ℚ) • coeff m (((p : ℚ) • GSeries p) ^ d))) ∧
      VpGe p 0 (coeff d (exp ℚ) • coeff m (((p : ℚ) • GSeries p) ^ d)) := by
    intro d
    rw [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, one_div_mul_eq_div]
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · constructor
      · intro hm1
        rw [pow_zero, coeff_one, if_neg (by omega), zero_div]
        exact vpGe_zero p 1
      · rw [pow_zero, coeff_one]; split_ifs
        · simp only [Nat.factorial_zero, Nat.cast_one, div_one]; exact vpGe_natCast_zero 1
        · simp [vpGe_zero]
    · have hdiv := vpGe_div_nat (Nat.factorial_ne_zero d) (hpow_ge d m)
      have hlt : padicValNat p d.factorial < d :=
        padicValNat_factorial_lt_of_ne_zero p (by omega)
      have h1 : VpGe p 1 (coeff m (((p : ℚ) • GSeries p) ^ d) / (d.factorial : ℚ)) :=
        vpGe_mono (by omega) hdiv
      exact ⟨fun _ => h1, vpGe_mono (by omega) h1⟩
  have hsubst : coeff m ((exp ℚ).subst ((p : ℚ) • GSeries p)) =
      ∑ d ∈ Finset.range (m + 1), coeff d (exp ℚ) • coeff m (((p : ℚ) • GSeries p) ^ d) := by
    rw [coeff_subst' (hasSubst_of_constantCoeff_zero hpG0),
      finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 1))]
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hd (by rw [coeff_pow_eq_zero_of_lt hpG0 (by omega), smul_zero])
  rw [hsubst]
  exact ⟨fun hm1 => vpGe_sum _ _ fun d _ => (hterm d).1 hm1,
         vpGe_sum _ _ fun d _ => (hterm d).2⟩

theorem dwork_U_integral {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    ∀ m : ℕ, VpGe p 0 (coeff m (USeries 0)) := by
  set U := USeries 0
  set E := (exp ℚ).subst ((p : ℚ) • GSeries p)
  have hE := vpGe_coeff_exp_pG (p := p) hp5
  have hE0 : coeff 0 E = 1 := by
    rw [coeff_zero_eq_constantCoeff]
    exact constantCoeff_subst_exp (by rw [smul_eq_C_mul, map_mul, constantCoeff_C, constantCoeff_GSeries, mul_zero])
  have hUp : U ^ p = U.expand p hp.out.ne_zero * E := U_pow_p_eq_expand_mul_exp hp.out
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · rw [coeff_zero_eq_constantCoeff, constantCoeff_USeries]
      exact vpGe_natCast_zero 1
    · -- Split U = P_ps + R where P_ps is truncation below m
      let uInt : ℕ → pIntSubring p := fun k => if h : k < m then ⟨coeff k U, ih k h⟩ else 0
      set P_ring : Polynomial (pIntSubring p) :=
        ∑ k ∈ Finset.range m, Polynomial.C (uInt k) * Polynomial.X ^ k
      set P_ps : PowerSeries ℚ := (P_ring.map (pIntSubring p).subtype : PowerSeries ℚ)
      set R : PowerSeries ℚ := U - P_ps
      have hP_coeff : ∀ k, coeff k P_ps = if k < m then coeff k U else 0 := by
        intro k
        dsimp only [P_ps, P_ring]
        rw [Polynomial.coeff_coe, Polynomial.coeff_map, Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul_X_pow]
        by_cases hkm : k < m
        · rw [if_pos hkm, Finset.sum_eq_single k]
          · simp [uInt, hkm]
          · intro b _ hbk; simp [hbk.symm]
          · intro h; exfalso; exact h (Finset.mem_range.mpr hkm)
        · rw [if_neg hkm, Finset.sum_eq_zero, map_zero]
          intro b hb
          have hbm : b < m := Finset.mem_range.mp hb
          simp [show k ≠ b by omega]
      have hR_lt : ∀ k < m, coeff k R = 0 := by
        intro k hk; dsimp only [R]; rw [map_sub, hP_coeff, if_pos hk, sub_self]
      have hR_m : coeff m R = coeff m U := by
        dsimp only [R]; rw [map_sub, hP_coeff, if_neg (lt_irrefl m), sub_zero]
      have hP0 : constantCoeff P_ps = 1 := by
        rw [← coeff_zero_eq_constantCoeff, hP_coeff, if_pos hmpos,
          coeff_zero_eq_constantCoeff, constantCoeff_USeries]
      -- Compute coeff m (U ^ p) = p * coeff m U + coeff m (P_ps ^ p)
      have hR_pow_zero : ∀ j, 2 ≤ j → ∀ k ≤ m, coeff k (R ^ j) = 0 := by
        intro j hj
        have hR_pow_lt : ∀ d k, k < d * m → coeff k (R ^ d) = 0 := by
          intro d
          induction d with
          | zero => intro k hk; omega
          | succ d ihd =>
            intro k hk
            rw [pow_succ, coeff_mul]
            refine Finset.sum_eq_zero fun x hx => ?_
            have hsum : x.1 + x.2 = k := by simpa using hx
            by_cases hx2 : x.2 < m
            · rw [hR_lt x.2 hx2, mul_zero]
            · rw [ihd x.1 (by nlinarith), zero_mul]
        intro k hk
        exact hR_pow_lt j k (by nlinarith)
      have hUp_m : coeff m (U ^ p) = (p : ℚ) * coeff m U + coeff m (P_ps ^ p) := by
        have hU_eq : U = P_ps + R := by dsimp only [R]; ring
        conv_lhs => rw [hU_eq]
        rw [add_pow, map_sum]
        have hsplit : ∑ j ∈ Finset.range (p + 1), coeff m (P_ps ^ j * R ^ (p - j) * (p.choose j : PowerSeries ℚ)) =
            coeff m (P_ps ^ p * R ^ 0 * (p.choose p : PowerSeries ℚ)) +
            coeff m (P_ps ^ (p - 1) * R ^ 1 * (p.choose (p - 1) : PowerSeries ℚ)) := by
          rw [show Finset.range (p + 1) = insert p (insert (p - 1) (Finset.range (p - 1))) by
                ext k; simp only [Finset.mem_range, Finset.mem_insert]; omega]
          rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
          have hrest : ∑ j ∈ Finset.range (p - 1),
              coeff m (P_ps ^ j * R ^ (p - j) * (p.choose j : PowerSeries ℚ)) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjlt : j < p - 1 := Finset.mem_range.mp hj
            rw [mul_comm (P_ps ^ j), mul_assoc]
            exact coeff_mul_eq_zero_of_lt (hR_pow_zero (p - j) (by omega))
          rw [hrest, add_zero, Nat.sub_self, show p - (p - 1) = 1 by omega]
        rw [hsplit, Nat.choose_self, pow_zero, mul_one, Nat.cast_one, mul_one,
          pow_one, Nat.choose_symm (by omega), Nat.choose_one_right]
        have h1 : coeff m (P_ps ^ (p - 1) * R * (p : PowerSeries ℚ)) = (p : ℚ) * coeff m U := by
          rw [show (p : PowerSeries ℚ) = C (p : ℚ) by simp, coeff_mul_C, coeff_mul,
            Finset.sum_eq_single (0, m)]
          · rw [coeff_zero_eq_constantCoeff, map_pow, hP0, one_pow, one_mul, hR_m, mul_comm]
          · intro x hx hxm
            have hxsum : x.1 + x.2 = m := by simpa using hx
            have hx2 : x.2 < m := by
              rcases eq_or_lt_of_le (show x.2 ≤ m by omega) with heq | hlt
              · exfalso; apply hxm; ext <;> simp <;> omega
              · exact hlt
            rw [hR_lt x.2 hx2, mul_zero]
          · intro hmem; exfalso; exact hmem (by simp)
        rw [h1, add_comm]
      -- Compare coeff m (P_ps ^ p) with coeff m (U.expand p) via pIntToZMod
      have hPp_cong : VpGe p 1 (coeff m (P_ps ^ p) - coeff m (U.expand p hp.out.ne_zero)) := by
        have hPm_eq : coeff m (P_ps ^ p) = ((P_ring ^ p).coeff m).1 := by
          dsimp only [P_ps]
          rw [← Polynomial.coe_pow, Polynomial.coeff_coe, ← Polynomial.map_pow, Polynomial.coeff_map]
          rfl
        have hUe_mem : VpGe p 0 (coeff m (U.expand p hp.out.ne_zero)) := by
          rw [coeff_expand]
          split_ifs with hpm
          · exact ih (m / p) (Nat.div_lt_self hmpos hp.out.one_lt)
          · exact vpGe_zero p 0
        set xdiff : pIntSubring p :=
          (P_ring ^ p).coeff m - ⟨coeff m (U.expand p hp.out.ne_zero), hUe_mem⟩
        have hxdiff_val : xdiff.1 = coeff m (P_ps ^ p) - coeff m (U.expand p hp.out.ne_zero) := by
          change ((P_ring ^ p).coeff m).1 - coeff m (U.expand p hp.out.ne_zero) = _
          rw [hPm_eq]
        rw [← hxdiff_val, ← pIntToZMod_eq_zero_iff xdiff]
        rw [map_sub, sub_eq_zero]
        have hmap_Pp : pIntToZMod p ((P_ring ^ p).coeff m) =
            ((P_ring.map (pIntToZMod p)) ^ p).coeff m := by
          rw [← Polynomial.map_pow, Polynomial.coeff_map]
        rw [hmap_Pp]
        have hPmap : P_ring.map (pIntToZMod p) =
            ∑ k ∈ Finset.range m,
              Polynomial.C (pIntToZMod p (uInt k)) * Polynomial.X ^ k := by
          dsimp only [P_ring]
          rw [Polynomial.map_sum]
          refine Finset.sum_congr rfl fun k _ => by simp
        rw [hPmap, poly_pow_prime_zmod, Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul_X_pow]
        by_cases hpm : p ∣ m
        · have hdiv_lt : m / p < m := Nat.div_lt_self hmpos hp.out.one_lt
          rw [Finset.sum_eq_single (m / p)]
          · rw [if_pos (Nat.mul_div_cancel' hpm).symm]
            congr 1
            ext
            simp [uInt, hdiv_lt, coeff_expand, hpm]
          · intro b _ hbm
            rw [if_neg]
            intro heq
            apply hbm
            rw [heq, Nat.mul_div_cancel_left b hp.out.pos]
          · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr hdiv_lt)
        · rw [Finset.sum_eq_zero]
          · symm
            have h0 : (⟨coeff m (U.expand p hp.out.ne_zero), hUe_mem⟩ : pIntSubring p) = 0 := by
              ext; simp [coeff_expand, hpm]
            rw [h0, map_zero]
          · intro b _
            rw [if_neg]
            intro heq
            exact hpm ⟨b, heq⟩
      -- Also coeff m (U ^ p) - coeff m (U.expand p) has VpGe p 1
      have hUp_diff : VpGe p 1 (coeff m (U ^ p) - coeff m (U.expand p hp.out.ne_zero)) := by
        rw [hUp, coeff_mul]
        have hsplit : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
              coeff x.1 (U.expand p hp.out.ne_zero) * coeff x.2 E -
            coeff m (U.expand p hp.out.ne_zero) =
            ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal m).erase (m, 0),
              coeff x.1 (U.expand p hp.out.ne_zero) * coeff x.2 E := by
          have hmem : (m, 0) ∈ Finset.HasAntidiagonal.antidiagonal m := by simp
          rw [← Finset.add_sum_erase _ _ hmem, hE0, mul_one, add_sub_cancel_left]
        rw [hsplit]
        refine vpGe_sum _ _ fun x hx => ?_
        have hne : x ≠ (m, 0) := (Finset.mem_erase.mp hx).1
        have hxsum : x.1 + x.2 = m := by simpa using (Finset.mem_erase.mp hx).2
        have hx2_pos : 1 ≤ x.2 := by
          by_contra h0
          have hx20 : x.2 = 0 := by omega
          apply hne; ext <;> simp <;> omega
        have hx1_lt : x.1 < m := by omega
        have h1 : VpGe p 0 (coeff x.1 (U.expand p hp.out.ne_zero)) := by
          rw [coeff_expand]
          split_ifs with hpx
          · exact ih (x.1 / p) (lt_of_le_of_lt (Nat.div_le_self _ _) hx1_lt)
          · exact vpGe_zero p 0
        have h2 : VpGe p 1 (coeff x.2 E) := (hE x.2).1 hx2_pos
        simpa using vpGe_mul h1 h2
      -- Combine: p * coeff m U = (coeff m (U^p) - coeff m (U.expand p)) - (coeff m (P_ps^p) - coeff m (U.expand p))
      have hpU : VpGe p 1 ((p : ℚ) * coeff m U) := by
        have hEq : (p : ℚ) * coeff m U =
            (coeff m (U ^ p) - coeff m (U.expand p hp.out.ne_zero)) -
            (coeff m (P_ps ^ p) - coeff m (U.expand p hp.out.ne_zero)) := by
          rw [hUp_m]; ring
        rw [hEq]
        exact vpGe_sub hUp_diff hPp_cong
      have hdiv := vpGe_div_nat hp.out.ne_zero hpU
      rw [padicValNat_self, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)] at hdiv
      simpa using hdiv

/- ### Truncated Exponential Product Expansion of `∏ EFactor` -/

lemma coeff_pow_eq_of_eq_le {f g : PowerSeries ℚ} {M : ℕ}
    (h : ∀ k ≤ M, coeff k f = coeff k g) (d : ℕ) :
    ∀ m ≤ M, coeff m (f ^ d) = coeff m (g ^ d) := by
  induction d with
  | zero => intro m _; simp
  | succ d ih =>
    intro m hm
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxsum : x.1 + x.2 = m := by simpa using hx
    rw [ih x.1 (by omega), h x.2 (by omega)]

lemma coeff_subst_exp_eq_of_eq_le {f g : PowerSeries ℚ} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) {M : ℕ} (h : ∀ k ≤ M, coeff k f = coeff k g) :
    ∀ m ≤ M, coeff m ((exp ℚ).subst f) = coeff m ((exp ℚ).subst g) := by
  intro m hm
  rw [coeff_subst' (hasSubst_of_constantCoeff_zero hf),
      coeff_subst' (hasSubst_of_constantCoeff_zero hg)]
  refine finsum_congr fun d => ?_
  rw [coeff_pow_eq_of_eq_le h d m hm]

lemma coeff_prod_eq_of_eq_le {α : Type*} (s : Finset α) (F₁ F₂ : α → PowerSeries ℚ) {M : ℕ}
    (h : ∀ a ∈ s, ∀ k ≤ M, coeff k (F₁ a) = coeff k (F₂ a)) :
    ∀ m ≤ M, coeff m (∏ a ∈ s, F₁ a) = coeff m (∏ a ∈ s, F₂ a) := by
  classical
  induction s using Finset.induction with
  | empty => intro m _; simp
  | insert a s has ih =>
    intro m hm
    rw [Finset.prod_insert has, Finset.prod_insert has, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxsum : x.1 + x.2 = m := by simpa using hx
    rw [h a (Finset.mem_insert_self a s) x.1 (by omega),
        ih (fun b hb => h b (Finset.mem_insert_of_mem hb)) x.2 (by omega)]

lemma subst_exp_finset_sum {α : Type*} (s : Finset α) (F : α → PowerSeries ℚ)
    (h0 : ∀ a ∈ s, constantCoeff (F a) = 0) :
    (exp ℚ).subst (∑ a ∈ s, F a) = ∏ a ∈ s, (exp ℚ).subst (F a) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    rw [subst_zero_eq_C_constantCoeff, constantCoeff_exp]; rfl
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has]
    have hs0 : constantCoeff (∑ b ∈ s, F b) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun b hb => h0 b (Finset.mem_insert_of_mem hb)
    rw [subst_exp_add (h0 a (Finset.mem_insert_self a s)) hs0,
      ih (fun b hb => h0 b (Finset.mem_insert_of_mem hb))]

lemma coeff_exp_monomial (a : ℚ) {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    coeff m ((exp ℚ).subst (C a * X ^ d)) =
      if d ∣ m then a ^ (m / d) / ((m / d).factorial : ℚ) else 0 := by
  have h0 : constantCoeff (C a * X ^ d) = 0 := by
    rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega), mul_zero]
  rw [coeff_subst' (hasSubst_of_constantCoeff_zero h0)]
  have hpow : ∀ e : ℕ, coeff m ((C a * X ^ d) ^ e) = if m = d * e then a ^ e else 0 := by
    intro e
    rw [mul_pow, ← C.map_pow, ← pow_mul, coeff_C_mul_X_pow]
  split_ifs with hdm
  · rw [finsum_eq_single _ (m / d)]
    · rw [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, hpow,
        if_pos (Nat.mul_div_cancel' hdm).symm, one_div_mul_eq_div]
    · intro e he
      rw [hpow, if_neg, smul_zero]
      intro hEq
      apply he
      rw [hEq, Nat.mul_div_cancel_left e (by omega)]
  · refine finsum_eq_zero_of_forall_eq_zero fun e => ?_
    rw [hpow, if_neg, smul_zero]
    intro hEq
    exact hdm ⟨e, hEq⟩

lemma exists_list_exp_monomial_expansion (p : ℕ) (c : ℕ × ℕ → ℚ)
    (L : List (ℕ × ℕ)) (hL : ∀ jk ∈ L, 1 ≤ jk.2 * p ^ jk.1) (m : ℕ) :
    ∃ T : List (List ℕ),
      (∀ es ∈ T, es.length = L.length ∧
        (List.zipWith (fun jk e => e * (jk.2 * p ^ jk.1)) L es).sum = m) ∧
      coeff m ((L.map fun jk => (exp ℚ).subst (C (c jk) * X ^ (jk.2 * p ^ jk.1))).prod) =
        (T.map fun es => (List.zipWith (fun jk e => (c jk) ^ e / (e.factorial : ℚ)) L es).prod).sum := by
  induction L generalizing m with
  | nil =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · refine ⟨[[]], by simp, by simp⟩
    · refine ⟨[], by simp, ?_⟩
      simp [coeff_one, Nat.ne_of_gt hmpos]
  | cons jk L' ih =>
    have hjk_pos : 1 ≤ jk.2 * p ^ jk.1 := hL jk (by simp)
    have hL' : ∀ x ∈ L', 1 ≤ x.2 * p ^ x.1 := fun x hx => hL x (by simp [hx])
    choose Tf hTf_valid hTf_eq using fun m₂ => ih hL' m₂
    let d := jk.2 * p ^ jk.1
    let piece : ℕ × ℕ → List (List ℕ) := fun x =>
      if d ∣ x.1 then (Tf x.2).map (fun es => (x.1 / d) :: es) else []
    let T : List (List ℕ) := (Finset.HasAntidiagonal.antidiagonal m).toList.flatMap piece
    refine ⟨T, ?_, ?_⟩
    · intro es hes
      dsimp only [T] at hes
      rw [List.mem_flatMap] at hes
      obtain ⟨x, hx_list, hes_piece⟩ := hes
      have hxsum : x.1 + x.2 = m := by simpa using (Finset.mem_toList.mp hx_list)
      dsimp only [piece] at hes_piece
      split_ifs at hes_piece with hdx
      · rw [List.mem_map] at hes_piece
        obtain ⟨es', hes', rfl⟩ := hes_piece
        have hv := hTf_valid x.2 es' hes'
        refine ⟨by simp [hv.1], ?_⟩
        simp only [List.zipWith_cons_cons, List.sum_cons, hv.2]
        have hmul : x.1 / d * d = x.1 := Nat.div_mul_cancel hdx
        dsimp only [d] at hmul ⊢
        omega
      · simp at hes_piece
    · simp only [List.map_cons, List.prod_cons, coeff_mul]
      have hsum_toList : ∀ (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → ℚ),
          ∑ x ∈ s, F x = (s.toList.map F).sum := fun s F => by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hsum_toList]
      have hlist_sum_flatMap : ∀ (l : List (ℕ × ℕ)) (F : ℕ × ℕ → List ℚ),
          (l.flatMap F).sum = (l.map fun a => (F a).sum).sum := by
        intro l F
        induction l with
        | nil => simp
        | cons a t iht => simp [iht]
      dsimp only [T]
      rw [List.map_flatMap, hlist_sum_flatMap]
      refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
      rw [coeff_exp_monomial (c jk) hjk_pos x.1, hTf_eq x.2]
      dsimp only [piece, d]
      split_ifs with hdx
      · rw [List.map_map]
        have hmul_sum : ∀ (l : List (List ℕ)) (a : ℚ) (g : List ℕ → ℚ),
            a * (l.map g).sum = (l.map fun es => a * g es).sum := by
          intro l a g
          induction l with
          | nil => simp
          | cons b t iht => simp [mul_add, iht]
        rw [hmul_sum]
        rfl
      · simp

lemma list_zip_to_finset_fn {p : ℕ} {c : ℕ × ℕ → ℚ} (L : List (ℕ × ℕ)) (hnd : L.Nodup)
    (es : List ℕ) (hlen : es.length = L.length) :
    ∃ e : ℕ × ℕ → ℕ,
      (List.zipWith (fun jk ek => ek * (jk.2 * p ^ jk.1)) L es).sum =
        ∑ jk ∈ L.toFinset, e jk * (jk.2 * p ^ jk.1) ∧
      (List.zipWith (fun jk ek => (c jk) ^ ek / (ek.factorial : ℚ)) L es).prod =
        ∏ jk ∈ L.toFinset, (c jk) ^ (e jk) / ((e jk).factorial : ℚ) ∧
      (∀ jk, jk ∉ L → e jk = 0) := by
  induction L generalizing es with
  | nil =>
    cases es with
    | nil => exact ⟨fun _ => 0, by simp, by simp, fun _ _ => rfl⟩
    | cons _ _ => simp at hlen
  | cons jk L' ih =>
    cases es with
    | nil => simp at hlen
    | cons ek es' =>
      rw [List.nodup_cons] at hnd
      obtain ⟨e', hdeg', hprod', hout'⟩ := ih hnd.2 es' (by simpa using hlen)
      refine ⟨Function.update e' jk ek, ?_, ?_, ?_⟩
      · have hnot : jk ∉ L'.toFinset := by simpa using hnd.1
        rw [List.toFinset_cons, Finset.sum_insert hnot, Function.update_self]
        simp only [List.zipWith_cons_cons, List.sum_cons, hdeg']
        congr 1
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ jk := fun h => hnot (h ▸ hx)
        rw [Function.update_of_ne hne]
      · have hnot : jk ∉ L'.toFinset := by simpa using hnd.1
        rw [List.toFinset_cons, Finset.prod_insert hnot, Function.update_self]
        simp only [List.zipWith_cons_cons, List.prod_cons, hprod']
        congr 1
        refine Finset.prod_congr rfl fun x hx => ?_
        have hne : x ≠ jk := fun h => hnot (h ▸ hx)
        rw [Function.update_of_ne hne]
      · intro x hx
        have hne : x ≠ jk := fun h => hx (h ▸ by simp)
        have hnot : x ∉ L' := fun h => hx (by simp [h])
        rw [Function.update_of_ne hne, hout' x hnot]

lemma vpGe_H_diff_coeff {p t r : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (ht : 1 ≤ t) (hr : 1 ≤ r) {m : ℕ} (_hm : 1 ≤ m) :
    VpGe p ((3 * r + padicValNat p t : ℕ) : ℤ)
      (coeff (m * p ^ r)
        (∏ j ∈ Finset.range r, EFactor p t r j hp.out.ne_zero -
         ∏ j ∈ Finset.Ico 1 r, EFactor p t r j hp.out.ne_zero)) := by
  set M := m * p ^ r
  set c : ℕ × ℕ → ℚ := fun jk => ((t * p ^ (r - jk.1) : ℕ) : ℚ) * gCoeff p jk.2
  set Emon : ℕ × ℕ → PowerSeries ℚ := fun jk =>
    (exp ℚ).subst (C (c jk) * X ^ (jk.2 * p ^ jk.1))
  -- Truncate each EFactor j at degree M
  have hEF_trunc : ∀ j ∈ Finset.range r, ∀ k ≤ M,
      coeff k (EFactor p t r j hp.out.ne_zero) =
      coeff k (∏ l ∈ Finset.Icc 1 M, Emon (j, l)) := by
    intro j _ k hk
    unfold EFactor
    have hG0 : constantCoeff (GSeries p) = 0 := constantCoeff_GSeries p
    have hLHS0 : constantCoeff ((((t * p ^ (r - j) : ℕ) : ℚ) • GSeries p).expand (p ^ j) (pow_ne_zero j hp.out.ne_zero)) = 0 := by
      rw [constantCoeff_expand, smul_eq_C_mul, map_mul, constantCoeff_C, hG0, mul_zero]
    have hmon0 : ∀ l ∈ Finset.Icc 1 M, constantCoeff (C (c (j, l)) * X ^ (l * p ^ j)) = 0 := by
      intro l hl
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      have hpos : 1 ≤ l * p ^ j := Nat.mul_pos hl1 (pow_pos hp.out.pos j)
      rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega), mul_zero]
    have hRHS0 : constantCoeff (∑ l ∈ Finset.Icc 1 M, C (c (j, l)) * X ^ (l * p ^ j)) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero hmon0
    rw [← subst_exp_finset_sum (Finset.Icc 1 M) (fun l => C (c (j, l)) * X ^ (l * p ^ j)) hmon0]
    refine coeff_subst_exp_eq_of_eq_le hLHS0 hRHS0 (fun d hd => ?_) k hk
    rw [coeff_expand, map_sum]
    by_cases hpd : p ^ j ∣ d
    · rw [if_pos hpd, map_smul, smul_eq_mul]
      dsimp only [GSeries]; rw [coeff_mk]
      set q := d / p ^ j
      by_cases hq0 : q = 0
      · rw [hq0, gCoeff, if_pos rfl, mul_zero]
        symm
        refine Finset.sum_eq_zero fun l hl => ?_
        have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
        have hpos : 1 ≤ l * p ^ j := Nat.mul_pos hl1 (pow_pos hp.out.pos j)
        have hd0 : d = 0 := by
          have hmul : p ^ j * q = d := Nat.mul_div_cancel' hpd
          rw [hq0, mul_zero] at hmul; exact hmul.symm
        rw [coeff_C_mul_X_pow, if_neg (by omega)]
      · have hq_mem : q ∈ Finset.Icc 1 M := by
          refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hq0, ?_⟩
          exact le_trans (Nat.div_le_self d (p ^ j)) hd
        rw [Finset.sum_eq_single q]
        · have hmul : d = q * p ^ j := by
            have := (Nat.mul_div_cancel' hpd).symm
            rw [mul_comm] at this; exact this
          rw [coeff_C_mul_X_pow, if_pos hmul]
        · intro l _ hlq
          rw [coeff_C_mul_X_pow, if_neg]
          intro hEq
          apply hlq
          have hdiv : d / p ^ j = l := by rw [hEq, Nat.mul_div_cancel _ (pow_pos hp.out.pos j)]
          exact hdiv.symm
        · intro hmem; exfalso; exact hmem hq_mem
    · rw [if_neg hpd]
      symm
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [coeff_C_mul_X_pow, if_neg]
      intro hEq
      exact hpd ⟨l, by rw [hEq, mul_comm]⟩
  -- Rewrite both products as products of Emon over I₀ and Ipos
  set I₀ : Finset (ℕ × ℕ) := ({0} : Finset ℕ) ×ˢ Finset.Icc 1 M
  set Ipos : Finset (ℕ × ℕ) := Finset.Ico 1 r ×ˢ Finset.Icc 1 M
  have hdisj : Disjoint Ipos I₀ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_Ico.mp (Finset.mem_product.mp hx1).1).1
    have h2 := Finset.mem_singleton.mp (Finset.mem_product.mp hx2).1
    omega
  have hprod_I₀ : ∏ l ∈ Finset.Icc 1 M, Emon (0, l) = ∏ jk ∈ I₀, Emon jk := by
    dsimp only [I₀]; rw [Finset.prod_product, Finset.prod_singleton]
  have hprod_Ipos : ∏ j ∈ Finset.Ico 1 r, ∏ l ∈ Finset.Icc 1 M, Emon (j, l) = ∏ jk ∈ Ipos, Emon jk := by
    dsimp only [Ipos]; rw [Finset.prod_product]
  have hdiff_trunc :
      coeff M (∏ j ∈ Finset.range r, EFactor p t r j hp.out.ne_zero -
               ∏ j ∈ Finset.Ico 1 r, EFactor p t r j hp.out.ne_zero) =
      coeff M ((∏ jk ∈ Ipos, Emon jk) * ((∏ jk ∈ I₀, Emon jk) - 1)) := by
    rw [map_sub,
      coeff_prod_eq_of_eq_le (Finset.range r) _ (fun j => ∏ l ∈ Finset.Icc 1 M, Emon (j, l)) hEF_trunc M le_rfl,
      coeff_prod_eq_of_eq_le (Finset.Ico 1 r) _ (fun j => ∏ l ∈ Finset.Icc 1 M, Emon (j, l))
        (fun j hj => hEF_trunc j (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)) M le_rfl,
      ← map_sub]
    congr 1
    rw [show Finset.range r = insert 0 (Finset.Ico 1 r) by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.prod_insert (by simp), hprod_I₀, hprod_Ipos]
    ring
  rw [hdiff_trunc]
  -- Expand product via exists_list_exp_monomial_expansion on Ipos.toList and I₀.toList
  have hI_pos : ∀ jk ∈ Ipos.toList, 1 ≤ jk.2 * p ^ jk.1 := by
    intro jk hjk
    have h1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_toList.mp hjk)).2).1
    exact Nat.mul_pos h1 (pow_pos hp.out.pos jk.1)
  have hI0_pos : ∀ jk ∈ I₀.toList, 1 ≤ jk.2 * p ^ jk.1 := by
    intro jk hjk
    have h1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_toList.mp hjk)).2).1
    exact Nat.mul_pos h1 (pow_pos hp.out.pos jk.1)
  have hprod_list_Ipos : ∏ jk ∈ Ipos, Emon jk = (Ipos.toList.map Emon).prod := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  have hprod_list_I₀ : ∏ jk ∈ I₀, Emon jk = (I₀.toList.map Emon).prod := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  have hconst_I₀ : constantCoeff (∏ jk ∈ I₀, Emon jk) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun jk hjk => ?_
    have hk1 : 1 ≤ jk.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hjk).2).1
    have hpos : 1 ≤ jk.2 * p ^ jk.1 := Nat.mul_pos hk1 (pow_pos hp.out.pos jk.1)
    exact constantCoeff_subst_exp (by rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega), mul_zero])
  rw [coeff_mul]
  refine vpGe_sum _ _ fun x hx => ?_
  have hxsum : x.1 + x.2 = M := by simpa using hx
  rcases Nat.eq_zero_or_pos x.2 with hx20 | hx2pos
  · rw [hx20, coeff_zero_eq_constantCoeff, map_sub, hconst_I₀, map_one, sub_self, mul_zero]
    exact vpGe_zero p _
  · have hsub_eq : coeff x.2 ((∏ jk ∈ I₀, Emon jk) - 1) = coeff x.2 (∏ jk ∈ I₀, Emon jk) := by
      rw [map_sub, coeff_one, if_neg (by omega), sub_zero]
    rw [hsub_eq, hprod_list_Ipos, hprod_list_I₀]
    obtain ⟨Tpos, hTpos_valid, hTpos_eq⟩ := exists_list_exp_monomial_expansion p c Ipos.toList hI_pos x.1
    obtain ⟨T₀, hT₀_valid, hT₀_eq⟩ := exists_list_exp_monomial_expansion p c I₀.toList hI0_pos x.2
    rw [hTpos_eq, hT₀_eq]
    have hmul_sum_vp : ∀ (l₁ l₂ : List (List ℕ)) (f₁ f₂ : List ℕ → ℚ) (B : ℤ),
        (∀ a ∈ l₁, ∀ b ∈ l₂, VpGe p B (f₁ a * f₂ b)) →
        VpGe p B ((l₁.map f₁).sum * (l₂.map f₂).sum) := by
      intro l₁ l₂ f₁ f₂ B hB
      induction l₁ with
      | nil => simp [vpGe_zero]
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, add_mul]
        refine vpGe_add ?_ (ih fun a' ha' b hb => hB a' (by simp [ha']) b hb)
        clear ih
        induction l₂ with
        | nil => simp [vpGe_zero]
        | cons b s ih2 =>
          simp only [List.map_cons, List.sum_cons, mul_add]
          exact vpGe_add (hB a (by simp) b (by simp)) (ih2 fun a' ha' b' hb' => hB a' ha' b' (by simp [hb']))
    refine hmul_sum_vp Tpos T₀ _ _ _ fun esPos hesPos es₀ hes₀ => ?_
    have hvPos := hTpos_valid esPos hesPos
    have hv₀ := hT₀_valid es₀ hes₀
    obtain ⟨ePos, hdegPos, hprodPos, _⟩ :=
      list_zip_to_finset_fn (p := p) (c := c) Ipos.toList (Finset.nodup_toList Ipos) esPos hvPos.1
    obtain ⟨e₀, hdeg₀, hprod₀, _⟩ :=
      list_zip_to_finset_fn (p := p) (c := c) I₀.toList (Finset.nodup_toList I₀) es₀ hv₀.1
    rw [Finset.toList_toFinset] at hdegPos hprodPos hdeg₀ hprod₀
    let e : ℕ × ℕ → ℕ := fun jk => if jk ∈ Ipos then ePos jk else e₀ jk
    have he_on_Ipos : ∀ jk ∈ Ipos, e jk = ePos jk := fun jk hjk => if_pos hjk
    have he_on_I₀ : ∀ jk ∈ I₀, e jk = e₀ jk := fun jk hjk =>
      if_neg (Finset.disjoint_right.mp hdisj hjk)
    have hterm_eq :
        (List.zipWith (fun jk ek => (c jk) ^ ek / (ek.factorial : ℚ)) Ipos.toList esPos).prod *
        (List.zipWith (fun jk ek => (c jk) ^ ek / (ek.factorial : ℚ)) I₀.toList es₀).prod =
        ∏ jk ∈ Ipos ∪ I₀, (c jk) ^ (e jk) / ((e jk).factorial : ℚ) := by
      rw [hprodPos, hprod₀, Finset.prod_union hdisj]
      congr 1
      · exact Finset.prod_congr rfl fun jk hjk => by rw [he_on_Ipos jk hjk]
      · exact Finset.prod_congr rfl fun jk hjk => by rw [he_on_I₀ jk hjk]
    rw [hterm_eq]
    have hdeg_total : ∑ jk ∈ Ipos ∪ I₀, e jk * (jk.2 * p ^ jk.1) = M := by
      rw [Finset.sum_union hdisj]
      have h1 : ∑ jk ∈ Ipos, e jk * (jk.2 * p ^ jk.1) = ∑ jk ∈ Ipos, ePos jk * (jk.2 * p ^ jk.1) :=
        Finset.sum_congr rfl fun jk hjk => by rw [he_on_Ipos jk hjk]
      have h2 : ∑ jk ∈ I₀, e jk * (jk.2 * p ^ jk.1) = ∑ jk ∈ I₀, e₀ jk * (jk.2 * p ^ jk.1) :=
        Finset.sum_congr rfl fun jk hjk => by rw [he_on_I₀ jk hjk]
      rw [h1, h2, ← hdegPos, ← hdeg₀, hvPos.2, hv₀.2, hxsum]
    have hI_valid : ∀ jk ∈ Ipos ∪ I₀, jk.1 < r ∧ 1 ≤ jk.2 := by
      intro jk hjk
      rcases Finset.mem_union.mp hjk with h1 | h2
      · have hp1 := Finset.mem_product.mp h1
        exact ⟨(Finset.mem_Ico.mp hp1.1).2, (Finset.mem_Icc.mp hp1.2).1⟩
      · have hp2 := Finset.mem_product.mp h2
        have hj0 : jk.1 = 0 := Finset.mem_singleton.mp hp2.1
        exact ⟨by omega, (Finset.mem_Icc.mp hp2.2).1⟩
    have hj0_ex : ∃ jk ∈ Ipos ∪ I₀, jk.1 = 0 ∧ 1 ≤ e jk := by
      have hsum0 : ∑ jk ∈ I₀, e₀ jk * (jk.2 * p ^ jk.1) = x.2 := by
        rw [← hdeg₀, hv₀.2]
      by_contra hnone
      push Not at hnone
      have hall0 : ∀ jk ∈ I₀, e₀ jk = 0 := fun jk hjk => by
        have hj1 : jk.1 = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp hjk).1
        have hlt := hnone jk (Finset.mem_union_right Ipos hjk) hj1
        rw [he_on_I₀ jk hjk] at hlt
        omega
      have hzero : ∑ jk ∈ I₀, e₀ jk * (jk.2 * p ^ jk.1) = 0 :=
        Finset.sum_eq_zero fun jk hjk => by rw [hall0 jk hjk, zero_mul]
      omega
    -- Apply vpGe_prod to ∏ jk ∈ Ipos ∪ I₀, (c jk)^(e jk) / (e jk)!
    let wtZ : ℕ × ℕ → ℤ := fun jk =>
      (e jk : ℤ) * (padicValNat p t : ℤ) +
      ((e jk : ℤ) * ((r - jk.1 : ℕ) + 2 * (padicValNat p jk.2 : ℕ) +
        2 * (padicValNat p (Nat.choose (2 * (jk.2 / p ^ padicValNat p jk.2))
                                      (jk.2 / p ^ padicValNat p jk.2)) : ℕ) : ℕ) -
       (padicValNat p (e jk).factorial : ℤ))
    have hfactor : ∀ jk ∈ Ipos ∪ I₀,
        VpGe p (wtZ jk) ((c jk) ^ (e jk) / ((e jk).factorial : ℚ)) := by
      intro jk hjk
      have hjk_pos : 1 ≤ jk.2 := (hI_valid jk hjk).2
      set u := padicValNat p jk.2
      set b := jk.2 / p ^ u
      have hkb : p ^ u * b = jk.2 := Nat.mul_div_cancel' pow_padicValNat_dvd
      have hnb : ¬ p ∣ b := by
        intro hpb
        obtain ⟨d, hd⟩ := hpb
        have h1 : p ^ (u + 1) ∣ jk.2 := ⟨d, by rw [← hkb, hd, pow_succ]; ring⟩
        have := (padicValNat_dvd_iff_le (by omega)).mp h1
        omega
      have hc_t : VpGe p ((padicValNat p t + (r - jk.1) : ℕ) : ℤ)
          (((t * p ^ (r - jk.1) : ℕ) : ℚ)) := by
        have hv : padicValNat p (t * p ^ (r - jk.1)) = padicValNat p t + (r - jk.1) := by
          rw [padicValNat.mul (by omega) (pow_ne_zero _ hp.out.ne_zero), padicValNat.prime_pow]
        rw [← hv]
        exact vpGe_natCast _
      have hc_g : VpGe p ((2 * u + 2 * padicValNat p (Nat.choose (2 * b) b) : ℕ) : ℤ)
          (gCoeff p jk.2) := by
        rw [← hkb]
        exact vpGe_gCoeff hp5 u b hnb
      have hc_val : VpGe p ((padicValNat p t : ℤ) +
          ((r - jk.1 : ℕ) + 2 * (u : ℕ) + 2 * (padicValNat p (Nat.choose (2 * b) b) : ℕ) : ℕ))
          (c jk) := by
        dsimp only [c]
        have hmul := vpGe_mul hc_t hc_g
        refine vpGe_mono ?_ hmul
        push_cast; omega
      have hpow := vpGe_pow hc_val (e jk)
      have hdiv := vpGe_div_nat (Nat.factorial_ne_zero (e jk)) hpow
      refine vpGe_mono ?_ hdiv
      dsimp only [wtZ, u, b]
      push_cast; ring_nf; omega
    have hprod_vp := vpGe_prod (Ipos ∪ I₀) (fun jk => (c jk) ^ (e jk) / ((e jk).factorial : ℚ)) wtZ hfactor
    refine vpGe_mono ?_ hprod_vp
    have hsum_split : ∑ jk ∈ Ipos ∪ I₀, wtZ jk =
        (∑ jk ∈ Ipos ∪ I₀, (e jk : ℤ)) * (padicValNat p t : ℤ) +
        ∑ jk ∈ Ipos ∪ I₀,
          ((e jk : ℤ) * ((r - jk.1 : ℕ) + 2 * (padicValNat p jk.2 : ℕ) +
            2 * (padicValNat p (Nat.choose (2 * (jk.2 / p ^ padicValNat p jk.2))
                                          (jk.2 / p ^ padicValNat p jk.2)) : ℕ) : ℕ) -
           (padicValNat p (e jk).factorial : ℤ)) := by
      dsimp only [wtZ]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hsum_split]
    have h3r : (3 * r : ℤ) ≤ ∑ jk ∈ Ipos ∪ I₀,
        ((e jk : ℤ) * ((r - jk.1 : ℕ) + 2 * (padicValNat p jk.2 : ℕ) +
          2 * (padicValNat p (Nat.choose (2 * (jk.2 / p ^ padicValNat p jk.2))
                                        (jk.2 / p ^ padicValNat p jk.2)) : ℕ) : ℕ) -
         (padicValNat p (e jk).factorial : ℤ)) :=
      monomial_valuation_bound hp5 hr (Ipos ∪ I₀) e hI_valid hj0_ex
        (by rw [hdeg_total]; exact dvd_mul_left (p ^ r) m)
    have hsum_e_ge1 : (1 : ℤ) ≤ ∑ jk ∈ Ipos ∪ I₀, (e jk : ℤ) := by
      obtain ⟨jk0, hjk0, _, he0⟩ := hj0_ex
      have hsingle_le : (e jk0 : ℤ) ≤ ∑ jk ∈ Ipos ∪ I₀, (e jk : ℤ) :=
        Finset.single_le_sum (fun _ _ => Int.natCast_nonneg _) hjk0
      omega
    have ht_part : (padicValNat p t : ℤ) ≤ (∑ jk ∈ Ipos ∪ I₀, (e jk : ℤ)) * (padicValNat p t : ℤ) := by
      have hv0 : (0 : ℤ) ≤ (padicValNat p t : ℤ) := Int.natCast_nonneg _
      nlinarith
    have hcast_lhs : ((3 * r + padicValNat p t : ℕ) : ℤ) = (3 * r : ℤ) + (padicValNat p t : ℤ) := by
      omega
    rw [hcast_lhs]
    linarith

/- ## Module 5: Final Assembly -/

lemma vpGe_U_pow_integral {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (t m : ℕ) :
    VpGe p 0 (coeff m (USeries 0 ^ t)) := by
  induction t generalizing m with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs
    · exact vpGe_natCast_zero 1
    · exact vpGe_zero p 0
  | succ t ih =>
    rw [pow_succ, coeff_mul]
    refine vpGe_sum _ _ fun x _ => ?_
    simpa using vpGe_mul (ih x.1) (dwork_U_integral hp5 x.2)

theorem vpGe_U_pow_diff {p t n r : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (ht : 1 ≤ t) (_hn : 1 ≤ n) (hr : 1 ≤ r) :
    VpGe p ((3 * r + padicValNat p t : ℕ) : ℤ)
      (coeff (n * p ^ r) (USeries 0 ^ (t * p ^ r) -
        (USeries 0 ^ (t * p ^ (r - 1))).expand p hp.out.ne_zero)) := by
  rw [U_pow_diff_factorization hp.out t hr, coeff_mul]
  refine vpGe_sum _ _ fun x hx => ?_
  have hxsum : x.1 + x.2 = n * p ^ r := by simpa using hx
  rw [coeff_expand]
  split_ifs with hpr1
  · have hpr2 : p ^ r ∣ x.2 := by
      have htot : p ^ r ∣ x.1 + x.2 := hxsum ▸ dvd_mul_left (p ^ r) n
      exact (Nat.dvd_add_right hpr1).mp htot
    obtain ⟨m, hm_eq⟩ := hpr2
    have hU : VpGe p 0 (coeff (x.1 / p ^ r) (USeries 0 ^ t)) :=
      vpGe_U_pow_integral hp5 t (x.1 / p ^ r)
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · rw [mul_zero] at hm_eq
      rw [hm_eq, coeff_zero_eq_constantCoeff, map_sub, map_prod, map_prod]
      have hEF0 : ∀ j, constantCoeff (EFactor p t r j hp.out.ne_zero) = 1 := fun j => by
        unfold EFactor
        exact constantCoeff_subst_exp (by
          rw [constantCoeff_expand, smul_eq_C_mul, map_mul, constantCoeff_C,
            constantCoeff_GSeries, mul_zero])
      simp [hEF0, vpGe_zero]
    · have hH : VpGe p ((3 * r + padicValNat p t : ℕ) : ℤ)
          (coeff x.2 (∏ j ∈ Finset.range r, EFactor p t r j hp.out.ne_zero -
                      ∏ j ∈ Finset.Ico 1 r, EFactor p t r j hp.out.ne_zero)) := by
        rw [hm_eq, mul_comm (p ^ r) m]
        exact vpGe_H_diff_coeff hp5 ht hr hmpos
      simpa using vpGe_mul hU hH
  · rw [zero_mul]
    exact vpGe_zero p _

end A184423Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a184423.main := by
  intro i hi p hp hp5 n r hn hr
  have : Fact p.Prime := ⟨hp⟩
  rw [A184423Proof.vpGe_iff_ratCong]
  set t := i * n
  have ht : 1 ≤ t := Nat.mul_pos hi hn
  have h1 : (i : ℚ) * OMA.S_oeis_a184423.A i (n * p ^ r) =
      PowerSeries.coeff (n * p ^ r) (A184423Proof.USeries 0 ^ (t * p ^ r)) := by
    have := A184423Proof.mul_A_eq_coeff_U_pow i (n * p ^ r) hi (Nat.mul_pos hn (pow_pos hp.pos r))
    rwa [← mul_assoc] at this
  have h2 : (i : ℚ) * OMA.S_oeis_a184423.A i (n * p ^ (r - 1)) =
      PowerSeries.coeff (n * p ^ r)
        ((A184423Proof.USeries 0 ^ (t * p ^ (r - 1))).expand p hp.ne_zero) := by
    have hmul : (i : ℚ) * OMA.S_oeis_a184423.A i (n * p ^ (r - 1)) =
        PowerSeries.coeff (n * p ^ (r - 1)) (A184423Proof.USeries 0 ^ (t * p ^ (r - 1))) := by
      have := A184423Proof.mul_A_eq_coeff_U_pow i (n * p ^ (r - 1)) hi
        (Nat.mul_pos hn (pow_pos hp.pos (r - 1)))
      rwa [← mul_assoc] at this
    rw [hmul, show n * p ^ r = p * (n * p ^ (r - 1)) by
      conv_lhs => rw [show r = 1 + (r - 1) by omega]
      rw [pow_add, pow_one]; ring, PowerSeries.coeff_expand_mul]
  have hdiff : A184423Proof.VpGe p ((3 * r + padicValNat p t : ℕ) : ℤ)
      ((i : ℚ) * (OMA.S_oeis_a184423.A i (n * p ^ r) - OMA.S_oeis_a184423.A i (n * p ^ (r - 1)))) := by
    rw [mul_sub, h1, h2, ← map_sub]
    exact A184423Proof.vpGe_U_pow_diff hp5 ht hn hr
  have hdiv := A184423Proof.vpGe_div_nat (by omega : i ≠ 0) hdiff
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))] at hdiv
  have hvt : padicValNat p i ≤ padicValNat p t := by
    dsimp only [t]
    rw [padicValNat.mul (by omega) (by omega)]
    omega
  refine A184423Proof.vpGe_mono ?_ hdiv
  omega

