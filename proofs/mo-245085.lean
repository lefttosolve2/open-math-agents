import OMAStatements.S_mo_245085

/-!
# Proof that `polyF n b` is never a square in `k[X]` (MO 245085)

We factor `f(t^2) = (1 - t) P(t) * (1 + t) P(-t)` where
`P(t) = 1 - b t^{2n-1} + b t^{2n} - t^{4n-1}`.
For `char k = 2`, `coeff (polyF n b) 1 = -1 ≠ 0` while every square has zero linear term.
For `char k ≠ 2`, `(1 - t) P(t)` and `(1 + t) P(-t)` are coprime in `k[t]`, so
`P(t) = (1 - t) s(t)^2` with `deg s = 2n - 1`. Differentiating gives `s ∣ Q` where
`P'(t) = t^{2n-2} Q(t)` has `deg Q ≤ 2n`, so `Q = w * s` with `deg w ≤ 1`.
Comparing coefficients of `t^3, t^2, t^1` in `w^2 * P = (1 - t) * Q^2` yields `b = 0`.
-/

namespace OMA.P_mo_245085

open OMA.S_mo_245085 Polynomial

section Helpers

variable {k : Type*} [Field k]

private noncomputable def polyP (n : ℕ) (b : k) : Polynomial k :=
  1 - C b * X ^ (2 * n - 1) + C b * X ^ (2 * n) - X ^ (4 * n - 1)

private noncomputable def polyPm (n : ℕ) (b : k) : Polynomial k :=
  1 + C b * X ^ (2 * n - 1) + C b * X ^ (2 * n) + X ^ (4 * n - 1)

private noncomputable def polyQ (n : ℕ) (b : k) : Polynomial k :=
  C (-(b * ((2 * n - 1 : ℕ) : k))) + C (((2 * n : ℕ) : k) * b) * X -
    C (((4 * n - 1 : ℕ) : k)) * X ^ (2 * n)

private lemma polyF_comp_sq (n : ℕ) (hn : 2 < n) (b : k) :
    (polyF n b).comp (X ^ 2) = (1 - X) * polyP n b * ((1 + X) * polyPm n b) := by
  unfold polyF polyP polyPm
  simp only [sub_comp, add_comp, mul_comp, C_comp, pow_comp, X_comp, one_comp]
  have h1 : 2 * (2 * n - 1) = 4 * n - 2 := by omega
  have h2 : 2 * (3 * n - 1) = 6 * n - 2 := by omega
  have h3 : 2 * (4 * n - 1) = 8 * n - 2 := by omega
  have h4 : 2 * n = (2 * n - 1) + 1 := by omega
  have h5 : 4 * n - 1 = (2 * n - 1) + 2 * n := by omega
  have h6 : 4 * n - 2 = (2 * n - 1) + (2 * n - 1) := by omega
  have h7 : 6 * n - 2 = (2 * n - 1) + (4 * n - 1) := by omega
  have h8 : 8 * n - 2 = (4 * n - 1) + (4 * n - 1) := by omega
  have h9 : 2 * (n + 1) = 2 * n + 2 := by omega
  have h10 : 2 * (2 * n) = 4 * n := by omega
  have h11 : 2 * (2 * n + 1) = 4 * n + 2 := by omega
  have h12 : 2 * (3 * n) = 6 * n := by omega
  have h13 : 2 * (4 * n) = 8 * n := by omega
  have h14 : 4 * n = 2 * n + 2 * n := by omega
  have h15 : 6 * n = 2 * n + (4 * n - 1) + 1 := by omega
  have h16 : 8 * n = (4 * n - 1) + (4 * n - 1) + 2 := by omega
  have h17 : 4 * n + 2 = 2 * n + 2 * n + 2 := by omega
  have h18 : 2 * n + 2 = (2 * n - 1) + 3 := by omega
  -- Express everything in terms of t = X and u = X ^ (2 * n - 1)
  set t : Polynomial k := X
  set u : Polynomial k := t ^ (2 * n - 1)
  have ht2n : t ^ (2 * n) = u * t := by rw [h4, pow_succ]
  have ht4n1 : t ^ (4 * n - 1) = u * u * t := by
    calc t ^ (4 * n - 1) = t ^ ((2 * n - 1) + (2 * n - 1) + 1) := by congr 1; omega
      _ = u * u * t := by rw [pow_succ, pow_add]
  have hp1 : (t ^ 2) ^ n = u * t := by rw [← pow_mul, ht2n]
  have hp2 : (t ^ 2) ^ (n + 1) = u * t ^ 3 := by
    rw [← pow_mul, h9, h18, pow_add]
  have hp3 : (t ^ 2) ^ (2 * n - 1) = u * u := by
    rw [← pow_mul, h1, h6, pow_add]
  have hp4 : (t ^ 2) ^ (2 * n) = u * u * t ^ 2 := by
    rw [← pow_mul, h10, h14, pow_add, ht2n]; ring
  have hp5 : (t ^ 2) ^ (2 * n + 1) = u * u * t ^ 4 := by
    rw [← pow_mul, h11, h17, pow_add, pow_add, ht2n]; ring
  have hp6 : (t ^ 2) ^ (3 * n - 1) = u * u * u * t := by
    rw [← pow_mul, h2, h7, pow_add, ht4n1]; ring
  have hp7 : (t ^ 2) ^ (3 * n) = u * u * u * t ^ 3 := by
    rw [← pow_mul, h12, h15, pow_succ, pow_add, ht2n, ht4n1]; ring
  have hp8 : (t ^ 2) ^ (4 * n - 1) = u * u * u * u * t ^ 2 := by
    rw [← pow_mul, h3, h8, pow_add, ht4n1]; ring
  have hp9 : (t ^ 2) ^ (4 * n) = u * u * u * u * t ^ 4 := by
    rw [← pow_mul, h13, h16, pow_add, pow_add, ht4n1]; ring
  rw [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, ht2n, ht4n1]
  simp only [map_mul, map_ofNat, map_pow]
  ring

private lemma isCoprime_factors (n : ℕ) (hn : 2 < n) (b : k)
    (h2ne : (2 : k) ≠ 0) (hb1 : b ≠ 1) (hbm1 : b ≠ -1) :
    IsCoprime ((1 - X) * polyP n b) ((1 + X) * polyPm n b) := by
  have h1 : IsCoprime (1 - X : Polynomial k) (1 + X) := by
    refine ⟨C (2 : k)⁻¹, C (2 : k)⁻¹, ?_⟩
    have : C (2 : k)⁻¹ * (1 - X) + C (2 : k)⁻¹ * (1 + X) = C ((2 : k)⁻¹ * 2) := by
      rw [map_mul, map_ofNat]; ring
    rw [this, inv_mul_cancel₀ h2ne, map_one]
  have hP_neg1 : (polyP n b).eval (-1) = 2 * (1 + b) := by
    unfold polyP
    have hodd1 : Odd (2 * n - 1) := by
      refine ⟨n - 1, by omega⟩
    have hodd2 : Odd (4 * n - 1) := by
      refine ⟨2 * n - 1, by omega⟩
    have heven : Even (2 * n) := ⟨n, by omega⟩
    simp [eval_sub, eval_add, eval_mul, eval_pow, hodd1.neg_one_pow, hodd2.neg_one_pow,
      heven.neg_one_pow]
    ring
  have hPm_1 : (polyPm n b).eval 1 = 2 * (1 + b) := by
    unfold polyPm
    simp
    ring
  have h2b_ne : (2 * (1 + b) : k) ≠ 0 := by
    refine mul_ne_zero h2ne ?_
    intro h
    exact hbm1 (by linear_combination h)
  have h2 : IsCoprime (1 - X : Polynomial k) (polyPm n b) := by
    have hdiv : (X - C (1 : k)) ∣ (polyPm n b - C ((polyPm n b).eval 1)) :=
      dvd_iff_isRoot.mpr (by simp)
    rcases hdiv with ⟨q, hq⟩
    have hq' : polyPm n b = C (2 * (1 + b)) + (X - 1) * q := by
      rw [hPm_1, map_one] at hq
      linear_combination hq
    refine ⟨C (2 * (1 + b))⁻¹ * q, C (2 * (1 + b))⁻¹, ?_⟩
    rw [hq']
    have : C (2 * (1 + b))⁻¹ * q * (1 - X) + C (2 * (1 + b))⁻¹ * (C (2 * (1 + b)) + (X - 1) * q) =
        C (2 * (1 + b))⁻¹ * C (2 * (1 + b)) := by ring
    rw [this, ← map_mul, inv_mul_cancel₀ h2b_ne, map_one]
  have h3 : IsCoprime (polyP n b) (1 + X : Polynomial k) := by
    have hdiv : (X - C (-1 : k)) ∣ (polyP n b - C ((polyP n b).eval (-1))) :=
      dvd_iff_isRoot.mpr (by simp)
    rcases hdiv with ⟨q, hq⟩
    have hq' : polyP n b = C (2 * (1 + b)) + (X + 1) * q := by
      rw [hP_neg1, map_neg, map_one, sub_neg_eq_add] at hq
      linear_combination hq
    refine ⟨C (2 * (1 + b))⁻¹, -C (2 * (1 + b))⁻¹ * q, ?_⟩
    rw [hq']
    have : C (2 * (1 + b))⁻¹ * (C (2 * (1 + b)) + (X + 1) * q) +
        -C (2 * (1 + b))⁻¹ * q * (1 + X) = C (2 * (1 + b))⁻¹ * C (2 * (1 + b)) := by ring
    rw [this, ← map_mul, inv_mul_cancel₀ h2b_ne, map_one]
  have h4 : IsCoprime (polyP n b) (polyPm n b) := by
    let A : Polynomial k := 1 + C b * X ^ (2 * n)
    let B : Polynomial k := C b + X ^ (2 * n)
    have hsum : polyP n b + polyPm n b = C 2 * A := by
      unfold polyP polyPm A; simp only [map_ofNat]; ring
    have hdiff : polyPm n b - polyP n b = C 2 * (X ^ (2 * n - 1) * B) := by
      unfold polyP polyPm B
      have h4n : X ^ (4 * n - 1) = (X : Polynomial k) ^ (2 * n - 1) * X ^ (2 * n) := by
        rw [← pow_add]; congr 1; omega
      rw [h4n]; simp only [map_ofNat]; ring
    have hcopA_X : IsCoprime A (X ^ (2 * n - 1) : Polynomial k) := by
      refine ⟨1, -C b * X, ?_⟩
      unfold A
      have h2n : (X : Polynomial k) ^ (2 * n) = X * X ^ (2 * n - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [h2n]; ring
    have hb2_ne : (b ^ 2 - 1 : k) ≠ 0 := by
      have : b ^ 2 - 1 = (b - 1) * (b + 1) := by ring
      rw [this]
      refine mul_ne_zero (sub_ne_zero.mpr hb1) ?_
      intro h; exact hbm1 (by linear_combination h)
    have hcopA_B : IsCoprime A B := by
      refine ⟨-C (b ^ 2 - 1)⁻¹, C (b ^ 2 - 1)⁻¹ * C b, ?_⟩
      unfold A B
      have : -C (b ^ 2 - 1)⁻¹ * (1 + C b * X ^ (2 * n)) +
          C (b ^ 2 - 1)⁻¹ * C b * (C b + X ^ (2 * n)) =
          C ((b ^ 2 - 1)⁻¹ * (b ^ 2 - 1)) := by
        simp only [map_mul, map_sub, map_pow, map_one]; ring
      rw [this, inv_mul_cancel₀ hb2_ne, map_one]
    have hcop_prod : IsCoprime A (X ^ (2 * n - 1) * B) := hcopA_X.mul_right hcopA_B
    rcases hcop_prod with ⟨u, v, huv⟩
    refine ⟨C (2 : k)⁻¹ * (u - v), C (2 : k)⁻¹ * (u + v), ?_⟩
    have halg : C (2 : k)⁻¹ * (u - v) * polyP n b + C (2 : k)⁻¹ * (u + v) * polyPm n b =
        C (2 : k)⁻¹ * (u * (polyP n b + polyPm n b) + v * (polyPm n b - polyP n b)) := by ring
    rw [halg, hsum, hdiff]
    have halg2 : C (2 : k)⁻¹ * (u * (C 2 * A) + v * (C 2 * (X ^ (2 * n - 1) * B))) =
        C ((2 : k)⁻¹ * 2) * (u * A + v * (X ^ (2 * n - 1) * B)) := by
      simp only [map_mul, map_ofNat]; ring
    rw [halg2, inv_mul_cancel₀ h2ne, map_one, one_mul, huv]
  exact (h1.mul_right h2).mul_left (h3.mul_right h4)

private lemma natDegree_polyP (n : ℕ) (hn : 2 < n) (b : k) :
    (polyP n b).natDegree = 4 * n - 1 := by
  unfold polyP
  have hlt1 : (1 - C b * X ^ (2 * n - 1) + C b * X ^ (2 * n) : Polynomial k).natDegree < 4 * n - 1 := by
    have ha : (1 : Polynomial k).natDegree < 4 * n - 1 := by simp; omega
    have hb : (C b * X ^ (2 * n - 1) : Polynomial k).natDegree < 4 * n - 1 :=
      lt_of_le_of_lt (natDegree_C_mul_X_pow_le b (2 * n - 1)) (by omega)
    have hc : (C b * X ^ (2 * n) : Polynomial k).natDegree < 4 * n - 1 :=
      lt_of_le_of_lt (natDegree_C_mul_X_pow_le b (2 * n)) (by omega)
    exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ha hb)) hc)
  have hdegX : (X ^ (4 * n - 1) : Polynomial k).natDegree = 4 * n - 1 := natDegree_X_pow _
  rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [hdegX]; exact hlt1), hdegX]

private lemma derivative_polyP (n : ℕ) (hn : 2 < n) (b : k) :
    Polynomial.derivative (polyP n b) = X ^ (2 * n - 2) * polyQ n b := by
  unfold polyP polyQ
  simp only [derivative_sub, derivative_add, derivative_one, derivative_mul, derivative_C,
    zero_mul, zero_add, derivative_pow, derivative_X, mul_one]
  have h1 : 2 * n - 1 - 1 = 2 * n - 2 := by omega
  have hpow : (X : Polynomial k) ^ (2 * n - 1) = X ^ (2 * n - 2) * X := by
    rw [← pow_succ]; congr 1; omega
  have h3 : 4 * n - 1 - 1 = (2 * n - 2) + 2 * n := by omega
  rw [h1, h3, pow_add, hpow]
  simp only [map_neg, map_mul, map_natCast]
  ring

private lemma isSquare_of_coprime_mul {a b c : Polynomial k}
    (hcop : IsCoprime a b) (hmul : a * b = c ^ 2) (ha0 : a.eval 0 = 1) :
    IsSquare a := by
  obtain ⟨r, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hmul
  -- hu : r ^ 2 * ↑u = a
  obtain ⟨α, hαu, hαeq⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hu_eq : (u : Polynomial k) = C α := hαeq.symm
  rw [hu_eq] at hu
  have hev : (r.eval 0) ^ 2 * α = 1 := by
    have := congr_arg (Polynomial.eval 0) hu
    simpa [ha0] using this
  have hr0_ne : r.eval 0 ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero, zero_mul] at hev
    exact zero_ne_one hev
  have hα_sq : α = (r.eval 0)⁻¹ ^ 2 := by
    field_simp at hev ⊢
    linear_combination hev
  refine ⟨C (r.eval 0)⁻¹ * r, ?_⟩
  rw [← hu, hα_sq]
  simp only [map_pow]
  ring

private lemma coeff_lt_eq_zero_of_X_pow (m d : ℕ) (h : d < m) (c : k) :
    (C c * (X : Polynomial k) ^ m).coeff d = 0 := by
  rw [coeff_C_mul_X_pow, if_neg (by omega)]

private lemma not_isSquare_polyF {n : ℕ} (hn : 2 < n) {b : k}
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbm1 : b ≠ -1) :
    ¬ IsSquare (polyF n b) := by
  rintro ⟨q, hq⟩
  rw [← sq] at hq
  -- Case 1: char k = 2
  by_cases h2 : (2 : k) = 0
  · have hq1 : (q ^ 2).coeff 1 = 0 := by
      rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton]
      have : q.coeff 0 * q.coeff 1 + q.coeff 1 * q.coeff 0 = 2 * (q.coeff 0 * q.coeff 1) := by ring
      rw [this, h2, zero_mul]
    have hf1 : (polyF n b).coeff 1 = -1 := by
      unfold polyF
      simp only [coeff_add, coeff_sub, coeff_one, coeff_X, coeff_C_mul_X_pow, coeff_X_pow]
      have hn0 : n ≠ 0 := by omega
      have h1 : (1 : ℕ) ≠ 0 := by omega
      have h2' : (1 : ℕ) ≠ n := by omega
      have h4 : (1 : ℕ) ≠ 2 * n - 1 := by omega
      have h5 : (1 : ℕ) ≠ 2 * n := by omega
      have h7 : (1 : ℕ) ≠ 3 * n - 1 := by omega
      have h8 : (1 : ℕ) ≠ 3 * n := by omega
      have h9 : (1 : ℕ) ≠ 4 * n - 1 := by omega
      have h10 : (1 : ℕ) ≠ 4 * n := by omega
      simp [hn0, h1, h2', h4, h5, h7, h8, h9, h10]
    rw [hq, hq1] at hf1
    exact zero_ne_one (by linear_combination -hf1)
  -- Case 2: (2 : k) ≠ 0
  have hcomp : (1 - X) * polyP n b * ((1 + X) * polyPm n b) = (q.comp (X ^ 2)) ^ 2 := by
    rw [← polyF_comp_sq n hn b, hq, pow_comp]
  have hcop := isCoprime_factors n hn b h2 hb1 hbm1
  have ha0 : ((1 - X) * polyP n b).eval 0 = 1 := by
    unfold polyP
    have h1 : 2 * n - 1 ≠ 0 := by omega
    have h2' : 2 * n ≠ 0 := by omega
    have h3 : 4 * n - 1 ≠ 0 := by omega
    simp [zero_pow h1, zero_pow h2', zero_pow h3]
  obtain ⟨r, hr⟩ := isSquare_of_coprime_mul hcop hcomp ha0
  rw [← sq] at hr
  -- 1 - X divides r^2, hence divides r
  have h1X_dvd_r2 : (1 - X : Polynomial k) ∣ r ^ 2 := ⟨polyP n b, hr.symm⟩
  have h1X_prime : Prime (1 - X : Polynomial k) := by
    have hprimeX : Prime (X - C (1 : k)) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_X_sub_C (1 : k))
    have heq : (1 - X : Polynomial k) = -(X - C (1 : k)) := by simp
    rw [heq]
    exact hprimeX.neg
  have h1X_dvd_r : (1 - X : Polynomial k) ∣ r := h1X_prime.dvd_of_dvd_pow h1X_dvd_r2
  rcases h1X_dvd_r with ⟨s, rfl⟩
  have hP_eq : polyP n b = (1 - X) * s ^ 2 := by
    have hne : (1 - X : Polynomial k) ≠ 0 := h1X_prime.ne_zero
    have hmul : (1 - X) * polyP n b = (1 - X) * ((1 - X) * s ^ 2) := by
      calc (1 - X) * polyP n b = ((1 - X) * s) ^ 2 := hr
        _ = (1 - X) * ((1 - X) * s ^ 2) := by ring
    exact mul_left_cancel₀ hne hmul
  -- Degree of s is 2 * n - 1
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, zero_pow two_ne_zero, mul_zero] at hP_eq
    have hdeg := natDegree_polyP n hn b
    rw [hP_eq, natDegree_zero] at hdeg
    omega
  have h1X_deg : (1 - X : Polynomial k).natDegree = 1 := by
    have : (1 - X : Polynomial k) = -(X - C 1) := by simp
    rw [this, natDegree_neg, natDegree_X_sub_C]
  have hs_deg : s.natDegree = 2 * n - 1 := by
    have hdegP := natDegree_polyP n hn b
    rw [hP_eq, natDegree_mul h1X_prime.ne_zero (pow_ne_zero 2 hs_ne), h1X_deg,
      natDegree_pow] at hdegP
    omega
  -- Differentiate: s ∣ P' = X^(2n-2) * Q
  have hs_dvd_P' : s ∣ Polynomial.derivative (polyP n b) := by
    rw [hP_eq, derivative_mul, derivative_sub, derivative_one, derivative_X,
      derivative_pow]
    refine ⟨-s + (1 - X) * (2 * Polynomial.derivative s), ?_⟩
    simp only [Nat.cast_ofNat, map_ofNat]
    ring
  rw [derivative_polyP n hn b] at hs_dvd_P'
  -- s(0) ≠ 0 so s is coprime to X^(2n-2)
  have hs0_ne : s.eval 0 ≠ 0 := by
    intro hs0
    have hP0 : (polyP n b).eval 0 = 1 := by
      unfold polyP
      have h1 : 2 * n - 1 ≠ 0 := by omega
      have h2' : 2 * n ≠ 0 := by omega
      have h3 : 4 * n - 1 ≠ 0 := by omega
      simp [zero_pow h1, zero_pow h2', zero_pow h3]
    rw [hP_eq, eval_mul, eval_pow, hs0] at hP0
    simp at hP0
  have hcop_s_X : IsCoprime s (X : Polynomial k) := by
    set s0 : k := s.eval 0 with hs0_def
    have hdiv : X ∣ (s - C s0) := by
      simpa [hs0_def] using dvd_iff_isRoot.mpr (show (s - C (s.eval 0)).IsRoot 0 by simp)
    rcases hdiv with ⟨t, ht⟩
    have hs_eq : s = C s0 + X * t := by linear_combination ht
    refine ⟨C s0⁻¹, -C s0⁻¹ * t, ?_⟩
    rw [hs_eq]
    have : C s0⁻¹ * (C s0 + X * t) + -C s0⁻¹ * t * X = C (s0⁻¹ * s0) := by
      rw [map_mul]; ring
    rw [this, inv_mul_cancel₀ hs0_ne, map_one]
  have hs_dvd_Q : s ∣ polyQ n b := (IsCoprime.pow_right hcop_s_X).dvd_of_dvd_mul_left hs_dvd_P'
  rcases hs_dvd_Q with ⟨w, hw⟩
  -- natDegree w ≤ 1
  have hQ_deg : (polyQ n b).natDegree ≤ 2 * n := by
    unfold polyQ
    have h1 : (C (-(b * ((2 * n - 1 : ℕ) : k))) : Polynomial k).natDegree ≤ 2 * n := by
      rw [natDegree_C]; omega
    have h2' : (C (((2 * n : ℕ) : k) * b) * X : Polynomial k).natDegree ≤ 2 * n := by
      calc (C (((2 * n : ℕ) : k) * b) * X : Polynomial k).natDegree
          ≤ (C (((2 * n : ℕ) : k) * b) : Polynomial k).natDegree + X.natDegree := natDegree_mul_le
        _ ≤ 0 + 1 := by rw [natDegree_C, natDegree_X]
        _ ≤ 2 * n := by omega
    have h3 : (C (((4 * n - 1 : ℕ) : k)) * X ^ (2 * n) : Polynomial k).natDegree ≤ 2 * n :=
      natDegree_C_mul_X_pow_le _ _
    exact le_trans (natDegree_sub_le _ _) (max_le (le_trans (natDegree_add_le _ _) (max_le h1 h2')) h3)
  have hw_deg : w.natDegree ≤ 1 := by
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hmul_deg : (s * w).natDegree = s.natDegree + w.natDegree := natDegree_mul hs_ne hw0
      rw [← hw, hs_deg] at hmul_deg
      omega
  -- Write w = C d + C c * X
  let d : k := w.coeff 0
  let c : k := w.coeff 1
  have hw_eq : w = C d + C c * X := by
    ext m
    rcases m with _ | m
    · simp [d]
    · rcases m with _ | m
      · simp [c]
      · have hgt : w.natDegree < m + 2 := by omega
        rw [coeff_eq_zero_of_natDegree_lt hgt]
        simp [coeff_C, coeff_C_mul_X]
  -- Core polynomial identity: w^2 * P = (1 - X) * Q^2
  have hkey : (C d + C c * X) ^ 2 * polyP n b = (1 - X) * (polyQ n b) ^ 2 := by
    rw [← hw_eq, hw, hP_eq]
    ring
  -- Helper: coefficients of P and Q at degrees 0..3
  have hP0 : (polyP n b).coeff 0 = 1 := by
    unfold polyP
    have h1 : (0 : ℕ) ≠ 2 * n - 1 := by omega
    have h2' : (0 : ℕ) ≠ 2 * n := by omega
    have h3 : (0 : ℕ) ≠ 4 * n - 1 := by omega
    simp [coeff_C_mul_X_pow, coeff_X_pow, h1, h2', h3]
  have hP_lt : ∀ m, 1 ≤ m → m ≤ 3 → (polyP n b).coeff m = 0 := by
    intro m hm1 hm3
    unfold polyP
    have h0 : m ≠ 0 := by omega
    have h1 : m ≠ 2 * n - 1 := by omega
    have h2' : m ≠ 2 * n := by omega
    have h3 : m ≠ 4 * n - 1 := by omega
    simp [coeff_C_mul_X_pow, coeff_X_pow, coeff_one, h0, h1, h2', h3]
  let u0 : k := -(b * ((2 * n - 1 : ℕ) : k))
  let v0 : k := ((2 * n : ℕ) : k) * b
  have hQ0 : (polyQ n b).coeff 0 = u0 := by
    unfold polyQ u0
    have h3 : (0 : ℕ) ≠ 2 * n := by omega
    simp [coeff_C_mul_X_pow, h3]
  have hQ1 : (polyQ n b).coeff 1 = v0 := by
    unfold polyQ v0
    have h3 : (1 : ℕ) ≠ 2 * n := by omega
    simp [coeff_C_mul_X_pow, h3]
  have hQ2 : (polyQ n b).coeff 2 = 0 := by
    unfold polyQ
    have h3 : (2 : ℕ) ≠ 2 * n := by omega
    simp [coeff_C_mul_X_pow, h3]
  have hQ3 : (polyQ n b).coeff 3 = 0 := by
    unfold polyQ
    have h3 : (3 : ℕ) ≠ 2 * n := by omega
    simp [coeff_C_mul_X_pow, h3]
  -- Extract coeff 3 of hkey: 0 = -v0^2
  have hcoeff3 : ((C d + C c * X) ^ 2 * polyP n b).coeff 3 = ((1 - X) * (polyQ n b) ^ 2).coeff 3 :=
    congr_arg (fun p => p.coeff 3) hkey
  have hLHS3 : ((C d + C c * X) ^ 2 * polyP n b).coeff 3 = 0 := by
    have hexp : (C d + C c * X) ^ 2 = C (d ^ 2) + C (2 * c * d) * X + C (c ^ 2) * X ^ 2 := by
      simp only [map_pow, map_mul, map_ofNat]; ring
    rw [hexp, add_mul, add_mul, coeff_add, coeff_add, coeff_C_mul]
    have ht2 : (C (2 * c * d) * X * polyP n b).coeff 3 = 0 := by
      rw [mul_assoc, coeff_C_mul, coeff_X_mul, hP_lt 2 (by omega) (by omega), mul_zero]
    have ht3 : (C (c ^ 2) * X ^ 2 * polyP n b).coeff 3 = 0 := by
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega),
        show 3 - 2 = 1 by rfl, hP_lt 1 (by omega) (by omega), mul_zero]
    rw [ht2, ht3, hP_lt 3 (by omega) (by omega), mul_zero, add_zero, add_zero]
  have hQsq2 : ((polyQ n b) ^ 2).coeff 2 = v0 ^ 2 := by
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [hQ0, hQ1, hQ2, sq]
  have hQsq3 : ((polyQ n b) ^ 2).coeff 3 = 0 := by
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [hQ0, hQ1, hQ2, hQ3]
  have hRHS3 : ((1 - X) * (polyQ n b) ^ 2).coeff 3 = -v0 ^ 2 := by
    rw [sub_mul, one_mul, coeff_sub, coeff_X_mul, hQsq3, hQsq2]
    ring
  rw [hLHS3, hRHS3] at hcoeff3
  have hv0_zero : v0 = 0 := sq_eq_zero_iff.mp (by linear_combination hcoeff3)
  -- So 2n = 0 in k, hence u0 = b
  have h2n0 : ((2 * n : ℕ) : k) = 0 := (mul_eq_zero.mp hv0_zero).resolve_right hb0
  have hu0_eq : u0 = b := by
    unfold u0
    have hcast : ((2 * n - 1 : ℕ) : k) = ((2 * n : ℕ) : k) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast, h2n0]
    ring
  -- Extract coeff 2 of hkey: c^2 = 0
  have hcoeff2 : ((C d + C c * X) ^ 2 * polyP n b).coeff 2 = ((1 - X) * (polyQ n b) ^ 2).coeff 2 :=
    congr_arg (fun p => p.coeff 2) hkey
  have hLHS2 : ((C d + C c * X) ^ 2 * polyP n b).coeff 2 = c ^ 2 := by
    have hexp : (C d + C c * X) ^ 2 = C (d ^ 2) + C (2 * c * d) * X + C (c ^ 2) * X ^ 2 := by
      simp only [map_pow, map_mul, map_ofNat]; ring
    rw [hexp, add_mul, add_mul, coeff_add, coeff_add, coeff_C_mul]
    have ht2 : (C (2 * c * d) * X * polyP n b).coeff 2 = 0 := by
      rw [mul_assoc, coeff_C_mul, coeff_X_mul, hP_lt 1 (by omega) (by omega), mul_zero]
    have ht3 : (C (c ^ 2) * X ^ 2 * polyP n b).coeff 2 = c ^ 2 := by
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega),
        show 2 - 2 = 0 by rfl, hP0, mul_one]
    rw [ht2, ht3, hP_lt 2 (by omega) (by omega), mul_zero, zero_add, zero_add]
  have hQsq1 : ((polyQ n b) ^ 2).coeff 1 = 0 := by
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
    simp [hQ0, hQ1, hv0_zero]
  have hRHS2 : ((1 - X) * (polyQ n b) ^ 2).coeff 2 = 0 := by
    rw [sub_mul, one_mul, coeff_sub, coeff_X_mul, hQsq2, hQsq1, hv0_zero]
    ring
  rw [hLHS2, hRHS2] at hcoeff2
  have hc0 : c = 0 := sq_eq_zero_iff.mp hcoeff2
  -- Extract coeff 1 of hkey: 2 * c * d = -u0^2, so b^2 = 0, contradicting hb0!
  have hcoeff1 : ((C d + C c * X) ^ 2 * polyP n b).coeff 1 = ((1 - X) * (polyQ n b) ^ 2).coeff 1 :=
    congr_arg (fun p => p.coeff 1) hkey
  have hLHS1 : ((C d + C c * X) ^ 2 * polyP n b).coeff 1 = 2 * c * d := by
    have hexp : (C d + C c * X) ^ 2 = C (d ^ 2) + C (2 * c * d) * X + C (c ^ 2) * X ^ 2 := by
      simp only [map_pow, map_mul, map_ofNat]; ring
    rw [hexp, add_mul, add_mul, coeff_add, coeff_add, coeff_C_mul]
    have ht2 : (C (2 * c * d) * X * polyP n b).coeff 1 = 2 * c * d := by
      rw [mul_assoc, coeff_C_mul, coeff_X_mul, hP0, mul_one]
    have ht3 : (C (c ^ 2) * X ^ 2 * polyP n b).coeff 1 = 0 := by
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_neg (by omega), mul_zero]
    rw [ht2, ht3, hP_lt 1 (by omega) (by omega), mul_zero, zero_add, add_zero]
  have hQsq0 : ((polyQ n b) ^ 2).coeff 0 = u0 ^ 2 := by
    rw [sq, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hQ0, sq]
  have hRHS1 : ((1 - X) * (polyQ n b) ^ 2).coeff 1 = -u0 ^ 2 := by
    rw [sub_mul, one_mul, coeff_sub, coeff_X_mul, hQsq1, hQsq0]
    ring
  rw [hLHS1, hRHS1, hc0, hu0_eq] at hcoeff1
  have hb2 : b ^ 2 = 0 := by linear_combination hcoeff1
  exact hb0 (sq_eq_zero_iff.mp hb2)

end Helpers

theorem proof_main : ∀ (p : ℕ), 0 < p → ∀ (k : Type) [Field k] [CharP k p] (n : ℕ), 2 < n →
    ∀ b : k, b ≠ 0 → b ≠ 1 → b ≠ -1 → ¬ IsSquare (polyF n b) := by
  intro p _ k _ _ n hn b hb0 hb1 hbm1
  exact not_isSquare_polyF hn hb0 hb1 hbm1

end OMA.P_mo_245085

theorem OMA.solution : type_of% @OMA.S_mo_245085.main := OMA.P_mo_245085.proof_main
