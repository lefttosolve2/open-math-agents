import OMAStatements.S_mo_450857

-- Problem: Something (which might be called multi-continued fraction) for the A112487
-- Upstream: formal-conjectures statements/mo-450857.lean:0 (declaration OMA.S_mo_450857.main)
-- Credit: @longlongsakana
--
-- Proof sketch. Put H(j) = 1/G(j), so H(j) = 1 + t u / (1 - u) with u = (j+1) x H(j+1) and t = 2.
-- Keeping t as a variable, the series Phi_j defined by the Riccati type recurrence
--   Phi - 1 = j x Phi^2 + ((j+1) t - j) x Phi + L Phi,   L = 2 t x^2 d/dx + t (1 - t) x d/dt,
-- satisfy Phi_j (1 - u) = 1 + (t - 1) u: the defect V obeys L V = V W with W = 1 + O(x), which
-- forces V = 0. For j = 0 the recurrence is the one of the second order Eulerian polynomials.

open PowerSeries

namespace OMA.P450857

abbrev R := Polynomial ℚ

/-- The variable `t`. -/
noncomputable def t : R := Polynomial.X

/-- The operator `2 t x^2 d/dx + t (1 - t) x d/dt` on power series in `x` over `ℚ[t]`. -/
noncomputable def L (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => match n with
    | 0 => 0
    | m + 1 => 2 * t * (m : R) * coeff m f + t * (1 - t) * Polynomial.derivative (coeff m f)

theorem coeff_L_zero (f : PowerSeries R) : coeff 0 (L f) = 0 := by
  rw [L, coeff_mk]

theorem constantCoeff_L (f : PowerSeries R) : constantCoeff (L f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_L_zero]

theorem coeff_L_succ (f : PowerSeries R) (m : ℕ) :
    coeff (m + 1) (L f) =
      2 * t * (m : R) * coeff m f + t * (1 - t) * Polynomial.derivative (coeff m f) := by
  simp [L]

theorem L_add (f g : PowerSeries R) : L (f + g) = L f + L g := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [constantCoeff_L]
  | succ m => simp only [coeff_L_succ, map_add]; ring

theorem L_sub (f g : PowerSeries R) : L (f - g) = L f - L g := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [constantCoeff_L]
  | succ m => simp only [coeff_L_succ, map_sub]; ring

theorem L_mul (f g : PowerSeries R) : L (f * g) = L f * g + f * L g := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [constantCoeff_L]
  | succ m =>
    rw [map_add, coeff_mul (m + 1) (L f) g, coeff_mul (m + 1) f (L g),
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
    simp only [coeff_L_zero, coeff_L_succ, zero_mul, mul_zero, zero_add]
    rw [coeff_mul, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h : (m : R) = (p.1 : R) + (p.2 : R) := by
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp]; push_cast; ring
    rw [Polynomial.derivative_mul, h]
    ring

theorem L_C (r : R) : L (C r) = X * C (t * (1 - t) * Polynomial.derivative r) := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [constantCoeff_L]
  | succ m =>
    rw [coeff_L_succ, coeff_succ_X_mul, coeff_C, coeff_C]
    by_cases hm : m = 0
    · simp [hm]
    · simp [hm]

theorem L_one : L (1 : PowerSeries R) = 0 := by
  have h := L_C 1
  simpa using h

theorem L_X : L (X : PowerSeries R) = X * (X * C (2 * t)) := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [constantCoeff_L]
  | succ m =>
    rw [coeff_L_succ, coeff_succ_X_mul, coeff_X]
    cases m with
    | zero => simp
    | succ k =>
      rw [coeff_succ_X_mul, coeff_C]
      by_cases hk : k = 0
      · simp [hk]
      · simp [hk]

/-- Coefficients of the level `j` series. -/
noncomputable def e (j : ℕ) : ℕ → R
  | 0 => 1
  | n + 1 =>
      (j : R) * (∑ i : Fin (n + 1), e j i.1 * e j (n - i.1)) +
        (((j : R) + 1) * t - (j : R) + 2 * t * (n : R)) * e j n +
        t * (1 - t) * Polynomial.derivative (e j n)
  termination_by n => n
  decreasing_by all_goals omega

/-- The level `j` series. -/
noncomputable def Φ (j : ℕ) : PowerSeries R := PowerSeries.mk (e j)

theorem e_succ (j n : ℕ) : e j (n + 1) =
    (j : R) * (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, e j p.1 * e j p.2) +
      (((j : R) + 1) * t - (j : R) + 2 * t * (n : R)) * e j n +
      t * (1 - t) * Polynomial.derivative (e j n) := by
  rw [e, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => e j i * e j k) n,
    Fin.sum_univ_eq_sum_range (fun i => e j i * e j (n - i)) (n + 1)]

theorem ricc (j : ℕ) : Φ j - 1 =
    X * (C (j : R) * (Φ j * Φ j)) + X * (C (((j : R) + 1) * t - (j : R)) * Φ j) + L (Φ j) := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero =>
    rw [map_sub, map_add, map_add, coeff_zero_X_mul, coeff_zero_X_mul, coeff_L_zero]
    simp [Φ, e]
  | succ m =>
    rw [map_sub, map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, coeff_C_mul, coeff_C_mul,
      coeff_mul, coeff_L_succ]
    simp only [Φ, coeff_mk]
    rw [e_succ]
    simp
    ring

theorem key (j : ℕ) :
    L (Φ j * (1 - (C (j : R) + 1) * X * Φ (j + 1)) -
        (1 + (C t - 1) * ((C (j : R) + 1) * X * Φ (j + 1)))) =
      (Φ j * (1 - (C (j : R) + 1) * X * Φ (j + 1)) -
        (1 + (C t - 1) * ((C (j : R) + 1) * X * Φ (j + 1)))) *
        (1 - (C (j : R) + 1) * X * Φ (j + 1) - C (j : R) * X * (Φ j + C t - 1) + (1 - C t) * X) := by
  have h1 := ricc j
  have h2 := ricc (j + 1)
  have hc : C (((j + 1 : ℕ) : R)) = C (j : R) + 1 := by simp
  have hq1 : C (((j : R) + 1) * t - (j : R)) = (C (j : R) + 1) * C t - C (j : R) := by simp
  have hq2 : C ((((j + 1 : ℕ) : R) + 1) * t - ((j + 1 : ℕ) : R)) =
      (C (j : R) + 2) * C t - (C (j : R) + 1) := by
    push_cast
    simp only [map_sub, map_mul, map_add, map_one]
    ring
  rw [hq1] at h1
  rw [hq2, hc] at h2
  have hLj : L (C (j : R)) = 0 := by rw [L_C]; simp
  have hLt : L (C t) = X * (C t * (1 - C t)) := by rw [L_C]; simp [t]
  have h2t : (C (2 * t) : PowerSeries R) = 2 * C t := by rw [map_mul, map_ofNat]
  simp only [L_sub, L_add, L_mul, L_one, L_X, hLj, hLt, h2t]
  linear_combination (-(1 - (C (j : R) + 1) * X * Φ (j + 1))) * h1 +
    ((Φ j + C t - 1) * (C (j : R) + 1) * X) * h2

theorem eq_zero_of_L (V W : PowerSeries R) (hW : constantCoeff W = 1) (h : L V = V * W) :
    V = 0 := by
  have hall : ∀ n, coeff n V = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h1 := congrArg (coeff n) h
      rw [coeff_mul] at h1
      have h2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 V * coeff p.2 W = coeff n V := by
        rw [Finset.sum_eq_single (n, 0)]
        · simp [hW]
        · intro p hp hne
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hlt : p.1 < n := by
            rcases Nat.lt_or_ge p.1 n with h | h
            · exact h
            · exact absurd (Prod.ext (by show p.1 = n; omega) (by show p.2 = 0; omega)) hne
          rw [ih p.1 hlt, zero_mul]
        · intro hn
          exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) hn
      rw [h2] at h1
      rw [← h1]
      cases n with
      | zero => exact coeff_L_zero V
      | succ m => rw [coeff_L_succ, ih m (Nat.lt_succ_self m)]; simp
  refine PowerSeries.ext fun n => ?_
  rw [hall n]; simp

theorem mob (j : ℕ) :
    Φ j * (1 - (C (j : R) + 1) * X * Φ (j + 1)) =
      1 + (C t - 1) * ((C (j : R) + 1) * X * Φ (j + 1)) := by
  have h := eq_zero_of_L _ _ ?_ (key j)
  · exact sub_eq_zero.mp h
  · simp

open OMA.S_mo_450857

theorem E2_eq_zero (n k : ℕ) (h : n < k) : E2 n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simp [E2]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [E2, ih (k + 1) (by omega), ih k (by omega)]

theorem e0_coeff (n k : ℕ) : (e 0 n).coeff k = (E2 n k : ℚ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [e, E2]
    | succ k => simp [e, E2, Polynomial.coeff_one]
  | succ n ih =>
    have hrec : e 0 (n + 1) = Polynomial.X * (Polynomial.C (1 + 2 * (n : ℚ)) * e 0 n +
        Polynomial.derivative (e 0 n) - Polynomial.X * Polynomial.derivative (e 0 n)) := by
      rw [e_succ]
      simp only [t, Nat.cast_zero, zero_mul, zero_add, sub_zero, map_add, map_one, map_mul,
        map_natCast, Polynomial.C_ofNat]
      ring
    rw [hrec]
    cases k with
    | zero => simp [E2]
    | succ k =>
      have h3 : (Polynomial.X * Polynomial.derivative (e 0 n)).coeff k = (k : ℚ) * (E2 n k : ℚ) := by
        cases k with
        | zero => simp
        | succ k => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, ih]; push_cast; ring
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_derivative, ih, ih, h3]
      simp only [E2]
      push_cast
      ring

theorem eval_e0 (n : ℕ) : Polynomial.eval 2 (e 0 n) = (a n : ℚ) := by
  have hdeg : (e 0 n).natDegree < n + 1 := by
    rw [Nat.lt_succ_iff, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [e0_coeff, E2_eq_zero n N hN]; simp
  rw [Polynomial.eval_eq_sum_range' hdeg, a]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [e0_coeff]

/-- The level `j` series at `t = 2`. -/
noncomputable def Ψ (j : ℕ) : PowerSeries ℚ := PowerSeries.map (Polynomial.evalRingHom 2) (Φ j)

theorem mobQ (j : ℕ) :
    Ψ j * (1 - C ((j : ℚ) + 1) * X * Ψ (j + 1)) = 1 + C ((j : ℚ) + 1) * X * Ψ (j + 1) := by
  have h := congrArg (PowerSeries.map (Polynomial.evalRingHom 2)) (mob j)
  have ht : (Polynomial.evalRingHom (2 : ℚ)) t = 2 := by simp [t]
  have hj : (Polynomial.evalRingHom (2 : ℚ)) (j : R) = (j : ℚ) := by simp
  have hC2 : (C (2 : ℚ) : PowerSeries ℚ) = 2 := by rw [map_ofNat]
  simp only [map_mul, map_sub, map_add, map_one, PowerSeries.map_X, PowerSeries.map_C, ht, hj,
    hC2] at h
  simp only [Ψ, map_add, map_one]
  linear_combination h

theorem constG (m j : ℕ) : constantCoeff (G m j) = 1 := by
  induction m generalizing j with
  | zero => simp [G]
  | succ m ih => simp [G, PowerSeries.constantCoeff_inv]

theorem trunc (m j : ℕ) : (X : PowerSeries ℚ) ^ m ∣ G m j * Ψ j - 1 := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    have hg : constantCoeff (G m (j + 1)) ≠ 0 := by rw [constG]; exact one_ne_zero
    have hginv : (G m (j + 1))⁻¹ * G m (j + 1) = 1 := PowerSeries.inv_mul_cancel _ hg
    obtain ⟨q, hq⟩ := ih (j + 1)
    have hI : constantCoeff (1 + C ((j : ℚ) + 1) * X * (G m (j + 1))⁻¹) ≠ 0 := by simp
    have hinv := PowerSeries.inv_mul_cancel _ hI
    have hmob := mobQ j
    have hdiff : C ((j : ℚ) + 1) * X * Ψ (j + 1) - C ((j : ℚ) + 1) * X * (G m (j + 1))⁻¹ =
        X ^ (m + 1) * (C ((j : ℚ) + 1) * (G m (j + 1))⁻¹ * q) := by
      linear_combination (C ((j : ℚ) + 1) * X * (G m (j + 1))⁻¹) * hq -
        (C ((j : ℚ) + 1) * X * Ψ (j + 1)) * hginv
    have hG : G (m + 1) j = (1 - C ((j : ℚ) + 1) * X * (G m (j + 1))⁻¹) *
        (1 + C ((j : ℚ) + 1) * X * (G m (j + 1))⁻¹)⁻¹ := rfl
    rw [hG]
    refine ⟨(1 + C ((j : ℚ) + 1) * X * (G m (j + 1))⁻¹)⁻¹ *
      (C ((j : ℚ) + 1) * (G m (j + 1))⁻¹ * q) * (Ψ j + 1), ?_⟩
    linear_combination (1 + C ((j : ℚ) + 1) * X * (G m (j + 1))⁻¹)⁻¹ * hmob + hinv +
      ((1 + C ((j : ℚ) + 1) * X * (G m (j + 1))⁻¹)⁻¹ * (Ψ j + 1)) * hdiff

end OMA.P450857

open PowerSeries OMA.P450857 OMA.S_mo_450857 in
theorem OMA.solution : type_of% @OMA.S_mo_450857.main := by
  intro n m hnm
  have hg : constantCoeff (G m 0) ≠ 0 := by rw [constG]; exact one_ne_zero
  have hginv : (G m 0)⁻¹ * G m 0 = 1 := PowerSeries.inv_mul_cancel _ hg
  obtain ⟨q, hq⟩ := trunc m 0
  have h1 : (G m 0)⁻¹ = Ψ 0 - X ^ m * ((G m 0)⁻¹ * q) := by
    linear_combination (-(G m 0)⁻¹) * hq + Ψ 0 * hginv
  rw [h1, map_sub, PowerSeries.coeff_X_pow_mul', if_neg (not_le.mpr hnm), sub_zero, Ψ,
    PowerSeries.coeff_map, Φ, coeff_mk, Polynomial.coe_evalRingHom, eval_e0]
