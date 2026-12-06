import OMAStatements.S_mo_335398

/-!
# Proof of Weighted One-Row Schur Annihilator Identity (`mo-335398`)

We prove all five parts of `OMA.S_mo_335398.main`:
1. When `q = δ_{·,1}`, `W = 1`, `h = 1`, `wave q W h = PowerSeries.exp ℚ` via `coeff_subst`.
2-3. Counterexamples showing `hEuler h f ≠ X * (X * f)` by comparing low-degree coefficients.
4. `hvar ≠ 0` by injectivity of the fraction-field embedding of `(PowerSeries ℂ)`.
5. For general `q, w : ℕ → ℂ`, `diagonal w d ≠ 0` (`constantCoeff = 1`), the `k`-fold iterate
   `(raise W)^[k]` telescopes `W` ratios, and `derivative K (oneRow p) = oneRow p * derivative K (schurLog p)`
   gives `(d + 1) * coeff (d + 1) (oneRow p) = ∑ j ≤ d, p (j + 1) * coeff (d - j) (oneRow p)`,
   matching `coeff (d + 1)` of `hEuler hvar (wave p W hvar)` and `raisedSum p W hvar (wave p W hvar)`.
-/

namespace OMA.Proof_mo_335398

open Finset PowerSeries
open OMA.S_mo_335398

private theorem coeff_X_mul_zero {K : Type*} [CommSemiring K] (f : PowerSeries K) :
    coeff 0 (X * f) = 0 := by
  rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]

private theorem coeff_X_mul_succ {K : Type*} [CommSemiring K] (f : PowerSeries K) (d : ℕ) :
    coeff (d + 1) (X * f) = coeff d f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i X * coeff j f)]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest : ∑ i ∈ range d, coeff (i + 1 + 1) X * coeff (d + 1 - (i + 1 + 1)) f = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [PowerSeries.coeff_X]
  simp [PowerSeries.coeff_X]

private theorem hasSubst_of_cc_zero {K : Type*} [CommRing K] {g : PowerSeries K}
    (hg : constantCoeff g = 0) : HasSubst g :=
  PowerSeries.HasSubst.of_constantCoeff_zero hg

private theorem constantCoeff_schurLog {K : Type*} [Field K] (q : ℕ → K) :
    constantCoeff (schurLog q) = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [schurLog]

private theorem constantCoeff_potential (w : ℕ → ℂ) (d : ℕ) :
    constantCoeff (potential w d) = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [potential]

private theorem diagonal_ne_zero (w : ℕ → ℂ) (d : ℕ) : diagonal w d ≠ 0 := by
  have hs : HasSubst (potential w d) := hasSubst_of_cc_zero (constantCoeff_potential w d)
  have hcc : MvPowerSeries.constantCoeff ((PowerSeries.exp ℂ).subst (potential w d)) = 1 := by
    rw [PowerSeries.constantCoeff_subst hs, finsum_eq_single _ 0]
    · simp
    · intro k hk
      have h0 : MvPowerSeries.constantCoeff ((potential w d) ^ k) = 0 := by
        rw [map_pow]
        exact zero_pow hk
      simp [h0]
  have hne : (PowerSeries.exp ℂ).subst (potential w d) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hcc
    exact zero_ne_one hcc
  intro hdiag
  apply hne
  exact IsFractionRing.injective (PowerSeries ℂ) FormalField (by simpa [diagonal] using hdiag)

private theorem deriv_oneRow {K : Type*} [Field K] [CharZero K] (p : ℕ → K) :
    derivative K (oneRow p) = oneRow p * derivative K (schurLog p) := by
  have hs : HasSubst (schurLog p) := hasSubst_of_cc_zero (constantCoeff_schurLog p)
  rw [oneRow, PowerSeries.derivative_subst hs, PowerSeries.derivative_exp]

private theorem coeff_succ_oneRow {K : Type*} [Field K] [CharZero K] (p : ℕ → K) (d : ℕ) :
    ((d : K) + 1) * coeff (d + 1) (oneRow p) =
      ∑ j ∈ range (d + 1), p (j + 1) * coeff (d - j) (oneRow p) := by
  have hderiv := congr_arg (coeff d) (deriv_oneRow p)
  rw [PowerSeries.coeff_derivative] at hderiv
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hderiv
  have hrhs : (∑ j ∈ range (d + 1), coeff j (oneRow p) * coeff (d - j) (derivative K (schurLog p))) =
      ∑ j ∈ range (d + 1), p (j + 1) * coeff (d - j) (oneRow p) := by
    have hflip : (∑ j ∈ range (d + 1),
        coeff (d - j) (oneRow p) * coeff j (derivative K (schurLog p))) =
        ∑ j ∈ range (d + 1), coeff j (oneRow p) * coeff (d - j) (derivative K (schurLog p)) := by
      rw [← Finset.sum_range_reflect
        (fun j => coeff j (oneRow p) * coeff (d - j) (derivative K (schurLog p))) (d + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.add_sub_cancel, Nat.sub_sub_self hjd]
    rw [← hflip]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PowerSeries.coeff_derivative]
    simp only [schurLog, coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hj : (j : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [Nat.cast_add, Nat.cast_one]
    field_simp [hj]
  calc ((d : K) + 1) * coeff (d + 1) (oneRow p)
      = coeff (d + 1) (oneRow p) * ((d : K) + 1) := mul_comm _ _
    _ = ∑ j ∈ range (d + 1), coeff j (oneRow p) * coeff (d - j) (derivative K (schurLog p)) :=
        hderiv
    _ = ∑ j ∈ range (d + 1), p (j + 1) * coeff (d - j) (oneRow p) := hrhs

private theorem constantCoeff_oneRow {K : Type*} [Field K] [CharZero K] (p : ℕ → K) :
    coeff 0 (oneRow p) = 1 := by
  have hs : HasSubst (schurLog p) := hasSubst_of_cc_zero (constantCoeff_schurLog p)
  rw [oneRow, coeff_zero_eq_constantCoeff]
  change MvPowerSeries.constantCoeff ((PowerSeries.exp K).subst (schurLog p)) = 1
  rw [PowerSeries.constantCoeff_subst hs, finsum_eq_single _ 0]
  · simp
  · intro k hk
    have h0 : MvPowerSeries.constantCoeff ((schurLog p) ^ k) = 0 := by
      rw [map_pow]
      exact zero_pow hk
    simp [h0]

private theorem coeff_raise_iter {K : Type*} [Field K] (W : ℕ → K) (hW : ∀ d, W d ≠ 0) :
    ∀ (k : ℕ) (f : PowerSeries K) (n : ℕ),
      coeff n ((raise W)^[k] f) =
        if k ≤ n then W n / W (n - k) * coeff (n - k) f else 0 := by
  intro k
  induction k with
  | zero =>
    intro f n
    simp [div_self (hW n)]
  | succ k ih =>
    intro f n
    rw [Function.iterate_succ_apply']
    cases n with
    | zero =>
      simp [raise]
    | succ d =>
      simp only [raise, coeff_mk]
      rw [ih f d]
      by_cases hkd : k ≤ d
      · have hk1 : k + 1 ≤ d + 1 := Nat.succ_le_succ hkd
        simp only [hkd, hk1, ↓reduceIte, Nat.succ_sub_succ]
        have hWd : W d ≠ 0 := hW d
        field_simp [hWd]
      · have hk1 : ¬ (k + 1 ≤ d + 1) := fun h => hkd (Nat.le_of_succ_le_succ h)
        simp [hkd, hk1]

end OMA.Proof_mo_335398

open Finset PowerSeries OMA.S_mo_335398 OMA.Proof_mo_335398 in
/-- Proves the normalized exponential wave identity, counterexamples to the unshifted
operator, nontriviality of `hvar`, and the corrected annihilator recurrence. -/
theorem OMA.solution : type_of% @OMA.S_mo_335398.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let p₀ : ℕ → ℚ := fun j => if j = 1 then (1 : ℚ) else 0
    have hexp_eq : ∀ n : ℕ, coeff n (oneRow p₀) = 1 / (n.factorial : ℚ) := by
      intro n
      induction n with
      | zero =>
        simpa using constantCoeff_oneRow p₀
      | succ d ih =>
        have hrec := coeff_succ_oneRow p₀ d
        have hsum : (∑ j ∈ range (d + 1), p₀ (j + 1) * coeff (d - j) (oneRow p₀)) =
            coeff d (oneRow p₀) := by
          rw [Finset.sum_range_succ']
          have h0 : p₀ (0 + 1) = 1 := rfl
          have hrest : ∑ j ∈ range d, p₀ (j + 1 + 1) * coeff (d - (j + 1)) (oneRow p₀) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [p₀]
          simp [h0, hrest]
        rw [hsum, ih] at hrec
        have hd1 : (d : ℚ) + 1 ≠ 0 := by positivity
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hdiv : coeff (d + 1) (oneRow p₀) =
            (1 / (d.factorial : ℚ)) / ((d : ℚ) + 1) := (eq_div_iff_mul_eq hd1).mpr
          (by rw [mul_comm]; exact hrec)
        rw [hdiv]
        have hfac : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        field_simp
    ext n
    simp only [wave, coeff_mk, inv_one, one_pow, one_mul, mul_one, PowerSeries.coeff_exp]
    simpa [p₀] using hexp_eq n
  · intro h
    have h1 := congr_arg (coeff 1) h
    simp only [hEuler, one_mul, coeff_X_mul_succ, PowerSeries.coeff_derivative, zero_add,
      Nat.cast_zero, PowerSeries.coeff_exp, Nat.factorial_one, Nat.cast_one, div_one, map_one,
      mul_one, coeff_X_mul_zero] at h1
    norm_num at h1
  · intro p f h
    have h1_oneRow : coeff 1 (oneRow p) = 0 := by
      have h0 := coeff_succ_oneRow p 0
      simpa [p, Finset.sum_range_one] using h0
    have h2_oneRow : coeff 2 (oneRow p) = 1 / 2 := by
      have h1 := coeff_succ_oneRow p 1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Nat.sub_zero, Nat.sub_self] at h1
      have hp1 : p 1 = 0 := by simp [p]
      have hp2 : p 2 = 1 := by simp [p]
      rw [hp1, hp2, h1_oneRow, constantCoeff_oneRow p] at h1
      norm_num at h1
      linarith
    have h2 := congr_arg (coeff 2) h
    simp only [hEuler, PowerSeries.coeff_C_mul, coeff_X_mul_succ, PowerSeries.coeff_derivative] at h2
    have hf0 : coeff 0 f = 1 := by
      simp [f, wave, constantCoeff_oneRow p]
    have hf2 : coeff 2 f = 1 / 8 := by
      simp only [f, wave, coeff_mk, h2_oneRow]
      norm_num
    rw [hf0, hf2] at h2
    norm_num at h2
  · intro h0
    have hX : (X : PowerSeries ℂ) = 0 :=
      IsFractionRing.injective (PowerSeries ℂ) FormalField (by rw [← hvar, h0, map_zero])
    exact PowerSeries.X_ne_zero hX
  · intro q w p W
    have hh : hvar ≠ 0 := by
      intro h0
      have hX : (X : PowerSeries ℂ) = 0 :=
        IsFractionRing.injective (PowerSeries ℂ) FormalField (by rw [← hvar, h0, map_zero])
      exact PowerSeries.X_ne_zero hX
    have hW : ∀ d : ℕ, W d ≠ 0 := fun d => diagonal_ne_zero w d
    ext n
    cases n with
    | zero =>
      simp [hEuler, raisedSum, PowerSeries.coeff_C_mul, coeff_X_mul_zero]
    | succ d =>
      simp only [hEuler, PowerSeries.coeff_C_mul, coeff_X_mul_succ,
        PowerSeries.coeff_derivative, raisedSum, coeff_mk]
      have hL : hvar * (coeff (d + 1) (wave p W hvar) * ((d : FormalField) + 1)) =
          W (d + 1) * hvar⁻¹ ^ d * (((d : FormalField) + 1) * coeff (d + 1) (oneRow p)) := by
        simp only [wave, coeff_mk]
        rw [pow_succ']
        have hmul : hvar * (W (d + 1) * (hvar⁻¹ * hvar⁻¹ ^ d) * coeff (d + 1) (oneRow p) *
            ((d : FormalField) + 1)) =
            (hvar * hvar⁻¹) * (W (d + 1) * hvar⁻¹ ^ d * (((d : FormalField) + 1) *
              coeff (d + 1) (oneRow p))) := by ring
        rw [hmul, mul_inv_cancel₀ hh, one_mul]
      have hR : (∑ j ∈ range (d + 1), hvar * hvar⁻¹ ^ (j + 1) * p (j + 1) *
            coeff (d + 1) ((raise W)^[j + 1] (wave p W hvar))) =
          W (d + 1) * hvar⁻¹ ^ d *
            ∑ j ∈ range (d + 1), p (j + 1) * coeff (d - j) (oneRow p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hj1 : j + 1 ≤ d + 1 := Nat.succ_le_succ hjd
        rw [coeff_raise_iter W hW (j + 1) (wave p W hvar) (d + 1)]
        simp only [hj1, ↓reduceIte, Nat.succ_sub_succ, wave, coeff_mk]
        have hWdj : W (d - j) ≠ 0 := hW (d - j)
        have hpow : hvar * hvar⁻¹ ^ (j + 1) * hvar⁻¹ ^ (d - j) = hvar⁻¹ ^ d := by
          rw [mul_assoc, ← pow_add]
          have hexp : j + 1 + (d - j) = d + 1 := by omega
          rw [hexp, pow_succ', ← mul_assoc, mul_inv_cancel₀ hh, one_mul]
        calc hvar * hvar⁻¹ ^ (j + 1) * p (j + 1) *
              (W (d + 1) / W (d - j) * (W (d - j) * hvar⁻¹ ^ (d - j) * coeff (d - j) (oneRow p)))
            = (W (d + 1) / W (d - j) * W (d - j)) *
                (hvar * hvar⁻¹ ^ (j + 1) * hvar⁻¹ ^ (d - j)) *
                (p (j + 1) * coeff (d - j) (oneRow p)) := by ring
          _ = W (d + 1) * hvar⁻¹ ^ d * (p (j + 1) * coeff (d - j) (oneRow p)) := by
              rw [div_mul_cancel₀ _ hWdj, hpow]
      rw [hL, hR, coeff_succ_oneRow]
