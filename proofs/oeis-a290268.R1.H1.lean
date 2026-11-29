import OMAReductions.R_oeis_a290268_R1


/-!
# Step H1 of the A290268 reduction R1: the holes vanish

`c n i j = n!/(j! m!) coeff (n-j) ((2+X)^j (1+X)^(2m) log(1+X)^m)` (`closed_form`, induction on
`n`). The substitution `X ↦ -X/(1+X)` sends `log` to `-log` (`log_subst`), so `F j m` is
symmetric of degree `j + 4m` up to the sign `(-1)^m` (`F_subst`), and such a series has a zero
coefficient at degree `j + 4m + 1` when the signs agree (`coeff_succ_eq_zero`). At a hole,
`n - j = j + 4m + 1` and `j + m` is even.
-/

namespace OMA.Holes_a290268

open OMA.S_oeis_a290268 PowerSeries

/-- The generating series `(2+X)^j (1+X)^(2m) log(1+X)^m`. -/
noncomputable abbrev F (j m : ℕ) : ℚ⟦X⟧ :=
  (2 + X) ^ j * (1 + X) ^ (2 * m) * (PowerSeries.log ℚ) ^ m

/-- The involution `t ↦ -t/(1+t)`. -/
noncomputable abbrev φ : ℚ⟦X⟧ := -X * (1 + X)⁻¹

lemma cf_PL : (1 + X) * d⁄dX ℚ (PowerSeries.log ℚ) = 1 := by
  rw [deriv_log]
  ext n
  rcases n with _ | n
  · simp [add_mul]
  · simp [add_mul, coeff_succ_X_mul, pow_succ, coeff_one]

lemma cf_ident (j m : ℕ) : (X + X ^ 2) * d⁄dX ℚ (F j m) =
    (m : ℚ⟦X⟧) * (X * F j (m - 1)) + ((2 * m + j : ℕ) : ℚ⟦X⟧) * (X * F j m) - (j : ℚ⟦X⟧) * F j m
    + (m : ℚ⟦X⟧) * (X ^ 2 * F (j + 1) (m - 1)) + ((2 * j : ℕ) : ℚ⟦X⟧) * F (j - 1) m := by
  have hPL := cf_PL
  have h2 : d⁄dX ℚ (2 + X : ℚ⟦X⟧) = 1 := by
    rw [map_add, derivative_X]
    have : (2 : ℚ⟦X⟧) = C (2 : ℚ) := (map_ofNat C 2).symm
    rw [this, derivative_C, zero_add]
  have h1 : d⁄dX ℚ (1 + X : ℚ⟦X⟧) = 1 := by
    rw [map_add, derivative_X, derivative_one, zero_add]
  simp only [F, Derivation.leibniz, derivative_pow, smul_eq_mul, h1, h2]
  generalize d⁄dX ℚ (PowerSeries.log ℚ) = D at hPL ⊢
  generalize PowerSeries.log ℚ = L at hPL ⊢
  rcases j with _ | j <;> rcases m with _ | m
  · simp
  · rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    push_cast
    linear_combination ((m + 1) * X * (1 + X) ^ (2 * (m + 1)) * L ^ m) * hPL
  · push_cast
    ring
  · rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    push_cast
    linear_combination ((m + 1) * X * (2 + X) ^ (j + 1) * (1 + X) ^ (2 * (m + 1)) * L ^ m) * hPL

lemma cf_cm (n a : ℕ) (f : ℚ⟦X⟧) : coeff n ((a : ℚ⟦X⟧) * f) = (a : ℚ) * coeff n f := by
  rw [← map_natCast (C : ℚ →+* ℚ⟦X⟧) a, coeff_C_mul]

lemma cf_rec (j m K : ℕ) : ((K : ℚ) + 1 + j) * coeff (K + 1) (F j m) =
    (m : ℚ) * coeff K (F j (m - 1)) + (2 * m + j - K) * coeff K (F j m)
    + m * coeff (K + 1) (X ^ 2 * F (j + 1) (m - 1)) + 2 * j * coeff (K + 1) (F (j - 1) m) := by
  have h := congrArg (coeff (K + 1)) (cf_ident j m)
  simp only [add_mul, map_add, map_sub, cf_cm, coeff_succ_X_mul, coeff_derivative] at h
  rcases K with _ | k
  · rw [coeff_X_pow_mul', if_neg (by omega)] at h
    push_cast at h ⊢
    linear_combination h
  · rw [coeff_X_pow_mul', if_pos (by omega), show k + 1 + 1 - 2 = k by omega,
      coeff_derivative] at h
    push_cast at h ⊢
    linear_combination h

lemma cf_van (n : ℕ) : ∀ (i : ℤ) (j : ℕ), ¬ (i ≤ n ∧ 2 * (j : ℤ) ≤ n + i) → c n i j = 0 := by
  induction n with
  | zero =>
    intro i j h
    simp only [c]
    rw [if_neg]
    omega
  | succ n ih =>
    intro i j h
    simp only [c]
    rw [ih (i - 1) j (by omega), ih (i + 1) j (by omega), ih (i + 1) (j + 1) (by omega)]
    split_ifs with hj
    · simp
    · rw [ih (i - 1) (j - 1) (by omega)]
      simp

lemma cf_c0 (j m : ℕ) : coeff 0 (F j (m + 1)) = 0 := by
  simp [F, coeff_zero_eq_constantCoeff]

lemma cf_main (n : ℕ) : ∀ j ≤ n, ∀ m : ℕ, (c n (2 * (m : ℤ) + 2 * j - n) j : ℚ) *
    ((j.factorial : ℚ) * (m.factorial : ℚ)) = (n.factorial : ℚ) * coeff (n - j) (F j m) := by
  induction n with
  | zero =>
    intro j hj m
    obtain rfl : j = 0 := by omega
    rcases m with _ | m
    · simp [c, F]
    · rw [cf_c0]
      simp only [c]
      rw [if_neg (by omega)]
      simp
  | succ n ih =>
    intro j hj m
    rcases (show j = n + 1 ∨ j ≤ n by omega) with rfl | hj
    · rcases m with _ | m
      · have e := ih n le_rfl 0
        rw [show 2 * ((0 : ℕ) : ℤ) + 2 * (n : ℤ) - n = n by push_cast; ring] at e
        have h0 : coeff 0 (F (n + 1) 0) = 2 * coeff 0 (F n 0) := by
          simp [F, coeff_zero_eq_constantCoeff, pow_succ, mul_comm, map_ofNat]
        rw [show 2 * ((0 : ℕ) : ℤ) + 2 * ((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) = n + 1 by
          push_cast; ring]
        simp only [c]
        rw [cf_van n _ _ (by omega), cf_van n _ _ (by omega), cf_van n _ _ (by omega),
          if_neg (by omega), show (n : ℤ) + 1 - 1 = n by ring, Nat.add_sub_cancel, Nat.sub_self,
          h0, Nat.factorial_succ]
        rw [Nat.sub_self] at e
        push_cast at e ⊢
        linear_combination (2 * ((n : ℚ) + 1)) * e
      · rw [Nat.sub_self, cf_c0, cf_van (n + 1) _ _ (by push_cast; omega)]
        simp
    · obtain ⟨K, rfl⟩ : ∃ K, n = j + K := ⟨n - j, by omega⟩
      have hT1 : ((c (j + K) (2 * (m : ℤ) + 2 * j - ((j + K + 1 : ℕ) : ℤ) - 1) j : ℤ) : ℚ) *
          ((j.factorial : ℚ) * (m.factorial : ℚ)) =
          ((j + K).factorial : ℚ) * (m * coeff K (F j (m - 1))) := by
        rcases m with _ | m
        · rw [cf_van _ _ _ (by push_cast; omega)]
          simp
        · have e := ih j (by omega) m
          rw [show 2 * ((m + 1 : ℕ) : ℤ) + 2 * j - ((j + K + 1 : ℕ) : ℤ) - 1 =
            2 * (m : ℤ) + 2 * j - ((j + K : ℕ) : ℤ) by push_cast; ring, Nat.factorial_succ]
          rw [Nat.add_sub_cancel_left] at e
          push_cast at e ⊢
          linear_combination ((m : ℚ) + 1) * e
      have hT2 : ((((2 * (m : ℤ) + 2 * j - ((j + K + 1 : ℕ) : ℤ)) + 1) *
          c (j + K) (2 * (m : ℤ) + 2 * j - ((j + K + 1 : ℕ) : ℤ) + 1) j : ℤ) : ℚ) *
          ((j.factorial : ℚ) * (m.factorial : ℚ)) =
          ((j + K).factorial : ℚ) * ((2 * m + j - K) * coeff K (F j m)) := by
        have e := ih j (by omega) m
        rw [show 2 * (m : ℤ) + 2 * j - ((j + K + 1 : ℕ) : ℤ) + 1 =
          2 * (m : ℤ) + 2 * j - ((j + K : ℕ) : ℤ) by push_cast; ring]
        rw [Nat.add_sub_cancel_left] at e
        push_cast at e ⊢
        linear_combination (2 * (m : ℚ) + j - K) * e
      have hT3 : ((((j : ℤ) + 1) *
          c (j + K) (2 * (m : ℤ) + 2 * j - ((j + K + 1 : ℕ) : ℤ) + 1) (j + 1) : ℤ) : ℚ) *
          ((j.factorial : ℚ) * (m.factorial : ℚ)) =
          ((j + K).factorial : ℚ) * (m * coeff (K + 1) (X ^ 2 * F (j + 1) (m - 1))) := by
        rcases m with _ | m
        · rw [cf_van _ _ _ (by push_cast; omega)]
          simp
        · rcases K with _ | K
          · rw [cf_van _ _ _ (by push_cast; omega), coeff_X_pow_mul', if_neg (by omega)]
            simp
          · have e := ih (j + 1) (by omega) m
            rw [show 2 * ((m + 1 : ℕ) : ℤ) + 2 * j - ((j + (K + 1) + 1 : ℕ) : ℤ) + 1 =
              2 * (m : ℤ) + 2 * ((j + 1 : ℕ) : ℤ) - ((j + (K + 1) : ℕ) : ℤ) by push_cast; ring,
              coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel,
              show K + 1 + 1 - 2 = j + (K + 1) - (j + 1) by omega, Nat.factorial_succ m]
            rw [Nat.factorial_succ j] at e
            push_cast at e ⊢
            linear_combination ((m : ℚ) + 1) * e
      have hT4 : (((if j = 0 then 0 else
          2 * c (j + K) (2 * (m : ℤ) + 2 * j - ((j + K + 1 : ℕ) : ℤ) - 1) (j - 1)) : ℤ) : ℚ) *
          ((j.factorial : ℚ) * (m.factorial : ℚ)) =
          ((j + K).factorial : ℚ) * (2 * j * coeff (K + 1) (F (j - 1) m)) := by
        rcases j with _ | j
        · simp
        · have e := ih j (by omega) m
          rw [if_neg (by omega), show 2 * (m : ℤ) + 2 * ((j + 1 : ℕ) : ℤ) -
            ((j + 1 + K + 1 : ℕ) : ℤ) - 1 = 2 * (m : ℤ) + 2 * (j : ℤ) - ((j + 1 + K : ℕ) : ℤ) by
            push_cast; ring, Nat.add_sub_cancel, Nat.factorial_succ j]
          rw [show j + 1 + K - j = K + 1 by omega] at e
          push_cast at e ⊢
          linear_combination (2 * ((j : ℚ) + 1)) * e
      have hr := cf_rec j m K
      rw [c, Int.cast_add, Int.cast_add, Int.cast_add, show j + K + 1 - j = K + 1 by omega,
        Nat.factorial_succ]
      push_cast at hT1 hT2 hT3 hT4 ⊢
      linear_combination hT1 + hT2 + hT3 + hT4 - ((j + K).factorial : ℚ) * hr

/-- L1: closed form of the coefficients. -/
theorem closed_form (n j m : ℕ) (h : j + m ≤ n) :
    (c n (2 * (m : ℤ) + 2 * j - n) j : ℚ) =
      (n.factorial : ℚ) / ((j.factorial : ℚ) * (m.factorial : ℚ)) * coeff (n - j) (F j m) := by
  have e := cf_main n j (by omega) m
  have hpos : (j.factorial : ℚ) * (m.factorial : ℚ) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hpos]
  exact e

theorem ls_hu : (1 + X : ℚ⟦X⟧) * (1 + X)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

theorem ls_hφ : HasSubst φ := HasSubst.of_constantCoeff_zero' (by simp [φ])

theorem ls_dlog : d⁄dX ℚ (PowerSeries.log ℚ) = (1 + X)⁻¹ := by
  rw [deriv_log]
  have h1 : (1 + X : ℚ⟦X⟧) * mk (fun n => algebraMap ℚ ℚ ((-1 : ℚ) ^ n)) = 1 := by
    ext n
    rcases n with _ | n
    · simp
    · simp [add_mul, coeff_succ_X_mul, pow_succ]
  linear_combination (1 + X : ℚ⟦X⟧)⁻¹ * h1 - mk (fun n => algebraMap ℚ ℚ ((-1 : ℚ) ^ n)) * ls_hu

theorem ls_sdlog : (d⁄dX ℚ (PowerSeries.log ℚ)).subst φ = (1 + X : ℚ⟦X⟧) := by
  rw [ls_dlog, ← coe_substAlgHom ls_hφ]
  have h := congrArg (substAlgHom ls_hφ) ls_hu
  rw [map_mul, map_add, map_one, substAlgHom_X] at h
  have h2 : (1 + φ) * (1 + X : ℚ⟦X⟧) = 1 := by
    simp only [φ]
    linear_combination (-X) * ls_hu
  linear_combination (1 + X : ℚ⟦X⟧) * h - substAlgHom ls_hφ (1 + X : ℚ⟦X⟧)⁻¹ * h2

/-- L2: `log(1 + φ) = -log(1+X)`. -/
theorem log_subst : (PowerSeries.log ℚ).subst φ = - PowerSeries.log ℚ := by
  apply derivative.ext
  · rw [derivative_subst ls_hφ, ls_sdlog, map_neg, ls_dlog]
    simp only [φ, Derivation.leibniz, derivative_inv', map_neg, map_add, derivative_X,
      derivative_one, smul_eq_mul]
    linear_combination (X * (1 + X : ℚ⟦X⟧)⁻¹) * ls_hu
  · rw [map_neg, constantCoeff_log, neg_zero]
    exact constantCoeff_subst_eq_zero (by rw [← constantCoeff_eq]; simp [φ]) _ constantCoeff_log

/-- L4: symmetry of `F`. -/
theorem fs_hasSubst : HasSubst φ := by
  apply HasSubst.of_constantCoeff_zero'
  simp [φ]

theorem fs_unit : (1 + X : ℚ⟦X⟧) * (1 + X)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp

theorem F_subst (j m : ℕ) : (F j m).subst φ * (1 + X) ^ (j + 4 * m) = (-1) ^ m * F j m := by
  have hs := fs_hasSubst
  have hl := log_subst
  have e : ∀ f : ℚ⟦X⟧, f.subst φ = substAlgHom hs f := fun f => by rw [coe_substAlgHom]
  have hX : (X : ℚ⟦X⟧).subst φ = φ := subst_X hs
  rw [e] at hl hX
  rw [e, F, map_mul, map_mul, map_pow, map_pow, map_pow, map_add, map_add, map_one, hX, hl,
    map_ofNat]
  have u := fs_unit
  have h2 : (2 : ℚ⟦X⟧) + φ = (2 + X) * (1 + X)⁻¹ := by
    simp only [φ]; linear_combination (-2 : ℚ⟦X⟧) * u
  have h1 : (1 : ℚ⟦X⟧) + φ = (1 + X)⁻¹ := by
    simp only [φ]; linear_combination (-1 : ℚ⟦X⟧) * u
  rw [h2, h1]
  set v := (1 + X : ℚ⟦X⟧)⁻¹
  set w := (1 + X : ℚ⟦X⟧)
  have key : (v * w) ^ (j + 2 * m) = 1 := by rw [mul_comm, u, one_pow]
  calc ((2 + X) * v) ^ j * v ^ (2 * m) * (-PowerSeries.log ℚ) ^ m * w ^ (j + 4 * m)
      = (-1) ^ m * ((2 + X) ^ j * w ^ (2 * m) * (PowerSeries.log ℚ) ^ m) * (v * w) ^ (j + 2 * m) := by
        rw [mul_pow, neg_pow]; ring
    _ = (-1) ^ m * F j m := by rw [key, mul_one]

theorem ls_pk (k : ℕ) : φ ^ k * (1 + X : ℚ⟦X⟧) ^ k = (-X) ^ k := by
  rw [← mul_pow]
  congr 1
  simp only [φ]
  linear_combination (-X) * ls_hu

theorem ls_binom (m j : ℕ) (h : m < j) : coeff j ((1 + X : ℚ⟦X⟧) ^ m) = 0 := by
  have e : (1 + X : ℚ⟦X⟧) ^ m = (((Polynomial.X + 1 : Polynomial ℚ) ^ m : Polynomial ℚ) : ℚ⟦X⟧) := by
    push_cast
    ring
  rw [e, Polynomial.coeff_coe, Polynomial.coeff_X_add_one_pow, Nat.choose_eq_zero_of_lt h,
    Nat.cast_zero]

theorem ls_low (D k : ℕ) (hk : k ≤ D) : coeff (D + 1) (φ ^ k * (1 + X : ℚ⟦X⟧) ^ D) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, ← mul_assoc, ls_pk, neg_pow, mul_assoc]
  rcases neg_one_pow_eq_or ℚ⟦X⟧ k with h | h <;> rw [h]
  · rw [one_mul, coeff_X_pow_mul', if_pos (by omega)]
    exact ls_binom _ _ (by omega)
  · rw [neg_one_mul, map_neg, coeff_X_pow_mul', if_pos (by omega), ls_binom _ _ (by omega),
      neg_zero]

theorem ls_top (D : ℕ) : coeff (D + 1) (φ ^ (D + 1) * (1 + X : ℚ⟦X⟧) ^ D) = (-1) ^ (D + 1) := by
  have e : φ ^ (D + 1) * (1 + X : ℚ⟦X⟧) ^ D = C ((-1 : ℚ) ^ (D + 1)) * (X ^ (D + 1) * (1 + X)⁻¹) := by
    rw [pow_succ, mul_comm _ φ, mul_assoc, ls_pk]
    simp only [φ, map_pow, map_neg, map_one]
    ring
  rw [e, coeff_C_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_inv]
  simp

theorem ls_tail (D : ℕ) (R : ℚ⟦X⟧) : coeff (D + 1) (φ ^ (D + 2) * R * (1 + X : ℚ⟦X⟧) ^ D) = 0 := by
  have e : φ ^ (D + 2) * R * (1 + X : ℚ⟦X⟧) ^ D =
      X ^ (D + 2) * ((-(1 + X : ℚ⟦X⟧)⁻¹) ^ (D + 2) * R * (1 + X) ^ D) := by
    simp only [φ]
    ring
  rw [e, coeff_X_pow_mul', if_neg (by omega)]

theorem ls_decomp (D : ℕ) (b : ℚ⟦X⟧) : b = (∑ k ∈ Finset.range (D + 2), coeff k b • X ^ k) +
    X ^ (D + 2) * mk (fun n => coeff (n + (D + 2)) b) := by
  ext n
  rw [map_add, map_sum, coeff_X_pow_mul']
  simp only [map_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range, coeff_mk]
  by_cases h : n < D + 2
  · rw [if_pos h, if_neg (by omega), add_zero]
  · rw [if_neg h, if_pos (by omega), zero_add, Nat.sub_add_cancel (by omega)]

/-- L3: a series symmetric to degree `D` has vanishing coefficient at `D + 1`. -/
theorem coeff_succ_eq_zero (b : ℚ⟦X⟧) (D : ℕ) (hb : b.subst φ * (1 + X) ^ D = (-1) ^ D * b) :
    coeff (D + 1) b = 0 := by
  have hL : coeff (D + 1) (b.subst φ * (1 + X) ^ D) = (-1) ^ (D + 1) * coeff (D + 1) b := by
    conv_lhs => rw [ls_decomp D b]
    rw [← coe_substAlgHom ls_hφ, map_add, map_sum, add_mul, Finset.sum_mul, map_add, map_sum,
      Finset.sum_range_succ]
    simp only [map_smul, map_pow, map_mul, substAlgHom_X, smul_mul_assoc, smul_eq_mul]
    rw [Finset.sum_eq_zero (fun k hk => by rw [ls_low D k (by simp at hk; omega), mul_zero]),
      ls_top, ls_tail, zero_add, add_zero, mul_comm]
  have hR : coeff (D + 1) ((-1 : ℚ⟦X⟧) ^ D * b) = (-1) ^ D * coeff (D + 1) b := by
    rw [show (-1 : ℚ⟦X⟧) ^ D = C ((-1 : ℚ) ^ D) by simp, coeff_C_mul]
  rw [hb, hR] at hL
  rcases neg_one_pow_eq_or ℚ D with h | h <;> rw [pow_succ, h] at hL <;> linarith

theorem fs_vanish : ∀ (n : ℕ) (i : ℤ) (j : ℕ),
    ¬ (i ≤ n ∧ Even ((n : ℤ) + i) ∧ 2 * (j : ℤ) ≤ n + i ∧ (2 * (j : ℤ) = n + i → 0 ≤ i)) →
      c n i j = 0 := by
  intro n
  induction n with
  | zero =>
    intro i j h
    simp only [c]
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact h ⟨by simp, by simp, by simp, fun _ => le_refl _⟩
  | succ n ih =>
    intro i j h
    simp only [Int.even_iff] at h ih
    have h1 : c n (i - 1) j = 0 := ih _ _ (fun ⟨a, b, d, e⟩ =>
      h ⟨by omega, by omega, by omega, fun x => by omega⟩)
    have h3 : c n (i + 1) (j + 1) = 0 := ih _ _ (fun ⟨a, b, d, e⟩ =>
      h ⟨by omega, by omega, by omega, fun x => by omega⟩)
    have h2 : (i + 1) * c n (i + 1) j = 0 := by
      by_cases hi : i = -1
      · subst hi; simp
      · rw [ih _ _ (fun ⟨a, b, d, e⟩ =>
          h ⟨by omega, by omega, by omega, fun x => by omega⟩), mul_zero]
    have h4 : (if j = 0 then 0 else 2 * c n (i - 1) (j - 1)) = 0 := by
      split_ifs with hj
      · rfl
      · rw [ih _ _ (fun ⟨a, b, d, e⟩ =>
          h ⟨by omega, by omega, by omega, fun x => by omega⟩), mul_zero]
    rw [c, h1, h2, h3, h4]
    simp

theorem holes : ∀ (n : ℕ) (i : ℤ) (j : ℕ), 2 * (j : ℤ) = n + 2 * i + 1 → 4 ∣ (n : ℤ) + i →
    c n i j = 0 := by
  intro n i j h1 h4
  obtain ⟨q, hq⟩ := h4
  by_cases hji : 2 * (j : ℤ) ≤ n + i
  · -- main case: i = 2m + 2j - n with m = (p - j)/2, n = 2p + 1
    have hm0 : 0 ≤ (n : ℤ) + i - 2 * j := by omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = ((n : ℤ) + i - 2 * j) / 2 :=
      ⟨(((n : ℤ) + i - 2 * j) / 2).toNat, by omega⟩
    have hi : i = 2 * (m : ℤ) + 2 * j - n := by omega
    have hjm : j + m ≤ n := by omega
    have hD : n - j = (j + 4 * m) + 1 := by omega
    have hpar : (-1 : ℚ⟦X⟧) ^ m = (-1) ^ (j + 4 * m) := by
      obtain ⟨k, hk⟩ : ∃ k, j + m = 2 * k := ⟨(j + m) / 2, by omega⟩
      have : j + 4 * m = m + 2 * (k + m - m) + 2 * m - 0 := by omega
      rw [show j + 4 * m = m + 2 * (k + m) - 2 * m + 2 * m by omega]
      rw [show m + 2 * (k + m) - 2 * m + 2 * m = m + 2 * (k + m) by omega, pow_add, pow_mul]
      simp
    have hz := coeff_succ_eq_zero (F j m) (j + 4 * m) (by rw [F_subst, hpar])
    have hc := closed_form n j m hjm
    rw [← hi, hD, hz, mul_zero] at hc
    exact_mod_cast hc
  · exact fs_vanish n i j (fun ⟨_, _, h, _⟩ => hji h)

end OMA.Holes_a290268

theorem OMA.solution : OMA.R_oeis_a290268_R1.H1 := OMA.Holes_a290268.holes
