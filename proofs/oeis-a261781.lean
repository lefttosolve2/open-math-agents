import OMAStatements.S_oeis_a261781
import Mathlib

/-!
# Minimum recurrence order and growth of marked compositions (OEIS A261781)

We establish the exact exponential-sum formula for `unrestricted j n` (`j ≥ 1`, `n ≥ 1`)
via formal power series and partial fractions, then deduce:
1. A monic integer annihilator of degree `k * (k + 1) / 2` for `column k`.
2. Minimality of degree `k * (k + 1) / 2` over `ℂ[X]` via the Vandermonde determinant.
3. The exact asymptotic `column k n ~ leading k * growth k ^ n` as `n → ∞`.
-/

namespace OMA.A261781Proof

open Finset Polynomial Filter Topology
open OMA.S_oeis_a261781

noncomputable section

/-! ### Basic properties of `radius`, `growth`, `leading` -/

private lemma radius_pos (j : ℕ) : 0 < radius j := by
  unfold radius
  positivity

private lemma radius_lt_one {j : ℕ} (hj : 1 ≤ j) : radius j < 1 := by
  unfold radius
  have h1 : (0 : ℝ) < 1 / (j : ℝ) := by positivity
  calc (1 / 2 : ℝ) ^ (1 / (j : ℝ)) < 1 ^ (1 / (j : ℝ)) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) h1
    _ = 1 := Real.one_rpow _

private lemma radius_pow {j : ℕ} (hj : 1 ≤ j) : (radius j) ^ j = (1 / 2 : ℝ) := by
  unfold radius
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [one_div_mul_cancel hj0, Real.rpow_one]

private lemma radius_strictMono {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (h : j₁ < j₂) :
    radius j₁ < radius j₂ := by
  unfold radius
  have hlt : (1 : ℝ) / (j₂ : ℝ) < 1 / (j₁ : ℝ) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast h
  exact Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hlt

private lemma radius_injOn {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂)
    (heq : radius j₁ = radius j₂) : j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with h | h | h
  · exact absurd heq (ne_of_lt (radius_strictMono hj₁ h))
  · exact h
  · exact absurd heq (ne_of_gt (radius_strictMono hj₂ h))

private lemma one_sub_radius_pos {j : ℕ} (hj : 1 ≤ j) : 0 < 1 - radius j :=
  sub_pos.mpr (radius_lt_one hj)

private lemma growth_pos {j : ℕ} (hj : 1 ≤ j) : 0 < growth j := by
  unfold growth
  exact inv_pos.mpr (one_sub_radius_pos hj)

private lemma leading_pos {k : ℕ} (hk : 1 ≤ k) : 0 < leading k := by
  unfold leading
  have hr := radius_pos k
  have hg := growth_pos hk
  have hk' : (0 : ℝ) < (k : ℝ) := by positivity
  positivity

/-! ### Roots `omega`, `w`, `z` and residues `c` -/

private def omega (j : ℕ) (m : Fin j) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (j : ℂ))

private def wRoot (j : ℕ) (m : Fin j) : ℂ :=
  (radius j : ℂ) * omega j m

private def zRoot (j : ℕ) (m : Fin j) : ℂ :=
  (1 - wRoot j m)⁻¹

private def cCoeff (j : ℕ) (m : Fin j) : ℂ :=
  wRoot j m * zRoot j m / (2 * (j : ℂ))

private lemma omega_norm (j : ℕ) (m : Fin j) : ‖omega j m‖ = 1 := by
  unfold omega
  have h : (2 * Real.pi * Complex.I * (m.val : ℂ) / (j : ℂ)) =
      (((2 * Real.pi * (m.val : ℝ) / (j : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma omega_pow {j : ℕ} (hj : 1 ≤ j) (m : Fin j) : (omega j m) ^ j = 1 := by
  unfold omega
  rw [← Complex.exp_nat_mul]
  have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : (j : ℂ) * (2 * Real.pi * Complex.I * (m.val : ℂ) / (j : ℂ)) =
      (m.val : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp
  rw [h, Complex.exp_nat_mul_two_pi_mul_I]

private lemma wRoot_norm (j : ℕ) (m : Fin j) : ‖wRoot j m‖ = radius j := by
  unfold wRoot
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (radius_pos j)),
    omega_norm, mul_one]

private lemma wRoot_ne_zero (j : ℕ) (m : Fin j) : wRoot j m ≠ 0 := by
  intro h
  have := wRoot_norm j m
  rw [h, norm_zero] at this
  linarith [radius_pos j]

private lemma wRoot_pow {j : ℕ} (hj : 1 ≤ j) (m : Fin j) : (wRoot j m) ^ j = (1 / 2 : ℂ) := by
  unfold wRoot
  rw [mul_pow, omega_pow hj m, mul_one, ← Complex.ofReal_pow, radius_pow hj]
  push_cast
  rfl

private lemma one_sub_wRoot_ne_zero {j : ℕ} (hj : 1 ≤ j) (m : Fin j) : 1 - wRoot j m ≠ 0 := by
  intro h
  have h1 : wRoot j m = 1 := by linear_combination -h
  have := wRoot_norm j m
  rw [h1, norm_one] at this
  linarith [radius_lt_one hj]

private lemma zRoot_ne_zero {j : ℕ} (hj : 1 ≤ j) (m : Fin j) : zRoot j m ≠ 0 :=
  inv_ne_zero (one_sub_wRoot_ne_zero hj m)

private lemma zRoot_inv (j : ℕ) (m : Fin j) : (zRoot j m)⁻¹ = 1 - wRoot j m :=
  inv_inv _

private lemma one_sub_zRoot_inv (j : ℕ) (m : Fin j) : 1 - (zRoot j m)⁻¹ = wRoot j m := by
  rw [zRoot_inv]; ring

private lemma cCoeff_ne_zero {j : ℕ} (hj : 1 ≤ j) (m : Fin j) : cCoeff j m ≠ 0 := by
  unfold cCoeff
  have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact div_ne_zero (mul_ne_zero (wRoot_ne_zero j m) (zRoot_ne_zero hj m)) (mul_ne_zero (by norm_num) hj0)

private lemma omega_inj {j : ℕ} (hj : 1 ≤ j) {m₁ m₂ : Fin j}
    (h : omega j m₁ = omega j m₂) : m₁ = m₂ := by
  unfold omega at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨n, hn⟩
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (m₁.val : ℂ) = (m₂.val : ℂ) + (n : ℂ) * (j : ℂ) := by
    apply mul_left_cancel₀ h2piI
    apply mul_right_cancel₀ (inv_ne_zero hj0)
    have h1 : (2 : ℂ) * Real.pi * Complex.I * (m₁.val : ℂ) * (j : ℂ)⁻¹ =
        (2 : ℂ) * Real.pi * Complex.I * ((m₂.val : ℂ) + (n : ℂ) * (j : ℂ)) * (j : ℂ)⁻¹ := by
      have : (2 : ℂ) * Real.pi * Complex.I * (m₁.val : ℂ) / (j : ℂ) =
          (2 : ℂ) * Real.pi * Complex.I * (m₂.val : ℂ) / (j : ℂ) +
          (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      field_simp at this ⊢
      linear_combination this
    exact h1
  have hint : (m₁.val : ℤ) = (m₂.val : ℤ) + n * (j : ℤ) := by
    exact_mod_cast hmul
  have hm1 : (m₁.val : ℤ) < (j : ℤ) := by exact_mod_cast m₁.isLt
  have hm2 : (m₂.val : ℤ) < (j : ℤ) := by exact_mod_cast m₂.isLt
  have hn0 : n = 0 := by nlinarith
  rw [hn0, zero_mul, add_zero] at hint
  have hm : m₁.val = m₂.val := by omega
  exact Fin.ext hm

private lemma zRoot_inj {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂)
    {m₁ : Fin j₁} {m₂ : Fin j₂} (h : zRoot j₁ m₁ = zRoot j₂ m₂) :
    ∃ heq : j₁ = j₂, heq ▸ m₁ = m₂ := by
  have hw : wRoot j₁ m₁ = wRoot j₂ m₂ := by
    have h1 := congrArg (fun x => 1 - x⁻¹) h
    simpa [one_sub_zRoot_inv] using h1
  have hr : radius j₁ = radius j₂ := by
    have := congrArg norm hw
    simpa [wRoot_norm] using this
  have hj : j₁ = j₂ := radius_injOn hj₁ hj₂ hr
  subst hj
  have hom : omega j₁ m₁ = omega j₁ m₂ := by
    unfold wRoot at hw
    have hr0 : (radius j₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (radius_pos j₁))
    exact mul_left_cancel₀ hr0 hw
  exact ⟨rfl, omega_inj hj₁ hom⟩

/-! ### Polynomial `Q_j` and generating function identity -/

private def Qpoly (j : ℕ) : ℤ[X] :=
  2 * (X - 1) ^ j - X ^ j

private lemma Qpoly_natDegree {j : ℕ} (_hj : 1 ≤ j) : (Qpoly j).natDegree = j := by
  unfold Qpoly
  have hX1 : (X - 1 : ℤ[X]) = X - C 1 := by simp
  have h1 : ((X - 1 : ℤ[X]) ^ j).Monic := by
    rw [hX1]; exact (Polynomial.monic_X_sub_C 1).pow j
  have hd1 : ((X - 1 : ℤ[X]) ^ j).natDegree = j := by
    rw [hX1, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hd2 : (X ^ j : ℤ[X]).natDegree = j := Polynomial.natDegree_X_pow j
  have h2 : (2 : ℤ[X]) = C 2 := rfl
  have hle : (2 * (X - 1 : ℤ[X]) ^ j - X ^ j).natDegree ≤ j := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (le_of_eq hd2))
    rw [h2]
    refine le_trans (Polynomial.natDegree_C_mul_le 2 _) (le_of_eq hd1)
  have hc : (2 * (X - 1 : ℤ[X]) ^ j - X ^ j).coeff j = 1 := by
    rw [h2, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self]
    have hlc : ((X - 1 : ℤ[X]) ^ j).coeff j = 1 := by
      have := h1.leadingCoeff
      rwa [Polynomial.leadingCoeff, hd1] at this
    rw [hlc]; norm_num
  have hge : j ≤ (2 * (X - 1 : ℤ[X]) ^ j - X ^ j).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hc]; norm_num)
  exact le_antisymm hle hge

private lemma Qpoly_monic {j : ℕ} (hj : 1 ≤ j) : (Qpoly j).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, Qpoly_natDegree hj]
  unfold Qpoly
  have hX1 : (X - 1 : ℤ[X]) = X - C 1 := by simp
  have h1 : ((X - 1 : ℤ[X]) ^ j).Monic := by
    rw [hX1]; exact (Polynomial.monic_X_sub_C 1).pow j
  have hd1 : ((X - 1 : ℤ[X]) ^ j).natDegree = j := by
    rw [hX1, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have h2 : (2 : ℤ[X]) = C 2 := rfl
  rw [h2, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self]
  have hlc : ((X - 1 : ℤ[X]) ^ j).coeff j = 1 := by
    have := h1.leadingCoeff
    rwa [Polynomial.leadingCoeff, hd1] at this
  rw [hlc]; norm_num

private lemma Qpoly_eval_zRoot {j : ℕ} (hj : 1 ≤ j) (m : Fin j) :
    ((Qpoly j).map (Int.castRingHom ℂ)).eval (zRoot j m) = 0 := by
  unfold Qpoly
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_one,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
  have hz : zRoot j m ≠ 0 := zRoot_ne_zero hj m
  have hw : zRoot j m - 1 = wRoot j m * zRoot j m := by
    have h1 := one_sub_zRoot_inv j m
    field_simp [hz] at h1 ⊢
    linear_combination h1
  rw [hw, mul_pow, wRoot_pow hj m]
  ring

/-! ### Partial fractions identity in `ℂ[X]` and `PowerSeries ℂ` -/

private def Rpoly (j : ℕ) : ℂ[X] :=
  2 * (1 - X) ^ j - 1

private def Sfactor (j : ℕ) (m : Fin j) : ℂ[X] :=
  ∏ l ∈ Finset.univ.erase m, (1 - C (zRoot j l) * X)

private lemma Rpoly_eq_prod {j : ℕ} (hj : 1 ≤ j) :
    Rpoly j = ∏ m : Fin j, (1 - C (zRoot j m) * X) := by
  set S : ℂ[X] := ∏ m : Fin j, (1 - C (zRoot j m) * X)
  set D : ℂ[X] := Rpoly j - S
  have hdegR : (Rpoly j).natDegree ≤ j := by
    unfold Rpoly
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_C_mul_le 2 _) ?_
    refine le_trans (Polynomial.natDegree_pow_le) ?_
    have : (1 - X : ℂ[X]).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))
    nlinarith
  have hdegS : S.natDegree ≤ j := by
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    calc ∑ m : Fin j, (1 - C (zRoot j m) * X).natDegree
        ≤ ∑ _m : Fin j, 1 := by
          refine Finset.sum_le_sum fun m _ => ?_
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      _ = j := by simp
  have hdegD : D.natDegree ≤ j :=
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdegR hdegS)
  by_contra hne
  have hDne : D ≠ 0 := sub_ne_zero.mpr hne
  set pts : Finset ℂ := insert 0 (Finset.univ.image (fun m : Fin j => (zRoot j m)⁻¹))
  have h0not : (0 : ℂ) ∉ Finset.univ.image (fun m : Fin j => (zRoot j m)⁻¹) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro m hm
    exact inv_ne_zero (zRoot_ne_zero hj m) hm
  have hcard_img : (Finset.univ.image (fun m : Fin j => (zRoot j m)⁻¹)).card = j := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro m₁ m₂ h
      have h' : zRoot j m₁ = zRoot j m₂ := inv_injective h
      rcases zRoot_inj hj hj h' with ⟨_, hm⟩
      exact hm
  have hcard : pts.card = j + 1 := by
    rw [Finset.card_insert_of_notMem h0not, hcard_img]
  have hsub : pts ⊆ D.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hDne, Polynomial.IsRoot.def]
    simp only [pts, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨m, rfl⟩
    · simp [D, Rpoly, S, Polynomial.eval_prod]; norm_num
    · have hR : (Rpoly j).eval (zRoot j m)⁻¹ = 0 := by
        simp [Rpoly, one_sub_zRoot_inv, wRoot_pow hj m]
      have hS : S.eval (zRoot j m)⁻¹ = 0 := by
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
        simp [mul_inv_cancel₀ (zRoot_ne_zero hj m)]
      simp [D, hR, hS]
  have hle := Finset.card_le_card hsub
  have hle2 := le_trans hle (Multiset.toFinset_card_le _)
  have hle3 := le_trans hle2 (Polynomial.card_roots' D)
  omega

private lemma partial_fraction_poly {j : ℕ} (hj : 1 ≤ j) :
    C (1 / 2 : ℂ) * Rpoly j + ∑ m : Fin j, C (cCoeff j m) * Sfactor j m = (1 - X) ^ j := by
  set D : ℂ[X] := ∑ m : Fin j, C (cCoeff j m) * Sfactor j m - C (1 / 2 : ℂ)
  suffices hD : D = 0 by
    have h1 : ∑ m : Fin j, C (cCoeff j m) * Sfactor j m = C (1 / 2 : ℂ) := sub_eq_zero.mp hD
    rw [h1]
    unfold Rpoly
    have h2 : (C (1 / 2 : ℂ) : ℂ[X]) * (2 : ℂ[X]) = 1 := by
      rw [← map_ofNat C 2, ← map_mul]; norm_num
    linear_combination h2 * (1 - X) ^ j
  by_contra hDne
  have hdegS : ∀ m : Fin j, (Sfactor j m).natDegree ≤ j - 1 := by
    intro m
    unfold Sfactor
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    calc ∑ l ∈ Finset.univ.erase m, (1 - C (zRoot j l) * X).natDegree
        ≤ ∑ _l ∈ Finset.univ.erase m, 1 := by
          refine Finset.sum_le_sum fun l _ => ?_
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      _ = j - 1 := by simp
  have hdegD : D.natDegree ≤ j - 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun m _ => le_trans (Polynomial.natDegree_C_mul_le _ _) (hdegS m)⟩
  set pts : Finset ℂ := Finset.univ.image (fun m : Fin j => (zRoot j m)⁻¹)
  have hcard : pts.card = j := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro m₁ m₂ h
      rcases zRoot_inj hj hj (inv_injective h) with ⟨_, hm⟩
      exact hm
  have hsub : pts ⊆ D.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hDne, Polynomial.IsRoot.def]
    simp only [pts, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨m, rfl⟩
    have hRfac : Rpoly j = (1 - C (zRoot j m) * X) * Sfactor j m := by
      rw [Rpoly_eq_prod hj]
      unfold Sfactor
      exact (Finset.mul_prod_erase Finset.univ (fun l => 1 - C (zRoot j l) * X)
        (Finset.mem_univ m)).symm
    have hderiv1 : (Polynomial.derivative (Rpoly j)).eval (zRoot j m)⁻¹ =
        -zRoot j m * (Sfactor j m).eval (zRoot j m)⁻¹ := by
      rw [hRfac, Polynomial.derivative_mul]
      simp [Polynomial.derivative_sub, mul_inv_cancel₀ (zRoot_ne_zero hj m)]
    have hderiv2 : (Polynomial.derivative (Rpoly j)).eval (zRoot j m)⁻¹ =
        -2 * (j : ℂ) * (wRoot j m) ^ (j - 1) := by
      unfold Rpoly
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero,
        Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add,
        Polynomial.derivative_pow]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X,
        zero_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
        Polynomial.eval_neg, one_sub_zRoot_inv]
      ring
    have hSval : zRoot j m * (Sfactor j m).eval (zRoot j m)⁻¹ =
        2 * (j : ℂ) * (wRoot j m) ^ (j - 1) := by
      linear_combination hderiv1 - hderiv2
    have hcS : cCoeff j m * (Sfactor j m).eval (zRoot j m)⁻¹ = 1 / 2 := by
      unfold cCoeff
      have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow : wRoot j m * (wRoot j m) ^ (j - 1) = (wRoot j m) ^ j := by
        rw [← pow_succ', Nat.sub_add_cancel hj]
      calc wRoot j m * zRoot j m / (2 * (j : ℂ)) * (Sfactor j m).eval (zRoot j m)⁻¹
          = wRoot j m * (zRoot j m * (Sfactor j m).eval (zRoot j m)⁻¹) / (2 * (j : ℂ)) := by ring
        _ = wRoot j m * (2 * (j : ℂ) * (wRoot j m) ^ (j - 1)) / (2 * (j : ℂ)) := by rw [hSval]
        _ = wRoot j m * (wRoot j m) ^ (j - 1) := by field_simp [hj0]
        _ = 1 / 2 := by rw [hpow, wRoot_pow hj m]
    have hsum : (∑ l : Fin j, C (cCoeff j l) * Sfactor j l).eval (zRoot j m)⁻¹ =
        cCoeff j m * (Sfactor j m).eval (zRoot j m)⁻¹ := by
      rw [Polynomial.eval_finsetSum]
      calc ∑ l : Fin j, (C (cCoeff j l) * Sfactor j l).eval (zRoot j m)⁻¹
          = (C (cCoeff j m) * Sfactor j m).eval (zRoot j m)⁻¹ := by
            refine Finset.sum_eq_single m ?_ (fun h => absurd (Finset.mem_univ m) h)
            intro l _ hlm
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Sfactor, Polynomial.eval_prod]
            have hmem : m ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨Ne.symm hlm, Finset.mem_univ m⟩
            have h0 : ∏ i ∈ Finset.univ.erase l,
                (1 - C (zRoot j i) * X).eval (zRoot j m)⁻¹ = 0 := by
              refine Finset.prod_eq_zero hmem ?_
              simp [mul_inv_cancel₀ (zRoot_ne_zero hj m)]
            rw [h0, mul_zero]
        _ = cCoeff j m * (Sfactor j m).eval (zRoot j m)⁻¹ := by simp
    simp only [D, Polynomial.eval_sub, Polynomial.eval_C, hsum, hcS, sub_self]
  have hle := Finset.card_le_card hsub
  have hle2 := le_trans hle (Multiset.toFinset_card_le _)
  have hle3 := le_trans hle2 (Polynomial.card_roots' D)
  omega

/-! ### Power series identities for `unrestricted j n` -/

private def geomPS (a : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => a ^ n)

private lemma one_sub_mul_geomPS (a : ℂ) :
    (1 - PowerSeries.C a * PowerSeries.X) * geomPS a = 1 := by
  ext n
  cases n with
  | zero =>
    simp [geomPS, sub_mul, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul]
    simp [geomPS, pow_succ']

private def binomPS (j : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk (fun d => ((j - 1 + d).choose (j - 1) : ℂ))

private lemma one_sub_X_pow_mul_binomPS : ∀ j : ℕ, 1 ≤ j →
    (1 - PowerSeries.X : PowerSeries ℂ) ^ j * binomPS j = 1
  | 0, h => by omega
  | 1, _ => by
    rw [pow_one]
    ext n
    cases n with
    | zero =>
      simp [binomPS, sub_mul, PowerSeries.coeff_zero_eq_constantCoeff]
    | succ n =>
      simp [binomPS, sub_mul, PowerSeries.coeff_succ_X_mul]
  | j + 2, _ => by
    have hstep : (1 - PowerSeries.X : PowerSeries ℂ) * binomPS (j + 2) = binomPS (j + 1) := by
      ext n
      cases n with
      | zero =>
        simp [binomPS, sub_mul, PowerSeries.coeff_zero_eq_constantCoeff]
      | succ n =>
        simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
          binomPS, PowerSeries.coeff_mk]
        have hch : (j + 1 + (n + 1)).choose (j + 1) =
            (j + 1 + n).choose j + (j + 1 + n).choose (j + 1) := by
          have := Nat.choose_succ_succ (j + 1 + n) j
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
        have h1 : j + 2 - 1 + (n + 1) = j + 1 + (n + 1) := by omega
        have h2 : j + 2 - 1 + n = j + 1 + n := by omega
        have h3 : j + 1 - 1 + (n + 1) = j + 1 + n := by omega
        have h4 : j + 2 - 1 = j + 1 := by omega
        have h5 : j + 1 - 1 = j := by omega
        rw [h1, h2, h3, h4, h5, hch]
        push_cast
        ring
    calc (1 - PowerSeries.X : PowerSeries ℂ) ^ (j + 2) * binomPS (j + 2)
        = (1 - PowerSeries.X : PowerSeries ℂ) ^ (j + 1) *
            ((1 - PowerSeries.X : PowerSeries ℂ) * binomPS (j + 2)) := by ring
      _ = (1 - PowerSeries.X : PowerSeries ℂ) ^ (j + 1) * binomPS (j + 1) := by rw [hstep]
      _ = 1 := one_sub_X_pow_mul_binomPS (j + 1) (by omega)

private lemma unrestricted_closed_form {j : ℕ} (hj : 1 ≤ j) {n : ℕ} (hn : 1 ≤ n) :
    (unrestricted j n : ℂ) = ∑ m : Fin j, cCoeff j m * (zRoot j m) ^ n := by
  set U : PowerSeries ℂ := PowerSeries.mk (fun d => (unrestricted j d : ℂ))
  set M : PowerSeries ℂ := PowerSeries.mk (fun d => if d = 0 then 0 else (marks j d : ℂ))
  have h1M : 1 + M = binomPS j := by
    ext d
    cases d with
    | zero =>
      simp [M, binomPS, PowerSeries.coeff_zero_eq_constantCoeff]
    | succ d =>
      simp [M, binomPS, marks, show j ≠ 0 by omega]
  have hMU : U = 1 + M * U := by
    ext d
    cases d with
    | zero =>
      simp [U, M, unrestricted, PowerSeries.coeff_zero_eq_constantCoeff]
    | succ d =>
      rw [map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero d), zero_add]
      simp only [U, PowerSeries.coeff_mk, PowerSeries.coeff_mul, unrestricted, Nat.cast_sum,
        Nat.cast_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a M * (unrestricted j b : ℂ))]
      rw [Finset.sum_range_succ']
      simp only [M, PowerSeries.coeff_mk, ↓reduceIte, zero_mul, add_zero]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Nat.succ_sub_succ]
  have hU_eq : (2 * (1 - PowerSeries.X : PowerSeries ℂ) ^ j - 1) * U =
      (1 - PowerSeries.X : PowerSeries ℂ) ^ j := by
    have hsub : (1 - M) * U = 1 := by linear_combination hMU
    have h2 : (1 - PowerSeries.X : PowerSeries ℂ) ^ j * (1 - M) =
        2 * (1 - PowerSeries.X : PowerSeries ℂ) ^ j - 1 := by
      have hbm : (1 - PowerSeries.X : PowerSeries ℂ) ^ j * (1 + M) = 1 := by
        rw [h1M]; exact one_sub_X_pow_mul_binomPS j hj
      linear_combination -hbm
    calc (2 * (1 - PowerSeries.X : PowerSeries ℂ) ^ j - 1) * U
        = (1 - PowerSeries.X : PowerSeries ℂ) ^ j * ((1 - M) * U) := by rw [← h2]; ring
      _ = (1 - PowerSeries.X : PowerSeries ℂ) ^ j := by rw [hsub, mul_one]
  set V : PowerSeries ℂ :=
    PowerSeries.C (1 / 2 : ℂ) + ∑ m : Fin j, PowerSeries.C (cCoeff j m) * geomPS (zRoot j m)
  have hV_eq : (2 * (1 - PowerSeries.X : PowerSeries ℂ) ^ j - 1) * V =
      (1 - PowerSeries.X : PowerSeries ℂ) ^ j := by
    have hRcoe : ((Rpoly j : ℂ[X]) : PowerSeries ℂ) =
        2 * (1 - PowerSeries.X : PowerSeries ℂ) ^ j - 1 := by
      unfold Rpoly
      rw [← Polynomial.coeToPowerSeries.ringHom_apply]
      simp only [map_sub, map_mul, map_pow, map_ofNat, map_one,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    rw [← hRcoe]
    have hterm : ∀ m : Fin j,
        ((Rpoly j : ℂ[X]) : PowerSeries ℂ) * (PowerSeries.C (cCoeff j m) * geomPS (zRoot j m)) =
        PowerSeries.C (cCoeff j m) * ((Sfactor j m : ℂ[X]) : PowerSeries ℂ) := by
      intro m
      have hfac : Rpoly j = (1 - C (zRoot j m) * X) * Sfactor j m := by
        rw [Rpoly_eq_prod hj]
        unfold Sfactor
        exact (Finset.mul_prod_erase Finset.univ (fun l => 1 - C (zRoot j l) * X)
          (Finset.mem_univ m)).symm
      rw [hfac, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_X]
      calc ((1 - PowerSeries.C (zRoot j m) * PowerSeries.X) * ((Sfactor j m : ℂ[X]) : PowerSeries ℂ)) *
            (PowerSeries.C (cCoeff j m) * geomPS (zRoot j m))
          = (PowerSeries.C (cCoeff j m) * ((Sfactor j m : ℂ[X]) : PowerSeries ℂ)) *
            ((1 - PowerSeries.C (zRoot j m) * PowerSeries.X) * geomPS (zRoot j m)) := by ring
        _ = PowerSeries.C (cCoeff j m) * ((Sfactor j m : ℂ[X]) : PowerSeries ℂ) := by
            rw [one_sub_mul_geomPS, mul_one]
    rw [mul_add, Finset.mul_sum]
    simp_rw [hterm]
    have hpf := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) (partial_fraction_poly hj)
    simp only [map_add, map_mul, map_sum, map_pow, map_sub, map_one,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at hpf
    rw [mul_comm ((Rpoly j : ℂ[X]) : PowerSeries ℂ) (PowerSeries.C (1 / 2 : ℂ))]
    exact hpf
  have hRne : (2 * (1 - PowerSeries.X : PowerSeries ℂ) ^ j - 1) ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_one, map_zero,
      PowerSeries.constantCoeff_X, sub_zero, one_pow, mul_one] at this
    norm_num at this
  have hUV : U = V := mul_left_cancel₀ hRne (hU_eq.trans hV_eq.symm)
  have hcoeff := congrArg (PowerSeries.coeff n) hUV
  have hn0 : n ≠ 0 := by omega
  simp only [U, V, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C, if_neg hn0, zero_add,
    map_sum, PowerSeries.coeff_C_mul, geomPS] at hcoeff
  exact hcoeff

/-! ### Exact formula for `column k n` (`n ≥ 1`) -/

private lemma unrestricted_zero {n : ℕ} (hn : 1 ≤ n) : unrestricted 0 n = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    simp [unrestricted, marks]

private abbrev Idx (k : ℕ) := Σ j : Finset.Icc 1 k, Fin j.val

private def idxZ {k : ℕ} (x : Idx k) : ℂ :=
  zRoot x.1.val x.2

private def idxA (k : ℕ) (x : Idx k) : ℂ :=
  (-1 : ℂ) ^ (k - x.1.val) * (k.choose x.1.val : ℂ) * cCoeff x.1.val x.2

private lemma idxZ_ne_zero {k : ℕ} (x : Idx k) : idxZ x ≠ 0 :=
  zRoot_ne_zero (Finset.mem_Icc.mp x.1.property).1 x.2

private lemma idxA_ne_zero {k : ℕ} (x : Idx k) : idxA k x ≠ 0 := by
  unfold idxA
  have hj := Finset.mem_Icc.mp x.1.property
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) (cCoeff_ne_zero hj.1 x.2)
  exact Nat.cast_ne_zero.mpr (Nat.choose_pos hj.2).ne'

private lemma idxZ_injective {k : ℕ} : Function.Injective (@idxZ k) := by
  intro x y h
  have hx := (Finset.mem_Icc.mp x.1.property).1
  have hy := (Finset.mem_Icc.mp y.1.property).1
  rcases zRoot_inj hx hy h with ⟨hj, hm⟩
  cases x with | mk j₁ m₁ =>
  cases y with | mk j₂ m₂ =>
  cases j₁ with | mk j₁ hj₁ =>
  cases j₂ with | mk j₂ hj₂ =>
  dsimp at hj hm
  subst hj
  subst hm
  rfl

private lemma card_idx (k : ℕ) : Fintype.card (Idx k) = k * (k + 1) / 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h1 : ∑ j : Finset.Icc 1 k, j.val = ∑ j ∈ Finset.Icc 1 k, j :=
    Finset.sum_attach (Finset.Icc 1 k) (fun j => j)
  rw [h1]
  have h2 : ∑ j ∈ Finset.Icc 1 k, j = ∑ j ∈ Finset.range (k + 1), j := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k), zero_add]
    rfl
  rw [h2, Finset.sum_range_id]
  simp [Nat.mul_comm]

private lemma column_closed_form {k n : ℕ} (hn : 1 ≤ n) :
    (column k n : ℂ) = ∑ x : Idx k, idxA k x * (idxZ x) ^ n := by
  unfold column
  push_cast
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k)]
  simp only [unrestricted_zero hn, Nat.cast_zero, mul_zero, zero_add]
  have hIcc : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := rfl
  rw [hIcc, ← Finset.sum_attach (Finset.Icc 1 k), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := (Finset.mem_Icc.mp j.property).1
  rw [unrestricted_closed_form hj hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold idxA idxZ
  ring

/-! ### Part 1a: Monic integer annihilator of degree `k * (k + 1) / 2` -/

private def Ppoly (k : ℕ) : ℤ[X] :=
  ∏ j ∈ Finset.Icc 1 k, Qpoly j

private lemma Ppoly_monic (k : ℕ) : (Ppoly k).Monic := by
  unfold Ppoly
  exact Polynomial.monic_prod_of_monic _ _ fun j hj =>
    Qpoly_monic (Finset.mem_Icc.mp hj).1

private lemma Ppoly_natDegree (k : ℕ) : (Ppoly k).natDegree = k * (k + 1) / 2 := by
  unfold Ppoly
  rw [Polynomial.natDegree_prod_of_monic _ _ fun j hj => Qpoly_monic (Finset.mem_Icc.mp hj).1]
  have h1 : ∑ j ∈ Finset.Icc 1 k, (Qpoly j).natDegree = ∑ j ∈ Finset.Icc 1 k, j :=
    Finset.sum_congr rfl fun j hj => Qpoly_natDegree (Finset.mem_Icc.mp hj).1
  rw [h1]
  have h2 : ∑ j ∈ Finset.Icc 1 k, j = ∑ j ∈ Finset.range (k + 1), j := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k), zero_add]
    rfl
  rw [h2, Finset.sum_range_id]
  simp [Nat.mul_comm]

private lemma eval_sum_pow (p : ℂ[X]) (α : ℂ) (n : ℕ) :
    ∑ r ∈ Finset.range (p.natDegree + 1), p.coeff r * α ^ (n + r) = α ^ n * p.eval α := by
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [pow_add]
  ring

private lemma Ppoly_annihilates (k : ℕ) :
    annihilates (column k) ((Ppoly k).map (Int.castRingHom ℂ)) := by
  refine ⟨1, fun n hn => ?_⟩
  set p := (Ppoly k).map (Int.castRingHom ℂ)
  have hcol : ∀ r, (column k (n + r) : ℂ) = ∑ x : Idx k, idxA k x * (idxZ x) ^ (n + r) :=
    fun r => column_closed_form (by omega)
  simp_rw [hcol, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h1 : ∑ r ∈ Finset.range (p.natDegree + 1), p.coeff r * (idxA k x * (idxZ x) ^ (n + r)) =
      idxA k x * ((idxZ x) ^ n * p.eval (idxZ x)) := by
    rw [← eval_sum_pow p (idxZ x) n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [h1]
  have hroot : p.eval (idxZ x) = 0 := by
    simp only [p, Ppoly, Polynomial.map_prod, Polynomial.eval_prod]
    refine Finset.prod_eq_zero x.1.property ?_
    exact Qpoly_eval_zRoot (Finset.mem_Icc.mp x.1.property).1 x.2
  rw [hroot, mul_zero, mul_zero]

/-! ### Part 1b: Minimality of degree over `ℂ[X]` -/

private lemma min_degree_complex {k : ℕ} (p : ℂ[X]) (hp : p ≠ 0)
    (hann : annihilates (column k) p) : k * (k + 1) / 2 ≤ p.natDegree := by
  rcases hann with ⟨N, hN⟩
  set N' := max N 1
  set v : Idx k → ℂ := fun x => idxA k x * (idxZ x) ^ N' * p.eval (idxZ x)
  have hv_sum : ∀ t : ℕ, ∑ x : Idx k, v x * (idxZ x) ^ t = 0 := by
    intro t
    have h1 := hN (N' + t) (by omega)
    have hcol : ∀ r, (column k (N' + t + r) : ℂ) =
        ∑ x : Idx k, idxA k x * (idxZ x) ^ (N' + t + r) :=
      fun r => column_closed_form (by omega)
    simp_rw [hcol, Finset.mul_sum] at h1
    rw [Finset.sum_comm] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 : ∑ r ∈ Finset.range (p.natDegree + 1),
        p.coeff r * (idxA k x * (idxZ x) ^ (N' + t + r)) =
        idxA k x * ((idxZ x) ^ (N' + t) * p.eval (idxZ x)) := by
      rw [← eval_sum_pow p (idxZ x) (N' + t), Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [h2, pow_add]
    unfold v
    ring
  set e : Fin (Fintype.card (Idx k)) ≃ Idx k := (Fintype.equivFin (Idx k)).symm
  set M : Matrix (Fin (Fintype.card (Idx k))) (Fin (Fintype.card (Idx k))) ℂ :=
    Matrix.vandermonde (idxZ ∘ e)
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr fun heq => ne_of_gt hj (e.injective (idxZ_injective heq))
  have hvec : Matrix.vecMul (v ∘ e) M = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, M, Matrix.vandermonde, Matrix.of_apply,
      Function.comp_apply, Pi.zero_apply]
    rw [Equiv.sum_comp e (fun x => v x * (idxZ x) ^ (j : ℕ))]
    exact hv_sum j.val
  have hv0 : v ∘ e = 0 := by
    have hmul := congrArg (fun w => Matrix.vecMul w M⁻¹) hvec
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),
      Matrix.vecMul_one, Matrix.zero_vecMul] at hmul
    exact hmul
  have hroots : ∀ x : Idx k, p.eval (idxZ x) = 0 := by
    intro x
    have hx : v x = 0 := by
      have := congrFun hv0 (e.symm x)
      simpa using this
    unfold v at hx
    have hne : idxA k x * (idxZ x) ^ N' ≠ 0 :=
      mul_ne_zero (idxA_ne_zero x) (pow_ne_zero N' (idxZ_ne_zero x))
    exact (mul_eq_zero.mp hx).resolve_left hne
  set S : Finset ℂ := Finset.univ.image (@idxZ k)
  have hsub : S ⊆ p.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with ⟨x, rfl⟩
    exact hroots x
  have hcard : S.card = k * (k + 1) / 2 := by
    rw [Finset.card_image_of_injective _ idxZ_injective, Finset.card_univ, card_idx]
  calc k * (k + 1) / 2 = S.card := hcard.symm
    _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p

/-! ### Part 2: Asymptotics -/

private lemma cos_lt_one_of_pos_of_lt_two_pi {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * Real.pi) :
    Real.cos θ < 1 := by
  refine lt_of_le_of_ne (Real.cos_le_one θ) ?_
  intro h
  rw [Real.cos_eq_one_iff] at h
  rcases h with ⟨n, hn⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  have hn_pos : 0 < n := by
    by_contra hle
    push Not at hle
    have : (n : ℝ) * (2 * Real.pi) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) (le_of_lt hpi)
    linarith
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  nlinarith

private lemma norm_zRoot_lt_growth {k : ℕ} (hk : 1 ≤ k) (x : Idx k)
    (hx : x ≠ ⟨⟨k, Finset.mem_Icc.mpr ⟨hk, le_refl k⟩⟩, ⟨0, hk⟩⟩) :
    ‖idxZ x‖ < growth k := by
  cases x with | mk j m =>
  have hj := Finset.mem_Icc.mp j.property
  unfold idxZ zRoot growth
  rw [norm_inv]
  have hpos1 : 0 < 1 - radius k := one_sub_radius_pos hk
  have hpos2 : 0 < ‖1 - wRoot j.val m‖ := norm_pos_iff.mpr (one_sub_wRoot_ne_zero hj.1 m)
  rw [inv_lt_inv₀ hpos2 hpos1]
  by_cases hjk : j.val = k
  · cases j with | mk jv hjv =>
    dsimp at hjk
    subst hjk
    have hm0 : 0 < m.val := by
      by_contra hm
      have hmz : m.val = 0 := by omega
      apply hx
      have : m = ⟨0, hk⟩ := Fin.ext hmz
      subst this
      rfl
    have hθ_pos : 0 < 2 * Real.pi * (m.val : ℝ) / (jv : ℝ) := by positivity
    have hθ_lt : 2 * Real.pi * (m.val : ℝ) / (jv : ℝ) < 2 * Real.pi := by
      have hm_lt : (m.val : ℝ) < (jv : ℝ) := by exact_mod_cast m.isLt
      have hk_pos : (0 : ℝ) < (jv : ℝ) := by positivity
      rw [div_lt_iff₀ hk_pos]
      nlinarith [Real.pi_pos]
    have hcos : Real.cos (2 * Real.pi * (m.val : ℝ) / (jv : ℝ)) < 1 :=
      cos_lt_one_of_pos_of_lt_two_pi hθ_pos hθ_lt
    have hsq : (1 - radius jv) ^ 2 < ‖1 - wRoot jv m‖ ^ 2 := by
      have heq : (2 : ℂ) * Real.pi * Complex.I * (m.val : ℂ) / (jv : ℂ) =
          (((2 * Real.pi * (m.val : ℝ) / (jv : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hw_re : (wRoot jv m).re =
          radius jv * Real.cos (2 * Real.pi * (m.val : ℝ) / (jv : ℝ)) := by
        unfold wRoot omega
        rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re]
        ring
      have hw_im : (wRoot jv m).im =
          radius jv * Real.sin (2 * Real.pi * (m.val : ℝ) / (jv : ℝ)) := by
        unfold wRoot omega
        rw [heq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_im]
        ring
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
        hw_re, hw_im]
      set θ := 2 * Real.pi * (m.val : ℝ) / (jv : ℝ)
      have hsc := Real.sin_sq_add_cos_sq θ
      have hrpos := radius_pos jv
      nlinarith
    nlinarith [norm_nonneg (1 - wRoot jv m)]
  · have hjlt : j.val < k := lt_of_le_of_ne hj.2 hjk
    have hrlt : radius j.val < radius k := radius_strictMono hj.1 hjlt
    have htri : 1 - radius j.val ≤ ‖1 - wRoot j.val m‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (wRoot j.val m)
      simpa [wRoot_norm] using h1
    linarith

private lemma tendsto_asymptotic {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n => (column k n : ℝ) / (leading k * growth k ^ n)) atTop (nhds 1) := by
  set x₀ : Idx k := ⟨⟨k, Finset.mem_Icc.mpr ⟨hk, le_refl k⟩⟩, ⟨0, hk⟩⟩
  have hZ0 : idxZ x₀ = (growth k : ℂ) := by
    unfold idxZ zRoot wRoot omega growth
    simp [x₀]
  have hA0 : idxA k x₀ = (leading k : ℂ) := by
    unfold idxA cCoeff wRoot omega leading
    simp only [x₀, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]
    rw [show zRoot k ⟨0, hk⟩ = (growth k : ℂ) from hZ0]
    push_cast
    ring
  have hlead0 : (leading k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (leading_pos hk))
  have hgrow0 : (growth k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (growth_pos hk))
  have hC : Tendsto (fun n => (column k n : ℂ) / ((leading k : ℂ) * (growth k : ℂ) ^ n))
      atTop (nhds (1 : ℂ)) := by
    have hev : (fun n => (column k n : ℂ) / ((leading k : ℂ) * (growth k : ℂ) ^ n)) =ᶠ[atTop]
        (fun n => (1 : ℂ) + ∑ x ∈ Finset.univ.erase x₀,
          (idxA k x / (leading k : ℂ)) * (idxZ x / (growth k : ℂ)) ^ n) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [column_closed_form hn, Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
      congr 1
      · rw [hA0, hZ0, div_self (mul_ne_zero hlead0 (pow_ne_zero n hgrow0))]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [div_pow]
        ring
    rw [Filter.tendsto_congr' hev]
    have hsum : Tendsto (fun n => ∑ x ∈ Finset.univ.erase x₀,
        (idxA k x / (leading k : ℂ)) * (idxZ x / (growth k : ℂ)) ^ n) atTop (nhds 0) := by
      have hzero : (0 : ℂ) = ∑ _x ∈ Finset.univ.erase x₀, (0 : ℂ) := by simp
      rw [hzero]
      refine tendsto_finsetSum _ fun x hx => ?_
      have hlt : ‖idxZ x / (growth k : ℂ)‖ < 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (growth_pos hk)),
          div_lt_one (growth_pos hk)]
        exact norm_zRoot_lt_growth hk x (Finset.ne_of_mem_erase hx)
      have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt
      simpa using hp.const_mul (idxA k x / (leading k : ℂ))
    simpa using tendsto_const_nhds.add hsum
  have hR := (Complex.continuous_re.tendsto (1 : ℂ)).comp hC
  refine hR.congr fun n => ?_
  simp only [Function.comp_apply]
  have : ((column k n : ℂ) / ((leading k : ℂ) * (growth k : ℂ) ^ n)) =
      (((column k n : ℝ) / (leading k * growth k ^ n) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [this, Complex.ofReal_re]

end

end OMA.A261781Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a261781.main := by
  intro k hk
  refine ⟨⟨⟨OMA.A261781Proof.Ppoly k, OMA.A261781Proof.Ppoly_monic k,
    OMA.A261781Proof.Ppoly_natDegree k, OMA.A261781Proof.Ppoly_annihilates k⟩,
    fun p hp hann => OMA.A261781Proof.min_degree_complex p hp hann⟩,
    OMA.A261781Proof.tendsto_asymptotic hk⟩
