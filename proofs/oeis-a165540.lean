import OMAStatements.S_oeis_a165540
import Mathlib

/-!
Proof. S ^ 2 = R and (den) G = (num). Clearing the square root gives Q G - P = B S with polynomials
P, B, Q; differentiating and eliminating S and S' yields a first-order linear differential
equation p1 G' + p0 G = q. A polynomial combination of it and its derivatives equals the
operator of the recurrence applied to G (after cancelling a polynomial factor with nonzero
constant term), and comparing coefficients gives the recurrence.
-/

open OMA.S_oeis_a165540 PowerSeries

namespace Aux_a165540

lemma lit (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm

lemma S_sq : S ^ 2 = R := by
  have hb : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = 1 + X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = ((1 : ℕ) : ℚ) by norm_num,
      PowerSeries.binomialSeries_nat, pow_one]
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])
  rw [S, ← coe_substAlgHom hs, ← map_pow, hb, map_add, map_one, substAlgHom_X]
  ring

lemma S_zero : constantCoeff S = 1 := by
  have hc : constantCoeff (R - 1) = 0 := by simp [R]
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' hc
  have h1 : constantCoeff ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) - 1) = 0 := by
    simp [PowerSeries.binomialSeries_constantCoeff]
  have h2 := PowerSeries.constantCoeff_subst_eq_zero (S := ℚ) (a := R - 1) hc _ h1
  have h3 : subst (R - 1) ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) - 1) = S - 1 := by
    rw [← coe_substAlgHom hs, map_sub, map_one, coe_substAlgHom]; rfl
  rw [h3] at h2
  have h4 : constantCoeff (S - 1) = 0 := h2
  rwa [map_sub, map_one, sub_eq_zero] at h4

lemma t1 (G : ℚ⟦X⟧) (i : ℕ) : coeff i (X * derivative ℚ G) = (i : ℚ) * coeff i G := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

lemma t2 (G : ℚ⟦X⟧) (i : ℕ) :
    coeff i (X ^ 2 * derivative ℚ (derivative ℚ G)) = (i : ℚ) * ((i : ℚ) - 1) * coeff i G := by
  rcases i with _ | _ | i
  · simp
  · simp [pow_two, mul_assoc, coeff_succ_X_mul]
  · rw [pow_two, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative, coeff_derivative]
    push_cast; ring

set_option maxHeartbeats 2000000 in
lemma key (G : ℚ⟦X⟧) (hG : (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3 : ℚ⟦X⟧) * G = -2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5 + (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) * S) :
    3637296 * (X ^ 5 * G) - 24791340 * (X ^ 4 * G) + 26562024 * (X ^ 3 * G) - 8169958 * (X ^ 2 * G) + 555072 * (X * G) - 2939820 * (X ^ 5 * (X * derivative ℚ G)) + 19354288 * (X ^ 4 * (X * derivative ℚ G)) - 26431224 * (X ^ 3 * (X * derivative ℚ G)) + 13660300 * (X ^ 2 * (X * derivative ℚ G)) - 2740826 * (X * (X * derivative ℚ G)) + 158592 * (X * derivative ℚ G) + 1029912 * (X ^ 5 * (X ^ 2 * derivative ℚ (derivative ℚ G))) - 3817006 * (X ^ 4 * (X ^ 2 * derivative ℚ (derivative ℚ G))) + 3270446 * (X ^ 3 * (X ^ 2 * derivative ℚ (derivative ℚ G))) - 888761 * (X ^ 2 * (X ^ 2 * derivative ℚ (derivative ℚ G))) + 14681 * (X * (X ^ 2 * derivative ℚ (derivative ℚ G))) + 14681 * (X ^ 2 * derivative ℚ (derivative ℚ G)) = (563862 * X ^ 3 - 6768780 * X ^ 4 + 19419476 * X ^ 5 - 14661846 * X ^ 6 + 456300 * X ^ 7) := by
  have hS : S ^ 2 = (1 - 4 * X) := by rw [S_sq, R]
  have hE : (4 - 56 * X + 300 * X ^ 2 - 760 * X ^ 3 + 900 * X ^ 4 - 416 * X ^ 5 + 64 * X ^ 6) * G - (-4 + 70 * X - 502 * X ^ 2 + 1898 * X ^ 3 - 4058 * X ^ 4 + 4914 * X ^ 5 - 3258 * X ^ 6 + 1136 * X ^ 7 - 160 * X ^ 8) - (4 - 62 * X + 386 * X ^ 2 - 1230 * X ^ 3 + 2110 * X ^ 4 - 1866 * X ^ 5 + 738 * X ^ 6 - 104 * X ^ 7) * S = 0 := by
    linear_combination ((2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3) - 0 * S) * hG + (0) * hS
  have h1 : 2 * S * derivative ℚ S = (-4) := by
    have h := congrArg (derivative ℚ) hS
    simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    simp only [map_ofNat] at h
    linear_combination h
  have hE1 : (-56 + 600 * X - 2280 * X ^ 2 + 3600 * X ^ 3 - 2080 * X ^ 4 + 384 * X ^ 5) * G + (4 - 56 * X + 300 * X ^ 2 - 760 * X ^ 3 + 900 * X ^ 4 - 416 * X ^ 5 + 64 * X ^ 6) * derivative ℚ G - (70 - 1004 * X + 5694 * X ^ 2 - 16232 * X ^ 3 + 24570 * X ^ 4 - 19548 * X ^ 5 + 7952 * X ^ 6 - 1280 * X ^ 7) - (-62 + 772 * X - 3690 * X ^ 2 + 8440 * X ^ 3 - 9330 * X ^ 4 + 4428 * X ^ 5 - 728 * X ^ 6) * S - (4 - 62 * X + 386 * X ^ 2 - 1230 * X ^ 3 + 2110 * X ^ 4 - 1866 * X ^ 5 + 738 * X ^ 6 - 104 * X ^ 7) * derivative ℚ S = 0 := by
    have h := congrArg (derivative ℚ) hE
    simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    simp only [map_ofNat] at h
    linear_combination h
  have hT0 : (32 - 1072 * X + 16208 * X ^ 2 - 146080 * X ^ 3 + 873088 * X ^ 4 - 3641616 * X ^ 5 + 10860976 * X ^ 6 - 23342944 * X ^ 7 + 35975040 * X ^ 8 - 39102064 * X ^ 9 + 29132752 * X ^ 10 - 14276352 * X ^ 11 + 4341248 * X ^ 12 - 737280 * X ^ 13 + 53248 * X ^ 14) * derivative ℚ G + (112 - 3456 * X + 47680 * X ^ 2 - 387712 * X ^ 3 + 2061840 * X ^ 4 - 7519936 * X ^ 5 + 19180288 * X ^ 6 - 34248000 * X ^ 7 + 42208816 * X ^ 8 - 34893760 * X ^ 9 + 18550752 * X ^ 10 - 6000256 * X ^ 11 + 1067520 * X ^ 12 - 79872 * X ^ 13) * G = (96 * X ^ 2 - 2976 * X ^ 3 + 41312 * X ^ 4 - 338528 * X ^ 5 + 1817088 * X ^ 6 - 6700896 * X ^ 7 + 17316016 * X ^ 8 - 31397024 * X ^ 9 + 39376912 * X ^ 10 - 33142112 * X ^ 11 + 17841808 * X ^ 12 - 5731008 * X ^ 13 + 977664 * X ^ 14 - 66560 * X ^ 15) := by
    linear_combination (2 * (1 - 4 * X) * (4 - 62 * X + 386 * X ^ 2 - 1230 * X ^ 3 + 2110 * X ^ 4 - 1866 * X ^ 5 + 738 * X ^ 6 - 104 * X ^ 7)) * hE1 - (2 * (1 - 4 * X) * (-62 + 772 * X - 3690 * X ^ 2 + 8440 * X ^ 3 - 9330 * X ^ 4 + 4428 * X ^ 5 - 728 * X ^ 6) + (-4) * (4 - 62 * X + 386 * X ^ 2 - 1230 * X ^ 3 + 2110 * X ^ 4 - 1866 * X ^ 5 + 738 * X ^ 6 - 104 * X ^ 7)) * hE - (2 * (4 - 62 * X + 386 * X ^ 2 - 1230 * X ^ 3 + 2110 * X ^ 4 - 1866 * X ^ 5 + 738 * X ^ 6 - 104 * X ^ 7) ^ 2 * derivative ℚ S) * hS + ((4 - 62 * X + 386 * X ^ 2 - 1230 * X ^ 3 + 2110 * X ^ 4 - 1866 * X ^ 5 + 738 * X ^ 6 - 104 * X ^ 7) ^ 2 * S) * h1
  have hT1 : (32 - 1072 * X + 16208 * X ^ 2 - 146080 * X ^ 3 + 873088 * X ^ 4 - 3641616 * X ^ 5 + 10860976 * X ^ 6 - 23342944 * X ^ 7 + 35975040 * X ^ 8 - 39102064 * X ^ 9 + 29132752 * X ^ 10 - 14276352 * X ^ 11 + 4341248 * X ^ 12 - 737280 * X ^ 13 + 53248 * X ^ 14) * derivative ℚ (derivative ℚ G) + (112 - 3456 * X + 47680 * X ^ 2 - 387712 * X ^ 3 + 2061840 * X ^ 4 - 7519936 * X ^ 5 + 19180288 * X ^ 6 - 34248000 * X ^ 7 + 42208816 * X ^ 8 - 34893760 * X ^ 9 + 18550752 * X ^ 10 - 6000256 * X ^ 11 + 1067520 * X ^ 12 - 79872 * X ^ 13) * derivative ℚ G + (-1072 + 32416 * X - 438240 * X ^ 2 + 3492352 * X ^ 3 - 18208080 * X ^ 4 + 65165856 * X ^ 5 - 163400608 * X ^ 6 + 287800320 * X ^ 7 - 351918576 * X ^ 8 + 291327520 * X ^ 9 - 157039872 * X ^ 10 + 52094976 * X ^ 11 - 9584640 * X ^ 12 + 745472 * X ^ 13) * derivative ℚ G + (-3456 + 95360 * X - 1163136 * X ^ 2 + 8247360 * X ^ 3 - 37599680 * X ^ 4 + 115081728 * X ^ 5 - 239736000 * X ^ 6 + 337670528 * X ^ 7 - 314043840 * X ^ 8 + 185507520 * X ^ 9 - 66002816 * X ^ 10 + 12810240 * X ^ 11 - 1038336 * X ^ 12) * G = (192 * X - 8928 * X ^ 2 + 165248 * X ^ 3 - 1692640 * X ^ 4 + 10902528 * X ^ 5 - 46906272 * X ^ 6 + 138528128 * X ^ 7 - 282573216 * X ^ 8 + 393769120 * X ^ 9 - 364563232 * X ^ 10 + 214101696 * X ^ 11 - 74503104 * X ^ 12 + 13687296 * X ^ 13 - 998400 * X ^ 14) := by
    have h := congrArg (derivative ℚ) hT0
    simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    simp only [map_ofNat] at h
    linear_combination h
  refine mul_left_cancel₀ (a := (32 - 1072 * X + 16208 * X ^ 2 - 146080 * X ^ 3 + 873088 * X ^ 4 - 3641616 * X ^ 5 + 10860976 * X ^ 6 - 23342944 * X ^ 7 + 35975040 * X ^ 8 - 39102064 * X ^ 9 + 29132752 * X ^ 10 - 14276352 * X ^ 11 + 4341248 * X ^ 12 - 737280 * X ^ 13 + 53248 * X ^ 14)) (fun z => by simpa [lit] using congrArg constantCoeff z) ?_
  linear_combination ((158592 * X - 2300396 * X ^ 2 + 15568830 * X ^ 3 - 46340794 * X ^ 4 + 53549268 * X ^ 5 - 15813720 * X ^ 6)) * hT0 + ((14681 * X ^ 2 + 14681 * X ^ 3 - 888761 * X ^ 4 + 3270446 * X ^ 5 - 3817006 * X ^ 6 + 1029912 * X ^ 7)) * hT1

end Aux_a165540

theorem OMA.solution : type_of% @OMA.S_oeis_a165540.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have hG : (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3 : ℚ⟦X⟧) * ((-2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5 + (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) * S) * (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3 : ℚ⟦X⟧)⁻¹) = -2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5 + (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) * S := by
    rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [Aux_a165540.lit, Aux_a165540.S_zero]), mul_one]
  have h := congrArg (coeff (m + 8)) (Aux_a165540.key _ hG)
  simp only [a]
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
  generalize (-2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5 + (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) * S) * (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3 : ℚ⟦X⟧)⁻¹ = G at h ⊢
  generalize hG2 : X ^ 2 * derivative ℚ (derivative ℚ G) = G2 at h
  have e2 : ∀ i, coeff i G2 = (i : ℚ) * ((i : ℚ) - 1) * coeff i G := fun i => by rw [← hG2]; exact Aux_a165540.t2 G i
  generalize hG1 : X * derivative ℚ G = G1 at h
  have e1 : ∀ i, coeff i G1 = (i : ℚ) * coeff i G := fun i => by rw [← hG1]; exact Aux_a165540.t1 G i
  simp [Aux_a165540.lit, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_X, coeff_one] at h
  simp only [e1, e2] at h
  push_cast at h ⊢
  linear_combination h
