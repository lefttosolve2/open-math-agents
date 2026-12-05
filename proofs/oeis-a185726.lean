import OMAStatements.S_oeis_a185726

open Polynomial
open scoped Polynomial PowerSeries

namespace A185726

open OMA.S_oeis_a185726

-- ann 的幂级数展开(用 numeral 形式,ring 可闭合)
lemma ann_cast : (annihilator : PowerSeries ℚ) =
    (1 : PowerSeries ℚ) - 4 * PowerSeries.X + 6 * PowerSeries.X^2 - 4 * PowerSeries.X^3
    + PowerSeries.X^4 := by
  unfold annihilator
  simp only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
  ring

-- 通项公式
lemma coeff_ann_mul_F (F : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k ((annihilator : PowerSeries ℚ) * F) =
      (if 0 ≤ k then PowerSeries.coeff (k - 0) F else 0)
      - 4 * (if 1 ≤ k then PowerSeries.coeff (k - 1) F else 0)
      + 6 * (if 2 ≤ k then PowerSeries.coeff (k - 2) F else 0)
      - 4 * (if 3 ≤ k then PowerSeries.coeff (k - 3) F else 0)
      + (if 4 ≤ k then PowerSeries.coeff (k - 4) F else 0) := by
  rw [ann_cast]
  rw [show ((1 : PowerSeries ℚ) - 4 * PowerSeries.X + 6 * PowerSeries.X^2 - 4 * PowerSeries.X^3
        + PowerSeries.X^4 : PowerSeries ℚ) * F
      = 1 * F - 4 * (PowerSeries.X * F) + 6 * (PowerSeries.X^2 * F)
        - 4 * (PowerSeries.X^3 * F) + PowerSeries.X^4 * F by ring]
  simp only [map_add, map_sub]
  rw [show (1 : PowerSeries ℚ) * F = PowerSeries.C (1 : ℚ) * F by rfl]
  rw [show (4 : PowerSeries ℚ) * (PowerSeries.X * F) = PowerSeries.C (4 : ℚ) * (PowerSeries.X * F) by rfl]
  rw [show (6 : PowerSeries ℚ) * (PowerSeries.X^2 * F) = PowerSeries.C (6 : ℚ) * (PowerSeries.X^2 * F) by rfl]
  rw [show (4 : PowerSeries ℚ) * (PowerSeries.X^3 * F) = PowerSeries.C (4 : ℚ) * (PowerSeries.X^3 * F) by rfl]
  simp only [PowerSeries.coeff_C_mul]
  rw [show PowerSeries.X * F = PowerSeries.X ^ 1 * F by rw [pow_one]]
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  simp

lemma coeff_ann_mul_of_lt10 (F : PowerSeries ℚ) (hF : Matches F) {k : ℕ} (hk : k ≤ 8) :
    PowerSeries.coeff k ((annihilator : PowerSeries ℚ) * F) = [1,-1,2,0,0,0,0,0,0].getD k 0 := by
  rw [coeff_ann_mul_F]
  interval_cases k <;> norm_num [rowData, hF 0 (by norm_num), hF 1 (by norm_num),
    hF 2 (by norm_num), hF 3 (by norm_num), hF 4 (by norm_num), hF 5 (by norm_num),
    hF 6 (by norm_num), hF 7 (by norm_num), hF 8 (by norm_num)]

-- natDegree 链
lemma natDegree_ann : natDegree (annihilator : ℚ[X]) = 4 := by
  unfold annihilator
  have hpow : natDegree ((1 - X : ℚ[X]) ^ 4) = 4 * natDegree (1 - X : ℚ[X]) :=
    Polynomial.natDegree_pow (1 - X : ℚ[X]) 4
  have hlin : natDegree (1 - X : ℚ[X]) = 1 := by
    have hlt : natDegree (1 : ℚ[X]) < natDegree (-X : ℚ[X]) := by
      norm_num [Polynomial.natDegree_one, Polynomial.natDegree_neg, Polynomial.natDegree_X]
    rw [show (1 - X : ℚ[X]) = 1 + (-X) by rfl]
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt]
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]
  rw [hpow, hlin]

lemma natDegree_num : natDegree (numerator : ℚ[X]) = 4 := by
  unfold numerator
  have hlt : natDegree (1 : ℚ[X]) < natDegree (-(X^4 : ℚ[X])) := by
    norm_num [Polynomial.natDegree_one, Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
  rw [show (1 - X^4 : ℚ[X]) = 1 + (-(X^4)) by rfl]
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt]
  rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]

lemma natDegree_ann_mul_num : natDegree (annihilator * numerator : ℚ[X]) = 8 := by
  have hAnnNe : annihilator ≠ 0 := by
    intro h
    have hd : natDegree (annihilator : ℚ[X]) = 4 := natDegree_ann
    rw [h] at hd
    norm_num at hd
  have hNumNe : numerator ≠ 0 := by
    intro h
    have hd : natDegree (numerator : ℚ[X]) = 4 := natDegree_num
    rw [h] at hd
    norm_num at hd
  have hmul := Polynomial.natDegree_mul hAnnNe hNumNe
  rw [hmul, natDegree_ann, natDegree_num]

lemma natDegree_one_sub_X_add_two_X_sq : natDegree (1 - X + 2*X^2 : ℚ[X]) = 2 := by
  have h2 : natDegree (2 * X^2 : ℚ[X]) = 2 := by
    rw [show (2 * X^2 : ℚ[X]) = Polynomial.C 2 * X^2 by rfl]
    rw [Polynomial.natDegree_C_mul]
    · rw [Polynomial.natDegree_X_pow]
    · norm_num
  have h1 : natDegree (1 - X : ℚ[X]) = 1 := by
    have hlt : natDegree (1 : ℚ[X]) < natDegree (-X : ℚ[X]) := by
      norm_num [Polynomial.natDegree_one, Polynomial.natDegree_neg, Polynomial.natDegree_X]
    rw [show (1 - X : ℚ[X]) = 1 + (-X) by rfl]
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt]
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]
  have hlt2 : natDegree (1 - X : ℚ[X]) < natDegree (2 * X^2 : ℚ[X]) := by
    rw [h1, h2]
    norm_num
  rw [show (1 - X + 2*X^2 : ℚ[X]) = (1 - X : ℚ[X]) + 2*X^2 by ring]
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt2]
  rw [h2]

-- 除法恒等式
noncomputable def QQ : ℚ[X] := 217 - 202*X + 132*X^2 + 24*X^3 - 240*X^4 + 224*X^5 - 64*X^6
noncomputable def RR : ℚ[X] := -89 - 93*X

lemma hring_id : (128 : ℚ[X]) * (annihilator * numerator) = (1 - X + 2*X^2) * QQ + RR := by
  rw [QQ, RR]
  unfold annihilator numerator
  ring

lemma natDegree_RR : natDegree (RR : ℚ[X]) = 1 := by
  have hlt : natDegree (-89 : ℚ[X]) < natDegree (-(93*X : ℚ[X])) := by
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_neg]
    rw [show (89 : ℚ[X]) = Polynomial.C 89 by rfl]
    rw [Polynomial.natDegree_C]
    rw [show (93 * X : ℚ[X]) = Polynomial.C 93 * X by rfl]
    rw [Polynomial.natDegree_C_mul]
    · rw [Polynomial.natDegree_X]
      norm_num
    · norm_num
  rw [show (RR : ℚ[X]) = (-89 : ℚ[X]) + (-(93*X)) by rw [RR]; ring]
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt]
  rw [Polynomial.natDegree_neg]
  rw [show (93 * X : ℚ[X]) = Polynomial.C 93 * X by rfl]
  rw [Polynomial.natDegree_C_mul]
  · rw [Polynomial.natDegree_X]
  · norm_num

-- 主证明
theorem disproof_test : ¬ RowClaim := by
  intro hRow
  rcases hRow with ⟨F, D, S, hFmatch, hD, hS⟩
  have hSDseries : (S : PowerSeries ℚ) * (D : PowerSeries ℚ) =
      (annihilator : PowerSeries ℚ) * (numerator : PowerSeries ℚ) := by
    rw [← hS, mul_assoc, mul_comm F (D : PowerSeries ℚ), hD]
  have hSD : S * D = annihilator * numerator := by
    apply Polynomial.coe_inj.mp
    rw [Polynomial.coe_mul, Polynomial.coe_mul]
    exact hSDseries
  have hs_coeff : ∀ k, k ≤ 8 → Polynomial.coeff S k = [1,-1,2,0,0,0,0,0,0].getD k 0 := by
    intro k hk
    have h := congrArg (PowerSeries.coeff k) hS
    rw [Polynomial.coeff_coe] at h
    rw [coeff_ann_mul_of_lt10 F hFmatch hk] at h
    exact h.symm
  have hs0 : Polynomial.coeff S 0 = 1 := hs_coeff 0 (by norm_num)
  have hS_ne : S ≠ 0 := by
    intro hS0
    have hc : Polynomial.coeff S 0 = 0 := by rw [hS0]; simp
    have hbad : (1 : ℚ) = 0 := by rw [← hs0, hc]
    norm_num at hbad
  have hD_ne : D ≠ 0 := by
    intro hD0
    have hNcast0 : (numerator : PowerSeries ℚ) = 0 := by
      calc
        (numerator : PowerSeries ℚ) = (D : PowerSeries ℚ) * F := hD.symm
        _ = (0 : PowerSeries ℚ) * F := by rw [hD0]; simp
        _ = 0 := by simp
    have hN0 : numerator = 0 := Polynomial.coe_inj.mp hNcast0
    have hNumNe : numerator ≠ 0 := by
      intro h
      have hd : natDegree (numerator : ℚ[X]) = 4 := natDegree_num
      rw [h] at hd
      norm_num at hd
    exact hNumNe hN0
  have hDegS_le8 : natDegree S ≤ 8 := by
    have h1 : natDegree S + natDegree D = natDegree (S * D : ℚ[X]) :=
      (Polynomial.natDegree_mul hS_ne hD_ne).symm
    have h2 : natDegree (S * D : ℚ[X]) = 8 := by rw [hSD, natDegree_ann_mul_num]
    omega
  have hS_eq : S = 1 - X + 2*X^2 := by
    apply Polynomial.ext
    intro k
    by_cases hk : k ≤ 8
    · have hc : Polynomial.coeff S k = [1,-1,2,0,0,0,0,0,0].getD k 0 := hs_coeff k hk
      have hc2 : Polynomial.coeff (1 - X + 2*X^2 : ℚ[X]) k = [1,-1,2,0,0,0,0,0,0].getD k 0 := by
        interval_cases k <;> norm_num [Polynomial.coeff_sub, Polynomial.coeff_add,
          Polynomial.coeff_one, Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X]
      rw [hc, hc2]
    · have hleft : Polynomial.coeff S k = 0 :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mp hDegS_le8 k (by omega)
      have hright : Polynomial.coeff (1 - X + 2*X^2 : ℚ[X]) k = 0 := by
        have hd : natDegree (1 - X + 2*X^2 : ℚ[X]) ≤ 2 := le_of_eq natDegree_one_sub_X_add_two_X_sq
        exact Polynomial.natDegree_le_iff_coeff_eq_zero.mp hd k (by omega)
      rw [hleft, hright]
  let T : ℚ[X] := (128 : ℚ[X]) * D - QQ
  have hST : S * T = RR := by
    have h1 : (128 : ℚ[X]) * (S * D) = (128 : ℚ[X]) * (annihilator * numerator) := by
      rw [hSD]
    rw [hring_id] at h1
    dsimp [T]
    rw [show S * ((128 : ℚ[X]) * D - QQ) = (128 : ℚ[X]) * (S * D) - S * QQ by ring]
    rw [h1]
    rw [← hS_eq]
    ring
  have hRRne : RR ≠ 0 := by
    intro h
    have hd : natDegree (RR : ℚ[X]) = 1 := natDegree_RR
    rw [h] at hd
    norm_num at hd
  have hTzero : T = 0 → False := by
    intro hT0
    have hR0 : RR = 0 := by
      rw [← hST, hT0, mul_zero]
    exact hRRne hR0
  have hTne : T ≠ 0 → False := by
    intro hTne0
    have hdeg : natDegree (RR : ℚ[X]) = natDegree S + natDegree T := by
      have h1 := Polynomial.natDegree_mul hS_ne hTne0
      have h2 : natDegree (S * T : ℚ[X]) = natDegree (RR : ℚ[X]) :=
        congrArg (natDegree) hST
      rw [h1] at h2
      exact h2.symm
    have hDegS2 : natDegree S = 2 := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk2
        by_cases hk8 : k ≤ 8
        · have hc : Polynomial.coeff S k = [1,-1,2,0,0,0,0,0,0].getD k 0 := hs_coeff k hk8
          have : ([(1 : ℚ), -1, 2, 0, 0, 0, 0, 0, 0].getD k 0) = 0 := by
            interval_cases k <;> norm_num
          rw [hc]
          exact this
        · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mp hDegS_le8 k (by omega)
      · have hc : Polynomial.coeff S 2 = 2 := hs_coeff 2 (by norm_num)
        norm_num [hc]
    rw [natDegree_RR, hDegS2] at hdeg
    omega
  by_cases hT0 : T = 0
  · exact hTzero hT0
  · exact hTne hT0

end A185726

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a185726.main) := by
  intro h
  exact A185726.disproof_test h
