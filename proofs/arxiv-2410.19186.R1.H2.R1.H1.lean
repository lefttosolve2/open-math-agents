-- Credit: @longvvy
import OMAReductions.R_arxiv_2410_19186_R1_H2_R1

open Polynomial

private lemma dvd_denom_of_deriv_eq {N D S T : ℂ[X]}
    (hT : T ≠ 0) (hD : D ≠ 0) (hcop : IsCoprime S T)
    (hND : N * T ^ 2 = (S.derivative * T - S * T.derivative) * D) :
    T ∣ D := by
  classical
  refine (IsAlgClosed.splits T).dvd_of_roots_le_roots hT ?_
  rw [Multiset.le_iff_count]
  intro α
  rw [count_roots, count_roots]
  set m := rootMultiplicity α T
  by_cases hm0 : m = 0
  · rw [hm0]
    exact Nat.zero_le _
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  obtain ⟨U, hU⟩ := pow_rootMultiplicity_dvd T α
  change T = (X - C α) ^ m * U at hU
  have hU_ne : U ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hU
    exact hT hU
  have hX_ne : (X - C α : ℂ[X]) ≠ 0 := (monic_X_sub_C α).ne_zero
  have hnot_dvd_U : ¬ (X - C α) ∣ U := by
    intro hdvd
    have hdvd_succ : (X - C α) ^ (m + 1) ∣ T := by
      rcases hdvd with ⟨R, rfl⟩
      refine ⟨R, ?_⟩
      rw [hU, pow_succ]
      ring
    have := (le_rootMultiplicity_iff hT).mpr hdvd_succ
    omega
  have hU_eval : U.eval α ≠ 0 := fun hev => hnot_dvd_U (dvd_iff_isRoot.mpr hev)
  have hX_dvd_T : (X - C α) ∣ T := by
    rw [hU]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ hm0) U
  have hnot_dvd_S : ¬ (X - C α) ∣ S := by
    intro hdvd
    obtain ⟨a, b, hab⟩ := hcop
    have : (X - C α) ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hdvd a) (dvd_mul_of_dvd_right hX_dvd_T b)
    exact (irreducible_X_sub_C α).not_isUnit (isUnit_of_dvd_one this)
  have hS_eval : S.eval α ≠ 0 := fun hev => hnot_dvd_S (dvd_iff_isRoot.mpr hev)
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
  have hT_der : T.derivative =
      (X - C α) ^ (m - 1) * (C (m : ℂ) * U + (X - C α) * U.derivative) := by
    conv_lhs => rw [hU, derivative_mul, derivative_pow, derivative_X_sub_C, mul_one]
    rw [hm_eq]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [pow_succ]
    ring
  let V : ℂ[X] :=
    S.derivative * (X - C α) * U - S * (C (m : ℂ) * U + (X - C α) * U.derivative)
  have hnum_eq : S.derivative * T - S * T.derivative = (X - C α) ^ (m - 1) * V := by
    conv_lhs =>
      rw [hT_der]
      lhs; rw [hU, hm_eq, pow_succ]
    dsimp only [V]
    ring
  have hV_eval : V.eval α ≠ 0 := by
    simp only [V, eval_sub, eval_mul, eval_add, eval_X, eval_C, sub_self, mul_zero, zero_mul,
      zero_sub, add_zero, neg_ne_zero]
    exact mul_ne_zero hS_eval (mul_ne_zero (Nat.cast_ne_zero.mpr hm0) hU_eval)
  have hnot_dvd_V : ¬ (X - C α) ∣ V := by
    rw [dvd_iff_isRoot, IsRoot]
    exact hV_eval
  have hprod_eq : (X - C α) ^ (m - 1) * (N * (X - C α) ^ (m + 1) * U ^ 2) =
      (X - C α) ^ (m - 1) * (V * D) := by
    have hpow2 : (X - C α) ^ (2 * m) = (X - C α) ^ (m - 1) * (X - C α) ^ (m + 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc (X - C α) ^ (m - 1) * (N * (X - C α) ^ (m + 1) * U ^ 2)
        = N * ((X - C α) ^ (m - 1) * (X - C α) ^ (m + 1)) * U ^ 2 := by ring
      _ = N * (X - C α) ^ (2 * m) * U ^ 2 := by rw [hpow2]
      _ = N * ((X - C α) ^ m * U) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm m 2]; ring
      _ = N * T ^ 2 := by rw [← hU]
      _ = (S.derivative * T - S * T.derivative) * D := hND
      _ = (X - C α) ^ (m - 1) * (V * D) := by rw [hnum_eq]; ring
  have hcancel : N * (X - C α) ^ (m + 1) * U ^ 2 = V * D :=
    mul_left_cancel₀ (pow_ne_zero (m - 1) hX_ne) hprod_eq
  have hdvd_VD : (X - C α) ^ (m + 1) ∣ V * D :=
    ⟨N * U ^ 2, by rw [← hcancel]; ring⟩
  have hcop_XV : IsCoprime ((X - C α) ^ (m + 1)) V :=
    ((irreducible_X_sub_C α).coprime_iff_not_dvd.mpr hnot_dvd_V).pow_left
  have hdvd_D : (X - C α) ^ (m + 1) ∣ D := hcop_XV.dvd_of_dvd_mul_left hdvd_VD
  have hdvd_Dm : (X - C α) ^ m ∣ D := dvd_trans (pow_dvd_pow _ (Nat.le_succ m)) hdvd_D
  exact (le_rootMultiplicity_iff hD).mpr hdvd_Dm

theorem OMA.solution : OMA.R_arxiv_2410_19186_R1_H2_R1.H1 := by
  intro f P Q hQ hder
  let r : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q
  let S : ℂ[X] := r.num
  let T : ℂ[X] := r.denom
  have hT : T ≠ 0 := RatFunc.denom_ne_zero r
  have hcop : IsCoprime S T := RatFunc.isCoprime_num_denom r
  have hSQ : S * Q = P * T := (RatFunc.num_mul_eq_mul_denom_iff hQ).mpr rfl
  have hSQ_der : S.derivative * Q + S * Q.derivative = P.derivative * T + P * T.derivative := by
    have h := congr_arg Polynomial.derivative hSQ
    simpa only [derivative_mul] using h
  have hcross : (S.derivative * T - S * T.derivative) * Q ^ 2 =
      (P.derivative * Q - P * Q.derivative) * T ^ 2 := by
    linear_combination T * Q * hSQ_der + (-T * Q.derivative - T.derivative * Q) * hSQ
  have halg : algebraMap ℂ[X] (RatFunc ℂ) (S.derivative * T - S * T.derivative) *
      algebraMap ℂ[X] (RatFunc ℂ) (Q ^ 2) =
      f * algebraMap ℂ[X] (RatFunc ℂ) (T ^ 2) * algebraMap ℂ[X] (RatFunc ℂ) (Q ^ 2) := by
    calc algebraMap ℂ[X] (RatFunc ℂ) (S.derivative * T - S * T.derivative) *
          algebraMap ℂ[X] (RatFunc ℂ) (Q ^ 2)
        = algebraMap ℂ[X] (RatFunc ℂ) ((S.derivative * T - S * T.derivative) * Q ^ 2) := by
          rw [map_mul]
      _ = algebraMap ℂ[X] (RatFunc ℂ) ((P.derivative * Q - P * Q.derivative) * T ^ 2) := by
          rw [hcross]
      _ = algebraMap ℂ[X] (RatFunc ℂ) (P.derivative * Q - P * Q.derivative) *
          algebraMap ℂ[X] (RatFunc ℂ) (T ^ 2) := by rw [map_mul]
      _ = (f * algebraMap ℂ[X] (RatFunc ℂ) (Q ^ 2)) *
          algebraMap ℂ[X] (RatFunc ℂ) (T ^ 2) := by rw [hder]
      _ = f * algebraMap ℂ[X] (RatFunc ℂ) (T ^ 2) *
          algebraMap ℂ[X] (RatFunc ℂ) (Q ^ 2) := by ring
  have hQ2 : algebraMap ℂ[X] (RatFunc ℂ) (Q ^ 2) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hQ)
  have hf_eq : f = algebraMap ℂ[X] (RatFunc ℂ) (S.derivative * T - S * T.derivative) /
      algebraMap ℂ[X] (RatFunc ℂ) (T ^ 2) := by
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hT))]
    exact (mul_right_cancel₀ hQ2 halg).symm
  have hND : f.num * T ^ 2 = (S.derivative * T - S * T.derivative) * f.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff (pow_ne_zero 2 hT)).mpr hf_eq
  have hD : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  obtain ⟨W, hW_eq⟩ := dvd_denom_of_deriv_eq hT hD hcop hND
  have hW : W ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hW_eq
    exact hD hW_eq
  refine ⟨S * W, ?_, ?_⟩
  · by_cases hdeg : S.natDegree ≤ T.natDegree
    · calc (S * W).natDegree
          ≤ S.natDegree + W.natDegree := natDegree_mul_le
        _ ≤ T.natDegree + W.natDegree := Nat.add_le_add_right hdeg _
        _ = (T * W).natDegree := (natDegree_mul hT hW).symm
        _ = f.denom.natDegree := by rw [← hW_eq]
        _ ≤ max f.denom.natDegree (f.num.natDegree + 1) := le_max_left _ _
    · have hlt : T.natDegree < S.natDegree := Nat.lt_of_not_ge hdeg
      have hS_pos : 0 < S.natDegree := Nat.zero_lt_of_lt hlt
      have hS : S ≠ 0 := fun h0 => by simp [h0] at hS_pos
      set d := S.natDegree - 1 + T.natDegree
      have hcoeff_ST : (S.derivative * T - S * T.derivative).coeff d =
          ((S.natDegree : ℂ) - (T.natDegree : ℂ)) * S.leadingCoeff * T.leadingCoeff := by
        rw [coeff_sub, coeff_mul, coeff_mul]
        have h1 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d, S.derivative.coeff x.1 * T.coeff x.2 =
            (S.natDegree : ℂ) * S.leadingCoeff * T.leadingCoeff := by
          refine (Finset.sum_eq_single (S.natDegree - 1, T.natDegree) ?_ ?_).trans ?_
          · rintro ⟨a, b⟩ hab hne
            have hsum : a + b = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
            dsimp only [d] at hsum
            by_cases ha : S.natDegree - 1 < a
            · have : S.derivative.coeff a = 0 :=
                coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_derivative_le S) ha)
              simp [this]
            · have hb : T.natDegree < b := by
                by_contra hnb
                exact hne (Prod.ext (by omega) (by omega))
              have : T.coeff b = 0 := coeff_eq_zero_of_natDegree_lt hb
              simp [this]
          · intro hmem
            exfalso
            exact hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
          · rw [coeff_derivative, Nat.sub_add_cancel hS_pos]
            dsimp only
            rw [Nat.cast_sub hS_pos, Nat.cast_one, ← leadingCoeff, ← leadingCoeff]
            ring
        have h2 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d, S.coeff x.1 * T.derivative.coeff x.2 =
            (T.natDegree : ℂ) * S.leadingCoeff * T.leadingCoeff := by
          by_cases hT0 : T.natDegree = 0
          · have hTd0 : T.derivative = 0 := natDegree_eq_zero_iff_degree_le_zero.mp hT0 |> fun h =>
              eq_C_of_degree_le_zero h ▸ derivative_C
            simp [hT0, hTd0]
          · have hT_pos : 0 < T.natDegree := Nat.pos_of_ne_zero hT0
            have hd_eq : d = S.natDegree + (T.natDegree - 1) := by omega
            refine (Finset.sum_eq_single (S.natDegree, T.natDegree - 1) ?_ ?_).trans ?_
            · rintro ⟨a, b⟩ hab hne
              have hsum : a + b = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
              dsimp only [d] at hsum
              by_cases ha : S.natDegree < a
              · simp [coeff_eq_zero_of_natDegree_lt ha]
              · have hb : T.natDegree - 1 < b := by
                  by_contra hnb
                  exact hne (Prod.ext (by omega) (by omega))
                have : T.derivative.coeff b = 0 :=
                  coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_derivative_le T) hb)
                simp [this]
            · intro hmem
              exfalso
              exact hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr hd_eq.symm)
            · rw [coeff_derivative, Nat.sub_add_cancel hT_pos]
              dsimp only
              rw [Nat.cast_sub hT_pos, Nat.cast_one, ← leadingCoeff, ← leadingCoeff]
              ring
        rw [h1, h2]
        ring
      have hcoeff_ne : (S.derivative * T - S * T.derivative).coeff d ≠ 0 := by
        rw [hcoeff_ST]
        refine mul_ne_zero (mul_ne_zero ?_ (leadingCoeff_ne_zero.mpr hS)) (leadingCoeff_ne_zero.mpr hT)
        exact sub_ne_zero.mpr (Nat.cast_injective.ne hlt.ne')
      have hnum_ne : S.derivative * T - S * T.derivative ≠ 0 := fun h0 => by
        rw [h0, coeff_zero] at hcoeff_ne; exact hcoeff_ne rfl
      have hnum_deg_ge : d ≤ (S.derivative * T - S * T.derivative).natDegree :=
        le_natDegree_of_ne_zero hcoeff_ne
      have hnum_deg_le : (S.derivative * T - S * T.derivative).natDegree ≤ d := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact natDegree_mul_le.trans (Nat.add_le_add_right (natDegree_derivative_le S) _)
        · by_cases hT0 : T.natDegree = 0
          · have hTd0 : T.derivative = 0 := natDegree_eq_zero_iff_degree_le_zero.mp hT0 |> fun h =>
              eq_C_of_degree_le_zero h ▸ derivative_C
            simp [hTd0]
          · refine natDegree_mul_le.trans ?_
            have := natDegree_derivative_le T
            dsimp only [d]
            omega
      have hnum_deg : (S.derivative * T - S * T.derivative).natDegree = d :=
        le_antisymm hnum_deg_le hnum_deg_ge
      have hN_ne : f.num ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hND
        exact (mul_ne_zero hnum_ne hD) hND.symm
      have hdeg_eq := congr_arg Polynomial.natDegree hND
      rw [natDegree_mul hN_ne (pow_ne_zero 2 hT), natDegree_mul hnum_ne hD,
        natDegree_pow' (by simp [hT]), hnum_deg, hW_eq, natDegree_mul hT hW] at hdeg_eq
      have hSW_deg : S.natDegree + W.natDegree = f.num.natDegree + 1 := by
        dsimp only [d] at hdeg_eq
        omega
      calc (S * W).natDegree
          ≤ S.natDegree + W.natDegree := natDegree_mul_le
        _ = f.num.natDegree + 1 := hSW_deg
        _ ≤ max f.denom.natDegree (f.num.natDegree + 1) := le_max_right _ _
  · have hNT : f.num * T = (S.derivative * T - S * T.derivative) * W := by
      apply mul_right_cancel₀ hT
      calc f.num * T * T = f.num * T ^ 2 := by ring
        _ = (S.derivative * T - S * T.derivative) * f.denom := hND
        _ = (S.derivative * T - S * T.derivative) * W * T := by rw [hW_eq]; ring
    calc (S * W).derivative * f.denom - (S * W) * f.denom.derivative
        = (S.derivative * W + S * W.derivative) * (T * W) -
            (S * W) * (T.derivative * W + T * W.derivative) := by
          rw [hW_eq, derivative_mul, derivative_mul]
      _ = (S.derivative * T - S * T.derivative) * W * W := by ring
      _ = (f.num * T) * W := by rw [← hNT]
      _ = f.num * f.denom := by rw [hW_eq]; ring
