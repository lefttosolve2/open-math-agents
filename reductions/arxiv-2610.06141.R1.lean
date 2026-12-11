import OMAStatements.S_arxiv_2610_06141

-- Reduction arxiv-2610.06141.R1 of Projection Constants and Banach-Mazur Distance in Codimension Two
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2610_06141_R1

open OMA.S_arxiv_2610_06141
open scoped BigOperators

private theorem signed_abs (x : ℝ) : (if x < 0 then -1 else 1) * x = |x| := by
  by_cases h : x < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (le_of_not_gt h)]

private theorem row_apply {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}
    (P : (Fin N → ℝ) →L[ℝ] V) (x : Fin N → ℝ) (k : Fin N) :
    (P x : Fin N → ℝ) k = ∑ j, x j * (P (Pi.single j 1) : Fin N → ℝ) k := by
  have hx : (∑ j, x j • (Pi.single j 1 : Fin N → ℝ)) = x := by
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji.symm]
    · simp
  conv_lhs => rw [← hx]
  simp [map_sum, map_smul, Finset.sum_apply]

/-- The disjoint column groups from Section 3 of Deregowska and Lewandowska, arXiv:2610.06141. -/
def H1 : Prop :=
  ∀ (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)), V ≠ ⊥ →
    ∀ P : (Fin N → ℝ) →L[ℝ] V, (∀ v : V, P (v : Fin N → ℝ) = v) →
      ‖P‖ < 4 / 3 →
      ∃ (A : Fin (Module.finrank ℝ V) → Finset (Fin N))
        (k : Fin (Module.finrank ℝ V) → Fin N),
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
        ∀ i, k i ∈ A i ∧
          2 - ‖P‖ ≤ ∑ j ∈ A i, |(P (Pi.single j 1) : Fin N → ℝ) (k i)|

/-- Attainment of the projection norm infimum in finite dimension. -/
def H2 : Prop :=
  ∀ (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)),
    ∃ P : (Fin N → ℝ) →L[ℝ] V,
      (∀ v : V, P (v : Fin N → ℝ) = v) ∧ ‖P‖ = projectionConstant V

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_06141.main := by
  classical
  intro h1 h2 N V hV
  dsimp only
  intro hsmall
  obtain ⟨P, hP, hnorm⟩ := h2 N V
  rw [← hnorm] at hsmall ⊢
  obtain ⟨A, k, hdisj, hA⟩ := h1 N V hV P hP hsmall
  let I := Fin (Module.finrank ℝ V)
  let s (i : I) (j : Fin N) : ℝ :=
    if j ∈ A i then (if (P (Pi.single j 1) : Fin N → ℝ) (k i) < 0 then -1 else 1) else 0
  let q (i : I) : V := P (s i)
  let F : (I → ℝ) →ₗ[ℝ] V :=
    { toFun := fun a => ∑ i, a i • q i
      map_add' := by intro a b; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro c a; simp [mul_smul, Finset.smul_sum] }
  have hdiag (i : I) : 2 - ‖P‖ ≤ (q i : Fin N → ℝ) (k i) := by
    rw [show q i = P (s i) from rfl, row_apply P]
    refine (hA i).2.trans_eq ?_
    conv_lhs =>
      rw [show A i = Finset.univ.filter (· ∈ A i) by ext j; simp, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ A i
    · simp only [s, if_pos hj, signed_abs]
    · simp only [s, if_neg hj, zero_mul]
  have hF_apply (a : I → ℝ) (j : Fin N) :
      (F a : Fin N → ℝ) j = ∑ i, a i * (q i : Fin N → ℝ) j := by
    change ((∑ i, a i • q i : V) : Fin N → ℝ) j = _
    simp [Finset.sum_apply]
  have hupper (a : I → ℝ) : ‖F a‖ ≤ ‖P‖ * ‖a‖ := by
    have hF : F a = P (∑ i, a i • s i) := by
      change (∑ i, a i • P (s i)) = _
      simp [map_sum, map_smul]
    rw [hF]
    apply (P.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2
    intro j
    rw [Finset.sum_apply]
    by_cases h : ∃ i : I, j ∈ A i
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single i]
      · change ‖a i * s i j‖ ≤ ‖a‖
        by_cases hs : (P (Pi.single j 1) : Fin N → ℝ) (k i) < 0 <;>
          simpa [s, hi, hs] using norm_le_pi_norm a i
      · intro l _ hli
        have hlj : j ∉ A l := fun hj => Finset.disjoint_left.mp (hdisj l i hli) hj hi
        simp [s, hlj]
      · simp
    · have hz (i : I) : s i j = 0 := by
        have hj : j ∉ A i := fun hi => h ⟨i, hi⟩
        simp [s, hj]
      simp [hz]
  have hrows (j : Fin N) : ∑ i, |(q i : Fin N → ℝ) j| ≤ ‖P‖ := by
    let b (i : I) : ℝ := if (q i : Fin N → ℝ) j < 0 then -1 else 1
    have hb : ‖b‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      dsimp [b]
      split <;> simp
    have hrow : (F b : Fin N → ℝ) j = ∑ i, |(q i : Fin N → ℝ) j| := by
      simp only [hF_apply, b, signed_abs]
    calc
      ∑ i, |(q i : Fin N → ℝ) j| = (F b : Fin N → ℝ) j := hrow.symm
      _ ≤ ‖(F b : Fin N → ℝ) j‖ := le_abs_self _
      _ ≤ ‖F b‖ := norm_le_pi_norm _ _
      _ ≤ ‖P‖ * ‖b‖ := hupper b
      _ ≤ ‖P‖ := by simpa using mul_le_mul_of_nonneg_left hb (norm_nonneg P)
  have hpos : 0 < 4 - 3 * ‖P‖ := by linarith
  have hdiagpos : 0 < 2 - ‖P‖ := by linarith
  have hlower (a : I → ℝ) : (4 - 3 * ‖P‖) * ‖a‖ ≤ ‖F a‖ := by
    have hcoord (i : I) : (2 - ‖P‖) * ‖a i‖ ≤ ‖F a‖ + (2 * ‖P‖ - 2) * ‖a‖ := by
      let c (l : I) : ℝ := (q l : Fin N → ℝ) (k i)
      let t := Finset.univ.erase i
      have hc : 2 - ‖P‖ ≤ c i := hdiag i
      have hcpos : 0 ≤ c i := hdiagpos.le.trans hc
      have hsum : (∑ l ∈ t, |c l|) ≤ 2 * ‖P‖ - 2 := by
        have hh := hrows (k i)
        change (∑ l, |c l|) ≤ ‖P‖ at hh
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), abs_of_nonneg hcpos] at hh
        linarith
      have heval : (F a : Fin N → ℝ) (k i) = (∑ l ∈ t, a l * c l) + a i * c i := by
        rw [hF_apply]
        exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
      have htail : ‖∑ l ∈ t, a l * c l‖ ≤ (2 * ‖P‖ - 2) * ‖a‖ := by
        calc
          ‖∑ l ∈ t, a l * c l‖ ≤ ∑ l ∈ t, ‖a l * c l‖ := norm_sum_le _ _
          _ ≤ ∑ l ∈ t, |c l| * ‖a‖ := by
            apply Finset.sum_le_sum
            intro l _
            rw [norm_mul, Real.norm_eq_abs (c l), mul_comm]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm a l) (abs_nonneg _)
          _ = (∑ l ∈ t, |c l|) * ‖a‖ := (Finset.sum_mul ..).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
      calc
        (2 - ‖P‖) * ‖a i‖ ≤ c i * ‖a i‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
        _ = ‖a i * c i‖ := by rw [norm_mul, Real.norm_eq_abs (c i), abs_of_nonneg hcpos, mul_comm]
        _ = ‖(F a : Fin N → ℝ) (k i) - ∑ l ∈ t, a l * c l‖ := by rw [heval, add_sub_cancel_left]
        _ ≤ ‖(F a : Fin N → ℝ) (k i)‖ + ‖∑ l ∈ t, a l * c l‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add (norm_le_pi_norm _ _) htail
    have hr (i : I) : ‖a i‖ ≤ (‖F a‖ + (2 * ‖P‖ - 2) * ‖a‖) / (2 - ‖P‖) := by
      apply (le_div_iff₀ hdiagpos).2
      simpa only [mul_comm ‖a i‖] using hcoord i
    have hz : 0 ≤ (‖F a‖ + (2 * ‖P‖ - 2) * ‖a‖) / (2 - ‖P‖) := by
      by_cases hI : Nonempty I
      · exact (norm_nonneg _).trans (hr (Classical.choice hI))
      · let _ : IsEmpty I := not_nonempty_iff.mp hI
        have ha : a = 0 := Subsingleton.elim _ _
        simp [ha]
    have ha := (le_div_iff₀ hdiagpos).1 ((pi_norm_le_iff_of_nonneg hz).2 hr)
    linarith
  have hf : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    have hz := hlower a
    rw [ha, norm_zero] at hz
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hz hpos)
  let E := (F.linearEquivOfInjective hf (Module.finrank_fin_fun (R := ℝ))).toContinuousLinearEquiv
  have hE (a : I → ℝ) : E a = F a := rfl
  have hEi : ‖E.symm.toContinuousLinearMap‖ ≤ (4 - 3 * ‖P‖)⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hpos.le)
    intro v
    change ‖E.symm v‖ ≤ _
    rw [← div_eq_inv_mul, le_div_iff₀ hpos]
    simpa only [mul_comm ‖E.symm v‖, ← hE, E.apply_symm_apply] using hlower (E.symm v)
  have hEf : ‖E.toContinuousLinearMap‖ ≤ ‖P‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P)
    intro a
    change ‖E a‖ ≤ _
    simpa only [hE] using hupper a
  calc
    distanceToSupSpace V ≤ ‖E.symm.toContinuousLinearMap‖ * ‖E.toContinuousLinearMap‖ := by
      apply csInf_le
      · exact ⟨0, fun r ⟨T, hT⟩ => hT ▸
          mul_nonneg (norm_nonneg T.toContinuousLinearMap) (norm_nonneg T.symm.toContinuousLinearMap)⟩
      · exact ⟨E.symm, rfl⟩
    _ ≤ (4 - 3 * ‖P‖)⁻¹ * ‖P‖ :=
      mul_le_mul hEi hEf (norm_nonneg E.toContinuousLinearMap) (inv_nonneg.mpr hpos.le)
    _ = ‖P‖ / (4 - 3 * ‖P‖) := (div_eq_inv_mul _ _).symm

end OMA.R_arxiv_2610_06141_R1
