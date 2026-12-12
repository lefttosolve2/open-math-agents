import OMAStatements.S_mo_51343

open OMA.S_mo_51343
open MeasureTheory Set

namespace OMA.P_mo_51343

lemma alg (α s cs d cd : ℝ) (hα0 : 0 ≤ α) (hs0 : 0 ≤ s) (hscs : s ≤ cs) (hcs3 : cs ≤ 3)
    (hcs1 : 1 ≤ cs) (hdd : d ^ 2 = cd ^ 2 - 1) (hcd : 9 * α + 3 ≤ cd) :
    0 < (α * cs + (α + 2) * cd) ^ 2 - 4 ∧
      1 / 8 * ((α * cs + (α + 2) * cd) ^ 2 - 4) ≤ -(α ^ 2 * s ^ 2 - (α + 2) ^ 2 * d ^ 2) := by
  have hXK : 3 * (3 * α) + 3 * (α + 2) ≤ (α + 2) * cd := by
    nlinarith [mul_le_mul_of_nonneg_left hcd (by linarith : (0:ℝ) ≤ α + 2)]
  have hbd : (α + 2) ^ 2 * d ^ 2 = ((α + 2) * cd) ^ 2 - (α + 2) ^ 2 := by rw [hdd]; ring
  rw [hbd]
  generalize (α + 2) * cd = X at hXK ⊢
  have hX0 : 0 ≤ X := by linarith
  have hacs : α * cs ≤ 3 * α := by nlinarith
  have has : α * s ≤ 3 * α := by nlinarith
  have hacs0 : 0 ≤ α * cs := by positivity
  have has0 : 0 ≤ α * s := by positivity
  have hsq1 : (α * cs + X) ^ 2 ≤ (3 * α + X) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hsq2 : (α * s) ^ 2 ≤ (3 * α) ^ 2 := pow_le_pow_left₀ has0 has 2
  have hK0 : (0:ℝ) ≤ 3 * α := by linarith
  have hb0 : (0:ℝ) ≤ α + 2 := by linarith
  have hpoly : 9 * (3 * α) ^ 2 + 8 * (α + 2) ^ 2 ≤ 7 * X ^ 2 - 2 * (3 * α) * X := by
    nlinarith [mul_le_mul_of_nonneg_left hXK hX0, mul_le_mul_of_nonneg_left hXK hK0,
      mul_le_mul_of_nonneg_left hXK hb0, mul_nonneg hK0 hb0]
  have h6 : 6 ≤ α * cs + X := by linarith
  have hB : 0 < (α * cs + X) ^ 2 - 4 := by nlinarith
  refine ⟨hB, ?_⟩
  nlinarith [hsq1, hsq2, hpoly]

lemma key (x u v : ℝ) (h0 : 0 ≤ u + v) (h1 : u + v ≤ 1)
    (hD : 9 * (Real.cosh x - 1) + 3 ≤ Real.cosh (u - v)) :
    (1:ℝ) / 8 ≤ -kernel x (u, v) := by
  have hN : (Real.cosh x * Real.sinh u * Real.cosh v - Real.cosh u * Real.sinh v) *
      (Real.cosh x * Real.cosh u * Real.sinh v - Real.sinh u * Real.cosh v) =
      ((Real.cosh x - 1) ^ 2 * Real.sinh (u + v) ^ 2
        - (Real.cosh x + 1) ^ 2 * Real.sinh (u - v) ^ 2) / 4 := by
    rw [Real.sinh_add, Real.sinh_sub]; ring
  have hDn : (Real.cosh x * Real.cosh u * Real.cosh v - Real.sinh u * Real.sinh v) ^ 2 - 1 =
      (((Real.cosh x - 1) * Real.cosh (u + v) + (Real.cosh x + 1) * Real.cosh (u - v)) ^ 2
        - 4) / 4 := by
    rw [Real.cosh_add, Real.cosh_sub]; ring
  have hk : kernel x (u, v) = ((Real.cosh x - 1) ^ 2 * Real.sinh (u + v) ^ 2
        - (Real.cosh x + 1) ^ 2 * Real.sinh (u - v) ^ 2) /
      (((Real.cosh x - 1) * Real.cosh (u + v) + (Real.cosh x + 1) * Real.cosh (u - v)) ^ 2
        - 4) := by
    simp only [kernel]
    rw [hN, hDn]
    rw [div_div_div_cancel_right₀ (by norm_num : (4:ℝ) ≠ 0)]
  rw [hk]
  have hc : Real.cosh x + 1 = (Real.cosh x - 1) + 2 := by ring
  rw [hc]
  have hcs3 : Real.cosh (u + v) ≤ 3 := by
    have e1 : Real.exp (u + v) ≤ Real.exp 1 := Real.exp_le_exp.mpr h1
    have e2 : Real.exp (-(u + v)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    have e3 := Real.exp_one_lt_d9
    rw [Real.cosh_eq (u + v)]; linarith
  have hdd : Real.sinh (u - v) ^ 2 = Real.cosh (u - v) ^ 2 - 1 := by
    have := Real.cosh_sq (u - v); linarith
  have h := alg (Real.cosh x - 1) (Real.sinh (u + v)) (Real.cosh (u + v))
    (Real.sinh (u - v)) (Real.cosh (u - v)) (by linarith [Real.one_le_cosh x])
    (Real.sinh_nonneg_iff.mpr h0) (Real.sinh_lt_cosh _).le hcs3 (Real.one_le_cosh _) hdd
    (by linarith)
  rw [← neg_div, le_div_iff₀ h.1]
  exact h.2

end OMA.P_mo_51343

theorem OMA.solution : type_of% @OMA.S_mo_51343.main := by
  intro x
  have hstrip : ∀ y : ℝ, 0 < y →
      (∫⁻ p in strip y, ENNReal.ofReal (-kernel x p)) = ⊤ := by
    intro y hy
    have hδ : 0 < min y 1 := lt_min hy one_pos
    have hδ1 : min y 1 ≤ 1 := min_le_right y 1
    have hδy : min y 1 ≤ y := min_le_left y 1
    let T : Set (ℝ × ℝ) := {p | 9 * (Real.cosh x - 1) + 3 ≤ p.1 ∧ -p.1 ≤ p.2 ∧
      p.2 ≤ -p.1 + min y 1}
    have hTm : MeasurableSet T := by
      apply IsClosed.measurableSet
      exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst.neg continuous_snd).inter
          (isClosed_le continuous_snd (continuous_fst.neg.add continuous_const)))
    have hTs : T ⊆ strip y := by
      rintro ⟨u, v⟩ ⟨h1, h2, h3⟩
      simp only [strip, mem_setOf_eq]
      constructor <;> linarith
    have hbound : ∀ p ∈ T, ENNReal.ofReal (1 / 8) ≤ ENNReal.ofReal (-kernel x p) := by
      rintro ⟨u, v⟩ ⟨h1, h2, h3⟩
      apply ENNReal.ofReal_le_ofReal
      apply OMA.P_mo_51343.key
      · simp only at h2; linarith
      · simp only at h3; linarith
      · simp only at h1 h2 h3
        have e1 := Real.add_one_le_exp (u - v)
        have e2 := Real.exp_pos (-(u - v))
        rw [Real.cosh_eq (u - v)]; linarith
    have hvol : volume T = ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_apply hTm]
      apply eq_top_iff.mpr
      calc (⊤ : ENNReal) = ENNReal.ofReal (min y 1) *
            volume (Ici (9 * (Real.cosh x - 1) + 3)) := by
            rw [Real.volume_Ici, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hδ).ne']
        _ = ∫⁻ u, (Ici (9 * (Real.cosh x - 1) + 3)).indicator
              (fun _ => ENNReal.ofReal (min y 1)) u :=
            (lintegral_indicator_const measurableSet_Ici _).symm
        _ ≤ ∫⁻ u, volume (Prod.mk u ⁻¹' T) := by
            apply lintegral_mono
            intro u
            by_cases hu : u ∈ Ici (9 * (Real.cosh x - 1) + 3)
            · show _ ≤ volume (Prod.mk u ⁻¹' T)
              rw [indicator_of_mem hu]
              have hsl : Prod.mk u ⁻¹' T = Icc (-u) (-u + min y 1) := by
                ext v
                simp only [T, mem_preimage, mem_setOf_eq, mem_Icc]
                exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩
              rw [hsl, Real.volume_Icc]
              apply le_of_eq; congr 1; ring
            · simp [hu]
    apply eq_top_iff.mpr
    calc (⊤ : ENNReal) = ENNReal.ofReal (1 / 8) * volume T := by
          rw [hvol, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne']
      _ = ∫⁻ _ in T, ENNReal.ofReal (1 / 8) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ p in T, ENNReal.ofReal (-kernel x p) := setLIntegral_mono' hTm hbound
      _ ≤ _ := lintegral_mono_set hTs
  refine ⟨hstrip, ?_⟩
  apply eq_top_iff.mpr
  rw [← hstrip 1 one_pos]
  exact setLIntegral_le_lintegral _ _
