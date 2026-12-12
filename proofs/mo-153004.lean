import OMAStatements.S_mo_153004

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_153004_Proof

private lemma part1 (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (OMA.S_mo_153004.green x y) (y / (Real.pi * (x^2 + y^2))) 0 := by
  have hpos : 0 < x^2 + y^2 := by positivity
  have hne : x^2 + y^2 ≠ 0 := ne_of_gt hpos
  have h1 : HasDerivAt (fun t : ℝ => x^2 + (y + t)^2) (2 * y) 0 := by
    have ha : HasDerivAt (fun t : ℝ => y + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add y
    have hb : HasDerivAt (fun t : ℝ => (y + t)^2) (2 * (y + 0)^(2 - 1) * 1) 0 := ha.pow 2
    have hc : HasDerivAt (fun t : ℝ => x^2 + (y + t)^2) (2 * (y + 0)^(2 - 1) * 1) 0 :=
      hb.const_add (x^2)
    convert hc using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ => x^2 + (y - t)^2) (-2 * y) 0 := by
    have ha : HasDerivAt (fun t : ℝ => y - t) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub y
    have hb : HasDerivAt (fun t : ℝ => (y - t)^2) (2 * (y - 0)^(2 - 1) * (-1)) 0 := ha.pow 2
    have hc : HasDerivAt (fun t : ℝ => x^2 + (y - t)^2) (2 * (y - 0)^(2 - 1) * (-1)) 0 :=
      hb.const_add (x^2)
    convert hc using 1
    ring
  have hlog1 : HasDerivAt (fun t : ℝ => Real.log (x^2 + (y + t)^2)) (2 * y / (x^2 + y^2)) 0 := by
    have h := h1.log (by simpa using hne)
    simpa using h
  have hlog2 : HasDerivAt (fun t : ℝ => Real.log (x^2 + (y - t)^2)) ((-2 * y) / (x^2 + y^2)) 0 := by
    have h := h2.log (by simpa using hne)
    simpa using h
  have hsub := (hlog1.sub hlog2).div_const (4 * Real.pi)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heq : (2 * y / (x ^ 2 + y ^ 2) - -2 * y / (x ^ 2 + y ^ 2)) / (4 * Real.pi) =
      y / (Real.pi * (x ^ 2 + y ^ 2)) := by
    field_simp [hne, hpi]
    ring
  rw [← heq]
  exact hsub

private lemma part2 :
    (∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ (univ : Set ℝ),
      ENNReal.ofReal (p.1 / (Real.pi * (p.2^2 + p.1^2)))) = ∞ := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hf_meas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (p.1 / (Real.pi * (p.2^2 + p.1^2)))) := by
    fun_prop
  rw [lintegral_prod _ hf_meas.aemeasurable]
  have hconst_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / Real.pi) :=
    ENNReal.ofReal_pos.mpr (div_pos one_pos Real.pi_pos)
  have hinner : ∀ y : ℝ, y ∈ Ioi (0 : ℝ) →
      ENNReal.ofReal (1 / Real.pi) ≤
      ∫⁻ x : ℝ in (univ : Set ℝ), ENNReal.ofReal (y / (Real.pi * (x^2 + y^2))) := by
    intro y hy
    rw [mem_Ioi] at hy
    rw [Measure.restrict_univ]
    calc ENNReal.ofReal (1 / Real.pi)
        = ENNReal.ofReal (1 / (2 * Real.pi * y)) * ENNReal.ofReal (2 * y) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            have hyne : y ≠ 0 := ne_of_gt hy
            field_simp [hpi, hyne]
      _ = ENNReal.ofReal (1 / (2 * Real.pi * y)) * volume (Icc (-y) y) := by
            rw [Real.volume_Icc]
            congr 2
            ring
      _ = ∫⁻ _ in Icc (-y) y, ENNReal.ofReal (1 / (2 * Real.pi * y)) := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Icc (-y) y, ENNReal.ofReal (y / (Real.pi * (x^2 + y^2))) := by
            apply setLIntegral_mono' measurableSet_Icc
            intro x hx
            apply ENNReal.ofReal_le_ofReal
            have hxsq : x^2 ≤ y^2 := by
              rw [mem_Icc] at hx
              nlinarith [hx.1, hx.2]
            have hden1 : 0 < Real.pi * (x^2 + y^2) := by positivity
            have hden2 : 0 < 2 * Real.pi * y := by positivity
            rw [div_le_div_iff₀ hden2 hden1]
            nlinarith [Real.pi_pos]
      _ ≤ ∫⁻ x, ENNReal.ofReal (y / (Real.pi * (x^2 + y^2))) :=
            setLIntegral_le_lintegral _ _
  have hge : ∫⁻ _ in Ioi (0 : ℝ), ENNReal.ofReal (1 / Real.pi) ≤
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in (univ : Set ℝ),
        ENNReal.ofReal (y / (Real.pi * (x^2 + y^2))) := by
    exact setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hinner)
  rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top (ne_of_gt hconst_pos)] at hge
  exact top_unique hge

private lemma main_proof :
    (∀ x y : ℝ, 0 < y →
      HasDerivAt (OMA.S_mo_153004.green x y) (y / (Real.pi * (x^2 + y^2))) 0) ∧
    (∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ (univ : Set ℝ),
      ENNReal.ofReal (p.1 / (Real.pi * (p.2^2 + p.1^2)))) = ∞ :=
  ⟨part1, part2⟩

end OMA.S_mo_153004_Proof

theorem OMA.solution : type_of% @OMA.S_mo_153004.main :=
  OMA.S_mo_153004_Proof.main_proof
