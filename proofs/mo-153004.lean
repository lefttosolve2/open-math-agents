import OMAStatements.S_mo_153004

open OMA.S_mo_153004
open MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_153004.main := by
  constructor
  · intro x y hy
    unfold green
    have hpos : x^2 + y^2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => Real.log (x^2 + (y + t)^2))
        (2*y/(x^2+y^2)) 0 := by
      have hinner : HasDerivAt (fun t : ℝ => x^2 + (y + t)^2) (2*y) 0 := by
        have h := ((hasDerivAt_id (0:ℝ)).const_add y).pow 2
        simpa using h.const_add (x^2)
      have hpos' : x^2 + (y + 0)^2 ≠ 0 := by simpa using hpos
      have hcomp := (Real.hasDerivAt_log hpos').comp 0 hinner
      simpa [Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hcomp
    have h2 : HasDerivAt (fun t : ℝ => Real.log (x^2 + (y - t)^2))
        (-(2*y)/(x^2+y^2)) 0 := by
      have hinner : HasDerivAt (fun t : ℝ => x^2 + (y - t)^2) (-(2*y)) 0 := by
        have h := ((hasDerivAt_id (0:ℝ)).const_sub y).pow 2
        simpa using h.const_add (x^2)
      have hpos' : x^2 + (y - 0)^2 ≠ 0 := by simpa using hpos
      have hcomp := (Real.hasDerivAt_log hpos').comp 0 hinner
      simpa [Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hcomp
    have h := (h1.sub h2).div_const (4 * Real.pi)
    have hderiv : (2*y/(x^2+y^2) - -(2*y)/(x^2+y^2)) / (4 * Real.pi)
        = y / (Real.pi * (x^2+y^2)) := by
      field_simp
      ring
    simpa [hderiv] using h
  · let F : ℝ × ℝ → ℝ≥0∞ :=
      fun p => ENNReal.ofReal (p.1 / (Real.pi * (p.2^2 + p.1^2)))
    have F_measurable : Measurable F := by
      unfold F
      fun_prop
    let s : Set (ℝ × ℝ) := {p | 1 < p.1 ∧ |p.2| ≤ p.1}
    have hs : MeasurableSet s := by
      unfold s
      measurability
    have hinner_bound : ∀ x : ℝ, x ∈ Ioi (1:ℝ) →
        ENNReal.ofReal (1 / Real.pi) ≤ ∫⁻ y : ℝ, (s.indicator F) (x,y) := by
      intro x hx
      have hx1 : 1 < x := hx
      have hxpos : 0 < x := by linarith
      have heq : (∫⁻ y : ℝ, (s.indicator F) (x,y)) =
          ∫⁻ y : ℝ in Icc (-x) x, F (x,y) := by
        rw [← lintegral_indicator measurableSet_Icc]
        apply lintegral_congr
        intro y
        by_cases hy : y ∈ Icc (-x) x
        · have hmem : (x,y) ∈ s := by
            unfold s
            exact ⟨hx, abs_le.mpr (mem_Icc.mp hy)⟩
          simp [Set.indicator_of_mem, hmem, hy]
        · have hnot : (x,y) ∉ s := by
            unfold s
            intro h
            exact hy (mem_Icc.mpr (abs_le.mp h.2))
          simp [Set.indicator_of_notMem, hnot, hy]
      rw [heq]
      have hconst : (∫⁻ y : ℝ in Icc (-x) x,
          ENNReal.ofReal (1 / (2 * Real.pi * x))) ≤
          ∫⁻ y : ℝ in Icc (-x) x, F (x,y) := by
        refine setLIntegral_mono' measurableSet_Icc ?_
        intro y hy
        unfold F
        apply ENNReal.ofReal_le_ofReal
        have hy2 : y^2 ≤ x^2 := sq_le_sq' (mem_Icc.mp hy).1 (mem_Icc.mp hy).2
        have hden1 : 0 < 2 * Real.pi * x := by positivity
        have hden2 : 0 < Real.pi * (y^2 + x^2) := by positivity
        rw [div_le_div_iff₀ hden1 hden2]
        have hmul : Real.pi * y^2 ≤ Real.pi * x^2 :=
          mul_le_mul_of_nonneg_left hy2 Real.pi_pos.le
        nlinarith
      calc
        ENNReal.ofReal (1 / Real.pi)
            = ENNReal.ofReal (1 / (2 * Real.pi * x)) * ENNReal.ofReal (x - (-x)) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                field_simp
                ring
        _ = ENNReal.ofReal (1 / (2 * Real.pi * x)) * volume (Icc (-x) x) := by
                rw [Real.volume_Icc]
        _ = ∫⁻ y : ℝ in Icc (-x) x,
              ENNReal.ofReal (1 / (2 * Real.pi * x)) := by
                rw [setLIntegral_const]
        _ ≤ _ := hconst
    have houter : (∫⁻ x : ℝ in Ioi (1:ℝ), ENNReal.ofReal (1 / Real.pi)) ≤
        ∫⁻ x : ℝ, ∫⁻ y : ℝ, (s.indicator F) (x,y) := by
      calc
        (∫⁻ x : ℝ in Ioi (1:ℝ), ENNReal.ofReal (1 / Real.pi))
            = ∫⁻ x : ℝ, (Ioi (1:ℝ)).indicator
                (fun _ => ENNReal.ofReal (1 / Real.pi)) x := by
                  rw [lintegral_indicator measurableSet_Ioi]
        _ ≤ ∫⁻ x : ℝ, ∫⁻ y : ℝ, (s.indicator F) (x,y) := by
                apply lintegral_mono
                intro x
                by_cases hx : x ∈ Ioi (1:ℝ)
                · simpa [Set.indicator_of_mem, hx] using hinner_bound x hx
                · simp [Set.indicator_of_notMem, hx]
    have hconst_top : (∫⁻ x : ℝ in Ioi (1:ℝ),
        ENNReal.ofReal (1 / Real.pi)) = ∞ := by
      rw [setLIntegral_const, Real.volume_Ioi]
      exact ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))
    have hsubset_top : (∫⁻ p : ℝ × ℝ in s, F p) = ∞ := by
      have hind : (∫⁻ p : ℝ × ℝ in s, F p) =
          ∫⁻ p : ℝ × ℝ, s.indicator F p := by
        rw [lintegral_indicator hs]
      rw [hind]
      have hmeas : AEMeasurable (s.indicator F) (volume.prod volume) :=
        (F_measurable.indicator hs).aemeasurable
      change (∫⁻ p : ℝ × ℝ, s.indicator F p ∂(volume.prod volume)) = ∞
      rw [lintegral_prod (s.indicator F) hmeas]
      exact eq_top_iff.mpr (hconst_top.ge.trans houter)
    have hsub : s ⊆ Ioi (0:ℝ) ×ˢ (univ : Set ℝ) := by
      intro p hp
      have hp' : 1 < p.1 ∧ |p.2| ≤ p.1 := by simpa [s] using hp
      exact ⟨zero_lt_one.trans hp'.1, trivial⟩
    have hmono : (∫⁻ p : ℝ × ℝ in s, F p) ≤
        ∫⁻ p : ℝ × ℝ in Ioi (0:ℝ) ×ˢ (univ : Set ℝ), F p :=
      lintegral_mono_set hsub
    exact top_le_iff.mp (hsubset_top.ge.trans hmono)
