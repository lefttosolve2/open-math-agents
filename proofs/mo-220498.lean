import OMAStatements.S_mo_220498

import Mathlib

open OMA.S_mo_220498

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_220498.main := by
  intro E F _ _ _ _ _ _ j A u f hcont hu hA _hf hEq t h _hh
  let g : ℝ → F := fun s => j (u s)
  have hg : Continuous g := hcont
  have hdR (x : ℝ) :
      HasDerivAt (fun r : ℝ => ∫ s in (0 : ℝ)..r, g s) (g x) x := by
    exact intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 x) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hid : HasDerivAt (fun r : ℝ => r + h) 1 t := by
    simpa using (hasDerivAt_id t).add_const h
  have hdRh :
      HasDerivAt (fun r : ℝ => ∫ s in (0 : ℝ)..r + h, g s) (g (t + h)) t := by
    simpa [Function.comp_def] using (hdR (t + h)).scomp t hid
  have hdG :
      HasDerivAt
        (fun r : ℝ =>
          (∫ s in (0 : ℝ)..r + h, g s) - ∫ s in (0 : ℝ)..r, g s)
        (g (t + h) - g t) t :=
    hdRh.sub (hdR t)
  have hinterval (r : ℝ) :
      (∫ s in r..r + h, g s) =
        (∫ s in (0 : ℝ)..r + h, g s) - ∫ s in (0 : ℝ)..r, g s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 r) (hg.intervalIntegrable r (r + h))]
    abel
  have hmain :
      HasDerivAt (fun r : ℝ => h⁻¹ • (∫ s in r..r + h, g s))
        (h⁻¹ • (g (t + h) - g t)) t := by
    have hs := hdG.const_smul h⁻¹
    have hfun :
        (fun r : ℝ => h⁻¹ • (∫ s in r..r + h, g s)) =
          (fun r : ℝ =>
            h⁻¹ • ((∫ s in (0 : ℝ)..r + h, g s) -
              ∫ s in (0 : ℝ)..r, g s)) := by
      funext r
      rw [hinterval r]
    rw [hfun]
    exact hs
  have huAt :
      IntervalIntegrable (fun s => A t (u s)) volume t (t + h) := by
    constructor
    · exact (A t).integrable_comp (hu t (t + h)).1
    · exact (A t).integrable_comp (hu t (t + h)).2
  have hc :
      IntervalIntegrable (fun s => (A s - A t) (u s)) volume t (t + h) := by
    simpa only [sub_apply] using (hA t (t + h)).sub huAt
  have hmap :
      (∫ s in t..t + h, A t (u s)) = A t (∫ s in t..t + h, u s) :=
    (A t).intervalIntegral_comp_comm (hu t (t + h))
  have hsplit :
      (∫ s in t..t + h, A s (u s)) =
        A t (∫ s in t..t + h, u s) +
          ∫ s in t..t + h, (A s - A t) (u s) := by
    calc
      (∫ s in t..t + h, A s (u s)) =
          ∫ s in t..t + h, (A t (u s) + (A s - A t) (u s)) := by
        apply intervalIntegral.integral_congr
        intro s _hs
        simp only [sub_apply]
        abel
      _ = (∫ s in t..t + h, A t (u s)) +
          ∫ s in t..t + h, (A s - A t) (u s) :=
        intervalIntegral.integral_add huAt hc
      _ = A t (∫ s in t..t + h, u s) +
          ∫ s in t..t + h, (A s - A t) (u s) := by rw [hmap]
  have hval :
      h⁻¹ • (g (t + h) - g t) =
        h⁻¹ • (∫ s in t..t + h, f s) -
          A t (h⁻¹ • (∫ s in t..t + h, u s)) -
          h⁻¹ • (∫ s in t..t + h, (A s - A t) (u s)) := by
    dsimp only [g]
    rw [hEq t (t + h), hsplit, map_smul]
    simp only [smul_sub, smul_add]
    abel
  exact hval ▸ hmain
