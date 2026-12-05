import OMAStatements.S_mo_414824
import Mathlib

open MeasureTheory OMA.S_mo_414824

theorem OMA.solution : type_of% @OMA.S_mo_414824.main := by
  intro X Y _ _ _ _ _ _ μ _ s δ f k a hs hδ hf hfin hsep
  classical
  let u : X → (Fin k → ℝ) := fun x i => dist (f x) (a i)
  have hu : Measurable u := measurable_pi_lambda _ (fun i => (continuous_id.dist (continuous_const (y := a i))).measurable.comp hf)
  have hiso (x y : X) : dist (u x) (u y) = dist (f x) (f y) := by
    apply le_antisymm
    · apply (dist_pi_le_iff dist_nonneg).mpr
      intro i
      exact abs_dist_sub_le _ _ _
    · obtain ⟨i, hi⟩ := hfin y
      have h := dist_le_pi_dist (u x) (u y) i
      change dist (dist (f x) (a i)) (dist (f y) (a i)) ≤ _ at h
      simpa only [← hi, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using h
  let pick (z : Set.range u) : X := Classical.choose z.property
  have hpick (z : Set.range u) : u (pick z) = z := Classical.choose_spec z.property
  refine ⟨u, fun z => f (pick z), hu, ?_, hiso, ?_, ?_⟩
  · intro i
    let D := ∑ j : Fin k, dist (a j) (a i)
    have hD : 0 ≤ D := Finset.sum_nonneg (fun _ _ => dist_nonneg)
    have hb (x : X) : u x i ≤ D := by
      obtain ⟨j, hj⟩ := hfin x
      change dist (f x) (a i) ≤ _
      rw [hj]
      exact Finset.single_le_sum (fun j _ => dist_nonneg (x := a j) (y := a i)) (Finset.mem_univ j)
    have hn (x : X) : 0 ≤ u x i := dist_nonneg
    refine ⟨(integrable_const (μ := μ) D).mono' ((measurable_pi_apply i).comp hu).aestronglyMeasurable ?_, fun _ => D / δ ^ s, integrable_const _, fun _ => by positivity, ∅, measure_empty, ?_⟩
    · filter_upwards [] with x
      simpa [Real.norm_eq_abs, abs_of_nonneg (hn x)] using hb x
    · intro x _ y _
      change dist (u x i) (u y i) ≤ (D / δ ^ s + D / δ ^ s) * dist x y ^ s
      by_cases he : f x = f y
      · rw [show u x i = u y i by simp [u, he], dist_self]
        positivity
      · have hpow := Real.rpow_le_rpow hδ.le (hsep x y he) hs.le
        have hδs : 0 < δ ^ s := Real.rpow_pos_of_pos hδ _
        calc
          dist (u x i) (u y i) ≤ D := by
            rw [Real.dist_eq, abs_le]; constructor <;> linarith [hb x, hb y, hn x, hn y]
          _ = (D / δ ^ s) * δ ^ s := by field_simp
          _ ≤ (D / δ ^ s) * dist x y ^ s := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ D / δ ^ s by positivity) (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) s)]
  · apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [← hiso, hpick, hpick, NNReal.coe_one, one_mul]
    change dist (z : Fin k → ℝ) (w : Fin k → ℝ) ≤ dist (z : Fin k → ℝ) (w : Fin k → ℝ)
    exact le_rfl
  · intro x
    apply dist_eq_zero.mp
    rw [← hiso, hpick]
    exact dist_self _
