import OMAStatements.S_arxiv_2412_02666
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_02666.main := by
  intro x y hxy hgap I J
  set δ := y - x with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ < 1 := hgap
  have toIoo : ∀ (f : ℝ → ℝ) (a b : ℝ), a ≤ b →
      ∫ u in a..b, f u = ∫ u in Set.Ioo a b, f u := by
    intro f a b hab
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  let j : ℝ → ℝ := fun u => |u - Int.fract (δ + u)|
  let k : ℝ → ℝ := fun t => |Int.fract t - Int.fract (t + δ)|
  have hjm : Measurable j :=
    continuous_abs.measurable.comp
      (measurable_id.sub (measurable_fract.comp (measurable_const.add measurable_id)))
  have hjint : ∀ a b : ℝ, IntervalIntegrable j MeasureTheory.volume a b := by
    intro a b
    refine IntervalIntegrable.mono_fun (f := fun u => |u| + 1)
      ((continuous_abs.add continuous_const).intervalIntegrable a b)
      hjm.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    simp only [j, Real.norm_eq_abs, abs_abs]
    have h1 := Int.fract_nonneg (δ + u)
    have h2 := Int.fract_lt_one (δ + u)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |u| + 1)]
    calc |u - Int.fract (δ + u)| ≤ |u| + |Int.fract (δ + u)| := abs_sub _ _
      _ ≤ |u| + 1 := by rw [abs_of_nonneg h1]; linarith
  have hJ1 : ∫ u in (0 : ℝ)..(1 - δ), j u = (1 - δ) * δ := by
    rw [toIoo _ _ _ (by linarith), MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      (g := fun _ => δ) (fun u hu => ?_), ← toIoo _ _ _ (by linarith),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    simp only [j]
    rw [Int.fract_eq_self.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    rw [show u - (δ + u) = -δ by ring, abs_neg, abs_of_pos hδ0]
  have hJ2 : ∫ u in (1 - δ)..1, j u = δ * (1 - δ) := by
    rw [toIoo _ _ _ (by linarith), MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      (g := fun _ => 1 - δ) (fun u hu => ?_), ← toIoo _ _ _ (by linarith),
      intervalIntegral.integral_const, smul_eq_mul]
    · ring
    simp only [j]
    have hf : Int.fract (δ + u) = δ + u - 1 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith [hu.1], by linarith [hu.2], 1, by push_cast; ring⟩
    rw [hf, show u - (δ + u - 1) = 1 - δ by ring, abs_of_pos (by linarith)]
  have hJ : J = 2 * δ * (1 - δ) := by
    show ∫ u in (0 : ℝ)..1, |u - Int.fract (y - x + u)| = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hjint 0 (1 - δ)) (hjint (1 - δ) 1),
      hJ1, hJ2]
    ring
  have hkper : Function.Periodic k 1 := by
    intro t
    simp only [k]
    rw [Int.fract_add_one, show t + 1 + δ = (t + δ) + 1 by ring, Int.fract_add_one]
  have hkj : ∫ t in (0 : ℝ)..1, k t = J := by
    show _ = ∫ u in (0 : ℝ)..1, |u - Int.fract (y - x + u)|
    rw [toIoo _ _ _ zero_le_one, toIoo _ _ _ zero_le_one]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    simp only [k]
    rw [Int.fract_eq_self.2 ⟨ht.1.le, ht.2⟩, add_comm t δ]
  have hIk : I = ∫ t in (0 : ℝ)..1, k t := by
    show ∫ u in (0 : ℝ)..1, |Int.fract (x - u) - Int.fract (y - u)| = _
    have e : (fun u => |Int.fract (x - u) - Int.fract (y - u)|) = fun u => k (x - u) := by
      funext u
      simp only [k]
      rw [show x - u + δ = y - u by rw [hδ]; ring]
    rw [show (∫ u in (0 : ℝ)..1, |Int.fract (x - u) - Int.fract (y - u)|) =
      ∫ u in (0 : ℝ)..1, k (x - u) from by rw [e]]
    rw [intervalIntegral.integral_comp_sub_left]
    have hp := hkper.intervalIntegral_add_eq (x - 1) 0
    rw [sub_add_cancel, zero_add] at hp
    rw [sub_zero, hp]
  refine ⟨hIk.trans hkj, hJ, ?_⟩
  rw [hIk, hkj, hJ]
  nlinarith
