import OMAStatements.S_mo_163465

open OMA.S_mo_163465
open MeasureTheory Set

private theorem integral_bound {P : Measure ℝ} (S : Set ℝ) (hs : MeasurableSet S)
    (idInt : Integrable (fun x : ℝ => x) P) (t c d : ℝ)
    (ht : 0 ≤ t) (hd : 0 < d^2)
    (sqInt : Integrable (fun x : ℝ => (x-c)^2) P)
    (pointwise : ∀ x ∈ S, d^2*x ≤ t*(x-c)^2) :
    (∫ x in S, x ∂P) ≤ t * secondAbout P c / d^2 := by
  calc
    (∫ x in S, x ∂P) ≤ ∫ x, (t/d^2) * (x-c)^2 ∂P := by
      rw [← integral_indicator hs]
      apply integral_mono_ae (idInt.indicator hs) (sqInt.const_mul _)
      filter_upwards [] with x
      by_cases hm : x ∈ S
      · rw [indicator_of_mem hm, div_mul_eq_mul_div]
        exact (le_div_iff₀ hd).mpr (by simpa only [mul_comm x (d^2)] using pointwise x hm)
      · rw [indicator_of_notMem hm]
        exact mul_nonneg (div_nonneg ht hd.le) (sq_nonneg _)
    _ = t * secondAbout P c / d^2 := by
      rw [integral_const_mul, div_mul_eq_mul_div, secondAbout]

theorem OMA.solution : type_of% @OMA.S_mo_163465.main := by
  intro P _ hnn hI hI2 hMean t ht
  have hIS (c : ℝ) : Integrable (fun x : ℝ => (x-c)^2) P := by
    have hEq : (fun x : ℝ => (x-c)^2) = fun x : ℝ => x^2 - (2*c)*x + c^2 := by
      funext x
      ring
    rw [hEq]
    exact (hI2.sub (hI.const_mul (2*c))).add (integrable_const (c^2))
  have hm0 : 0 ≤ mean P := hMean.le
  have htail0 : 0 ≤ ∫ x in Set.Ici t, x ∂P :=
    integral_nonneg_of_ae (ae_restrict_of_ae hnn)
  have htailLe : (∫ x in Set.Ici t, x ∂P) ≤ mean P :=
    integral_mono_measure Measure.restrict_le_self hnn hI
  refine ⟨⟨div_nonneg htail0 hm0, (div_le_iff₀ hMean).mpr (by simpa using htailLe)⟩, ?_, ?_⟩
  · intro a ha hat
    have hSq : 0 < (t-a)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt hat))
    have h := integral_bound (Ici t) measurableSet_Ici hI t a (t-a) ht hSq (hIS a) (by
      intro x hx
      have htx : t ≤ x := hx
      have hab : 0 ≤ t*x-a^2 := by
        nlinarith only [mul_nonneg ht (sub_nonneg.mpr htx),
          mul_nonneg (add_nonneg ht ha) (sub_nonneg.mpr hat.le)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr htx) hab])
    unfold tailShare
    calc
      _ ≤ (t * secondAbout P a / (t-a)^2) / mean P := div_le_div_of_nonneg_right h hm0
      _ = _ := by rw [div_div]
  · intro b htb
    have hSq : 0 < (b-t)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt htb))
    have h := integral_bound (Ici t)ᶜ measurableSet_Ici.compl hI t b (b-t) ht hSq (hIS b) (by
      intro x hx
      have hxt : x ≤ t := le_of_lt (by simpa only [compl_Ici, mem_Iio] using hx)
      have hsq : (b-t)^2 ≤ (x-b)^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hxt) (show 0 ≤ (b-x)+(b-t) by linarith)]
      exact (mul_le_mul_of_nonneg_left hxt hSq.le).trans (by
        simpa only [mul_comm ((b-t)^2) t] using mul_le_mul_of_nonneg_left hsq ht))
    rw [setIntegral_compl measurableSet_Ici hI] at h
    have hnorm := div_le_div_of_nonneg_right h hm0
    change (mean P - ∫ x in Ici t, x ∂P) / mean P ≤
      (t * secondAbout P b / (b-t)^2) / mean P at hnorm
    rw [sub_div, div_self hMean.ne', div_div] at hnorm
    unfold tailShare
    linarith only [hnorm]
