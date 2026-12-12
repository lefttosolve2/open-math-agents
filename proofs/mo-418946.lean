import OMAStatements.S_mo_418946
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set OMA.S_mo_418946

private lemma undo (y : ℝ → ℝ) (hy : ∀ s < 1, ContinuousAt y s) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) : inverseIntegral (driver y) t = y t := by
  let F : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, y u
  have hd (x : ℝ) (hx : x ∈ uIcc 0 t) : HasDerivAt F (y x) x := by
    rw [uIcc_of_le ht] at hx
    have hl := hx.2.trans_lt ht'
    exact intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable_of_Icc hx.1 (fun s hs =>
        (hy s (hs.2.trans_lt hl)).continuousWithinAt))
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Iio hy x hl) (hy x hl)
  have he : (∫ s in (0 : ℝ)..t, driver y s / (1-s)^2) = F t / (1-t) - F 0 / (1-0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => F s / (1-s)) ?_ ?_
    · intro s hs
      have ne : 1-s ≠ 0 := sub_ne_zero.mpr
        (((uIcc_of_le ht ▸ hs : s ∈ Icc 0 t).2.trans_lt ht').ne')
      have d := (hd s hs).fun_div ((hasDerivAt_id' s).const_sub 1) ne
      convert! d using 1
      unfold driver F
      ring
    · apply ContinuousOn.intervalIntegrable
      intro s hs
      have lt : s < 1 := (uIcc_of_le ht ▸ hs : s ∈ Icc 0 t).2.trans_lt ht'
      have c : ContinuousAt (driver y) s :=
        ((continuousAt_const.sub continuousAt_id).mul (hy s lt)).add (hd s hs).continuousAt
      exact (c.div ((continuousAt_const.sub continuousAt_id).pow 2)
        (pow_ne_zero _ (sub_ne_zero.mpr lt.ne'))).continuousWithinAt
  have hz : F 0 = 0 := by simp [F]
  rw [inverseIntegral, he, hz, zero_div, sub_zero, driver]
  change ((1-t)*y t + F t)/(1-t) - F t/(1-t) = _
  have hn := sub_ne_zero.mpr ht'.ne'
  field_simp
  <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_418946.main := by
  intro y _ hy t ht
  have hn := sub_ne_zero.mpr ht.2.ne'
  have d : HasDerivAt clock (1 / (1-t)^2) t := by
    convert! (hasDerivAt_id' t).fun_div ((hasDerivAt_id' t).const_sub 1) hn using 1
    ring
  refine ⟨d, by rw [d.deriv]; field_simp, ?_⟩
  intro τ hτ s
  refine ⟨?_,undo y hy s (le_min ht.1 (by positivity)) ((min_le_left _ _).trans_lt ht.2)⟩
  have hpos : 0 < 1 + τ := by linarith
  have hp := sub_pos.mpr ht.2
  rcases le_total t (τ / (1+τ)) with h | h
  · have hh : clock t ≤ τ := (div_le_iff₀ hp).mpr (by nlinarith [(le_div_iff₀ hpos).mp h])
    simp [s,min_eq_left h,min_eq_left hh]
  · have hh : τ ≤ clock t := (le_div_iff₀ hp).mpr (by nlinarith [(div_le_iff₀ hpos).mp h])
    rw [min_eq_right hh]
    simp only [s,min_eq_right h,clock]
    rw [show 1 - τ/(1+τ) = 1/(1+τ) by field_simp; ring]
    field_simp
