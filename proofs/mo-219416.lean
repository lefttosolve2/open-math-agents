import OMAStatements.S_mo_219416

open MeasureTheory intervalIntegral Filter Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_219416.main := by
  let G (s t : ℝ) := min s t - s*t - s*(1-s)^2 + s*(1-s)*(1-2*s)*t
  refine ⟨G,fun _ _ => rfl,?_,?_⟩
  · intro f hf hf0 hf1 hdf0 hdf1 s hs
    have hd : ContDiff ℝ 1 (deriv f) := hf.deriv' (n := 1)
    have hd' (t : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
      (hd.differentiable (by simp) t).hasDerivAt
    have hdd : Continuous (deriv (deriv f)) := hd.continuous_deriv_one
    have hdf (t : ℝ) : HasDerivAt f (deriv f t) t :=
      (hf.differentiable (by norm_num) t).hasDerivAt
    have hcalc (a b c d : ℝ) :
        ∫ t in a..b, (c*t+d)*(-deriv (deriv f) t) =
          (-(c*b+d)*deriv f b+c*f b)-(-(c*a+d)*deriv f a+c*f a) := by
      apply integral_eq_sub_of_hasDerivAt
      · intro t _
        have h := (((((hasDerivAt_id t).const_mul c).add_const d).neg).mul (hd' t)).add
          ((hdf t).const_mul c)
        have e : -c*deriv f t + (-(c*t+d))*deriv (deriv f) t + c*deriv f t =
            (c*t+d)*(-deriv (deriv f) t) := by ring
        have H : HasDerivAt (fun y => -(c*y+d)*deriv f y+c*f y)
            (-c*deriv f t + (-(c*t+d))*deriv (deriv f) t + c*deriv f t) t := by
          change HasDerivAt (fun y => -(c*y+d)*deriv f y+c*f y)
            (-(c*1)*deriv f t+(-(c*t+d))*deriv (deriv f) t+c*deriv f t) t at h
          simpa only [mul_one] using h
        exact e ▸ H
      · apply Continuous.intervalIntegrable
        exact ((continuous_const.mul continuous_id).add continuous_const).mul hdd.neg
    let c := -s+s*(1-s)*(1-2*s)
    let d := -s*(1-s)^2
    have hi : Continuous (fun t : ℝ => G s t * -deriv (deriv f) t) := by
      unfold G
      fun_prop
    rw [← integral_add_adjacent_intervals (hi.intervalIntegrable 0 s) (hi.intervalIntegrable s 1)]
    have h₁ : ∫ t in (0:ℝ)..s, G s t * (-deriv (deriv f) t) =
        ∫ t in (0:ℝ)..s, ((c+1)*t+d)*(-deriv (deriv f) t) := by
      apply integral_congr
      intro t ht
      rw [uIcc_of_le hs.1] at ht
      dsimp [G,c,d]
      rw [min_eq_right ht.2]
      ring
    have h₂ : ∫ t in s..(1:ℝ), G s t * (-deriv (deriv f) t) =
        ∫ t in s..(1:ℝ), (c*t+(s+d))*(-deriv (deriv f) t) := by
      apply integral_congr
      intro t ht
      rw [uIcc_of_le hs.2] at ht
      dsimp [G,c,d]
      rw [min_eq_left ht.1]
      ring
    rw [h₁,h₂,hcalc,hcalc,hf0,hf1,hdf0,hdf1]
    ring
  · intro t ht
    let Q (s : ℝ) := -s+(2-3*t)*s^2+(2*t-1)*s^3
    have hG (s : ℝ) : G s t = min s t+Q s := by dsimp [G,Q]; ring
    have hQ (s : ℝ) : HasDerivAt Q (-1+(2-3*t)*(2*s)+(2*t-1)*(3*s^2)) s := by
      have H := (((hasDerivAt_id s).neg).add (((hasDerivAt_id s).pow 2).const_mul (2-3*t))).add
        (((hasDerivAt_id s).pow 3).const_mul (2*t-1))
      change HasDerivAt Q (-1+(2-3*t)*((2:ℝ)*s^1*1)+(2*t-1)*((3:ℝ)*s^2*1)) s at H
      simpa only [pow_one,mul_one] using H
    refine ⟨by simp [G,ht.1.le],by simp [G,ht.2.le],?_,?_⟩
    · have h₀ : HasDerivAt (fun s => s+Q s) 0 0 := by
        change HasDerivAt (id+Q) 0 0
        simpa using (hasDerivAt_id (0:ℝ)).add (hQ 0)
      apply HasDerivAt.hasDerivWithinAt (h₀.congr_of_eventuallyEq ?_)
      filter_upwards [Iio_mem_nhds ht.1] with s hs
      rw [hG,min_eq_left (le_of_lt hs)]
    · have h₁ : HasDerivAt (fun s => t+Q s) 0 1 := by
        have he : -1+(2-3*t)*(2*1)+(2*t-1)*(3*(1:ℝ)^2) = 0 := by ring
        rw [← he]
        exact (hQ 1).const_add t
      apply HasDerivAt.hasDerivWithinAt (h₁.congr_of_eventuallyEq ?_)
      filter_upwards [Ioi_mem_nhds ht.2] with s hs
      rw [hG,min_eq_right (le_of_lt hs)]
