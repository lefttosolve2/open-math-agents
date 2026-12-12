import OMAStatements.S_mo_409488
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Filter MeasureTheory Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_409488.main := by
  intro p px pxx m pt hp hn hinf h0 hx ht hm hb
  have mass (t : ℝ) (h : 0 < t) : 0 ≤ m t := by
    apply setIntegral_nonneg measurableSet_Ioi
    exact fun x h' => (hn t h).2 x h'
  have ode (t : ℝ) (h : 0 < t) : HasDerivAt m (-(px t 0) / (1 + m t)^2) t := by
    obtain ⟨U,hU,b,ib,bnd⟩ := hb t h
    have hu := inter_mem hU (Ioi_mem_nhds h)
    have meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (p s) (volume.restrict (Ioi 0)) :=
      (eventually_gt_nhds h).mono fun s hs => (hp s hs).aestronglyMeasurable
    obtain ⟨ipt,dm⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := p) (F' := pt) hu meas (hp t h) (hm t h)
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hpos s hs => bnd s hs.1 x hpos)
      ib ((ae_restrict_mem measurableSet_Ioi).mono fun x hpos s hs => ht s hs.2 x hpos)
    let J := fun x => px t x / (1+m t)^2 - p t x
    have jc : ContinuousWithinAt J (Ici 0) 0 :=
      ((h0 t h).2.div_const _).sub (h0 t h).1.continuousWithinAt
    have jd (x : ℝ) (a : x ∈ Ioi (0 : ℝ)) : HasDerivAt J (pt t x) x :=
      (((hx t h x a).2).div_const _).sub (hx t h x a).1
    have jl : Tendsto J atTop (𝓝 0) := by
      simpa only [zero_div,sub_zero] using
        (((hinf t h).2.div_const ((1+m t)^2)).sub (hinf t h).1)
    have e := integral_Ioi_of_hasDerivAt_of_tendsto jc jd ipt jl
    simp only [J,(hn t h).1,sub_zero,zero_sub,neg_div] at e ⊢
    rw [e] at dm
    exact dm
  constructor
  · intro t h
    refine ⟨ode t h, ?_⟩
    have ne : 1 + m t ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one (mass t h)).ne'
    have cub := ((ode t h).const_add (1 : ℝ)).pow 3
    have eq : (3 : ℝ) * (1 + m t)^2 * (-(px t 0) / (1 + m t)^2) = -3 * px t 0 := by
      rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 ne)]
      ring
    norm_num only [Nat.cast_ofNat, Nat.reduceSub] at cub
    rw [eq] at cub
    exact cub
  · have diff : DifferentiableOn ℝ m (Ioi 0) :=
      fun x h => (ode x h).differentiableAt.differentiableWithinAt
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _) diff.continuousOn (diff.mono interior_subset)
    intro t ht'
    have h : 0 < t := interior_subset ht'
    have dr := (h0 t h).1.mono (Ioi_subset_Ici_self (a := 0))
    have sl := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp dr
    have pos : 0 ≤ px t 0 := by
      apply ge_of_tendsto sl
      filter_upwards [self_mem_nhdsWithin] with x hx'
      simp only [slope_def_field,(hn t h).1,sub_zero]
      exact div_nonneg ((hn t h).2 x hx') (le_of_lt hx')
    rw [(ode t h).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pos) (sq_nonneg _)
