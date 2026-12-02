import OMAReductions.R_oeis_a361826_R1
import Mathlib

open Real Set
open scoped Topology

/-- On an interval to the right of `1` where cosine is positive, the logarithm of
`cos x / √x` is strictly concave. -/
private lemma strictConcaveOn_log_cos_sub_half_log {a b : ℝ} (ha : 1 < a)
    (hcos : ∀ x ∈ Ioo a b, 0 < cos x) :
    StrictConcaveOn ℝ (Ioo a b) (fun x => log (cos x) - log x / 2) := by
  let g (x : ℝ) := log (cos x) - log x / 2
  let g' (x : ℝ) := -tan x - x⁻¹ / 2
  have hx1 (x : ℝ) (hx : x ∈ Ioo a b) : 1 < x := ha.trans hx.1
  have hg (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt g (g' x) x := by
    have hx0 := zero_lt_one.trans (hx1 x hx)
    simpa [g, g', Real.tan_eq_sin_div_cos, neg_div] using
      ((Real.hasDerivAt_cos x).log (hcos x hx).ne').fun_sub
        ((Real.hasDerivAt_log hx0.ne').div_const 2)
  change StrictConcaveOn ℝ (Ioo a b) g
  refine strictConcaveOn_of_deriv2_neg' (convex_Ioo a b)
    (fun x hx => (hg x hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have hx0 := zero_lt_one.trans (hx1 x hx)
  have hcx := hcos x hx
  have hderiv := ((Real.hasDerivAt_tan hcx.ne').neg).fun_sub
    ((hasDerivAt_inv hx0.ne').div_const 2)
  change HasDerivAt g' (-(1 / cos x ^ 2) - (-(x ^ 2)⁻¹) / 2) x at hderiv
  have heq : deriv g =ᶠ[𝓝 x] g' :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => (hg y hy).deriv
  rw [Function.iterate_succ_apply', Function.iterate_one,
    (hderiv.congr_of_eventuallyEq heq).deriv]
  have hsec : 1 ≤ 1 / cos x ^ 2 := by
    apply (one_le_div (pow_pos hcx 2)).2
    simpa using pow_le_pow_left₀ hcx.le (Real.cos_le_one x) 2
  have hinv : (x ^ 2)⁻¹ ≤ 1 := by
    apply (inv_le_one₀ (pow_pos hx0 2)).2
    simpa using pow_le_pow_left₀ zero_le_one (hx1 x hx).le 2
  linarith

theorem OMA.solution : OMA.R_oeis_a361826_R1.H1 := by
  intro n k hn hk hcentre
  let c : ℝ := 2 * π * k
  let a := c - π / 2
  let b := c + π / 2
  let f (x : ℝ) := (n : ℝ) * cos x - sqrt x
  let roots : Set ℝ := {x : ℝ | 0 ≤ x ∧ (n : ℝ) * cos x = sqrt x} ∩ Icc a b
  change roots.ncard = 2
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : 1 < a := by
    have hc : 2 * π ≤ c := le_mul_of_one_le_right (by positivity) hkR
    dsimp [a]
    linarith [Real.pi_gt_three]
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hac : a < c := sub_lt_self _ (by positivity)
  have hcb : c < b := lt_add_of_pos_right _ (by positivity)
  have hcos_add (t : ℝ) : cos (t + c) = cos t := by
    simp [c, mul_comm (2 * π)]
  have hcos_a : cos a = 0 := by
    simpa [a, sub_eq_add_neg, add_comm] using hcos_add (-(π / 2))
  have hcos_b : cos b = 0 := by
    simpa [b, add_comm] using hcos_add (π / 2)
  have hcos_c : cos c = 1 := by simpa using hcos_add 0
  have hcos_pos (x : ℝ) (hx : x ∈ Ioo a b) : 0 < cos x := by
    change c - π / 2 < x ∧ x < c + π / 2 at hx
    have hx' : x - c ∈ Ioo (-(π / 2)) (π / 2) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [← sub_add_cancel x c, hcos_add]
    exact Real.cos_pos_of_mem_Ioo hx'
  have hfcont : Continuous f := (continuous_const.mul continuous_cos).sub continuous_sqrt
  have hfa : f a < 0 := by simpa [f, hcos_a] using Real.sqrt_pos.2 ha0
  have hfb : f b < 0 := by
    simpa [f, hcos_b] using Real.sqrt_pos.2 (ha0.trans (hac.trans hcb))
  have hfc : 0 < f c := by
    have hlt : sqrt c < (n : ℝ) := (Real.sqrt_lt' hnR).2 hcentre
    simpa only [f, hcos_c, mul_one, sub_pos] using hlt
  obtain ⟨u, hu, huz⟩ :=
    intermediate_value_Ioo hac.le hfcont.continuousOn (show (0 : ℝ) ∈ Ioo (f a) (f c) from
      ⟨hfa, hfc⟩)
  obtain ⟨v, hv, hvz⟩ :=
    intermediate_value_Ioo' hcb.le hfcont.continuousOn (show (0 : ℝ) ∈ Ioo (f b) (f c) from
      ⟨hfb, hfc⟩)
  have huv : u < v := hu.2.trans hv.1
  have hu' : u ∈ Ioo a b := ⟨hu.1, hu.2.trans hcb⟩
  have hv' : v ∈ Ioo a b := ⟨hac.trans hv.1, hv.2⟩
  have hmem {x : ℝ} : x ∈ roots ↔ x ∈ Ioo a b ∧ f x = 0 := by
    constructor
    · rintro ⟨⟨_, hx⟩, hax, hxb⟩
      have hz : f x = 0 := sub_eq_zero.mpr hx
      refine ⟨⟨lt_of_le_of_ne hax ?_, lt_of_le_of_ne hxb ?_⟩, hz⟩
      · rintro rfl
        exact hfa.ne hz
      · rintro rfl
        exact hfb.ne hz
    · rintro ⟨hx, hz⟩
      exact ⟨⟨(ha0.trans hx.1).le, sub_eq_zero.mp hz⟩, hx.1.le, hx.2.le⟩
  have huRoot : u ∈ roots := hmem.mpr ⟨hu', huz⟩
  have hvRoot : v ∈ roots := hmem.mpr ⟨hv', hvz⟩
  let g (x : ℝ) := log (cos x) - log x / 2
  have hconc : StrictConcaveOn ℝ (Ioo a b) g :=
    strictConcaveOn_log_cos_sub_half_log ha hcos_pos
  have hlevel {x : ℝ} (hx : x ∈ Ioo a b) (hz : f x = 0) : g x = -log (n : ℝ) := by
    have hlog := congrArg log (sub_eq_zero.mp hz : (n : ℝ) * cos x = sqrt x)
    rw [Real.log_mul hnR.ne' (hcos_pos x hx).ne', Real.log_sqrt (ha0.trans hx.1).le] at hlog
    dsimp [g]
    linarith
  -- The middle of three roots would lie strictly above their common level.
  have hnoThree {x y z : ℝ} (hx : x ∈ roots) (hy : y ∈ roots) (hz : z ∈ roots)
      (hxy : x < y) (hyz : y < z) : False := by
    obtain ⟨hx', hx0⟩ := hmem.mp hx
    obtain ⟨hy', hy0⟩ := hmem.mp hy
    obtain ⟨hz', hz0⟩ := hmem.mp hz
    have hseg : y ∈ openSegment ℝ x z := by
      rw [openSegment_eq_Ioo (hxy.trans hyz)]
      exact ⟨hxy, hyz⟩
    have hlt := hconc.lt_on_openSegment hx' hz' (hxy.trans hyz).ne hseg
    rw [hlevel hx' hx0, hlevel hy' hy0, hlevel hz' hz0, min_self] at hlt
    exact lt_irrefl _ hlt
  refine Set.ncard_eq_two.mpr ⟨u, v, huv.ne, ?_⟩
  ext x
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    rcases lt_trichotomy x u with hxu | rfl | hux
    · exact (hnoThree hx huRoot hvRoot hxu huv).elim
    · exact Or.inl rfl
    · rcases lt_trichotomy x v with hxv | rfl | hvx
      · exact (hnoThree huRoot hx hvRoot hux hxv).elim
      · exact Or.inr rfl
      · exact (hnoThree huRoot hvRoot hx huv hvx).elim
  · rintro (rfl | rfl)
    · exact huRoot
    · exact hvRoot
