import OMAStatements.S_arxiv_2601_00727

namespace OMA.P_arxiv_2601_00727

open OMA.S_arxiv_2601_00727

/-! ### Part 1: Trigonometric bounds for h = tan ((pi - alpha) / 2) / 2 -/

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hderiv : ∀ t, HasDerivAt f (-Real.sin t + t) t := by
    intro t
    have h1 := Real.hasDerivAt_cos t
    have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
      rw [show (-t : ℝ) = 0 - 2 * t / 2 by ring]
      exact (hasDerivAt_const t (1 : ℝ)).sub (hp.div_const 2)
    rw [show (-Real.sin t + t : ℝ) = -Real.sin t - (-t) by ring]
    exact h1.sub h2
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hderiv t).differentiableAt.continuousAt).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      linarith [Real.sin_le ht0]
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  simp only [f, Real.cos_zero] at h0
  linarith

private lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hderiv : ∀ t, HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t := by
    intro t
    have h1 := Real.hasDerivAt_sin t
    have hp : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
      simpa using (hasDerivAt_pow 3 t)
    have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := by
      rw [show (1 - t ^ 2 / 2 : ℝ) = 1 - 3 * t ^ 2 / 6 by ring]
      exact (hasDerivAt_id t).sub (hp.div_const 6)
    exact h1.sub h2
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hderiv t).differentiableAt.continuousAt).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      linarith [one_sub_sq_div_two_le_cos ht0]
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  simp only [f, Real.sin_zero] at h0
  linarith

private lemma cos_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hderiv : ∀ t, HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := by
    intro t
    have h1 := Real.hasDerivAt_cos t
    have hp2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have hp4 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * t ^ 3) t := by
      simpa using (hasDerivAt_pow 4 t)
    have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24) (-t + t ^ 3 / 6) t := by
      rw [show (-t + t ^ 3 / 6 : ℝ) = 0 - 2 * t / 2 + 4 * t ^ 3 / 24 by ring]
      exact ((hasDerivAt_const t (1 : ℝ)).sub (hp2.div_const 2)).add (hp4.div_const 24)
    rw [show (Real.sin t - (t - t ^ 3 / 6) : ℝ) = (-t + t ^ 3 / 6) - (-Real.sin t) by ring]
    exact h2.sub h1
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hderiv t).differentiableAt.continuousAt).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      linarith [sub_cube_div_six_le_sin ht0]
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  simp only [f, Real.cos_zero] at h0
  linarith

private lemma sin_le_quintic {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hderiv : ∀ t, HasDerivAt f ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := by
    intro t
    have h1 := Real.hasDerivAt_sin t
    have hp3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
      simpa using (hasDerivAt_pow 3 t)
    have hp5 : HasDerivAt (fun s : ℝ => s ^ 5) (5 * t ^ 4) t := by
      simpa using (hasDerivAt_pow 5 t)
    have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120)
        (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
      rw [show (1 - t ^ 2 / 2 + t ^ 4 / 24 : ℝ) = 1 - 3 * t ^ 2 / 6 + 5 * t ^ 4 / 120 by ring]
      exact ((hasDerivAt_id t).sub (hp3.div_const 6)).add (hp5.div_const 120)
    exact h2.sub h1
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hderiv t).differentiableAt.continuousAt).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      linarith [cos_le_quartic ht0]
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  simp only [f, Real.sin_zero] at h0
  linarith

private lemma sextic_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hderiv : ∀ t, HasDerivAt f ((t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) t := by
    intro t
    have h1 := Real.hasDerivAt_cos t
    have hp2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have hp4 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * t ^ 3) t := by
      simpa using (hasDerivAt_pow 4 t)
    have hp6 : HasDerivAt (fun s : ℝ => s ^ 6) (6 * t ^ 5) t := by
      simpa using (hasDerivAt_pow 6 t)
    have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
        (-t + t ^ 3 / 6 - t ^ 5 / 120) t := by
      rw [show (-t + t ^ 3 / 6 - t ^ 5 / 120 : ℝ) =
          0 - 2 * t / 2 + 4 * t ^ 3 / 24 - 6 * t ^ 5 / 720 by ring]
      exact (((hasDerivAt_const t (1 : ℝ)).sub (hp2.div_const 2)).add
        (hp4.div_const 24)).sub (hp6.div_const 720)
    rw [show ((t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t : ℝ) =
        -Real.sin t - (-t + t ^ 3 / 6 - t ^ 5 / 120) by ring]
    exact h1.sub h2
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hderiv t).differentiableAt.continuousAt).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      linarith [sin_le_quintic ht0]
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  simp only [f, Real.cos_zero] at h0
  linarith

private lemma h_bounds {α : ℝ}
    (hα1 : (98195 : ℝ) / 1000 * Real.pi / 180 ≤ α)
    (hα2 : α ≤ 108 * Real.pi / 180) :
    (9 : ℝ) / 25 ≤ Real.tan ((Real.pi - α) / 2) / 2 ∧
      Real.tan ((Real.pi - α) / 2) / 2 ≤ 87 / 200 := by
  set θ := (Real.pi - α) / 2
  have hpi1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hθlo : (0.6283 : ℝ) ≤ θ := by
    dsimp [θ]; linarith
  have hθhi : θ ≤ (0.714 : ℝ) := by
    dsimp [θ]; linarith
  have hmem_lo : (0.6283 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith
  have hmem_hi : (0.714 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith
  have hmem_θ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith
  have htan_lo : Real.tan 0.6283 ≤ Real.tan θ :=
    Real.strictMonoOn_tan.monotoneOn hmem_lo hmem_θ hθlo
  have htan_hi : Real.tan θ ≤ Real.tan 0.714 :=
    Real.strictMonoOn_tan.monotoneOn hmem_θ hmem_hi hθhi
  have h1 : (18 : ℝ) / 25 ≤ Real.tan 0.6283 := by
    rw [Real.tan_eq_sin_div_cos]
    have hcos_pos : 0 < Real.cos 0.6283 := by
      have := one_sub_sq_div_two_le_cos (x := (0.6283 : ℝ)) (by norm_num)
      linarith
    have hcos_ub := cos_le_quartic (x := (0.6283 : ℝ)) (by norm_num)
    have hsin_lb := sub_cube_div_six_le_sin (x := (0.6283 : ℝ)) (by norm_num)
    rw [le_div_iff₀ hcos_pos]
    linarith
  have h2 : Real.tan 0.714 ≤ (87 : ℝ) / 100 := by
    rw [Real.tan_eq_sin_div_cos]
    have hcos_lb := sextic_le_cos (x := (0.714 : ℝ)) (by norm_num)
    have hcos_pos : 0 < Real.cos 0.714 := by linarith
    have hsin_ub := sin_le_quintic (x := (0.714 : ℝ)) (by norm_num)
    rw [div_le_iff₀ hcos_pos]
    linarith
  constructor <;> linarith

/-! ### Part 2: The invariant hexagon H and affine maps T1, T2, R -/

private structure InHull (z : ℂ) : Prop where
  h0 : -z.im ≤ 11 / 20
  h1 : 7 * z.re - 8 * z.im ≤ 881 / 100
  h2 : 7 * z.re + 8 * z.im ≤ 219 / 25
  h3 : z.im ≤ 1 / 4
  h4 : -7 * z.re - z.im ≤ 173 / 100
  h5 : -7 * z.re - 8 * z.im ≤ 97 / 25

private lemma zero_inHull : InHull 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num

private lemma one_inHull : InHull 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num

private lemma convex_comb_le {t s x y c : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t + s = 1)
    (hx : x ≤ c) (hy : y ≤ c) : t * x + s * y ≤ c := by
  have h1 := mul_le_mul_of_nonneg_left hx ht
  have h2 := mul_le_mul_of_nonneg_left hy hs
  have h3 : t * c + s * c = c := by rw [← add_mul, hts, one_mul]
  linarith

private lemma segment_inHull {a b z : ℂ} (ha : InHull a) (hb : InHull b)
    (hz : z ∈ segment ℝ a b) : InHull z := by
  rcases hz with ⟨t, s, ht, hs, hts, rfl⟩
  have hre : (t • a + s • b).re = t * a.re + s * b.re := by simp
  have him : (t • a + s • b).im = t * a.im + s * b.im := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hre, him]
  · calc -(t * a.im + s * b.im) = t * (-a.im) + s * (-b.im) := by ring
      _ ≤ 11 / 20 := convex_comb_le ht hs hts ha.h0 hb.h0
  · calc 7 * (t * a.re + s * b.re) - 8 * (t * a.im + s * b.im) =
          t * (7 * a.re - 8 * a.im) + s * (7 * b.re - 8 * b.im) := by ring
      _ ≤ 881 / 100 := convex_comb_le ht hs hts ha.h1 hb.h1
  · calc 7 * (t * a.re + s * b.re) + 8 * (t * a.im + s * b.im) =
          t * (7 * a.re + 8 * a.im) + s * (7 * b.re + 8 * b.im) := by ring
      _ ≤ 219 / 25 := convex_comb_le ht hs hts ha.h2 hb.h2
  · exact convex_comb_le ht hs hts ha.h3 hb.h3
  · calc -7 * (t * a.re + s * b.re) - (t * a.im + s * b.im) =
          t * (-7 * a.re - a.im) + s * (-7 * b.re - b.im) := by ring
      _ ≤ 173 / 100 := convex_comb_le ht hs hts ha.h4 hb.h4
  · calc -7 * (t * a.re + s * b.re) - 8 * (t * a.im + s * b.im) =
          t * (-7 * a.re - 8 * a.im) + s * (-7 * b.re - 8 * b.im) := by ring
      _ ≤ 97 / 25 := convex_comb_le ht hs hts ha.h5 hb.h5

private lemma linear_le_of_vertices (u v M : ℝ) {z : ℂ} (hz : InHull z)
    (hv0 : u * (63 / 100) + v * (-11 / 20) ≤ M)
    (hv1 : u * (13 / 175) + v * (-11 / 20) ≤ M)
    (hv2 : u * (251 / 200) + v * (-1 / 320) ≤ M)
    (hv3 : u * (169 / 175) + v * (1 / 4) ≤ M)
    (hv4 : u * (-99 / 350) + v * (1 / 4) ≤ M)
    (hv5 : u * (-249 / 1225) + v * (-43 / 140) ≤ M) :
    u * z.re + v * z.im ≤ M := by
  have h0 := hz.h0; have h1 := hz.h1; have h2 := hz.h2
  have h3 := hz.h3; have h4 := hz.h4; have h5 := hz.h5
  by_cases hu : 0 ≤ u
  · by_cases h8p : 8 * u + 7 * v ≤ 0
    · have ha : 0 ≤ (-8 * u - 7 * v) / 7 := by linarith
      have hb : 0 ≤ u / 7 := by linarith
      have m1 := mul_le_mul_of_nonneg_left h0 ha
      have m2 := mul_le_mul_of_nonneg_left h1 hb
      have hid1 : u * z.re + v * z.im =
          ((-8 * u - 7 * v) / 7) * (-z.im) + (u / 7) * (7 * z.re - 8 * z.im) := by ring
      have hid2 : ((-8 * u - 7 * v) / 7) * (11 / 20) + (u / 7) * (881 / 100) =
          u * (63 / 100) + v * (-11 / 20) := by ring
      linarith
    · by_cases h8m : 0 ≤ 8 * u - 7 * v
      · have ha : 0 ≤ (8 * u - 7 * v) / 112 := by linarith
        have hb : 0 ≤ (8 * u + 7 * v) / 112 := by linarith
        have m1 := mul_le_mul_of_nonneg_left h1 ha
        have m2 := mul_le_mul_of_nonneg_left h2 hb
        have hid1 : u * z.re + v * z.im =
            ((8 * u - 7 * v) / 112) * (7 * z.re - 8 * z.im) +
            ((8 * u + 7 * v) / 112) * (7 * z.re + 8 * z.im) := by ring
        have hid2 : ((8 * u - 7 * v) / 112) * (881 / 100) +
            ((8 * u + 7 * v) / 112) * (219 / 25) =
            u * (251 / 200) + v * (-1 / 320) := by ring
        linarith
      · have ha : 0 ≤ u / 7 := by linarith
        have hb : 0 ≤ (-8 * u + 7 * v) / 7 := by linarith
        have m1 := mul_le_mul_of_nonneg_left h2 ha
        have m2 := mul_le_mul_of_nonneg_left h3 hb
        have hid1 : u * z.re + v * z.im =
            (u / 7) * (7 * z.re + 8 * z.im) + ((-8 * u + 7 * v) / 7) * z.im := by ring
        have hid2 : (u / 7) * (219 / 25) + ((-8 * u + 7 * v) / 7) * (1 / 4) =
            u * (169 / 175) + v * (1 / 4) := by ring
        linarith
  · by_cases h1p : 0 ≤ -u + 7 * v
    · have ha : 0 ≤ (-u + 7 * v) / 7 := by linarith
      have hb : 0 ≤ (-u) / 7 := by linarith
      have m1 := mul_le_mul_of_nonneg_left h3 ha
      have m2 := mul_le_mul_of_nonneg_left h4 hb
      have hid1 : u * z.re + v * z.im =
          ((-u + 7 * v) / 7) * z.im + ((-u) / 7) * (-7 * z.re - z.im) := by ring
      have hid2 : ((-u + 7 * v) / 7) * (1 / 4) + ((-u) / 7) * (173 / 100) =
          u * (-99 / 350) + v * (1 / 4) := by ring
      linarith
    · by_cases h8q : 0 ≤ -8 * u + 7 * v
      · have ha : 0 ≤ (-8 * u + 7 * v) / 49 := by linarith
        have hb : 0 ≤ (u - 7 * v) / 49 := by linarith
        have m1 := mul_le_mul_of_nonneg_left h4 ha
        have m2 := mul_le_mul_of_nonneg_left h5 hb
        have hid1 : u * z.re + v * z.im =
            ((-8 * u + 7 * v) / 49) * (-7 * z.re - z.im) +
            ((u - 7 * v) / 49) * (-7 * z.re - 8 * z.im) := by ring
        have hid2 : ((-8 * u + 7 * v) / 49) * (173 / 100) +
            ((u - 7 * v) / 49) * (97 / 25) =
            u * (-249 / 1225) + v * (-43 / 140) := by ring
        linarith
      · have ha : 0 ≤ (-u) / 7 := by linarith
        have hb : 0 ≤ (8 * u - 7 * v) / 7 := by linarith
        have m1 := mul_le_mul_of_nonneg_left h5 ha
        have m2 := mul_le_mul_of_nonneg_left h0 hb
        have hid1 : u * z.re + v * z.im =
            ((-u) / 7) * (-7 * z.re - 8 * z.im) + ((8 * u - 7 * v) / 7) * (-z.im) := by ring
        have hid2 : ((-u) / 7) * (97 / 25) + ((8 * u - 7 * v) / 7) * (11 / 20) =
            u * (13 / 175) + v * (-11 / 20) := by ring
        linarith

private lemma linear_lt_of_vertices (u v M : ℝ) {z : ℂ} (hz : InHull z)
    (hv0 : u * (63 / 100) + v * (-11 / 20) < M)
    (hv1 : u * (13 / 175) + v * (-11 / 20) < M)
    (hv2 : u * (251 / 200) + v * (-1 / 320) < M)
    (hv3 : u * (169 / 175) + v * (1 / 4) < M)
    (hv4 : u * (-99 / 350) + v * (1 / 4) < M)
    (hv5 : u * (-249 / 1225) + v * (-43 / 140) < M) :
    u * z.re + v * z.im < M := by
  let M' := max (max (max (u * (63 / 100) + v * (-11 / 20)) (u * (13 / 175) + v * (-11 / 20)))
                     (max (u * (251 / 200) + v * (-1 / 320)) (u * (169 / 175) + v * (1 / 4))))
                (max (u * (-99 / 350) + v * (1 / 4)) (u * (-249 / 1225) + v * (-43 / 140)))
  have hle : u * z.re + v * z.im ≤ M' := by
    apply linear_le_of_vertices u v M' hz
    · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hlt : M' < M := by
    simp only [M', max_lt_iff]
    exact ⟨⟨⟨hv0, hv1⟩, ⟨hv2, hv3⟩⟩, ⟨hv4, hv5⟩⟩
  exact lt_of_le_of_lt hle hlt

private lemma quad_pos_of_nonpos {a b c h : ℝ} (hlo : (9 : ℝ) / 25 ≤ h) (hhi : h ≤ 87 / 200)
    (h1 : 0 < a * ((9 : ℝ) / 25) ^ 2 + b * (9 / 25) + c)
    (h2 : 0 < a * ((87 : ℝ) / 200) ^ 2 + b * (87 / 200) + c)
    (ha : a ≤ 0) :
    0 < a * h ^ 2 + b * h + c := by
  by_cases hh : h = 9 / 25
  · subst hh; exact h1
  · have hpos1 : 0 < h - 9 / 25 := sub_pos.mpr (lt_of_le_of_ne hlo (Ne.symm hh))
    have hnn2 : 0 ≤ 87 / 200 - h := sub_nonneg.mpr hhi
    have hterm1 : 0 ≤ (87 / 200 - h) * (a * ((9 : ℝ) / 25) ^ 2 + b * (9 / 25) + c) :=
      mul_nonneg hnn2 h1.le
    have hterm2 : 0 < (h - 9 / 25) * (a * ((87 : ℝ) / 200) ^ 2 + b * (87 / 200) + c) :=
      mul_pos hpos1 h2
    have hprod : 0 ≤ (h - 9 / 25) * (87 / 200 - h) := mul_nonneg hpos1.le hnn2
    have hneg_a : 0 ≤ -((87 / 200 - 9 / 25) * a) := by linarith
    have hterm3 : 0 ≤ -((87 / 200 - 9 / 25) * a) * ((h - 9 / 25) * (87 / 200 - h)) :=
      mul_nonneg hneg_a hprod
    have hid : (87 / 200 - 9 / 25) * (a * h ^ 2 + b * h + c) =
        (87 / 200 - h) * (a * ((9 : ℝ) / 25) ^ 2 + b * (9 / 25) + c) +
        (h - 9 / 25) * (a * ((87 : ℝ) / 200) ^ 2 + b * (87 / 200) + c) +
        (-((87 / 200 - 9 / 25) * a)) * ((h - 9 / 25) * (87 / 200 - h)) := by ring
    linarith

private lemma quad_pos {a b c h : ℝ} (hlo : (9 : ℝ) / 25 ≤ h) (hhi : h ≤ 87 / 200)
    (h1 : 0 < a * ((9 : ℝ) / 25) ^ 2 + b * (9 / 25) + c)
    (h2 : 0 < a * ((87 : ℝ) / 200) ^ 2 + b * (87 / 200) + c)
    (h3 : a ≤ 0 ∨ 0 ≤ 2 * a * (9 / 25) + b ∨ 2 * a * (87 / 200) + b ≤ 0 ∨ b ^ 2 < 4 * a * c) :
    0 < a * h ^ 2 + b * h + c := by
  by_cases ha : a ≤ 0
  · exact quad_pos_of_nonpos hlo hhi h1 h2 ha
  · have ha' : 0 < a := lt_of_not_ge ha
    rcases h3 with ha0 | hinc | hdec | hdisc
    · exact absurd ha0 ha
    · have h1nn : 0 ≤ h - 9 / 25 := sub_nonneg.mpr hlo
      have hterm : 0 ≤ (h - 9 / 25) * (a * (h - 9 / 25) + (2 * a * (9 / 25) + b)) :=
        mul_nonneg h1nn (add_nonneg (mul_nonneg ha'.le h1nn) hinc)
      have hid : a * h ^ 2 + b * h + c =
          (a * ((9 : ℝ) / 25) ^ 2 + b * (9 / 25) + c) +
          (h - 9 / 25) * (a * (h - 9 / 25) + (2 * a * (9 / 25) + b)) := by ring
      linarith
    · have h2nn : 0 ≤ 87 / 200 - h := sub_nonneg.mpr hhi
      have hterm : 0 ≤ (87 / 200 - h) * (a * (87 / 200 - h) - (2 * a * (87 / 200) + b)) :=
        mul_nonneg h2nn (by linarith [mul_nonneg ha'.le h2nn])
      have hid : a * h ^ 2 + b * h + c =
          (a * ((87 : ℝ) / 200) ^ 2 + b * (87 / 200) + c) +
          (87 / 200 - h) * (a * (87 / 200 - h) - (2 * a * (87 / 200) + b)) := by ring
      linarith
    · have hsq : 0 ≤ (2 * a * h + b) ^ 2 := sq_nonneg _
      have hid : 4 * a * (a * h ^ 2 + b * h + c) = (2 * a * h + b) ^ 2 + (4 * a * c - b ^ 2) := by
        ring
      have hpos4 : 0 < 4 * a * (a * h ^ 2 + b * h + c) := by linarith
      exact pos_of_mul_pos_right hpos4 (by linarith)

private noncomputable def w0 (h : ℝ) : ℂ := (1 : ℂ) / 2 - (h : ℂ) * Complex.I

private lemma w0_ne_zero (h : ℝ) : w0 h ≠ 0 := by
  intro heq
  have := congrArg Complex.re heq
  simp [w0] at this

private lemma w0_sub_one_ne_zero (h : ℝ) : w0 h - 1 ≠ 0 := by
  intro heq
  have := congrArg Complex.re heq
  simp [w0] at this
  norm_num at this

private noncomputable def T1 (h : ℝ) (z : ℂ) : ℂ := w0 h * z
private noncomputable def T2 (h : ℝ) (z : ℂ) : ℂ := 1 + (w0 h - 1) * z
private noncomputable def R (h : ℝ) (z : ℂ) : ℂ := ((w0 h - 1) / w0 h) * z

private lemma T1_re (h : ℝ) (z : ℂ) : (T1 h z).re = (1 / 2) * z.re + h * z.im := by
  simp [T1, w0]
private lemma T1_im (h : ℝ) (z : ℂ) : (T1 h z).im = -h * z.re + (1 / 2) * z.im := by
  simp [T1, w0]; ring
private lemma T2_re (h : ℝ) (z : ℂ) : (T2 h z).re = 1 - (1 / 2) * z.re + h * z.im := by
  simp [T2, w0]; ring
private lemma T2_im (h : ℝ) (z : ℂ) : (T2 h z).im = -h * z.re - (1 / 2) * z.im := by
  simp [T2, w0]; ring

private lemma T1_inHull {h : ℝ} (hlo : (9 : ℝ) / 25 ≤ h) (hhi : h ≤ 87 / 200)
    {z : ℂ} (hz : InHull z) : InHull (T1 h z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : -(T1 h z).im = h * z.re + (-1 / 2) * z.im := by rw [T1_im]; ring
    rw [heq]; apply linear_le_of_vertices _ _ _ hz <;> linarith
  · have heq : 7 * (T1 h z).re - 8 * (T1 h z).im =
        (7 / 2 + 8 * h) * z.re + (7 * h - 4) * z.im := by rw [T1_re, T1_im]; ring
    rw [heq]; apply linear_le_of_vertices _ _ _ hz <;> linarith
  · have heq : 7 * (T1 h z).re + 8 * (T1 h z).im =
        (7 / 2 - 8 * h) * z.re + (7 * h + 4) * z.im := by rw [T1_re, T1_im]; ring
    rw [heq]; apply linear_le_of_vertices _ _ _ hz <;> linarith
  · have heq : (T1 h z).im = (-h) * z.re + (1 / 2) * z.im := by rw [T1_im]
    rw [heq]; apply linear_le_of_vertices _ _ _ hz <;> linarith
  · have heq : -7 * (T1 h z).re - (T1 h z).im =
        (-7 / 2 + h) * z.re + (-7 * h - 1 / 2) * z.im := by rw [T1_re, T1_im]; ring
    rw [heq]; apply linear_le_of_vertices _ _ _ hz <;> linarith
  · have heq : -7 * (T1 h z).re - 8 * (T1 h z).im =
        (-7 / 2 + 8 * h) * z.re + (-7 * h - 4) * z.im := by rw [T1_re, T1_im]; ring
    rw [heq]; apply linear_le_of_vertices _ _ _ hz <;> linarith

private lemma T2_inHull {h : ℝ} (hlo : (9 : ℝ) / 25 ≤ h) (hhi : h ≤ 87 / 200)
    {z : ℂ} (hz : InHull z) : InHull (T2 h z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : -(T2 h z).im = h * z.re + (1 / 2) * z.im := by rw [T2_im]; ring
    rw [heq]; apply linear_le_of_vertices _ _ _ hz <;> linarith
  · have heq : 7 * (T2 h z).re - 8 * (T2 h z).im =
        ((-7 / 2 + 8 * h) * z.re + (7 * h + 4) * z.im) + 7 := by rw [T2_re, T2_im]; ring
    rw [heq]
    have := linear_le_of_vertices (-7 / 2 + 8 * h) (7 * h + 4) (881 / 100 - 7) hz
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · have heq : 7 * (T2 h z).re + 8 * (T2 h z).im =
        ((-7 / 2 - 8 * h) * z.re + (7 * h - 4) * z.im) + 7 := by rw [T2_re, T2_im]; ring
    rw [heq]
    have := linear_le_of_vertices (-7 / 2 - 8 * h) (7 * h - 4) (219 / 25 - 7) hz
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · have heq : (T2 h z).im = (-h) * z.re + (-1 / 2) * z.im := by rw [T2_im]; ring
    rw [heq]; apply linear_le_of_vertices _ _ _ hz <;> linarith
  · have heq : -7 * (T2 h z).re - (T2 h z).im =
        ((7 / 2 + h) * z.re + (-7 * h + 1 / 2) * z.im) - 7 := by rw [T2_re, T2_im]; ring
    rw [heq]
    have := linear_le_of_vertices (7 / 2 + h) (-7 * h + 1 / 2) (173 / 100 + 7) hz
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · have heq : -7 * (T2 h z).re - 8 * (T2 h z).im =
        ((7 / 2 + 8 * h) * z.re + (-7 * h + 4) * z.im) - 7 := by rw [T2_re, T2_im]; ring
    rw [heq]
    have := linear_le_of_vertices (7 / 2 + 8 * h) (-7 * h + 4) (97 / 25 + 7) hz
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    linarith

/-! ### Part 3: Six strict linear separation lemmas -/

private lemma check_quad_lt {h x y a b c : ℝ} (hlo : (9 : ℝ) / 25 ≤ h) (hhi : h ≤ 87 / 200)
    (hid : y - x = a * h ^ 2 + b * h + c)
    (h1 : 0 < a * ((9 : ℝ) / 25) ^ 2 + b * (9 / 25) + c)
    (h2 : 0 < a * ((87 : ℝ) / 200) ^ 2 + b * (87 / 200) + c)
    (h3 : a ≤ 0 ∨ 0 ≤ 2 * a * (9 / 25) + b ∨ 2 * a * (87 / 200) + b ≤ 0 ∨ b ^ 2 < 4 * a * c) :
    x < y := by
  have hpos := quad_pos hlo hhi h1 h2 h3
  linarith

private lemma sep_T1_RT2 {h : ℝ} (hlo : (9 : ℝ) / 25 ≤ h) (hhi : h ≤ 87 / 200)
    {z w : ℂ} (hz : InHull z) (hw : InHull w) : T1 h z ≠ R h (T2 h w) := by
  intro heq
  have hmul : w0 h * T1 h z = (w0 h - 1) * T2 h w := by
    have h' := congrArg (fun u => w0 h * u) heq
    simp only [R] at h'
    have hw0 := w0_ne_zero h
    calc w0 h * T1 h z = w0 h * ((w0 h - 1) / w0 h * T2 h w) := h'
      _ = (w0 h - 1) * T2 h w := by field_simp
  have hL : (-7 : ℝ) * (w0 h * T1 h z).re + (-1 : ℝ) * (w0 h * T1 h z).im < ((24 / 25 : ℝ) + (89 / 50 : ℝ) * h) := by
    have hexp : (-7 : ℝ) * (w0 h * T1 h z).re + (-1 : ℝ) * (w0 h * T1 h z).im =
        ((-7 / 4 : ℝ) + 1 * h + 7 * h ^ 2) * z.re + ((-1 / 4 : ℝ) + (-7 : ℝ) * h + 1 * h ^ 2) * z.im + (0 + 0 * h + 0 * h ^ 2) := by
      simp [T1, T2, w0]; ring
    rw [hexp]
    suffices ((-7 / 4 : ℝ) + 1 * h + 7 * h ^ 2) * z.re + ((-1 / 4 : ℝ) + (-7 : ℝ) * h + 1 * h ^ 2) * z.im < ((24 / 25 : ℝ) + (89 / 50 : ℝ) * h) - (0 + 0 * h + 0 * h ^ 2) by linarith
    apply linear_lt_of_vertices _ _ _ hz
    · exact check_quad_lt (a := (-193 / 50 : ℝ)) (b := (-27 / 10 : ℝ)) (c := (77 / 40 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (3 / 100 : ℝ)) (b := (-1501 / 700 : ℝ)) (c := (381 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inl (by norm_num))))
    · exact check_quad_lt (a := (-14051 / 1600 : ℝ)) (b := (161 / 320 : ℝ)) (c := (4039 / 1280 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (-701 / 100 : ℝ)) (b := (359 / 140 : ℝ)) (c := (217 / 80 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (173 / 100 : ℝ)) (b := (2669 / 700 : ℝ)) (c := (211 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (173 / 100 : ℝ)) (b := (-817 / 4900 : ℝ)) (c := (211 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
  have hR : ((24 / 25 : ℝ) + (89 / 50 : ℝ) * h) < (-7 : ℝ) * ((w0 h - 1) * T2 h w).re + (-1 : ℝ) * ((w0 h - 1) * T2 h w).im := by
    have hexp : -((-7 : ℝ) * ((w0 h - 1) * T2 h w).re + (-1 : ℝ) * ((w0 h - 1) * T2 h w).im) =
        ((7 / 4 : ℝ) + 1 * h + (-7 : ℝ) * h ^ 2) * w.re + ((1 / 4 : ℝ) + (-7 : ℝ) * h + (-1 : ℝ) * h ^ 2) * w.im + ((-7 / 2 : ℝ) + (-1 : ℝ) * h + 0 * h ^ 2) := by
      simp [T1, T2, w0]; ring
    suffices ((7 / 4 : ℝ) + 1 * h + (-7 : ℝ) * h ^ 2) * w.re + ((1 / 4 : ℝ) + (-7 : ℝ) * h + (-1 : ℝ) * h ^ 2) * w.im < -((24 / 25 : ℝ) + (89 / 50 : ℝ) * h) - ((-7 / 2 : ℝ) + (-1 : ℝ) * h + 0 * h ^ 2) by linarith
    apply linear_lt_of_vertices _ _ _ hw
    · exact check_quad_lt (a := (193 / 50 : ℝ)) (b := (-263 / 50 : ℝ)) (c := (63 / 40 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inl (by norm_num))))
    · exact check_quad_lt (a := (-3 / 100 : ℝ)) (b := (-3293 / 700 : ℝ)) (c := (1019 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (14051 / 1600 : ℝ)) (b := (-3291 / 1600 : ℝ)) (c := (441 / 1280 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (701 / 100 : ℝ)) (b := (3 / 700 : ℝ)) (c := (63 / 80 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (-173 / 100 : ℝ)) (b := (877 / 700 : ℝ)) (c := (1189 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (-173 / 100 : ℝ)) (b := (-13361 / 4900 : ℝ)) (c := (1189 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
  rw [hmul] at hL; linarith

private lemma sep_T2_RT1 {h : ℝ} (hlo : (9 : ℝ) / 25 ≤ h) (hhi : h ≤ 87 / 200)
    {z w : ℂ} (hz : InHull z) (hw : InHull w) : T2 h z ≠ R h (T1 h w) := by
  intro heq
  have hmul : w0 h * T2 h z = (w0 h - 1) * T1 h w := by
    have h' := congrArg (fun u => w0 h * u) heq
    simp only [R] at h'
    have hw0 := w0_ne_zero h
    calc w0 h * T2 h z = w0 h * ((w0 h - 1) / w0 h * T1 h w) := h'
      _ = (w0 h - 1) * T1 h w := by field_simp
  have hL : (-7 : ℝ) * (w0 h * T2 h z).re + (8 : ℝ) * (w0 h * T2 h z).im < ((-38 / 25 : ℝ) + (-52 / 25 : ℝ) * h) := by
    have hexp : (-7 : ℝ) * (w0 h * T2 h z).re + (8 : ℝ) * (w0 h * T2 h z).im =
        ((7 / 4 : ℝ) + 0 * h + 7 * h ^ 2) * z.re + ((-2 : ℝ) + 0 * h + (-8 : ℝ) * h ^ 2) * z.im + ((-7 / 2 : ℝ) + (-8 : ℝ) * h + 0 * h ^ 2) := by
      simp [T1, T2, w0]; ring
    rw [hexp]
    suffices ((7 / 4 : ℝ) + 0 * h + 7 * h ^ 2) * z.re + ((-2 : ℝ) + 0 * h + (-8 : ℝ) * h ^ 2) * z.im < ((-38 / 25 : ℝ) + (-52 / 25 : ℝ) * h) - ((-7 / 2 : ℝ) + (-8 : ℝ) * h + 0 * h ^ 2) by linarith
    apply linear_lt_of_vertices _ _ _ hz
    · exact check_quad_lt (a := (-881 / 100 : ℝ)) (b := (148 / 25 : ℝ)) (c := (-89 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (-123 / 25 : ℝ)) (b := (148 / 25 : ℝ)) (c := (3 / 4 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (-881 / 100 : ℝ)) (b := (148 / 25 : ℝ)) (c := (-89 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (-119 / 25 : ℝ)) (b := (148 / 25 : ℝ)) (c := (79 / 100 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (199 / 50 : ℝ)) (b := (148 / 25 : ℝ)) (c := (119 / 40 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (-181 / 175 : ℝ)) (b := (148 / 25 : ℝ)) (c := (241 / 140 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have hR : ((-38 / 25 : ℝ) + (-52 / 25 : ℝ) * h) < (-7 : ℝ) * ((w0 h - 1) * T1 h w).re + (8 : ℝ) * ((w0 h - 1) * T1 h w).im := by
    have hexp : -((-7 : ℝ) * ((w0 h - 1) * T1 h w).re + (8 : ℝ) * ((w0 h - 1) * T1 h w).im) =
        ((-7 / 4 : ℝ) + 0 * h + (-7 : ℝ) * h ^ 2) * w.re + (2 + 0 * h + 8 * h ^ 2) * w.im + (0 + 0 * h + 0 * h ^ 2) := by
      simp [T1, T2, w0]; ring
    suffices ((-7 / 4 : ℝ) + 0 * h + (-7 : ℝ) * h ^ 2) * w.re + (2 + 0 * h + 8 * h ^ 2) * w.im < -((-38 / 25 : ℝ) + (-52 / 25 : ℝ) * h) - (0 + 0 * h + 0 * h ^ 2) by linarith
    apply linear_lt_of_vertices _ _ _ hw
    · exact check_quad_lt (a := (881 / 100 : ℝ)) (b := (52 / 25 : ℝ)) (c := (1489 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (123 / 25 : ℝ)) (b := (52 / 25 : ℝ)) (c := (11 / 4 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (881 / 100 : ℝ)) (b := (52 / 25 : ℝ)) (c := (1489 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (119 / 25 : ℝ)) (b := (52 / 25 : ℝ)) (c := (271 / 100 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (-199 / 50 : ℝ)) (b := (52 / 25 : ℝ)) (c := (21 / 40 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (181 / 175 : ℝ)) (b := (52 / 25 : ℝ)) (c := (249 / 140 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
  rw [hmul] at hL; linarith

private lemma sep_T2_RT2 {h : ℝ} (hlo : (9 : ℝ) / 25 ≤ h) (hhi : h ≤ 87 / 200)
    {z w : ℂ} (hz : InHull z) (hw : InHull w) : T2 h z ≠ R h (T2 h w) := by
  intro heq
  have hmul : w0 h * T2 h z = (w0 h - 1) * T2 h w := by
    have h' := congrArg (fun u => w0 h * u) heq
    simp only [R] at h'
    have hw0 := w0_ne_zero h
    calc w0 h * T2 h z = w0 h * ((w0 h - 1) / w0 h * T2 h w) := h'
      _ = (w0 h - 1) * T2 h w := by field_simp
  have hL : (-7 : ℝ) * (w0 h * T2 h z).re + (1 : ℝ) * (w0 h * T2 h z).im < ((-59 / 100 : ℝ) + (141 / 50 : ℝ) * h) := by
    have hexp : (-7 : ℝ) * (w0 h * T2 h z).re + (1 : ℝ) * (w0 h * T2 h z).im =
        ((7 / 4 : ℝ) + 0 * h + 7 * h ^ 2) * z.re + ((-1 / 4 : ℝ) + 0 * h + (-1 : ℝ) * h ^ 2) * z.im + ((-7 / 2 : ℝ) + (-1 : ℝ) * h + 0 * h ^ 2) := by
      simp [T1, T2, w0]; ring
    rw [hexp]
    suffices ((7 / 4 : ℝ) + 0 * h + 7 * h ^ 2) * z.re + ((-1 / 4 : ℝ) + 0 * h + (-1 : ℝ) * h ^ 2) * z.im < ((-59 / 100 : ℝ) + (141 / 50 : ℝ) * h) - ((-7 / 2 : ℝ) + (-1 : ℝ) * h + 0 * h ^ 2) by linarith
    apply linear_lt_of_vertices _ _ _ hz
    · exact check_quad_lt (a := (-124 / 25 : ℝ)) (b := (191 / 50 : ℝ)) (c := (167 / 100 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (-107 / 100 : ℝ)) (b := (191 / 50 : ℝ)) (c := (1057 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (-14061 / 1600 : ℝ)) (b := (191 / 50 : ℝ)) (c := (4563 / 6400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (-651 / 100 : ℝ)) (b := (191 / 50 : ℝ)) (c := (513 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (223 / 100 : ℝ)) (b := (191 / 50 : ℝ)) (c := (1387 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (781 / 700 : ℝ)) (b := (191 / 50 : ℝ)) (c := (8929 / 2800 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
  have hR : ((-59 / 100 : ℝ) + (141 / 50 : ℝ) * h) < (-7 : ℝ) * ((w0 h - 1) * T2 h w).re + (1 : ℝ) * ((w0 h - 1) * T2 h w).im := by
    have hexp : -((-7 : ℝ) * ((w0 h - 1) * T2 h w).re + (1 : ℝ) * ((w0 h - 1) * T2 h w).im) =
        ((7 / 4 : ℝ) + (-1 : ℝ) * h + (-7 : ℝ) * h ^ 2) * w.re + ((-1 / 4 : ℝ) + (-7 : ℝ) * h + 1 * h ^ 2) * w.im + ((-7 / 2 : ℝ) + 1 * h + 0 * h ^ 2) := by
      simp [T1, T2, w0]; ring
    suffices ((7 / 4 : ℝ) + (-1 : ℝ) * h + (-7 : ℝ) * h ^ 2) * w.re + ((-1 / 4 : ℝ) + (-7 : ℝ) * h + 1 * h ^ 2) * w.im < -((-59 / 100 : ℝ) + (141 / 50 : ℝ) * h) - ((-7 / 2 : ℝ) + 1 * h + 0 * h ^ 2) by linarith
    apply linear_lt_of_vertices _ _ _ hw
    · exact check_quad_lt (a := (124 / 25 : ℝ)) (b := (-176 / 25 : ℝ)) (c := (57 / 20 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inl (by norm_num))))
    · exact check_quad_lt (a := (107 / 100 : ℝ)) (b := (-5317 / 700 : ℝ)) (c := (1529 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inl (by norm_num))))
    · exact check_quad_lt (a := (14061 / 1600 : ℝ)) (b := (-4139 / 1600 : ℝ)) (c := (2423 / 1280 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (651 / 100 : ℝ)) (b := (-773 / 700 : ℝ)) (c := (197 / 80 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (-223 / 100 : ℝ)) (b := (-1647 / 700 : ℝ)) (c := (1859 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (-781 / 700 : ℝ)) (b := (-30249 / 4900 : ℝ)) (c := (12233 / 2800 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
  rw [hmul] at hL; linarith

private lemma sep_T11_T21 {h : ℝ} (hlo : (9 : ℝ) / 25 ≤ h) (hhi : h ≤ 87 / 200)
    {z w : ℂ} (hz : InHull z) (hw : InHull w) : T1 h (T1 h z) ≠ T2 h (T1 h w) := by
  intro heq
  have hmul : T1 h (T1 h z) = T2 h (T1 h w) := heq
  have hL : (7 : ℝ) * (T1 h (T1 h z)).re + (1 : ℝ) * (T1 h (T1 h z)).im < ((449 / 100 : ℝ) + (-581 / 100 : ℝ) * h) := by
    have hexp : (7 : ℝ) * (T1 h (T1 h z)).re + (1 : ℝ) * (T1 h (T1 h z)).im =
        ((7 / 4 : ℝ) + (-1 : ℝ) * h + (-7 : ℝ) * h ^ 2) * z.re + ((1 / 4 : ℝ) + 7 * h + (-1 : ℝ) * h ^ 2) * z.im + (0 + 0 * h + 0 * h ^ 2) := by
      simp [T1, T2, w0]; ring
    rw [hexp]
    suffices ((7 / 4 : ℝ) + (-1 : ℝ) * h + (-7 : ℝ) * h ^ 2) * z.re + ((1 / 4 : ℝ) + 7 * h + (-1 : ℝ) * h ^ 2) * z.im < ((449 / 100 : ℝ) + (-581 / 100 : ℝ) * h) - (0 + 0 * h + 0 * h ^ 2) by linarith
    apply linear_lt_of_vertices _ _ _ hz
    · exact check_quad_lt (a := (193 / 50 : ℝ)) (b := (-133 / 100 : ℝ)) (c := (141 / 40 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (-3 / 100 : ℝ)) (b := (-66 / 35 : ℝ)) (c := (1799 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (14051 / 1600 : ℝ)) (b := (-7253 / 1600 : ℝ)) (c := (2937 / 1280 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (701 / 100 : ℝ)) (b := (-1154 / 175 : ℝ)) (c := (219 / 80 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inl (by norm_num))))
    · exact check_quad_lt (a := (-173 / 100 : ℝ)) (b := (-549 / 70 : ℝ)) (c := (1969 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (-173 / 100 : ℝ)) (b := (-1893 / 490 : ℝ)) (c := (1969 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have hR : ((449 / 100 : ℝ) + (-581 / 100 : ℝ) * h) < (7 : ℝ) * (T2 h (T1 h w)).re + (1 : ℝ) * (T2 h (T1 h w)).im := by
    have hexp : -((7 : ℝ) * (T2 h (T1 h w)).re + (1 : ℝ) * (T2 h (T1 h w)).im) =
        ((7 / 4 : ℝ) + 0 * h + 7 * h ^ 2) * w.re + ((1 / 4 : ℝ) + 0 * h + 1 * h ^ 2) * w.im + ((-7 : ℝ) + 0 * h + 0 * h ^ 2) := by
      simp [T1, T2, w0]; ring
    suffices ((7 / 4 : ℝ) + 0 * h + 7 * h ^ 2) * w.re + ((1 / 4 : ℝ) + 0 * h + 1 * h ^ 2) * w.im < -((449 / 100 : ℝ) + (-581 / 100 : ℝ) * h) - ((-7 : ℝ) + 0 * h + 0 * h ^ 2) by linarith
    apply linear_lt_of_vertices _ _ _ hw
    · exact check_quad_lt (a := (-193 / 50 : ℝ)) (b := (581 / 100 : ℝ)) (c := (309 / 200 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (3 / 100 : ℝ)) (b := (581 / 100 : ℝ)) (c := (1007 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (-14051 / 1600 : ℝ)) (b := (581 / 100 : ℝ)) (c := (2013 / 6400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (-701 / 100 : ℝ)) (b := (581 / 100 : ℝ)) (c := (303 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (173 / 100 : ℝ)) (b := (581 / 100 : ℝ)) (c := (1177 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (173 / 100 : ℝ)) (b := (581 / 100 : ℝ)) (c := (1177 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
  rw [hmul] at hL; linarith

private lemma sep_T11_T22 {h : ℝ} (hlo : (9 : ℝ) / 25 ≤ h) (hhi : h ≤ 87 / 200)
    {z w : ℂ} (hz : InHull z) (hw : InHull w) : T1 h (T1 h z) ≠ T2 h (T2 h w) := by
  intro heq
  have hmul : T1 h (T1 h z) = T2 h (T2 h w) := heq
  have hL : (5 : ℝ) * (T1 h (T1 h z)).re + (-1 : ℝ) * (T1 h (T1 h z)).im < ((56 / 25 : ℝ) + (-113 / 100 : ℝ) * h) := by
    have hexp : (5 : ℝ) * (T1 h (T1 h z)).re + (-1 : ℝ) * (T1 h (T1 h z)).im =
        ((5 / 4 : ℝ) + 1 * h + (-5 : ℝ) * h ^ 2) * z.re + ((-1 / 4 : ℝ) + 5 * h + 1 * h ^ 2) * z.im + (0 + 0 * h + 0 * h ^ 2) := by
      simp [T1, T2, w0]; ring
    rw [hexp]
    suffices ((5 / 4 : ℝ) + 1 * h + (-5 : ℝ) * h ^ 2) * z.re + ((-1 / 4 : ℝ) + 5 * h + 1 * h ^ 2) * z.im < ((56 / 25 : ℝ) + (-113 / 100 : ℝ) * h) - (0 + 0 * h + 0 * h ^ 2) by linarith
    apply linear_lt_of_vertices _ _ _ hz
    · exact check_quad_lt (a := (37 / 10 : ℝ)) (b := (99 / 100 : ℝ)) (c := (263 / 200 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (129 / 140 : ℝ)) (b := (541 / 350 : ℝ)) (c := (5627 / 2800 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (2009 / 320 : ℝ)) (b := (-3791 / 1600 : ℝ)) (c := (4291 / 6400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (641 / 140 : ℝ)) (b := (-1171 / 350 : ℝ)) (c := (3067 / 2800 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inr (by norm_num))))
    · exact check_quad_lt (a := (-233 / 140 : ℝ)) (b := (-367 / 175 : ℝ)) (c := (7437 / 2800 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (-139 / 196 : ℝ)) (b := (746 / 1225 : ℝ)) (c := (47379 / 19600 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have hR : ((56 / 25 : ℝ) + (-113 / 100 : ℝ) * h) < (5 : ℝ) * (T2 h (T2 h w)).re + (-1 : ℝ) * (T2 h (T2 h w)).im := by
    have hexp : -((5 : ℝ) * (T2 h (T2 h w)).re + (-1 : ℝ) * (T2 h (T2 h w)).im) =
        ((-5 / 4 : ℝ) + 1 * h + 5 * h ^ 2) * w.re + ((1 / 4 : ℝ) + 5 * h + (-1 : ℝ) * h ^ 2) * w.im + ((-5 / 2 : ℝ) + (-1 : ℝ) * h + 0 * h ^ 2) := by
      simp [T1, T2, w0]; ring
    suffices ((-5 / 4 : ℝ) + 1 * h + 5 * h ^ 2) * w.re + ((1 / 4 : ℝ) + 5 * h + (-1 : ℝ) * h ^ 2) * w.im < -((56 / 25 : ℝ) + (-113 / 100 : ℝ) * h) - ((-5 / 2 : ℝ) + (-1 : ℝ) * h + 0 * h ^ 2) by linarith
    apply linear_lt_of_vertices _ _ _ hw
    · exact check_quad_lt (a := (-37 / 10 : ℝ)) (b := (17 / 4 : ℝ)) (c := (237 / 200 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (-129 / 140 : ℝ)) (b := (841 / 175 : ℝ)) (c := (1373 / 2800 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (-2009 / 320 : ℝ)) (b := (57 / 64 : ℝ)) (c := (11709 / 6400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (-641 / 140 : ℝ)) (b := (-3 / 35 : ℝ)) (c := (3933 / 2800 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (233 / 140 : ℝ)) (b := (407 / 350 : ℝ)) (c := (-437 / 2800 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (139 / 196 : ℝ)) (b := (9479 / 2450 : ℝ)) (c := (1621 / 19600 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
  rw [hmul] at hL; linarith

private lemma sep_T12_T21 {h : ℝ} (hlo : (9 : ℝ) / 25 ≤ h) (hhi : h ≤ 87 / 200)
    {z w : ℂ} (hz : InHull z) (hw : InHull w) : T1 h (T2 h z) ≠ T2 h (T1 h w) := by
  intro heq
  have hmul : T1 h (T2 h z) = T2 h (T1 h w) := heq
  have hL : (7 : ℝ) * (T1 h (T2 h z)).re + (8 : ℝ) * (T1 h (T2 h z)).im < ((251 / 50 : ℝ) + (-297 / 50 : ℝ) * h) := by
    have hexp : (7 : ℝ) * (T1 h (T2 h z)).re + (8 : ℝ) * (T1 h (T2 h z)).im =
        ((-7 / 4 : ℝ) + 0 * h + (-7 : ℝ) * h ^ 2) * z.re + ((-2 : ℝ) + 0 * h + (-8 : ℝ) * h ^ 2) * z.im + ((7 / 2 : ℝ) + (-8 : ℝ) * h + 0 * h ^ 2) := by
      simp [T1, T2, w0]; ring
    rw [hexp]
    suffices ((-7 / 4 : ℝ) + 0 * h + (-7 : ℝ) * h ^ 2) * z.re + ((-2 : ℝ) + 0 * h + (-8 : ℝ) * h ^ 2) * z.im < ((251 / 50 : ℝ) + (-297 / 50 : ℝ) * h) - ((7 / 2 : ℝ) + (-8 : ℝ) * h + 0 * h ^ 2) by linarith
    apply linear_lt_of_vertices _ _ _ hz
    · exact check_quad_lt (a := (1 / 100 : ℝ)) (b := (103 / 50 : ℝ)) (c := (609 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (-97 / 25 : ℝ)) (b := (103 / 50 : ℝ)) (c := (11 / 20 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (219 / 25 : ℝ)) (b := (103 / 50 : ℝ)) (c := (371 / 100 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (219 / 25 : ℝ)) (b := (103 / 50 : ℝ)) (c := (371 / 100 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (1 / 50 : ℝ)) (b := (103 / 50 : ℝ)) (c := (61 / 40 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (-97 / 25 : ℝ)) (b := (103 / 50 : ℝ)) (c := (11 / 20 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have hR : ((251 / 50 : ℝ) + (-297 / 50 : ℝ) * h) < (7 : ℝ) * (T2 h (T1 h w)).re + (8 : ℝ) * (T2 h (T1 h w)).im := by
    have hexp : -((7 : ℝ) * (T2 h (T1 h w)).re + (8 : ℝ) * (T2 h (T1 h w)).im) =
        ((7 / 4 : ℝ) + 0 * h + 7 * h ^ 2) * w.re + (2 + 0 * h + 8 * h ^ 2) * w.im + ((-7 : ℝ) + 0 * h + 0 * h ^ 2) := by
      simp [T1, T2, w0]; ring
    suffices ((7 / 4 : ℝ) + 0 * h + 7 * h ^ 2) * w.re + (2 + 0 * h + 8 * h ^ 2) * w.im < -((251 / 50 : ℝ) + (-297 / 50 : ℝ) * h) - ((-7 : ℝ) + 0 * h + 0 * h ^ 2) by linarith
    apply linear_lt_of_vertices _ _ _ hw
    · exact check_quad_lt (a := (-1 / 100 : ℝ)) (b := (297 / 50 : ℝ)) (c := (791 / 400 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (97 / 25 : ℝ)) (b := (297 / 50 : ℝ)) (c := (59 / 20 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
    · exact check_quad_lt (a := (-219 / 25 : ℝ)) (b := (297 / 50 : ℝ)) (c := (-21 / 100 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (-219 / 25 : ℝ)) (b := (297 / 50 : ℝ)) (c := (-21 / 100 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (-1 / 50 : ℝ)) (b := (297 / 50 : ℝ)) (c := (79 / 40 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    · exact check_quad_lt (a := (97 / 25 : ℝ)) (b := (297 / 50 : ℝ)) (c := (59 / 20 : ℝ)) hlo hhi (by ring) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num)))
  rw [hmul] at hL; linarith

/-! ### Part 4: Affine transformations and segments -/

private lemma affine_inj {a c : ℂ} (ha : a ≠ 0) :
    Function.Injective (fun z : ℂ => c + a * z) := by
  intro z1 z2 h
  exact mul_left_cancel₀ ha (add_left_cancel h)

private lemma affine_image_segment (a c x y : ℂ) :
    (fun z : ℂ => c + a * z) '' segment ℝ x y = segment ℝ (c + a * x) (c + a * y) := by
  ext p
  constructor
  · rintro ⟨w, ⟨t, s, ht, hs, hts, rfl⟩, rfl⟩
    refine ⟨t, s, ht, hs, hts, ?_⟩
    have hts' : (t : ℂ) + (s : ℂ) = 1 := by exact_mod_cast hts
    simp only [Complex.real_smul]
    linear_combination c * hts'
  · rintro ⟨t, s, ht, hs, hts, rfl⟩
    refine ⟨t • x + s • y, ⟨t, s, ht, hs, hts, rfl⟩, ?_⟩
    have hts' : (t : ℂ) + (s : ℂ) = 1 := by exact_mod_cast hts
    simp only [Complex.real_smul]
    linear_combination -c * hts'

private lemma affine_inter_segment {a c x1 y1 x2 y2 : ℂ} (ha : a ≠ 0) :
    segment ℝ (c + a * x1) (c + a * y1) ∩ segment ℝ (c + a * x2) (c + a * y2) =
      (fun z : ℂ => c + a * z) '' (segment ℝ x1 y1 ∩ segment ℝ x2 y2) := by
  rw [← affine_image_segment, ← affine_image_segment, Set.image_inter (affine_inj ha)]

private lemma affine_segment_disjoint {a1 c1 a2 c2 : ℂ}
    (hsep : ∀ z w, InHull z → InHull w → c1 + a1 * z ≠ c2 + a2 * w)
    {x1 y1 x2 y2 : ℂ} (hx1 : InHull x1) (hy1 : InHull y1)
    (hx2 : InHull x2) (hy2 : InHull y2) :
    segment ℝ (c1 + a1 * x1) (c1 + a1 * y1) ∩ segment ℝ (c2 + a2 * x2) (c2 + a2 * y2) = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rw [← affine_image_segment, ← affine_image_segment]
  rintro ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
  exact hsep z w (segment_inHull hx1 hy1 hz) (segment_inHull hx2 hy2 hw) heq.symm

/-! ### Part 5: Exact self-similar structure of edges of vertices -/

private def edgesOf (P : List ℂ) : List (ℂ × ℂ) := P.zip (P.drop 1)
private def mapEdge (f : ℂ → ℂ) (e : ℂ × ℂ) : ℂ × ℂ := (f e.1, f e.2)
private def revEdges (E : List (ℂ × ℂ)) : List (ℂ × ℂ) := (E.map Prod.swap).reverse

private noncomputable def dragonEdges (h : ℝ) : ℕ → List (ℂ × ℂ)
  | 0 => [(0, 1)]
  | n + 1 =>
      (dragonEdges h n).map (mapEdge (T1 h)) ++
        revEdges ((dragonEdges h n).map (mapEdge (T2 h)))

private def IsChain : List (ℂ × ℂ) → ℂ → Prop
  | [], _ => True
  | [(_, b)], last => b = last
  | (_, b) :: (c, d) :: rest, last => b = c ∧ IsChain ((c, d) :: rest) last

private lemma isChain_getElem :
    ∀ (E : List (ℂ × ℂ)) (last : ℂ), IsChain E last →
      ∀ (k : ℕ) (hk : k + 1 < E.length),
        (E[k]'(by omega)).2 = (E[k + 1]'hk).1
  | [], _, _, _, hk => by simp at hk
  | [_], _, _, _, hk => by simp at hk
  | (a, b) :: (c, d) :: rest, last, ⟨hbc, hrest⟩, 0, _ => hbc
  | (a, b) :: (c, d) :: rest, last, ⟨_, hrest⟩, k + 1, hk =>
      isChain_getElem ((c, d) :: rest) last hrest k (by simpa using hk)

private noncomputable def subdivideEdges (α : ℝ) (start : ℕ) (E : List (ℂ × ℂ)) : List (ℂ × ℂ) :=
  (E.zipIdx start).flatMap
    (fun p => [(p.1.1, apex α p.2 p.1.1 p.1.2), (apex α p.2 p.1.1 p.1.2, p.1.2)])

private lemma edgesOf_subdivide (α : ℝ) :
    ∀ (E : List (ℂ × ℂ)) (last : ℂ) (start : ℕ), IsChain E last →
      edgesOf ((E.zipIdx start).flatMap (fun p => [p.1.1, apex α p.2 p.1.1 p.1.2]) ++ [last]) =
        subdivideEdges α start E
  | [], last, start, _ => by simp [edgesOf, subdivideEdges]
  | [(a, b)], last, start, hch => by
      simp only [IsChain] at hch
      subst hch
      simp [edgesOf, subdivideEdges]
  | (a, b) :: (c, d) :: rest, last, start, ⟨hbc, hrest⟩ => by
      subst hbc
      have ih := edgesOf_subdivide α ((b, d) :: rest) last (start + 1) hrest
      simp only [List.zipIdx_cons, List.flatMap_cons, List.cons_append, edgesOf,
        List.drop_succ_cons, List.drop_zero, List.zip_cons_cons, subdivideEdges] at ih ⊢
      exact congrArg (fun l => (a, apex α start a b) :: (apex α start a b, b) :: l) ih

private lemma isChain_subdivideEdges (α : ℝ) :
    ∀ (E : List (ℂ × ℂ)) (last : ℂ) (start : ℕ), IsChain E last →
      IsChain (subdivideEdges α start E) last
  | [], _, _, _ => by simp [subdivideEdges, IsChain]
  | [(a, b)], last, start, hch => by
      simp only [IsChain] at hch
      subst hch
      simp [subdivideEdges, IsChain]
  | (a, b) :: (c, d) :: rest, last, start, ⟨hbc, hrest⟩ => by
      subst hbc
      have ih := isChain_subdivideEdges α ((b, d) :: rest) last (start + 1) hrest
      simp only [subdivideEdges, List.zipIdx_cons, List.flatMap_cons, List.cons_append] at ih ⊢
      exact ⟨rfl, rfl, ih⟩

private lemma apex_mod2 (α : ℝ) {k1 k2 : ℕ} (hmod : k1 % 2 = k2 % 2) (a b : ℂ) :
    apex α k1 a b = apex α k2 a b := by
  unfold apex
  have hev : Even k1 ↔ Even k2 := by
    rw [Nat.even_iff, Nat.even_iff, hmod]
  simp [hev]

private lemma subdivideEdges_mod2 (α : ℝ) :
    ∀ (E : List (ℂ × ℂ)) (s1 s2 : ℕ), s1 % 2 = s2 % 2 →
      subdivideEdges α s1 E = subdivideEdges α s2 E
  | [], _, _, _ => by simp [subdivideEdges]
  | (a, b) :: rest, s1, s2, hmod => by
      simp only [subdivideEdges, List.zipIdx_cons, List.flatMap_cons]
      have h1 : apex α s1 a b = apex α s2 a b := apex_mod2 α hmod a b
      have h2 := subdivideEdges_mod2 α rest (s1 + 1) (s2 + 1) (by omega)
      simp only [subdivideEdges] at h2
      rw [h1, h2]

private lemma subdivideEdges_append (α : ℝ) :
    ∀ (E1 E2 : List (ℂ × ℂ)) (start : ℕ),
      subdivideEdges α start (E1 ++ E2) =
        subdivideEdges α start E1 ++ subdivideEdges α (start + E1.length) E2
  | [], E2, start => by simp [subdivideEdges]
  | (a, b) :: rest, E2, start => by
      simp only [List.cons_append, subdivideEdges, List.zipIdx_cons, List.flatMap_cons,
        List.length_cons]
      have ih := subdivideEdges_append α rest E2 (start + 1)
      simp only [subdivideEdges] at ih
      rw [ih]
      have hidx : start + 1 + rest.length = start + (rest.length + 1) := by omega
      rw [hidx]
      simp only [List.nil_append]

private lemma apex_T1 (α : ℝ) (k : ℕ) (a b : ℂ) :
    let h := Real.tan ((Real.pi - α) / 2) / 2
    apex α k (T1 h a) (T1 h b) = T1 h (apex α k a b) := by
  dsimp only
  unfold apex T1 w0
  split_ifs <;> ring

private lemma apex_T2_swap (α : ℝ) (k : ℕ) (a b : ℂ) :
    let h := Real.tan ((Real.pi - α) / 2) / 2
    apex α k (T2 h b) (T2 h a) = T2 h (apex α (k + 1) a b) := by
  dsimp only
  by_cases hk : Even k
  · have hk1 : ¬ Even (k + 1) := by rwa [Nat.even_add_one, not_not]
    simp only [apex, T2, w0, hk, hk1, ↓reduceIte]
    push_cast
    ring
  · have hk1 : Even (k + 1) := by rwa [Nat.even_add_one]
    simp only [apex, T2, w0, hk, hk1, ↓reduceIte]
    push_cast
    ring

private lemma subdivideEdges_map_T1 (α : ℝ) :
    ∀ (E : List (ℂ × ℂ)) (start : ℕ),
      let h := Real.tan ((Real.pi - α) / 2) / 2
      subdivideEdges α start (E.map (mapEdge (T1 h))) =
        (subdivideEdges α start E).map (mapEdge (T1 h))
  | [], _ => by simp [subdivideEdges]
  | (a, b) :: rest, start => by
      dsimp only
      set h := Real.tan ((Real.pi - α) / 2) / 2
      simp only [List.map_cons, mapEdge, subdivideEdges, List.zipIdx_cons, List.flatMap_cons]
      have h1 : apex α start (T1 h a) (T1 h b) = T1 h (apex α start a b) := apex_T1 α start a b
      have ih := subdivideEdges_map_T1 α rest (start + 1)
      simp only [subdivideEdges] at ih
      rw [h1, ih]
      simp [mapEdge, h]

private lemma revEdges_append (E1 E2 : List (ℂ × ℂ)) :
    revEdges (E1 ++ E2) = revEdges E2 ++ revEdges E1 := by
  simp [revEdges]

private lemma subdivideEdges_rev_map_T2 (α : ℝ) :
    ∀ (E : List (ℂ × ℂ)) (start : ℕ),
      let h := Real.tan ((Real.pi - α) / 2) / 2
      subdivideEdges α start (revEdges (E.map (mapEdge (T2 h)))) =
        revEdges ((subdivideEdges α (start + E.length) E).map (mapEdge (T2 h)))
  | [], _ => by simp [subdivideEdges, revEdges]
  | (a, b) :: rest, start => by
      dsimp only
      set h := Real.tan ((Real.pi - α) / 2) / 2
      have hrev : revEdges (((a, b) :: rest).map (mapEdge (T2 h))) =
          revEdges (rest.map (mapEdge (T2 h))) ++ [(T2 h b, T2 h a)] := by
        simp [revEdges, mapEdge]
      rw [hrev, subdivideEdges_append]
      have hlen : (revEdges (rest.map (mapEdge (T2 h)))).length = rest.length := by
        simp [revEdges]
      rw [hlen]
      have ih := subdivideEdges_rev_map_T2 α rest start
      rw [ih]
      have hsingle : subdivideEdges α (start + rest.length) [(T2 h b, T2 h a)] =
          revEdges ([(a, apex α (start + rest.length + 1) a b),
            (apex α (start + rest.length + 1) a b, b)].map (mapEdge (T2 h))) := by
        have hswap : apex α (start + rest.length) (T2 h b) (T2 h a) =
            T2 h (apex α (start + rest.length + 1) a b) :=
          apex_T2_swap α (start + rest.length) a b
        simp [subdivideEdges, revEdges, mapEdge, hswap]
      rw [hsingle, ← revEdges_append]
      have hrhs : subdivideEdges α (start + ((a, b) :: rest).length) ((a, b) :: rest) =
          [(a, apex α (start + rest.length + 1) a b),
           (apex α (start + rest.length + 1) a b, b)] ++
          subdivideEdges α (start + rest.length + 2) rest := by
        simp only [subdivideEdges, List.zipIdx_cons, List.flatMap_cons, List.length_cons]
        have hidx1 : start + (rest.length + 1) = start + rest.length + 1 := by omega
        have hidx2 : start + rest.length + 1 + 1 = start + rest.length + 2 := by omega
        rw [hidx1, hidx2]
      rw [hrhs, List.map_append]
      have hmod : subdivideEdges α (start + rest.length) rest =
          subdivideEdges α (start + rest.length + 2) rest :=
        subdivideEdges_mod2 α rest _ _ (by omega)
      rw [hmod]

private lemma dragonEdges_length (h : ℝ) :
    ∀ n : ℕ, (dragonEdges h n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      simp only [dragonEdges, List.length_append, List.length_map, revEdges, List.length_reverse]
      rw [dragonEdges_length h n]
      ring

private lemma subdivideEdges_dragonEdges (α : ℝ) :
    ∀ n : ℕ,
      let h := Real.tan ((Real.pi - α) / 2) / 2
      subdivideEdges α 0 (dragonEdges h n) = dragonEdges h (n + 1)
  | 0 => by
      dsimp only
      set h := Real.tan ((Real.pi - α) / 2) / 2
      have h0 : Even (0 : ℕ) := ⟨0, rfl⟩
      simp only [dragonEdges, subdivideEdges, List.zipIdx_cons, List.zipIdx_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
        revEdges, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        mapEdge, Prod.swap, apex, T1, T2, w0, h0, ↓reduceIte]
      refine congrArg₂ List.cons
        (Prod.ext (by ring) (by simp only [Complex.ofReal_neg, h]; ring))
        (congrArg₂ List.cons (Prod.ext (by simp only [Complex.ofReal_neg, h]; ring) (by ring)) rfl)
  | n + 1 => by
      dsimp only
      set h := Real.tan ((Real.pi - α) / 2) / 2
      have hstep : dragonEdges h (n + 1) =
          (dragonEdges h n).map (mapEdge (T1 h)) ++
            revEdges ((dragonEdges h n).map (mapEdge (T2 h))) := rfl
      rw [hstep, subdivideEdges_append]
      have hlen : ((dragonEdges h n).map (mapEdge (T1 h))).length = 2 ^ n := by
        simp [dragonEdges_length]
      rw [hlen, subdivideEdges_map_T1 α, subdivideEdges_rev_map_T2 α]
      have hlen2 : (dragonEdges h n).length = 2 ^ n := dragonEdges_length h n
      rw [hlen2]
      have hmod : subdivideEdges α (0 + 2 ^ n + 2 ^ n) (dragonEdges h n) =
          subdivideEdges α 0 (dragonEdges h n) :=
        subdivideEdges_mod2 α _ _ _ (by omega)
      rw [hmod]
      have ih := subdivideEdges_dragonEdges α n
      rw [ih]
      rfl

private lemma edgesOf_vertices_and_chain (α : ℝ) :
    ∀ n : ℕ,
      let h := Real.tan ((Real.pi - α) / 2) / 2
      edgesOf (vertices α n) = dragonEdges h n ∧ IsChain (dragonEdges h n) 1
  | 0 => by
      simp [vertices, edgesOf, dragonEdges, IsChain]
  | n + 1 => by
      dsimp only
      set h := Real.tan ((Real.pi - α) / 2) / 2
      obtain ⟨heq, hch⟩ := edgesOf_vertices_and_chain α n
      have hdef : vertices α (n + 1) =
          ((edgesOf (vertices α n)).zipIdx).flatMap
            (fun p => [p.1.1, apex α p.2 p.1.1 p.1.2]) ++ [1] := rfl
      rw [hdef, heq]
      have h1 := edgesOf_subdivide α (dragonEdges h n) 1 0 hch
      have h2 := subdivideEdges_dragonEdges α n
      have h3 := isChain_subdivideEdges α (dragonEdges h n) 1 0 hch
      rw [h2] at h1 h3
      exact ⟨h1, h3⟩

/-! ### Part 6: Hull membership, R-disjointness, and self-avoidance inductions -/

private lemma dragonEdges_inHull {h : ℝ} (hlo : (9 : ℝ) / 25 ≤ h) (hhi : h ≤ 87 / 200) :
    ∀ (n : ℕ) (e : ℂ × ℂ), e ∈ dragonEdges h n → InHull e.1 ∧ InHull e.2
  | 0, e, he => by
      simp only [dragonEdges, List.mem_singleton] at he
      subst he
      exact ⟨zero_inHull, one_inHull⟩
  | n + 1, e, he => by
      simp only [dragonEdges, List.mem_append, List.mem_map, revEdges, List.mem_reverse] at he
      rcases he with ⟨e', he', rfl⟩ | ⟨p, ⟨e', he', rfl⟩, rfl⟩
      · obtain ⟨h1, h2⟩ := dragonEdges_inHull hlo hhi n e' he'
        exact ⟨T1_inHull hlo hhi h1, T1_inHull hlo hhi h2⟩
      · obtain ⟨h1, h2⟩ := dragonEdges_inHull hlo hhi n e' he'
        exact ⟨T2_inHull hlo hhi h2, T2_inHull hlo hhi h1⟩

private lemma dragonEdges_first (h : ℝ) :
    ∀ n : ℕ, ((dragonEdges h n)[0]'(by rw [dragonEdges_length]; positivity)).1 = 0
  | 0 => rfl
  | n + 1 => by
      have hlt : 0 < ((dragonEdges h n).map (mapEdge (T1 h))).length := by
        simp [dragonEdges_length]
      have hget : (dragonEdges h (n + 1))[0]'(by rw [dragonEdges_length]; positivity) =
          mapEdge (T1 h) ((dragonEdges h n)[0]'(by rw [dragonEdges_length]; positivity)) := by
        simp only [dragonEdges]
        rw [List.getElem_append_left hlt, List.getElem_map]
      rw [hget]
      simp [mapEdge, T1, dragonEdges_first h n]

private lemma getElem_revEdges {E : List (ℂ × ℂ)} {i : ℕ} (hi : i < (revEdges E).length) :
    (revEdges E)[i]'hi = Prod.swap (E[E.length - 1 - i]'(by simp [revEdges] at hi; omega)) := by
  simp only [revEdges]
  rw [List.getElem_reverse, List.getElem_map]
  simp only [List.length_map]

private lemma dragonEdges_getElem_left (h : ℝ) (n : ℕ) {i : ℕ} (hi : i < 2 ^ n) :
    (dragonEdges h (n + 1))[i]'(by rw [dragonEdges_length]; omega) =
      mapEdge (T1 h) ((dragonEdges h n)[i]'(by rw [dragonEdges_length]; exact hi)) := by
  have hlt : i < ((dragonEdges h n).map (mapEdge (T1 h))).length := by
    simp [dragonEdges_length, hi]
  simp only [dragonEdges]
  rw [List.getElem_append_left hlt, List.getElem_map]

private lemma dragonEdges_getElem_right (h : ℝ) (n : ℕ) {i : ℕ}
    (hi1 : 2 ^ n ≤ i) (hi2 : i < 2 ^ (n + 1)) :
    (dragonEdges h (n + 1))[i]'(by rw [dragonEdges_length]; exact hi2) =
      Prod.swap (mapEdge (T2 h)
        ((dragonEdges h n)[2 ^ (n + 1) - 1 - i]'(by rw [dragonEdges_length]; omega))) := by
  have hle : ((dragonEdges h n).map (mapEdge (T1 h))).length ≤ i := by
    simp [dragonEdges_length, hi1]
  have hlen1 : ((dragonEdges h n).map (mapEdge (T1 h))).length = 2 ^ n := by
    simp [dragonEdges_length]
  simp only [dragonEdges]
  rw [List.getElem_append_right hle]
  rw [getElem_revEdges]
  rw [List.getElem_map]
  have hidx : (dragonEdges h n).length - 1 - (i - 2 ^ n) = 2 ^ (n + 1) - 1 - i := by
    rw [dragonEdges_length]; omega
  simp only [List.length_map, hlen1, hidx]

private lemma R_T1_comm (h : ℝ) (z : ℂ) : R h (T1 h z) = T1 h (R h z) := by
  simp only [R, T1]; ring

private lemma T2_T2_eq_T1_T2_R (h : ℝ) (z : ℂ) : T2 h (T2 h z) = T1 h (T2 h (R h z)) := by
  simp only [T1, T2, R]
  have hw0 := w0_ne_zero h
  field_simp
  ring

private lemma R_one_im_neg {h : ℝ} (hh : 0 < h) : (R h 1).im < 0 := by
  have hmul : R h 1 = (((h ^ 2 - 1 / 4 : ℝ) : ℂ) + ((-h : ℝ) : ℂ) * Complex.I) /
      (((1 / 4 + h ^ 2 : ℝ) : ℂ)) := by
    simp only [R, w0, mul_one]
    have h1 : (1 : ℂ) / 2 - (h : ℂ) * Complex.I ≠ 0 := w0_ne_zero h
    have h2 : (((1 / 4 + h ^ 2 : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 / 4 + h ^ 2).ne'
    rw [div_eq_div_iff h1 h2]
    push_cast
    linear_combination -((h : ℂ) ^ 2) * Complex.I_sq
  rw [hmul]
  have hden_pos : (0 : ℝ) < 1 / 4 + h ^ 2 := by positivity
  rw [Complex.div_ofReal_im]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_zero, mul_one, zero_add]
  exact div_neg_of_neg_of_pos (by linarith) hden_pos

private lemma dragonEdges_R_inter {h : ℝ} (hlo : (9 : ℝ) / 25 ≤ h) (hhi : h ≤ 87 / 200) :
    ∀ (n : ℕ) (i j : ℕ) (hi : i < 2 ^ n) (hj : j < 2 ^ n),
      let e := (dragonEdges h n)[i]'(by rw [dragonEdges_length]; exact hi)
      let f := (dragonEdges h n)[j]'(by rw [dragonEdges_length]; exact hj)
      segment ℝ e.1 e.2 ∩ segment ℝ (R h f.1) (R h f.2) =
        if i = 0 ∧ j = 0 then {0} else ∅
  | 0, i, j, hi, hj => by
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0
      simp only [dragonEdges, List.getElem_cons_zero, and_self, ↓reduceIte, R, mul_zero]
      ext p
      constructor
      · rintro ⟨⟨t1, s1, ht1, hs1, hts1, hp1⟩, ⟨t2, s2, ht2, hs2, hts2, hp2⟩⟩
        have him1 : p.im = 0 := by rw [← hp1]; simp
        have him2 : p.im = s2 * (R h 1).im := by
          rw [← hp2]; simp [R]
        have hneg : (R h 1).im < 0 := R_one_im_neg (by linarith)
        have hs20 : s2 = 0 := by nlinarith
        simp only [Set.mem_singleton_iff]
        rw [← hp2, hs20]
        simp
      · intro hp
        simp only [Set.mem_singleton_iff] at hp
        subst hp
        exact ⟨left_mem_segment ℝ 0 1, left_mem_segment ℝ 0 ((w0 h - 1) / w0 h * 1)⟩
  | n + 1, i, j, hi, hj => by
      dsimp only
      by_cases hiL : i < 2 ^ n
      · by_cases hjL : j < 2 ^ n
        · rw [dragonEdges_getElem_left h n hiL, dragonEdges_getElem_left h n hjL]
          simp only [mapEdge]
          rw [R_T1_comm, R_T1_comm]
          have hT1_form : ∀ z, T1 h z = 0 + w0 h * z := fun z => by simp [T1]
          simp only [hT1_form]
          rw [affine_inter_segment (w0_ne_zero h)]
          rw [dragonEdges_R_inter hlo hhi n i j hiL hjL]
          split_ifs <;> simp
        · push Not at hjL
          have hne : ¬ (i = 0 ∧ j = 0) := by
            have : 0 < 2 ^ n := by positivity
            omega
          rw [if_neg hne]
          rw [dragonEdges_getElem_left h n hiL, dragonEdges_getElem_right h n hjL hj]
          simp only [mapEdge, Prod.swap]
          rw [segment_symm ℝ (R h (T2 h _)) (R h (T2 h _))]
          set e' := (dragonEdges h n)[i]'(by rw [dragonEdges_length]; exact hiL)
          set f' := (dragonEdges h n)[2 ^ (n + 1) - 1 - j]'(by rw [dragonEdges_length]; omega)
          have he' := dragonEdges_inHull hlo hhi n e' (List.getElem_mem _)
          have hf' := dragonEdges_inHull hlo hhi n f' (List.getElem_mem _)
          have hform1 : ∀ z, T1 h z = 0 + w0 h * z := fun z => by simp [T1]
          have hform2 : ∀ z, R h (T2 h z) =
              ((w0 h - 1) / w0 h) + ((w0 h - 1) / w0 h * (w0 h - 1)) * z :=
            fun z => by simp [R, T2]; ring
          simp only [hform1, hform2]
          apply affine_segment_disjoint _ he'.1 he'.2 hf'.1 hf'.2
          intro z w hz hw
          rw [← hform1, ← hform2]
          exact sep_T1_RT2 hlo hhi hz hw
      · push Not at hiL
        have hne : ¬ (i = 0 ∧ j = 0) := by
          have : 0 < 2 ^ n := by positivity
          omega
        rw [if_neg hne]
        by_cases hjL : j < 2 ^ n
        · rw [dragonEdges_getElem_right h n hiL hi, dragonEdges_getElem_left h n hjL]
          simp only [mapEdge, Prod.swap]
          rw [segment_symm ℝ (T2 h _) (T2 h _)]
          set e' := (dragonEdges h n)[2 ^ (n + 1) - 1 - i]'(by rw [dragonEdges_length]; omega)
          set f' := (dragonEdges h n)[j]'(by rw [dragonEdges_length]; exact hjL)
          have he' := dragonEdges_inHull hlo hhi n e' (List.getElem_mem _)
          have hf' := dragonEdges_inHull hlo hhi n f' (List.getElem_mem _)
          have hform1 : ∀ z, T2 h z = 1 + (w0 h - 1) * z := fun z => rfl
          have hform2 : ∀ z, R h (T1 h z) = 0 + (w0 h - 1) * z := by
            intro z; simp only [R, T1]; have hw0 := w0_ne_zero h; field_simp; ring
          simp only [hform1, hform2]
          apply affine_segment_disjoint _ he'.1 he'.2 hf'.1 hf'.2
          intro z w hz hw
          rw [← hform1, ← hform2]
          exact sep_T2_RT1 hlo hhi hz hw
        · push Not at hjL
          rw [dragonEdges_getElem_right h n hiL hi, dragonEdges_getElem_right h n hjL hj]
          simp only [mapEdge, Prod.swap]
          rw [segment_symm ℝ (T2 h _) (T2 h _), segment_symm ℝ (R h (T2 h _)) (R h (T2 h _))]
          set e' := (dragonEdges h n)[2 ^ (n + 1) - 1 - i]'(by rw [dragonEdges_length]; omega)
          set f' := (dragonEdges h n)[2 ^ (n + 1) - 1 - j]'(by rw [dragonEdges_length]; omega)
          have he' := dragonEdges_inHull hlo hhi n e' (List.getElem_mem _)
          have hf' := dragonEdges_inHull hlo hhi n f' (List.getElem_mem _)
          have hform1 : ∀ z, T2 h z = 1 + (w0 h - 1) * z := fun z => rfl
          have hform2 : ∀ z, R h (T2 h z) =
              ((w0 h - 1) / w0 h) + ((w0 h - 1) / w0 h * (w0 h - 1)) * z :=
            fun z => by simp [R, T2]; ring
          simp only [hform2]
          simp only [hform1]
          apply affine_segment_disjoint _ he'.1 he'.2 hf'.1 hf'.2
          intro z w hz hw
          rw [← hform1, ← hform2]
          exact sep_T2_RT2 hlo hhi hz hw

private lemma dragonEdges_avoids {α : ℝ}
    (hlo : (9 : ℝ) / 25 ≤ Real.tan ((Real.pi - α) / 2) / 2)
    (hhi : Real.tan ((Real.pi - α) / 2) / 2 ≤ 87 / 200) :
    ∀ (n : ℕ) (i j : ℕ) (hi : i < 2 ^ n) (hj : j < 2 ^ n), i < j →
      let h := Real.tan ((Real.pi - α) / 2) / 2
      let e := (dragonEdges h n)[i]'(by rw [dragonEdges_length]; exact hi)
      let f := (dragonEdges h n)[j]'(by rw [dragonEdges_length]; exact hj)
      segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 =
        if i + 1 = j then {e.2} else ∅
  | 0, i, j, hi, hj, hij => by omega
  | 1, i, j, hi, hj, hij => by
      dsimp only
      set h := Real.tan ((Real.pi - α) / 2) / 2
      have hi0 : i = 0 := by omega
      have hj1 : j = 1 := by omega
      subst hi0; subst hj1
      have he0 : (dragonEdges h 1)[0]'(by rw [dragonEdges_length]; norm_num) = (0, w0 h) := by
        simp [dragonEdges, mapEdge, T1]
      have hf1 : (dragonEdges h 1)[1]'(by rw [dragonEdges_length]; norm_num) = (w0 h, 1) := by
        simp [dragonEdges, revEdges, mapEdge, T2]
      rw [he0, hf1]
      simp only [Nat.reduceAdd, ↓reduceIte]
      ext p
      constructor
      · rintro ⟨⟨t1, s1, ht1, hs1, hts1, hp1⟩, ⟨t2, s2, ht2, hs2, hts2, hp2⟩⟩
        have hre1 : p.re = s1 / 2 := by
          rw [← hp1]; simp [w0]; ring
        have hre2 : p.re = 1 / 2 + s2 / 2 := by
          rw [← hp2]; simp [w0]; linarith
        have hs1_eq : s1 = 1 := by linarith
        have ht1_eq : t1 = 0 := by linarith
        simp only [Set.mem_singleton_iff]
        rw [← hp1, ht1_eq, hs1_eq]
        simp
      · intro hp
        simp only [Set.mem_singleton_iff] at hp
        subst hp
        exact ⟨right_mem_segment ℝ 0 (w0 h), left_mem_segment ℝ (w0 h) 1⟩
  | n + 2, i, j, hi, hj, hij => by
      dsimp only
      set h := Real.tan ((Real.pi - α) / 2) / 2
      have h2pow : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
      have h2pow1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      have hpos : 0 < 2 ^ n := by positivity
      by_cases hjL : j < 2 ^ (n + 1)
      · have hiL : i < 2 ^ (n + 1) := lt_trans hij hjL
        rw [dragonEdges_getElem_left h (n + 1) hiL, dragonEdges_getElem_left h (n + 1) hjL]
        simp only [mapEdge]
        have hT1_form : ∀ z, T1 h z = 0 + w0 h * z := fun z => by simp [T1]
        simp only [hT1_form]
        rw [affine_inter_segment (w0_ne_zero h)]
        rw [dragonEdges_avoids hlo hhi (n + 1) i j hiL hjL hij]
        split_ifs <;> simp [h]
      · push Not at hjL
        by_cases hiR : 2 ^ (n + 1) ≤ i
        · rw [dragonEdges_getElem_right h (n + 1) hiR hi,
              dragonEdges_getElem_right h (n + 1) hjL hj]
          simp only [mapEdge, Prod.swap]
          set i' := 2 ^ (n + 1 + 1) - 1 - i
          set j' := 2 ^ (n + 1 + 1) - 1 - j
          have hj'i' : j' < i' := by omega
          have hi'lt : i' < 2 ^ (n + 1) := by omega
          have hj'lt : j' < 2 ^ (n + 1) := by omega
          set e' := (dragonEdges h (n + 1))[i']'(by rw [dragonEdges_length]; exact hi'lt)
          set f' := (dragonEdges h (n + 1))[j']'(by rw [dragonEdges_length]; exact hj'lt)
          rw [segment_symm ℝ (T2 h e'.2) (T2 h e'.1), segment_symm ℝ (T2 h f'.2) (T2 h f'.1),
              Set.inter_comm]
          have hT2_form : ∀ z, T2 h z = 1 + (w0 h - 1) * z := fun z => rfl
          simp only [hT2_form]
          rw [affine_inter_segment (w0_sub_one_ne_zero h)]
          rw [dragonEdges_avoids hlo hhi (n + 1) j' i' hj'lt hi'lt hj'i']
          have hiff : j' + 1 = i' ↔ i + 1 = j := by omega
          by_cases hadj : i + 1 = j
          · rw [if_pos (hiff.mpr hadj), if_pos hadj]
            simp only [Set.image_singleton]
            have hch := (edgesOf_vertices_and_chain α (n + 1)).2
            have hlink := isChain_getElem (dragonEdges h (n + 1)) 1 hch j'
              (by rw [dragonEdges_length]; omega)
            have hj'succ : j' + 1 = i' := hiff.mpr hadj
            simp only [hj'succ] at hlink
            exact congrArg (fun z => {1 + (w0 h - 1) * z}) hlink
          · rw [if_neg (mt hiff.mp hadj), if_neg hadj, Set.image_empty]
        · push Not at hiR
          -- Cross-half case: i < 2^(n+1) <= j < 2^(n+2)
          rw [dragonEdges_getElem_left h (n + 1) hiR, dragonEdges_getElem_right h (n + 1) hjL hj]
          simp only [mapEdge, Prod.swap]
          set jrev := 2 ^ (n + 1 + 1) - 1 - j
          have hjrev_lt : jrev < 2 ^ (n + 1) := by omega
          by_cases hi0 : i < 2 ^ n
          · -- i in T11 block
            have hnotadj : i + 1 ≠ j := by omega
            rw [if_neg hnotadj]
            rw [dragonEdges_getElem_left h n hi0]
            simp only [mapEdge]
            set e' := (dragonEdges h n)[i]'(by rw [dragonEdges_length]; exact hi0)
            have he' := dragonEdges_inHull hlo hhi n e' (List.getElem_mem _)
            by_cases hjrev0 : jrev < 2 ^ n
            · -- j in T21 block
              rw [dragonEdges_getElem_left h n hjrev0]
              simp only [mapEdge]
              rw [segment_symm ℝ (T2 h (T1 h _)) (T2 h (T1 h _))]
              set f' := (dragonEdges h n)[jrev]'(by rw [dragonEdges_length]; exact hjrev0)
              have hf' := dragonEdges_inHull hlo hhi n f' (List.getElem_mem _)
              have hform1 : ∀ z, T1 h (T1 h z) = 0 + (w0 h * w0 h) * z :=
                fun z => by simp [T1]; ring
              have hform2 : ∀ z, T2 h (T1 h z) = 1 + ((w0 h - 1) * w0 h) * z :=
                fun z => by simp [T1, T2]; ring
              simp only [hform1, hform2]
              apply affine_segment_disjoint _ he'.1 he'.2 hf'.1 hf'.2
              intro z w hz hw
              rw [← hform1, ← hform2]
              exact sep_T11_T21 hlo hhi hz hw
            · -- j in T22 block
              push Not at hjrev0
              rw [dragonEdges_getElem_right h n hjrev0 hjrev_lt]
              simp only [mapEdge, Prod.swap]
              set f' := (dragonEdges h n)[2 ^ (n + 1) - 1 - jrev]'(by rw [dragonEdges_length]; omega)
              have hf' := dragonEdges_inHull hlo hhi n f' (List.getElem_mem _)
              have hform1 : ∀ z, T1 h (T1 h z) = 0 + (w0 h * w0 h) * z :=
                fun z => by simp [T1]; ring
              have hform2 : ∀ z, T2 h (T2 h z) = (1 + (w0 h - 1)) + ((w0 h - 1) * (w0 h - 1)) * z :=
                fun z => by simp [T2]; ring
              simp only [hform1, hform2]
              apply affine_segment_disjoint _ he'.1 he'.2 hf'.1 hf'.2
              intro z w hz hw
              rw [← hform1, ← hform2]
              exact sep_T11_T22 hlo hhi hz hw
          · -- i in T12 block (2^n <= i < 2^(n+1))
            push Not at hi0
            rw [dragonEdges_getElem_right h n hi0 hiR]
            simp only [mapEdge, Prod.swap]
            set i' := 2 ^ (n + 1) - 1 - i
            have hi'_lt : i' < 2 ^ n := by omega
            set e' := (dragonEdges h n)[i']'(by rw [dragonEdges_length]; exact hi'_lt)
            have he' := dragonEdges_inHull hlo hhi n e' (List.getElem_mem _)
            by_cases hjrev0 : jrev < 2 ^ n
            · -- j in T21 block
              have hnotadj : i + 1 ≠ j := by omega
              rw [if_neg hnotadj]
              rw [dragonEdges_getElem_left h n hjrev0]
              simp only [mapEdge]
              rw [segment_symm ℝ (T1 h (T2 h _)) (T1 h (T2 h _)),
                  segment_symm ℝ (T2 h (T1 h _)) (T2 h (T1 h _))]
              set f' := (dragonEdges h n)[jrev]'(by rw [dragonEdges_length]; exact hjrev0)
              have hf' := dragonEdges_inHull hlo hhi n f' (List.getElem_mem _)
              have hform1 : ∀ z, T1 h (T2 h z) = w0 h + (w0 h * (w0 h - 1)) * z :=
                fun z => by simp [T1, T2]; ring
              have hform2 : ∀ z, T2 h (T1 h z) = 1 + ((w0 h - 1) * w0 h) * z :=
                fun z => by simp [T1, T2]; ring
              simp only [hform1, hform2]
              apply affine_segment_disjoint _ he'.1 he'.2 hf'.1 hf'.2
              intro z w hz hw
              rw [← hform1, ← hform2]
              exact sep_T12_T21 hlo hhi hz hw
            · -- j in T22 block: use T2(T2(z)) = T1(T2(R(z))) and dragonEdges_R_inter!
              push Not at hjrev0
              rw [dragonEdges_getElem_right h n hjrev0 hjrev_lt]
              simp only [mapEdge, Prod.swap]
              set j' := 2 ^ (n + 1) - 1 - jrev
              have hj'_lt : j' < 2 ^ n := by omega
              rw [segment_symm ℝ (T1 h (T2 h _)) (T1 h (T2 h _))]
              rw [T2_T2_eq_T1_T2_R, T2_T2_eq_T1_T2_R]
              have hform12 : ∀ z, T1 h (T2 h z) = w0 h + (w0 h * (w0 h - 1)) * z :=
                fun z => by simp [T1, T2]; ring
              have ha12 : w0 h * (w0 h - 1) ≠ 0 :=
                mul_ne_zero (w0_ne_zero h) (w0_sub_one_ne_zero h)
              simp only [hform12]
              rw [affine_inter_segment ha12]
              rw [dragonEdges_R_inter hlo hhi n i' j' hi'_lt hj'_lt]
              have hiff : (i' = 0 ∧ j' = 0) ↔ i + 1 = j := by omega
              by_cases hadj : i + 1 = j
              · rw [if_pos (hiff.mpr hadj), if_pos hadj]
                simp only [Set.image_singleton]
                have hi'0 : i' = 0 := (hiff.mpr hadj).1
                have hfirst : e'.1 = 0 := by
                  have := dragonEdges_first h n
                  simpa [e', hi'0] using this
                rw [hfirst]
              · rw [if_neg (mt hiff.mp hadj), if_neg hadj, Set.image_empty]

end OMA.P_arxiv_2601_00727

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_00727.main := by
  intro α n hα1 hα2
  obtain ⟨hlo, hhi⟩ := OMA.P_arxiv_2601_00727.h_bounds hα1 hα2
  unfold OMA.S_arxiv_2601_00727.AvoidsIntersections
  dsimp only
  set h := Real.tan ((Real.pi - α) / 2) / 2
  have hedges : (OMA.S_arxiv_2601_00727.vertices α n).zip
      ((OMA.S_arxiv_2601_00727.vertices α n).drop 1) =
      OMA.P_arxiv_2601_00727.dragonEdges h n :=
    (OMA.P_arxiv_2601_00727.edgesOf_vertices_and_chain α n).1
  rw [hedges]
  intro i j hij
  have hi : i.val < 2 ^ n :=
    lt_of_lt_of_eq i.isLt (OMA.P_arxiv_2601_00727.dragonEdges_length h n)
  have hj : j.val < 2 ^ n :=
    lt_of_lt_of_eq j.isLt (OMA.P_arxiv_2601_00727.dragonEdges_length h n)
  simpa only [List.get_eq_getElem] using
    OMA.P_arxiv_2601_00727.dragonEdges_avoids hlo hhi n i.val j.val hi hj hij
