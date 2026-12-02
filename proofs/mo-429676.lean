import OMAStatements.S_mo_429676
/- References:
Jean Legall, Unbounded solution but bounded Euler discretization, 2022, https://mathoverflow.net/questions/429676
-/

namespace OMA.ParabolicEuler

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma glue (f g f' g' : ℝ → ℝ) (c : ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hval : f c = g c) (hslope : f' c = g' c) (x : ℝ) :
    HasDerivAt (fun t => if t ≤ c then f t else g t)
      (if x ≤ c then f' x else g' x) x := by
  rcases lt_trichotomy x c with h | h | h
  · rw [if_pos h.le]
    apply (hf x).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    simp [ht.le]
  · subst x
    rw [if_pos le_rfl]
    have hl : HasDerivWithinAt (fun t => if t ≤ c then f t else g t) (f' c)
        (Set.Iic c) c :=
      (hf c).hasDerivWithinAt.congr (fun t ht => if_pos ht) (if_pos le_rfl)
    have hr : HasDerivWithinAt (fun t => if t ≤ c then f t else g t) (f' c)
        (Set.Ici c) c := by
      rw [hslope]
      apply (hg c).hasDerivWithinAt.congr
      · intro t ht
        change c ≤ t at ht
        rcases eq_or_lt_of_le ht with rfl | ht
        · rwa [if_pos le_rfl]
        · exact if_neg ht.not_ge
      · rwa [if_pos le_rfl]
    exact (hl.union hr).hasDerivAt (by rw [Set.Iic_union_Ici]; exact Filter.univ_mem)
  · rw [if_neg h.not_ge]
    apply (hg x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    simp [ht.not_ge]

noncomputable def ramp (u : ℝ) : ℝ := if u ≤ 0 then u ^ 2 else 0

noncomputable def rampSlope (u : ℝ) : ℝ := if u ≤ 0 then 2 * u else 0

lemma ramp_deriv (u : ℝ) : HasDerivAt ramp (rampSlope u) u := by
  apply glue (f := fun x => x ^ 2) (g := fun _ => 0) (f' := fun x => 2 * x)
    (g' := fun _ => 0) (c := 0)
  · intro x
    simpa using (hasDerivAt_pow 2 x)
  · intro x
    exact hasDerivAt_const x 0
  · norm_num
  · norm_num

noncomputable def cut (z : ℝ) : ℝ := ramp (ramp z - 1)

noncomputable def cutSlope (z : ℝ) : ℝ := rampSlope (ramp z - 1) * rampSlope z

lemma cut_deriv (z : ℝ) : HasDerivAt cut (cutSlope z) z :=
  (ramp_deriv _).comp z ((ramp_deriv z).sub_const 1)

lemma cut_nonneg (z : ℝ) : 0 ≤ cut z := by
  unfold cut ramp
  split_ifs <;> positivity

lemma cut_of_nonneg {z : ℝ} (hz : 0 ≤ z) : cut z = 1 ∧ cutSlope z = 0 := by
  rcases hz.eq_or_lt with rfl | hz
  · norm_num [cut, cutSlope, ramp, rampSlope]
  · norm_num [cut, cutSlope, ramp, rampSlope, hz.not_ge]

lemma cut_of_left {z : ℝ} (hz : z ≤ -1) : cut z = 0 ∧ cutSlope z = 0 := by
  have h₁ : z ≤ 0 := by linarith
  have h₂ : 1 ≤ z ^ 2 := by nlinarith
  rcases h₂.eq_or_lt with h | h
  · have h' : z ^ 2 - 1 = 0 := by linarith
    simp [cut, cutSlope, ramp, rampSlope, h₁, h']
  · have h' : ¬ z ^ 2 - 1 ≤ 0 := by linarith
    simp [cut, cutSlope, ramp, rampSlope, h₁, h']

lemma cut_of_middle {z : ℝ} (hl : -1 ≤ z) (hr : z ≤ 0) :
    cut z = (1 - z ^ 2) ^ 2 ∧ cutSlope z = -4 * z * (1 - z ^ 2) := by
  have hp := mul_nonneg (show 0 ≤ 1 + z by linarith) (show 0 ≤ 1 - z by linarith)
  have h : z ^ 2 - 1 ≤ 0 := by nlinarith
  simp only [cut, cutSlope, ramp, rampSlope, if_pos hr, if_pos h]
  constructor <;> ring

lemma cutSlope_nonneg (z : ℝ) : 0 ≤ cutSlope z := by
  unfold cutSlope rampSlope
  split_ifs with h₁ h₂
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  all_goals simp

noncomputable def squash (w : ℝ) : ℝ :=
  if w ≤ 0 then 1 / (2 * (1 - w)) else 1 - 1 / (2 * (1 + w))

noncomputable def squashSlope (w : ℝ) : ℝ := 1 / (2 * (1 + |w|) ^ 2)

lemma squashSlope_pos (w : ℝ) : 0 < squashSlope w := by
  unfold squashSlope
  positivity

lemma squash_of_nonneg {w : ℝ} (h : 0 ≤ w) :
    squash w = 1 - 1 / (2 * (1 + w)) := by
  rcases h.eq_or_lt with rfl | h
  · norm_num [squash]
  · simp [squash, h.not_ge]

lemma squash_bounds (w : ℝ) : 0 < squash w ∧ squash w < 1 := by
  unfold squash
  split_ifs with h
  · have hd : 0 < 2 * (1 - w) := by linarith
    exact ⟨one_div_pos.mpr hd, (div_lt_iff₀ hd).2 (by linarith)⟩
  · have hd : 0 < 2 * (1 + w) := by linarith
    have h₁ : 1 / (2 * (1 + w)) < 1 := (div_lt_iff₀ hd).2 (by linarith)
    have h₂ := one_div_pos.mpr hd
    constructor <;> linarith

lemma squash_half {w : ℝ} (hw : 0 ≤ w) : 1 / 2 ≤ squash w := by
  rw [squash_of_nonneg hw]
  have hd : 0 < 2 * (1 + w) := by linarith
  have h : 1 / (2 * (1 + w)) ≤ 1 / 2 := (div_le_div_iff₀ hd (by norm_num)).2 (by linarith)
  linarith

lemma squash_deriv (w : ℝ) : HasDerivAt squash (squashSlope w) w := by
  let f : ℝ → ℝ := fun x => 1 / (2 * (1 - x))
  let g : ℝ → ℝ := fun x => 1 - 1 / (2 * (1 + x))
  have hf (x : ℝ) (hx : x ≤ 0) : HasDerivAt f (squashSlope x) x := by
    have hd : 2 * (1 - x) ≠ 0 := by linarith
    have hd' : 1 - x ≠ 0 := by linarith
    have h := (hasDerivAt_const x (1 : ℝ)).div
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul 2) hd
    have he : (0 * (2 * (1 - x)) - 1 * (2 * (0 - 1))) / (2 * (1 - x)) ^ 2 = squashSlope x := by
      rw [squashSlope, abs_of_nonpos hx]
      apply (div_eq_div_iff (pow_ne_zero _ hd) (mul_ne_zero (by norm_num) (pow_ne_zero _ hd'))).2
      ring
    rw [← he]
    exact h
  have hg (x : ℝ) (hx : 0 ≤ x) : HasDerivAt g (squashSlope x) x := by
    have hd : 2 * (1 + x) ≠ 0 := by linarith
    have hd' : 1 + x ≠ 0 := by linarith
    have h := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_const x (1 : ℝ)).div
      (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).const_mul 2) hd)
    have he : 0 - (0 * (2 * (1 + x)) - 1 * (2 * (0 + 1))) / (2 * (1 + x)) ^ 2 =
        squashSlope x := by
      rw [squashSlope, abs_of_nonneg hx]
      rw [zero_sub, ← neg_div]
      apply (div_eq_div_iff (pow_ne_zero _ hd) (mul_ne_zero (by norm_num) (pow_ne_zero _ hd'))).2
      ring
    rw [← he]
    exact h
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · apply (hf w hw.le).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hw] with t ht
    simp [squash, f, ht.le]
  · have hl := (hf 0 le_rfl).hasDerivWithinAt (s := Set.Iic 0)
    have hr := (hg 0 le_rfl).hasDerivWithinAt (s := Set.Ici 0)
    have hlf := hl.congr (f₁ := squash)
      (fun t ht => if_pos ht) (by norm_num [squash, f])
    have hrg := hr.congr (f₁ := squash)
      (fun t ht => squash_of_nonneg ht) (by norm_num [squash, g])
    exact (hlf.union hrg).hasDerivAt (by rw [Set.Iic_union_Ici]; exact Filter.univ_mem)
  · apply (hg w hw.le).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hw] with t ht
    exact squash_of_nonneg ht.le

noncomputable def point (x y : ℝ) : Plane :=
  EuclideanSpace.single 0 x + EuclideanSpace.single 1 y

noncomputable def first : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
noncomputable def second : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1

@[simp] lemma first_point (x y : ℝ) : first (point x y) = x := by
  simp [point, first, EuclideanSpace.proj, EuclideanSpace.single]

@[simp] lemma second_point (x y : ℝ) : second (point x y) = y := by
  simp [point, second, EuclideanSpace.proj, EuclideanSpace.single]

lemma point_coords (p : Plane) : point (first p) (second p) = p := by
  ext i
  fin_cases i
  · exact first_point (first p) (second p)
  · exact second_point (first p) (second p)

lemma toDual_point (x y : ℝ) :
    InnerProductSpace.toDual ℝ Plane (point x y) = x • first + y • second := by
  ext p
  change inner ℝ (point x y) p = _
  simp [point, inner_add_left, EuclideanSpace.inner_single_left, first, second,
    EuclideanSpace.proj]

/- The gradient of the auxiliary coordinate is tangent to each parabola of constant height. -/
noncomputable def height (p : Plane) : ℝ := second p - (first p) ^ 2
noncomputable def coordinate (p : Plane) : ℝ := first p * Real.exp (2 * second p)
noncomputable def profile (z : ℝ) : ℝ := cut z + cut (-z) - 1

noncomputable def potential (p : Plane) : ℝ :=
  squash (coordinate p) * profile (height p) + 1 - cut (height p)

noncomputable def tangent (p : Plane) : ℝ :=
  profile (height p) * squashSlope (coordinate p) * Real.exp (2 * second p)

noncomputable def downward (p : Plane) : ℝ :=
  (1 - squash (coordinate p)) * cutSlope (height p) +
    squash (coordinate p) * cutSlope (-height p)

noncomputable def field (p : Plane) : Plane :=
  point (tangent p + 2 * first p * downward p) (2 * first p * tangent p - downward p)

lemma potential_deriv (p : Plane) : HasGradientAt potential (field p) p := by
  rw [hasGradientAt_iff_hasFDerivAt, field, toDual_point]
  have hx := first.hasFDerivAt (x := p)
  have hy := second.hasFDerivAt (x := p)
  have hz : HasFDerivAt height (second - (2 * first p) • first) p := by
    have hh : HasFDerivAt height (second - ((2 : ℕ) • first p ^ (2 - 1)) • first) p :=
      hy.sub (hx.pow 2)
    simpa [two_nsmul, two_mul] using hh
  have hE := (Real.hasDerivAt_exp (2 * second p)).comp_hasFDerivAt p (hy.const_mul 2)
  have hw := hx.mul hE
  have hB := (squash_deriv (coordinate p)).comp_hasFDerivAt p hw
  have hu := (cut_deriv (height p)).comp_hasFDerivAt p hz
  have hv := (cut_deriv (-height p)).comp_hasFDerivAt p hz.neg
  have hG := ((hB.mul ((hu.add hv).sub_const 1)).add_const 1).sub hu
  refine hG.congr_fderiv ?_
  ext q
  simp [tangent, downward, coordinate, profile, mul_assoc]
  ring


lemma profile_nonneg (z : ℝ) : 0 ≤ profile z := by
  rcases le_total 0 z with h | h
  · simpa [profile, (cut_of_nonneg h).1] using cut_nonneg (-z)
  · simpa [profile, (cut_of_nonneg (neg_nonneg.mpr h)).1] using cut_nonneg z

lemma tangent_nonneg (p : Plane) : 0 ≤ tangent p :=
  mul_nonneg (mul_nonneg (profile_nonneg _) (squashSlope_pos _).le) (Real.exp_pos _).le

lemma downward_nonneg (p : Plane) : 0 ≤ downward p := by
  unfold downward
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr (squash_bounds _).2.le) (cutSlope_nonneg _))
    (mul_nonneg (squash_bounds _).1.le (cutSlope_nonneg _))

lemma field_of_outside (p : Plane) (h : height p ≤ -1 ∨ 1 ≤ height p) : field p = 0 := by
  have hzero : point 0 0 = 0 := by simpa using point_coords (0 : Plane)
  rcases h with h | h
  · have hu := cut_of_left h
    have hv := cut_of_nonneg (show 0 ≤ -height p by linarith)
    simp [field, tangent, downward, profile, hu.1, hu.2, hv.1, hv.2, hzero]
  · have hu := cut_of_nonneg (show 0 ≤ height p by linarith)
    have hv := cut_of_left (show -height p ≤ -1 by linarith)
    simp [field, tangent, downward, profile, hu.1, hu.2, hv.1, hv.2, hzero]

lemma squashSlope_mul_le_gap {x e : ℝ} (hx : 1 ≤ x) (he : 0 < e) :
    squashSlope (x * e) * e ≤ 1 - squash (x * e) := by
  have hw : 0 ≤ x * e := mul_nonneg (by linarith) he.le
  have hd : 0 < 2 * (1 + x * e) ^ 2 := by positivity
  have hd' : 1 + x * e ≠ 0 := by positivity
  have hew : e ≤ 1 + x * e := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) he.le]
  rw [squashSlope, abs_of_nonneg hw, squash_of_nonneg hw]
  calc
    1 / (2 * (1 + x * e) ^ 2) * e = e / (2 * (1 + x * e) ^ 2) := by ring
    _ ≤ (1 + x * e) / (2 * (1 + x * e) ^ 2) := div_le_div_of_nonneg_right hew hd.le
    _ = 1 - (1 - 1 / (2 * (1 + x * e))) := by
      field_simp
      ring

lemma negative_side (p : Plane) {c : ℝ} (hx : 1 ≤ first p)
    (hz : -1 < height p) (hc : 0 < c) (hcz : c ≤ -4 * height p) :
    c * tangent p ≤ downward p := by
  have hz' : height p ≤ 0 := by linarith
  have hu := cut_of_middle hz.le hz'
  have hv := cut_of_nonneg (neg_nonneg.mpr hz')
  have hR : 0 ≤ 1 - height p ^ 2 := by
    have h := mul_nonneg (show 0 ≤ 1 + height p by linarith) (show 0 ≤ 1 - height p by linarith)
    nlinarith
  have hc' : c * cut (height p) ≤ cutSlope (height p) := by
    rw [hu.1, hu.2]
    calc
      c * (1 - height p ^ 2) ^ 2 ≤ c * (1 - height p ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hR (sq_nonneg (height p))]) hc.le
      _ ≤ -4 * height p * (1 - height p ^ 2) := mul_le_mul_of_nonneg_right hcz hR
  have ht := squashSlope_mul_le_gap hx (Real.exp_pos (2 * second p))
  change squashSlope (coordinate p) * Real.exp (2 * second p) ≤ 1 - squash (coordinate p) at ht
  have hgap : 0 ≤ 1 - squash (coordinate p) := sub_nonneg.mpr (squash_bounds _).2.le
  simp only [tangent, downward, profile, hv.1, hv.2, add_sub_cancel_right, mul_zero, add_zero]
  calc
    c * (cut (height p) * squashSlope (coordinate p) * Real.exp (2 * second p)) =
        (c * cut (height p)) * (squashSlope (coordinate p) * Real.exp (2 * second p)) := by ring
    _ ≤ cutSlope (height p) * (1 - squash (coordinate p)) :=
      mul_le_mul hc' ht (by positivity [squashSlope_pos (coordinate p)]) (cutSlope_nonneg _)
    _ = (1 - squash (coordinate p)) * cutSlope (height p) := mul_comm _ _

lemma positive_side (p : Plane) {z₀ : ℝ} (hx : 0 ≤ first p)
    (hz : 0 < height p) (hle : height p ≤ z₀) (hz₀ : z₀ < 1) :
    (2 * (1 - z₀ ^ 2)) * height p ≤ downward p := by
  have hu := cut_of_nonneg hz.le
  have hv := cut_of_middle (show -1 ≤ -height p by linarith) (neg_nonpos.mpr hz.le)
  have hb := squash_half (w := coordinate p) (mul_nonneg hx (Real.exp_pos _).le)
  have h₁ : 0 ≤ 1 - height p ^ 2 := by
    have h := mul_nonneg (show 0 ≤ 1 - height p by linarith) (show 0 ≤ 1 + height p by linarith)
    nlinarith
  have h₂ : 1 - z₀ ^ 2 ≤ 1 - height p ^ 2 := by
    have h := mul_nonneg (show 0 ≤ z₀ - height p by linarith)
      (show 0 ≤ z₀ + height p by linarith)
    nlinarith
  simp only [downward, hu.2, mul_zero, zero_add, hv.2, neg_sq]
  calc
    (2 * (1 - z₀ ^ 2)) * height p ≤ (2 * (1 - height p ^ 2)) * height p :=
      mul_le_mul_of_nonneg_right (by linarith) hz.le
    _ = (1 / 2) * (-4 * -height p * (1 - height p ^ 2)) := by ring
    _ ≤ squash (coordinate p) * (-4 * -height p * (1 - height p ^ 2)) :=
      mul_le_mul_of_nonneg_right hb (by nlinarith [mul_nonneg hz.le h₁])

lemma field_on_curve (p : Plane) (hz : height p = 0) :
    downward p = 0 ∧ tangent p = squashSlope (coordinate p) * Real.exp (2 * second p) := by
  have hu := cut_of_nonneg (z := 0) le_rfl
  simp [downward, tangent, profile, hz, hu.1, hu.2]

noncomputable def step (h : ℝ) (p : Plane) : Plane := p + h • field p

lemma step_x (h : ℝ) (p : Plane) :
    first (step h p) - first p = h * (tangent p + 2 * first p * downward p) := by
  simp [step, field, smul_eq_mul]

/- Along an Euler step the quadratic term is present even on the central parabola. -/
lemma step_drop (h : ℝ) (p : Plane) :
    height p - height (step h p) =
      h * (1 + 4 * (first p) ^ 2) * downward p + (first (step h p) - first p) ^ 2 := by
  simp [step, field, height, smul_eq_mul]
  ring

lemma step_drop_ge (h : ℝ) (p : Plane) :
    h * (1 + 4 * (first p) ^ 2) * downward p ≤ height p - height (step h p) := by
  rw [step_drop]
  linarith [sq_nonneg (first (step h p) - first p)]

lemma step_x_lower (h : ℝ) (p : Plane) (hh : 0 ≤ h) :
    first p - first (step h p) ≤ height p - height (step h p) := by
  have h₁ : 0 ≤ h * tangent p := mul_nonneg hh (tangent_nonneg _)
  have h₂ := mul_nonneg (mul_nonneg hh (downward_nonneg p))
    (show 0 ≤ 1 + 4 * (first p) ^ 2 + 2 * first p by
      nlinarith [sq_nonneg (2 * first p + 1)])
  have hl := step_drop_ge h p
  rw [← neg_sub (first (step h p)) (first p), step_x]
  nlinarith only [h₁, h₂, hl]

lemma step_x_upper (h : ℝ) (p : Plane) (hh : 0 ≤ h) {c : ℝ} (hc : 0 < c)
    (ht : c * tangent p ≤ downward p) :
    first (step h p) - first p ≤ (1 / c + 1) * (height p - height (step h p)) := by
  have h₁ : tangent p ≤ downward p / c := (le_div_iff₀ hc).2 (by rwa [mul_comm])
  have h₂ : 2 * first p ≤ 1 + 4 * (first p) ^ 2 := by
    nlinarith [sq_nonneg (2 * first p - 1)]
  have h₃ : h * downward p ≤ h * (1 + 4 * (first p) ^ 2) * downward p := by
    have := mul_nonneg (mul_nonneg hh (downward_nonneg p)) (sq_nonneg (first p))
    nlinarith only [this]
  have h₄ := step_drop_ge h p
  rw [step_x]
  calc
    h * (tangent p + 2 * first p * downward p) =
        h * tangent p + h * (2 * first p) * downward p := by ring
    _ ≤ h * (downward p / c) + h * (1 + 4 * (first p) ^ 2) * downward p :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ hh)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hh) (downward_nonneg p))
    _ ≤ (1 / c + 1) * (height p - height (step h p)) := by
      have h₅ := mul_le_mul_of_nonneg_right (h₃.trans h₄) (one_div_nonneg.mpr hc.le)
      linarith only [h₄, h₅, show h * (downward p / c) = (h * downward p) * (1 / c) by ring,
        show (1 / c + 1) * (height p - height (step h p)) =
          (height p - height (step h p)) * (1 / c) + (height p - height (step h p)) by ring]

lemma extend_bound (f : ℕ → ℝ) (N : ℕ) (B : ℝ) (hf : ∀ n, N ≤ n → f n ≤ B) :
    ∃ M : ℝ, ∀ n, f n ≤ M := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.range (N + 1)) f (by simp)
  refine ⟨max B (f j), fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (hf n hn).trans (le_max_left _ _)
  · exact (hj n (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)

lemma all_active (h : ℝ) (hh : 0 < h) (p : Plane)
    (ha : ∀ n : ℕ, -1 < height ((step h)^[n] p) ∧ height ((step h)^[n] p) < 1) :
    ∃ M : ℝ, ∀ n : ℕ, ‖(step h)^[n] p‖ ≤ M := by
  let P : ℕ → Plane := fun n => (step h)^[n] p
  let X : ℕ → ℝ := fun n => first (P n)
  let Z : ℕ → ℝ := fun n => height (P n)
  change ∀ n, -1 < Z n ∧ Z n < 1 at ha
  have hP (n : ℕ) : P (n + 1) = step h (P n) := Function.iterate_succ_apply' _ _ _
  have hdrop (n : ℕ) :
      Z n - Z (n + 1) =
        h * (1 + 4 * X n ^ 2) * downward (P n) + (X (n + 1) - X n) ^ 2 := by
    simpa only [X, Z, hP] using step_drop h (P n)
  have hm (n : ℕ) : 0 ≤ h * (1 + 4 * X n ^ 2) * downward (P n) :=
    mul_nonneg (mul_nonneg hh.le (by positivity)) (downward_nonneg _)
  have hzmono : Antitone Z := antitone_nat_of_succ_le fun n => by
    linarith only [hdrop n, hm n, sq_nonneg (X (n + 1) - X n)]
  have hxjump (n : ℕ) : X (n + 1) - X n ≤ 2 := by
    have hl := (ha n).2
    have hr := (ha (n + 1)).1
    by_contra! hbig
    have hsq := mul_pos (show 0 < X (n + 1) - X n - 2 by linarith)
      (show 0 < X (n + 1) - X n + 2 by linarith)
    nlinarith only [hl, hr, hsq, hdrop n, hm n]
  have hxsum (n : ℕ) : X 0 - X n ≤ Z 0 - Z n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hc : X n - X (n + 1) ≤ Z n - Z (n + 1) := by
        simpa only [X, Z, hP] using step_x_lower h (P n) hh.le
      linarith only [ih, hc]
  have hupper : ∃ M, ∀ n, X n ≤ M := by
    by_cases hneg : ∃ N, Z N < 0
    · obtain ⟨N, hN⟩ := hneg
      let c : ℝ := -4 * Z N
      have hc : 0 < c := by dsimp [c]; linarith
      let K : ℝ := 1 / c + 1
      have hK : 0 ≤ K := by dsimp [K]; positivity
      have hbound (k : ℕ) :
          X (N + k) ≤ max 3 (X N) + K * (Z N - Z (N + k)) := by
        induction k with
        | zero => simp
        | succ k ih =>
          have hle : N ≤ N + k + 1 := by omega
          have hzn := hzmono hle
          by_cases hx : 1 ≤ X (N + k)
          · have ht : c * tangent (P (N + k)) ≤ downward (P (N + k)) :=
              negative_side _ hx (ha (N + k)).1 hc (by
                change -4 * Z N ≤ -4 * Z (N + k)
                linarith [hzmono (show N ≤ N + k by omega)])
            have hs : X (N + k + 1) - X (N + k) ≤ K * (Z (N + k) - Z (N + k + 1)) := by
              simpa only [X, Z, hP, K] using step_x_upper h (P (N + k)) hh.le hc ht
            rw [Nat.add_succ]
            linarith only [hs, ih, show K * (Z N - Z (N + k + 1)) =
              K * (Z N - Z (N + k)) + K * (Z (N + k) - Z (N + k + 1)) by ring]
          · rw [Nat.add_succ]
            have hnon := mul_nonneg hK (sub_nonneg.mpr hzn)
            linarith only [hxjump (N + k), lt_of_not_ge hx, le_max_left (3 : ℝ) (X N), hnon]
      apply extend_bound X N (max 3 (X N) + K * 2)
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have h₂ : Z N - Z (N + k) ≤ 2 := by linarith [(ha N).2, (ha (N + k)).1]
      exact (hbound k).trans (add_le_add_right (mul_le_mul_of_nonneg_left h₂ hK) _)
    · push Not at hneg
      have hpos (n : ℕ) : 0 < Z n := by
        by_contra! hn
        have hzero : height (P n) = 0 := le_antisymm hn (hneg n)
        obtain ⟨hb, ht⟩ := field_on_curve (P n) hzero
        have hstep : X (n + 1) - X n = h * tangent (P n) := by
          simpa only [X, hP, hb, mul_zero, add_zero] using step_x h (P n)
        have htan : 0 < tangent (P n) := by rw [ht]; exact mul_pos (squashSlope_pos _) (Real.exp_pos _)
        have hsq : 0 < (X (n + 1) - X n) ^ 2 := by rw [hstep]; positivity
        linarith only [hneg (n + 1), hdrop n, hm n, hsq, show Z n = 0 from hzero]
      let C : ℝ := 2 * (1 - Z 0 ^ 2)
      have hC : 0 < C := by
        have hm := mul_pos (show 0 < 1 - Z 0 by linarith [(ha 0).2])
          (show 0 < 1 + Z 0 by linarith [hpos 0])
        dsimp [C]
        nlinarith only [hm]
      refine ⟨1 + 1 / (h * C), fun n => ?_⟩
      by_cases hx : 0 ≤ X n
      · have hb : C * Z n ≤ downward (P n) :=
          positive_side _ hx (hpos n) (hzmono (Nat.zero_le _)) (ha 0).2
        have hmul : h * (1 + 4 * X n ^ 2) * (C * Z n) ≤
            h * (1 + 4 * X n ^ 2) * downward (P n) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        have hfact : h * (1 + 4 * X n ^ 2) * C < 1 := by
          by_contra! hbig
          have hbig' := mul_le_mul_of_nonneg_right hbig (hpos n).le
          linarith only [hbig', hmul, hdrop n, hpos (n + 1),
            sq_nonneg (X (n + 1) - X n),
            show h * (1 + 4 * X n ^ 2) * (C * Z n) =
              (h * (1 + 4 * X n ^ 2) * C) * Z n by ring]
        have hquot : 1 + 4 * X n ^ 2 < 1 / (h * C) := (lt_div_iff₀ (mul_pos hh hC)).2 (by
          calc
            (1 + 4 * X n ^ 2) * (h * C) = h * (1 + 4 * X n ^ 2) * C := by ring
            _ < 1 := hfact)
        nlinarith only [hquot, sq_nonneg (X n - 1), sq_nonneg (X n)]
      · linarith [one_div_pos.mpr (mul_pos hh hC)]
  obtain ⟨A, hA⟩ := hupper
  let B : ℝ := max |A| (|X 0| + 2)
  have hB : 0 ≤ B := (abs_nonneg _).trans (le_max_left _ _)
  have hX (n : ℕ) : |X n| ≤ B := by
    apply abs_le.mpr
    constructor
    · have h₁ : |X 0| + 2 ≤ B := le_max_right _ _
      linarith only [h₁, neg_abs_le (X 0), hxsum n, (ha 0).2, (ha n).1]
    · exact (hA n).trans ((le_abs_self A).trans (le_max_left _ _))
  have hY (n : ℕ) : |second (P n)| ≤ 1 + B ^ 2 := by
    have hZ : |Z n| ≤ 1 := abs_le.mpr ⟨(ha n).1.le, (ha n).2.le⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg (X n)) (hX n) 2
    rw [sq_abs] at hsq
    have h : second (P n) = Z n + X n ^ 2 := by
      change second (P n) = second (P n) - X n ^ 2 + X n ^ 2
      ring
    rw [h]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg (X n))]
    linarith only [hZ, hsq]
  refine ⟨B + (1 + B ^ 2), fun n => ?_⟩
  change ‖P n‖ ≤ _
  calc
    ‖P n‖ = ‖point (X n) (second (P n))‖ := congrArg norm (point_coords (P n)).symm
    _ ≤ |X n| + |second (P n)| := by
      simpa [point, Real.norm_eq_abs] using
        norm_add_le (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) (X n))
          (EuclideanSpace.single (1 : Fin 2) (second (P n)))
    _ ≤ B + (1 + B ^ 2) := add_le_add (hX n) (hY n)

lemma bounded_iterates (h : ℝ) (hh : 0 < h) (p : Plane) :
    ∃ M : ℝ, ∀ n : ℕ, ‖(step h)^[n] p‖ ≤ M := by
  by_cases hstay : ∀ n : ℕ, -1 < height ((step h)^[n] p) ∧ height ((step h)^[n] p) < 1
  · exact all_active h hh p hstay
  · push Not at hstay
    obtain ⟨N, hN⟩ := hstay
    let q := (step h)^[N] p
    have hfix : step h q = q := by
      have hout : height q ≤ -1 ∨ 1 ≤ height q := by
        by_cases hq : height q ≤ -1
        · exact Or.inl hq
        · exact Or.inr (hN (lt_of_not_ge hq))
      simp [step, field_of_outside q hout]
    apply extend_bound (fun n => ‖(step h)^[n] p‖) N ‖q‖
    intro n hn
    have he : n = n - N + N := by omega
    rw [he, Function.iterate_add_apply]
    change ‖(step h)^[n - N] q‖ ≤ ‖q‖
    rw [Function.iterate_fixed hfix]


noncomputable def speed (x : ℝ) : ℝ :=
  squashSlope (x * Real.exp (2 * x ^ 2)) * Real.exp (2 * x ^ 2)

lemma speed_pos (x : ℝ) : 0 < speed x :=
  mul_pos (squashSlope_pos _) (Real.exp_pos _)

lemma speed_le_one {x : ℝ} (hx : 1 ≤ x) : speed x ≤ 1 := by
  unfold speed
  exact (squashSlope_mul_le_gap hx (Real.exp_pos _)).trans (by
    linarith only [(squash_bounds (x * Real.exp (2 * x ^ 2))).1])

/- Extend the reciprocal speed to a clock rate bounded below on the whole line. -/
noncomputable def clockRate (x : ℝ) : ℝ := max 1 (speed x)⁻¹

lemma continuous_clockRate : Continuous clockRate := by
  have hs : Continuous speed := by
    unfold speed squashSlope
    have hf : Continuous (fun x : ℝ => 2 * (1 + |x * Real.exp (2 * x ^ 2)|) ^ 2) := by fun_prop
    exact (continuous_const.div hf (fun x => by positivity)).mul (by fun_prop)
  exact continuous_const.max (hs.inv₀ (fun x => (speed_pos x).ne'))

noncomputable def clock (x : ℝ) : ℝ := ∫ u in (1 : ℝ)..x, clockRate u

lemma clock_deriv (x : ℝ) : HasDerivAt clock (clockRate x) x :=
  intervalIntegral.integral_hasDerivAt_right (continuous_clockRate.intervalIntegrable 1 x)
    (continuous_clockRate.stronglyMeasurableAtFilter _ _) continuous_clockRate.continuousAt

lemma clock_one : clock 1 = 0 := intervalIntegral.integral_same

lemma clock_strictMono : StrictMono clock := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(clock_deriv x).deriv]
  exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

lemma clock_surjective : Function.Surjective clock := by
  have hm : Monotone (fun x => clock x - x) := by
    apply monotone_of_deriv_nonneg (fun x => ((clock_deriv x).sub (hasDerivAt_id x)).differentiableAt)
    intro x
    rw [((clock_deriv x).sub (hasDerivAt_id x)).deriv]
    exact sub_nonneg.mpr (le_max_left _ _)
  intro t
  have h₁ : 1 - |t| ≤ 1 := by linarith [abs_nonneg t]
  have h₂ : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have h₃ : clock (1 - |t|) ≤ t := by linarith [hm h₁, clock_one, neg_abs_le t]
  have h₄ : t ≤ clock (1 + |t|) := by linarith [hm h₂, clock_one, le_abs_self t]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (h₁.trans h₂)
    (fun x _ => (clock_deriv x).continuousAt.continuousWithinAt) ⟨h₃, h₄⟩
  exact ⟨x, hx⟩

noncomputable def clockIso : ℝ ≃o ℝ := clock_strictMono.orderIsoOfSurjective clock clock_surjective

lemma timeCoord_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt clockIso.symm (speed (clockIso.symm t)) t := by
  have hclock : clock (clockIso.symm t) = t := clockIso.apply_symm_apply t
  have hx : 1 ≤ clockIso.symm t := clock_strictMono.le_iff_le.mp (by rwa [clock_one, hclock])
  have hrate : clockRate (clockIso.symm t) = (speed (clockIso.symm t))⁻¹ :=
    max_eq_right ((one_le_inv₀ (speed_pos _)).2 (speed_le_one hx))
  have hd := clock_deriv (clockIso.symm t)
  rw [hrate] at hd
  have hinv := HasDerivAt.of_local_left_inverse clockIso.symm.continuous.continuousAt
    hd (inv_ne_zero (speed_pos _).ne') (Filter.Eventually.of_forall clockIso.apply_symm_apply)
  simpa only [inv_inv] using hinv

lemma deriv_point {x y : ℝ → ℝ} {t dx dy : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun s => point (x s) (y s)) (point dx dy) t := by
  let L (i : Fin 2) := ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))
  have hL (i : Fin 2) (a : ℝ) : L i a = EuclideanSpace.single i a := by
    change (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))) a = _
    rw [ContinuousLinearMap.toSpanSingleton_apply]
    ext j
    change a * (EuclideanSpace.single i (1 : ℝ)).ofLp j = (EuclideanSpace.single i a).ofLp j
    simp only [EuclideanSpace.single_apply]
    split_ifs <;> simp
  have h₁ := (L 0).hasFDerivAt.comp_hasDerivAt t hx
  have h₂ := (L 1).hasFDerivAt.comp_hasDerivAt t hy
  have hsum := h₁.add h₂
  change HasDerivAt (fun s => L 0 (x s) + L 1 (y s)) (L 0 dx + L 1 dy) t at hsum
  simpa only [point, hL] using hsum

noncomputable def trajectory (t : ℝ) : Plane :=
  point (clockIso.symm t) ((clockIso.symm t) ^ 2)

lemma trajectory_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt trajectory (field (trajectory t)) t := by
  have h := timeCoord_deriv ht
  have hp := deriv_point h (h.pow 2)
  have hz : height (trajectory t) = 0 := by simp [trajectory, height]
  obtain ⟨hb, ha⟩ := field_on_curve _ hz
  have ha' : tangent (trajectory t) = speed (clockIso.symm t) := by
    simpa [trajectory, coordinate, speed] using ha
  refine hp.congr_deriv ?_
  rw [field, hb, ha']
  simp [trajectory, two_mul, add_mul]

lemma trajectory_unbounded (M : ℝ) : ∃ t : ℝ, 0 ≤ t ∧ M < ‖trajectory t‖ := by
  let x : ℝ := max 1 (M + 1)
  have hx : 1 ≤ x := le_max_left _ _
  have hMx : M < x := lt_of_lt_of_le (by linarith : M < M + 1) (le_max_right _ _)
  have hcx : clockIso.symm (clock x) = x := clockIso.symm_apply_apply x
  refine ⟨clock x, ?_, ?_⟩
  · rw [← clock_one]
    exact clock_strictMono.monotone hx
  · have hnorm : |first (trajectory (clock x))| ≤ ‖trajectory (clock x)‖ :=
      PiLp.norm_apply_le (trajectory (clock x)) (0 : Fin 2)
    have hfirst : first (trajectory (clock x)) = x := by simp [trajectory, hcx]
    rw [hfirst] at hnorm
    exact hMx.trans_le ((le_abs_self x).trans hnorm)

end OMA.ParabolicEuler

open OMA.ParabolicEuler in
theorem OMA.solution : type_of% @OMA.S_mo_429676.main := by
  refine ⟨2, by norm_num, potential, fun p => (potential_deriv p).hasFDerivAt.differentiableAt,
    ⟨trajectory, ?_, trajectory_unbounded⟩, ?_⟩
  · intro t ht
    rw [(potential_deriv (trajectory t)).gradient]
    exact (trajectory_deriv ht).hasDerivWithinAt
  · intro p
    refine ⟨1, zero_lt_one, fun h hh _ => ?_⟩
    have he : OMA.S_mo_429676.eulerStep potential h = step h := by
      funext q
      rw [OMA.S_mo_429676.eulerStep, step, (potential_deriv q).gradient]
    rw [he]
    exact bounded_iterates h hh p
