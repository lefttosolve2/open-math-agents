import OMAReductions.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1

-- Credit: @dywsy21
-- Source: Cohen, Pohoata, Zakharov (2023), arXiv:2305.18253
-- Source: Cohen, Pohoata, Zakharov, Lower bounds for incidences, arXiv:2409.07658

/-!
# The upper bound for Heilbronn's triangle problem

The point-line strategy is from Sections 1 and 2 of Lower bounds for
incidences. We give a finite argument for selecting the scales. It uses
only the masses of rectangles indexed by two integers.

Choose the number m of levels first, depending on the desired exponent,
and take the base B sufficiently large in terms of m. A flag consists of
a point and a line through it. A box at (i,j) restricts the horizontal
coordinate to width B⁻ⁱ, the slope to width B⁻ʲ, and the residual in the
direction of the center line to width B⁻⁽ⁱ⁺ʲ⁾. We can pass to a subset
where the mass of each occupied box is about B ^ E(i,j). Bounded powers
of B can be lost in these comparisons since m can be taken large.

At scale t inside a box, count triples of flags. The first agrees
approximately with the point of the second and the line of the third.
Their multiplicity is controlled by the mass at (i+t,j+t) times B^t,
by covering the extra vertical range. The resulting lower bound on
incidences is compared with a high-low estimate proved here by computing
the overlap areas of two strips. This gives the mixed difference
inequality Scale.Bound for F(i,j) = -2 E(i,j) - 3(i+j).

If the initial set is too large, the profile F has to grow by a positive
amount per level on average. Moving to deepest points in successive
sublevel sets of F(i,j) - η(i+j) gives a long increasing chain of good
scales. A finite sum of squares argument finds a block where all steps
have nearly the same direction. Exchange the coordinates if necessary.
The mixed difference inequality now improves a lower bound for vertical
growth by η/8 at each iteration, contradicting the upper bound on growth.

Finally choose one anchor per grid cell in the unit square. Each other
point determines a short base to an anchor. The flag estimate yields
a third point close to one of the base lines, and the determinant
formula gives the required area.
-/
namespace Htri

open Filter Finset Classical

/-- A point together with the slope of the line assigned to it. -/
structure Flag where
  x : ℝ
  y : ℝ
  c : ℝ

noncomputable def Flag.inter (p : Flag) : ℝ := p.y - p.c * p.x

/-- Signed vertical displacement of the point of p from the line of q. -/
noncomputable def res (p q : Flag) : ℝ := p.y - q.y - q.c * (p.x - q.x)

def inBox (p : Flag) : Prop := |p.x| ≤ 1 ∧ |p.y| ≤ 1 ∧ |p.c| ≤ 1

def free (S : Finset Flag) (δ : ℝ) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → δ < |res p q|

def Packing : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 0 < m ∧
    ∀ᶠ B : ℝ in atTop, ∀ S : Finset Flag, (∀ p ∈ S, inBox p) →
      free S (32 * (B⁻¹) ^ m) → (S.card : ℝ) ≤ B ^ (((3 : ℝ) / 2 + ε) * m)

noncomputable def inc (S : Finset Flag) (z : Flag → Flag) (r : ℝ) : ℝ :=
  ((S ×ˢ S).filter fun p => |res (z p.1) (z p.2)| ≤ 32 * r).card

noncomputable def pts (S : Finset Flag) (z : Flag → Flag) (p : Flag) (r : ℝ) : ℝ :=
  (S.filter fun q => |(z q).x - (z p).x| ≤ r ∧ |(z q).y - (z p).y| ≤ r).card

noncomputable def lns (S : Finset Flag) (z : Flag → Flag) (p : Flag) (r : ℝ) : ℝ :=
  (S.filter fun q => |(z q).c - (z p).c| ≤ r ∧
    |(z q).inter - (z p).inter| ≤ r).card

def HighLow : Prop := ∀ (B : ℝ) (k : ℕ), 10000 ≤ B → (k : ℝ) ≤ B →
  ∀ (S : Finset Flag) (z : Flag → Flag),
    (∀ p ∈ S, |(z p).x| ≤ 10 ∧ |(z p).y| ≤ 10 ∧ |(z p).c| ≤ 10) →
    ∀ (A D : ℝ), 0 ≤ A → 0 ≤ D →
    (∀ p ∈ S, pts S z p ((B⁻¹) ^ k) ≤ A) →
    (∀ j : ℕ, j ≤ k → ∀ p ∈ S,
      lns S z p (1000000 * (B⁻¹) ^ j) ≤ D * (B ^ (k - j)) ^ 2) →
    inc S z ((B⁻¹) ^ k) ≤ 1024 * B * inc S z ((B⁻¹) ^ (k + 1)) ∨
    inc S z ((B⁻¹) ^ k) ^ 2 * (B⁻¹) ^ k ≤ B ^ 50 * (S.card : ℝ) ^ 2 * A * D

end Htri

namespace Htri.Strip

/- The high-low estimate uses a weighted integral of two finite sums.
Each point contributes a small square and each line a difference of two
strip indicators. A direct determinant computation gives cancellation on
the plane. The cutoff in the first coordinate is Lipschitz, so after
subtracting its value at a crossing, each pair of strips has a small
weighted integral. We sum that bound over slope scales. -/

open MeasureTheory Finset Classical

abbrev Plane := Fin 2 → ℝ

/-- Area in the two coordinates defined by a pair of linear forms. -/
theorem frame (a b c d u v r s : ℝ) (hd : a * d - b * c ≠ 0) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let f := fun x : Plane =>
      if |a * x 0 + b * x 1 - u| ≤ r ∧ |c * x 0 + d * x 1 - v| ≤ s then (1 : ℝ) else 0
    Integrable f ∧ (∫ x, f x) = 4 * r * s / |a * d - b * c| := by
  intro f
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
  let lo : Plane := ![u - r, v - s]
  let hi : Plane := ![u + r, v + s]
  have hd' : LinearMap.det M.toLin' = a * d - b * c := by
    rw [LinearMap.det_toLin', Matrix.det_fin_two]
    rfl
  have hlo : lo ≤ hi := by
    intro i
    fin_cases i <;> simp [lo, hi] <;> linarith
  let E := M.toLin' ⁻¹' Set.Icc lo hi
  have hm : MeasurableSet E :=
    (LinearMap.continuous_of_finiteDimensional M.toLin').measurable measurableSet_Icc
  have hv : volume E = ENNReal.ofReal |(a * d - b * c)⁻¹| * volume (Set.Icc lo hi) := by
    unfold E
    rw [Measure.addHaar_preimage_linearMap volume (hd'.trans_ne hd), hd']
  have heq : f = E.indicator (fun _ => (1 : ℝ)) := by
    funext x
    have he : x ∈ E ↔ |a * x 0 + b * x 1 - u| ≤ r ∧ |c * x 0 + d * x 1 - v| ≤ s := by
      simp only [E, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two,
        lo, hi, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, M,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, abs_le]
      constructor
      · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    by_cases h : x ∈ E
    · rw [Set.indicator_of_mem h]
      exact if_pos (he.mp h)
    · rw [Set.indicator_of_notMem h]
      exact if_neg (mt he.mpr h)
  rw [heq, integrable_indicator_iff hm, integral_indicator_const _ hm]
  constructor
  · exact integrableOn_const (by
      rw [hv]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top isCompact_Icc.measure_lt_top.ne)
  · rw [smul_eq_mul, mul_one, Measure.real_def, hv, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), Real.volume_Icc_pi_toReal hlo,
      Fin.prod_univ_two, abs_inv]
    change _ * ((u + r - (u - r)) * (v + s - (v - s))) = _
    ring

noncomputable def spot (t : ℝ) (p : Flag) (x : Plane) : ℝ :=
  if |x 0 - p.x| ≤ t ∧ |x 1 - p.y| ≤ t then 1 else 0

noncomputable def err (p : Flag) (x : Plane) : ℝ :=
  -p.c * x 0 + x 1 - p.inter

noncomputable def rail (R : ℝ) (p : Flag) (x : Plane) : ℝ :=
  if |x 0| ≤ 100 ∧ |err p x| ≤ 64 * R then 1 else 0

noncomputable def tube (r : ℝ) (p : Flag) (x : Plane) : ℝ :=
  if |err p x| ≤ r then 1 else 0

/-- The two terms have equal integrals on every vertical fiber. -/
noncomputable def wave (B R : ℝ) (p : Flag) (x : Plane) : ℝ :=
  tube (64 * R) p x - 4 * B * tube (16 * (R / B)) p x

theorem spot_area {t : ℝ} (ht : 0 ≤ t) (p : Flag) :
    Integrable (spot t p) ∧ (∫ x, spot t p x) = 4 * t ^ 2 := by
  simpa [spot, sq, mul_assoc] using! frame 1 0 0 1 p.x p.y t t (by norm_num) ht ht

theorem rail_area {R : ℝ} (hR : 0 ≤ R) (p : Flag) :
    Integrable (rail R p) ∧ (∫ x, rail R p x) = 25600 * R := by
  have h := frame 1 0 (-p.c) 1 0 p.inter 100 (64 * R) (by simp) (by norm_num) (by positivity)
  rw [show 4 * (100 : ℝ) * (64 * R) = 25600 * R by ring] at h
  simpa [rail, err, -neg_mul] using! h

theorem cross_area {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (p q : Flag) (hc : q.c ≠ p.c) :
    Integrable (fun x => tube r p x * tube s q x) ∧
    (∫ x, tube r p x * tube s q x) = 4 * r * s / |q.c - p.c| := by
  have hd : -p.c * 1 - 1 * -q.c = q.c - p.c := by ring
  have h := frame (-p.c) 1 (-q.c) 1 p.inter q.inter r s
    (hd.trans_ne (sub_ne_zero.mpr hc)) hr hs
  rw [hd] at h
  have hf : (fun x => tube r p x * tube s q x) =
      (fun x => if |err p x| ≤ r ∧ |err q x| ≤ s then (1 : ℝ) else 0) := by
    funext x
    unfold tube
    split_ifs <;> simp_all only [one_mul, mul_one, mul_zero] <;> tauto
  change Integrable (fun x => tube r p x * tube s q x) ∧
    (∫ x, (fun x => tube r p x * tube s q x) x) = _
  rw [hf]
  simpa only [err, one_mul] using! h


theorem tube_wave {B R r : ℝ} (hB : 0 < B) (hR : 0 < R) (hr : 0 < r)
    (p q : Flag) (hc : q.c ≠ p.c) :
    Integrable (fun x => tube r p x * wave B R q x) ∧
    (∫ x, tube r p x * wave B R q x) = 0 := by
  obtain ⟨hi, ha⟩ := cross_area hr.le (show 0 ≤ 64 * R by positivity) p q hc
  obtain ⟨hi', ha'⟩ := cross_area hr.le (show 0 ≤ 16 * (R / B) by positivity) p q hc
  have e : (fun x => tube r p x * wave B R q x) = fun x =>
      tube r p x * tube (64 * R) q x - 4 * B * (tube r p x * tube (16 * (R / B)) q x) := by
    funext x
    unfold wave
    ring
  constructor
  · rw [e]
    exact hi.sub (hi'.const_mul _)
  · rw [e, integral_sub hi (hi'.const_mul _), integral_const_mul, ha, ha']
    field_simp
    ring

/-- Strip differences are exactly orthogonal on the full plane for distinct slopes. -/
theorem wave_cancel {B R : ℝ} (hB : 0 < B) (hR : 0 < R) (p q : Flag)
    (hc : q.c ≠ p.c) :
    Integrable (fun x => wave B R p x * wave B R q x) ∧
    (∫ x, wave B R p x * wave B R q x) = 0 := by
  obtain ⟨hi, ha⟩ := tube_wave hB hR (show 0 < 64 * R by positivity) p q hc
  obtain ⟨hi', ha'⟩ := tube_wave hB hR (show 0 < 16 * (R / B) by positivity) p q hc
  have e : (fun x => wave B R p x * wave B R q x) = fun x =>
      tube (64 * R) p x * wave B R q x - 4 * B * (tube (16 * (R / B)) p x * wave B R q x) := by
    funext x
    unfold wave
    ring
  constructor
  · rw [e]
    exact hi.sub (hi'.const_mul _)
  · rw [e, integral_sub hi (hi'.const_mul _), integral_const_mul, ha, ha', mul_zero, sub_zero]

/- Weighted Cauchy-Schwarz -/

noncomputable def wt (a : ℝ) := max 0 (100 - |a|)

theorem wt_bounds (a : ℝ) : 0 ≤ wt a ∧ wt a ≤ 100 :=
  ⟨le_max_left _ _, max_le (by norm_num) (sub_le_self _ (abs_nonneg _))⟩

theorem wt_zero {a : ℝ} (ha : 100 ≤ |a|) : wt a = 0 :=
  max_eq_left (sub_nonpos.mpr ha)

theorem wt_lip (a b : ℝ) : |wt a - wt b| ≤ |a - b| := by
  have h : ∀ s t : ℝ, wt s - wt t ≤ |s - t| := by
    intro s t
    apply (max_sub_max_le_max 0 (100 - |s|) 0 (100 - |t|)).trans
    refine max_le (by simp) ?_
    linarith [abs_sub_abs_le_abs_sub t s, abs_sub_comm t s]
  rw [abs_le]
  exact ⟨by linarith [h b a, abs_sub_comm b a], h a b⟩

noncomputable def bracket (f g : Plane → ℝ) (x : Plane) :=
  wt (x 0) * (f x * g x)

noncomputable def entry (f g : Plane → ℝ) := ∫ x, bracket f g x

noncomputable def form (S : Finset Flag) (F G : Flag → Plane → ℝ) :=
  ∑ p ∈ S, ∑ q ∈ S, entry (F p) (G q)

theorem form_eval (S : Finset Flag) (F G : Flag → Plane → ℝ)
    (hf : ∀ p q, Integrable (bracket (F p) (G q))) :
    let f := fun x => ∑ p ∈ S, F p x
    let g := fun x => ∑ p ∈ S, G p x
    Integrable (bracket f g) ∧ entry f g = form S F G := by
  intro f g
  have e : bracket f g = fun x => ∑ p ∈ S, ∑ q ∈ S, bracket (F p) (G q) x := by
    funext x
    simp only [bracket, f, g, sum_mul, mul_sum]
    rw [sum_comm]
  have hi : ∀ p, Integrable (fun x => ∑ q ∈ S, bracket (F p) (G q) x) :=
    fun p => integrable_finsetSum S (fun q _ => hf p q)
  constructor
  · rw [e]
    exact integrable_finsetSum S (fun p _ => hi p)
  · unfold entry form
    rw [e, integral_finsetSum S (fun p _ => hi p)]
    exact sum_congr rfl fun p _ => integral_finsetSum S (fun q _ => hf p q)

/-- Cauchy-Schwarz for weighted finite sums, with all terms integrable. -/
theorem form_cs (S : Finset Flag) (F G : Flag → Plane → ℝ)
    (hf : ∀ p q, Integrable (bracket (F p) (F q)))
    (hg : ∀ p q, Integrable (bracket (G p) (G q)))
    (hfg : ∀ p q, Integrable (bracket (F p) (G q))) :
    form S F G ^ 2 ≤ form S F F * form S G G := by
  let f := fun x => ∑ p ∈ S, F p x
  let g := fun x => ∑ p ∈ S, G p x
  obtain ⟨h₁, e₁⟩ := form_eval S F F hf
  obtain ⟨h₂, e₂⟩ := form_eval S F G hfg
  obtain ⟨h₃, e₃⟩ := form_eval S G G hg
  have h : ∀ t : ℝ, 0 ≤ form S F F * (t * t) + (2 * form S F G) * t + form S G G := by
    intro t
    have hi := h₁.mul_const (t * t)
    have hj := h₂.mul_const (2 * t)
    have hnonneg : 0 ≤ ∫ x, bracket f f x * (t * t) + bracket f g x * (2 * t) + bracket g g x := by
      apply integral_nonneg
      intro x
      change 0 ≤ _
      unfold bracket
      convert mul_nonneg (wt_bounds (x 0)).1 (sq_nonneg (f x * t + g x)) using 1
      ring
    rw [← e₁, ← e₂, ← e₃]
    have hij : Integrable (fun x => bracket f f x * (t * t) + bracket f g x * (2 * t)) := hi.add hj
    rw [integral_add hij h₃, integral_add hi hj, integral_mul_const, integral_mul_const] at hnonneg
    change 0 ≤ entry f f * (t * t) + entry f g * (2 * t) + entry g g at hnonneg
    change 0 ≤ entry f f * (t * t) + 2 * entry f g * t + entry g g
    linarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith

theorem form_nonneg (S : Finset Flag) (F : Flag → Plane → ℝ)
    (hf : ∀ p q, Integrable (bracket (F p) (F q))) : 0 ≤ form S F F := by
  rw [← (form_eval S F F hf).2]
  apply integral_nonneg
  intro x
  exact mul_nonneg (wt_bounds (x 0)).1 (mul_self_nonneg _)

theorem mem_spot (p : Flag) (x : Plane) (t : ℝ) (hx : spot t p x ≠ 0) :
    |x 0 - p.x| ≤ t ∧ |x 1 - p.y| ≤ t := by
  by_contra h
  exact hx (if_neg h)

theorem bounded_spot (p : Flag) (x : Plane) (t : ℝ) : |spot t p x| ≤ 1 := by
  unfold spot
  split <;> norm_num

theorem bounded_wave {B : ℝ} (hB : 1 ≤ B) (R : ℝ) (p : Flag) (x : Plane) :
    |wave B R p x| ≤ 4 * B := by
  unfold wave tube
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem meas_wt : Measurable (fun x : Plane => wt (x 0)) := by
  unfold wt
  fun_prop

theorem meas_tube (r : ℝ) (p : Flag) : Measurable (tube r p) := by
  unfold tube err
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    measurable_const measurable_const

theorem meas_wave (B R : ℝ) (p : Flag) : Measurable (wave B R p) :=
  (meas_tube _ _).sub (measurable_const.mul (meas_tube _ _))

theorem spot_int {t : ℝ} (ht : 0 ≤ t) (p : Flag) (g : Plane → ℝ) (C : ℝ)
    (hg : Measurable g) (hc : ∀ x, |g x| ≤ C) : Integrable (bracket (spot t p) g) := by
  have hi := (spot_area ht p).1
  have h : bracket (spot t p) g = fun x => wt (x 0) * g x * spot t p x := by
    funext x
    unfold bracket
    ring
  rw [h]
  refine hi.bdd_mul (c := 100 * C) (meas_wt.mul hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_bounds (x 0)).1]
  exact mul_le_mul (wt_bounds _).2 (hc x) (abs_nonneg _) (by norm_num)

theorem int_pp {t : ℝ} (ht : 0 ≤ t) (p q : Flag) :
    Integrable (bracket (spot t p) (spot t q)) := by
  refine spot_int ht p _ 1 ?_ (fun x => bounded_spot q x t)
  unfold spot
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_le (show Measurable (fun x : Plane => |x 0 - q.x|) by fun_prop)
      (measurable_const (a := t))).inter
    (measurableSet_le (show Measurable (fun x : Plane => |x 1 - q.y|) by fun_prop)
      (measurable_const (a := t)))

theorem int_pl {t B : ℝ} (ht : 0 ≤ t) (hB : 1 ≤ B) (R : ℝ) (p q : Flag) :
    Integrable (bracket (spot t p) (wave B R q)) :=
  spot_int ht p _ _ (meas_wave B R q) (bounded_wave hB R q)

/- Point squares and incidences -/

theorem spot_one {p : Flag} {x : Plane} {t : ℝ} (h : spot t p x ≠ 0) :
    spot t p x = 1 := if_pos (mem_spot p x t h)

theorem nearby {x a b r t : ℝ} (ha : |x - a| ≤ t) (hb : |x - b| ≤ t) (ht : 2 * t ≤ r) :
    |b - a| ≤ r := by
  rw [abs_le] at *
  constructor <;> linarith

theorem entry_pp (p q : Flag) {t R : ℝ} (ht : 0 ≤ t) (htR : 2 * t ≤ R) :
    entry (spot t p) (spot t q) ≤
      400 * t ^ 2 * (if |q.x - p.x| ≤ R ∧ |q.y - p.y| ≤ R then 1 else 0) := by
  let c : ℝ := if |q.x - p.x| ≤ R ∧ |q.y - p.y| ≤ R then 1 else 0
  have hc : 0 ≤ c := by unfold c; split <;> norm_num
  have hp := spot_area ht p
  calc
    _ ≤ ∫ x, 100 * c * spot t p x := by
      apply integral_mono (int_pp ht p q) (hp.1.const_mul _)
      intro x
      change _ ≤ 100 * c * spot t p x
      unfold bracket
      by_cases h₁ : spot t p x = 0
      · simp [h₁]
      rw [spot_one h₁]
      by_cases h₂ : spot t q x = 0
      · simp only [h₂, mul_zero, mul_one]
        positivity
      obtain ⟨ha, hb⟩ := mem_spot p x t h₁
      obtain ⟨hx, hy⟩ := mem_spot q x t h₂
      have he : c = 1 := if_pos ⟨nearby ha hx htR, nearby hb hy htR⟩
      simpa only [he, spot_one h₂, mul_one] using (wt_bounds (x 0)).2
    _ = _ := by
      rw [integral_const_mul, hp.2]
      unfold c
      ring

theorem form_pp (S : Finset Flag) (z : Flag → Flag) {t R A : ℝ} (ht : 0 ≤ t) (htR : 2 * t ≤ R)
    (hp : ∀ p ∈ S, pts S z p R ≤ A) :
    form S (fun p => spot t (z p)) (fun p => spot t (z p)) ≤ S.card * (400 * t ^ 2 * A) := by
  unfold form
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p h => ?_
  calc
    _ ≤ ∑ q ∈ S, 400 * t ^ 2 * (if |(z q).x - (z p).x| ≤ R ∧ |(z q).y - (z p).y| ≤ R
            then (1 : ℝ) else 0) :=
      sum_le_sum fun q _ => entry_pp (z p) (z q) ht htR
    _ = 400 * t ^ 2 * pts S z p R := by rw [← mul_sum, sum_boole]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (hp p h) (by positivity)

theorem err_shift {p q : Flag} {x : Plane} {t : ℝ}
    (hc : |q.c| ≤ 10) (hx : |x 0 - p.x| ≤ t) (hy : |x 1 - p.y| ≤ t) :
    |err q x - res p q| ≤ 11 * t := by
  rw [show err q x - res p q = (x 1 - p.y) - q.c * (x 0 - p.x) by
    unfold err res Flag.inter
    ring]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have h := mul_le_mul hc hx (abs_nonneg _) (by norm_num)
  linarith

/-- Smearing the point costs at most eleven times its displacement in the maximum norm. -/
theorem pl_at {B R : ℝ} (hB : 2 ≤ B) (hR : 0 < R) (hr : R ≤ 1)
    (p q : Flag) (hx : |p.x| ≤ 10) (hc : |q.c| ≤ 10)
    (x : Plane) (hs : spot (R / B) p x ≠ 0) :
    80 * (if |res p q| ≤ 32 * R then 1 else 0) -
      500 * B * (if |res p q| ≤ 32 * (R / B) then 1 else 0) ≤
    wt (x 0) * wave B R q x := by
  have hb : 0 < B := by linarith
  have ht : 0 < R / B := by positivity
  have htR : R / B ≤ R := div_le_self hR.le (by linarith)
  obtain ⟨ha, hb'⟩ := mem_spot p x _ hs
  have he := err_shift hc ha hb'
  have he₁ := (abs_abs_sub_abs_le _ _).trans he
  rw [abs_le] at he₁
  have hw : 80 ≤ wt (x 0) := by
    apply le_max_of_le_right
    linarith [abs_sub_abs_le_abs_sub (x 0) p.x]
  by_cases h : |res p q| ≤ 32 * (R / B)
  · have hw' := neg_le_of_abs_le (bounded_wave (by linarith : 1 ≤ B) R q x)
    have hla := mul_le_mul_of_nonneg_left hw' (wt_bounds (x 0)).1
    have hlb := mul_le_mul_of_nonneg_right (wt_bounds (x 0)).2 hb.le
    rw [if_pos h]
    split <;> linarith
  have hn : ¬ |err q x| ≤ 16 * (R / B) := by linarith
  rw [if_neg h, wave, show tube (16 * (R / B)) q x = 0 from if_neg hn, mul_zero, sub_zero, mul_zero,
    sub_zero]
  split
  · have hl : |err q x| ≤ 64 * R := by linarith
    simpa only [show tube (64 * R) q x = 1 from if_pos hl, mul_one] using hw
  · unfold tube
    split <;> linarith

theorem entry_pl {B R : ℝ} (hB : 2 ≤ B) (hR : 0 < R) (hr : R ≤ 1)
    (p q : Flag) (hx : |p.x| ≤ 10) (hc : |q.c| ≤ 10) :
    (80 * (if |res p q| ≤ 32 * R then 1 else 0) -
      500 * B * (if |res p q| ≤ 32 * (R / B) then 1 else 0)) * (4 * (R / B) ^ 2) ≤
    entry (spot (R / B) p) (wave B R q) := by
  have hb : 0 < B := by linarith
  have ht : 0 ≤ R / B := by positivity
  have hi := spot_area ht p
  rw [← hi.2, ← integral_const_mul]
  apply integral_mono (hi.1.const_mul _) (int_pl ht (by linarith) R p q)
  intro x
  unfold bracket
  by_cases h : spot (R / B) p x = 0
  · simp [h]
  simpa only [spot_one h, mul_one, one_mul] using pl_at hB hR hr p q hx hc x h

/-- Bound the change of the hard incidence count by the weighted point-line form. -/
theorem form_pl {B R : ℝ} (hB : 2 ≤ B) (hR : 0 < R) (hr : R ≤ 1)
    (S : Finset Flag) (z : Flag → Flag)
    (hz : ∀ p ∈ S, |(z p).x| ≤ 10 ∧ |(z p).y| ≤ 10 ∧ |(z p).c| ≤ 10) :
    (80 * inc S z R - 500 * B * inc S z (R / B)) * (4 * (R / B) ^ 2) ≤
      form S (fun p => spot (R / B) (z p)) (fun q => wave B R (z q)) := by
  unfold form
  rw [← sum_product']
  calc
    _ = ∑ x ∈ S ×ˢ S, (80 * (if |res (z x.1) (z x.2)| ≤ 32 * R then 1 else 0) -
          500 * B * (if |res (z x.1) (z x.2)| ≤ 32 * (R / B) then 1 else 0)) * (4 * (R / B) ^ 2) := by
      rw [← sum_mul, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_boole, sum_boole]
      rfl
    _ ≤ _ := by
      apply sum_le_sum
      rintro ⟨p, q⟩ hpq
      obtain ⟨hp, hq⟩ := mem_product.mp hpq
      exact entry_pl hB hR hr (z p) (z q) (hz _ hp).1 (hz _ hq).2.2

/- Truncation and line overlaps -/

theorem mem_wave {B R : ℝ} (hB : 1 ≤ B) (hR : 0 < R) {p : Flag} {x : Plane}
    (h : wave B R p x ≠ 0) : |err p x| ≤ 64 * R := by
  by_contra h'
  have h'' : ¬ |err p x| ≤ 16 * (R / B) := by linarith [div_le_self hR.le hB]
  exact h (by simp [wave, tube, h', h''])

theorem bracket_support {B R : ℝ} (hB : 1 ≤ B) (hR : 0 < R) (p q : Flag) (x : Plane)
    (h : bracket (wave B R p) (wave B R q) x ≠ 0) :
    |x 0| ≤ 100 ∧ |err p x| ≤ 64 * R ∧ |err q x| ≤ 64 * R := by
  unfold bracket at h
  obtain ⟨hp, hq⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2
  exact ⟨le_of_not_ge (fun h' => (mul_ne_zero_iff.mp h).1 (wt_zero h')),
    mem_wave hB hR hp, mem_wave hB hR hq⟩

theorem wave_product_bound {B : ℝ} (hB : 1 ≤ B) (R : ℝ) (p q : Flag) (x : Plane) :
    |wave B R p x * wave B R q x| ≤ 16 * B ^ 2 := by
  rw [abs_mul, show 16 * B ^ 2 = (4 * B) * (4 * B) by ring]
  exact mul_le_mul (bounded_wave hB R p x) (bounded_wave hB R q x)
    (abs_nonneg _) (by linarith)

theorem crude {B R : ℝ} (hB : 1 ≤ B) (hR : 0 < R) (p q : Flag) (x : Plane) :
    |bracket (wave B R p) (wave B R q) x| ≤ 1600 * B ^ 2 * rail R p x := by
  by_cases h : bracket (wave B R p) (wave B R q) x = 0
  · rw [h, abs_zero]
    unfold rail
    split <;> positivity
  obtain ⟨hx, hp, _⟩ := bracket_support hB hR p q x h
  rw [show rail R p x = 1 from if_pos ⟨hx, hp⟩, mul_one, bracket, abs_mul,
    abs_of_nonneg (wt_bounds _).1, show 1600 * B ^ 2 = 100 * (16 * B ^ 2) by ring]
  exact mul_le_mul (wt_bounds _).2 (wave_product_bound hB R p q x) (abs_nonneg _) (by norm_num)

theorem int_ll {B R : ℝ} (hB : 1 ≤ B) (hR : 0 < R) (p q : Flag) :
    Integrable (bracket (wave B R p) (wave B R q)) := by
  refine ((rail_area hR.le p).1.const_mul (1600 * B ^ 2)).mono' ?_
    (Filter.Eventually.of_forall fun x => ?_)
  · exact (meas_wt.mul ((meas_wave _ _ _).mul (meas_wave _ _ _))).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact crude hB hR p q x

theorem near_bound {B R : ℝ} (hB : 1 ≤ B) (hR : 0 < R) (p q : Flag) :
    entry (wave B R p) (wave B R q) ≤ 40960000 * B ^ 2 * R := by
  have hi := rail_area hR.le p
  calc
    _ ≤ ∫ x, 1600 * B ^ 2 * rail R p x :=
      integral_mono (int_ll hB hR p q) (hi.1.const_mul _)
        (fun x => (le_abs_self _).trans (crude hB hR p q x))
    _ = _ := by rw [integral_const_mul, hi.2]; ring

theorem err_pair {R : ℝ} {p q : Flag} {x : Plane}
    (hp : |err p x| ≤ 64 * R) (hq : |err q x| ≤ 64 * R) :
    |(q.c - p.c) * x 0 + (q.inter - p.inter)| ≤ 128 * R := by
  rw [show (q.c - p.c) * x 0 + (q.inter - p.inter) = err p x - err q x by unfold err; ring]
  linarith [abs_sub (err p x) (err q x)]

theorem inter_bound {B R : ℝ} (hB : 1 ≤ B) (hR : 0 < R) (p q : Flag)
    (he : 0 < entry (wave B R p) (wave B R q)) :
    |q.inter - p.inter| ≤ 100 * |q.c - p.c| + 128 * R := by
  by_contra h
  have e : bracket (wave B R p) (wave B R q) = 0 := by
    funext x
    change _ = 0
    by_contra hn
    obtain ⟨hx, hp, hq⟩ := bracket_support hB hR p q x hn
    apply h
    let d := (q.c - p.c) * x 0
    have hd : |d| ≤ 100 * |q.c - p.c| := by
      unfold d
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    have hdiff : |d + (q.inter - p.inter)| ≤ 128 * R := err_pair hp hq
    calc
      _ = |(d + (q.inter - p.inter)) - d| := by ring_nf
      _ ≤ _ := by linarith [abs_sub (d + (q.inter - p.inter)) d]
  simp [entry, e] at he

theorem cross_wt {h d a R : ℝ} (hn : h ≠ 0) (hg : |h * a + d| ≤ 128 * R) :
    |wt a - wt (-d / h)| ≤ 128 * R / |h| := by
  refine (wt_lip _ _).trans ?_
  rw [show a - (-d / h) = (h * a + d) / h by field_simp; ring, abs_div]
  exact div_le_div_of_nonneg_right hg (abs_nonneg _)

theorem centered_bound {B R : ℝ} (hB : 1 ≤ B) (hR : 0 < R) (p q : Flag)
    (hc : q.c ≠ p.c) (x : Plane) :
    (wt (x 0) - wt (-(q.inter - p.inter) / (q.c - p.c))) * (wave B R p x * wave B R q x) ≤
      128 * R / |q.c - p.c| * (16 * B ^ 2) * (tube (64 * R) p x * tube (64 * R) q x) := by
  by_cases h : wave B R p x * wave B R q x = 0
  · rw [h, mul_zero]
    unfold tube
    split_ifs <;> positivity
  obtain ⟨hp, hq⟩ := mul_ne_zero_iff.mp h
  have hp' := mem_wave hB hR hp
  have hq' := mem_wave hB hR hq
  rw [show tube (64 * R) p x = 1 from if_pos hp',
      show tube (64 * R) q x = 1 from if_pos hq', mul_one, mul_one]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul (cross_wt (sub_ne_zero.mpr hc) (err_pair hp' hq'))
    (wave_product_bound hB R p q x) (abs_nonneg _) (by positivity)

/-- Subtract the cutoff at the intersection of the two central lines.
Exact cancellation leaves an extra factor of the diameter of the overlap. -/
theorem far_bound {B R : ℝ} (hB : 1 ≤ B) (hR : 0 < R) (p q : Flag)
    (hc : q.c ≠ p.c) :
    entry (wave B R p) (wave B R q) ≤ 33554432 * B ^ 2 * R ^ 3 / |q.c - p.c| ^ 2 := by
  let w := wt (-(q.inter - p.inter) / (q.c - p.c))
  let f := fun x => wave B R p x * wave B R q x
  obtain ⟨hi, he⟩ := wave_cancel (by linarith : 0 < B) hR p q hc
  obtain ⟨hi', he'⟩ := cross_area (show 0 ≤ 64 * R by positivity)
    (show 0 ≤ 64 * R by positivity) p q hc
  calc
    _ = ∫ x, bracket (wave B R p) (wave B R q) x - w * f x := by
      unfold f entry
      rw [integral_sub (int_ll hB hR p q) (hi.const_mul _), integral_const_mul, he, mul_zero, sub_zero]
    _ ≤ ∫ x, 128 * R / |q.c - p.c| * (16 * B ^ 2) * (tube (64 * R) p x * tube (64 * R) q x) := by
      apply integral_mono ((int_ll hB hR p q).sub (hi.const_mul _)) (hi'.const_mul _)
      intro x
      change wt (x 0) * f x - w * f x ≤ _
      rw [← sub_mul]
      exact centered_bound hB hR p q hc x
    _ = _ := by
      rw [integral_const_mul, he']
      ring

/- Summation over slope scales -/

theorem shell {B u : ℝ} (hB : 1 ≤ B) (hu : u ≤ 20) (k : ℕ) :
    ∃ j ≤ k, u ≤ 20 * (B⁻¹) ^ j ∧ (j = k ∨ (B⁻¹) ^ (j + 1) < u) := by
  let P (i : ℕ) := u ≤ 20 * (B⁻¹) ^ i
  let j := Nat.findGreatest P k
  have hj : j ≤ k := Nat.findGreatest_le _
  refine ⟨j, hj, Nat.findGreatest_spec (P := P) (Nat.zero_le k) (by simpa [P]),?_⟩
  rcases hj.eq_or_lt with he|hlt
  · exact Or.inl he
  right
  have hn : ¬ P (j + 1) :=
    Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self j) hlt
  unfold P at hn
  have hb : 0 < B := by linarith
  linarith [show 0 ≤ (B⁻¹) ^ (j + 1) by positivity]

noncomputable def cap (B : ℝ) (k j : ℕ) : ℝ :=
  40960000 * B ^ 4 * (B⁻¹) ^ k / (B ^ (k - j)) ^ 2

theorem cap_nonneg {B : ℝ} (hB : 1 ≤ B) (k j : ℕ) : 0 ≤ cap B k j := by
  have hb : 0 < B := by linarith
  unfold cap
  positivity

theorem entry_cap {B : ℝ} (hB : 1 ≤ B) {k j : ℕ} (hj : j ≤ k)
    (p q : Flag) (h : j = k ∨ (B⁻¹) ^ (j + 1) < |q.c - p.c|) :
    entry (wave B ((B⁻¹) ^ k) p) (wave B ((B⁻¹) ^ k) q) ≤ cap B k j := by
  have hb : 0 < B := by linarith
  have hR : 0 < (B⁻¹) ^ k := by positivity
  rcases h with rfl|h
  · refine (near_bound hB hR p q).trans ?_
    rw [cap, Nat.sub_self, pow_zero, one_pow, div_one]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by decide : 2 ≤ 4)) (by norm_num)) hR.le
  have hd := lt_trans (by positivity : 0 < (B⁻¹) ^ (j + 1)) h
  have hpow : (B⁻¹) ^ k * B ^ (k - j) = (B⁻¹) ^ j := by
    rw [show (B⁻¹) ^ k = (B⁻¹) ^ j * (B⁻¹) ^ (k - j) by rw [← pow_add, Nat.add_sub_of_le hj],
      mul_assoc, inv_pow B (k - j), inv_mul_cancel₀ (by positivity : B ^ (k - j) ≠ 0), mul_one]
  have hc : (B⁻¹) ^ k * B ^ (k - j) ≤ |q.c - p.c| * B := by
    rw [hpow, ← div_le_iff₀ hb, div_eq_mul_inv, ← pow_succ]
    exact h.le
  refine (far_bound hB hR p q (sub_ne_zero.mp (abs_pos.mp hd))).trans ?_
  rw [cap, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = 33554432 * B ^ 2 * (B⁻¹) ^ k * ((B⁻¹) ^ k * B ^ (k - j)) ^ 2 := by ring
    _ ≤ 40960000 * B ^ 2 * (B⁻¹) ^ k * (|q.c - p.c| * B) ^ 2 := by gcongr; norm_num
    _ = _ := by ring

def hit (B : ℝ) (p q : Flag) (j : ℕ) : Prop :=
  |q.c - p.c| ≤ 1000000 * (B⁻¹) ^ j ∧ |q.inter - p.inter| ≤ 1000000 * (B⁻¹) ^ j

/-- For any contributing pair, one range of slopes controls the entry. -/
theorem entry_shell {B : ℝ} (hB : 1 ≤ B) (k : ℕ) (p q : Flag)
    (hp : |p.c| ≤ 10) (hq : |q.c| ≤ 10) :
    entry (wave B ((B⁻¹) ^ k) p) (wave B ((B⁻¹) ^ k) q) ≤
    ∑ j ∈ range (k + 1), cap B k j * (if hit B p q j then 1 else 0) := by
  have hb : 0 < B := by linarith
  have hR : 0 < (B⁻¹) ^ k := by positivity
  have hnonneg : ∀ j ∈ range (k + 1), 0 ≤ cap B k j * (if hit B p q j then 1 else 0) := by
    intro j _
    exact mul_nonneg (cap_nonneg hB k j) (by split <;> norm_num)
  by_cases he : 0 < entry (wave B ((B⁻¹) ^ k) p) (wave B ((B⁻¹) ^ k) q)
  · obtain ⟨j, hj, hu, h⟩ := shell hB (show |q.c - p.c| ≤ 20 by linarith [abs_sub q.c p.c]) k
    have hr := pow_le_pow_of_le_one (inv_nonneg.mpr hb.le) (inv_le_one_of_one_le₀ hB) hj
    have hhit : hit B p q j := by
      unfold hit
      constructor <;> linarith [inter_bound hB hR p q he, show 0 ≤ (B⁻¹) ^ j by positivity]
    apply le_trans _ (single_le_sum hnonneg (mem_range.mpr (Nat.lt_succ_of_le hj)))
    rw [if_pos hhit, mul_one]
    exact entry_cap hB hj p q h
  · exact (le_of_not_gt he).trans (sum_nonneg hnonneg)

/-- The area gain cancels the increase in the allowed number of nearby lines. -/
theorem form_ll {B : ℝ} (hB : 1 ≤ B) (k : ℕ) (S : Finset Flag) (z : Flag → Flag)
    (hz : ∀ p ∈ S, |(z p).x| ≤ 10 ∧ |(z p).y| ≤ 10 ∧ |(z p).c| ≤ 10)
    {D : ℝ} (hL : ∀ j : ℕ, j ≤ k → ∀ p ∈ S,
      lns S z p (1000000 * (B⁻¹) ^ j) ≤ D * (B ^ (k - j)) ^ 2) :
    form S (fun p => wave B ((B⁻¹) ^ k) (z p)) (fun p => wave B ((B⁻¹) ^ k) (z p)) ≤
      S.card * ((k + 1 : ℝ) * (40960000 * B ^ 4 * (B⁻¹) ^ k * D)) := by
  have hb : 0 < B := by linarith
  unfold form
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  calc
    _ ≤ ∑ q ∈ S, ∑ j ∈ range (k + 1),
           cap B k j * (if hit B (z p) (z q) j then 1 else 0) :=
      sum_le_sum fun q hq => entry_shell hB k (z p) (z q) (hz p hp).2.2 (hz q hq).2.2
    _ = ∑ j ∈ range (k + 1), cap B k j * lns S z p (1000000 * (B⁻¹) ^ j) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← mul_sum, sum_boole]
      unfold lns
      congr 3
      ext x
      simp [hit]
    _ ≤ ∑ _j ∈ range (k + 1), 40960000 * B ^ 4 * (B⁻¹) ^ k * D := by
      apply sum_le_sum
      intro j hj
      apply (mul_le_mul_of_nonneg_left (hL j (Nat.le_of_lt_succ (mem_range.mp hj)) p hp)
        (cap_nonneg hB k j)).trans
      unfold cap
      exact le_of_eq (by field_simp)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/- Combining the quadratic estimates -/

theorem absorb {B k : ℝ} (hB : 10000 ≤ B) (hk : k ≤ B) (hk' : 0 ≤ k) :
    400 * 40960000 * (k + 1) * B ^ 6 ≤ B ^ 50 := by
  have hb : 1 ≤ B := by linarith
  have hc : 400 * 40960000 ≤ B ^ 3 := by
    calc
      _ ≤ (10000 : ℝ) ^ 3 := by norm_num
      _ ≤ _ := by gcongr
  have hl : k + 1 ≤ B ^ 2 := by nlinarith
  calc
    _ ≤ B ^ 3 * B ^ 2 * B ^ 6 := by gcongr
    _ = B ^ 11 := by ring
    _ ≤ _ := pow_le_pow_right₀ hb (by decide)

/-- Algebraic consequence of the two quadratic estimates. -/
theorem cs_conclusion {B k n A D R X : ℝ} (hB : 10000 ≤ B) (hk : k ≤ B) (hk' : 0 ≤ k)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hR : 0 < R)
    (h : (X * (4 * (R / B) ^ 2)) ^ 2 ≤ n * (400 * (R / B) ^ 2 * A) *
      (n * ((k + 1) * (40960000 * B ^ 4 * R * D)))) :
    X ^ 2 * R ≤ B ^ 50 * n ^ 2 * A * D := by
  have hb : 0 < B := by linarith
  have hh : X ^ 2 * R ≤ 400 * 40960000 * (k + 1) * B ^ 6 * n ^ 2 * A * D := by
    apply le_of_mul_le_mul_right _ (show 0 < R ^ 3 / B ^ 4 by positivity)
    calc
      _ ≤ (X * (4 * (R / B) ^ 2)) ^ 2 := by
        rw [show X ^ 2 * R * (R ^ 3 / B ^ 4) = (X * (R / B) ^ 2) ^ 2 by ring]
        nlinarith only [sq_nonneg (X * (R / B) ^ 2)]
      _ ≤ _ := h
      _ = _ := by field_simp
  exact hh.trans (by gcongr; exact absorb hB hk hk')

end Htri.Strip

namespace Htri

open MeasureTheory Finset Classical Strip

/-- The one-step high-low dichotomy at consecutive scales. -/
theorem highLow : HighLow := by
  intro B k hB hk S z hz A D hA hD hp hl
  let R := (B⁻¹) ^ k
  let t := R / B
  have hb : 0 < B := by linarith
  have hb₁ : 1 ≤ B := by linarith
  have hb₂ : 2 ≤ B := by linarith
  have hR : 0 < R := by unfold R; positivity
  have hr : R ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hb.le) (inv_le_one_of_one_le₀ hb₁)
  have ht : 0 ≤ t := by unfold t; positivity
  have htr : 2 * t ≤ R := by
    unfold t
    rw [← mul_div_assoc, div_le_iff₀ hb, mul_comm]
    exact mul_le_mul_of_nonneg_left hb₂ hR.le
  rw [pow_succ, ← div_eq_mul_inv]
  by_cases h : inc S z R ≤ 1024 * B * inc S z t
  · exact Or.inl h
  right
  let F := fun p => spot t (z p)
  let G := fun p => wave B R (z p)
  have hf : ∀ p q, Integrable (bracket (F p) (F q)) :=
    fun p q => int_pp ht (z p) (z q)
  have hg : ∀ p q, Integrable (bracket (G p) (G q)) :=
    fun p q => int_ll hb₁ hR (z p) (z q)
  have hfg : ∀ p q, Integrable (bracket (F p) (G q)) :=
    fun p q => int_pl ht hb₁ R (z p) (z q)
  have hi : 0 ≤ inc S z R := by unfold inc; positivity
  have hj : 0 ≤ B * inc S z t := by unfold inc; positivity
  have hlow : inc S z R * (4 * t ^ 2) ≤ form S F G := by
    apply le_trans _ (form_pl hb₂ hR hr S z hz)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change inc S z R ≤ 80 * inc S z R - 500 * B * inc S z t
    linarith
  apply cs_conclusion hB hk (Nat.cast_nonneg k) hA hD hR
  calc
    _ ≤ form S F G ^ 2 := pow_le_pow_left₀ (by positivity) hlow _
    _ ≤ form S F F * form S G G := form_cs S F G hf hg hfg
    _ ≤ _ := mul_le_mul (form_pp S z ht htr hp) (form_ll hb₁ k S z hz hl)
      (form_nonneg S G hg) (by positivity)

end Htri

namespace Htri

open Finset Classical

def patch (p : Flag) (u w v : ℝ) (q : Flag) : Prop :=
  |q.x - p.x| ≤ u ∧ |q.c - p.c| ≤ w ∧ |res q p| ≤ v

noncomputable def mass (S : Finset Flag) (p : Flag) (u w v : ℝ) : ℝ :=
  (S.filter (patch p u w v)).card

/-- Local masses at a fixed finite family of scales, up to bounded powers of B. -/
def Uniform (S : Finset Flag) (B : ℝ) (m : ℕ) (E : ℕ → ℕ → ℕ) : Prop :=
  ∀ i j : ℕ, i + j ≤ m →
    (∀ p ∈ S, B ^ (E i j) ≤ B * mass S p ((B⁻¹)^i) ((B⁻¹)^j) (2 * (B⁻¹)^(i+j))) ∧
    (∀ (p : Flag) (r s t : ℝ), 1 ≤ r → 1 ≤ s → s ≤ t →
      mass S p (r * (B⁻¹)^i) (s * (B⁻¹)^j) (t * (B⁻¹)^(i+j)) ≤
        B ^ (E i j) * B ^ 5 * r * s * t)

def LocalData (S : Finset Flag) (B : ℝ) (m : ℕ) (E : ℕ → ℕ → ℕ) (i j t : ℕ) : Prop :=
  ∃ (Y : Finset Flag) (z : Flag → Flag), Y ⊆ S ∧
    (∀ p ∈ Y, |(z p).x| ≤ 10 ∧ |(z p).y| ≤ 10 ∧ |(z p).c| ≤ 10) ∧
    (Y.card : ℝ) ≤ B ^ (E i j) * B ^ 10 ∧
    (∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → 32 * (B⁻¹)^(m - (i+j)) < |res (z p) (z q)|) ∧
    (∀ k : ℕ, i+j+k ≤ m → ∀ p ∈ Y,
      pts Y z p ((B⁻¹)^k) ≤ B ^ (E (i+k) j) * B ^ 10) ∧
    (∀ k : ℕ, i+j+k ≤ m → ∀ l : ℕ, l ≤ k → ∀ p ∈ Y,
      lns Y z p (1000000 * (B⁻¹)^l) ≤ B ^ (E i (j+k)) * B ^ 10 * (B ^ (k-l)) ^ 2) ∧
    B ^ (E i j) * B ^ (E (i+t) j) * B ^ (E i (j+t)) ≤
      inc Y z ((B⁻¹)^t) * B ^ (E (i+t) (j+t)) * B ^ t * B ^ 20

end Htri

namespace Htri

open Finset Classical

namespace Grid

noncomputable def bin (u x : ℝ) : ℤ := ⌊x / u⌋

theorem bin_sides {u : ℝ} (hu : 0 < u) (x : ℝ) :
    u * bin u x ≤ x ∧ x ≤ u * bin u x + u := by
  have h₁ := (le_div_iff₀ hu).mp (Int.floor_le (x / u))
  have h₂ := (div_lt_iff₀ hu).mp (Int.lt_floor_add_one (x / u))
  unfold bin
  constructor <;> linarith

theorem bin_error {u : ℝ} (hu : 0 < u) (x : ℝ) : |x - u * bin u x| ≤ u := by
  obtain ⟨h₁, h₂⟩ := bin_sides hu x
  rw [abs_le]
  constructor <;> linarith

theorem bin_close {u x y : ℝ} (hu : 0 < u) (h : bin u x = bin u y) : |x - y| ≤ u := by
  obtain ⟨h₁, h₂⟩ := bin_sides hu x
  obtain ⟨h₃, h₄⟩ := bin_sides hu y
  rw [h] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

noncomputable def key (u w : ℝ) (p : Flag) : ℤ × ℤ × ℤ :=
  (bin u p.x, bin w p.c, bin (u * w) (p.y - w * bin w p.c * p.x))

theorem key_close {u w : ℝ} (hu : 0 < u) (hw : 0 < w) {p q : Flag}
    (h : key u w q = key u w p) : patch p u w (2 * (u * w)) q := by
  simp only [key, Prod.mk.injEq] at h
  obtain ⟨hx, hc, hy⟩ := h
  have dx := bin_close hu hx
  refine ⟨dx, bin_close hw hc, ?_⟩
  rw [hc] at hy
  have dy := bin_close (mul_pos hu hw) hy
  let c₀ : ℝ := w * bin w p.c
  have heq : res q p = (q.y - c₀ * q.x - (p.y - c₀ * p.x)) -
      (p.c - c₀) * (q.x - p.x) := by unfold res; ring
  rw [heq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hc₀ : |p.c - c₀| ≤ w := bin_error hw _
  have hprod := mul_le_mul hc₀ dx (abs_nonneg _) hw.le
  change |q.y - c₀ * q.x - (p.y - c₀ * p.x)| ≤ u * w at dy
  linarith

noncomputable def span (r : ℝ) : Finset ℤ := Icc (-⌊4 * r⌋) ⌊4 * r⌋

theorem span_card {r : ℝ} (hr : 1 ≤ r) : ((span r).card : ℝ) ≤ 9 * r := by
  have hm : 0 ≤ ⌊4 * r⌋ := Int.floor_nonneg.mpr (by linarith)
  rw [span, Int.card_Icc, ← Int.cast_natCast,
    Int.toNat_of_nonneg (by omega : 0 ≤ ⌊4 * r⌋ + 1 - -⌊4 * r⌋)]
  push_cast
  linarith [Int.floor_le (4 * r)]

theorem span_mem {r u x y : ℝ} (hr : 1 ≤ r) (hu : 0 < u) (h : |x - y| ≤ 3 * r * u) :
    bin u x - bin u y ∈ span r := by
  have hd : |x / u - y / u| ≤ 3 * r := by
    rw [← sub_div, abs_div, abs_of_pos hu]
    exact (div_le_iff₀ hu).mpr h
  have hi := Int.floor_le (x / u)
  have hi' := Int.lt_floor_add_one (x / u)
  have hj := Int.floor_le (y / u)
  have hj' := Int.lt_floor_add_one (y / u)
  rw [abs_le] at hd
  rw [span, mem_Icc, neg_le, Int.le_floor, Int.le_floor]
  unfold bin
  push_cast
  constructor <;> linarith

/-- For fixed horizontal and slope bins, recenter the height bin using
the line of p evaluated at the left edge of the horizontal bin. -/
noncomputable def center (u w : ℝ) (p : Flag) (a b : ℤ) : ℝ :=
  p.y - w * b * p.x + (p.c - w * b) * (u * a - p.x)

noncomputable def recenter (u w : ℝ) (p : Flag) (d : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (d.1 - bin u p.x, d.2.1 - bin w p.c,
    d.2.2 - bin (u*w) (center u w p d.1 d.2.1))

theorem recenter_inj (u w : ℝ) (p : Flag) : Function.Injective (recenter u w p) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [recenter, Prod.mk.injEq, sub_left_inj] at h
  obtain ⟨rfl, rfl, h⟩ := h
  rw [sub_left_inj] at h
  rw [h]

theorem recenter_mem {u w r s t : ℝ} (hu : 0 < u) (hw : 0 < w) (hr : 1 ≤ r)
    (hs : 1 ≤ s) (ht : s ≤ t) {p q : Flag} (h : patch p (r*u) (s*w) (t*(u*w)) q) :
    recenter u w p (key u w q) ∈ span r ×ˢ span s ×ˢ span t := by
  obtain ⟨hx, hc, hd⟩ := h
  have ht' := hs.trans ht
  refine mem_product.mpr ⟨span_mem hr hu (hx.trans ?_), mem_product.mpr
    ⟨span_mem hs hw (hc.trans ?_), span_mem ht' (mul_pos hu hw) ?_⟩⟩
  · gcongr; linarith
  · gcongr; linarith
  · let c₀ : ℝ := w * bin w q.c
    have hc₀ : |p.c - c₀| ≤ s * w + w := by
      refine (abs_sub_le _ q.c _).trans (add_le_add ?_ (bin_error hw q.c))
      rwa [abs_sub_comm]
    have heq : q.y - c₀ * q.x - center u w p (bin u q.x) (bin w q.c) =
        res q p + (p.c - c₀) * (q.x - u * bin u q.x) := by
      unfold res center
      dsimp [c₀]
      ring
    change |q.y - c₀ * q.x - center u w p (bin u q.x) (bin w q.c)| ≤ 3 * t * (u * w)
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hp := mul_le_mul hc₀ (bin_error hu q.x) (abs_nonneg _) (by positivity)
    have hst := mul_le_mul_of_nonneg_right (show s + 1 ≤ 2 * t by linarith)
      (mul_pos hu hw).le
    linarith

end Grid

noncomputable def cell (B : ℝ) (i j : ℕ) (p : Flag) : ℤ × ℤ × ℤ :=
  Grid.key ((B⁻¹)^i) ((B⁻¹)^j) p

theorem cell_close {B : ℝ} (hB : 10000 ≤ B) {i j : ℕ} {p q : Flag}
    (h : cell B i j q = cell B i j p) :
    patch p ((B⁻¹)^i) ((B⁻¹)^j) (2*(B⁻¹)^(i+j)) q := by
  rw [pow_add]
  exact Grid.key_close (by positivity) (by positivity) h

theorem Grid.fibers (S T : Finset Flag) (hT : T ⊆ S) (f : Flag → ℤ × ℤ × ℤ)
    (M : ℝ) (hm : ∀ q ∈ S, ((S.filter fun a => f a = f q).card : ℝ) ≤ M) :
    (T.card : ℝ) ≤ M * (T.image f).card := by
  have hmap : Set.MapsTo f (↑T) (↑(T.image f)) := fun _ h => mem_image_of_mem f h
  have hb : ∀ b ∈ T.image f, ((T.filter fun a => f a = b).card : ℝ) ≤ M := by
    intro b hb
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hb
    calc
      _ ≤ ((S.filter fun a => f a = f q).card : ℝ) := by
        exact_mod_cast card_le_card (filter_subset_filter _ hT)
      _ ≤ M := hm q (hT hq)
  rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum, mul_comm]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul (T.image f)
    (fun b => ((T.filter fun a => f a = b).card : ℝ)) M hb

theorem cell_cover {B : ℝ} (hB : 10000 ≤ B) (i j : ℕ) (S : Finset Flag)
    (M : ℝ) (hM : 0 ≤ M)
    (hm : ∀ q ∈ S, ((S.filter fun a => cell B i j a = cell B i j q).card : ℝ) ≤ M)
    (p : Flag) (r s t : ℝ) (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : s ≤ t) :
    mass S p (r * (B⁻¹)^i) (s * (B⁻¹)^j) (t * (B⁻¹)^(i+j)) ≤
      M * B ^ 3 * r * s * t := by
  rw [pow_add]
  let u := (B⁻¹)^i
  let w := (B⁻¹)^j
  let T := S.filter (patch p (r*u) (s*w) (t*(u*w)))
  let boxes := Grid.span r ×ˢ Grid.span s ×ˢ Grid.span t
  have hmap : Set.MapsTo (Grid.recenter u w p) (↑(T.image (cell B i j))) (↑boxes) := by
    intro d hd
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hd
    exact Grid.recenter_mem (by positivity) (by positivity) hr hs ht (mem_filter.mp hq).2
  have hcard : (T.image (cell B i j)).card ≤ boxes.card :=
    card_le_card_of_injOn _ hmap (Grid.recenter_inj u w p).injOn
  have hb : (boxes.card : ℝ) ≤ 9 * r * (9 * s * (9 * t)) := by
    simp only [boxes, card_product, Nat.cast_mul]
    exact mul_le_mul (Grid.span_card hr)
      (mul_le_mul (Grid.span_card hs) (Grid.span_card (hs.trans ht))
        (by positivity) (by positivity)) (by positivity) (by positivity)
  calc
    _ ≤ M * ((T.image (cell B i j)).card : ℝ) :=
      Grid.fibers S T (filter_subset _ _) (cell B i j) M hm
    _ ≤ M * (boxes.card : ℝ) := by gcongr
    _ ≤ M * (9 * r * (9 * s * (9 * t))) := mul_le_mul_of_nonneg_left hb hM
    _ = M * (9 : ℝ)^3 * r * s * t := by ring
    _ ≤ M * B^3 * r * s * t := by
      have ht' := hs.trans ht
      gcongr
      linarith

end Htri

namespace Htri

open Filter Finset Classical

namespace Reg

/-- At the finest point scale a cell contains at most one flag. -/
theorem crude {m : ℕ} {B : ℝ} (hB : 10000 ≤ B)
    {S : Finset Flag} (hs : ∀ p ∈ S, inBox p) (hf : free S (32 * (B⁻¹)^m)) :
    (S.card : ℝ) ≤ B ^ (2*m+3) := by
  let O : Flag := ⟨0, 0, 0⟩
  have hc : ∀ q ∈ S, ((S.filter fun a => cell B m 0 a = cell B m 0 q).card : ℝ) ≤ 1 := by
    intro q hq
    have he : (S.filter fun a => cell B m 0 a = cell B m 0 q) ⊆ {q} := by
      intro a ha
      obtain ⟨ha, he⟩ := mem_filter.mp ha
      apply mem_singleton.mpr
      by_contra hn
      have hc' := (cell_close hB he).2.2
      rw [Nat.add_zero] at hc'
      linarith [hf a ha q hq hn, show 0 < (B⁻¹)^m by positivity]
    have hn := card_le_card he
    rw [card_singleton] at hn
    exact_mod_cast hn
  have hpow : 1 ≤ B^m := one_le_pow₀ (by linarith)
  have hcov := cell_cover hB m 0 S 1 zero_le_one hc O (B^m) 1 (B^m) hpow le_rfl hpow
  have hne : B^m ≠ 0 := by positivity
  simp only [Nat.add_zero, inv_pow, mul_inv_cancel₀ hne, pow_zero, one_mul, mul_one] at hcov
  have hsub : S ⊆ S.filter (patch O 1 1 1) := by
    intro p hp
    obtain ⟨hx, hy, hc'⟩ := hs p hp
    refine mem_filter.mpr ⟨hp, ?_⟩
    simpa only [patch, O, res, sub_zero, zero_mul] using And.intro hx (And.intro hc' hy)
  calc
    _ ≤ mass S O 1 1 1 := by unfold mass; exact_mod_cast card_le_card hsub
    _ ≤ _ := hcov
    _ = B ^ (2*m+3) := by rw [two_mul, pow_add, pow_add]; ring

theorem band {d : ℕ} {B x : ℝ} (hB : 1 < B) (hx : 1 ≤ x) (hx' : x ≤ B^d) :
    ∃ k : Fin (d+1), B ^ k.val ≤ x ∧ x ≤ B ^ k.val * B := by
  let P (i : ℕ) := B ^ i ≤ x
  let k := Nat.findGreatest P d
  have hkd : k ≤ d := Nat.findGreatest_le _
  refine ⟨⟨k, Nat.lt_succ_of_le hkd⟩, Nat.findGreatest_spec (Nat.zero_le d)
    (show P 0 by simpa only [P, pow_zero] using hx), ?_⟩
  change x ≤ B ^ k * B
  rw [← pow_succ]
  rcases lt_or_eq_of_le hkd with hlt | heq
  · exact le_of_not_ge (Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self k) hlt)
  · rw [heq]
    exact hx'.trans (pow_lt_pow_right₀ hB (Nat.lt_succ_self d)).le

abbrev Bin := ℤ × ℤ × ℤ

noncomputable def size (S : Finset Flag) (g : Flag → Bin) (p : Flag) : ℝ :=
  (S.filter fun a => g a = g p).card

theorem size_mono {S T : Finset Flag} (hst : S ⊆ T) (g : Flag → Bin) (p : Flag) :
    size S g p ≤ size T g p := by
  unfold size
  exact_mod_cast card_le_card (filter_subset_filter _ hst)

variable {I : Type} [Fintype I]

/-- Pigeonhole the entire vector of size bands at once. -/
theorem color [DecidableEq I] {d : ℕ} {B : ℝ} (hB : 1 < B) (S : Finset Flag) (hne : S.Nonempty)
    (hc : (S.card : ℝ) ≤ B^d) (f : I → Flag → Bin) :
    ∃ (U : Finset Flag) (E : I → ℕ), U ⊆ S ∧
      (S.card : ℝ) ≤ (Fintype.card (I → Fin (d+1)) : ℝ) * U.card ∧
      ∀ q ∈ U, ∀ i, B ^ E i ≤ size S (f i) q ∧ size S (f i) q ≤ B ^ E i * B := by
  have hmem : ∀ p ∈ S, ∀ i, ∃ k : Fin (d+1),
      B ^ k.val ≤ size S (f i) p ∧ size S (f i) p ≤ B ^ k.val * B := by
    intro p hp i
    apply band hB
    · have hpos : 0 < (S.filter fun a => f i a = f i p).card :=
        card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
      unfold size
      exact_mod_cast Nat.succ_le_of_lt hpos
    · exact (show size S (f i) p ≤ S.card by
        unfold size; exact_mod_cast card_filter_le S _).trans hc
  choose! g hg using hmem
  let fiber (v : I → Fin (d+1)) := S.filter fun p => g p = v
  obtain ⟨v, _, hv⟩ := (S.image g).exists_max_image (fun v => (fiber v).card) (hne.image g)
  refine ⟨fiber v, fun i => (v i).val, filter_subset _ _, ?_, ?_⟩
  · have hmap : Set.MapsTo g (↑S) (↑(S.image g)) := fun _ hp => mem_image_of_mem g hp
    have hle : S.card ≤ Fintype.card (I → Fin (d+1)) * (fiber v).card := by
      rw [card_eq_sum_card_fiberwise hmap]
      refine (sum_le_card_nsmul _ _ _ hv).trans ?_
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_univ _)
    exact_mod_cast hle
  · intro q hq i
    obtain ⟨hq, hgv⟩ := mem_filter.mp hq
    rw [← hgv]
    exact hg q hq i

noncomputable def cost (T : Finset Flag) (f : I → Flag → Bin) (w : I → ℝ) : ℝ :=
  ∑ i, ((T.image (f i)).card : ℝ) * w i

theorem cost_le (S U : Finset Flag) (f : I → Flag → Bin) (w : I → ℝ)
    (hw : ∀ p ∈ U, ∀ i, w i ≤ size S (f i) p) :
    cost U f w ≤ (Fintype.card I : ℝ) * S.card := by
  have hub (i : I) : ((U.image (f i)).card : ℝ) * w i ≤ S.card := by
    calc
      _ = ∑ _ ∈ U.image (f i), w i := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ U.image (f i), ((S.filter fun p => f i p = b).card : ℝ) := by
        refine sum_le_sum ?_
        intro b hb
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hb
        exact hw q hq i
      _ ≤ S.card := by
        rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
        exact_mod_cast card_filter_le S _
  simpa only [cost, card_univ, nsmul_eq_mul] using sum_le_card_nsmul univ
    (fun i => ((U.image (f i)).card : ℝ) * w i) (S.card : ℝ) (fun i _ => hub i)

/-- Deleting a whole fiber saves its weight in the cost, and can only
decrease the number of occupied cells on the other levels. -/
theorem cost_drop {T V : Finset Flag} (hV : V ⊆ T) (f : I → Flag → Bin)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (i : I)
    (hstrict : V.image (f i) ⊂ T.image (f i)) :
    w i ≤ cost T f w - cost V f w := by
  unfold cost
  rw [← sum_sub_distrib]
  have hnon (j : I) :
      0 ≤ ((T.image (f j)).card : ℝ) * w j - ((V.image (f j)).card : ℝ) * w j := by
    apply sub_nonneg.mpr
    refine mul_le_mul_of_nonneg_right ?_ (hw j)
    exact_mod_cast card_le_card (image_subset_image (f := f j) hV)
  refine le_trans ?_ (single_le_sum (fun j _ => hnon j) (mem_univ i))
  have hk : ((V.image (f i)).card : ℝ) + 1 ≤ (T.image (f i)).card := by
    exact_mod_cast Nat.succ_le_of_lt (card_lt_card hstrict)
  linarith [mul_le_mul_of_nonneg_right hk (hw i)]

/-- Maximize a weighted cardinality minus the cost of the occupied fibers.
This enforces all lower bounds simultaneously without further thinning. -/
theorem prune {B : ℝ} {S U : Finset Flag}
    (hsize : ((Fintype.card I : ℝ) + 1) * S.card ≤ B * U.card)
    (f : I → Flag → Bin) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hl : ∀ p ∈ U, ∀ i, w i ≤ size S (f i) p) :
    ∃ T ⊆ U, (S.card : ℝ) ≤ B * T.card ∧ ∀ p ∈ T, ∀ i, w i ≤ B * size T (f i) p := by
  obtain ⟨T, hT, hmax⟩ := U.powerset.exists_max_image
    (fun T => B * T.card - cost T f w) (powerset_nonempty U)
  have hsub := mem_powerset.mp hT
  refine ⟨T, hsub, ?_, ?_⟩
  · have hpos : 0 ≤ cost T f w :=
      sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hw i)
    have hopt := hmax U (mem_powerset.mpr (Subset.refl U))
    linarith [cost_le S U f w hl]
  · intro p hp i
    let A := T.filter fun a => f i a = f i p
    let V := T \ A
    have hVT : V ⊆ T := sdiff_subset
    have hlt : V.image (f i) ⊂ T.image (f i) := by
      refine (ssubset_iff_of_subset (image_subset_image hVT)).mpr
        ⟨f i p, mem_image_of_mem _ hp, ?_⟩
      intro h
      obtain ⟨q, hq, he⟩ := mem_image.mp h
      exact (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨hVT hq, he⟩)
    have hopt := hmax V (mem_powerset.mpr (hVT.trans hsub))
    have hcard : (V.card : ℝ) + size T (f i) p = T.card := by
      change (V.card : ℝ) + A.card = T.card
      exact_mod_cast card_sdiff_add_card_eq_card (show A ⊆ T from filter_subset _ _)
    linarith [cost_drop hVT f w hw i hlt, congrArg (B * ·) hcard]

theorem regular [DecidableEq I] {B : ℝ} {d : ℕ} (hB : 1 < B)
    (hlarge : ((Fintype.card I : ℝ) + 1) * Fintype.card (I → Fin (d+1)) ≤ B)
    (S : Finset Flag) (hne : S.Nonempty) (hc : (S.card : ℝ) ≤ B^d) (f : I → Flag → Bin) :
    ∃ (T : Finset Flag) (E : I → ℕ), T ⊆ S ∧ T.Nonempty ∧ (S.card : ℝ) ≤ B * T.card ∧
      ∀ i, ∀ p ∈ T, B ^ E i ≤ B * size T (f i) p ∧ size T (f i) p ≤ B ^ E i * B := by
  obtain ⟨U, E, hUS, hU, hband⟩ := color hB S hne hc f
  have hsize : ((Fintype.card I : ℝ) + 1) * S.card ≤ B * U.card := by
    calc
      _ ≤ ((Fintype.card I : ℝ) + 1) * (Fintype.card (I → Fin (d+1)) * (U.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hU (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlarge (by positivity)
  obtain ⟨T, hTU, hT, hl⟩ := prune hsize f (fun i => B ^ E i)
    (fun _ => by positivity) (fun p hp i => (hband p hp i).1)
  refine ⟨T, E, hTU.trans hUS, ?_, hT, ?_⟩
  · have hpos : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hne
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero, mul_zero] at hT
    exact hpos.not_ge hT
  · intro i p hp
    refine ⟨hl p hp i, (size_mono (hTU.trans hUS) _ _).trans (hband p (hTU hp) i).2⟩

theorem lift {B : ℝ} (hB : 10000 ≤ B) (T : Finset Flag) (i j k : ℕ)
    (h : ∀ p ∈ T, B ^ k ≤ B * size T (cell B i j) p ∧ size T (cell B i j) p ≤ B ^ k * B) :
    (∀ p ∈ T, B^k ≤ B * mass T p ((B⁻¹)^i) ((B⁻¹)^j) (2 * (B⁻¹)^(i+j))) ∧
    (∀ (p : Flag) (r s t : ℝ), 1 ≤ r → 1 ≤ s → s ≤ t →
      mass T p (r * (B⁻¹)^i) (s * (B⁻¹)^j) (t * (B⁻¹)^(i+j)) ≤
        B^k * B^5 * r * s * t) := by
  constructor
  · intro p hp
    refine (h p hp).1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hsub : (T.filter fun a => cell B i j a = cell B i j p) ⊆
        T.filter (patch p ((B⁻¹)^i) ((B⁻¹)^j) (2 * (B⁻¹)^(i+j))) := by
      intro q hq
      obtain ⟨hq, he⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hq, cell_close hB he⟩
    unfold size mass
    exact_mod_cast card_le_card hsub
  · intro p r s t hr hs ht
    have ht' := hs.trans ht
    refine (cell_cover hB i j T (B^k * B) (by positivity)
      (fun q hq => (h q hq).2) p r s t hr hs ht).trans ?_
    rw [mul_assoc (B^k) B (B^3), ← pow_succ']
    have hB' : 1 ≤ B := by linarith
    gcongr
    norm_num

end Reg

theorem uniformSubset (m : ℕ) :
    ∀ᶠ B : ℝ in Filter.atTop, ∀ S : Finset Flag, (∀ p ∈ S, inBox p) →
      free S (32 * (B⁻¹)^m) → S.Nonempty →
      ∃ (T : Finset Flag) (E : ℕ → ℕ → ℕ),
        T ⊆ S ∧ T.Nonempty ∧ (S.card : ℝ) ≤ B * (T.card : ℝ) ∧ Uniform T B m E := by
  let I := Fin (m+1) × Fin (m+1)
  let d := 2*m+3
  let C : ℝ := ((Fintype.card I : ℝ) + 1) * Fintype.card (I → Fin (d+1))
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop (10000 : ℝ)] with B hC hB
  intro S hs hf hne
  let f (a : I) := cell B a.1.val a.2.val
  obtain ⟨T, e, hTS, ht, hcard, h⟩ := Reg.regular (d := d)
    (show 1 < B by linarith only [hB]) hC S hne (Reg.crude hB hs hf) f
  let idx (i j : ℕ) : I := (⟨min i m, Nat.lt_succ_of_le (min_le_right i m)⟩,
    ⟨min j m, Nat.lt_succ_of_le (min_le_right j m)⟩)
  refine ⟨T, fun i j => e (idx i j), hTS, ht, hcard, ?_⟩
  intro i j hij
  have heq : f (idx i j) = cell B i j := by
    simp only [f, idx, min_eq_left (show i ≤ m by omega), min_eq_left (show j ≤ m by omega)]
  have hr := h (idx i j)
  rw [heq] at hr
  exact Reg.lift hB T i j _ hr

end Htri

namespace Htri

open Finset Classical

namespace LocalBoxes

/-- Coordinates relative to a flag, with horizontal scale u and slope scale w.
The vertical residual scales by uw, even for a pair of other flags. -/
noncomputable def zoom (o : Flag) (u w : ℝ) (p : Flag) : Flag :=
  ⟨(p.x - o.x) / u, res p o / (u*w), (p.c - o.c) / w⟩

variable {u w r B : ℝ} {o p q : Flag} {S Y : Finset Flag}

lemma zoom_res (hu : 0 < u) (hw : 0 < w) (o p q : Flag) :
    res (zoom o u w q) (zoom o u w p) = res q p / (u*w) := by
  simp only [zoom, res]
  field_simp
  ring

lemma zoom_box (hu : 0 < u) (hw : 0 < w)
    (hp : patch o (10*u) (10*w) (10*(u*w)) p) :
    |(zoom o u w p).x| ≤ 10 ∧ |(zoom o u w p).y| ≤ 10 ∧ |(zoom o u w p).c| ≤ 10 := by
  simp only [zoom, abs_div, abs_of_pos hu, abs_of_pos hw, abs_of_pos (mul_pos hu hw),
    div_le_iff₀ hu, div_le_iff₀ hw, div_le_iff₀ (mul_pos hu hw)]
  exact ⟨hp.1, hp.2.2, hp.2.1⟩

lemma zoom_patch (hu : 0 < u) (hw : 0 < w) {a b d : ℝ}
    (h : patch (zoom o u w p) a b d (zoom o u w q)) :
    patch p (a*u) (b*w) (d*(u*w)) q := by
  rcases h with ⟨hx, hc, hr⟩
  rw [zoom_res hu hw, abs_div, abs_of_pos (mul_pos hu hw), div_le_iff₀ (mul_pos hu hw)] at hr
  simp only [zoom, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hu,
    abs_of_pos hw, div_le_iff₀ hu, div_le_iff₀ hw] at hx hc
  exact ⟨hx, hc, hr⟩

lemma pts_le_mass (hu : 0 < u) (hw : 0 < w) (hYS : Y ⊆ S)
    (hz : ∀ a ∈ Y, |(zoom o u w a).c| ≤ 10) (hp : p ∈ Y) (hr : 0 ≤ r) :
    pts Y (zoom o u w) p r ≤ mass S p (r*u) (20*w) (20*(u*w*r)) := by
  rw [show 20 * (u*w*r) = (20*r) * (u*w) by ring]
  unfold pts mass
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  obtain ⟨hY, hx, hy⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨hYS hY, zoom_patch hu hw (o := o) ⟨hx, ?_, ?_⟩⟩
  · exact (abs_sub _ _).trans ((add_le_add (hz q hY) (hz p hp)).trans (by norm_num))
  · unfold res
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact (add_le_add hy (mul_le_mul (hz p hp) hx (abs_nonneg _) (by norm_num))).trans
      (by linarith only [hr])

lemma lns_le_mass (hu : 0 < u) (hw : 0 < w) (hYS : Y ⊆ S)
    (hz : ∀ a ∈ Y, |(zoom o u w a).x| ≤ 10) (hp : p ∈ Y) :
    lns Y (zoom o u w) p r ≤ mass S p (20*u) (r*w) ((11*r)*(u*w)) := by
  unfold lns mass
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  obtain ⟨hY, hc, hi⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨hYS hY, zoom_patch hu hw (o := o) ⟨?_, hc, ?_⟩⟩
  · exact (abs_sub _ _).trans ((add_le_add (hz q hY) (hz p hp)).trans (by norm_num))
  · have e (a b : Flag) : res a b = a.inter - b.inter + (a.c - b.c)*a.x := by
      unfold res Flag.inter
      ring
    rw [e]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add hi (mul_le_mul hc (hz q hY) (abs_nonneg _) ((abs_nonneg _).trans hc))).trans
      (by linarith only)

lemma room (hB : 10000 ≤ B) : 220000000000000 ≤ B^5 := by
  calc
    _ ≤ (10000 : ℝ)^5 := by norm_num
    _ ≤ B^5 := pow_le_pow_left₀ (by norm_num) hB _

lemma budget (hB : 10000 ≤ B) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 220000000000000) :
    a * B^5 * b ≤ a * B^10 := by
  have h : 0 ≤ B := by linarith only [hB]
  exact (mul_le_mul_of_nonneg_left (hb.trans (room hB)) (by positivity : 0 ≤ a*B^5)).trans_eq
    (by ring)

variable {m : ℕ} {E : ℕ → ℕ → ℕ}

lemma points (hB : 10000 ≤ B) (hU : Uniform S B m E)
    {i j k : ℕ} (h : i+j+k ≤ m) (hYS : Y ⊆ S)
    (hz : ∀ a ∈ Y, |(zoom o (B⁻¹^i) (B⁻¹^j) a).c| ≤ 10) (hp : p ∈ Y) :
    pts Y (zoom o (B⁻¹^i) (B⁻¹^j)) p (B⁻¹^k) ≤ B^(E (i+k) j) * B^10 := by
  have hpos : 0 < B := by linarith only [hB]
  have hupper := (hU (i+k) j (by omega)).2 p 1 20 20 (by norm_num) (by norm_num) le_rfl
  rw [one_mul, pow_add B⁻¹ (i+k) j, pow_add B⁻¹ i k,
      show B⁻¹^i * B⁻¹^k * B⁻¹^j = B⁻¹^i * B⁻¹^j * B⁻¹^k by ring,
      mul_comm (B⁻¹^i) (B⁻¹^k)] at hupper
  refine (pts_le_mass (by positivity) (by positivity) hYS hz hp (by positivity)).trans
    (hupper.trans ?_)
  calc
    _ = B ^ E (i+k) j * B^5 * 400 := by ring
    _ ≤ _ := budget hB (by positivity) (by norm_num)

lemma lines (hB : 10000 ≤ B) (hU : Uniform S B m E)
    {i j k l : ℕ} (h : i+j+k ≤ m) (hl : l ≤ k) (hYS : Y ⊆ S)
    (hz : ∀ a ∈ Y, |(zoom o (B⁻¹^i) (B⁻¹^j) a).x| ≤ 10) (hp : p ∈ Y) :
    lns Y (zoom o (B⁻¹^i) (B⁻¹^j)) p (1000000 * B⁻¹^l) ≤
      B ^ E i (j+k) * B^10 * (B^(k-l))^2 := by
  have hpos : 0 < B := by linarith only [hB]
  have hpow : 1 ≤ B^(k-l) := one_le_pow₀ (by linarith only [hB])
  have hc : B^(k-l) * (B⁻¹)^k = (B⁻¹)^l := by
    calc
      _ = B^(k-l) * ((B⁻¹)^(k-l) * (B⁻¹)^l) := by rw [← pow_add, Nat.sub_add_cancel hl]
      _ = (B⁻¹)^l := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hpos.ne', one_pow, one_mul]
  have hu := (hU i (j+k) (by omega)).2 p 20 (1000000 * B^(k-l)) (11000000 * B^(k-l))
    (by norm_num) (by linarith only [hpow]) (by linarith only [hpow])
  rw [pow_add B⁻¹ i (j+k), pow_add B⁻¹ j k,
      show 1000000 * B^(k-l) * (B⁻¹^j * B⁻¹^k) = (1000000 * B⁻¹^l) * B⁻¹^j by
        rw [← hc]; ring,
      show 11000000 * B^(k-l) * (B⁻¹^i * (B⁻¹^j * B⁻¹^k)) =
        (11 * (1000000 * B⁻¹^l)) * (B⁻¹^i * B⁻¹^j) by rw [← hc]; ring] at hu
  refine (lns_le_mass (by positivity) (by positivity) hYS hz hp).trans (hu.trans ?_)
  calc
    _ = (B ^ E i (j+k) * B^5 * 220000000000000) * (B^(k-l))^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (budget hB (by positivity) le_rfl) (sq_nonneg _)

/-- Two successive steps in the same rectangle stay in a constant enlargement. -/
lemma two_steps {y : Flag} (hu : 0 < u) (hw : 0 < w)
    (hy : patch o u w (2*(u*w)) y) (hq : patch y u w (2*(u*w)) q) :
    patch o (10*u) (10*w) (10*(u*w)) q := by
  refine ⟨(abs_sub_le q.x y.x o.x).trans ((add_le_add hq.1 hy.1).trans ?_),
    (abs_sub_le q.c y.c o.c).trans ((add_le_add hq.2.1 hy.2.1).trans ?_), ?_⟩
  · linarith only [hu]
  · linarith only [hw]
  · rw [show res q o = res q y + res y o + (y.c - o.c)*(q.x - y.x) by unfold res; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have a := (abs_add_le _ _).trans (add_le_add hq.2.2 hy.2.2)
    have b := mul_le_mul hy.2.1 hq.1 (abs_nonneg _) hw.le
    exact (add_le_add a b).trans (by linarith only [mul_pos hu hw])

/-- The mixed center uses the point of a and the direction of b. -/
def mixed (a b : Flag) : Flag := ⟨a.x, a.y, b.c⟩

/-- Starting with a flag y, vary the point by ur and the direction by wr.
The resulting pair gives an incidence, and y lies near its mixed center. -/
lemma triple {y a b : Flag} (hu : 0 < u) (hw : 0 < w) (hr : 0 < r) (hr1 : r ≤ 1)
    (hy : patch o u w (2*(u*w)) y) (ha : patch y (u*r) w (2*(u*r*w)) a)
    (hb : patch y u (w*r) (2*(u*(w*r))) b) :
    patch o (10*u) (10*w) (10*(u*w)) a ∧ patch o (10*u) (10*w) (10*(u*w)) b ∧
      |res (zoom o u w a) (zoom o u w b)| ≤ 32*r ∧
      patch (mixed a b) (u*r) (w*r) (3*(u*w*r)) y := by
  have hs : u*r ≤ u := mul_le_of_le_one_right hu.le hr1
  have hs' : w*r ≤ w := mul_le_of_le_one_right hw.le hr1
  have ha' : |a.x - y.x| ≤ u := ha.1.trans hs
  have hb' : |y.c - b.c| ≤ w*r := (abs_sub_comm _ _).le.trans hb.2.1
  have hdy : |a.x - b.x| ≤ u+u :=
    (abs_sub_le _ y.x _).trans (add_le_add ha' ((abs_sub_comm _ _).le.trans hb.1))
  refine ⟨two_steps hu hw hy ⟨ha', ha.2.1, ha.2.2.trans ?_⟩,
    two_steps hu hw hy ⟨hb.1, hb.2.1.trans hs', hb.2.2.trans ?_⟩, ?_,
    (abs_sub_comm _ _).le.trans ha.1, hb', ?_⟩
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hw.le) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs' hu.le) (by norm_num)
  · rw [zoom_res hu hw, abs_div, abs_of_pos (mul_pos hu hw), div_le_iff₀ (mul_pos hu hw),
        show res a b = res a y - res b y + (y.c - b.c)*(a.x - b.x) by unfold res; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have h₁ := (abs_sub _ _).trans (add_le_add ha.2.2 hb.2.2)
    have h₂ := mul_le_mul hb' hdy (abs_nonneg _) (mul_pos hw hr).le
    exact (add_le_add h₁ h₂).trans (by linarith only [mul_pos (mul_pos hu hw) hr])
  · rw [show res y (mixed a b) = -res a y + (b.c - y.c)*(a.x - y.x) by
      simp only [res, mixed]; ring]
    apply (abs_add_le _ _).trans
    rw [abs_neg, abs_mul]
    exact (add_le_add ha.2.2 (mul_le_mul hb.2.1 ha' (abs_nonneg _)
      (mul_pos hw hr).le)).trans_eq (by ring)

/-- Count a finite relation first by witnesses, then by pairs. -/
lemma count {α β : Type} (A : Finset α) (J : Finset β)
    (T : α → Finset β) (M : β → Finset α)
    (h : ∀ y ∈ A, ∀ v ∈ T y, v ∈ J ∧ y ∈ M v) :
    ∑ y ∈ A, ((T y).card : ℝ) ≤ ∑ v ∈ J, ((M v).card : ℝ) := by
  calc
    _ ≤ ∑ y ∈ A, ∑ v ∈ J, if y ∈ M v then (1 : ℝ) else 0 := by
      refine sum_le_sum fun y hy => ?_
      rw [sum_boole]
      exact Nat.cast_le.mpr (card_le_card fun v hv => mem_filter.mpr (h y hy v hv))
    _ = ∑ v ∈ J, ∑ y ∈ A, if y ∈ M v then (1 : ℝ) else 0 := sum_comm
    _ ≤ _ := by
      refine sum_le_sum fun v hv => ?_
      rw [sum_boole]
      exact Nat.cast_le.mpr (card_le_card fun y hy => (mem_filter.mp hy).2)

lemma count_prod {α β : Type} (A : Finset α) (J : Finset (β × β))
    (L R : α → Finset β) (M : β × β → Finset α)
    (h : ∀ y ∈ A, ∀ a ∈ L y, ∀ b ∈ R y, (a,b) ∈ J ∧ y ∈ M (a,b))
    {d₀ d₁ d₂ d₃ : ℝ} (hB : 0 ≤ B) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hA : d₀ ≤ B * A.card)
    (hL : ∀ y ∈ A, d₁ ≤ B * (L y).card)
    (hR : ∀ y ∈ A, d₂ ≤ B * (R y).card)
    (hM : ∀ v ∈ J, ((M v).card : ℝ) ≤ d₃) :
    d₀ * d₁ * d₂ ≤ B^3 * (J.card * d₃) := by
  have hcount := count A J (fun y => L y ×ˢ R y) M (by
    rintro y hy ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    exact h y hy a ha b hb)
  calc
    _ ≤ (B*A.card) * d₁ * d₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA h₁) h₂
    _ = ∑ _y ∈ A, B * (d₁*d₂) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ y ∈ A, B^3 * ((L y ×ˢ R y).card : ℝ) := by
      refine sum_le_sum fun y hy => ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (hL y hy) (hR y hy) h₂
        (by positivity)) hB).trans_eq ?_
      rw [card_product, Nat.cast_mul]
      ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hcount.trans ((sum_le_sum hM).trans_eq (by rw [sum_const, nsmul_eq_mul]))


noncomputable def small (S : Finset Flag) (o : Flag) (u w : ℝ) : Finset Flag :=
  S.filter (patch o u w (2*(u*w)))

noncomputable def large (S : Finset Flag) (o : Flag) (u w : ℝ) : Finset Flag :=
  S.filter (patch o (10*u) (10*w) (10*(u*w)))

noncomputable def pairs (Y : Finset Flag) (z : Flag → Flag) (r : ℝ) : Finset (Flag × Flag) :=
  (Y ×ˢ Y).filter fun v => |res (z v.1) (z v.2)| ≤ 32*r

noncomputable def witnesses (S : Finset Flag) (u w r : ℝ) (v : Flag × Flag) : Finset Flag :=
  S.filter (patch (mixed v.1 v.2) (u*r) (w*r) (3*(u*w*r)))

lemma covering (hu : 0 < u) (hw : 0 < w) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∀ y ∈ small S o u w, ∀ a ∈ small S y (u*r) w, ∀ b ∈ small S y u (w*r),
      (a,b) ∈ pairs (large S o u w) (zoom o u w) r ∧ y ∈ witnesses S u w r (a,b) := by
  intro y hy a ha b hb
  obtain ⟨hyS, hy'⟩ := mem_filter.mp hy
  obtain ⟨haS, ha'⟩ := mem_filter.mp ha
  obtain ⟨hbS, hb'⟩ := mem_filter.mp hb
  obtain ⟨haL, hbL, hab, hyM⟩ := triple hu hw hr hr1 hy' ha' hb'
  exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨haS, haL⟩,
    mem_filter.mpr ⟨hbS, hbL⟩⟩, hab⟩, mem_filter.mpr ⟨hyS, hyM⟩⟩

lemma enough (hU : Uniform S B m E) {i j : ℕ} (h : i+j ≤ m) (ho : o ∈ S) :
    B ^ E i j ≤ B * ((small S o (B⁻¹^i) (B⁻¹^j)).card : ℝ) := by
  have h' := (hU i j h).1 o ho
  rw [pow_add] at h'
  exact h'

/-- The dimension lost when recentering is just one factor B^t. -/
lemma multiplicity (hB : 10000 ≤ B) (hU : Uniform S B m E) {i j t : ℕ}
    (h : i+j+2*t ≤ m) (v : Flag × Flag) :
    ((witnesses S (B⁻¹^i) (B⁻¹^j) (B⁻¹^t) v).card : ℝ) ≤
      B ^ E (i+t) (j+t) * B^5 * 1 * 1 * (3*B^t) := by
  have hb : 1 ≤ B := by linarith only [hB]
  have hpos : 0 < B := by linarith only [hB]
  have hpow : 1 ≤ B^t := one_le_pow₀ hb
  have hu := (hU (i+t) (j+t) (by omega)).2 (mixed v.1 v.2) 1 1 (3*B^t)
    le_rfl le_rfl (by linarith only [hpow])
  have e : 3*B^t * (B⁻¹^i * B⁻¹^t * (B⁻¹^j * B⁻¹^t)) =
      3 * (B⁻¹^i * B⁻¹^j * B⁻¹^t) := by
    calc
      _ = 3 * (B⁻¹^i * B⁻¹^j * B⁻¹^t) * (B^t * B⁻¹^t) := by ring
      _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hpos.ne', one_pow, mul_one]
  rw [one_mul, one_mul, pow_add B⁻¹ (i+t) (j+t), pow_add B⁻¹ i t, pow_add B⁻¹ j t, e] at hu
  exact hu

lemma initial (hB : 10000 ≤ B) (hU : Uniform S B m E) (ho : o ∈ S)
    {i j t : ℕ} (h : i+j+2*t ≤ m) :
    B ^ E i j * B ^ E (i+t) j * B ^ E i (j+t) ≤
      inc (large S o (B⁻¹^i) (B⁻¹^j)) (zoom o (B⁻¹^i) (B⁻¹^j)) (B⁻¹^t) *
        B ^ E (i+t) (j+t) * B ^ t * B ^ 20 := by
  have hpos : 0 < B := by linarith only [hB]
  have hr : B⁻¹^t ≤ 1 := pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (by linarith only [hB]))
  let A := small S o (B⁻¹^i) (B⁻¹^j)
  let J := pairs (large S o (B⁻¹^i) (B⁻¹^j)) (zoom o (B⁻¹^i) (B⁻¹^j)) (B⁻¹^t)
  have hc := count_prod A J
    (fun y => small S y (B⁻¹^i * B⁻¹^t) (B⁻¹^j))
    (fun y => small S y (B⁻¹^i) (B⁻¹^j * B⁻¹^t))
    (witnesses S (B⁻¹^i) (B⁻¹^j) (B⁻¹^t))
    (covering (by positivity) (by positivity) (by positivity) hr)
    (d₁ := B ^ E (i+t) j) (d₂ := B ^ E i (j+t)) hpos.le (by positivity) (by positivity)
    (enough hU (i := i) (j := j) (by omega) ho)
    (fun y hy => by
      rw [← pow_add]
      exact enough hU (by omega) (mem_filter.mp hy).1)
    (fun y hy => by
      rw [← pow_add]
      exact enough hU (by omega) (mem_filter.mp hy).1)
    (fun v _ => multiplicity hB hU h v)
  have h₁ : 3 ≤ B^12 :=
    (show (3:ℝ) ≤ 3^12 by norm_num).trans (pow_le_pow_left₀ (by norm_num)
      (by linarith only [hB]) _)
  refine hc.trans ?_
  calc
    _ = (J.card * B ^ E (i+t) (j+t) * B ^ t) * (B^8 * 3) := by ring
    _ ≤ (J.card * B ^ E (i+t) (j+t) * B ^ t) * (B^8 * B^12) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity)
    _ = _ := by rw [← pow_add]; rfl

end LocalBoxes

open LocalBoxes in
/-- Blow up an occupied rectangle and count incidences there at a chosen initial scale. -/
theorem localData {S : Finset Flag} {B : ℝ} {m : ℕ} {E : ℕ → ℕ → ℕ}
    (hB : 10000 ≤ B) (hne : S.Nonempty) (hu : Uniform S B m E)
    (hf : free S (32 * (B⁻¹)^m)) (i j t : ℕ) (h : i+j+2*t ≤ m) :
    LocalData S B m E i j t := by
  obtain ⟨o, ho⟩ := hne
  have hpos : 0 < B := by linarith only [hB]
  let Y := large S o (B⁻¹^i) (B⁻¹^j)
  let z := zoom o (B⁻¹^i) (B⁻¹^j)
  have hYS : Y ⊆ S := filter_subset _ _
  have hz : ∀ p ∈ Y, |(z p).x| ≤ 10 ∧ |(z p).y| ≤ 10 ∧ |(z p).c| ≤ 10 :=
    fun _ hp => zoom_box (by positivity) (by positivity) (mem_filter.mp hp).2
  refine ⟨Y, z, hYS, hz, ?_, ?_, ?_, ?_, initial hB hu ho h⟩
  · have hupper := (hu i j (by omega)).2 o 10 10 10 (by norm_num) (by norm_num) le_rfl
    rw [pow_add] at hupper
    refine hupper.trans ?_
    calc
      _ = B ^ E i j * B^5 * 1000 := by ring
      _ ≤ _ := budget hB (by positivity) (by norm_num)
  · intro p hp q hq hpq
    dsimp only [z]
    rw [zoom_res (by positivity) (by positivity), abs_div,
      abs_of_pos (show 0 < B⁻¹^i * B⁻¹^j by positivity),
      lt_div_iff₀ (by positivity), mul_assoc, ← pow_add, ← pow_add, Nat.sub_add_cancel (by omega)]
    exact hf p (hYS hp) q (hYS hq) hpq
  · intro k hk p hp
    exact points hB hu hk hYS (fun a ha => (hz a ha).2.2) hp
  · intro k hk l hl p hp
    exact lines hB hu hk hl hYS (fun a ha => (hz a ha).1) hp

end Htri

namespace Htri

open Finset Classical

namespace Telescoping

/-- Pass the normalized incidence bound down the scales until an error term
dominates, or until the final scale. -/
lemma stop {n t : ℕ} (f g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k)
    (last : f n ≤ g n)
    (step : ∀ k < n, f k ≤ 1024^2 * f (k+1) ∨ f k ≤ g k) (ht : t ≤ n) :
    ∃ s, t ≤ s ∧ s ≤ n ∧ f t ≤ 1024^(2*(n-t))*g s := by
  induction ht using Nat.decreasingInduction with
  | self => exact ⟨n, le_rfl, le_rfl, by simpa using last⟩
  | of_succ k hk ih =>
    rcases step k hk with h | h
    · obtain ⟨s, hks, hsn, hs⟩ := ih
      refine ⟨s, by omega, hsn, h.trans ?_⟩
      refine (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 1024^2)).trans_eq ?_
      rw [← mul_assoc, ← pow_add, show 2+2*(n-(k+1)) = 2*(n-k) by omega]
    · exact ⟨k, le_rfl, hk.le, h.trans
        (le_mul_of_one_le_left (hg k) (one_le_pow₀ (by norm_num)))⟩

lemma diagonal {Y : Finset Flag} {z : Flag → Flag} {r : ℝ}
    (h : ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → 32*r < |res (z p) (z q)|) :
    inc Y z r ≤ (Y.card : ℝ) := by
  unfold inc
  apply Nat.cast_le.mpr
  refine (card_le_card ?_).trans_eq (diag_card Y)
  intro v hv
  obtain ⟨hvY, hv'⟩ := mem_filter.mp hv
  obtain ⟨hp,hq⟩ := mem_product.mp hvY
  exact mem_diag.mpr ⟨hp, by_contra fun hne => (h v.1 hp v.2 hq hne).not_ge hv'⟩

variable {B : ℝ} {k a b c d s t : ℕ}

lemma error (hB : 0 < B) {q N : ℝ} (hN : 0 ≤ N) (hcard : N ≤ B^a*B^10)
    (h : q^2 * (B⁻¹)^k ≤ B^50 * N^2 * (B^b*B^10) * (B^c*B^10)) :
    (q*B^k)^2 ≤ B^(2*a + 3*k + b + c + 90) := by
  calc
    _ = q^2 * (B⁻¹)^k * B^(3*k) := by
      rw [show 3*k = k+k*2 by omega, pow_add B k, ← mul_assoc, mul_assoc (q^2),
        ← mul_pow, inv_mul_cancel₀ hB.ne', one_pow, mul_one, pow_mul, mul_pow]
    _ ≤ B^50 * N^2 * (B^b*B^10) * (B^c*B^10) * B^(3*k) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ B^50 * (B^a*B^10)^2 * (B^b*B^10) * (B^c*B^10) * B^(3*k) := by
      gcongr
    _ = _ := by
      rw [show 2*a = a*2 by omega]
      simp only [pow_add, pow_mul B a 2]
      ring

lemma final_scale (hB : 1 ≤ B) {q : ℝ} (hq : 0 ≤ q) (h : q ≤ B^a*B^10) :
    (q*B^k)^2 ≤ B^(2*a + 3*k + b + c + 90) := by
  have hp : 0 < B := zero_lt_one.trans_le hB
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ B^k)) 2).trans ?_
  rw [← pow_add, ← pow_add, ← pow_mul]
  exact pow_le_pow_right₀ hB (by omega)

lemma compare (hB : 1 < B) {q : ℝ} (a x y d s b c t : ℕ)
    (lo : B^a * B^x * B^y ≤ q * B^d * B^t * B^20)
    (hi : (q*B^t)^2 ≤ B^2 * B^(2*a + 3*s + b + c + 90)) :
    2*x + 2*y ≤ 2*d + 3*s + b + c + 500 := by
  have hp : 0 < B := zero_lt_one.trans hB
  have e : B^((a+x+y)*2) ≤ B^(2 + (2*a + 3*s + b + c + 90) + (d+20)*2) := by
    calc
      _ = (B^a * B^x * B^y)^2 := by rw [pow_mul, pow_add, pow_add]
      _ ≤ (q * B^d * B^t * B^20)^2 := pow_le_pow_left₀ (by positivity) lo _
      _ = (q*B^t)^2 * B^((d+20)*2) := by rw [pow_mul, pow_add]; ring
      _ ≤ (B^2 * B^(2*a + 3*s + b + c + 90)) * B^((d+20)*2) :=
        mul_le_mul_of_nonneg_right hi (by positivity)
      _ = _ := by rw [← pow_add, ← pow_add]
  have := (pow_le_pow_iff_right₀ hB).mp e
  omega

end Telescoping

open Telescoping in
/-- A necessary condition on the mass exponents of a configuration without
off-diagonal incidences at the smallest scale. -/
theorem telescope (hl : HighLow) {S : Finset Flag} {B : ℝ} {m : ℕ} {E : ℕ → ℕ → ℕ}
    (hB : 10000 ≤ B) (hm : (m : ℝ) ≤ B) (hbig : (1024 : ℝ) ^ m ≤ B)
    (i j t : ℕ) (h : i+j+2*t ≤ m) (hd : LocalData S B m E i j t) :
    ∃ s : ℕ, t ≤ s ∧ i+j+s ≤ m ∧
      2 * E (i+t) j + 2 * E i (j+t) ≤
        2 * E (i+t) (j+t) + 3*s + E (i+s) j + E i (j+s) + 500 := by
  obtain ⟨Y, z, _, hz, hcard, hf, hpts, hlns, hinit⟩ := hd
  have hp : 0 < B := by linarith only [hB]
  have h₁ : 1 < B := by linarith only [hB]
  let n := m - (i+j)
  let I (k : ℕ) := inc Y z ((B⁻¹)^k)
  let f (k : ℕ) := (I k * B^k)^2
  let g (k : ℕ) := B^(2*E i j + 3*k + E (i+k) j + E i (j+k) + 90)
  have hI (k : ℕ) : 0 ≤ I k := by unfold I inc; positivity
  have last : f n ≤ g n := final_scale h₁.le (hI n) ((diagonal hf).trans hcard)
  have step : ∀ k < n, f k ≤ 1024^2 * f (k+1) ∨ f k ≤ g k := by
    intro k hk
    have hk' : i+j+k ≤ m := by unfold n at hk; omega
    have hkm : (k : ℝ) ≤ B := (Nat.cast_le.mpr (show k ≤ m by omega)).trans hm
    rcases hl B k hB hkm Y z hz (B ^ E (i+k) j * B^10) (B ^ E i (j+k) * B^10)
      (by positivity) (by positivity) (hpts k hk') (hlns k hk') with hlow | hhigh
    · left
      calc
        _ ≤ (1024 * B * I (k+1) * B^k)^2 :=
          pow_le_pow_left₀ (mul_nonneg (hI k) (by positivity))
            (mul_le_mul_of_nonneg_right hlow (by positivity)) 2
        _ = 1024^2 * f (k+1) := by unfold f; rw [pow_succ B k]; ring
    · exact Or.inr (error hp (Nat.cast_nonneg _) hcard hhigh)
  obtain ⟨s, hts, hsn, hs⟩ := stop f g (by intro k; unfold g; positivity) last step
    (show t ≤ n by unfold n; omega)
  refine ⟨s, hts, by unfold n at hsn; omega, ?_⟩
  have hfac : (1024 : ℝ)^(2*(n-t)) ≤ B^2 := by
    rw [Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1024) (show n-t ≤ m by unfold n; omega)).trans hbig) 2
  exact Telescoping.compare h₁ (E i j) (E (i+t) j) (E i (j+t)) (E (i+t) (j+t))
    s (E (i+s) j) (E i (j+s)) t hinit
    (hs.trans (mul_le_mul_of_nonneg_right hfac (by unfold g; positivity)))

end Htri

namespace Htri.Scale

/-- F is twice the logarithm of the covering number, with three times
the depth subtracted. These are the conditions imposed by the geometry. -/
def Slow (m : ℕ) (F : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j a b : ℕ, i ≤ a → j ≤ b → a+b ≤ m →
    F a b ≤ F i j + 20 * ((a : ℝ) + b - (i + j : ℕ))

/-- The upper bound from telescoping the high-low inequality, expressed in F. -/
def Bound (m : ℕ) (F : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j t : ℕ, i+j+2*t ≤ m →
  ∃ s : ℕ, t ≤ s ∧ i+j+s ≤ m ∧
    2*F (i+t) (j+t) - 2*F (i+t) j - 2*F i (j+t) +
      F (i+s) j + F i (j+s) ≤ 1000

/-- All finer scales have substantial growth starting at this pair of scales. -/
def Good (m : ℕ) (F : ℕ → ℕ → ℝ) (η : ℝ) (i j : ℕ) : Prop :=
  i+j ≤ m ∧ ∀ a b : ℕ, i ≤ a → j ≤ b → a+b ≤ m →
    F i j + η * ((a : ℝ) + b - (i + j : ℕ)) ≤ F a b

/-- A chain of good scales whose increments are nearly horizontal or
diagonal, in the sense that the second increment can exceed the first
one by at most a small proportion of the total. -/
structure Chain (m : ℕ) (F : ℕ → ℕ → ℝ) (η : ℝ) (W N : ℕ) (X Y : ℕ → ℕ) : Prop where
  pos : 1 ≤ W
  good : ∀ i ≤ N, Good m F η (X i) (Y i)
  xmono : Monotone X
  ymono : Monotone Y
  gap : ∀ i < N, X (i+1) + Y (i+1) ≤ X i + Y i + W
  tilt : ∀ i j, i ≤ j → j ≤ N →
    ((Y j : ℝ) - Y i) - (X j - (X i : ℝ)) ≤
      η / 100 * ((X j : ℝ) + Y j - (X i + Y i : ℕ))

variable {m W N : ℕ} {X Y : ℕ → ℕ} {F : ℕ → ℕ → ℝ} {η : ℝ}

theorem Chain.advance (h : Chain m F η W N X Y) {i r : ℕ}
    (hr : 0 < r) (hend : X i + Y i + r ≤ X N + Y N) :
    ∃ j a b : ℕ, i ≤ j ∧ j ≤ N ∧ X j = X i + a ∧ Y j = Y i + b ∧
      r ≤ a+b ∧ a+b ≤ r+W ∧
      (b : ℝ) - a ≤ η / 100 * (a + (b : ℝ)) := by
  classical
  have hex : ∃ j, j ≤ N ∧ X i + Y i + r ≤ X j + Y j := ⟨N, le_rfl, hend⟩
  let j := Nat.find hex
  obtain ⟨hj, hj'⟩ : j ≤ N ∧ X i + Y i + r ≤ X j + Y j := Nat.find_spec hex
  have hij : i < j := by
    by_contra! hn
    have := h.xmono hn
    have := h.ymono hn
    omega
  have hprev : ¬(j-1 ≤ N ∧ X i + Y i + r ≤ X (j-1) + Y (j-1)) :=
    Nat.find_min hex (show j-1 < j by omega)
  have hg := h.gap (j-1) (by omega)
  rw [show j-1+1 = j by omega] at hg
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (h.xmono hij.le)
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (h.ymono hij.le)
  refine ⟨j, a, b, hij.le, hj, ha, hb, by omega, by omega, ?_⟩
  have ht := h.tilt i j hij.le hj
  rw [ha, hb] at ht
  push_cast at ht
  linarith

theorem Good.lower {x y : ℕ} (h : Good m F η x y) (a b : ℕ)
    (hab : x+y+a+b ≤ m) :
    F x y + η * (a + (b : ℝ)) ≤ F (x+a) (y+b) := by
  have ht := h.2 (x+a) (y+b) (by omega) (by omega) (by omega)
  push_cast at ht
  linarith

set_option maxHeartbeats 600000 in
/-- If the vertical growth is at least σ on a whole interval of
scales, a tilted step in the chain forces a larger lower bound.
The two directions in the mixed difference have the same length a. -/
theorem improve_ineq {a b r w σ v v' u z : ℝ}
    (hη : 0 < η) (he : η ≤ 1) (hs : 0 ≤ σ) (hs' : σ ≤ 21)
    (hw : 1 ≤ w) (hr : 100000 * w ≤ η * r)
    (hd : r ≤ a+b) (ht : b-a ≤ η / 100 * (a+b))
    (hu : σ * a ≤ u) (hz : σ * r ≤ z)
    (hslow : v' ≤ v + 20*w) (hbad : 2*u - 2*v' + η*r + z ≤ 1000) :
    (σ + η/8) * r ≤ v := by
  have hr0 : 0 ≤ r := by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg hη h]
  have ha : (1 - η/100) * r ≤ 2*a := by
    linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ 1 - η/100 by linarith)]
  have he' := mul_le_mul_of_nonneg_right hs' (mul_nonneg hη.le hr0)
  linarith [mul_le_mul_of_nonneg_left ha hs]

/-- There is room to apply a previous estimate at the next point of
the chain, including at the shorter horizontal displacement. -/
theorem room {J L r a b : ℕ} (he : η ≤ 1) (hJ : 4 ≤ J)
    (hwr : J * (L+1) * W ≤ r)
    (hr : r ≤ a+b) (hw : a+b ≤ r+W)
    (ht : (b : ℝ) - a ≤ η / 100 * (a + (b : ℝ))) :
    L*W ≤ a ∧ a+b+L*a ≤ J * (L+1) * r ∧ r ≤ J * (L+1) * r := by
  have hr' : 4 * (L+1) * W ≤ r := by
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hJ)).trans hwr
  have hab : a+b ≤ 3*a := by
    have h := mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ a + (b:ℝ) by positivity)
    have hu : (a:ℝ) + b ≤ 3*a := by linarith
    exact_mod_cast hu
  have hh : 4*(L*W) + 4*W ≤ r := by linarith
  have htot : 4*(L+1)*r ≤ J * (L+1) * r :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hJ)
  have ha : a ≤ 2*r := by omega
  have hLa := Nat.mul_le_mul_left L ha
  exact ⟨by omega, by nlinarith, by nlinarith⟩

/-- Vertical increments with room on both sides of the selected scale. -/
def Growth (F : ℕ → ℕ → ℝ) (W N : ℕ) (X Y : ℕ → ℕ) (L : ℕ) (σ : ℝ) : Prop :=
  ∀ (i r : ℕ), i ≤ N → L*W ≤ r → X i + Y i + L*r ≤ X N + Y N →
    σ * r ≤ F (X i) (Y i + r) - F (X i) (Y i)

theorem growth_tail {i L J r t : ℕ} {σ : ℝ}
    (hc : Chain m F η W N X Y) (hg : Growth F W N X Y L σ)
    (hs : 0 ≤ σ) (hs' : σ ≤ 21) (hη : 0 < η) (hJ : 100000 ≤ η * J)
    (hi : i ≤ N) (hl : L*W ≤ r)
    (hend : X i + Y i + J * (L+1) * r ≤ X N + Y N)
    (hrt : r ≤ t) (ht : X i + Y i + t ≤ m) :
    σ * r ≤ F (X i) (Y i + t) - F (X i) (Y i) := by
  by_cases h : t ≤ J*r
  · have ht' : L*t ≤ J * (L+1) * r := by
      calc
        L*t ≤ L*(J*r) := Nat.mul_le_mul_left _ h
        _ ≤ J * (L+1) * r := by nlinarith
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hrt : (r:ℝ) ≤ t) hs).trans
      (hg i t hi (hl.trans hrt) (by omega))
  · have ht' : (J : ℝ) * r ≤ t := by exact_mod_cast (le_of_not_ge h)
    have h₁ := (hc.good i hi).lower 0 t (by omega)
    simp only [Nat.add_zero, Nat.cast_zero, zero_add] at h₁
    linarith [mul_le_mul_of_nonneg_left ht' hη.le,
      mul_le_mul_of_nonneg_right (hs'.trans (by linarith : (21:ℝ) ≤ η * J))
        (Nat.cast_nonneg (α := ℝ) r)]

set_option maxHeartbeats 1000000 in
theorem growth_step {L J : ℕ} {σ : ℝ}
    (hη : 0 < η) (he : η ≤ 1) (hJ : 100000 ≤ η * J) (hL : 1 ≤ L)
    (hslow : Slow m F) (hb : Bound m F)
    (hc : Chain m F η W N X Y) (hg : Growth F W N X Y L σ)
    (hs : 0 ≤ σ) (hs' : σ ≤ 21) :
    Growth F W N X Y (J*(L+1)) (σ + η/8) := by
  intro i r hi hwr hend
  have hJ' : 4 ≤ J := by
    have hj : (4 : ℝ) ≤ J := by
      linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) J)]
    exact_mod_cast hj
  have hp := hc.pos
  have hwr' : J*W ≤ r := by
    apply le_trans _ hwr
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hl : L*W ≤ r := by
    apply le_trans _ hwr
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hr : 1 ≤ r := by nlinarith
  have hrm : r ≤ J*(L+1)*r := by
    apply Nat.le_mul_of_pos_left
    positivity
  obtain ⟨j, a, b, hij, hj, hx, hy, hd, hd', ht⟩ :=
    hc.advance (i := i) (r := r) hr (by omega)
  obtain ⟨hw, hq, _⟩ := room he hJ' hwr hd hd' ht
  have hEnd := (hc.good N le_rfl).1
  have hla : a ≤ L*a := Nat.le_mul_of_pos_left _ hL
  have hfu := hg j a hj hw (by omega)
  rw [hx, hy] at hfu
  obtain ⟨s, hs₁, hs₂, hbound⟩ := hb (X i) (Y i + b) a (by omega)
  have hlow := (hc.good i hi).lower s b (by omega)
  have hz := growth_tail (i := i) (t := b+s) hc hg hs hs' hη hJ hi hl hend
    (by omega) (by omega)
  rw [← Nat.add_assoc] at hz
  have hsl := hslow (X i) (Y i + r) (X i) (Y i + b + a)
    le_rfl (by omega) (by omega)
  push_cast at hsl
  have hdr : (r:ℝ) ≤ a+b := by exact_mod_cast hd
  have hdw : (a:ℝ) + b ≤ r+W := by exact_mod_cast hd'
  have hrs : (r:ℝ) ≤ s+b := by exact_mod_cast (show r ≤ s+b by omega)
  have hlarge : 100000 * (W:ℝ) ≤ η * r := by
    have hl' : (J:ℝ) * W ≤ r := by exact_mod_cast hwr'
    linarith [mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg (α := ℝ) W),
      mul_le_mul_of_nonneg_left hl' hη.le]
  refine improve_ineq (v' := F (X i) (Y i + b + a) - F (X i) (Y i))
    hη he hs hs' (by exact_mod_cast hp : (1:ℝ) ≤ W) hlarge hdr ht hfu hz ?_ ?_
  · linarith
  · linarith [mul_le_mul_of_nonneg_left hrs hη.le]


theorem growth_iterate (hη : 0 < η) (he : η ≤ 1) {J : ℕ}
    (hJ : 100000 ≤ η * J) (n : ℕ) (hn : n * (η/8) ≤ 21) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {m W N : ℕ} {X Y : ℕ → ℕ} {F : ℕ → ℕ → ℝ},
      Slow m F → Bound m F → Chain m F η W N X Y →
        Growth F W N X Y L (n * (η/8)) := by
  induction n with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    intro m W N X Y F _ _ hc i r hi _ hend
    rw [one_mul] at hend
    have := (hc.good N le_rfl).1
    have h := (hc.good i hi).lower 0 r (by omega)
    simp only [Nat.add_zero, Nat.cast_zero, zero_add, zero_mul] at h ⊢
    linarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) r)]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hn ⊢
    have hn' : (n : ℝ) * (η/8) ≤ 21 := by linarith
    obtain ⟨L, hL, hg⟩ := ih hn'
    have hj : 0 < J := by
      by_contra! h
      norm_num [Nat.eq_zero_of_le_zero h] at hJ
    refine ⟨J*(L+1), Nat.succ_le_of_lt (by positivity), ?_⟩
    intro m W N X Y F hslow hb hc
    exact growth_step hη he hJ hL hslow hb hc (hg hslow hb hc) (by positivity) hn'

/-- Any chain as above is of bounded length when measured in units
of its maximum gap. The bound depends only on the growth margin. -/
theorem chainBound (hη : 0 < η) (he : η ≤ 1) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {m W N : ℕ} {X Y : ℕ → ℕ} {F : ℕ → ℕ → ℝ},
      Slow m F → Bound m F → Chain m F η W N X Y →
      X N + Y N < X 0 + Y 0 + L*W := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (100000/η)
  have hJ' : 100000 ≤ η * (J:ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hη).mp hJ).le
  let n := ⌊20 / (η/8)⌋₊ + 1
  have hd : 0 < η/8 := by positivity
  have hn : 20 < n * (η/8) := by
    rw [← div_lt_iff₀ hd]
    simpa [n] using Nat.lt_floor_add_one (20 / (η/8))
  have hn' : n * (η/8) ≤ 21 := by
    have := (le_div_iff₀ hd).mp (Nat.floor_le (show 0 ≤ 20 / (η/8) by positivity))
    simp only [n, Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨L, hL, hg⟩ := growth_iterate hη he hJ' n hn'
  refine ⟨L*L, Nat.succ_le_of_lt (by positivity), ?_⟩
  intro m W N X Y F hslow hb hc
  by_contra! h
  rw [Nat.mul_assoc] at h
  have hw := hc.pos
  have h₁ := hg hslow hb hc 0 (L*W) (Nat.zero_le _) le_rfl h
  have := (hc.good N le_rfl).1
  have := Nat.le_mul_of_pos_left (L*W) hL
  have h₂ := hslow (X 0) (Y 0) (X 0) (Y 0 + L*W) le_rfl (by omega) (by omega)
  push_cast at h₁ h₂
  linarith [mul_lt_mul_of_pos_right hn (by positivity : (0:ℝ) < L*W)]

end Htri.Scale

namespace Htri.Scale

open Finset

/-- Average increment over n steps starting at i. -/
noncomputable def speed (X : ℕ → ℕ) (i n : ℕ) : ℝ :=
  ((X (i+n) : ℝ) - X i) / n

theorem speed_nonneg {X : ℕ → ℕ} (hx : Monotone X) (i n : ℕ) :
    0 ≤ speed X i n :=
  div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hx (by omega)))) (by positivity)

theorem speed_sum (X : ℕ → ℕ) (i : ℕ) {K d : ℕ} (hk : 0 < K) (hd : 0 < d) :
    ∑ j ∈ range K, speed X (i+j*d) d = K * speed X i (K*d) := by
  unfold speed
  rw [← Finset.sum_div]
  have he : (∑ j ∈ range K, ((X (i+j*d+d) : ℝ) - X (i+j*d))) =
      (X (i+K*d) : ℝ) - X i := by
    simpa only [Nat.succ_mul, Nat.add_assoc, Nat.zero_mul, Nat.add_zero] using
      (Finset.sum_range_sub (fun j => (X (i+j*d) : ℝ)) K)
  rw [he, Nat.cast_mul]
  field_simp

/-- The linear term keeps the selected averages bounded, while the
quadratic term detects variation between consecutive subintervals. -/
noncomputable def score (D x y : ℝ) : ℝ := x^2 + y^2 - D*(x+y)

theorem score_upper {D x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 2*(x+y) ≤ D) :
    2 * score D x y ≤ -D*(x+y) := by
  unfold score
  nlinarith [mul_le_mul_of_nonneg_right h (add_nonneg hx hy)]

theorem score_nonpos {D x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 2*(x+y) ≤ D) :
    score D x y ≤ 0 := by
  linarith [score_upper hx hy h, mul_nonneg (show 0 ≤ D by linarith) (add_nonneg hx hy)]

theorem score_control {D x y C : ℝ} (hD : 0 < D)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 2*(x+y) ≤ D)
    (hs : -D*C ≤ score D x y) : x+y ≤ 2*C := by
  apply le_of_mul_le_mul_left _ hD
  linarith [score_upper hx hy h]

theorem score_identity {K : ℕ} (D x y : ℝ) (X Y : ℕ → ℝ)
    (hx : ∑ i ∈ range K, X i = K*x) (hy : ∑ i ∈ range K, Y i = K*y) :
    ∑ i ∈ range K, score D (X i) (Y i) =
      K * score D x y + ∑ i ∈ range K, ((X i-x)^2 + (Y i-y)^2) := by
  have e : ∀ i, score D (X i) (Y i) =
      score D x y + ((X i-x)^2 + (Y i-y)^2) +
        ((2*x-D)*(X i-x) + (2*y-D)*(Y i-y)) := by
    intro i
    unfold score
    ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const,
    card_range, nsmul_eq_mul, hx, hy, sub_self, mul_zero, add_zero]

theorem score_gain {K : ℕ} (hk : 0 < K) {δ : ℝ} (hd : 0 < δ)
    (D x y : ℝ) (X Y : ℕ → ℝ)
    (hx : ∑ i ∈ range K, X i = K*x) (hy : ∑ i ∈ range K, Y i = K*y)
    (hn : ¬ ∀ i < K, |X i - x| ≤ δ ∧ |Y i - y| ≤ δ) :
    ∃ i < K, score D x y + δ^2/K ≤ score D (X i) (Y i) := by
  push Not at hn
  obtain ⟨j, hj, hu⟩ := hn
  have h₁ : δ^2 ≤ (X j-x)^2 + (Y j-y)^2 := by
    by_cases hxj : |X j - x| ≤ δ
    · have ht := pow_le_pow_left₀ hd.le (hu hxj).le 2
      rw [sq_abs] at ht
      linarith [sq_nonneg (X j - x)]
    · have ht := pow_le_pow_left₀ hd.le (le_of_not_ge hxj) 2
      rw [sq_abs] at ht
      linarith [sq_nonneg (Y j - y)]
  have h₂ : δ^2 ≤ ∑ i ∈ range K, ((X i-x)^2 + (Y i-y)^2) :=
    h₁.trans (single_le_sum (f := fun i => (X i-x)^2 + (Y i-y)^2)
      (fun _ _ => by positivity) (mem_range.mpr hj))
  have h₃ : ∑ _ ∈ range K, (score D x y + δ^2/K) ≤
      ∑ i ∈ range K, score D (X i) (Y i) := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_add, mul_div_cancel₀ _ (by positivity),
      score_identity D x y X Y hx hy]
    exact add_le_add le_rfl h₂
  simpa only [mem_range] using exists_le_of_sum_le (nonempty_range_iff.mpr hk.ne') h₃


/-- A block with K children whose average increments all approximate
the average increment of the entire block. -/
def Flat (K M : ℕ) (C δ : ℝ) (X Y : ℕ → ℕ) : Prop :=
  ∃ i d : ℕ, 0 < d ∧ i + K*d ≤ M ∧
    speed X i (K*d) + speed Y i (K*d) ≤ 2*C ∧
    ∀ j < K, |speed X (i+j*d) d - speed X i (K*d)| ≤ δ ∧
      |speed Y (i+j*d) d - speed Y i (K*d)| ≤ δ

set_option maxHeartbeats 800000 in
theorem find_block_aux {K M : ℕ} (hk : 0 < K)
    {X Y : ℕ → ℕ} (hx : Monotone X) (hy : Monotone Y) {C δ D : ℝ}
    (hd : 0 < δ) (hD : 0 < D) (hbig : 4*(K:ℝ)*C ≤ D) (hc : 0 < C)
    (n i : ℕ) (hi : i + K^n ≤ M)
    (hs : speed X i (K^n) + speed Y i (K^n) ≤ 2*C)
    (he : -D*C ≤ score D (speed X i (K^n)) (speed Y i (K^n)))
    (hrem : 0 < score D (speed X i (K^n)) (speed Y i (K^n)) + n * (δ^2/K)) :
    Flat K M C δ X Y := by
  induction n generalizing i with
  | zero =>
    have hK : (1:ℝ) ≤ K := by exact_mod_cast hk
    have hu : 2*(speed X i (K^0) + speed Y i (K^0)) ≤ D := by
      linarith [mul_le_mul_of_nonneg_right hK hc.le]
    have hne := score_nonpos (speed_nonneg hx _ _) (speed_nonneg hy _ _) hu
    simp only [Nat.cast_zero, zero_mul, add_zero] at hrem
    exact False.elim (hne.not_gt hrem)
  | succ n ih =>
    rw [pow_succ'] at hi hs he hrem
    let d := K^n
    have hdp : 0 < d := by unfold d; positivity
    let x := speed X i (K*d)
    let y := speed Y i (K*d)
    let X' := fun j => speed X (i+j*d) d
    let Y' := fun j => speed Y (i+j*d) d
    by_cases h : ∀ j < K, |X' j - x| ≤ δ ∧ |Y' j - y| ≤ δ
    · exact ⟨i, d, hdp, hi, hs, h⟩
    have hX : ∑ j ∈ range K, X' j = K*x := speed_sum _ _ hk hdp
    have hY : ∑ j ∈ range K, Y' j = K*y := speed_sum _ _ hk hdp
    obtain ⟨j, hj, hg⟩ := score_gain hk hd D x y X' Y' hX hY h
    have hu : X' j + Y' j ≤ (K:ℝ)*(x+y) := by
      rw [mul_add, ← hX, ← hY]
      exact add_le_add
        (single_le_sum (f := X') (fun _ _ => speed_nonneg hx _ _) (mem_range.mpr hj))
        (single_le_sum (f := Y') (fun _ _ => speed_nonneg hy _ _) (mem_range.mpr hj))
    have hr : 2*(X' j + Y' j) ≤ D := by
      change x+y ≤ 2*C at hs
      linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) K)]
    have hi' : i+j*d+d ≤ M := by
      change i+K*d ≤ M at hi
      have ht := Nat.mul_le_mul_right d hj
      rw [Nat.succ_mul] at ht
      omega
    change -D*C ≤ score D x y at he
    have he' : -D*C ≤ score D (X' j) (Y' j) := by
      linarith [show (0:ℝ) ≤ δ^2/K by positivity]
    apply ih (i+j*d) hi' (score_control hD (speed_nonneg hx _ _)
      (speed_nonneg hy _ _) hr he') he'
    change 0 < score D (X' j) (Y' j) + n * (δ^2/K)
    change 0 < score D x y + (↑(n+1) : ℝ) * (δ^2/K) at hrem
    push_cast at hrem
    linarith

theorem find_block {K : ℕ} (hk : 0 < K) {C δ : ℝ} (hc : 0 < C) (hd : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ X Y : ℕ → ℕ, Monotone X → Monotone Y →
      speed X 0 M + speed Y 0 M ≤ C → Flat K M C δ X Y := by
  let D := 4*(K:ℝ)*C
  have hD : 0 < D := by unfold D; positivity
  have hq : 0 < δ^2/(K:ℝ) := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (D*C / (δ^2/K))
  have hn' := (div_lt_iff₀ hq).mp hn
  refine ⟨K^n, by positivity, ?_⟩
  intro X Y hx hy hs
  have he : -D*C ≤ score D (speed X 0 (K^n)) (speed Y 0 (K^n)) := by
    unfold score
    linarith [mul_le_mul_of_nonneg_left hs hD.le, sq_nonneg (speed X 0 (K^n)),
      sq_nonneg (speed Y 0 (K^n))]
  exact find_block_aux hk hx hy hd hD le_rfl hc n 0 (by omega) (by linarith) he (by linarith)

end Htri.Scale

namespace Htri.Scale

variable {m W N K M : ℕ} {X Y : ℕ → ℕ} {F : ℕ → ℕ → ℝ} {η : ℝ}

/-- It suffices to control the tilt between consecutive points. -/
theorem all_tilts
    (h : ∀ i < N,
      ((Y (i+1) : ℝ) - Y i) - (X (i+1) - (X i : ℝ)) ≤
        η / 100 * ((X (i+1) : ℝ) + Y (i+1) - (X i + Y i : ℕ)))
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) :
    ((Y j : ℝ) - Y i) - (X j - (X i : ℝ)) ≤
      η / 100 * ((X j : ℝ) + Y j - (X i + Y i : ℕ)) := by
  induction j, hij using Nat.le_induction with
  | base => push_cast; linarith
  | succ j _ ih =>
    have h₁ := ih (by omega)
    have h₂ := h j hj
    push_cast at h₁ h₂ ⊢
    linarith

/-- Translate regularity of a block into geometric bounds on one of
the increments along its subsampled chain. -/
theorem block_step {i d C : ℕ} (hd : 0 < d) (hη : 0 < η) (he : η ≤ 1)
    (x y : ℝ) (hxy : y ≤ x) (hC : x+y ≤ 2*C)
    (hx : |speed X i d - x| ≤ η/200) (hy : |speed Y i d - y| ≤ η/200)
    (hg : X i + Y i + d ≤ X (i+d) + Y (i+d)) :
    X (i+d) + Y (i+d) ≤ X i + Y i + (2*C+2)*d ∧
    ((Y (i+d) : ℝ) - Y i) - (X (i+d) - (X i : ℝ)) ≤
      η / 100 * ((X (i+d) : ℝ) + Y (i+d) - (X i + Y i : ℕ)) := by
  have h₁ : speed X i d + speed Y i d ≤ 2*C + (2:ℝ) := by
    linarith [(abs_le.mp hx).2, (abs_le.mp hy).2]
  have h₂ : speed Y i d - speed X i d ≤ η/100 := by
    linarith [(abs_le.mp hx).1, (abs_le.mp hy).2]
  unfold speed at h₁ h₂
  rw [← add_div, div_le_iff₀ (by positivity : (0:ℝ) < d)] at h₁
  rw [← sub_div, div_le_iff₀ (by positivity : (0:ℝ) < d)] at h₂
  constructor
  · have hp : (X (i+d) : ℝ) + Y (i+d) ≤ X i + (Y i : ℝ) + (2*C + (2:ℝ))*d := by
      linarith
    exact_mod_cast hp
  · apply h₂.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (le_sub_iff_add_le').mpr (by push_cast; exact_mod_cast hg)

set_option maxHeartbeats 800000 in
theorem block_chain {i d C : ℕ} (hd : 0 < d) (hη : 0 < η) (he : η ≤ 1)
    (hx : Monotone X) (hy : Monotone Y)
    (hgood : ∀ i ≤ M, Good m F η (X i) (Y i))
    (hgap : ∀ i r : ℕ, i+r ≤ M → X i + Y i + r ≤ X (i+r) + Y (i+r))
    (hsize : i+K*d ≤ M)
    (hs : speed X i (K*d) + speed Y i (K*d) ≤ 2*C)
    (hflat : ∀ j < K, |speed X (i+j*d) d - speed X i (K*d)| ≤ η/200 ∧
      |speed Y (i+j*d) d - speed Y i (K*d)| ≤ η/200)
    (hxy : speed Y i (K*d) ≤ speed X i (K*d)) :
    Chain m F η ((2*C+2)*d) K (fun j => X (i+j*d)) (fun j => Y (i+j*d)) := by
  have h₁ : ∀ j ≤ K, i+j*d ≤ M :=
    fun j hj => (Nat.add_le_add_left (Nat.mul_le_mul_right d hj) _).trans hsize
  have hstep := fun j (hj : j < K) =>
    block_step (i := i+j*d) hd hη he _ _ hxy hs (hflat j hj).1 (hflat j hj).2
      (hgap (i+j*d) d (by simpa only [Nat.succ_mul, Nat.add_assoc] using h₁ (j+1) hj))
  refine ⟨Nat.succ_le_of_lt (by positivity), fun j hj => hgood _ (h₁ j hj),
    fun a b hab => hx (Nat.add_le_add_left (Nat.mul_le_mul_right d hab) i),
    fun a b hab => hy (Nat.add_le_add_left (Nat.mul_le_mul_right d hab) i),
    ?_, all_tilts ?_⟩
  · intro j hj
    simpa only [Nat.succ_mul, Nat.add_assoc] using (hstep j hj).1
  · intro j hj
    simpa only [Nat.succ_mul, Nat.add_assoc] using (hstep j hj).2

theorem Slow.flip (h : Slow m F) : Slow m (fun x y => F y x) := by
  intro i j a b hi hj hm
  simpa only [add_comm, add_left_comm, add_assoc] using h j i b a hj hi (by omega)

theorem Bound.flip (h : Bound m F) : Bound m (fun x y => F y x) := by
  intro i j t ht
  obtain ⟨s, h₁, h₂, h₃⟩ := h j i t (by omega)
  exact ⟨s, h₁, by omega, by linarith⟩

theorem Good.flip {i j : ℕ} (h : Good m F η i j) :
    Good m (fun x y => F y x) η j i := by
  refine ⟨by simpa only [add_comm] using h.1, ?_⟩
  intro a b ha hb hm
  simpa only [add_comm, add_left_comm, add_assoc] using h.2 b a hb ha (by omega)


set_option maxHeartbeats 600000 in
/-- A monotone chain of good scales cannot occupy a positive fraction
of the range of depths. Subdivide to find a flat block and transpose
the two coordinates if its larger increment is vertical. -/
theorem no_dense_chain (hη : 0 < η) (he : η ≤ 1) (C : ℕ) (hc : 0 < C) :
    ∃ M : ℕ, 0 < M ∧ ∀ {m : ℕ} {F : ℕ → ℕ → ℝ} {X Y : ℕ → ℕ},
      Slow m F → Bound m F → Monotone X → Monotone Y →
      (∀ i ≤ M, Good m F η (X i) (Y i)) →
      (∀ i r : ℕ, i+r ≤ M → X i + Y i + r ≤ X (i+r) + Y (i+r)) →
      speed X 0 M + speed Y 0 M ≤ C → False := by
  obtain ⟨L, hL, hbound⟩ := chainBound hη he
  let K := L * (2*C+2)
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨M, hm, hflat⟩ := find_block hk (Nat.cast_pos.mpr hc : (0:ℝ) < C)
    (show 0 < η/200 by positivity)
  refine ⟨M, hm, ?_⟩
  intro m F X Y hs hb hx hy hg hgap hsp
  obtain ⟨i, d, hd, hi, hsize, hstep⟩ := hflat X Y hx hy hsp
  have hsep := hgap i (K*d) hi
  have heq : L*((2*C+2)*d) = K*d := by dsimp [K]; ring
  rcases le_total (speed Y i (K*d)) (speed X i (K*d)) with h | h
  · have hchain := block_chain (C := C) hd hη he hx hy hg hgap hi hsize hstep h
    have hu := hbound hs hb hchain
    simp only [zero_mul, add_zero, heq] at hu
    omega
  · have hchain := block_chain (C := C) (K := K) (F := fun a b => F b a)
      hd hη he hy hx (fun j hj => (hg j hj).flip)
      (fun j r hj => by have := hgap j r hj; omega)
      hi (by linarith) (fun j hj => (hstep j hj).symm) h
    have hu := hbound hs.flip hb.flip hchain
    simp only [zero_mul, add_zero, heq] at hu
    omega

end Htri.Scale

namespace Htri.Scale

open Finset

variable {m M : ℕ} {F : ℕ → ℕ → ℝ} {η : ℝ}

noncomputable def height (F : ℕ → ℕ → ℝ) (η : ℝ) (i j : ℕ) : ℝ :=
  F i j - η * (i + (j:ℝ))

/-- A deepest point in the forward sublevel set is a good scale. -/
theorem deeper (F : ℕ → ℕ → ℝ) (η : ℝ) (i j : ℕ) (h : i+j ≤ m) :
    ∃ p : ℕ × ℕ, i ≤ p.1 ∧ j ≤ p.2 ∧ Good m F η p.1 p.2 ∧
      height F η p.1 p.2 ≤ height F η i j := by
  classical
  let R := range (m+1)
  let T := (R ×ˢ R).filter (fun p => i ≤ p.1 ∧ j ≤ p.2 ∧ p.1+p.2 ≤ m ∧
    height F η p.1 p.2 ≤ height F η i j)
  have hmem (a b : ℕ) (ha : i ≤ a) (hb : j ≤ b) (hd : a+b ≤ m)
      (ht : height F η a b ≤ height F η i j) : (a,b) ∈ T :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩,
      ha, hb, hd, ht⟩
  obtain ⟨⟨x,y⟩, hp, hmax⟩ := exists_max_image T (fun p => p.1+p.2)
    ⟨(i,j), hmem i j le_rfl le_rfl h le_rfl⟩
  obtain ⟨-, hix, hjy, hxy, hle⟩ := mem_filter.mp hp
  refine ⟨(x,y), hix, hjy, ⟨hxy, ?_⟩, hle⟩
  intro a b ha hb hsum
  suffices hm : height F η x y ≤ height F η a b by
    simp only [height] at hm
    push_cast
    linarith
  by_contra! hlt
  have htot : a+b ≤ x+y :=
    hmax _ (hmem a b (hix.trans ha) (hjy.trans hb) hsum (hlt.le.trans hle))
  change x ≤ a at ha
  change y ≤ b at hb
  rw [show a = x by omega, show b = y by omega] at hlt
  exact lt_irrefl _ hlt

theorem next_good (hη : 0 < η) (hs : Slow m F) (p : ℕ × ℕ) :
    ∃ q : ℕ × ℕ, p.1 < q.1 ∧ p.2 ≤ q.2 ∧
      (p.1+p.2 < m → Good m F η q.1 q.2 ∧
        height F η q.1 q.2 ≤ height F η p.1 p.2 + 20) := by
  by_cases ht : p.1+p.2 < m
  · obtain ⟨q, hx, hy, hg, hh⟩ := deeper (m := m) F η (p.1+1) p.2 (by omega)
    refine ⟨q, hx, hy, fun _ => ⟨hg, hh.trans ?_⟩⟩
    have h := hs p.1 p.2 (p.1+1) p.2 (by omega) le_rfl (by omega)
    unfold height
    push_cast at h ⊢
    linarith
  · exact ⟨(p.1+1,p.2), by simp, le_rfl, fun h => (ht h).elim⟩

/-- Iterate while the total height gain is less than the gain required
at the boundary. Thus all the selected scales stay in the triangle. -/
theorem path (hη : 0 < η) (hs : Slow m F)
    (hboundary : ∀ i j : ℕ, i+j = m →
      F 0 0 + 20 * M < height F η i j) :
    ∃ X Y : ℕ → ℕ, Monotone X ∧ Monotone Y ∧
      (∀ i ≤ M, Good m F η (X i) (Y i)) ∧
      (∀ i r : ℕ, i+r ≤ M → X i + Y i + r ≤ X (i+r) + Y (i+r)) := by
  obtain ⟨p, -, -, hp, hp'⟩ := deeper (m := m) F η 0 0 (by omega)
  choose f hf using next_good hη hs
  let P : ℕ → ℕ × ℕ := Nat.rec p (fun _ q => f q)
  let X := fun i => (P i).1
  let Y := fun i => (P i).2
  have hx : StrictMono X := strictMono_nat_of_lt_succ fun n => (hf (P n)).1
  have hy : Monotone Y := monotone_nat_of_le_succ fun n => (hf (P n)).2.1
  have hi : ∀ i ≤ M, Good m F η (X i) (Y i) ∧
      height F η (X i) (Y i) ≤ F 0 0 + 20*i := by
    intro i h
    induction i with
    | zero =>
      refine ⟨hp, hp'.trans ?_⟩
      simp [height]
    | succ i ih =>
      obtain ⟨hg, hh⟩ := ih (by omega)
      have hlt : X i + Y i < m := by
        apply lt_of_le_of_ne hg.1
        intro he
        have hb := hboundary _ _ he
        have hle : (i:ℝ) ≤ M := by exact_mod_cast (show i ≤ M by omega)
        linarith
      obtain ⟨hg', hh'⟩ := (hf (P i)).2.2 hlt
      refine ⟨hg', hh'.trans ?_⟩
      change height F η (X i) (Y i) + 20 ≤ _
      push_cast
      linarith
  refine ⟨X, Y, hx.monotone, hy, fun i h => (hi i h).1, ?_⟩
  intro i r _
  induction r with
  | zero => simp
  | succ r ih =>
    have h₁ : X (i+r) < X (i+(r+1)) := hx (show i+r < i+(r+1) by omega)
    have h₂ : Y (i+r) ≤ Y (i+(r+1)) := hy (show i+r ≤ i+(r+1) by omega)
    omega


/-- Finite scale selection. If the boundary is high and the initial
value is too low, moving to a good scale at most 20 units higher at
each step gives a chain whose density contradicts the block estimate. -/
theorem select (hη : 0 < η) (he : η ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ 100 ≤ η * m ∧
      ∀ F : ℕ → ℕ → ℝ, Slow m F → Bound m F →
        (∀ i j, i+j = m → -3 * (m:ℝ) - 2 ≤ F i j) →
        -(3 + 2*η) * m ≤ F 0 0 := by
  obtain ⟨C, hc⟩ := exists_nat_gt (100/η)
  have hc' : 0 < C := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 100/η) hc)
  have hC := (div_lt_iff₀ hη).mp hc
  obtain ⟨M, hM, hno⟩ := no_dense_chain hη he C hc'
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hlarge : 100 * M ≤ η * ((C*M : ℕ) : ℝ) := by
    push_cast
    linarith [mul_le_mul_of_nonneg_right hC.le (Nat.cast_nonneg (α := ℝ) M)]
  refine ⟨C*M, by positivity, by linarith, ?_⟩
  intro F hs hb hbd
  by_contra! hf
  have hlow : ∀ i j : ℕ, i+j = C*M →
      F 0 0 + 20 * M < height F η i j := by
    intro i j hij
    have h := hbd i j hij
    unfold height
    rw [← Nat.cast_add, hij]
    linarith
  obtain ⟨X, Y, hx, hy, hg, hgap⟩ := path hη hs hlow
  refine hno hs hb hx hy hg hgap ?_
  have htop := (hg M le_rfl).1
  have hcast : (X M:ℝ) + Y M ≤ C * (M : ℝ) := by exact_mod_cast htop
  simp only [speed, Nat.zero_add]
  rw [← add_div, div_le_iff₀ (by positivity : (0:ℝ) < M)]
  linarith [Nat.cast_nonneg (α := ℝ) (X 0), Nat.cast_nonneg (α := ℝ) (Y 0)]

end Htri.Scale

namespace Htri

open Filter Finset Classical

/-- The logarithmic profile of the regularized configuration. Up to
an additive constant this is twice the base B logarithm of a covering
number, minus three times the depth. -/
noncomputable def profile (E : ℕ → ℕ → ℕ) (i j : ℕ) : ℝ :=
  -2 * (E i j : ℝ) - 3 * (i + (j:ℝ))

variable {S : Finset Flag} {B : ℝ} {m : ℕ} {E : ℕ → ℕ → ℕ}

theorem scale_inv (hB : 0 < B) {i a : ℕ} (h : i ≤ a) :
    B ^ (a-i) * (B⁻¹) ^ a = (B⁻¹) ^ i := by
  rw [show (B⁻¹) ^ a = (B⁻¹) ^ (a-i) * (B⁻¹)^i by rw [← pow_add, Nat.sub_add_cancel h],
    ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hB.ne', one_pow, one_mul]

/-- A box at a coarser scale is a dilation of a finer box.
This gives the upper Lipschitz bound on the profile. -/
theorem slowProfile (hB : 10000 ≤ B) (hne : S.Nonempty) (hu : Uniform S B m E) :
    Scale.Slow m (profile E) := by
  obtain ⟨p, hp⟩ := hne
  intro i j a b hi hj hsum
  by_cases hsame : i+j = a+b
  · rw [show i = a by omega, show j = b by omega]
    push_cast
    linarith
  have hpos : 0 < B := by linarith
  have hone : 1 < B := by linarith
  have hu₁ := (hu i j (by omega)).1 p hp
  have hpow (k : ℕ) : 1 ≤ B^k := one_le_pow₀ hone.le
  have hle : B^(b-j) ≤ 2*B^(a+b-(i+j)) := by
    have h := pow_le_pow_right₀ hone.le (show b-j ≤ a+b-(i+j) by omega)
    linarith [hpow (b-j)]
  have hu₂ := (hu a b hsum).2 p _ _ _ (hpow (a-i)) (hpow (b-j)) hle
  rw [scale_inv hpos hi, scale_inv hpos hj, mul_assoc 2, scale_inv hpos
    (show i+j ≤ a+b by omega)] at hu₂
  have hbound : B ^ (E i j) ≤ B ^ (E a b + 7 + 2*(a+b-(i+j))) := by
    calc
      _ ≤ _ := hu₁.trans (mul_le_mul_of_nonneg_left hu₂ hpos.le)
      _ = 2 * B ^ (E a b + 6 + (a-i) + (b-j) + (a+b-(i+j))) := by
        simp only [pow_add]
        ring
      _ ≤ B * B ^ (E a b + 6 + (a-i) + (b-j) + (a+b-(i+j))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [← pow_succ', show E a b + 6 + (a-i) + (b-j) + (a+b-(i+j)) + 1 =
          E a b + 7 + 2*(a+b-(i+j)) by omega]
  have hdiff := (pow_le_pow_iff_right₀ hone).mp hbound
  have hd : 2 * E i j + 3*(i+j) ≤ 2 * E a b + 3*(a+b) + 20*(a+b-(i+j)) := by omega
  have hd' : 2 * (E i j : ℝ) + 3*((i+j:ℕ):ℝ) ≤
      2 * (E a b : ℝ) + 3*((a+b:ℕ):ℝ) + 20 * ((a+b-(i+j):ℕ):ℝ) := by exact_mod_cast hd
  rw [Nat.cast_sub (by omega)] at hd'
  unfold profile
  push_cast at hd' ⊢
  linarith

theorem profileBoundary (hB : 10000 ≤ B) (hne : S.Nonempty)
    (hu : Uniform S B m E) (hf : free S (32 * (B⁻¹)^m))
    (i j : ℕ) (h : i+j = m) : -3 * (m:ℝ) - 2 ≤ profile E i j := by
  obtain ⟨p, hp⟩ := hne
  have hm : mass S p ((B⁻¹)^i) ((B⁻¹)^j) (2*(B⁻¹)^(i+j)) ≤ 1 := by
    unfold mass
    have hsub : S.filter (patch p ((B⁻¹)^i) ((B⁻¹)^j) (2*(B⁻¹)^(i+j))) ⊆ {p} := by
      intro q hq
      obtain ⟨hq, -, -, hr⟩ := mem_filter.mp hq
      apply mem_singleton.mpr
      by_contra hneq
      rw [h] at hr
      linarith [hf q hq p hp hneq, show 0 < (B⁻¹)^m by positivity]
    have hn := card_le_card hsub
    rw [card_singleton] at hn
    exact_mod_cast hn
  have hx : B ^ E i j ≤ B ^ 1 := by
    simpa only [pow_one, mul_one] using ((hu i j h.le).1 p hp).trans
      (mul_le_mul_of_nonneg_left hm (show 0 ≤ B by linarith))
  have he : (E i j : ℝ) ≤ 1 := by
    exact_mod_cast (pow_le_pow_iff_right₀ (show 1 < B by linarith)).mp hx
  unfold profile
  rw [← Nat.cast_add, h]
  linarith

theorem profileBound (hl : HighLow) (hB : 10000 ≤ B) (hm : (m : ℝ) ≤ B)
    (hbig : (1024:ℝ)^m ≤ B) (hne : S.Nonempty)
    (hu : Uniform S B m E) (hf : free S (32 * (B⁻¹)^m)) :
    Scale.Bound m (profile E) := by
  intro i j t h
  obtain ⟨s, ht, hs, hineq⟩ := telescope hl hB hm hbig i j t h (localData hB hne hu hf i j t h)
  refine ⟨s, ht, hs, ?_⟩
  have hr : 2 * (E (i+t) j:ℝ) + 2 * E i (j+t) ≤
      2 * E (i+t) (j+t) + 3*(s:ℝ) + E (i+s) j + E i (j+s) + 500 := by
    exact_mod_cast hineq
  unfold profile
  push_cast
  linarith

end Htri

namespace Htri

open Filter Finset Classical

/-- At depth zero the origin box covers the whole configuration. -/
theorem total_mass {T : Finset Flag} {B : ℝ} {m : ℕ} {E : ℕ → ℕ → ℕ}
    (hbox : ∀ p ∈ T, inBox p) (h : Uniform T B m E) :
    (T.card : ℝ) ≤ B ^ E 0 0 * B^5 := by
  let O : Flag := ⟨0,0,0⟩
  have hcover : T ⊆ T.filter (patch O 1 1 1) := by
    intro p hp
    obtain ⟨hx, hy, hc⟩ := hbox p hp
    refine mem_filter.mpr ⟨hp, ?_⟩
    simpa only [patch, O, res, sub_zero, zero_mul] using And.intro hx (And.intro hc hy)
  have hupper := (h 0 0 (by omega)).2 O 1 1 1 le_rfl le_rfl le_rfl
  simp only [Nat.zero_add, pow_zero, mul_one] at hupper
  exact (Nat.cast_le.mpr (card_le_card hcover)).trans hupper

theorem packing : Packing := by
  intro ε hε
  let η := min (ε/2) 1
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have he : η ≤ 1 := min_le_right _ _
  have hε' : 2*η ≤ ε := by linarith [show η ≤ ε/2 from min_le_left _ _]
  obtain ⟨m, hm, hmargin, hsel⟩ := Scale.select hη he
  refine ⟨m, hm, ?_⟩
  filter_upwards [eventually_ge_atTop (10000 : ℝ), eventually_ge_atTop (m:ℝ),
    eventually_ge_atTop ((1024 : ℝ)^m), uniformSubset m] with B hB hbm hbig hu
  intro S hS hfree
  have hone : 1 ≤ B := by linarith
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨T, E, hTS, hT, hsize, hreg⟩ := hu S hS hfree h
  have hf : free T (32 * (B⁻¹)^m) :=
    fun p hp q hq => hfree p (hTS hp) q (hTS hq)
  have hprof := hsel (profile E) (slowProfile hB hT hreg)
    (profileBound highLow hB hbm hbig hT hreg hf) (profileBoundary hB hT hreg hf)
  simp only [profile, Nat.cast_zero, add_zero, mul_zero, sub_zero] at hprof
  have hexp : ((E 0 0 + 6 : ℕ) : ℝ) ≤ ((3 : ℝ)/2 + ε) * m := by
    push_cast
    linarith [mul_le_mul_of_nonneg_right hε' (Nat.cast_nonneg (α := ℝ) m)]
  calc
    _ ≤ B * (T.card:ℝ) := hsize
    _ ≤ B * (B ^ E 0 0 * B^5) :=
      mul_le_mul_of_nonneg_left (total_mass (fun p hp => hS p (hTS hp)) hreg) (by positivity)
    _ = B ^ (E 0 0 + 6) := by rw [pow_add]; ring
    _ = B ^ ((E 0 0 + 6 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hone hexp

end Htri

namespace Htri

open Filter Finset Classical
open OMA.S_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem
  (triArea unitSquare delta)

namespace Tri

abbrev Pt := Fin 2 → ℝ

theorem coord {p : Pt} (hp : p ∈ unitSquare) (i : Fin 2) :
    0 ≤ p i ∧ p i ≤ 1 := by
  fin_cases i
  · exact hp.1
  · exact hp.2

theorem mesh_dist {x y L : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hL : 0 < L)
    (h : ⌊x * L⌋₊ = ⌊y * L⌋₊) : |x - y| ≤ 1 / L := by
  have hx₁ := Nat.floor_le (mul_nonneg hx hL.le)
  have hy₁ := Nat.floor_le (mul_nonneg hy hL.le)
  have hx₂ := Nat.lt_floor_add_one (x * L)
  have hy₂ := Nat.lt_floor_add_one (y * L)
  rw [h] at hx₁ hx₂
  rw [le_div_iff₀ hL, ← abs_of_pos hL, ← abs_mul, abs_le]
  constructor <;> linarith

/-- Retain one anchor in each occupied cell. All other points get a short
base to their own anchor, which cannot itself be one of the other points. -/
theorem anchors {S : Finset Pt} {n : ℕ} (hn : 16 ≤ n) (hS : S.card = n)
    (hs : ∀ p ∈ S, p ∈ unitSquare) :
    ∃ (T : Finset Pt) (q : Pt → Pt), T ⊆ S ∧ n ≤ 2 * T.card ∧
      ∀ p ∈ T, q p ∈ S ∧ q p ∉ T ∧ ∀ i : Fin 2, |q p i - p i| ≤ 4 / Real.sqrt n := by
  let L := Real.sqrt n / 4
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have hL : 1 ≤ L := by
    dsimp [L]
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hpL : 0 < L := by linarith
  let box : Pt → ℕ × ℕ := fun p => (⌊p 0 * L⌋₊, ⌊p 1 * L⌋₊)
  let R := range (⌊L⌋₊ + 1)
  have sub : S.image box ⊆ R ×ˢ R := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
    have hmem (i : Fin 2) : ⌊p i * L⌋₊ ∈ R := by
      apply mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.floor_mono (mul_le_of_le_one_left hpL.le
        (coord (hs p hp) i).2))
    exact mem_product.mpr ⟨hmem 0, hmem 1⟩
  have hcard : 2 * (R ×ˢ R).card ≤ n := by
    rw [card_product, show R.card = ⌊L⌋₊ + 1 from card_range _]
    have hL' : (⌊L⌋₊ : ℝ) + 1 ≤ Real.sqrt n / 2 := by
      have hf := Nat.floor_le hpL.le
      dsimp [L] at hf hL
      linarith
    have hh := pow_le_pow_left₀ (by positivity) hL' 2
    have hreal : 2 * (((⌊L⌋₊ : ℝ) + 1) * (⌊L⌋₊ + 1)) ≤ n := by nlinarith
    exact_mod_cast hreal
  have witnesses : ∀ b ∈ S.image box, ∃ p ∈ S, box p = b :=
    fun _ hb => mem_image.mp hb
  choose! g hg using witnesses
  let A := (S.image box).image g
  have hA : 2 * A.card ≤ n :=
    (Nat.mul_le_mul_left 2 (card_image_le.trans (card_le_card sub))).trans hcard
  refine ⟨S \ A, fun p => g (box p), sdiff_subset, ?_, ?_⟩
  · have := le_card_sdiff A S
    omega
  · intro p hp
    have hs' := (mem_sdiff.mp hp).1
    have hb := mem_image_of_mem box hs'
    have hg' := hg (box p) hb
    refine ⟨hg'.1, fun h => (mem_sdiff.mp h).2 (mem_image_of_mem g hb), ?_⟩
    intro i
    have hi : ⌊g (box p) i * L⌋₊ = ⌊p i * L⌋₊ := by
      fin_cases i
      · exact congrArg Prod.fst hg'.2
      · exact congrArg Prod.snd hg'.2
    have hd := mesh_dist (coord (hs _ hg'.1) i).1 (coord (hs _ hs') i).1 hpL hi
    simpa only [L, div_div_eq_mul_div, one_mul] using hd

theorem axis (T : Finset Pt) (q : Pt → Pt) :
    ∃ (i j : Fin 2) (U : Finset Pt), i ≠ j ∧ U ⊆ T ∧ T.card ≤ 2 * U.card ∧
      ∀ p ∈ U, |q p j - p j| ≤ |q p i - p i| := by
  let P (p : Pt) := |q p 1 - p 1| ≤ |q p 0 - p 0|
  have hc := card_filter_add_card_filter_not (s := T) P
  by_cases h : T.card ≤ 2 * (T.filter P).card
  · exact ⟨0, 1, _, by decide, filter_subset P T, h, fun _ hp => (mem_filter.mp hp).2⟩
  · exact ⟨1, 0, _, by decide, filter_subset (fun p => ¬ P p) T, by omega,
      fun _ hp => le_of_not_ge (mem_filter.mp hp).2⟩

noncomputable def flag (i j : Fin 2) (q : Pt → Pt) (p : Pt) : Flag :=
  ⟨p i, p j, (q p j - p j) / (q p i - p i)⟩

theorem extAxes {i j : Fin 2} (hij : i ≠ j) {p r : Pt}
    (hi : p i = r i) (hj : p j = r j) : p = r := by
  funext k
  rcases (show k = i ∨ k = j by omega) with rfl | rfl
  · exact hi
  · exact hj

theorem areaEq {i j : Fin 2} (hij : i ≠ j) (q : Pt → Pt) (p r : Pt)
    (hi : q p i - p i ≠ 0) :
    triArea p (q p) r =
      |q p i - p i| * |res (flag i j q r) (flag i j q p)| / 2 := by
  have hdet : triArea p (q p) r =
      |(q p i - p i) * (r j - p j) - (q p j - p j) * (r i - p i)| / 2 := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · rfl
    · exact congrArg (fun x : ℝ => x / 2) (abs_sub_comm _ _)
    · exact (hij rfl).elim
  rw [hdet, ← abs_mul]
  simp only [res, flag]
  rw [mul_sub _ (r j - p j) _, ← mul_assoc, mul_div_cancel₀ _ hi]

/-- A large lower bound on all triangle areas forces many point-line
pairs with every off-diagonal displacement bounded away from zero. -/
theorem extract {n : ℕ} (hn : 16 ≤ n) (S : Finset Pt) (hS : S.card = n)
    (hs : ∀ p ∈ S, p ∈ unitSquare) (a δ : ℝ)
    (ha : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → q ≠ r → p ≠ r → a ≤ triArea p q r)
    (hδ : 4 / Real.sqrt n * δ / 2 < a) :
    ∃ X : Finset Flag, n ≤ 4 * X.card ∧ (∀ w ∈ X, inBox w) ∧ free X δ := by
  obtain ⟨T, q, ht, htcard, hq⟩ := anchors hn hS hs
  obtain ⟨i, j, U, hij, hu, hucard, huq⟩ := axis T q
  have hne (p : Pt) (hp : p ∈ U) : q p i - p i ≠ 0 := by
    intro h
    have h' := huq p hp
    rw [h, abs_zero, abs_nonpos_iff] at h'
    exact (hq p (hu hp)).2.1
      ((extAxes hij (sub_eq_zero.mp h) (sub_eq_zero.mp h')).symm ▸ hu hp)
  refine ⟨U.image (flag i j q), ?_, ?_, ?_⟩
  · have hinj : Function.Injective (flag i j q) :=
      fun _ _ h => extAxes hij (congrArg Flag.x h) (congrArg Flag.y h)
    rw [card_image_of_injOn hinj.injOn]
    omega
  · intro w hw
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
    have hp' := hs p (ht (hu hp))
    have hcoord (k : Fin 2) : |p k| ≤ 1 := by
      rw [abs_of_nonneg (coord hp' k).1]
      exact (coord hp' k).2
    refine ⟨hcoord i, hcoord j, ?_⟩
    simp only [flag, abs_div]
    exact (div_le_one₀ (abs_pos.mpr (hne p hp))).mpr (huq p hp)
  · intro u hu' w hw hne'
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hu'
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
    obtain ⟨hqS, hqt, hdist⟩ := hq p (hu hp)
    have hpr : p ≠ r := (ne_of_apply_ne _ hne').symm
    have hqne (z : Pt) (hz : z ∈ U) : q p ≠ z := fun he => hqt (he.symm ▸ hu hz)
    have h := ha p (ht (hu hp)) (q p) hqS r (ht (hu hr))
      (hqne p hp).symm (hqne r hr) hpr
    rw [areaEq hij q p r (hne p hp)] at h
    by_contra! hb
    have hb' := mul_le_mul (hdist i) hb (abs_nonneg _) (by positivity)
    linarith

theorem few (h : Packing) (η : ℝ) (hη : 0 < η) (hη' : η < 2 / 3) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Finset Flag, (∀ w ∈ X, inBox w) →
      free X (32 / (n : ℝ) ^ (2 / 3 - η)) → 4 * X.card < n := by
  obtain ⟨m, hm, hm'⟩ := h η hη
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  let u := (2 / 3 - η) * (3 / 2 + η)
  let v := (2 / 3 - η) / m
  have hu : 0 < 1 - u := by dsimp [u]; nlinarith [sq_nonneg η]
  have hv : 0 < v := div_pos (sub_pos.mpr hη') hm₀
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ : Tendsto (fun n : ℕ => (n : ℝ) ^ v) atTop atTop :=
    (tendsto_rpow_atTop hv).comp hnat
  have h₂ : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - u)) atTop atTop :=
    (tendsto_rpow_atTop hu).comp hnat
  filter_upwards [h₁.eventually hm', h₂.eventually (eventually_gt_atTop 4),
    eventually_gt_atTop (0 : ℕ)] with n pack hd hn
  intro X hbox hfree
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv' : v * m = 2 / 3 - η := div_mul_cancel₀ _ hm₀.ne'
  have hx : (X.card : ℝ) ≤ (n : ℝ) ^ u := by
    have hp := pack X hbox
    rw [inv_pow, ← Real.rpow_mul_natCast hn'.le, hv', ← div_eq_mul_inv,
      ← Real.rpow_mul hn'.le, show v * ((3 / 2 + η) * m) = u by
        rw [mul_left_comm, hv', mul_comm]] at hp
    exact hp hfree
  have hcalc : (4 : ℝ) * X.card < n := calc
    _ ≤ 4 * (n : ℝ) ^ u := by gcongr
    _ < (n : ℝ) ^ (1 - u) * (n : ℝ) ^ u :=
      mul_lt_mul_of_pos_right hd (Real.rpow_pos_of_pos hn' _)
    _ = n := by rw [← Real.rpow_add hn', sub_add_cancel, Real.rpow_one]
  exact_mod_cast hcalc

end Tri

theorem ofPacking (h : Packing) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, delta n ≤ C / (n : ℝ) ^ (7 / 6 - ε) := by
  intro ε hε
  let η := min ε (1 / 3)
  have hη : 0 < η := lt_min hε (by norm_num)
  have hη₁ : η ≤ ε := min_le_left _ _
  have hη₂ : η < 2 / 3 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨64, by norm_num, ?_⟩
  filter_upwards [Tri.few h η hη hη₂, eventually_ge_atTop (16 : ℕ)] with n hlim hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : (0 : ℝ) < n := by linarith
  rw [delta, if_pos (by omega : 3 ≤ n)]
  refine Real.sSup_le ?_ (by positivity)
  rintro a ⟨_, S, hS, hs, ha⟩
  calc
    a ≤ 4 / Real.sqrt n * (32 / (n : ℝ) ^ (2 / 3 - η)) / 2 := by
      by_contra! hg
      obtain ⟨X, hx, hbox, hfree⟩ := Tri.extract hn S hS hs a _ ha hg
      exact (hlim X hbox hfree).not_ge hx
    _ = 64 / (n : ℝ) ^ (7 / 6 - η) := by
      rw [Real.sqrt_eq_rpow, show 7 / 6 - η = 1 / 2 + (2 / 3 - η) by ring,
        Real.rpow_add hn₀]
      ring
    _ ≤ 64 / (n : ℝ) ^ (7 / 6 - ε) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hn' (by linarith))

end Htri

theorem OMA.solution : OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1.H2 := by
  exact Htri.ofPacking Htri.packing
