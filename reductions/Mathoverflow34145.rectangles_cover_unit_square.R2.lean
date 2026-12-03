import FormalConjectures.Mathoverflow.«34145»

/-!
# Parity-split half-open strips for the reciprocal rectangles

Place the first rectangle (`1 × 1/2`) across the lower half `[0, 1] × [0, 1/2]` of the unit
square, and place the second rectangle (`1/2 × 1/3`) upright across the middle of the upper half,
spanning `[2 * log 2 - 1, 2 * log 2 - 2/3] × [1/2, 1]`.

Partition the remaining rectangles (`n ≥ 2`) by parity rather than sparse dyadic blocks:
- odd denominators `n = 2 * j` (`j ≥ 1`, dimensions `1/(2j+1) × 1/(2j+2)`) have total area
  `log 2 - 1/2`, matching the left upper strip `[0, 2 * log 2 - 1) × (1/2, 1]`;
- even denominators `n = 2 * j + 1` (`j ≥ 1`, dimensions `1/(2j+2) × 1/(2j+3)`) have total area
  `5/6 - log 2`, matching the right upper strip `(2 * log 2 - 2/3, 1] × (1/2, 1]`.

Because the first two rectangles already cover the lower edge (`y = 1/2`) and both inner vertical
edges (`x = 2 * log 2 - 1` and `x = 2 * log 2 - 2/3`), each parity subproblem only needs to cover
a half-open strip, and every length scale retains density `1/2` with no dyadic scale gaps.
-/

-- Credit: @Lzum1Guce

namespace OMA.R_Mathoverflow34145_rectangles_cover_unit_square_R2

open Real Mathoverflow34145

private theorem log_two_bounds : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 5 / 6 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> linarith

/-- The left parity strip has strictly positive width `2 * log 2 - 1`. -/
theorem odd_strip_width_pos : (0 : ℝ) < 2 * Real.log 2 - 1 := by
  linarith [log_two_bounds.1]

/-- The right parity strip has strictly positive width `5 / 3 - 2 * log 2`. -/
theorem even_strip_width_pos : (0 : ℝ) < 5 / 3 - 2 * Real.log 2 := by
  linarith [log_two_bounds.2]

private theorem alternating_poly_identity (N : ℕ) {x : ℝ} (hx : (0 : ℝ) ≤ x) :
    (1 : ℝ) / (1 + x) - ∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * x ^ m =
      x ^ (2 * N) / (1 + x) := by
  have h1x : (1 : ℝ) + x ≠ 0 := by linarith
  have hgeom : (∑ m ∈ Finset.range (2 * N), (-x) ^ m) * (1 + x) = 1 - x ^ (2 * N) := by
    have heven : (-x) ^ (2 * N) = x ^ (2 * N) := by
      rw [pow_mul, neg_sq, ← pow_mul]
    simpa [sub_neg_eq_add, heven] using geom_sum_mul_neg (-x) (2 * N)
  have hsum : ∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * x ^ m =
      ∑ m ∈ Finset.range (2 * N), (-x) ^ m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_pow, neg_one_mul]
  rw [hsum]
  field_simp [h1x]
  linarith

private theorem alternating_sum_eq_odd_pairs (N : ℕ) :
    ∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m / (m + 1 : ℝ) =
      ∑ j ∈ Finset.range N, (1 / (2 * (j : ℝ) + 1)) * (1 / (2 * (j : ℝ) + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    have hpow_even : (-1 : ℝ) ^ (2 * N) = 1 := by
      rw [pow_mul, neg_one_sq, one_pow]
    have hpow_odd : (-1 : ℝ) ^ (2 * N + 1) = -1 := by
      rw [pow_succ, hpow_even, one_mul]
    rw [hpow_even, hpow_odd]
    have h1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (N : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp [h1, h2]
    ring

private theorem integral_inv_one_add :
    ∫ x in (0 : ℝ)..1, (1 : ℝ) / (1 + x) = Real.log 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.log (1 + t)) ((1 : ℝ) / (1 + x)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hpos : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have h := (hasDerivAt_id x).const_add (1 : ℝ)
    simpa [one_div] using h.log hpos
  have hint : IntervalIntegrable (fun x : ℝ => (1 : ℝ) / (1 + x)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      fun x hx => by linarith [hx.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

private theorem integral_alternating_poly (N : ℕ) :
    ∫ x in (0 : ℝ)..1, ∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * x ^ m =
      ∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m / (m + 1 : ℝ) := by
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [div_eq_mul_inv]
  · intro m _
    exact (continuous_const.mul (continuous_pow m)).intervalIntegrable 0 1

private theorem odd_pairs_partial_error (N : ℕ) :
    0 ≤ Real.log 2 - ∑ j ∈ Finset.range N, (1 / (2 * (j : ℝ) + 1)) * (1 / (2 * (j : ℝ) + 2)) ∧
    Real.log 2 - ∑ j ∈ Finset.range N, (1 / (2 * (j : ℝ) + 1)) * (1 / (2 * (j : ℝ) + 2)) ≤
      1 / (2 * (N : ℝ) + 1) := by
  have hint1 : IntervalIntegrable (fun x : ℝ => (1 : ℝ) / (1 + x)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      fun x hx => by linarith [hx.1]
  have hint2 : IntervalIntegrable
      (fun x : ℝ => ∑ m ∈ Finset.range (2 * N), (-1 : ℝ) ^ m * x ^ m)
      MeasureTheory.volume 0 1 := by
    exact (continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_pow m))
      |>.intervalIntegrable 0 1
  have hint_rem : IntervalIntegrable (fun x : ℝ => x ^ (2 * N) / (1 + x))
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (continuous_pow (2 * N)).continuousOn.div (continuousOn_const.add continuousOn_id)
      fun x hx => by linarith [hx.1]
  have hdiff : Real.log 2 -
      ∑ j ∈ Finset.range N, (1 / (2 * (j : ℝ) + 1)) * (1 / (2 * (j : ℝ) + 2)) =
      ∫ x in (0 : ℝ)..1, x ^ (2 * N) / (1 + x) := by
    rw [← alternating_sum_eq_odd_pairs, ← integral_inv_one_add, ← integral_alternating_poly,
      ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact alternating_poly_identity N hx.1
  rw [hdiff]
  constructor
  · exact intervalIntegral.integral_nonneg (by norm_num) fun x hx => by
      have hpos : (0 : ℝ) ≤ 1 + x := by linarith [hx.1]
      exact div_nonneg (pow_nonneg hx.1 _) hpos
  · have hle : ∫ x in (0 : ℝ)..1, x ^ (2 * N) / (1 + x) ≤
        ∫ x in (0 : ℝ)..1, x ^ (2 * N) := by
      refine intervalIntegral.integral_mono_on (by norm_num) hint_rem
        ((continuous_pow (2 * N)).intervalIntegrable 0 1) fun x hx => ?_
      exact div_le_self (pow_nonneg hx.1 _) (by linarith [hx.1])
    have hpow : ∫ x in (0 : ℝ)..1, x ^ (2 * N) = 1 / (2 * (N : ℝ) + 1) := by
      rw [integral_pow]
      simp [Nat.cast_mul, Nat.cast_ofNat]
    linarith

private theorem odd_pairs_hasSum_from_zero :
    HasSum (fun j : ℕ => (1 / (2 * (j : ℝ) + 1)) * (1 / (2 * (j : ℝ) + 2))) (Real.log 2) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun j => by positivity) _).2 ?_
  have ht : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (2 * (N : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hmul : Filter.Tendsto (fun N : ℕ => 2 * N) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun N : ℕ => show N ≤ 2 * N by omega) Filter.tendsto_id
    convert h.comp hmul using 1
    ext N
    simp [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
  have hlow : Filter.Tendsto (fun N : ℕ => Real.log 2 - (1 : ℝ) / (2 * (N : ℝ) + 1))
      Filter.atTop (nhds (Real.log 2)) := by
    have h := ht.const_sub (Real.log 2)
    rwa [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro N
    linarith [(odd_pairs_partial_error N).2]
  · intro N
    linarith [(odd_pairs_partial_error N).1]

/-- The odd-denominator rectangles `n = 2 * j` (`j ≥ 1`) have total area `log 2 - 1/2`. -/
theorem odd_strip_area_hasSum :
    HasSum (fun j : ℕ => (1 / (2 * ((j + 1 : ℕ) : ℝ) + 1)) * (1 / (2 * ((j + 1 : ℕ) : ℝ) + 2)))
      (Real.log 2 - 1 / 2) := by
  have h := (hasSum_nat_add_iff' 1).2 odd_pairs_hasSum_from_zero
  simpa [Finset.sum_range_one] using h

/-- The even-denominator rectangles `n = 2 * j + 1` (`j ≥ 1`) have total area `5/6 - log 2`. -/
theorem even_strip_area_hasSum :
    HasSum (fun j : ℕ => (1 / (2 * ((j + 1 : ℕ) : ℝ) + 2)) * (1 / (2 * ((j + 1 : ℕ) : ℝ) + 3)))
      (5 / 6 - Real.log 2) := by
  have hpair : ∀ N : ℕ,
      ∑ j ∈ Finset.range N,
        ((1 / (2 * ((j + 1 : ℕ) : ℝ) + 1)) * (1 / (2 * ((j + 1 : ℕ) : ℝ) + 2)) +
         (1 / (2 * ((j + 1 : ℕ) : ℝ) + 2)) * (1 / (2 * ((j + 1 : ℕ) : ℝ) + 3))) =
        1 / 3 - 1 / (2 * (N : ℝ) + 3) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (2 * (N : ℝ) + 3) ≠ 0 := by positivity
      have h2 : (2 * (N : ℝ) + 4) ≠ 0 := by positivity
      have h3 : (2 * (N : ℝ) + 5) ≠ 0 := by positivity
      field_simp [h1, h2, h3]
      ring
  have htot : HasSum (fun j : ℕ =>
      (1 / (2 * ((j + 1 : ℕ) : ℝ) + 1)) * (1 / (2 * ((j + 1 : ℕ) : ℝ) + 2)) +
      (1 / (2 * ((j + 1 : ℕ) : ℝ) + 2)) * (1 / (2 * ((j + 1 : ℕ) : ℝ) + 3))) (1 / 3) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun j => by positivity) _).2 ?_
    simp_rw [hpair]
    have ht : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (2 * (N : ℝ) + 3)) Filter.atTop (nhds 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hmul : Filter.Tendsto (fun N : ℕ => 2 * N + 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun N : ℕ => show N ≤ 2 * N + 2 by omega) Filter.tendsto_id
      convert h.comp hmul using 1
      ext N
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hsub_t := ht.const_sub (1 / 3 : ℝ)
    rwa [sub_zero] at hsub_t
  have hval : (1 / 3 : ℝ) - (Real.log 2 - 1 / 2) = 5 / 6 - Real.log 2 := by ring
  have hfn : (fun j : ℕ =>
      (1 / (2 * ((j + 1 : ℕ) : ℝ) + 2)) * (1 / (2 * ((j + 1 : ℕ) : ℝ) + 3))) =
      fun j : ℕ =>
        ((1 / (2 * ((j + 1 : ℕ) : ℝ) + 1)) * (1 / (2 * ((j + 1 : ℕ) : ℝ) + 2)) +
         (1 / (2 * ((j + 1 : ℕ) : ℝ) + 2)) * (1 / (2 * ((j + 1 : ℕ) : ℝ) + 3))) -
        (1 / (2 * ((j + 1 : ℕ) : ℝ) + 1)) * (1 / (2 * ((j + 1 : ℕ) : ℝ) + 2)) := by
    ext j
    ring
  rw [hfn, ← hval]
  exact htot.sub odd_strip_area_hasSum

theorem mem_lower_half {x y : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1 / 2) :
    (x, y) ∈ (Rectangle.mk 1 (1 / 2) (0, 0) 0).toSet := by
  refine ⟨(x, y), ⟨(x, 2 * y), ⟨hx₀, hx₁, by linarith, by linarith⟩, ?_⟩, ?_⟩
  · unfold scale
    ext <;> dsimp <;> ring
  · simp [rigidMotion]

theorem mem_middle_upright {x y : ℝ}
    (hx₀ : 2 * Real.log 2 - 1 ≤ x) (hx₁ : x ≤ 2 * Real.log 2 - 2 / 3)
    (hy₀ : 1 / 2 ≤ y) (hy₁ : y ≤ 1) :
    (x, y) ∈ (Rectangle.mk (1 / 2) (1 / 3) (2 * Real.log 2 - 2 / 3, 1 / 2) (π / 2 : ℝ)).toSet := by
  refine ⟨(y - 1 / 2, 2 * Real.log 2 - 2 / 3 - x),
    ⟨(2 * (y - 1 / 2), 3 * (2 * Real.log 2 - 2 / 3 - x)),
      ⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩, ?_⟩
  · unfold scale
    ext <;> dsimp <;> ring
  · simp [rigidMotion]

/-- The upright middle placement of the second rectangle stays inside the unit square. -/
theorem middle_upright_subset_unitSquare :
    (Rectangle.mk (1 / 2) (1 / 3) (2 * Real.log 2 - 2 / 3, 1 / 2) (π / 2 : ℝ)).toSet ⊆
      unitSquare := by
  rintro ⟨x, y⟩ ⟨_, ⟨⟨u, v⟩, ⟨hu0, hu1, hv0, hv1⟩, rfl⟩, hEq⟩
  have hx : x = 2 * Real.log 2 - 2 / 3 - 1 / 3 * v := by
    have h1 := congrArg Prod.fst hEq
    simp only [rigidMotion, scale, Real.Angle.cos_coe, Real.Angle.sin_coe,
      Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, add_zero] at h1
    linarith
  have hy : y = 1 / 2 + 1 / 2 * u := by
    have h2 := congrArg Prod.snd hEq
    simp only [rigidMotion, scale, Real.Angle.cos_coe, Real.Angle.sin_coe,
      Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, add_zero] at h2
    linarith
  have hlog := log_two_bounds
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem translate_mem {r : Rectangle} {p : ℝ × ℝ} (hp : p ∈ r.toSet) (a b : ℝ) :
    (a + p.1, b + p.2) ∈
      ({r with start := (a + r.start.1, b + r.start.2)} : Rectangle).toSet := by
  rcases hp with ⟨q, hq, rfl⟩
  refine ⟨q, hq, ?_⟩
  unfold rigidMotion
  ext <;> dsimp <;> ring

/-- Cover the half-open strip `[0, 2 * log 2 - 1) × (0, 1/2]` using the odd-denominator
reciprocal rectangles `n = 2 * j` (`j ≥ 1`, dimensions `1/(2j+1) × 1/(2j+2)`). -/
def H1 : Prop :=
  ∃ c : Configuration, ∀ x y : ℝ, 0 ≤ x → x < 2 * Real.log 2 - 1 →
    0 < y → y ≤ 1 / 2 → ∃ j : ℕ, 1 ≤ j ∧ (x, y) ∈ (c.rect (2 * j)).toSet

/-- Cover the half-open strip `(0, 5/3 - 2 * log 2] × (0, 1/2]` using the even-denominator
reciprocal rectangles `n = 2 * j + 1` (`j ≥ 1`, dimensions `1/(2j+2) × 1/(2j+3)`). -/
def H2 : Prop :=
  ∃ c : Configuration, ∀ x y : ℝ, 0 < x → x ≤ 5 / 3 - 2 * Real.log 2 →
    0 < y → y ≤ 1 / 2 → ∃ j : ℕ, 1 ≤ j ∧ (x, y) ∈ (c.rect (2 * j + 1)).toSet

theorem main : H1 → H2 → type_of% @Mathoverflow34145.rectangles_cover_unit_square := by
  intro h1 h2
  obtain ⟨left, hleft⟩ := h1
  obtain ⟨right, hright⟩ := h2
  let place (n : ℕ) : Rectangle :=
    if n = 0 then ⟨1, 1 / 2, (0, 0), 0⟩
    else if n = 1 then ⟨1 / 2, 1 / 3, (2 * Real.log 2 - 2 / 3, 1 / 2), (Real.pi / 2 : ℝ)⟩
    else if n % 2 = 0 then
      {left.rect n with start := (0 + (left.rect n).start.1, 1 / 2 + (left.rect n).start.2)}
    else
      {right.rect n with
        start := ((2 * Real.log 2 - 2 / 3) + (right.rect n).start.1,
          1 / 2 + (right.rect n).start.2)}
  let c : Configuration := {
    rect := place
    rect_width := by
      intro n
      by_cases hn0 : n = 0
      · subst n
        norm_num [place]
      by_cases hn1 : n = 1
      · subst n
        norm_num [place]
      simp only [place, if_neg hn0, if_neg hn1]
      split
      · exact left.rect_width n
      · exact right.rect_width n
    rect_height := by
      intro n
      by_cases hn0 : n = 0
      · subst n
        norm_num [place]
      by_cases hn1 : n = 1
      · subst n
        norm_num [place]
      simp only [place, if_neg hn0, if_neg hn1]
      split
      · exact left.rect_height n
      · exact right.rect_height n }
  refine ⟨c, ?_⟩
  rintro ⟨x, y⟩ ⟨hx0, hx1, hy0, hy1⟩
  by_cases hbot : y ≤ 1 / 2
  · exact ⟨0, by simpa [c, place] using mem_lower_half hx0 hx1 hy0 hbot⟩
  by_cases hleftx : x < 2 * Real.log 2 - 1
  · obtain ⟨j, hj, hm⟩ := hleft x (y - 1 / 2) hx0 hleftx (by linarith) (by linarith)
    refine ⟨2 * j, ?_⟩
    have h0 : 2 * j ≠ 0 := by omega
    have h1' : 2 * j ≠ 1 := by omega
    have hmod : (2 * j) % 2 = 0 := by omega
    have htr := translate_mem hm 0 (1 / 2)
    have hp : (0 + x, 1 / 2 + (y - 1 / 2)) = (x, y) := by ext <;> ring
    rw [hp] at htr
    simpa [c, place, h0, h1', hmod] using htr
  by_cases hmidx : x ≤ 2 * Real.log 2 - 2 / 3
  · exact ⟨1, by
      simpa [c, place] using mem_middle_upright (by linarith) hmidx (by linarith) hy1⟩
  · obtain ⟨j, hj, hm⟩ := hright (x - (2 * Real.log 2 - 2 / 3)) (y - 1 / 2)
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨2 * j + 1, ?_⟩
    have h0 : 2 * j + 1 ≠ 0 := by omega
    have h1' : 2 * j + 1 ≠ 1 := by omega
    have hj0 : j ≠ 0 := by omega
    have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
    have htr := translate_mem hm (2 * Real.log 2 - 2 / 3) (1 / 2)
    have hp : ((2 * Real.log 2 - 2 / 3) + (x - (2 * Real.log 2 - 2 / 3)),
        1 / 2 + (y - 1 / 2)) = (x, y) := by ext <;> ring
    rw [hp] at htr
    simpa [c, place, h0, h1', hj0, hmod] using htr

end OMA.R_Mathoverflow34145_rectangles_cover_unit_square_R2
