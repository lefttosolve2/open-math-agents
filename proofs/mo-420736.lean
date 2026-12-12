import OMAStatements.S_mo_420736

namespace OMA.P_mo_420736

open OMA.S_mo_420736

/-! ### Elementary `Rat` positivity and order helpers -/

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  cases @Rat.le_total 0 x with
  | inl hx => exact Rat.mul_nonneg hx hx
  | inr hx =>
    have hnx : 0 ≤ -x := by grind
    have hmul : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := by grind
    rwa [heq] at hmul

private theorem rat_add_pos_nonneg {a b : Rat} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  grind

private theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

private theorem rat_div_nonpos {a b : Rat} (ha : a ≤ 0) (hb : 0 < b) : a / b ≤ 0 := by
  have hna : 0 ≤ -a := by grind
  have hpos : 0 ≤ (-a) / b := rat_div_nonneg hna hb
  have heq : (-a) / b = -(a / b) := by grind
  rw [heq] at hpos
  grind

private theorem rat_ne_zero_of_pos {a : Rat} (ha : 0 < a) : a ≠ 0 := by
  grind

private theorem rat_div_eq_div_of_mul_eq {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d = c * b) : a / b = c / d := by
  have h1 : (a / b) * (b * d) = a * d := by grind
  have h2 : (c / d) * (b * d) = c * b := by grind
  have hbd : b * d ≠ 0 := by grind
  grind

/-! ### Part 1: Warped-product obstruction -/

private theorem warped_obstruction :
    ∀ f f' f'' : Rat, 0 < f →
      (warpedKRad f f'' ≤ 0 ↔ 0 ≤ f'') ∧
      (1 ≤ f' → warpedKTan f f' ≤ 0) := by
  intro f f' f'' hf
  constructor
  · constructor
    · intro hkr
      unfold warpedKRad at hkr
      have hdiv : 0 ≤ f'' / f := by grind
      have hmul : 0 ≤ (f'' / f) * f := Rat.mul_nonneg hdiv (Rat.le_of_lt hf)
      have hfne : f ≠ 0 := rat_ne_zero_of_pos hf
      have heq : (f'' / f) * f = f'' := by grind
      rwa [heq] at hmul
    · intro hf''
      unfold warpedKRad
      have hdiv : 0 ≤ f'' / f := rat_div_nonneg hf'' hf
      grind
  · intro hf'
    unfold warpedKTan
    have hf'0 : 0 ≤ f' := by grind
    have h1 : 1 * f' ≤ f' * f' := Rat.mul_le_mul_of_nonneg_right hf' hf'0
    have hnum : 1 - f' * f' ≤ 0 := by grind
    have hden : 0 < f * f := Rat.mul_pos hf hf
    exact rat_div_nonpos hnum hden

/-! ### Part 2: Smooth complete Cartesian realization on `ℝ³` -/

private theorem one_add_sq_pos (r : Rat) : 0 < 1 + r * r :=
  rat_add_pos_nonneg (by grind : (0 : Rat) < 1) (rat_sq_nonneg r)

private theorem phiFn_nonneg (r : Rat) : 0 ≤ phiFn (r * r) := by
  unfold phiFn
  have hnum : 0 ≤ 2 + r * r := Rat.add_nonneg (by grind : (0 : Rat) ≤ 2) (rat_sq_nonneg r)
  exact rat_div_nonneg hnum (one_add_sq_pos r)

private theorem cartesian_realization :
    ∀ r s : Rat,
      metricB r s * metricB r s - (r * s) * (r * s) = cartesianPerturb r s ∧
      0 ≤ cartesianPerturb r s := by
  intro r s
  constructor
  · unfold metricB cartesianPerturb psiFn phiFn
    grind
  · unfold cartesianPerturb
    have hphi : 0 ≤ phiFn (r * r) := phiFn_nonneg r
    have hrho2 : 0 ≤ r * r * s * s := by
      have hr2 : 0 ≤ r * r := rat_sq_nonneg r
      have hs2 : 0 ≤ s * s := rat_sq_nonneg s
      have heq : r * r * s * s = (r * r) * (s * s) := by grind
      rw [heq]
      exact Rat.mul_nonneg hr2 hs2
    have h1 : 0 ≤ 2 * phiFn (r * r) := Rat.mul_nonneg (by grind : (0 : Rat) ≤ 2) hphi
    have h2 : 0 ≤ (r * r * s * s) * (phiFn (r * r) * phiFn (r * r)) :=
      Rat.mul_nonneg hrho2 (Rat.mul_nonneg hphi hphi)
    have h3 : 0 ≤ (r * r * s * s) * (r * r * s * s) := Rat.mul_nonneg hrho2 hrho2
    exact Rat.mul_nonneg (Rat.add_nonneg h1 h2) h3

/-! ### Part 3: Global nonpositive radial curvature -/

private theorem metricB_pos {r s : Rat} (hr : 0 < r) (hs : 0 < s) : 0 < metricB r s := by
  unfold metricB psiFn
  have hrs : 0 < r * s := Rat.mul_pos hr hs
  have hr3 : 0 ≤ r * r * r := Rat.mul_nonneg (rat_sq_nonneg r) (Rat.le_of_lt hr)
  have hs3 : 0 ≤ s * s * s := Rat.mul_nonneg (rat_sq_nonneg s) (Rat.le_of_lt hs)
  have hterm : 0 ≤ r * r * r * phiFn (r * r) * (s * s * s) :=
    Rat.mul_nonneg (Rat.mul_nonneg hr3 (phiFn_nonneg r)) hs3
  exact rat_add_pos_nonneg hrs hterm

private theorem metricB_rr_nonneg {r s : Rat} (hr : 0 < r) (hs : 0 < s) :
    0 ≤ metricB_rr r s := by
  unfold metricB_rr psiDeriv2
  have hr2 : 0 ≤ r * r := rat_sq_nonneg r
  have hr4 : 0 ≤ r * r * r * r := by
    have heq : r * r * r * r = (r * r) * (r * r) := by grind
    rw [heq]
    exact Rat.mul_nonneg hr2 hr2
  have hr6 : 0 ≤ r * r * r * r * r * r := by
    have heq : r * r * r * r * r * r = (r * r * r * r) * (r * r) := by grind
    rw [heq]
    exact Rat.mul_nonneg hr4 hr2
  have hpoly : 0 ≤ 3 * r * r * r * r * r * r + 9 * r * r * r * r + 8 * r * r + 6 := by
    have t1 : 0 ≤ 3 * r * r * r * r * r * r := by
      have heq : 3 * r * r * r * r * r * r = 3 * (r * r * r * r * r * r) := by grind
      rw [heq]
      exact Rat.mul_nonneg (by grind : (0 : Rat) ≤ 3) hr6
    have t2 : 0 ≤ 9 * r * r * r * r := by
      have heq : 9 * r * r * r * r = 9 * (r * r * r * r) := by grind
      rw [heq]
      exact Rat.mul_nonneg (by grind : (0 : Rat) ≤ 9) hr4
    have t3 : 0 ≤ 8 * r * r := by
      have heq : 8 * r * r = 8 * (r * r) := by grind
      rw [heq]
      exact Rat.mul_nonneg (by grind : (0 : Rat) ≤ 8) hr2
    exact Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg t1 t2) t3) (by grind : (0 : Rat) ≤ 6)
  have hnum : 0 ≤ 2 * r * (3 * r * r * r * r * r * r + 9 * r * r * r * r + 8 * r * r + 6) :=
    Rat.mul_nonneg (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 2) (Rat.le_of_lt hr)) hpoly
  have hden1 : 0 < r * r + 1 := by
    have h := one_add_sq_pos r
    grind
  have hden : 0 < (r * r + 1) * (r * r + 1) * (r * r + 1) :=
    Rat.mul_pos (Rat.mul_pos hden1 hden1) hden1
  have hs3 : 0 ≤ s * s * s := Rat.mul_nonneg (rat_sq_nonneg s) (Rat.le_of_lt hs)
  exact Rat.mul_nonneg (rat_div_nonneg hnum hden) hs3

private theorem global_nonpositive_radial :
    ∀ r s u v : Rat, 0 < r → 0 < s →
      0 < u * u * (metricA r * metricA r) + v * v * (metricB r s * metricB r s) →
      0 < metricB r s ∧ 0 ≤ metricB_rr r s ∧ radialK r s u v ≤ 0 := by
  intro r s u v hr hs hden
  have hB : 0 < metricB r s := metricB_pos hr hs
  have hBrr : 0 ≤ metricB_rr r s := metricB_rr_nonneg hr hs
  refine ⟨hB, hBrr, ?_⟩
  unfold radialK
  have hprod : 0 ≤ v * v * metricB r s * metricB_rr r s :=
    Rat.mul_nonneg (Rat.mul_nonneg (rat_sq_nonneg v) (Rat.le_of_lt hB)) hBrr
  have hnum : -(v * v * metricB r s * metricB_rr r s) ≤ 0 := by grind
  exact rat_div_nonpos hnum hden

/-! ### Part 4: Strictly positive tangential curvature on the equator -/

private theorem equator_cross_mul (r : Rat) (h1 : r * r + 1 ≠ 0) :
    (2 * r * r * r * r * r * r) / ((r * r + 1) * (r * r + 1)) *
      ((r * r + 1) * (r * r * r * r + 3 * r * r + 1)) =
    2 * r * r * (r * r * r * (r * (r * r * r * r + 3 * r * r + 1) / (r * r + 1))) := by
  have h12 : (r * r + 1) * (r * r + 1) ≠ 0 := by grind
  grind

private theorem equator_positive_tangential :
    (∀ r : Rat, 0 < r →
      tangentialK r 1 0 =
        (2 * r * r) / ((r * r + 1) * (r * r * r * r + 3 * r * r + 1)) ∧
      0 < tangentialK r 1 0) ∧
    tangentialK 1 1 0 = 1 / 5 := by
  constructor
  · intro r hr
    have hr2 : 0 ≤ r * r := rat_sq_nonneg r
    have hr4 : 0 ≤ r * r * r * r := by
      have heq : r * r * r * r = (r * r) * (r * r) := by grind
      rw [heq]
      exact Rat.mul_nonneg hr2 hr2
    have hden1 : 0 < r * r + 1 := by
      have h := one_add_sq_pos r
      grind
    have hden2 : 0 < r * r * r * r + 3 * r * r + 1 := by
      have t1 : 0 ≤ 3 * r * r := by
        have heq : 3 * r * r = 3 * (r * r) := by grind
        rw [heq]
        exact Rat.mul_nonneg (by grind : (0 : Rat) ≤ 3) hr2
      have hnonneg : 0 ≤ r * r * r * r + 3 * r * r := Rat.add_nonneg hr4 t1
      have hpos : 0 < 1 + (r * r * r * r + 3 * r * r) :=
        rat_add_pos_nonneg (by grind : (0 : Rat) < 1) hnonneg
      grind
    have h1_ne : r * r + 1 ≠ 0 := rat_ne_zero_of_pos hden1
    have hB_eq : metricB r 1 = (r * (r * r * r * r + 3 * r * r + 1)) / (r * r + 1) := by
      unfold metricB psiFn phiFn
      grind
    have hnum_eq :
        -(metricA r * metricB_tt r 1 0) - (metricA r * metricA r) * metricB_r r 1 =
          (2 * r * r * r * r * r * r) / ((r * r + 1) * (r * r + 1)) := by
      unfold metricA metricB_tt metricB_r psiFn psiDeriv phiFn
      grind
    have hB1 : 0 < metricB r 1 := metricB_pos hr (by grind : (0 : Rat) < 1)
    have hden_ne1 : metricA r * metricA r * metricA r * metricB r 1 ≠ 0 := by
      unfold metricA
      exact rat_ne_zero_of_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hr hr) hr) hB1)
    have hden_ne2 : (r * r + 1) * (r * r * r * r + 3 * r * r + 1) ≠ 0 :=
      rat_ne_zero_of_pos (Rat.mul_pos hden1 hden2)
    have heq :
        tangentialK r 1 0 =
          (2 * r * r) / ((r * r + 1) * (r * r * r * r + 3 * r * r + 1)) := by
      unfold tangentialK
      apply rat_div_eq_div_of_mul_eq hden_ne1 hden_ne2
      rw [hnum_eq, hB_eq]
      unfold metricA
      exact equator_cross_mul r h1_ne
    refine ⟨heq, ?_⟩
    rw [heq]
    have hnum : 0 < 2 * r * r := by
      have hrr : 0 < r * r := Rat.mul_pos hr hr
      have h2r : 0 < 2 * (r * r) := Rat.mul_pos (by grind : (0 : Rat) < 2) hrr
      grind
    exact rat_div_pos hnum (Rat.mul_pos hden1 hden2)
  · unfold tangentialK metricA metricB metricB_tt metricB_r psiFn psiDeriv phiFn
    grind

end OMA.P_mo_420736

open OMA.S_mo_420736 OMA.P_mo_420736 in
theorem OMA.solution : type_of% @OMA.S_mo_420736.main :=
  ⟨warped_obstruction,
   cartesian_realization,
   global_nonpositive_radial,
   equator_positive_tangential⟩
