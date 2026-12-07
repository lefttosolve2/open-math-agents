import OMAStatements.S_mo_511701

open OMA.S_mo_511701

namespace OMA.P_mo_511701

/-! ### Part 1: Comparison angle values -/

private def smallBound (κ a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ (0 < κ → Real.sqrt κ * (a + b) < Real.pi)

private lemma compAngle_abs_sub {κ a b : ℝ} (h : smallBound κ a b) :
    compAngle κ a b |a - b| = 0 := by
  rcases h with ⟨ha, hb, hκ⟩
  dsimp only [compAngle]
  split_ifs with h0 hpos
  · have hnum : a ^ 2 + b ^ 2 - |a - b| ^ 2 = 2 * a * b := by
      rw [sq_abs]; ring
    rw [hnum, div_self (by positivity), Real.arccos_one]
  · have hpi := hκ hpos
    have hsq : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hpos
    set u := Real.sqrt κ * a
    set v := Real.sqrt κ * b
    have hu0 : 0 < u := mul_pos hsq ha
    have hv0 : 0 < v := mul_pos hsq hb
    have huv : u + v < Real.pi := by
      have : u + v = Real.sqrt κ * (a + b) := by ring
      linarith
    have huπ : u < Real.pi := by linarith
    have hvπ : v < Real.pi := by linarith
    have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 huπ
    have hsv : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0 hvπ
    have habs : Real.sqrt κ * |a - b| = |u - v| := by
      rw [← abs_of_pos hsq, ← abs_mul, mul_sub]
    rw [habs, Real.cos_abs, Real.cos_sub]
    have hnum : Real.cos u * Real.cos v + Real.sin u * Real.sin v - Real.cos u * Real.cos v =
        Real.sin u * Real.sin v := by ring
    rw [hnum, div_self (mul_ne_zero hsu.ne' hsv.ne'), Real.arccos_one]
  · have hneg : 0 < -κ := by
      rcases lt_trichotomy κ 0 with hlt | heq | hgt
      · linarith
      · exact absurd heq h0
      · exact absurd hgt hpos
    have hsq : 0 < Real.sqrt (-κ) := Real.sqrt_pos.mpr hneg
    set u := Real.sqrt (-κ) * a
    set v := Real.sqrt (-κ) * b
    have hu0 : 0 < u := mul_pos hsq ha
    have hv0 : 0 < v := mul_pos hsq hb
    have hsu : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu0
    have hsv : 0 < Real.sinh v := Real.sinh_pos_iff.mpr hv0
    have habs : Real.sqrt (-κ) * |a - b| = |u - v| := by
      rw [← abs_of_pos hsq, ← abs_mul, mul_sub]
    rw [habs, Real.cosh_abs, Real.cosh_sub]
    have hnum : Real.cosh u * Real.cosh v - (Real.cosh u * Real.cosh v - Real.sinh u * Real.sinh v) =
        Real.sinh u * Real.sinh v := by ring
    rw [hnum, div_self (mul_ne_zero hsu.ne' hsv.ne'), Real.arccos_one]

private lemma compAngle_add {κ a b : ℝ} (h : smallBound κ a b) :
    compAngle κ a b (a + b) = Real.pi := by
  rcases h with ⟨ha, hb, hκ⟩
  dsimp only [compAngle]
  split_ifs with h0 hpos
  · have hnum : a ^ 2 + b ^ 2 - (a + b) ^ 2 = -(2 * a * b) := by ring
    rw [hnum, neg_div, div_self (by positivity), Real.arccos_neg_one]
  · have hpi := hκ hpos
    have hsq : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hpos
    set u := Real.sqrt κ * a
    set v := Real.sqrt κ * b
    have hu0 : 0 < u := mul_pos hsq ha
    have hv0 : 0 < v := mul_pos hsq hb
    have huv : u + v < Real.pi := by
      have : u + v = Real.sqrt κ * (a + b) := by ring
      linarith
    have huπ : u < Real.pi := by linarith
    have hvπ : v < Real.pi := by linarith
    have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 huπ
    have hsv : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0 hvπ
    have hadd : Real.sqrt κ * (a + b) = u + v := by ring
    rw [hadd, Real.cos_add]
    have hnum : Real.cos u * Real.cos v - Real.sin u * Real.sin v - Real.cos u * Real.cos v =
        -(Real.sin u * Real.sin v) := by ring
    rw [hnum, neg_div, div_self (mul_ne_zero hsu.ne' hsv.ne'), Real.arccos_neg_one]
  · have hneg : 0 < -κ := by
      rcases lt_trichotomy κ 0 with hlt | heq | hgt
      · linarith
      · exact absurd heq h0
      · exact absurd hgt hpos
    have hsq : 0 < Real.sqrt (-κ) := Real.sqrt_pos.mpr hneg
    set u := Real.sqrt (-κ) * a
    set v := Real.sqrt (-κ) * b
    have hu0 : 0 < u := mul_pos hsq ha
    have hv0 : 0 < v := mul_pos hsq hb
    have hsu : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu0
    have hsv : 0 < Real.sinh v := Real.sinh_pos_iff.mpr hv0
    have hadd : Real.sqrt (-κ) * (a + b) = u + v := by ring
    rw [hadd, Real.cosh_add]
    have hnum : Real.cosh u * Real.cosh v - (Real.cosh u * Real.cosh v + Real.sinh u * Real.sinh v) =
        -(Real.sinh u * Real.sinh v) := by ring
    rw [hnum, neg_div, div_self (mul_ne_zero hsu.ne' hsv.ne'), Real.arccos_neg_one]

private lemma arccos_pos_of_nonneg_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < Real.arccos x := by
  refine lt_of_le_of_ne (Real.arccos_nonneg x) fun h => ?_
  have hcos := congrArg Real.cos h.symm
  rw [Real.cos_arccos (by linarith) (by linarith), Real.cos_zero] at hcos
  linarith

private lemma compAngle_equilateral_pos {κ r : ℝ} (hr : 0 < r)
    (hκ : 0 < κ → Real.sqrt κ * (2 * r) < Real.pi / 2) :
    0 < compAngle κ (2 * r) (2 * r) (2 * r) := by
  dsimp only [compAngle]
  split_ifs with h0 hpos
  · have hval : ((2 * r) ^ 2 + (2 * r) ^ 2 - (2 * r) ^ 2) / (2 * (2 * r) * (2 * r)) = 1 / 2 := by
      field_simp
      ring
    rw [hval]
    exact arccos_pos_of_nonneg_lt_one (by norm_num) (by norm_num)
  · have hsq : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hpos
    set u := Real.sqrt κ * (2 * r)
    have hu0 : 0 < u := mul_pos hsq (by positivity)
    have hu2 : u < Real.pi / 2 := hκ hpos
    have hcu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith, hu2⟩
    have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
    have hcu1 : Real.cos u < 1 := by
      nlinarith [sq_nonneg (Real.cos u), Real.sin_sq_add_cos_sq u, hsu]
    have hsin2 : Real.sin u * Real.sin u = 1 - Real.cos u * Real.cos u := by
      linarith [Real.sin_sq_add_cos_sq u, sq (Real.sin u), sq (Real.cos u)]
    have hnum_nonneg : 0 ≤ (Real.cos u - Real.cos u * Real.cos u) / (Real.sin u * Real.sin u) := by
      apply div_nonneg
      · nlinarith
      · positivity
    have hnum_lt : (Real.cos u - Real.cos u * Real.cos u) / (Real.sin u * Real.sin u) < 1 := by
      rw [div_lt_one (mul_pos hsu hsu), hsin2]
      nlinarith
    exact arccos_pos_of_nonneg_lt_one hnum_nonneg hnum_lt
  · have hneg : 0 < -κ := by
      rcases lt_trichotomy κ 0 with hlt | heq | hgt
      · linarith
      · exact absurd heq h0
      · exact absurd hgt hpos
    have hsq : 0 < Real.sqrt (-κ) := Real.sqrt_pos.mpr hneg
    set u := Real.sqrt (-κ) * (2 * r)
    have hu0 : 0 < u := mul_pos hsq (by positivity)
    have hsu : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu0
    have hcu1 : 1 < Real.cosh u := Real.one_lt_cosh.mpr (ne_of_gt hu0)
    have hsinh2 : Real.sinh u * Real.sinh u = Real.cosh u * Real.cosh u - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq u, sq (Real.cosh u), sq (Real.sinh u)]
    have hnum_nonneg : 0 ≤ (Real.cosh u * Real.cosh u - Real.cosh u) / (Real.sinh u * Real.sinh u) := by
      apply div_nonneg
      · nlinarith
      · positivity
    have hnum_lt : (Real.cosh u * Real.cosh u - Real.cosh u) / (Real.sinh u * Real.sinh u) < 1 := by
      rw [div_lt_one (mul_pos hsu hsu), hsinh2]
      linarith
    exact arccos_pos_of_nonneg_lt_one hnum_nonneg hnum_lt

/-! ### Part 2: Compact tripod metric space -/

private abbrev IocPos := Set.Ioc (0 : ℝ) 1
private abbrev Tripod := Option (Fin 3 × IocPos)

private noncomputable def tripodDist (x y : Tripod) : ℝ :=
  match x, y with
  | none, none => 0
  | none, some (_, r) => r.1
  | some (_, r), none => r.1
  | some (i, r), some (j, s) => if i = j then |r.1 - s.1| else r.1 + s.1

private lemma tripodDist_self (x : Tripod) : tripodDist x x = 0 := by
  cases x with
  | none => rfl
  | some p => simp [tripodDist]

private lemma tripodDist_comm (x y : Tripod) : tripodDist x y = tripodDist y x := by
  cases x with
  | none => cases y <;> rfl
  | some p =>
    cases y with
    | none => rfl
    | some q =>
      dsimp only [tripodDist]
      by_cases h : p.1 = q.1
      · simp [h, abs_sub_comm]
      · have h' : q.1 ≠ p.1 := fun h1 => h h1.symm
        simp [h, h', add_comm]

private lemma eq_of_tripodDist_eq_zero {x y : Tripod} (h : tripodDist x y = 0) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some q => exact absurd h (ne_of_gt q.2.2.1)
  | some p =>
    cases y with
    | none => exact absurd h (ne_of_gt p.2.2.1)
    | some q =>
      dsimp only [tripodDist] at h
      by_cases hij : p.1 = q.1
      · rw [if_pos hij, abs_eq_zero, sub_eq_zero] at h
        congr 1
        exact Prod.ext hij (Subtype.ext h)
      · rw [if_neg hij] at h
        linarith [p.2.2.1, q.2.2.1]

private lemma abs_sub_le_add_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : |a - b| ≤ a + b :=
  (abs_sub a b).trans (by rw [abs_of_pos ha, abs_of_pos hb])

private lemma tripodDist_triangle (x y z : Tripod) :
    tripodDist x z ≤ tripodDist x y + tripodDist y z := by
  cases x with
  | none =>
    cases y with
    | none => simp [tripodDist]
    | some q =>
      cases z with
      | none => simp [tripodDist]; exact q.2.2.1.le
      | some r =>
        dsimp only [tripodDist]
        by_cases hqr : q.1 = r.1 <;> simp only [hqr, ↓reduceIte]
        · have := abs_sub_le (r.2.1) (q.2.1) 0
          simp only [sub_zero, abs_of_pos r.2.2.1, abs_of_pos q.2.2.1] at this
          rw [abs_sub_comm] at this
          linarith
        · linarith [q.2.2.1]
  | some p =>
    cases y with
    | none =>
      cases z with
      | none => simp [tripodDist]
      | some r =>
        dsimp only [tripodDist]
        by_cases hpr : p.1 = r.1
        · rw [if_pos hpr]
          have := abs_sub_le (p.2.1) 0 (r.2.1)
          simp only [sub_zero, zero_sub, abs_neg, abs_of_pos p.2.2.1, abs_of_pos r.2.2.1] at this
          exact this
        · rw [if_neg hpr]
    | some q =>
      cases z with
      | none =>
        dsimp only [tripodDist]
        by_cases hpq : p.1 = q.1
        · rw [if_pos hpq]
          have := abs_sub_le (p.2.1) (q.2.1) 0
          simp only [sub_zero, abs_of_pos p.2.2.1, abs_of_pos q.2.2.1] at this
          linarith
        · rw [if_neg hpq]
          linarith [q.2.2.1]
      | some r =>
        dsimp only [tripodDist]
        by_cases hpq : p.1 = q.1 <;> by_cases hqr : q.1 = r.1 <;> by_cases hpr : p.1 = r.1
        · rw [if_pos hpr, if_pos hpq, if_pos hqr]; exact abs_sub_le p.2.1 q.2.1 r.2.1
        · exact absurd (hpq.trans hqr) hpr
        · exact absurd (hpq.symm.trans hpr) hqr
        · rw [if_neg hpr, if_pos hpq, if_neg hqr]; linarith [le_abs_self (p.2.1 - q.2.1), q.2.2.1]
        · exact absurd (hpr.trans hqr.symm) hpq
        · rw [if_neg hpr, if_neg hpq, if_pos hqr]; linarith [neg_le_abs (q.2.1 - r.2.1), q.2.2.1]
        · rw [if_pos hpr, if_neg hpq, if_neg hqr]
          linarith [abs_sub_le_add_of_pos p.2.2.1 r.2.2.1, q.2.2.1]
        · rw [if_neg hpr, if_neg hpq, if_neg hqr]; linarith [q.2.2.1]

private noncomputable def tripodMetric : MetricSpace Tripod where
  dist := tripodDist
  dist_self := tripodDist_self
  dist_comm := tripodDist_comm
  dist_triangle := tripodDist_triangle
  edist_dist := fun _ _ => rfl
  eq_of_dist_eq_zero := @eq_of_tripodDist_eq_zero

private noncomputable def rayMap (i : Fin 3) (t : unitInterval) : Tripod :=
  if ht : (t : ℝ) = 0 then none
  else some (i, ⟨t.1, lt_of_le_of_ne t.2.1 (Ne.symm ht), t.2.2⟩)

private lemma rayMap_dist (i : Fin 3) (s t : unitInterval) :
    @dist Tripod tripodMetric.toDist (rayMap i s) (rayMap i t) = |(s : ℝ) - (t : ℝ)| := by
  letI := tripodMetric
  show tripodDist (rayMap i s) (rayMap i t) = |(s : ℝ) - (t : ℝ)|
  dsimp only [rayMap]
  by_cases hs : (s : ℝ) = 0 <;> by_cases ht : (t : ℝ) = 0
  · simp [hs, ht, tripodDist]
  · rw [dif_pos hs, dif_neg ht]
    simp [tripodDist, hs, abs_of_nonneg t.2.1]
  · rw [dif_neg hs, dif_pos ht]
    simp [tripodDist, ht, abs_of_nonneg s.2.1]
  · rw [dif_neg hs, dif_neg ht]
    simp [tripodDist]

private lemma tripod_compact : @CompactSpace Tripod tripodMetric.toUniformSpace.toTopologicalSpace := by
  letI := tripodMetric
  rw [← isCompact_univ_iff]
  have hcov : (Set.univ : Set Tripod) =
      Set.range (rayMap 0) ∪ Set.range (rayMap 1) ∪ Set.range (rayMap 2) := by
    ext x
    constructor
    · intro _
      cases x with
      | none =>
        refine Or.inl (Or.inl ⟨0, ?_⟩)
        dsimp only [rayMap]
        simp
      | some p =>
        rcases p with ⟨i, r⟩
        have him : rayMap i ⟨r.1, r.2.1.le, r.2.2⟩ = some (i, r) := by
          dsimp only [rayMap]
          rw [dif_neg (ne_of_gt r.2.1)]
        fin_cases i
        · exact Or.inl (Or.inl ⟨_, him⟩)
        · exact Or.inl (Or.inr ⟨_, him⟩)
        · exact Or.inr ⟨_, him⟩
    · intro _; trivial
  have hcont : ∀ i : Fin 3, Continuous (rayMap i) := by
    intro i
    rw [Metric.continuous_iff]
    intro s ε hε
    refine ⟨ε, hε, fun t hts => ?_⟩
    rw [rayMap_dist]
    simpa [Subtype.dist_eq, Real.dist_eq] using hts
  rw [hcov]
  simp_rw [← Set.image_univ]
  exact ((isCompact_univ.image (hcont 0)).union (isCompact_univ.image (hcont 1))).union
    (isCompact_univ.image (hcont 2))

/-! ### Part 3: Tripod is a geodesic space -/

private noncomputable def rayVal (i : Fin 3) (t : ℝ) : Tripod :=
  if ht : t ≤ 0 then none
  else some (i, ⟨min t 1, lt_min (lt_of_not_ge ht) one_pos, min_le_right _ _⟩)

private lemma rayVal_self_val {i : Fin 3} {r : IocPos} : rayVal i r.1 = some (i, r) := by
  dsimp only [rayVal]
  rw [dif_neg (not_le.mpr r.2.1)]
  congr 1; exact Prod.ext rfl (Subtype.ext (min_eq_left r.2.2))

private lemma rayVal_dist_same {i : Fin 3} {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    @dist Tripod tripodMetric.toDist (rayVal i u) (rayVal i v) = |u - v| := by
  letI := tripodMetric
  show tripodDist (rayVal i u) (rayVal i v) = |u - v|
  dsimp only [rayVal]
  by_cases hu : u ≤ 0 <;> by_cases hv : v ≤ 0
  · have hu' : u = 0 := le_antisymm hu hu0
    have hv' : v = 0 := le_antisymm hv hv0
    simp [hu, hv, hu', hv', tripodDist]
  · have hu' : u = 0 := le_antisymm hu hu0
    rw [dif_pos hu, dif_neg hv]
    simp [tripodDist, hu', min_eq_left hv1, abs_of_nonneg hv0]
  · have hv' : v = 0 := le_antisymm hv hv0
    rw [dif_neg hu, dif_pos hv]
    simp [tripodDist, hv', min_eq_left hu1, abs_of_nonneg hu0]
  · rw [dif_neg hu, dif_neg hv]
    simp [tripodDist, min_eq_left hu1, min_eq_left hv1]

private lemma rayVal_dist_diff {i j : Fin 3} (hij : i ≠ j) {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    @dist Tripod tripodMetric.toDist (rayVal i u) (rayVal j v) = u + v := by
  letI := tripodMetric
  show tripodDist (rayVal i u) (rayVal j v) = u + v
  dsimp only [rayVal]
  by_cases hu : u ≤ 0 <;> by_cases hv : v ≤ 0
  · have hu' : u = 0 := le_antisymm hu hu0
    have hv' : v = 0 := le_antisymm hv hv0
    simp [hu, hv, hu', hv', tripodDist]
  · have hu' : u = 0 := le_antisymm hu hu0
    rw [dif_pos hu, dif_neg hv]
    simp [tripodDist, hu', min_eq_left hv1]
  · have hv' : v = 0 := le_antisymm hv hv0
    rw [dif_neg hu, dif_pos hv]
    simp [tripodDist, hv', min_eq_left hu1]
  · rw [dif_neg hu, dif_neg hv]
    simp [tripodDist, hij, min_eq_left hu1, min_eq_left hv1]

private noncomputable def tripodPath (x y : Tripod) (t : ℝ) : Tripod :=
  match x, y with
  | none, none => none
  | none, some (j, _) => rayVal j t
  | some (i, r), none => rayVal i (r.1 - t)
  | some (i, r), some (j, s) =>
    if i = j then
      if r.1 ≤ s.1 then rayVal i (r.1 + t) else rayVal i (r.1 - t)
    else
      if t ≤ r.1 then rayVal i (r.1 - t) else rayVal j (t - r.1)

private lemma tripodPath_spec {x y : Tripod} (hxy : x ≠ y) :
    @IsGeodesicFrom Tripod tripodMetric x (tripodPath x y) (@dist Tripod tripodMetric.toDist x y) ∧
      tripodPath x y (@dist Tripod tripodMetric.toDist x y) = y := by
  letI := tripodMetric
  refine ⟨⟨dist_pos.mpr hxy, ?_, ?_⟩, ?_⟩
  · cases x with
    | none =>
      cases y with
      | none => exact absurd rfl hxy
      | some q => simp [tripodPath, rayVal]
    | some p =>
      cases y with
      | none => simp [tripodPath, rayVal_self_val]
      | some q =>
        dsimp only [tripodPath]
        split_ifs
        · simp [rayVal_self_val]
        · simp [rayVal_self_val]
        · simp [rayVal_self_val]
        · exfalso; linarith [p.2.2.1]
  · intro a ha b hb
    wlog hab : a ≤ b generalizing a b
    · rw [dist_comm, abs_sub_comm]
      exact this b hb a ha (le_of_not_ge hab)
    rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    cases x with
    | none =>
      cases y with
      | none => exact absurd rfl hxy
      | some q =>
        have hdist : dist (none : Tripod) (some q) = q.2.1 := rfl
        rw [hdist] at ha hb
        dsimp only [tripodPath]
        rw [rayVal_dist_same ha.1 (ha.2.trans q.2.2.2) hb.1 (hb.2.trans q.2.2.2)]
        exact abs_of_nonpos (sub_nonpos.mpr hab) |>.trans (neg_sub a b)
    | some p =>
      cases y with
      | none =>
        have hdist : dist (some p) (none : Tripod) = p.2.1 := rfl
        rw [hdist] at ha hb
        dsimp only [tripodPath]
        rw [rayVal_dist_same (by linarith [ha.2]) (by linarith [ha.1, p.2.2.2])
          (by linarith [hb.2]) (by linarith [hb.1, p.2.2.2])]
        rw [show (p.2.1 - a) - (p.2.1 - b) = b - a by ring, abs_of_nonneg (by linarith)]
      | some q =>
        dsimp only [tripodPath]
        by_cases hij : p.1 = q.1
        · have hdist : dist (some p) (some q) = |p.2.1 - q.2.1| := by
            show tripodDist _ _ = _; simp [tripodDist, hij]
          rw [hdist] at ha hb
          by_cases hrs : p.2.1 ≤ q.2.1
          · have hsr : |p.2.1 - q.2.1| = q.2.1 - p.2.1 :=
              (abs_of_nonpos (sub_nonpos.mpr hrs)).trans (neg_sub _ _)
            rw [hsr] at ha hb
            simp only [tripodPath, hij, hrs, ↓reduceIte]
            rw [rayVal_dist_same (by linarith [ha.1, p.2.2.1]) (by linarith [ha.2, q.2.2.2])
              (by linarith [hb.1, p.2.2.1]) (by linarith [hb.2, q.2.2.2])]
            rw [show (p.2.1 + a) - (p.2.1 + b) = -(b - a) by ring, abs_neg, abs_of_nonneg (by linarith)]
          · have hsr : |p.2.1 - q.2.1| = p.2.1 - q.2.1 := abs_of_pos (sub_pos.mpr (lt_of_not_ge hrs))
            rw [hsr] at ha hb
            simp only [tripodPath, hij, hrs, ↓reduceIte]
            rw [rayVal_dist_same (by linarith [ha.2, q.2.2.1]) (by linarith [ha.1, p.2.2.2])
              (by linarith [hb.2, q.2.2.1]) (by linarith [hb.1, p.2.2.2])]
            rw [show (p.2.1 - a) - (p.2.1 - b) = b - a by ring, abs_of_nonneg (by linarith)]
        · have hdist : dist (some p) (some q) = p.2.1 + q.2.1 := by
            show tripodDist _ _ = _; simp [tripodDist, hij]
          rw [hdist] at ha hb
          by_cases ha1 : a ≤ p.2.1 <;> by_cases hb1 : b ≤ p.2.1
          · simp only [tripodPath, hij, ha1, hb1, ↓reduceIte]
            rw [rayVal_dist_same (by linarith) (by linarith [ha.1, p.2.2.2])
              (by linarith) (by linarith [hb.1, p.2.2.2])]
            rw [show (p.2.1 - a) - (p.2.1 - b) = b - a by ring, abs_of_nonneg (by linarith)]
          · simp only [tripodPath, hij, ha1, hb1, ↓reduceIte]
            rw [rayVal_dist_diff hij (by linarith) (by linarith [ha.1, p.2.2.2])
              (by linarith) (by linarith [hb.2, q.2.2.2])]
            ring
          · exfalso; linarith
          · simp only [tripodPath, hij, ha1, hb1, ↓reduceIte]
            rw [rayVal_dist_same (by linarith) (by linarith [ha.2, q.2.2.2])
              (by linarith) (by linarith [hb.2, q.2.2.2])]
            rw [show (a - p.2.1) - (b - p.2.1) = -(b - a) by ring, abs_neg, abs_of_nonneg (by linarith)]
  · cases x with
    | none =>
      cases y with
      | none => exact absurd rfl hxy
      | some q =>
        have hdist : dist (none : Tripod) (some q) = q.2.1 := rfl
        rw [hdist]
        exact rayVal_self_val
    | some p =>
      cases y with
      | none =>
        have hdist : dist (some p) (none : Tripod) = p.2.1 := rfl
        rw [hdist]
        dsimp only [tripodPath, rayVal]
        simp
      | some q =>
        dsimp only [tripodPath]
        split_ifs with hij hrs hle
        · have hdist : dist (some p) (some q) = q.2.1 - p.2.1 := by
            show tripodDist _ _ = _; simp [tripodDist, hij, abs_of_nonpos (sub_nonpos.mpr hrs)]
          rw [hdist, show p.2.1 + (q.2.1 - p.2.1) = q.2.1 by ring, hij]
          exact rayVal_self_val
        · have hdist : dist (some p) (some q) = p.2.1 - q.2.1 := by
            show tripodDist _ _ = _; simp [tripodDist, hij, abs_of_pos (sub_pos.mpr (lt_of_not_ge hrs))]
          rw [hdist, show p.2.1 - (p.2.1 - q.2.1) = q.2.1 by ring, hij]
          exact rayVal_self_val
        · have hdist : dist (some p) (some q) = p.2.1 + q.2.1 := by
            show tripodDist _ _ = _; simp [tripodDist, hij]
          rw [hdist] at hle
          exfalso; linarith [q.2.2.1]
        · have hdist : dist (some p) (some q) = p.2.1 + q.2.1 := by
            show tripodDist _ _ = _; simp [tripodDist, hij]
          rw [hdist, show (p.2.1 + q.2.1) - p.2.1 = q.2.1 by ring]
          exact rayVal_self_val

private lemma tripod_isGeodesicSpace : @IsGeodesicSpace Tripod tripodMetric :=
  fun _ _ hxy => ⟨tripodPath _ _, tripodPath_spec hxy⟩

/-! ### Part 4: Pointwise hinge comparison on `Tripod` -/

private lemma tripod_geodesic_from_none {γ : ℝ → Tripod} {L : ℝ}
    (hγ : @IsGeodesicFrom Tripod tripodMetric none γ L) :
    ∃ i : Fin 3, ∀ s ∈ Set.Ioo (0 : ℝ) (min L 1),
      ∃ hs : 0 < s ∧ s ≤ 1, γ s = some (i, ⟨s, hs⟩) := by
  letI := tripodMetric
  rcases hγ with ⟨hL, h0, hdist⟩
  have hm : 0 < min L 1 := lt_min hL one_pos
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ ∈ Set.Ioo 0 (min L 1) :=
    ⟨min L 1 / 2, half_pos hm, half_lt_self hm⟩
  have hd₀ : dist (γ 0) (γ s₀) = s₀ := by
    rw [hdist 0 ⟨le_refl _, hL.le⟩ s₀ ⟨hs₀.1.le, hs₀.2.le.trans (min_le_left _ _)⟩]
    simp [abs_of_pos hs₀.1]
  rw [h0] at hd₀
  have hne₀ : γ s₀ ≠ none := fun h => by
    rw [h, dist_self] at hd₀
    linarith [hs₀.1]
  cases hgs₀ : γ s₀ with
  | none => exact absurd hgs₀ hne₀
  | some p₀ =>
    rcases p₀ with ⟨i₀, r₀⟩
    refine ⟨i₀, fun s hs => ?_⟩
    have hds : dist (γ 0) (γ s) = s := by
      rw [hdist 0 ⟨le_refl _, hL.le⟩ s ⟨hs.1.le, hs.2.le.trans (min_le_left _ _)⟩]
      simp [abs_of_pos hs.1]
    rw [h0] at hds
    cases hgs : γ s with
    | none =>
      rw [hgs, dist_self] at hds
      linarith [hs.1]
    | some p =>
      rcases p with ⟨i, r⟩
      have hr : r.1 = s := by
        have : dist (none : Tripod) (some (i, r)) = r.1 := rfl
        rw [hgs, this] at hds
        exact hds
      have hi : i = i₀ := by
        by_contra hne
        have hdss₀ : dist (γ s) (γ s₀) = |s - s₀| :=
          hdist s ⟨hs.1.le, hs.2.le.trans (min_le_left _ _)⟩
            s₀ ⟨hs₀.1.le, hs₀.2.le.trans (min_le_left _ _)⟩
        rw [hgs, hgs₀] at hdss₀
        have hr₀ : r₀.1 = s₀ := by
          have : dist (none : Tripod) (some (i₀, r₀)) = r₀.1 := rfl
          rw [hgs₀, this] at hd₀
          exact hd₀
        have hd1 : dist (some (i, r)) (some (i₀, r₀)) = r.1 + r₀.1 := by
          show tripodDist _ _ = _; simp [tripodDist, hne]
        rw [hd1, hr, hr₀] at hdss₀
        rcases le_total s s₀ with hle | hle
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdss₀; linarith [hs.1]
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdss₀; linarith [hs₀.1]
      subst hi
      refine ⟨⟨hs.1, hs.2.le.trans (min_le_right _ _)⟩, ?_⟩
      congr 1; exact Prod.ext rfl (Subtype.ext hr)

private lemma tripod_geodesic_from_branch {i : Fin 3} {r : IocPos} {γ : ℝ → Tripod} {L : ℝ}
    (hγ : @IsGeodesicFrom Tripod tripodMetric (some (i, r)) γ L) :
    ∃ (dir : Bool), ∀ s ∈ Set.Ioo (0 : ℝ) (min L r.1),
      ∃ hmem : (if dir then r.1 + s else r.1 - s) ∈ IocPos,
        γ s = some (i, ⟨if dir then r.1 + s else r.1 - s, hmem⟩) := by
  letI := tripodMetric
  rcases hγ with ⟨hL, h0, hdist⟩
  have hm : 0 < min L r.1 := lt_min hL r.2.1
  have hbranch : ∀ s ∈ Set.Ioo 0 (min L r.1), ∃ u : IocPos, γ s = some (i, u) ∧ |r.1 - u.1| = s := by
    intro s hs
    have hds : dist (γ 0) (γ s) = s := by
      rw [hdist 0 ⟨le_refl _, hL.le⟩ s ⟨hs.1.le, hs.2.le.trans (min_le_left _ _)⟩]
      simp [abs_of_pos hs.1]
    rw [h0] at hds
    cases hgs : γ s with
    | none =>
      have : dist (some (i, r)) (none : Tripod) = r.1 := rfl
      rw [hgs, this] at hds
      linarith [hs.2, min_le_right L r.1]
    | some p =>
      rcases p with ⟨j, u⟩
      by_cases hij : i = j
      · subst hij
        refine ⟨u, rfl, ?_⟩
        rw [hgs] at hds
        change tripodDist (some (i, r)) (some (i, u)) = s at hds
        simpa [tripodDist] using hds
      · rw [hgs] at hds
        have hds' : tripodDist (some (i, r)) (some (j, u)) = s := hds
        simp only [tripodDist, hij, ↓reduceIte] at hds'
        linarith [u.2.1, hs.2, min_le_right L r.1]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ ∈ Set.Ioo 0 (min L r.1) :=
    ⟨min L r.1 / 2, half_pos hm, half_lt_self hm⟩
  obtain ⟨u₀, hgs₀, hdu₀⟩ := hbranch s₀ hs₀
  have hdir₀ : u₀.1 = r.1 + s₀ ∨ u₀.1 = r.1 - s₀ := by
    rcases abs_cases (r.1 - u₀.1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [right; left] <;> linarith
  rcases hdir₀ with hpos₀ | hneg₀
  · refine ⟨true, fun s hs => ?_⟩
    obtain ⟨u, hgs, hdu⟩ := hbranch s hs
    have hus : u.1 = r.1 + s := by
      rcases abs_cases (r.1 - u.1) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exfalso
        have hdss₀ : dist (γ s) (γ s₀) = |s - s₀| :=
          hdist s ⟨hs.1.le, hs.2.le.trans (min_le_left _ _)⟩
            s₀ ⟨hs₀.1.le, hs₀.2.le.trans (min_le_left _ _)⟩
        rw [hgs, hgs₀] at hdss₀
        have hd1 : dist (some (i, u)) (some (i, u₀)) = |u.1 - u₀.1| := by
          show tripodDist _ _ = _; simp [tripodDist]
        rw [hd1, hpos₀, show u.1 = r.1 - s by linarith] at hdss₀
        have heq : |(r.1 - s) - (r.1 + s₀)| = s + s₀ := by
          rw [show (r.1 - s) - (r.1 + s₀) = -(s + s₀) by ring, abs_neg,
            abs_of_pos (add_pos hs.1 hs₀.1)]
        rw [heq] at hdss₀
        rcases le_total s s₀ with hle | hle
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdss₀; linarith [hs.1]
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdss₀; linarith [hs₀.1]
      · linarith
    have hmem : r.1 + s ∈ IocPos := by
      rw [← hus]; exact u.2
    refine ⟨hmem, ?_⟩
    rw [hgs]
    congr 1; exact Prod.ext rfl (Subtype.ext hus)
  · refine ⟨false, fun s hs => ?_⟩
    obtain ⟨u, hgs, hdu⟩ := hbranch s hs
    have hus : u.1 = r.1 - s := by
      rcases abs_cases (r.1 - u.1) with ⟨h1, _⟩ | ⟨h1, _⟩
      · linarith
      · exfalso
        have hdss₀ : dist (γ s) (γ s₀) = |s - s₀| :=
          hdist s ⟨hs.1.le, hs.2.le.trans (min_le_left _ _)⟩
            s₀ ⟨hs₀.1.le, hs₀.2.le.trans (min_le_left _ _)⟩
        rw [hgs, hgs₀] at hdss₀
        have hd1 : dist (some (i, u)) (some (i, u₀)) = |u.1 - u₀.1| := by
          show tripodDist _ _ = _; simp [tripodDist]
        rw [hd1, hneg₀, show u.1 = r.1 + s by linarith] at hdss₀
        have heq : |(r.1 + s) - (r.1 - s₀)| = s + s₀ := by
          rw [show (r.1 + s) - (r.1 - s₀) = s + s₀ by ring,
            abs_of_pos (add_pos hs.1 hs₀.1)]
        rw [heq] at hdss₀
        rcases le_total s s₀ with hle | hle
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdss₀; linarith [hs.1]
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdss₀; linarith [hs₀.1]
    have hmem : r.1 - s ∈ IocPos := by
      rw [← hus]; exact u.2
    refine ⟨hmem, ?_⟩
    rw [hgs]
    congr 1; exact Prod.ext rfl (Subtype.ext hus)

private lemma tendsto_const_on_Ioo {α : Type} [TopologicalSpace α] {ε : ℝ} (hε : 0 < ε)
    {f : ℝ × ℝ → α} {c : α} (hc : ∀ s ∈ Set.Ioo (0 : ℝ) ε, ∀ t ∈ Set.Ioo (0 : ℝ) ε, f (s, t) = c) :
    Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0) ×ˢ nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  have hmem : Set.Ioo (0 : ℝ) ε ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hε)
  refine Filter.eventually_of_mem (Filter.prod_mem_prod hmem hmem) ?_
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  exact (hc s hs t ht).symm

private lemma tripod_pointwiseHingeComparison (κ : ℝ) :
    @PointwiseHingeComparison κ Tripod tripodMetric := by
  letI := tripodMetric
  intro p γ₁ γ₂ L₁ L₂ hγ₁ hγ₂
  let M := if 0 < κ then Real.pi / (4 * Real.sqrt (max κ 1)) else 1
  have hM : 0 < M := by
    dsimp only [M]
    split_ifs with hκ
    · exact div_pos Real.pi_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (lt_of_lt_of_le hκ (le_max_left _ _))))
    · exact one_pos
  have hsb : ∀ s t : ℝ, 0 < s → s < M → 0 < t → t < M → smallBound κ s t := by
    intro s t hs hsM ht htM
    refine ⟨hs, ht, fun hκ => ?_⟩
    have hMdef : M = Real.pi / (4 * Real.sqrt (max κ 1)) := if_pos hκ
    have hsq_eq : Real.sqrt (max κ 1) ≥ Real.sqrt κ := Real.sqrt_le_sqrt (le_max_left _ _)
    have hsq_pos : 0 < Real.sqrt (max κ 1) := Real.sqrt_pos.mpr (lt_of_lt_of_le hκ (le_max_left _ _))
    have hsum : s + t < Real.pi / (2 * Real.sqrt (max κ 1)) := by
      rw [hMdef] at hsM htM
      have hhalf : Real.pi / (4 * Real.sqrt (max κ 1)) + Real.pi / (4 * Real.sqrt (max κ 1)) =
          Real.pi / (2 * Real.sqrt (max κ 1)) := by ring
      linarith
    calc Real.sqrt κ * (s + t)
        ≤ Real.sqrt (max κ 1) * (s + t) := mul_le_mul_of_nonneg_right hsq_eq (by linarith)
      _ < Real.sqrt (max κ 1) * (Real.pi / (2 * Real.sqrt (max κ 1))) := mul_lt_mul_of_pos_left hsum hsq_pos
      _ = Real.pi / 2 := by field_simp
      _ < Real.pi := half_lt_self Real.pi_pos
  cases p with
  | none =>
    obtain ⟨i₁, hi₁⟩ := tripod_geodesic_from_none hγ₁
    obtain ⟨i₂, hi₂⟩ := tripod_geodesic_from_none hγ₂
    let ε₀ := min (min L₁ L₂) (min 1 M)
    have hε₀ : 0 < ε₀ := lt_min (lt_min hγ₁.1 hγ₂.1) (lt_min one_pos hM)
    have hleL₁ : ε₀ ≤ L₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hleL₂ : ε₀ ≤ L₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hle1 : ε₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hleM : ε₀ ≤ M := (min_le_right _ _).trans (min_le_right _ _)
    by_cases hij : i₁ = i₂
    · subst hij
      have hconst : ∀ s ∈ Set.Ioo 0 ε₀, ∀ t ∈ Set.Ioo 0 ε₀,
          compAngle κ s t (dist (γ₁ s) (γ₂ t)) = 0 := by
        intro s hs t ht
        obtain ⟨_, hs_eq⟩ := hi₁ s ⟨hs.1, lt_min (hs.2.trans_le hleL₁) (hs.2.trans_le hle1)⟩
        obtain ⟨_, ht_eq⟩ := hi₂ t ⟨ht.1, lt_min (ht.2.trans_le hleL₂) (ht.2.trans_le hle1)⟩
        rw [hs_eq, ht_eq]
        have hd : dist (some (i₁, ⟨s, ⟨hs.1, hs.2.le.trans hle1⟩⟩) : Tripod)
            (some (i₁, ⟨t, ⟨ht.1, ht.2.le.trans hle1⟩⟩)) = |s - t| := by
          show tripodDist _ _ = _; simp [tripodDist]
        rw [hd]
        exact compAngle_abs_sub (hsb s t hs.1 (hs.2.trans_le hleM) ht.1 (ht.2.trans_le hleM))
      exact ⟨0, tendsto_const_on_Ioo hε₀ hconst, ε₀, hε₀, hleL₁, hleL₂, fun s hs t ht =>
        (hconst s hs t ht).le⟩
    · have hconst : ∀ s ∈ Set.Ioo 0 ε₀, ∀ t ∈ Set.Ioo 0 ε₀,
          compAngle κ s t (dist (γ₁ s) (γ₂ t)) = Real.pi := by
        intro s hs t ht
        obtain ⟨_, hs_eq⟩ := hi₁ s ⟨hs.1, lt_min (hs.2.trans_le hleL₁) (hs.2.trans_le hle1)⟩
        obtain ⟨_, ht_eq⟩ := hi₂ t ⟨ht.1, lt_min (ht.2.trans_le hleL₂) (ht.2.trans_le hle1)⟩
        rw [hs_eq, ht_eq]
        have hd : dist (some (i₁, ⟨s, ⟨hs.1, hs.2.le.trans hle1⟩⟩) : Tripod)
            (some (i₂, ⟨t, ⟨ht.1, ht.2.le.trans hle1⟩⟩)) = s + t := by
          show tripodDist _ _ = _; simp [tripodDist, hij]
        rw [hd]
        exact compAngle_add (hsb s t hs.1 (hs.2.trans_le hleM) ht.1 (ht.2.trans_le hleM))
      exact ⟨Real.pi, tendsto_const_on_Ioo hε₀ hconst, ε₀, hε₀, hleL₁, hleL₂, fun s hs t ht =>
        (hconst s hs t ht).le⟩
  | some p₀ =>
    rcases p₀ with ⟨i, r⟩
    obtain ⟨d₁, hd₁⟩ := tripod_geodesic_from_branch hγ₁
    obtain ⟨d₂, hd₂⟩ := tripod_geodesic_from_branch hγ₂
    let ε₀ := min (min L₁ L₂) (min r.1 M)
    have hε₀ : 0 < ε₀ := lt_min (lt_min hγ₁.1 hγ₂.1) (lt_min r.2.1 hM)
    have hleL₁ : ε₀ ≤ L₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hleL₂ : ε₀ ≤ L₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hler : ε₀ ≤ r.1 := (min_le_right _ _).trans (min_le_left _ _)
    have hleM : ε₀ ≤ M := (min_le_right _ _).trans (min_le_right _ _)
    by_cases hdir : d₁ = d₂
    · subst hdir
      have hconst : ∀ s ∈ Set.Ioo 0 ε₀, ∀ t ∈ Set.Ioo 0 ε₀,
          compAngle κ s t (dist (γ₁ s) (γ₂ t)) = 0 := by
        intro s hs t ht
        obtain ⟨hs_mem, hs_eq⟩ := hd₁ s ⟨hs.1, lt_min (hs.2.trans_le hleL₁) (hs.2.trans_le hler)⟩
        obtain ⟨ht_mem, ht_eq⟩ := hd₂ t ⟨ht.1, lt_min (ht.2.trans_le hleL₂) (ht.2.trans_le hler)⟩
        rw [hs_eq, ht_eq]
        have hd : dist (some (i, ⟨if d₁ then r.1 + s else r.1 - s, hs_mem⟩) : Tripod)
            (some (i, ⟨if d₁ then r.1 + t else r.1 - t, ht_mem⟩)) = |s - t| := by
          show tripodDist _ _ = _
          simp only [tripodDist, ↓reduceIte]
          cases d₁
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [show r.1 - s - (r.1 - t) = t - s by ring, abs_sub_comm]
          · simp only [↓reduceIte]
            rw [show r.1 + s - (r.1 + t) = s - t by ring]
        rw [hd]
        exact compAngle_abs_sub (hsb s t hs.1 (hs.2.trans_le hleM) ht.1 (ht.2.trans_le hleM))
      exact ⟨0, tendsto_const_on_Ioo hε₀ hconst, ε₀, hε₀, hleL₁, hleL₂, fun s hs t ht =>
        (hconst s hs t ht).le⟩
    · have hconst : ∀ s ∈ Set.Ioo 0 ε₀, ∀ t ∈ Set.Ioo 0 ε₀,
          compAngle κ s t (dist (γ₁ s) (γ₂ t)) = Real.pi := by
        intro s hs t ht
        obtain ⟨hs_mem, hs_eq⟩ := hd₁ s ⟨hs.1, lt_min (hs.2.trans_le hleL₁) (hs.2.trans_le hler)⟩
        obtain ⟨ht_mem, ht_eq⟩ := hd₂ t ⟨ht.1, lt_min (ht.2.trans_le hleL₂) (ht.2.trans_le hler)⟩
        rw [hs_eq, ht_eq]
        have hd : dist (some (i, ⟨if d₁ then r.1 + s else r.1 - s, hs_mem⟩) : Tripod)
            (some (i, ⟨if d₂ then r.1 + t else r.1 - t, ht_mem⟩)) = s + t := by
          show tripodDist _ _ = _
          simp only [tripodDist, ↓reduceIte]
          cases d₁ <;> cases d₂
          · exact absurd rfl hdir
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [show r.1 - s - (r.1 + t) = -(s + t) by ring, abs_neg, abs_of_pos (add_pos hs.1 ht.1)]
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [show r.1 + s - (r.1 - t) = s + t by ring, abs_of_pos (add_pos hs.1 ht.1)]
          · exact absurd rfl hdir
        rw [hd]
        exact compAngle_add (hsb s t hs.1 (hs.2.trans_le hleM) ht.1 (ht.2.trans_le hleM))
      exact ⟨Real.pi, tendsto_const_on_Ioo hε₀ hconst, ε₀, hε₀, hleL₁, hleL₂, fun s hs t ht =>
        (hconst s hs t ht).le⟩

private lemma tripod_not_uniformLocalHingeComparison (κ : ℝ) :
    ¬ @UniformLocalHingeComparison κ Tripod tripodMetric := by
  letI := tripodMetric
  intro hUnif
  obtain ⟨U, hUo, hnoneU, ε, hε, hU⟩ := hUnif none
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo none hnoneU
  let M₂ := if 0 < κ then Real.pi / (8 * Real.sqrt (max κ 1)) else 1
  have hM₂ : 0 < M₂ := by
    dsimp only [M₂]
    split_ifs with hκ
    · exact div_pos Real.pi_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (lt_of_lt_of_le hκ (le_max_left _ _))))
    · exact one_pos
  let r := min (min (ε / 4) (δ / 8)) (min (1 / 8) M₂)
  have hr : 0 < r := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by norm_num) hM₂)
  have hr1 : r ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hrε : r ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hrδ : r ≤ δ / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hrM₂ : r ≤ M₂ := (min_le_right _ _).trans (min_le_right _ _)
  let rIoc : IocPos := ⟨r, hr, by linarith⟩
  let r2Ioc : IocPos := ⟨2 * r, by positivity, by linarith⟩
  let p : Tripod := some (0, rIoc)
  let q₁ : Tripod := some (1, r2Ioc)
  let q₂ : Tripod := some (2, r2Ioc)
  have hpU : p ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_comm]
    show tripodDist (none : Tripod) p < δ
    simp only [p, tripodDist, rIoc]
    linarith
  have hpq₁ : p ≠ q₁ := by intro h; have := (Prod.mk.inj (Option.some.inj h)).1; revert this; decide
  have hpq₂ : p ≠ q₂ := by intro h; have := (Prod.mk.inj (Option.some.inj h)).1; revert this; decide
  let γ₁ := tripodPath p q₁
  let γ₂ := tripodPath p q₂
  have hL₁ : dist p q₁ = 3 * r := by
    show tripodDist p q₁ = 3 * r
    simp [p, q₁, tripodDist, rIoc, r2Ioc]; ring
  have hL₂ : dist p q₂ = 3 * r := by
    show tripodDist p q₂ = 3 * r
    simp [p, q₂, tripodDist, rIoc, r2Ioc]; ring
  have hγ₁ : IsGeodesicFrom p γ₁ (3 * r) := by
    rw [← hL₁]
    exact (tripodPath_spec hpq₁).1
  have hγ₂ : IsGeodesicFrom p γ₂ (3 * r) := by
    rw [← hL₂]
    exact (tripodPath_spec hpq₂).1
  have hγ₁U : ∀ s ∈ Set.Icc (0 : ℝ) (3 * r), γ₁ s ∈ U := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, dist_comm]
    have htri : dist none (γ₁ s) ≤ dist none p + dist p (γ₁ s) := dist_triangle none p (γ₁ s)
    have hdp : dist none p = r := rfl
    have hds : dist p (γ₁ s) = s := by
      rw [← hγ₁.2.1, hγ₁.2.2 0 ⟨le_refl _, by linarith⟩ s hs]
      simp [abs_of_nonneg hs.1]
    linarith [hs.2]
  have hγ₂U : ∀ t ∈ Set.Icc (0 : ℝ) (3 * r), γ₂ t ∈ U := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, dist_comm]
    have htri : dist none (γ₂ t) ≤ dist none p + dist p (γ₂ t) := dist_triangle none p (γ₂ t)
    have hdp : dist none p = r := rfl
    have hdt : dist p (γ₂ t) = t := by
      rw [← hγ₂.2.1, hγ₂.2.2 0 ⟨le_refl _, by linarith⟩ t ht]
      simp [abs_of_nonneg ht.1]
    linarith [ht.2]
  have hang : HasHingeAngle κ γ₁ γ₂ 0 := by
    have hbound : ∀ s ∈ Set.Ioo (0 : ℝ) (min r (2 * M₂)), ∀ t ∈ Set.Ioo (0 : ℝ) (min r (2 * M₂)),
        compAngle κ s t (dist (γ₁ s) (γ₂ t)) = 0 := by
      intro s hs t ht
      have hs1 : γ₁ s = some (0, ⟨r - s, sub_pos.mpr (hs.2.trans_le (min_le_left _ _)), by linarith [hs.1]⟩) := by
        dsimp only [γ₁, tripodPath, p, q₁]
        rw [if_neg (by decide : (0 : Fin 3) ≠ 1), if_pos (hs.2.trans_le (min_le_left _ _)).le]
        dsimp only [rayVal]
        rw [dif_neg (not_le.mpr (sub_pos.mpr (hs.2.trans_le (min_le_left _ _))))]
        congr 1; exact Prod.ext rfl (Subtype.ext (min_eq_left (by linarith [hs.1])))
      have ht1 : γ₂ t = some (0, ⟨r - t, sub_pos.mpr (ht.2.trans_le (min_le_left _ _)), by linarith [ht.1]⟩) := by
        dsimp only [γ₂, tripodPath, p, q₂]
        rw [if_neg (by decide : (0 : Fin 3) ≠ 2), if_pos (ht.2.trans_le (min_le_left _ _)).le]
        dsimp only [rayVal]
        rw [dif_neg (not_le.mpr (sub_pos.mpr (ht.2.trans_le (min_le_left _ _))))]
        congr 1; exact Prod.ext rfl (Subtype.ext (min_eq_left (by linarith [ht.1])))
      rw [hs1, ht1]
      have hd : dist (some (0, ⟨r - s, sub_pos.mpr (hs.2.trans_le (min_le_left _ _)), by linarith [hs.1]⟩) : Tripod)
          (some (0, ⟨r - t, sub_pos.mpr (ht.2.trans_le (min_le_left _ _)), by linarith [ht.1]⟩)) = |s - t| := by
        show tripodDist _ _ = _
        simp only [tripodDist, ↓reduceIte]
        rw [show r - s - (r - t) = -(s - t) by ring, abs_neg]
      rw [hd]
      refine compAngle_abs_sub ⟨hs.1, ht.1, fun hκ => ?_⟩
      have hM₂def : M₂ = Real.pi / (8 * Real.sqrt (max κ 1)) := if_pos hκ
      have hsq_eq : Real.sqrt (max κ 1) ≥ Real.sqrt κ := Real.sqrt_le_sqrt (le_max_left _ _)
      have hsq_pos : 0 < Real.sqrt (max κ 1) := Real.sqrt_pos.mpr (lt_of_lt_of_le hκ (le_max_left _ _))
      have hsum : s + t < Real.pi / (2 * Real.sqrt (max κ 1)) := by
        have hs' := hs.2.trans_le (min_le_right _ _)
        have ht' := ht.2.trans_le (min_le_right _ _)
        rw [hM₂def] at hs' ht'
        have hhalf : 2 * (Real.pi / (8 * Real.sqrt (max κ 1))) + 2 * (Real.pi / (8 * Real.sqrt (max κ 1))) =
            Real.pi / (2 * Real.sqrt (max κ 1)) := by ring
        linarith
      calc Real.sqrt κ * (s + t)
          ≤ Real.sqrt (max κ 1) * (s + t) := mul_le_mul_of_nonneg_right hsq_eq (by linarith [hs.1, ht.1])
        _ < Real.sqrt (max κ 1) * (Real.pi / (2 * Real.sqrt (max κ 1))) := mul_lt_mul_of_pos_left hsum hsq_pos
        _ = Real.pi / 2 := by field_simp
        _ < Real.pi := half_lt_self Real.pi_pos
    exact tendsto_const_on_Ioo (lt_min hr (by positivity)) hbound
  have hs2r : 2 * r ∈ Set.Ioo (0 : ℝ) (min ε (3 * r)) :=
    ⟨by positivity, lt_min (by linarith) (by linarith)⟩
  have hle := hU p hpU γ₁ γ₂ (3 * r) (3 * r) 0 hγ₁ hγ₂ hγ₁U hγ₂U hang (2 * r) hs2r (2 * r) hs2r
  have hγ₁2r : γ₁ (2 * r) = some (1, rIoc) := by
    dsimp only [γ₁, tripodPath, p, q₁]
    rw [if_neg (by decide : (0 : Fin 3) ≠ 1), if_neg (by linarith)]
    dsimp only [rayVal]
    rw [dif_neg (by simp [rIoc]; linarith)]
    congr 1; exact Prod.ext rfl (Subtype.ext (by simp [rIoc, min_eq_left (by linarith : 2 * r - r ≤ 1)]; ring))
  have hγ₂2r : γ₂ (2 * r) = some (2, rIoc) := by
    dsimp only [γ₂, tripodPath, p, q₂]
    rw [if_neg (by decide : (0 : Fin 3) ≠ 2), if_neg (by linarith)]
    dsimp only [rayVal]
    rw [dif_neg (by simp [rIoc]; linarith)]
    congr 1; exact Prod.ext rfl (Subtype.ext (by simp [rIoc, min_eq_left (by linarith : 2 * r - r ≤ 1)]; ring))
  have hd2r : dist (γ₁ (2 * r)) (γ₂ (2 * r)) = 2 * r := by
    rw [hγ₁2r, hγ₂2r]
    show tripodDist _ _ = _
    simp [tripodDist, rIoc]; ring
  rw [hd2r] at hle
  have hpos : 0 < compAngle κ (2 * r) (2 * r) (2 * r) := by
    refine compAngle_equilateral_pos hr fun hκ => ?_
    have hM₂def : M₂ = Real.pi / (8 * Real.sqrt (max κ 1)) := if_pos hκ
    have hsq_eq : Real.sqrt (max κ 1) ≥ Real.sqrt κ := Real.sqrt_le_sqrt (le_max_left _ _)
    have hsq_pos : 0 < Real.sqrt (max κ 1) := Real.sqrt_pos.mpr (lt_of_lt_of_le hκ (le_max_left _ _))
    calc Real.sqrt κ * (2 * r)
        ≤ Real.sqrt (max κ 1) * (2 * r) := mul_le_mul_of_nonneg_right hsq_eq (by linarith)
      _ ≤ Real.sqrt (max κ 1) * (2 * M₂) := mul_le_mul_of_nonneg_left (by linarith) hsq_pos.le
      _ = Real.pi / 4 := by rw [hM₂def]; field_simp; ring
      _ < Real.pi / 2 := by linarith [Real.pi_pos]
  linarith

end OMA.P_mo_511701

theorem OMA.solution : type_of% @OMA.S_mo_511701.main := by
  intro κ h
  letI := OMA.P_mo_511701.tripodMetric
  letI : CompactSpace OMA.P_mo_511701.Tripod := OMA.P_mo_511701.tripod_compact
  exact OMA.P_mo_511701.tripod_not_uniformLocalHingeComparison κ
    (h OMA.P_mo_511701.Tripod OMA.P_mo_511701.tripod_isGeodesicSpace
      (OMA.P_mo_511701.tripod_pointwiseHingeComparison κ))
