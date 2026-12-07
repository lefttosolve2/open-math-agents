import OMAStatements.S_mo_215592
/- References:
Anton Petrunin, answer to If all balls around fixed basepoints are isometric, are the spaces as well (length spaces)?, 2015, https://mathoverflow.net/a/215639 (earlier counterexample sketch).
-/

-- Problem: mo-215592 (statement written in this run, statements/mo-215592.lean)
-- Credit: @julianibarz

namespace Wedge215592

private abbrev Ambient := ℝ × ℝ × ℝ

-- The cones are graphs in the ambient space with the max metric.
private def wedge (b : Bool) : Set Ambient :=
  {p | p.2.2 = p.1 / 2 - p.2.1 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧
    (if b then p.2.1 ≤ p.1 else p.1 ≤ p.2.1)}

private abbrev Wedge (b : Bool) := ↥(wedge b)

private theorem coords {b : Bool} (p : Wedge b) :
    p.val.2.2 = p.val.1 / 2 - p.val.2.1 ∧ 0 ≤ p.val.1 ∧ 0 ≤ p.val.2.1 ∧
      (if b then p.val.2.1 ≤ p.val.1 else p.val.1 ≤ p.val.2.1) :=
  p.property

private noncomputable def point (b : Bool) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : if b then y ≤ x else x ≤ y) : Wedge b :=
  ⟨(x, y, x / 2 - y), rfl, hx, hy, h⟩

private def origin (b : Bool) : Wedge b :=
  ⟨0, by cases b <;> norm_num [wedge]⟩

private theorem closed_wedge (b : Bool) : IsClosed (wedge b) := by
  have cx : Continuous (fun p : Ambient => p.1) := continuous_fst
  have cy : Continuous (fun p : Ambient => p.2.1) := continuous_snd.fst
  have cz : Continuous (fun p : Ambient => p.2.2) := continuous_snd.snd
  have he := isClosed_eq cz ((cx.div_const 2).sub cy)
  have hx := isClosed_le (continuous_const (y := (0 : ℝ))) cx
  have hy := isClosed_le (continuous_const (y := (0 : ℝ))) cy
  cases b
  · exact he.inter (hx.inter (hy.inter (isClosed_le cx cy)))
  · exact he.inter (hx.inter (hy.inter (isClosed_le cy cx)))

private theorem convex_wedge (s : Bool) : Convex ℝ (wedge s) := by
  intro p hp q hq a b ha hb _
  have hp' := coords (⟨p, hp⟩ : Wedge s)
  have hq' := coords (⟨q, hq⟩ : Wedge s)
  rcases hp' with ⟨hpz, hpx, hpy, hpord⟩
  rcases hq' with ⟨hqz, hqx, hqy, hqord⟩
  change (a • p + b • q).2.2 = _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, add_nonneg (mul_nonneg ha hpx) (mul_nonneg hb hqx),
    add_nonneg (mul_nonneg ha hpy) (mul_nonneg hb hqy), ?_⟩
  · change p.2.2 = p.1 / 2 - p.2.1 at hpz
    change q.2.2 = q.1 / 2 - q.2.1 at hqz
    change a * p.2.2 + b * q.2.2 = (a * p.1 + b * q.1) / 2 - (a * p.2.1 + b * q.2.1)
    rw [hpz, hqz]
    ring
  · cases s <;> exact add_le_add (mul_le_mul_of_nonneg_left hpord ha)
      (mul_le_mul_of_nonneg_left hqord hb)

private theorem dist_le_coords {p q : Ambient} {r : ℝ} : dist p q ≤ r ↔
    |p.1 - q.1| ≤ r ∧ |p.2.1 - q.2.1| ≤ r ∧ |p.2.2 - q.2.2| ≤ r := by
  rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff]
  rfl

private theorem radial_false (p : Wedge false) : dist p (origin false) = p.val.2.1 := by
  obtain ⟨hz, hx, hy, hxy⟩ := coords p
  change p.val.1 ≤ p.val.2.1 at hxy
  change dist p.val (0 : Ambient) = _
  apply le_antisymm
  · rw [dist_le_coords]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, abs_le]
    exact ⟨⟨by linarith, hxy⟩, ⟨by linarith, le_rfl⟩, ⟨by linarith, by linarith⟩⟩
  · have h := (dist_le_coords.mp (le_refl (dist p.val (0 : Ambient)))).2.1
    simpa [abs_of_nonneg hy] using h

private theorem radial_true (p : Wedge true) : dist p (origin true) = p.val.1 := by
  obtain ⟨hz, hx, hy, hyx⟩ := coords p
  change p.val.2.1 ≤ p.val.1 at hyx
  change dist p.val (0 : Ambient) = _
  apply le_antisymm
  · rw [dist_le_coords]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, abs_le]
    exact ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, hyx⟩, ⟨by linarith, by linarith⟩⟩
  · have h := (dist_le_coords.mp (le_refl (dist p.val (0 : Ambient)))).1
    simpa [abs_of_nonneg hx] using h

-- Reflection through the center of the square of side length r in the graph coordinates.
private noncomputable def reflection (r : ℝ) (p : Ambient) : Ambient :=
  (r - p.1, r - p.2.1, -r / 2 - p.2.2)

private theorem reflection_twice (r : ℝ) (p : Ambient) :
    reflection r (reflection r p) = p := by
  rcases p with ⟨x, y, z⟩
  simp [reflection]

private theorem reflection_dist (r : ℝ) (p q : Ambient) :
    dist (reflection r p) (reflection r q) = dist p q := by
  simp only [Prod.dist_eq, reflection, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]

private noncomputable def toTrue (r : ℝ) (p : Metric.closedBall (origin false) r) :
    Metric.closedBall (origin true) r := by
  refine ⟨⟨reflection r p.val.val, ?_⟩, Metric.mem_closedBall.mpr ?_⟩
  · obtain ⟨hz, hx, hy, hxy⟩ := coords p.val
    change p.val.val.1 ≤ p.val.val.2.1 at hxy
    have hr := Metric.mem_closedBall.mp p.property
    rw [radial_false] at hr
    exact ⟨by dsimp [reflection]; linarith, by dsimp [reflection]; linarith,
      by dsimp [reflection]; linarith, by dsimp [reflection]; linarith⟩
  · rw [radial_true]
    change r - p.val.val.1 ≤ r
    have hx := (coords p.val).2.1
    linarith

private noncomputable def toFalse (r : ℝ) (p : Metric.closedBall (origin true) r) :
    Metric.closedBall (origin false) r := by
  refine ⟨⟨reflection r p.val.val, ?_⟩, Metric.mem_closedBall.mpr ?_⟩
  · obtain ⟨hz, hx, hy, hyx⟩ := coords p.val
    change p.val.val.2.1 ≤ p.val.val.1 at hyx
    have hr := Metric.mem_closedBall.mp p.property
    rw [radial_true] at hr
    exact ⟨by dsimp [reflection]; linarith, by dsimp [reflection]; linarith,
      by dsimp [reflection]; linarith, by dsimp [reflection]; linarith⟩
  · rw [radial_false]
    change r - p.val.val.2.1 ≤ r
    have hy := (coords p.val).2.2.1
    linarith

private noncomputable def isometricBall (r : ℝ) :
    Metric.closedBall (origin false) r ≃ᵢ Metric.closedBall (origin true) r where
  toEquiv :=
    { toFun := toTrue r
      invFun := toFalse r
      left_inv := fun p => Subtype.ext (Subtype.ext (reflection_twice r p.val.val))
      right_inv := fun p => Subtype.ext (Subtype.ext (reflection_twice r p.val.val)) }
  isometry_toFun := Isometry.of_dist_eq (fun p q => reflection_dist r p.val.val q.val.val)


private theorem convex_length {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) : OMA.S_mo_215592.IsLengthSpace S := by
  intro p q ε hε
  let γ : unitInterval → S := fun t =>
    ⟨AffineMap.lineMap p.val q.val t.val, hS.lineMap_mem p.property q.property t.property⟩
  have hdist (s t : unitInterval) :
      dist (γ s) (γ t) = |s.val - t.val| * dist p q := by
    change dist (AffineMap.lineMap p.val q.val s.val)
      (AffineMap.lineMap p.val q.val t.val) = _
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, dist_eq_norm]
    rw [show s.val • (q.val - p.val) + p.val - (t.val • (q.val - p.val) + p.val) =
        (s.val - t.val) • (q.val - p.val) by module, norm_smul, Real.norm_eq_abs]
    rw [norm_sub_rev, Subtype.dist_eq, dist_eq_norm]
  have hcont : Continuous γ := by
    apply (LipschitzWith.of_dist_le_mul (K := (dist p q).toNNReal) ?_).continuous
    intro s t
    rw [hdist, Real.coe_toNNReal _ dist_nonneg, mul_comm]
    rfl
  refine ⟨γ, hcont, Subtype.ext (AffineMap.lineMap_apply_zero _ _),
    Subtype.ext (AffineMap.lineMap_apply_one _ _), ?_⟩
  apply le_trans _ (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hε.le))
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n, f⟩
  let a : ℕ → ℝ := fun i => (f.val i).val
  have ha : Monotone a := fun i j hij => f.property.1 hij
  have hd (i : ℕ) : edist (γ (f.val (i + 1))) (γ (f.val i)) =
      ENNReal.ofReal ((a (i + 1) - a i) * dist p q) := by
    rw [edist_dist, hdist, abs_of_nonneg (sub_nonneg.mpr (ha (Nat.le_succ i)))]
  simp only [hd]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · rw [← Finset.sum_mul, Finset.sum_range_sub]
    apply ENNReal.ofReal_le_ofReal
    calc
      (a n - a 0) * dist p q ≤ 1 * dist p q :=
        mul_le_mul_of_nonneg_right
          (sub_le_self _ (unitInterval.nonneg (f.val 0)) |>.trans
            (unitInterval.le_one (f.val n))) dist_nonneg
      _ = dist p q := one_mul _
  · intro i _
    exact mul_nonneg (sub_nonneg.mpr (ha (Nat.le_succ i))) dist_nonneg


universe u

private def liftIso (A : Type) [MetricSpace A] : ULift.{u} A ≃ᵢ A :=
  ⟨Equiv.ulift, fun _ _ => rfl⟩

private def ballIso {A B : Type*} [MetricSpace A] [MetricSpace B]
    (e : A ≃ᵢ B) (p : A) (r : ℝ) : Metric.closedBall p r ≃ᵢ Metric.closedBall (e p) r where
  toEquiv :=
    { toFun := fun q => ⟨e q.val, Metric.mem_closedBall.mpr (by
        rw [e.dist_eq]
        exact Metric.mem_closedBall.mp q.property)⟩
      invFun := fun q => ⟨e.symm q.val, Metric.mem_closedBall.mpr (by
        rw [← e.dist_eq (e.symm q.val) p, e.apply_symm_apply]
        exact Metric.mem_closedBall.mp q.property)⟩
      left_inv := fun q => Subtype.ext (e.symm_apply_apply q.val)
      right_inv := fun q => Subtype.ext (e.apply_symm_apply q.val) }
  isometry_toFun := Isometry.of_dist_eq (fun q s => e.dist_eq q.val s.val)

private theorem proper_of_iso {A B : Type*} [MetricSpace A] [MetricSpace B] [ProperSpace B]
    (e : A ≃ᵢ B) : ProperSpace A where
  isCompact_closedBall p r := by
    have he := e.symm.image_closedBall (e p) r
    rw [e.symm_apply_apply] at he
    rw [← he]
    exact (isCompact_closedBall (e p) r).image e.symm.continuous

private theorem length_of_iso {A B : Type*} [MetricSpace A] [MetricSpace B]
    (e : A ≃ᵢ B) (hB : OMA.S_mo_215592.IsLengthSpace B) : OMA.S_mo_215592.IsLengthSpace A := by
  intro p q ε hε
  obtain ⟨γ, hγ, h0, h1, hlength⟩ := hB (e p) (e q) ε hε
  refine ⟨fun t => e.symm (γ t), e.symm.isometry.continuous.comp hγ, ?_, ?_, ?_⟩
  · change e.symm (γ 0) = p
    rw [h0, e.symm_apply_apply]
  · change e.symm (γ 1) = q
    rw [h1, e.symm_apply_apply]
  have he : eVariationOn (fun t => e.symm (γ t)) Set.univ = eVariationOn γ Set.univ := by
    simp only [eVariationOn, e.symm.edist_eq]
  rwa [he, ← e.dist_eq p q]


-- This property forces a global isometry to match the origins.
private def RadiallyBounded {A : Type*} [MetricSpace A] (p : A) : Prop :=
  ∀ a b : A, dist a p = dist b p → dist a b ≤ dist a p

private theorem radiallyBounded_origin : RadiallyBounded (origin false) := by
  intro p q he
  rw [radial_false, radial_false] at he
  rw [radial_false]
  obtain ⟨hpz, hpx, hpy, hpo⟩ := coords p
  obtain ⟨hqz, hqx, hqy, hqo⟩ := coords q
  change p.val.1 ≤ p.val.2.1 at hpo
  change q.val.1 ≤ q.val.2.1 at hqo
  rw [Subtype.dist_eq, dist_le_coords, abs_le, abs_le, abs_le]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

private theorem value_injective {b : Bool} {p q : Wedge b}
    (hx : p.val.1 = q.val.1) (hy : p.val.2.1 = q.val.2.1) : p = q := by
  apply Subtype.ext
  refine Prod.ext hx (Prod.ext hy ?_)
  rw [(coords p).1, (coords q).1, hx, hy]

private theorem radiallyBounded_true {p : Wedge true} (h : RadiallyBounded p) :
    p = origin true := by
  obtain ⟨hz, hx, hy, hyx⟩ := coords p
  change p.val.2.1 ≤ p.val.1 at hyx
  let q : Wedge true := point true (2 * p.val.1) (2 * p.val.2.1)
    (by linarith) (by linarith) (by change 2 * p.val.2.1 ≤ 2 * p.val.1; linarith)
  have hqp : dist q p = dist p (origin true) := by
    change dist q.val p.val = dist p.val (0 : Ambient)
    rw [dist_eq_norm, dist_eq_norm, sub_zero]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change 2 * p.val.1 - p.val.1 = p.val.1
      ring
    · change 2 * p.val.2.1 - p.val.2.1 = p.val.2.1
      ring
    · change 2 * p.val.1 / 2 - 2 * p.val.2.1 - p.val.2.2 = p.val.2.2
      linarith
  have hb := h q (origin true) (hqp.trans (dist_comm _ _))
  rw [radial_true q, hqp, radial_true p] at hb
  change 2 * p.val.1 ≤ p.val.1 at hb
  apply value_injective
  · change p.val.1 = 0
    linarith
  · change p.val.2.1 = 0
    linarith

-- At distance one this means that any two metric midpoints agree.
private def UniqueHalf {A : Type*} [MetricSpace A] (p q : A) : Prop :=
  ∀ ⦃m n : A⦄, dist m p ≤ 1 / 2 → dist m q ≤ 1 / 2 →
    dist n p ≤ 1 / 2 → dist n q ≤ 1 / 2 → m = n

private theorem isometry_uniqueHalf {A B : Type*} [MetricSpace A] [MetricSpace B]
    (e : A ≃ᵢ B) {p q : A} (h : UniqueHalf p q) : UniqueHalf (e p) (e q) := by
  intro m n hmp hmq hnp hnq
  have hd (y : B) (x : A) : dist (e.symm y) x = dist y (e x) := by
    simpa only [e.symm_apply_apply] using e.symm.dist_eq y (e x)
  exact e.symm.injective (h ((hd m p).le.trans hmp) ((hd m q).le.trans hmq)
    ((hd n p).le.trans hnp) ((hd n q).le.trans hnq))

private noncomputable def leftTip : Wedge false :=
  point false 0 1 (by norm_num) (by norm_num) (by norm_num)

private noncomputable def rightTip : Wedge false :=
  point false 1 1 (by norm_num) (by norm_num) (by norm_num)

private theorem left_unique : UniqueHalf (origin false) leftTip := by
  have fixed (m : Wedge false) (hm : dist m (origin false) ≤ 1 / 2)
      (ht : dist m leftTip ≤ 1 / 2) : m.val.1 = 0 ∧ m.val.2.1 = 1 / 2 := by
    rw [radial_false] at hm
    rw [Subtype.dist_eq, dist_le_coords] at ht
    have hy := (abs_le.mp ht.2.1).1
    have hz := (abs_le.mp ht.2.2).2
    change -(1 / 2) ≤ m.val.2.1 - 1 at hy
    change m.val.2.2 - (0 / 2 - 1) ≤ 1 / 2 at hz
    have hc := coords m
    exact ⟨by linarith [hc.1, hc.2.1], by linarith⟩
  intro m n hm ht hn hu
  obtain ⟨hmx, hmy⟩ := fixed m hm ht
  obtain ⟨hnx, hny⟩ := fixed n hn hu
  exact value_injective (hmx.trans hnx.symm) (hmy.trans hny.symm)

private theorem right_unique : UniqueHalf (origin false) rightTip := by
  have fixed (m : Wedge false) (hm : dist m (origin false) ≤ 1 / 2)
      (ht : dist m rightTip ≤ 1 / 2) : m.val.1 = 1 / 2 ∧ m.val.2.1 = 1 / 2 := by
    rw [radial_false] at hm
    rw [Subtype.dist_eq, dist_le_coords] at ht
    have hx := (abs_le.mp ht.1).1
    change -(1 / 2) ≤ m.val.1 - 1 at hx
    have ho := (coords m).2.2.2
    change m.val.1 ≤ m.val.2.1 at ho
    exact ⟨by linarith, by linarith⟩
  intro m n hm ht hn hu
  obtain ⟨hmx, hmy⟩ := fixed m hm ht
  obtain ⟨hnx, hny⟩ := fixed n hn hu
  exact value_injective (hmx.trans hnx.symm) (hmy.trans hny.symm)

private theorem true_tip_coords (q : Wedge true) (h : dist q (origin true) = 1)
    (hu : UniqueHalf (origin true) q) : q.val.1 = 1 ∧ q.val.2.1 = 1 := by
  rw [radial_true] at h
  obtain ⟨hz, _, hy, hyx⟩ := coords q
  change q.val.2.1 ≤ q.val.1 at hyx
  let y := q.val.2.1
  let m : Wedge true := point true (1 / 2) (y / 2)
    (by norm_num) (by dsimp [y]; linarith) (by change y / 2 ≤ 1 / 2; dsimp [y]; linarith)
  let n : Wedge true := point true (1 / 2) ((y + 1) / 4)
    (by norm_num) (by dsimp [y]; linarith)
    (by change (y + 1) / 4 ≤ 1 / 2; dsimp [y]; linarith)
  have hm : dist m (origin true) ≤ 1 / 2 := by rw [radial_true]; exact le_rfl
  have hn : dist n (origin true) ≤ 1 / 2 := by rw [radial_true]; exact le_rfl
  have hmq : dist m q ≤ 1 / 2 := by
    rw [Subtype.dist_eq, dist_le_coords, abs_le, abs_le, abs_le]
    dsimp [m, point, y]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩
  have hnq : dist n q ≤ 1 / 2 := by
    rw [Subtype.dist_eq, dist_le_coords, abs_le, abs_le, abs_le]
    dsimp [n, point, y]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩
  have he := congrArg (fun p : Wedge true => p.val.2.1) (hu hm hmq hn hnq)
  change q.val.2.1 / 2 = (q.val.2.1 + 1) / 4 at he
  exact ⟨h, by linarith⟩

private theorem no_global_isometry (e : Wedge false ≃ᵢ Wedge true) : False := by
  have h0 : e (origin false) = origin true := by
    apply radiallyBounded_true
    intro a b hab
    obtain ⟨u, rfl⟩ := e.surjective a
    obtain ⟨v, rfl⟩ := e.surjective b
    simpa only [e.dist_eq] using
      radiallyBounded_origin u v (by simpa only [e.dist_eq] using hab)
  have unitDist (q : Wedge false) (hq : dist q (origin false) = 1) :
      dist (e q) (origin true) = 1 := by
    rw [← h0, e.dist_eq, hq]
  have half (q : Wedge false) (hq : UniqueHalf (origin false) q) :
      UniqueHalf (origin true) (e q) := h0 ▸ isometry_uniqueHalf e hq
  obtain ⟨hlx, hly⟩ := true_tip_coords (e leftTip) (unitDist _ (radial_false _))
    (half _ left_unique)
  obtain ⟨hrx, hry⟩ := true_tip_coords (e rightTip) (unitDist _ (radial_false _))
    (half _ right_unique)
  have he := e.injective (value_injective (hlx.trans hrx.symm) (hly.trans hry.symm))
  have hz := congrArg (fun p : Wedge false => p.val.1) he
  change (0 : ℝ) = 1 at hz
  exact zero_ne_one hz

end Wedge215592

open Wedge215592

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215592.main) := by
  intro h
  let X := ULift (Wedge false)
  let Y := ULift (Wedge true)
  -- Fix the universe of the two lifts using the quantified types of h.
  have hXY := @h X Y
  let eX : X ≃ᵢ Wedge false := liftIso _
  let eY : Y ≃ᵢ Wedge true := liftIso _
  let _ : ProperSpace (Wedge false) := ProperSpace.of_isClosed (closed_wedge false)
  let _ : ProperSpace (Wedge true) := ProperSpace.of_isClosed (closed_wedge true)
  let _ : ProperSpace X := proper_of_iso eX
  let _ : ProperSpace Y := proper_of_iso eY
  let x := eX.symm (origin false)
  let y := eY.symm (origin true)
  have hb (r : ℝ) (_ : 0 < r) : Nonempty (Metric.closedBall x r ≃ᵢ Metric.closedBall y r) := by
    have ex := ballIso eX x r
    have ey := ballIso eY y r
    have hx : eX x = origin false := eX.apply_symm_apply _
    have hy : eY y = origin true := eY.apply_symm_apply _
    rw [hx] at ex
    rw [hy] at ey
    exact ⟨(ex.trans (isometricBall r)).trans ey.symm⟩
  obtain ⟨e⟩ := h X Y x y (length_of_iso eX (convex_length (convex_wedge false)))
    (length_of_iso eY (convex_length (convex_wedge true))) hb
  exact no_global_isometry ((eX.symm.trans e).trans eY)
