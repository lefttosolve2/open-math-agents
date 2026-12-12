import OMAStatements.S_mo_378894

/-!
Two residual reflections suffice because the objective only sees
the restriction of the transpose to a plane. On the unit diamond
the gain is at least one half. Rounding the reflection normals and
the input parameter therefore gives explicit two-sided norm bounds.
-/

noncomputable section

open OMA.S_mo_378894 Set Filter Topology NormedSpace
open scoped RealInnerProductSpace

namespace OMA.NormGrid

variable {m k : ℕ}

theorem axis_norm (i : Fin (m+2)) : ‖axis i‖ = 1 := by
  simp [axis, EuclideanSpace.single, PiLp.norm_single]

theorem axis_val (i j : Fin (m+2)) : axis i j = if j = i then 1 else 0 :=
  PiLp.single_apply 2 ℝ i 1 j

theorem a_ip (i : Fin (m+2)) (w : V m) : ⟪axis i, w⟫ = w i := by
  simp [axis, EuclideanSpace.inner_single_left]

theorem perp : ⟪(axis 0 : V m), axis 1⟫ = 0 := by
  simp [a_ip, axis_val]

theorem fixes {u w : V m} (h : ⟪w, u⟫ = 0) : mirror u w = w :=
  Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr h)

theorem finish_two {c d : V m} (H : Ortho m) (h : H c = axis 0)
    (hd : ‖d‖ = 1) (he : ⟪c,d⟫ = 0) :
    Rows c d (H.trans (mirror (H d - axis 1))) := by
  have hd' : ‖H d‖ = ‖(axis 1 : V m)‖ := by rw [H.norm_map, hd, axis_norm]
  have hf : ⟪(axis 0 : V m), H d - axis 1⟫ = 0 := by
    have e : ⟪(axis 0 : V m), H d⟫ = 0 :=
      (congrArg (fun a => ⟪a, H d⟫) h.symm).trans ((H.inner_map_map _ _).trans he)
    rw [inner_sub_right, perp, e, sub_zero]
  simp only [Rows, LinearIsometryEquiv.trans_apply, h]
  exact ⟨fixes hf, Submodule.reflection_sub hd'⟩

theorem start_rows {c d : V m} (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (he : ⟪c,d⟫ = 0) :
    Rows c d (start c d) :=
  finish_two (mirror (c - axis 0)) (Submodule.reflection_sub
    (hc.trans (axis_norm (m := m) 0).symm)) hd he

def Good (v : V m) : Prop := v 0 = 0 ∧ v 1 = 0 ∧ (v = 0 ∨ ‖v‖ = 1)

theorem keep {c d : V m} {U : Ortho m} (hU : Rows c d U) {w : V m}
    (hw : Good w) : Rows c d (U.trans (mirror w)) :=
  ⟨by change mirror w (U c) = _; rw [hU.1]; exact fixes ((a_ip _ w).trans hw.1),
   by change mirror w (U d) = _; rw [hU.2]; exact fixes ((a_ip _ w).trans hw.2.1)⟩

theorem good_normal {v : V m} (h : v 0 = 0) (h' : v 1 = 0) : Good (NormedSpace.normalize v) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [NormedSpace.normalize, h]
  · simp [NormedSpace.normalize, h']
  · by_cases hv : v = 0
    · exact Or.inl (by simp [hv])
    · exact Or.inr (norm_normalize hv)

theorem reflEq {K L : Submodule ℝ (V m)} [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (he : K = L) : K.reflection = L.reflection := by
  subst L
  rfl

theorem norm_mirror (v : V m) : mirror (NormedSpace.normalize v) = mirror v := by
  by_cases hv : v = 0
  · simp [hv]
  · have hu : IsUnit ‖v‖⁻¹ := isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv))
    apply reflEq
    unfold NormedSpace.normalize
    rw [Submodule.span_singleton_smul_eq hu]

theorem align {c d : V m} {U W : Ortho m} (hu : Rows c d U) (hw : Rows c d W)
    (x : V m) : ∃ v, Good v ∧ mirror v (U x) = W x ∧
      ∀ y, ⟪y, U x⟫ = ⟪y, W x⟫ → mirror v y = y := by
  have hd (z : V m) (i : Fin (m+2)) (hz : U z = axis i) (hz' : W z = axis i) :
      (U x - W x) i = 0 := by
    rw [← a_ip, inner_sub_right]
    exact sub_eq_zero.mpr (by
      calc
        _ = ⟪z, x⟫ := by rw [← hz, U.inner_map_map]
        _ = _ := by rw [← hz', W.inner_map_map])
  refine ⟨NormedSpace.normalize (U x - W x),
    good_normal (hd c 0 hu.1 hw.1) (hd d 1 hu.2 hw.2), ?_⟩
  rw [norm_mirror]
  exact ⟨Submodule.reflection_sub (by rw [U.norm_map, W.norm_map]),
    fun _ e => fixes (by rw [inner_sub_right, e, sub_self])⟩

theorem cover {c d : V m} (hs : Rows c d (start c d)) {U : Ortho m} (h : Rows c d U) :
    ∃ u v, Good u ∧ Good v ∧ ∀ x y, trial c d u v (plane m x y) = U (plane m x y) := by
  obtain ⟨u, hu, e, _⟩ := align hs h (axis 0)
  let T := (start c d).trans (mirror u)
  have he : T (axis 0) = U (axis 0) := e
  have hr : Rows c d T := keep hs hu
  obtain ⟨v, hv, e', H⟩ := align hr h (axis 1)
  have hp : mirror v (U (axis 0)) = U (axis 0) := by
    apply H
    rw [U.inner_map_map, ← he, T.inner_map_map]
  refine ⟨u, v, hu, hv, ?_⟩
  intro x y
  change mirror v (T (plane m x y)) = _
  simp only [plane, map_add, map_smul, he, e', hp]

theorem norm_one_le (x : V m) : ‖x‖ ≤ oneNorm x := by
  have he : ∑ i, x i • axis i = x := by
    ext j
    simp [axis_val]
  calc
    ‖x‖ = ‖∑ i, x i • axis i‖ := congrArg norm he.symm
    _ ≤ ∑ i, ‖x i • axis i‖ := norm_sum_le _ _
    _ = oneNorm x := by simp [oneNorm, norm_smul, axis_norm, Real.norm_eq_abs]

theorem one_le (v : V m) (r : ℝ) (h : ∀ i, |v i| ≤ r) :
    oneNorm v ≤ (m + 2 : ℝ) * r := by
  calc
    _ ≤ ∑ _ : Fin (m+2), r := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

theorem one_sub (v w : V m) :
    oneNorm v - oneNorm w ≤ (m + 2 : ℝ) * ‖v - w‖ := by
  have h : oneNorm v - oneNorm w ≤ oneNorm (v - w) := by
    unfold oneNorm
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => abs_sub_abs_le_abs_sub _ _
  apply h.trans
  apply one_le
  intro i
  simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (v - w) i)

theorem mass_smul (v : V m) (a : ℝ) : oneNorm (a • v) = |a| * oneNorm v := by
  simp [oneNorm, PiLp.smul_apply, abs_mul, Finset.mul_sum]

theorem plane_le (x y : ℝ) : ‖plane m x y‖ ≤ |x| + |y| :=
  (norm_add_le _ _).trans (by simp [norm_smul, axis_norm, Real.norm_eq_abs])

theorem diamond (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : |t| + abs (1 - |t|) = 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (abs_le.mpr ht))]
  ring

theorem gain_bounds (U : Ortho m) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    1/2 ≤ gain U t ∧ gain U t ≤ m + 2 := by
  let v := plane m t (1 - |t|)
  have h : ‖U v‖ = ‖v‖ := U.norm_map _
  have hx : |t| ≤ ‖v‖ := by
    simpa [v, plane, axis_val, PiLp.smul_apply, Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have hy : abs (1 - |t|) ≤ ‖v‖ := by
    simpa [v, plane, axis_val, PiLp.smul_apply, Real.norm_eq_abs] using PiLp.norm_apply_le v 1
  have hl : ‖v‖ ≤ 1 := (plane_le _ _).trans_eq (diamond t ht)
  change 1/2 ≤ oneNorm (U v) ∧ _
  refine ⟨le_trans ?_ (norm_one_le _), ?_⟩
  · linarith [diamond t ht]
  · change oneNorm (U v) ≤ _
    rw [← mul_one (m + 2 : ℝ)]
    refine one_le _ _ (fun i => ?_)
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (U v) i).trans (h.le.trans hl)

theorem good_le {v : V m} (h : Good v) : ‖v‖ ≤ 1 := by
  rcases h.2.2 with rfl | e
  · simp
  · exact e.le

theorem act {u : V m} (h : Good u) (x : V m) :
    mirror u x = x - (2 : ℝ) • (⟪u, x⟫ • u) := by
  rw [mirror, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  rcases h.2.2 with rfl | e
  · simp
  · simp [e, two_smul]

theorem act_diff {u v : V m} (hu : Good u) (hv : Good v) {x : V m} (hx : ‖x‖ ≤ 1) :
    ‖mirror u x - mirror v x‖ ≤ 4 * ‖u - v‖ := by
  have he : mirror u x - mirror v x =
      (2 : ℝ) • (⟪v - u, x⟫ • v + ⟪u, x⟫ • (v - u)) := by
    rw [act hu, act hv, inner_sub_left, sub_smul, smul_sub, smul_add]
    simp only [smul_sub]
    abel
  have h1 : ‖⟪v - u, x⟫ • v‖ ≤ ‖u - v‖ := by
    rw [norm_smul, norm_sub_rev u v]
    exact (mul_le_of_le_one_right (norm_nonneg _) (good_le hv)).trans
      ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx))
  have h2 : ‖⟪u, x⟫ • (v - u)‖ ≤ ‖u - v‖ := by
    rw [norm_smul, norm_sub_rev v u]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((norm_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans
        (good_le hu)))
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [norm_add_le (⟪v - u, x⟫ • v) (⟪u, x⟫ • (v - u))]

theorem trials_diff (c d : V m) {u v a b : V m} (hu : Good u) (hv : Good v)
    (ha : Good a) (hb : Good b) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    gain (trial c d u v) t - gain (trial c d a b) t ≤
      (m + 2 : ℝ) * (4 * ‖u - a‖ + 4 * ‖v - b‖) := by
  let x := start c d (plane m t (1 - |t|))
  have hx : ‖x‖ ≤ 1 := by
    unfold x
    rw [LinearIsometryEquiv.norm_map]
    exact (plane_le _ _).trans_eq (diamond _ ht)
  refine (one_sub _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change ‖mirror v (mirror u x) - mirror b (mirror a x)‖ ≤ _
  apply (norm_sub_le_norm_sub_add_norm_sub _ (mirror v (mirror a x)) _).trans
  refine add_le_add ?_ (act_diff hv hb (by rw [LinearIsometryEquiv.norm_map]; exact hx))
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  exact act_diff hu ha hx

theorem t_diff (U : Ortho m) (s t : ℝ) :
    gain U s - gain U t ≤ (m + 2 : ℝ) * (2 * |s-t|) := by
  refine (one_sub _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  have he : plane m s (1 - |s|) - plane m t (1 - |t|) =
      plane m (s-t) (|t|-|s|) := by
    unfold plane
    simp only [sub_smul]
    abel
  rw [he]
  apply (plane_le _ _).trans
  linarith [abs_abs_sub_abs_le_abs_sub t s, abs_sub_comm t s]

theorem step_pos (k : ℕ) : 0 < step k := by unfold step; positivity

theorem coord_mem (i : Digit k) : coord i ∈ Icc (-1 : ℝ) 1 := by
  have h : (i.val : ℝ) ≤ 2 * 2^k := by
    exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  have h' : (i.val : ℝ) / 2^k ≤ 2 := (div_le_iff₀ (by positivity)).mpr h
  have hp : 0 ≤ (i.val : ℝ) / 2^k := by positivity
  unfold coord
  exact ⟨by linarith, by linarith⟩

theorem snap (k : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∃ i : Digit k, |t - coord i| ≤ step k ∧ (t = 0 → coord i = 0) := by
  have hp : 0 < (2 : ℝ)^k := by positivity
  have hl : 0 ≤ (t+1) * 2^k := mul_nonneg (by linarith [ht.1]) hp.le
  let j := ⌊(t+1)*2^k⌋₊
  have hj : (j : ℝ) ≤ (t+1)*2^k := Nat.floor_le hl
  have hu : (j : ℝ) ≤ 2*2^k :=
    hj.trans (mul_le_mul_of_nonneg_right (by linarith [ht.2]) hp.le)
  have hju : j ≤ 2*2^k := by exact_mod_cast hu
  refine ⟨⟨j, Nat.lt_succ_of_le hju⟩, ?_, ?_⟩
  · change |t - ((j : ℝ) / 2^k - 1)| ≤ 1 / 2^k
    have he : (t+1)*2^k < (j : ℝ)+1 := Nat.lt_floor_add_one _
    rw [abs_le]
    constructor <;> field_simp <;> linarith
  · intro hz
    change (j : ℝ) / 2^k - 1 = 0
    have hj0 : j = 2^k := by
      unfold j
      rw [hz, zero_add, one_mul]
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.floor_natCast (R := ℝ) (2^k))
    rw [hj0]
    push_cast
    rw [div_self hp.ne', sub_self]

theorem dir_good (z : Code m k) : Good (direction z) := by
  apply good_normal <;> simp

theorem renorm {u : V m} (hu : ‖u‖ = 1) (x : V m) :
    ‖u - NormedSpace.normalize x‖ ≤ 2 * ‖u - x‖ := by
  have he : ‖x - NormedSpace.normalize x‖ ≤ ‖u - x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    have h : x - NormedSpace.normalize x = (1 - ‖x‖) • (-NormedSpace.normalize x) := by
      rw [sub_smul, one_smul, smul_neg, norm_smul_normalize]
      abel
    rw [h, norm_smul, norm_neg, norm_normalize hx, mul_one, ← hu]
    rw [Real.norm_eq_abs]
    exact abs_norm_sub_norm_le _ _
  linarith [norm_sub_le_norm_sub_add_norm_sub u x (NormedSpace.normalize x)]

theorem net (k : ℕ) {u : V m} (hu : Good u) :
    ∃ z : Code m k, ‖u - direction z‖ ≤ 2 * ((m + 2 : ℝ) * step k) := by
  have h (i : Fin (m+2)) : u i ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le u i).trans (good_le hu)
  choose z hz hz0 using fun i => snap k (h i)
  let x : V m := WithLp.toLp 2 fun i =>
    if i = 0 ∨ i = 1 then (0 : ℝ) else coord (z i)
  have eq (i : Fin (m+2)) : x i = coord (z i) := by
    change (if i = 0 ∨ i = 1 then (0 : ℝ) else coord (z i)) = coord (z i)
    split
    · rename_i hi
      symm
      apply hz0
      rcases hi with rfl | rfl
      · exact hu.1
      · exact hu.2.1
    · rfl
  have hb : ‖u - x‖ ≤ (m + 2 : ℝ) * step k := by
    apply (norm_one_le _).trans
    refine one_le _ _ (fun i => ?_)
    change |u i - x i| ≤ _
    rw [eq]
    exact hz i
  refine ⟨z, ?_⟩
  change ‖u - NormedSpace.normalize x‖ ≤ _
  rcases hu.2.2 with he | he
  · have hx : x = 0 := by
      ext i
      exact (eq i).trans (hz0 i (by rw [he]; rfl))
    rw [he, hx, normalize_zero_eq_zero, sub_zero, norm_zero]
    exact mul_nonneg (by norm_num) ((norm_nonneg _).trans hb)
  · exact (renorm he x).trans (mul_le_mul_of_nonneg_left hb (by norm_num))

abbrev arc := Icc (-1 : ℝ) 1

def score (U : Ortho m) : ℝ := sInf (gain U '' arc)

theorem worst (U : Ortho m) :
    ∃ t ∈ arc, gain U t = score U ∧ ∀ s ∈ arc, score U ≤ gain U s := by
  have h : Continuous (gain U) := by
    unfold gain oneNorm plane
    fun_prop
  obtain ⟨t, ht, he⟩ := isCompact_Icc.exists_isMinOn (show arc.Nonempty from
    ⟨0, by simp [arc]⟩) h.continuousOn
  have eg : gain U t = score U := by
    symm
    apply IsLeast.csInf_eq
    refine ⟨⟨t, ht, rfl⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact he hs
  exact ⟨t, ht, eg, fun s hs => eg.ge.trans (he hs)⟩

theorem above (U : Ortho m) : 1/2 ≤ score U := by
  obtain ⟨t, ht, e, _⟩ := worst U
  exact (gain_bounds U ht).1.trans_eq e

def allowed (m : ℕ) : Set (V m) := {v | Good v}

theorem allowed_compact (m : ℕ) : IsCompact (allowed m) := by
  have he : allowed m = ({v : V m | v 0 = 0} ∩ {v : V m | v 1 = 0}) ∩
      ({0} ∪ Metric.sphere 0 1) := by
    ext v
    simp only [allowed, Good, mem_inter_iff, mem_ofPred_eq, mem_union, mem_singleton_iff,
      Metric.mem_sphere, dist_zero_right, and_assoc]
  rw [he, inter_comm]
  apply IsCompact.inter_right (isCompact_singleton.union (isCompact_sphere _ _))
  exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)

theorem difference (c d : V m) {u v a b : V m} (hu : Good u) (hv : Good v)
    (ha : Good a) (hb : Good b) :
    score (trial c d u v) - score (trial c d a b) ≤
      (m + 2 : ℝ) * (4 * ‖u - a‖ + 4 * ‖v - b‖) := by
  obtain ⟨t, ht, e, _⟩ := worst (trial c d a b)
  obtain ⟨_, _, _, h⟩ := worst (trial c d u v)
  rw [← e]
  exact (sub_le_sub (h t ht) le_rfl).trans (trials_diff c d hu hv ha hb ht)

theorem abstract_best (f : V m × V m → ℝ)
    (bound : ∀ (p q : V m × V m), Good p.1 → Good p.2 → Good q.1 → Good q.2 →
      f p - f q ≤ (m + 2 : ℝ) * (4 * ‖p.1 - q.1‖ + 4 * ‖p.2 - q.2‖)) :
    ∃ u v, Good u ∧ Good v ∧ ∀ a b, Good a → Good b → f (a,b) ≤ f (u,v) := by
  let S := (allowed m) ×ˢ (allowed m)
  let L : NNReal := ⟨8 * (m + 2 : ℝ), by positivity⟩
  have aux (p q : V m × V m) (hp : p ∈ S) (hq : q ∈ S) :
      f p - f q ≤ (L : ℝ) * dist p q := by
    apply (bound p q hp.1 hp.2 hq.1 hq.2).trans
    change _ ≤ 8 * (m + 2 : ℝ) * dist p q
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, mul_comm 8, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖,
      le_max_right ‖p.1 - q.1‖ ‖p.2 - q.2‖]
  have hl : LipschitzOnWith L f S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [Real.dist_eq, abs_le]
    have hr := aux q p hq hp
    rw [dist_comm] at hr
    exact ⟨by linarith, aux p q hp hq⟩
  have h0 : (0 : V m) ∈ allowed m := ⟨rfl, rfl, Or.inl rfl⟩
  have hc : IsCompact S := (allowed_compact m).prod (allowed_compact m)
  obtain ⟨p, hp, h⟩ := hc.exists_isMaxOn
    (show S.Nonempty from ⟨(0,0), h0, h0⟩) hl.continuousOn
  exact ⟨p.1, p.2, hp.1, hp.2, fun a b ha hb => h (show (a,b) ∈ S from ⟨ha,hb⟩)⟩

theorem best (c d : V m) :
    ∃ u v, Good u ∧ Good v ∧ ∀ a b, Good a → Good b →
      score (trial c d a b) ≤ score (trial c d u v) :=
  abstract_best (fun p : V m × V m => score (trial c d p.1 p.2))
    (fun _ _ => difference c d)

theorem plane_scale (r x y : ℝ) :
    plane m (r*x) (r*y) = r • plane m x y := by
  unfold plane
  rw [smul_add, smul_smul, smul_smul]

theorem lower_pos (U : Ortho m) (x y : ℝ) (hy : 0 ≤ y) :
    score U * (|x| + |y|) ≤ oneNorm (U (plane m x y)) := by
  let r := |x| + |y|
  by_cases hr : 0 < r
  · let t := x / r
    have ht : t ∈ arc := abs_le.mp (by
      rw [show t = x/r from rfl, abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul]
      exact le_add_of_nonneg_right (abs_nonneg _))
    obtain ⟨_, _, _, hl⟩ := worst U
    have hx' : r*t = x := mul_div_cancel₀ _ hr.ne'
    have hy' : r * (1 - |t|) = y := by
      rw [mul_sub, mul_one, ← abs_of_pos hr, ← abs_mul, hx', abs_of_pos hr]
      unfold r
      rw [abs_of_nonneg hy, add_sub_cancel_left]
    have h : plane m x y = r • plane m t (1 - |t|) := by
      rw [← plane_scale, hx', hy']
    rw [h, map_smul, mass_smul, abs_of_pos hr, mul_comm (score U)]
    exact mul_le_mul_of_nonneg_left (hl t ht) hr.le
  · have hz : |x| + |y| = 0 := le_antisymm (le_of_not_gt hr) (by positivity)
    rw [hz, mul_zero]
    exact (norm_nonneg _).trans (norm_one_le _)

theorem lower (U : Ortho m) (x y : ℝ) :
    score U * (|x| + |y|) ≤ oneNorm (U (plane m x y)) := by
  rcases le_total 0 y with h | h
  · exact lower_pos U x y h
  have hp : plane m (-x) (-y) = (-1 : ℝ) • plane m x y := by
    rw [← plane_scale, neg_one_mul, neg_one_mul]
  simpa only [hp, map_smul, mass_smul, abs_neg, abs_one, one_mul] using
    lower_pos U (-x) (-y) (neg_nonneg.mpr h)

theorem optimal_score {c d : V m} {U : Ortho m} (hU : Rows c d U)
    (hmax : ∀ W, Rows c d W → score W ≤ score U) : Optimal c d (score U)⁻¹ := by
  have hp : 0 < score U := lt_of_lt_of_le (by norm_num) (above U)
  constructor
  · refine ⟨U, hU, ?_⟩
    intro x y he
    rw [← one_div, le_div_iff₀ hp, mul_comm]
    exact (lower U x y).trans he
  intro W hw
  obtain ⟨t, ht, e, _⟩ := worst W
  let r := (score U)⁻¹
  have hr : 0 < r := inv_pos.mpr hp
  refine ⟨r*t, r*(1 - |t|), ?_, ?_⟩
  · rw [plane_scale, map_smul, mass_smul, abs_of_pos hr]
    change (score U)⁻¹ * gain W t ≤ _
    rw [e, inv_mul_le_iff₀ hp, mul_one]
    exact hmax W hw
  · rw [abs_mul, abs_mul, abs_of_pos hr, ← mul_add, diamond t ht, mul_one]

theorem score_eq {U W : Ortho m} (h : ∀ x y, U (plane m x y) = W (plane m x y)) :
    score U = score W := by
  have e : gain U = gain W := by
    funext s
    rw [gain, gain, h]
  rw [score, score, e]

def sample (k : ℕ) (U : Ortho m) : ℝ := ⨅ j : Digit k, gain U (coord j)

theorem sample_bounds (k : ℕ) (U : Ortho m) :
    score U ≤ sample k U ∧ sample k U ≤ score U + (m + 2 : ℝ) * (2 * step k) := by
  obtain ⟨t, ht, he, hl⟩ := worst U
  refine ⟨le_ciInf (fun j => hl _ (coord_mem j)), ?_⟩
  obtain ⟨i, hi, _⟩ := snap k ht
  unfold sample
  refine ciInf_le_of_le (Set.finite_range _).bddBelow i ?_
  rw [← he]
  have hh := t_diff U (coord i) t
  rw [abs_sub_comm] at hh
  linarith [mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ (m+2:ℝ))]

def search (k : ℕ) (c d : V m) : ℝ :=
  ⨆ z : Code m k × Code m k, sample k (trial c d (direction z.1) (direction z.2))

theorem search_lower (k : ℕ) (c d : V m) (z w : Code m k) :
    score (trial c d (direction z) (direction w)) ≤ search k c d := by
  unfold search
  exact le_ciSup_of_le (Set.finite_range _).bddAbove (z,w) (sample_bounds k _).1

theorem truncation {u v c d : V m} (hu : Good u) (hv : Good v)
    (hb : ∀ a b, Good a → Good b → score (trial c d a b) ≤ score (trial c d u v))
    (k : ℕ) :
    1/2 ≤ search k c d ∧
    |search k c d - score (trial c d u v)| ≤ 16 * (m + 2 : ℝ)^2 * step k := by
  obtain ⟨z, hz⟩ := net k hu
  obtain ⟨w, hw⟩ := net k hv
  have e := search_lower k c d z w
  have hp : 0 ≤ (m + 2 : ℝ) := by positivity
  refine ⟨(above _).trans e, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := difference c d hu hv (dir_good z) (dir_good w)
    have hw' := mul_le_mul_of_nonneg_left hw hp
    have hz' := mul_le_mul_of_nonneg_left hz hp
    linarith
  · have hs : search k c d ≤ score (trial c d u v) + (m + 2 : ℝ) * (2 * step k) := by
      refine ciSup_le ?_
      intro p
      exact (sample_bounds _ _).2.trans
        (add_le_add (hb _ _ (dir_good p.1) (dir_good p.2)) le_rfl)
    have h2 : (m + 2 : ℝ) * 2 ≤ 16 * (m + 2 : ℝ)^2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    linarith [mul_le_mul_of_nonneg_right h2 (step_pos k).le]

theorem inverse_err {x y R : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) (h : |x - y| ≤ R) :
    |x⁻¹ - y⁻¹| ≤ 4 * R := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have he : x⁻¹ - y⁻¹ = (y-x)/(x*y) := by field_simp
  rw [he, abs_div, abs_of_pos (mul_pos hx' hy'), abs_sub_comm, div_le_iff₀ (mul_pos hx' hy')]
  have a : 1/4 ≤ x*y := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have b := mul_le_mul_of_nonneg_left a ((abs_nonneg _).trans h)
  linarith

theorem series {a : ℕ → ℝ} {r C : ℝ} (h : ∀ k, |a k - r| ≤ C * step k) :
    HasSum (fun k => a (k+1) - a k) (r - a 0) := by
  let f k := a k - r
  have hs : Summable f := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left C) ?_
    intro k
    simpa [Real.norm_eq_abs, f, step, div_pow] using h k
  have ht : Summable (fun k => f (k+1)) := (summable_nat_add_iff 1).mpr hs
  have e : (∑' k, f (k+1)) - ∑' k, f k = r - a 0 := by
    rw [hs.tsum_eq_zero_add]
    dsimp [f]
    ring
  have he := ht.hasSum.sub hs.hasSum
  rw [e] at he
  simpa only [f, sub_sub_sub_cancel_right] using he

end OMA.NormGrid

open OMA.NormGrid

theorem OMA.solution : type_of% @OMA.S_mo_378894.main := by
  intro m c d hc hd he
  have hs := start_rows hc hd he
  obtain ⟨u, v, hu, hv, hb⟩ := best c d
  let U := trial c d u v
  have hr : Rows c d U := keep (keep hs hu) hv
  have hmax : ∀ W, Rows c d W → score W ≤ score U := by
    intro W hw
    obtain ⟨a, b, ha, hb', e⟩ := cover hs hw
    exact (score_eq e).ge.trans (hb a b ha hb')
  have bound (k : ℕ) : |approx c d k - (score U)⁻¹| ≤ 64 * (m + 2 : ℝ)^2 * step k := by
    obtain ⟨hl, ht⟩ := truncation hu hv hb k
    change |(search k c d)⁻¹ - (score U)⁻¹| ≤ _
    exact (inverse_err hl (above U) ht).trans (by linarith)
  exact ⟨fun k z w => keep (keep hs (dir_good z)) (dir_good w),
    _, optimal_score hr hmax, bound, series bound⟩

end
