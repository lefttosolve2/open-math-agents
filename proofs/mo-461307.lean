import OMAStatements.S_mo_461307

open OMA.S_mo_461307
open Set

namespace OMA.P_mo_461307

private noncomputable def height : ℝ := (Real.exp 1 - 2) / 2

private lemma height_pos : 0 < height := by
  unfold height
  linarith [Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero]

private lemma total_eq : height + 2 + height = Real.exp 1 := by
  unfold height
  ring

private noncomputable def path (t : ℝ) : Plane :=
  point (-1 + min 2 (max 0 (t - height)))
    (min t height - max 0 (t - (height + 2)))

private lemma continuous_path : Continuous path := by
  unfold path point
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

private lemma path_first {t : ℝ} (ht : t ≤ height) :
    path t = point (-1) t := by
  unfold path
  rw [max_eq_left (by linarith : t - height ≤ 0), min_eq_right (by norm_num : (0 : ℝ) ≤ 2),
    add_zero, min_eq_left ht, max_eq_left (by linarith : t - (height + 2) ≤ 0), sub_zero]

private lemma path_second {t : ℝ} (ha : height ≤ t) (hb : t ≤ height + 2) :
    path t = point (-1 + (t - height)) height := by
  unfold path
  rw [max_eq_right (by linarith : 0 ≤ t - height), min_eq_right (by linarith : t - height ≤ 2),
    min_eq_right ha, max_eq_left (by linarith : t - (height + 2) ≤ 0), sub_zero]

private lemma path_third {t : ℝ} (ht : height + 2 ≤ t) :
    path t = point 1 (height - (t - (height + 2))) := by
  unfold path
  rw [max_eq_right (by linarith : 0 ≤ t - height), min_eq_left (by linarith : 2 ≤ t - height),
    min_eq_right (by linarith : height ≤ t),
    max_eq_right (by linarith : 0 ≤ t - (height + 2))]
  norm_num

private lemma dist_vertical (x y z : ℝ) : dist (point x y) (point x z) = |y - z| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [point, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]

private lemma dist_horizontal (x y z : ℝ) : dist (point x z) (point y z) = |x - y| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [point, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]

private lemma variation_of_edist {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, edist (path x) (path y) = edist x y) :
    eVariationOn path (Icc a b) = ENNReal.ofReal (b - a) := by
  have hLip : LipschitzOnWith 1 path (Icc a b) := by
    intro x hx y hy
    rw [h x hx y hy]
    simp
  apply le_antisymm
  · simpa using hLip.comp_eVariationOn_le (g := id) (s := Icc a b) (t := Icc a b)
      (Set.mapsTo_id _)
  · have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
    have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
    have hle := eVariationOn.edist_le path hb ha
    rw [h b hb a ha, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)] at hle
    exact hle

private lemma variation_first :
    eVariationOn path (Icc 0 height) = ENNReal.ofReal height := by
  simpa using variation_of_edist height_pos.le (by
    intro x hx y hy
    rw [path_first hx.2, path_first hy.2, edist_dist, edist_dist, dist_vertical, Real.dist_eq])

private lemma variation_second :
    eVariationOn path (Icc height (height + 2)) = ENNReal.ofReal 2 := by
  have h := variation_of_edist (a := height) (b := height + 2) (by linarith) (by
    intro x hx y hy
    rw [path_second hx.1 hx.2, path_second hy.1 hy.2, edist_dist, edist_dist,
      dist_horizontal, Real.dist_eq]
    congr 2
    ring)
  simpa using h

private lemma variation_third :
    eVariationOn path (Icc (height + 2) (height + 2 + height)) = ENNReal.ofReal height := by
  have h := variation_of_edist (a := height + 2) (b := height + 2 + height)
    (by linarith [height_pos]) (by
    intro x hx y hy
    rw [path_third hx.1, path_third hy.1, edist_dist, edist_dist, dist_vertical, Real.dist_eq,
      show height - (x - (height + 2)) - (height - (y - (height + 2))) = -(x - y) by ring,
      abs_neg])
  simpa using h

private lemma split_variation {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    eVariationOn path (Icc a b) + eVariationOn path (Icc b c) = eVariationOn path (Icc a c) := by
  simpa using eVariationOn.Icc_add_Icc path (s := Set.univ) hab hbc (Set.mem_univ _)

private theorem answer : type_of% @OMA.S_mo_461307.main := by
  refine ⟨height + 2 + height, by linarith [height_pos], path, continuous_path.continuousOn,
    ?_, ?_, ?_, ?_⟩
  · rw [path_first height_pos.le]
    exact Set.mem_iUnion.mpr ⟨0, by simp [stage]⟩
  · rw [path_third (by linarith [height_pos])]
    have he : height - (height + 2 + height - (height + 2)) = 0 := by ring
    rw [he]
    exact Set.mem_iUnion.mpr ⟨0, by simp [stage]⟩
  · rw [← split_variation (b := height + 2) (by linarith [height_pos]) (by linarith [height_pos]),
      ← split_variation (b := height) height_pos.le (by linarith),
      variation_first, variation_second, variation_third,
      ← ENNReal.ofReal_add height_pos.le (by norm_num),
      ← ENNReal.ofReal_add (by linarith [height_pos]) height_pos.le, total_eq]
  · intro p q _ x hx
    exact Set.mem_iUnion.mpr ⟨0, Or.inr hx.2⟩

end OMA.P_mo_461307

theorem OMA.solution : type_of% @OMA.S_mo_461307.main := OMA.P_mo_461307.answer
