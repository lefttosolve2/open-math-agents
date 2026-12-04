import OMAStatements.S_mo_457345
import Mathlib

namespace OMA.X_mo_457345

open OMA.S_mo_457345 Set
open scoped NNReal ContDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def horizontal : Plane := EuclideanSpace.single 0 1

noncomputable def vertical : Plane := EuclideanSpace.single 1 1

noncomputable def point (x y : ℝ) : Plane := x • horizontal + y • vertical

@[simp]
lemma point_first (x y : ℝ) : point x y 0 = x := by
  simp [point, horizontal, vertical, EuclideanSpace.single, PiLp.single_apply]

@[simp]
lemma point_second (x y : ℝ) : point x y 1 = y := by
  simp [point, horizontal, vertical, EuclideanSpace.single, PiLp.single_apply]

lemma point_decompose (p : Plane) : point (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> simp

lemma point_sub (x y a b : ℝ) : point x y - point a b = point (x - a) (y - b) := by
  unfold point
  module

lemma norm_point_le (x y : ℝ) : ‖point x y‖ ≤ |x| + |y| := by
  simpa [point, norm_smul, Real.norm_eq_abs, horizontal, vertical, EuclideanSpace.single] using
    norm_add_le (x • horizontal) (y • vertical)

lemma norm_vertical (y : ℝ) : ‖point 0 y‖ = |y| := by
  simp [point, vertical, EuclideanSpace.single, norm_smul, Real.norm_eq_abs]

noncomputable def waist (δ t : ℝ) : ℝ := δ + (1 - δ) * (t - 1) ^ 2

noncomputable def slope (δ t : ℝ) : ℝ := 2 * (1 - δ) * (t - 1)

lemma waist_pos {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (t : ℝ) : 0 < waist δ t := by
  exact add_pos_of_pos_of_nonneg hδ (mul_nonneg (sub_nonneg.mpr hδ') (sq_nonneg _))

@[simp]
lemma waist_zero (δ : ℝ) : waist δ 0 = 1 := by unfold waist; ring

@[simp]
lemma waist_one (δ : ℝ) : waist δ 1 = δ := by simp [waist]

@[simp]
lemma waist_two (δ : ℝ) : waist δ 2 = 1 := by unfold waist; ring

lemma waist_le_one {δ t : ℝ} (hδ : δ ≤ 1) (ht : t ∈ Icc (0 : ℝ) 2) : waist δ t ≤ 1 := by
  have ht' : |t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ht' 2
  rw [sq_abs, one_pow] at hsq
  unfold waist
  nlinarith [mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hδ)]

lemma waist_diff {δ t s : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 2) (hs : s ∈ Icc (0 : ℝ) 2) :
    |waist δ t - waist δ s| ≤ 2 * |t - s| := by
  have he : waist δ t - waist δ s = (1 - δ) * (t + s - 2) * (t - s) := by unfold waist; ring
  have hts : |t + s - 2| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  rw [he, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hδ')]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  calc
    _ ≤ 1 * |t + s - 2| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ _ := by simpa using hts

noncomputable def flow (δ : ℝ) (q : ℝ × Plane) : Plane :=
  point (q.2 0 + q.1) (waist δ (q.2 0 + q.1) / waist δ (q.2 0) * q.2 1)

noncomputable def field (δ : ℝ) (p : Plane) : Plane :=
  point 1 (slope δ (p 0) / waist δ (p 0) * p 1)

lemma waist_hasDerivAt (δ t : ℝ) : HasDerivAt (waist δ) (slope δ t) t := by
  have h := ((((hasDerivAt_id t).sub_const 1).pow 2).const_mul (1 - δ)).const_add δ
  change HasDerivAt (fun r : ℝ => δ + (1 - δ) * (r - 1) ^ 2) (slope δ t) t
  simpa [slope, mul_comm, mul_left_comm] using h

lemma regular_flow {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) : RegularFlow (flow δ) := by
  have hpos := waist_pos hδ hδ'
  refine ⟨?_, ?_, field δ, ?_, ?_⟩
  · intro p
    simpa [flow, div_self (hpos (p 0)).ne'] using point_decompose p
  · intro s t p
    unfold flow
    simp only [point_first, point_second]
    have htime : p 0 + (s + t) = p 0 + t + s := by ring
    rw [htime]
    congr 1
    field_simp [(hpos (p 0)).ne', (hpos (p 0 + t)).ne']
  · have hcoord (i : Fin 2) : ContDiff ℝ 1 (fun p : Plane => p i) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).contDiff
    have num : ContDiff ℝ 1 (fun p : Plane => slope δ (p 0)) := by unfold slope; fun_prop
    have den : ContDiff ℝ 1 (fun p : Plane => waist δ (p 0)) := by unfold waist; fun_prop
    have hc := (num.div den (fun p => (hpos (p 0)).ne')).mul (hcoord 1)
    unfold field point
    exact contDiff_const.add (hc.smul contDiff_const)
  · intro t p
    have ht : HasDerivAt (fun r : ℝ => p 0 + r) 1 t := by
      simpa using (hasDerivAt_id t).const_add (p 0)
    have hw := (waist_hasDerivAt δ (p 0 + t)).comp t ht
    have hs := (hw.div_const (waist δ (p 0))).mul_const (p 1)
    have he :
        HasDerivAt (fun r : ℝ => point (p 0 + r) (waist δ (p 0 + r) / waist δ (p 0) * p 1))
          (point 1 (slope δ (p 0 + t) / waist δ (p 0) * p 1)) t := by
      unfold point
      simpa only [Function.comp_apply, mul_one, Pi.add_def] using
        (ht.smul_const horizontal).add (hs.smul_const vertical)
    have hfield : field δ (flow δ (t, p)) =
        point 1 (slope δ (p 0 + t) / waist δ (p 0) * p 1) := by
      simp only [field, flow, point_first, point_second]
      congr 1
      field_simp [(hpos (p 0 + t)).ne', (hpos (p 0)).ne']
    rw [hfield]
    exact he

lemma flow_track (δ t a : ℝ) : flow δ (t, point 0 a) = point t (waist δ t * a) := by
  simp [flow]

lemma track_lipschitz {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    LipschitzOnWith 4 (flow δ) (Icc (0 : ℝ) 2 ×ˢ ({point 0 0, point 0 1} : Set Plane)) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro ⟨t, x⟩ ⟨ht, hx⟩ ⟨s, y⟩ ⟨hs, hy⟩
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, a ∈ ({0, 1} : Set ℝ) ∧ x = point 0 a := by
    rcases hx with hx | hx
    · exact ⟨0, by simp, hx⟩
    · exact ⟨1, by simp, hx⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℝ, b ∈ ({0, 1} : Set ℝ) ∧ y = point 0 b := by
    rcases hy with hy | hy
    · exact ⟨0, by simp, hy⟩
    · exact ⟨1, by simp, hy⟩
  have hb' : |b| ≤ 1 := by
    rcases hb with h | h <;> change b = _ at h <;> rw [h] <;> norm_num
  have he : |waist δ t * a - waist δ s * b| ≤ |a - b| + 2 * |t - s| := by
    have heq : waist δ t * a - waist δ s * b =
        waist δ t * (a - b) + (waist δ t - waist δ s) * b := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (waist_pos hδ hδ' t)]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (waist_le_one hδ' ht))
      ((mul_le_of_le_one_right (abs_nonneg _) hb').trans (waist_diff hδ hδ' ht hs))
  have hdist : dist (t, point 0 a) (s, point 0 b) = max |t - s| |a - b| := by
    rw [Prod.dist_eq]
    change max (dist t s) (dist (point 0 a) (point 0 b)) = _
    rw [Real.dist_eq, dist_eq_norm, point_sub, sub_self, norm_vertical]
  rw [hdist, flow_track, flow_track, dist_eq_norm, point_sub, NNReal.coe_ofNat]
  have hbound := norm_point_le (t - s) (waist δ t * a - waist δ s * b)
  have ht' := le_max_left |t - s| |a - b|
  have hs' := le_max_right |t - s| |a - b|
  linarith

lemma track_forces {C : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    {G : ℝ × Plane → Plane}
    (hmatch : EqOn G (flow δ) (Icc (0 : ℝ) 2 ×ˢ ({point 0 0, point 0 1} : Set Plane)))
    (hsemi : IsSemigroupOn 2 G)
    (hLip : LipschitzOnWith (C * 4) G (Icc (0 : ℝ) 2 ×ˢ (univ : Set Plane))) :
    1 ≤ ((C : ℝ) * 4) * δ := by
  have hstep (a : ℝ) (ha : a ∈ ({0, 1} : Set ℝ)) :
      G (1, point 1 (δ * a)) = point 2 a := by
    have hx : point 0 a ∈ ({point 0 0, point 0 1} : Set Plane) := by
      rcases ha with ha | ha
      · change a = 0 at ha
        simp [ha]
      · change a = 1 at ha
        simp [ha]
    have h1 := hmatch (show ((1 : ℝ), point 0 a) ∈ Icc (0 : ℝ) 2 ×ˢ
      ({point 0 0, point 0 1} : Set Plane) from ⟨by norm_num, hx⟩)
    have h2 := hmatch (show ((2 : ℝ), point 0 a) ∈ Icc (0 : ℝ) 2 ×ˢ
      ({point 0 0, point 0 1} : Set Plane) from ⟨by norm_num, hx⟩)
    have hlaw := hsemi.2 1 1 (by norm_num) (by norm_num) (by norm_num) (point 0 a)
    norm_num at h1 h2 hlaw
    rw [flow_track, waist_one] at h1
    rw [flow_track, waist_two, one_mul] at h2
    rw [h1, h2] at hlaw
    exact hlaw.symm
  have hi := hLip.dist_le_mul (1, point 1 δ)
    (show ((1 : ℝ), point 1 δ) ∈ Icc (0 : ℝ) 2 ×ˢ (univ : Set Plane) from ⟨by norm_num, mem_univ _⟩) (1, point 1 0)
    (show ((1 : ℝ), point 1 0) ∈ Icc (0 : ℝ) 2 ×ˢ (univ : Set Plane) from ⟨by norm_num, mem_univ _⟩)
  have hG1 : G (1, point 1 δ) = point 2 1 := by simpa using hstep 1 (by simp)
  have hG0 : G (1, point 1 0) = point 2 0 := by simpa using hstep 0 (by simp)
  simpa [hG1, hG0, Prod.dist_eq, dist_eq_norm, point_sub, norm_vertical, abs_of_pos hδ, hδ.le] using hi

end OMA.X_mo_457345

open OMA.X_mo_457345 Set
open scoped NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457345.main) := by
  rintro ⟨C, hC⟩
  let δ : ℝ := 1 / ((C : ℝ) * 4 + 2)
  have hden : 0 < (C : ℝ) * 4 + 2 := by positivity
  have hδ : 0 < δ := one_div_pos.mpr hden
  have hδ' : δ ≤ 1 := by
    unfold δ
    rw [div_le_one hden]
    nlinarith [C.property]
  obtain ⟨G, hm, hs, hLip⟩ := hC Plane 2 {point 0 0, point 0 1} 4 (flow δ) (by norm_num)
    (regular_flow hδ hδ') (track_lipschitz hδ hδ')
  have h := track_forces hδ hm hs hLip
  unfold δ at h
  rw [mul_one_div, le_div_iff₀ hden, one_mul] at h
  linarith
