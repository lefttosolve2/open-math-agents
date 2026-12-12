import OMAStatements.S_mo_436881

open OMA.S_mo_436881 Set Filter Topology

namespace OMA.P_mo_436881

noncomputable def s (x : ℝ) : ℝ := max 0 (min 1 (|x| - 1))

noncomputable def f (x : ℝ) : ℝ := 1 - 2 * (s x) ^ 3 + (s x) ^ 4

noncomputable def f' (x : ℝ) : ℝ :=
  if x < -1 then 6 * (-x - 1) ^ 2 - 4 * (-x - 1) ^ 3
  else if x ≤ 1 then 0
  else -6 * (x - 1) ^ 2 + 4 * (x - 1) ^ 3

noncomputable def f'' (x : ℝ) : ℝ := -12 * s x * (1 - s x)

noncomputable def q (x : ℝ) : ℝ := -12 * s x / (1 + s x + (s x) ^ 2 - (s x) ^ 3)

lemma s_nonneg (x : ℝ) : 0 ≤ s x := le_max_left _ _

lemma s_le_one (x : ℝ) : s x ≤ 1 := max_le (by norm_num) (min_le_left _ _)

lemma denom_pos (x : ℝ) : 0 < 1 + s x + (s x) ^ 2 - (s x) ^ 3 := by
  have h0 : 0 ≤ s x := s_nonneg x
  have h1 : s x ≤ 1 := s_le_one x
  nlinarith [sq_nonneg (s x)]

lemma q_mul_f (x : ℝ) : q x * f x = f'' x := by
  have hd : 1 + s x + (s x) ^ 2 - (s x) ^ 3 ≠ 0 := ne_of_gt (denom_pos x)
  unfold q f f''
  field_simp [hd]
  ring

lemma s_eq_zero {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) : s x = 0 := by
  have habs : |x| ≤ 1 := abs_le.mpr ⟨h1, h2⟩
  unfold s
  have hmin : min 1 (|x| - 1) = |x| - 1 := min_eq_right (by linarith)
  rw [hmin]
  exact max_eq_left (by linarith)

lemma s_eq_sub_one {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : s x = x - 1 := by
  have habs : |x| = x := abs_of_nonneg (by linarith)
  unfold s
  rw [habs, min_eq_right (by linarith), max_eq_right (by linarith)]

lemma s_eq_neg_sub_one {x : ℝ} (h1 : -2 ≤ x) (h2 : x ≤ -1) : s x = -x - 1 := by
  have habs : |x| = -x := abs_of_nonpos (by linarith)
  unfold s
  rw [habs, min_eq_right (by linarith), max_eq_right (by linarith)]

lemma f_neg_two : f (-2) = 0 := by
  unfold f
  rw [s_eq_neg_sub_one (by norm_num) (by norm_num)]
  norm_num

lemma f_two : f 2 = 0 := by
  unfold f
  rw [s_eq_sub_one (by norm_num) (by norm_num)]
  norm_num

lemma f_eq_one {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) : f x = 1 := by
  unfold f
  rw [s_eq_zero h1 h2]
  norm_num

lemma continuous_s : Continuous s := by
  unfold s
  fun_prop

lemma continuous_f : Continuous f := by
  unfold f
  have hs := continuous_s
  fun_prop

lemma continuous_q : Continuous q := by
  unfold q
  have hs := continuous_s
  exact Continuous.div (by fun_prop) (by fun_prop) (fun x => ne_of_gt (denom_pos x))

lemma hasDerivAt_poly_pos (x : ℝ) :
    HasDerivAt (fun z : ℝ => 1 - 2 * (z - 1) ^ 3 + (z - 1) ^ 4)
      (-6 * (x - 1) ^ 2 + 4 * (x - 1) ^ 3) x := by
  have h1 : HasDerivAt (fun z : ℝ => z - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have h3 : HasDerivAt (fun z : ℝ => (z - 1) ^ 3) (3 * (x - 1) ^ 2 * 1) x := h1.pow 3
  have h4 : HasDerivAt (fun z : ℝ => (z - 1) ^ 4) (4 * (x - 1) ^ 3 * 1) x := h1.pow 4
  have h := ((hasDerivAt_const x (1 : ℝ)).sub (h3.const_mul 2)).add h4
  have heq : 0 - 2 * (3 * (x - 1) ^ 2 * 1) + 4 * (x - 1) ^ 3 * 1 =
      -6 * (x - 1) ^ 2 + 4 * (x - 1) ^ 3 := by ring
  rwa [heq] at h

lemma hasDerivAt_poly_neg (x : ℝ) :
    HasDerivAt (fun z : ℝ => 1 - 2 * (-z - 1) ^ 3 + (-z - 1) ^ 4)
      (6 * (-x - 1) ^ 2 - 4 * (-x - 1) ^ 3) x := by
  have h1 : HasDerivAt (fun z : ℝ => -z - 1) (-1) x := (hasDerivAt_id x).neg.sub_const 1
  have h3 : HasDerivAt (fun z : ℝ => (-z - 1) ^ 3) (3 * (-x - 1) ^ 2 * (-1)) x := h1.pow 3
  have h4 : HasDerivAt (fun z : ℝ => (-z - 1) ^ 4) (4 * (-x - 1) ^ 3 * (-1)) x := h1.pow 4
  have h := ((hasDerivAt_const x (1 : ℝ)).sub (h3.const_mul 2)).add h4
  have heq : 0 - 2 * (3 * (-x - 1) ^ 2 * -1) + 4 * (-x - 1) ^ 3 * -1 =
      6 * (-x - 1) ^ 2 - 4 * (-x - 1) ^ 3 := by ring
  rwa [heq] at h

lemma hasDerivAt_poly'_pos (x : ℝ) :
    HasDerivAt (fun z : ℝ => -6 * (z - 1) ^ 2 + 4 * (z - 1) ^ 3)
      (-12 * (x - 1) * (1 - (x - 1))) x := by
  have h1 : HasDerivAt (fun z : ℝ => z - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have h2 : HasDerivAt (fun z : ℝ => (z - 1) ^ 2) (2 * (x - 1) ^ 1 * 1) x := h1.pow 2
  have h3 : HasDerivAt (fun z : ℝ => (z - 1) ^ 3) (3 * (x - 1) ^ 2 * 1) x := h1.pow 3
  have h := (h2.const_mul (-6)).add (h3.const_mul 4)
  have heq : -6 * (2 * (x - 1) ^ 1 * 1) + 4 * (3 * (x - 1) ^ 2 * 1) =
      -12 * (x - 1) * (1 - (x - 1)) := by ring
  rwa [heq] at h

lemma hasDerivAt_poly'_neg (x : ℝ) :
    HasDerivAt (fun z : ℝ => 6 * (-z - 1) ^ 2 - 4 * (-z - 1) ^ 3)
      (-12 * (-x - 1) * (1 - (-x - 1))) x := by
  have h1 : HasDerivAt (fun z : ℝ => -z - 1) (-1) x := (hasDerivAt_id x).neg.sub_const 1
  have h2 : HasDerivAt (fun z : ℝ => (-z - 1) ^ 2) (2 * (-x - 1) ^ 1 * (-1)) x := h1.pow 2
  have h3 : HasDerivAt (fun z : ℝ => (-z - 1) ^ 3) (3 * (-x - 1) ^ 2 * (-1)) x := h1.pow 3
  have h := (h2.const_mul 6).sub (h3.const_mul 4)
  have heq : 6 * (2 * (-x - 1) ^ 1 * -1) - 4 * (3 * (-x - 1) ^ 2 * -1) =
      -12 * (-x - 1) * (1 - (-x - 1)) := by ring
  rwa [heq] at h

lemma hasDerivAt_f {x : ℝ} (hx : x ∈ Ioo (-2) 2) : HasDerivAt f (f' x) x := by
  rcases lt_trichotomy x (-1) with hlt | rfl | hgt
  · have hev : f =ᶠ[𝓝 x] fun z => 1 - 2 * (-z - 1) ^ 3 + (-z - 1) ^ 4 := by
      filter_upwards [Ioo_mem_nhds hx.1 hlt] with z hz
      unfold f
      rw [s_eq_neg_sub_one (le_of_lt hz.1) (le_of_lt hz.2)]
    have h := (hasDerivAt_poly_neg x).congr_of_eventuallyEq hev
    simpa [f', hlt] using h
  · have hleft : HasDerivWithinAt f 0 (Iic (-1)) (-1) := by
      have hev : f =ᶠ[𝓝[Iic (-1)] (-1)] fun z => 1 - 2 * (-z - 1) ^ 3 + (-z - 1) ^ 4 := by
        filter_upwards [inter_mem_nhdsWithin (Iic (-1)) (Ioo_mem_nhds (by norm_num : (-2 : ℝ) < -1) (by norm_num : (-1 : ℝ) < 0))] with z hz
        unfold f
        rw [s_eq_neg_sub_one (le_of_lt hz.2.1) hz.1]
      have h := (hasDerivAt_poly_neg (-1)).hasDerivWithinAt (s := Iic (-1))
      have h' : HasDerivWithinAt f (6 * (-(-1 : ℝ) - 1) ^ 2 - 4 * (-(-1 : ℝ) - 1) ^ 3) (Iic (-1)) (-1) :=
        h.congr_of_eventuallyEq hev (by unfold f; rw [s_eq_zero (by norm_num) (by norm_num)]; norm_num)
      have h0 : 6 * (-(-1 : ℝ) - 1) ^ 2 - 4 * (-(-1 : ℝ) - 1) ^ 3 = 0 := by norm_num
      rwa [h0] at h'
    have hright : HasDerivWithinAt f 0 (Ici (-1)) (-1) := by
      have hev : f =ᶠ[𝓝[Ici (-1)] (-1)] fun _ => (1 : ℝ) := by
        filter_upwards [inter_mem_nhdsWithin (Ici (-1)) (Ioo_mem_nhds (by norm_num : (-2 : ℝ) < -1) (by norm_num : (-1 : ℝ) < 1))] with z hz
        exact f_eq_one hz.1 (le_of_lt hz.2.2)
      exact (hasDerivWithinAt_const (-1 : ℝ) (Ici (-1)) (1 : ℝ)).congr_of_eventuallyEq hev
        (f_eq_one (by norm_num) (by norm_num))
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    have hf' : f' (-1) = 0 := by unfold f'; norm_num
    rw [hf']
    exact hunion
  · rcases lt_trichotomy x 1 with hlt1 | rfl | hgt1
    · have hev : f =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hgt hlt1] with z hz
        exact f_eq_one (le_of_lt hz.1) (le_of_lt hz.2)
      have h := (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hev
      have hf' : f' x = 0 := by
        unfold f'
        rw [if_neg (by linarith), if_pos (by linarith)]
      rw [hf']
      exact h
    · have hleft : HasDerivWithinAt f 0 (Iic 1) 1 := by
        have hev : f =ᶠ[𝓝[Iic 1] 1] fun _ => (1 : ℝ) := by
          filter_upwards [inter_mem_nhdsWithin (Iic 1) (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))] with z hz
          exact f_eq_one (le_of_lt hz.2.1) hz.1
        exact (hasDerivWithinAt_const (1 : ℝ) (Iic 1) (1 : ℝ)).congr_of_eventuallyEq hev
          (f_eq_one (by norm_num) (by norm_num))
      have hright : HasDerivWithinAt f 0 (Ici 1) 1 := by
        have hev : f =ᶠ[𝓝[Ici 1] 1] fun z => 1 - 2 * (z - 1) ^ 3 + (z - 1) ^ 4 := by
          filter_upwards [inter_mem_nhdsWithin (Ici 1) (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))] with z hz
          unfold f
          rw [s_eq_sub_one hz.1 (le_of_lt hz.2.2)]
        have h := (hasDerivAt_poly_pos 1).hasDerivWithinAt (s := Ici 1)
        have h' : HasDerivWithinAt f (-6 * ((1 : ℝ) - 1) ^ 2 + 4 * ((1 : ℝ) - 1) ^ 3) (Ici 1) 1 :=
          h.congr_of_eventuallyEq hev (by unfold f; rw [s_eq_zero (by norm_num) (by norm_num)]; norm_num)
        have h0 : -6 * ((1 : ℝ) - 1) ^ 2 + 4 * ((1 : ℝ) - 1) ^ 3 = 0 := by norm_num
        rwa [h0] at h'
      have hunion := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      have hf' : f' 1 = 0 := by unfold f'; norm_num
      rw [hf']
      exact hunion
    · have hev : f =ᶠ[𝓝 x] fun z => 1 - 2 * (z - 1) ^ 3 + (z - 1) ^ 4 := by
        filter_upwards [Ioo_mem_nhds hgt1 hx.2] with z hz
        unfold f
        rw [s_eq_sub_one (le_of_lt hz.1) (le_of_lt hz.2)]
      have h := (hasDerivAt_poly_pos x).congr_of_eventuallyEq hev
      have hf' : f' x = -6 * (x - 1) ^ 2 + 4 * (x - 1) ^ 3 := by
        unfold f'
        rw [if_neg (by linarith), if_neg (by linarith)]
      rw [hf']
      exact h

lemma hasDerivAt_f' {x : ℝ} (hx : x ∈ Ioo (-2) 2) : HasDerivAt f' (f'' x) x := by
  rcases lt_trichotomy x (-1) with hlt | rfl | hgt
  · have hev : f' =ᶠ[𝓝 x] fun z => 6 * (-z - 1) ^ 2 - 4 * (-z - 1) ^ 3 := by
      filter_upwards [Ioo_mem_nhds hx.1 hlt] with z hz
      unfold f'
      rw [if_pos hz.2]
    have h := (hasDerivAt_poly'_neg x).congr_of_eventuallyEq hev
    have hf'' : f'' x = -12 * (-x - 1) * (1 - (-x - 1)) := by
      unfold f''
      rw [s_eq_neg_sub_one (le_of_lt hx.1) (le_of_lt hlt)]
    rw [hf'']
    exact h
  · have hleft : HasDerivWithinAt f' 0 (Iic (-1)) (-1) := by
      have hev : f' =ᶠ[𝓝[Iic (-1)] (-1)] fun z => 6 * (-z - 1) ^ 2 - 4 * (-z - 1) ^ 3 := by
        filter_upwards [inter_mem_nhdsWithin (Iic (-1)) (Ioo_mem_nhds (by norm_num : (-2 : ℝ) < -1) (by norm_num : (-1 : ℝ) < 0))] with z hz
        rcases lt_or_eq_of_le (mem_Iic.mp hz.1) with hlt' | rfl
        · unfold f'; rw [if_pos hlt']
        · unfold f'; norm_num
      have h := (hasDerivAt_poly'_neg (-1)).hasDerivWithinAt (s := Iic (-1))
      have h' := h.congr_of_eventuallyEq hev (by unfold f'; norm_num)
      have h0 : -12 * (-(-1 : ℝ) - 1) * (1 - (-(-1 : ℝ) - 1)) = 0 := by norm_num
      rwa [h0] at h'
    have hright : HasDerivWithinAt f' 0 (Ici (-1)) (-1) := by
      have hev : f' =ᶠ[𝓝[Ici (-1)] (-1)] fun _ => (0 : ℝ) := by
        filter_upwards [inter_mem_nhdsWithin (Ici (-1)) (Ioo_mem_nhds (by norm_num : (-2 : ℝ) < -1) (by norm_num : (-1 : ℝ) < 1))] with z hz
        unfold f'
        rw [if_neg (by linarith [mem_Ici.mp hz.1]), if_pos (le_of_lt hz.2.2)]
      exact (hasDerivWithinAt_const (-1 : ℝ) (Ici (-1)) (0 : ℝ)).congr_of_eventuallyEq hev
        (by unfold f'; norm_num)
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    have hf'' : f'' (-1) = 0 := by
      unfold f''
      rw [s_eq_zero (by norm_num) (by norm_num)]
      norm_num
    rw [hf'']
    exact hunion
  · rcases lt_trichotomy x 1 with hlt1 | rfl | hgt1
    · have hev : f' =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hgt hlt1] with z hz
        unfold f'
        rw [if_neg (by linarith [hz.1]), if_pos (le_of_lt hz.2)]
      have h := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
      have hf'' : f'' x = 0 := by
        unfold f''
        rw [s_eq_zero (le_of_lt hgt) (le_of_lt hlt1)]
        norm_num
      rw [hf'']
      exact h
    · have hleft : HasDerivWithinAt f' 0 (Iic 1) 1 := by
        have hev : f' =ᶠ[𝓝[Iic 1] 1] fun _ => (0 : ℝ) := by
          filter_upwards [inter_mem_nhdsWithin (Iic 1) (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))] with z hz
          unfold f'
          rw [if_neg (by linarith [hz.2.1]), if_pos (mem_Iic.mp hz.1)]
        exact (hasDerivWithinAt_const (1 : ℝ) (Iic 1) (0 : ℝ)).congr_of_eventuallyEq hev
          (by unfold f'; norm_num)
      have hright : HasDerivWithinAt f' 0 (Ici 1) 1 := by
        have hev : f' =ᶠ[𝓝[Ici 1] 1] fun z => -6 * (z - 1) ^ 2 + 4 * (z - 1) ^ 3 := by
          filter_upwards [inter_mem_nhdsWithin (Ici 1) (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))] with z hz
          rcases lt_or_eq_of_le (mem_Ici.mp hz.1) with hgt' | rfl
          · unfold f'; rw [if_neg (by linarith), if_neg (by linarith)]
          · unfold f'; norm_num
        have h := (hasDerivAt_poly'_pos 1).hasDerivWithinAt (s := Ici 1)
        have h' := h.congr_of_eventuallyEq hev (by unfold f'; norm_num)
        have h0 : -12 * ((1 : ℝ) - 1) * (1 - ((1 : ℝ) - 1)) = 0 := by norm_num
        rwa [h0] at h'
      have hunion := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      have hf'' : f'' 1 = 0 := by
        unfold f''
        rw [s_eq_zero (by norm_num) (by norm_num)]
        norm_num
      rw [hf'']
      exact hunion
    · have hev : f' =ᶠ[𝓝 x] fun z => -6 * (z - 1) ^ 2 + 4 * (z - 1) ^ 3 := by
        filter_upwards [Ioo_mem_nhds hgt1 hx.2] with z hz
        unfold f'
        rw [if_neg (by linarith [hz.1]), if_neg (by linarith [hz.1])]
      have h := (hasDerivAt_poly'_pos x).congr_of_eventuallyEq hev
      have hf'' : f'' x = -12 * (x - 1) * (1 - (x - 1)) := by
        unfold f''
        rw [s_eq_sub_one (le_of_lt hgt1) (le_of_lt hx.2)]
      rw [hf'']
      exact h

end OMA.P_mo_436881

open OMA.P_mo_436881 in
theorem OMA.solution : type_of% @OMA.S_mo_436881.main := by
  refine ⟨fun z => q z.1 + q z.2, fun x y _ => f x * f y, fun x y => f x * f y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_q.comp continuous_fst).add (continuous_q.comp continuous_snd)
  · exact (continuous_f.comp continuous_fst).mul (continuous_f.comp (continuous_fst.comp continuous_snd))
  · intro x y t hx hy _
    have hdt : HasDerivAt (fun _ : ℝ => f x * f y) 0 t := hasDerivAt_const t (f x * f y)
    have hdx1 : ∀ z ∈ Ioo (-2 : ℝ) 2, HasDerivAt (fun w => f w * f y) (f' z * f y) z :=
      fun z hz => (hasDerivAt_f hz).mul_const (f y)
    have hdy1 : ∀ z ∈ Ioo (-2 : ℝ) 2, HasDerivAt (fun w => f x * f w) (f x * f' z) z :=
      fun z hz => (hasDerivAt_f hz).const_mul (f x)
    have hdx2 : HasDerivAt (fun z => dx (fun a b _ => f a * f b) z y t) (f'' x * f y) x := by
      have hev : (fun z => dx (fun a b _ => f a * f b) z y t) =ᶠ[𝓝 x] fun z => f' z * f y := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
        exact (hdx1 z hz).deriv
      exact ((hasDerivAt_f' hx).mul_const (f y)).congr_of_eventuallyEq hev
    have hdy2 : HasDerivAt (fun z => dy (fun a b _ => f a * f b) x z t) (f x * f'' y) y := by
      have hev : (fun z => dy (fun a b _ => f a * f b) x z t) =ᶠ[𝓝 y] fun z => f x * f' z := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
        exact (hdy1 z hz).deriv
      exact ((hasDerivAt_f' hy).const_mul (f x)).congr_of_eventuallyEq hev
    refine ⟨hdt.differentiableAt, (hdx1 x hx).differentiableAt, (hdy1 y hy).differentiableAt,
      hdx2.differentiableAt, hdy2.differentiableAt, ?_⟩
    rw [hdt.deriv]
    change 0 - (deriv (fun z => dx (fun a b _ => f a * f b) z y t) x +
      deriv (fun z => dy (fun a b _ => f a * f b) x z t) y) +
      (q x + q y) * (f x * f y) = 0
    rw [hdx2.deriv, hdy2.deriv]
    have hqx := q_mul_f x
    have hqy := q_mul_f y
    linear_combination f y * hqx + f x * hqy
  · intro _ _
    rfl
  · intro x y _ _ _ _ hbd
    rcases hbd with rfl | rfl | rfl | rfl
    · simp [f_neg_two]
    · simp [f_two]
    · simp [f_neg_two]
    · simp [f_two]
  · intro x y t hx hy _ a b _
    have hx2 : x ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy2 : y ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hdx0 : dx (fun u v _ => f u * f v) x y t = f' x * f y := ((hasDerivAt_f hx2).mul_const (f y)).deriv
    have hdy0 : dy (fun u v _ => f u * f v) x y t = f x * f' y := ((hasDerivAt_f hy2).const_mul (f x)).deriv
    have hf'x : f' x = 0 := by unfold f'; rw [if_neg (by linarith [hx.1]), if_pos (le_of_lt hx.2)]
    have hf'y : f' y = 0 := by unfold f'; rw [if_neg (by linarith [hy.1]), if_pos (le_of_lt hy.2)]
    rw [hdx0, hdy0, hf'x, hf'y]
    ring
  · intro x y hx hy
    dsimp only
    rw [f_eq_one (le_of_lt hx.1) (le_of_lt hx.2), f_eq_one (le_of_lt hy.1) (le_of_lt hy.2)]
    ring
