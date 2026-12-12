import OMAStatements.S_mo_315834

namespace OMA315834Proof

private noncomputable def f (x : ℝ) : ℝ :=
  (1 - Real.cos x) + x ^ 2 / (10 * (1 + x ^ 2))

private noncomputable def f' (x : ℝ) : ℝ :=
  Real.sin x + x / (5 * (1 + x ^ 2) ^ 2)

private noncomputable def f'' (x : ℝ) : ℝ :=
  Real.cos x + (1 - 3 * x ^ 2) / (5 * (1 + x ^ 2) ^ 3)

private lemma pos_one_add_sq (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

private lemma ne_one_add_sq (x : ℝ) : 1 + x ^ 2 ≠ 0 := ne_of_gt (pos_one_add_sq x)

private lemma hasDerivAt_f (x : ℝ) : HasDerivAt f (f' x) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin x) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)
  have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hden : HasDerivAt (fun t : ℝ => 10 * (1 + t ^ 2)) (20 * x) x :=
    (((hasDerivAt_const x (1 : ℝ)).fun_add hnum).const_mul 10).congr_deriv (by ring)
  have hden_ne : 10 * (1 + x ^ 2) ≠ 0 := by positivity
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / (10 * (1 + t ^ 2)))
      (x / (5 * (1 + x ^ 2) ^ 2)) x :=
    (hnum.fun_div hden hden_ne).congr_deriv (by
      have hne := ne_one_add_sq x
      field_simp [hne]; ring)
  exact h1.fun_add h2

private lemma deriv_f_eq : deriv f = f' := by
  ext x
  exact (hasDerivAt_f x).deriv

private lemma hasDerivAt_f' (x : ℝ) : HasDerivAt f' (f'' x) x := by
  have h1 : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hden_inner : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_add hsq).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ => 5 * (1 + t ^ 2) ^ 2) (20 * x * (1 + x ^ 2)) x :=
    ((hden_inner.pow 2).const_mul 5).congr_deriv (by ring)
  have hden_ne : 5 * (1 + x ^ 2) ^ 2 ≠ 0 := by positivity
  have h2 : HasDerivAt (fun t : ℝ => t / (5 * (1 + t ^ 2) ^ 2))
      ((1 - 3 * x ^ 2) / (5 * (1 + x ^ 2) ^ 3)) x :=
    ((hasDerivAt_id x).fun_div hden hden_ne).congr_deriv (by
      have hne := ne_one_add_sq x
      dsimp only [id]
      field_simp [hne]; ring)
  exact h1.fun_add h2

private lemma f_zero : f 0 = 0 := by simp [f]

private lemma f_zero_lt {x : ℝ} (hx : x ≠ 0) : f 0 < f x := by
  rw [f_zero]
  simp only [f]
  have hcos : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]
  have hpos : 0 < x ^ 2 / (10 * (1 + x ^ 2)) := by
    apply div_pos (sq_pos_of_ne_zero hx)
    positivity
  linarith

private lemma f_not_convex : ¬ ConvexOn ℝ Set.univ f := by
  intro hconv
  have hmid := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 * Real.pi))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have harg : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 * Real.pi) = Real.pi := by
    simp [smul_eq_mul]
  rw [harg] at hmid
  have hf0 : f 0 = 0 := f_zero
  have hfpi : 2 ≤ f Real.pi := by
    simp only [f, Real.cos_pi]
    have hnn : 0 ≤ Real.pi ^ 2 / (10 * (1 + Real.pi ^ 2)) := by positivity
    linarith
  have hf2pi : f (2 * Real.pi) < 1 / 10 := by
    simp only [f, Real.cos_two_pi, sub_self, zero_add]
    have hpos : 0 < 10 * (1 + (2 * Real.pi) ^ 2) := by positivity
    rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 10)]
    nlinarith
  simp only [smul_eq_mul, hf0, mul_zero, zero_add] at hmid
  linarith

private lemma exists_local_min_on_pos :
    ∃ x : ℝ, Real.pi < x ∧ x < 3 * Real.pi ∧ IsLocalMin f x := by
  have hcont : Continuous f :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_f x).continuousAt
  have hcomp : IsCompact (Set.Icc Real.pi (3 * Real.pi)) := isCompact_Icc
  have hne : (Set.Icc Real.pi (3 * Real.pi)).Nonempty :=
    ⟨2 * Real.pi, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨x, hxIcc, hxmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hfx_le : f x ≤ f (2 * Real.pi) :=
    hxmin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hf2pi : f (2 * Real.pi) < 1 / 10 := by
    simp only [f, Real.cos_two_pi, sub_self, zero_add]
    have hpos : 0 < 10 * (1 + (2 * Real.pi) ^ 2) := by positivity
    rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 10)]
    nlinarith
  have hfpi : 2 ≤ f Real.pi := by
    simp only [f, Real.cos_pi]
    have hnn : 0 ≤ Real.pi ^ 2 / (10 * (1 + Real.pi ^ 2)) := by positivity
    linarith
  have hf3pi : 2 ≤ f (3 * Real.pi) := by
    simp only [f]
    have hcos : Real.cos (3 * Real.pi) = -1 := by
      rw [show (3 * Real.pi : ℝ) = Real.pi + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_pi]
    rw [hcos]
    have hnn : 0 ≤ (3 * Real.pi) ^ 2 / (10 * (1 + (3 * Real.pi) ^ 2)) := by positivity
    linarith
  have hx_ne_pi : x ≠ Real.pi := fun h => by rw [h] at hfx_le; linarith
  have hx_ne_3pi : x ≠ 3 * Real.pi := fun h => by rw [h] at hfx_le; linarith
  have hx_lo : Real.pi < x := lt_of_le_of_ne hxIcc.1 hx_ne_pi.symm
  have hx_hi : x < 3 * Real.pi := lt_of_le_of_ne hxIcc.2 hx_ne_3pi
  refine ⟨x, hx_lo, hx_hi, ?_⟩
  rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
  refine ⟨Set.Ioo Real.pi (3 * Real.pi), Ioo_mem_nhds hx_lo hx_hi, fun y hy => ?_⟩
  exact hxmin ⟨le_of_lt hy.1, le_of_lt hy.2⟩

private lemma f_even (x : ℝ) : f (-x) = f x := by
  simp [f, Real.cos_neg]

private lemma exists_two_local_mins :
    ∃ x y : ℝ, x ≠ y ∧ x ≠ 0 ∧ y ≠ 0 ∧ IsLocalMin f x ∧ IsLocalMin f y := by
  obtain ⟨x, hx_lo, _, hx_min⟩ := exists_local_min_on_pos
  have hy_min : IsLocalMin f (-x) := by
    rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem] at hx_min ⊢
    rcases hx_min with ⟨U, hU, hUmin⟩
    refine ⟨Neg.neg ⁻¹' U, continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hU),
      fun z hz => ?_⟩
    rw [f_even, ← f_even z]
    exact hUmin (-z) hz
  have hpi := Real.pi_pos
  refine ⟨x, -x, by linarith, by linarith, by linarith, hx_min, hy_min⟩

private lemma norm_f'_le (x : ℝ) : ‖f' x‖ ≤ 2 := by
  rw [Real.norm_eq_abs]
  simp only [f']
  have h1 : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
  have hden : 0 < 5 * (1 + x ^ 2) ^ 2 := by positivity
  have h2 : |x / (5 * (1 + x ^ 2) ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hden, div_le_one hden]
    have hsq : |x| ≤ 1 + x ^ 2 := by
      rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]
    nlinarith [sq_nonneg x]
  exact le_trans (abs_add_le _ _) (by linarith)

private lemma nnnorm_f''_le (x : ℝ) : ‖f'' x‖₊ ≤ 2 := by
  change ‖f'' x‖ ≤ (2 : ℝ)
  rw [Real.norm_eq_abs]
  simp only [f'']
  have h1 : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
  have hden : 0 < 5 * (1 + x ^ 2) ^ 3 := by positivity
  have h2 : |(1 - 3 * x ^ 2) / (5 * (1 + x ^ 2) ^ 3)| ≤ 1 := by
    rw [abs_div, abs_of_pos hden, div_le_one hden]
    have habs : |1 - 3 * x ^ 2| ≤ 1 + 3 * x ^ 2 := by
      rcases abs_cases (1 - 3 * x ^ 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith [sq_nonneg x]
    have hpow : 1 + 3 * x ^ 2 ≤ 5 * (1 + x ^ 2) ^ 3 := by
      nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    linarith
  exact le_trans (abs_add_le _ _) (by linarith)

private lemma main_proof : ∃ g : ℝ → ℝ,
    Differentiable ℝ g ∧ Differentiable ℝ (deriv g) ∧
    ¬ ConvexOn ℝ Set.univ g ∧
    (∀ x : ℝ, x ≠ 0 → g 0 < g x) ∧
    (∃ x y : ℝ, x ≠ y ∧ x ≠ 0 ∧ y ≠ 0 ∧ IsLocalMin g x ∧ IsLocalMin g y) ∧
    (∃ M : ℝ, ∀ x, ‖deriv g x‖ ≤ M) ∧
    (∃ L : NNReal, LipschitzWith L (deriv g)) := by
  refine ⟨f, fun x => (hasDerivAt_f x).differentiableAt, ?_, f_not_convex,
    fun _ hx => f_zero_lt hx, exists_two_local_mins, ?_, ?_⟩
  · rw [deriv_f_eq]; exact fun x => (hasDerivAt_f' x).differentiableAt
  · refine ⟨2, fun x => ?_⟩
    rw [deriv_f_eq]
    exact norm_f'_le x
  · refine ⟨2, ?_⟩
    rw [deriv_f_eq]
    exact lipschitzWith_of_nnnorm_deriv_le (fun x => (hasDerivAt_f' x).differentiableAt)
      (fun x => by rw [(hasDerivAt_f' x).deriv]; exact nnnorm_f''_le x)

end OMA315834Proof

theorem OMA.solution : type_of% @OMA.S_mo_315834.main :=
  OMA315834Proof.main_proof
