import OMAStatements.S_mo_242239

open OMA.S_mo_242239

/-- A smooth positive warping function that is constant on `x ≥ 0` but not on `x ≤ 0`. -/
noncomputable def wf (x : ℝ) : ℝ := 1 + Real.smoothTransition (-x)

lemma wf_smooth : ContDiff ℝ (⊤ : ℕ∞) wf := by
  unfold wf
  exact contDiff_const.add (Real.smoothTransition.contDiff.comp contDiff_neg)

lemma wf_pos (x : ℝ) : 0 < wf x := by
  unfold wf
  have := Real.smoothTransition.nonneg (-x)
  linarith

lemma wf_eq_one {x : ℝ} (hx : 0 ≤ x) : wf x = 1 := by
  unfold wf
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

lemma deriv_wf_zero {x : ℝ} (hx : 0 < x) : deriv wf x = 0 := by
  have h : wf =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact wf_eq_one (le_of_lt hy)
  rw [h.deriv_eq]
  simp

/-- Travel inside the right half plane keeps the frame angle at zero. -/
lemma travel_right {p q : Pt} {a : Real.Angle}
    (h : Travel wf {z : Pt | z.1 ≠ 0} p q a) (hp : 0 < p.1) : 0 < q.1 ∧ a = 0 := by
  induction h with
  | start _ => exact ⟨hp, rfl⟩
  | step prev x y hx hy beg inside ih =>
    obtain ⟨hq, ha⟩ := ih
    have hx0 : 0 < x 0 := by
      have : x 0 = _ := congrArg Prod.fst beg
      rw [this]; exact hq
    have hpos : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < x t := by
      intro t ht
      by_contra hneg
      push Not at hneg
      have hcont : ContinuousOn x (Set.Icc 0 t) := hx.continuous.continuousOn
      have hmem : (0:ℝ) ∈ Set.Icc (x t) (x 0) := ⟨hneg, hx0.le⟩
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1 hcont hmem
      have := inside s ⟨hs.1, le_trans hs.2 ht.2⟩
      exact this hs0
    have hint : (∫ t in (0:ℝ)..1, deriv wf (x t) * deriv y t) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
      · simp
      · intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        simp [deriv_wf_zero (hpos t ht)]
    refine ⟨hpos 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
    simp [ha, hint]

lemma step_lin {p q : Pt} {a : Real.Angle} (prev : Travel wf Set.univ p q a) (r : Pt) :
    Travel wf Set.univ p r
      (a + ((∫ t in (0:ℝ)..1, deriv wf (q.1 + t * (r.1 - q.1)) * (r.2 - q.2) : ℝ) : Real.Angle)) := by
  have h := Travel.step prev (fun t => q.1 + t * (r.1 - q.1)) (fun t => q.2 + t * (r.2 - q.2))
    (by fun_prop) (by fun_prop) (by simp) (fun t _ => Set.mem_univ _)
  have e : ((fun t : ℝ => q.1 + t * (r.1 - q.1)) 1, (fun t : ℝ => q.2 + t * (r.2 - q.2)) 1) = r := by
    ext <;> simp
  have hd : ∀ t : ℝ, deriv (fun t : ℝ => q.2 + t * (r.2 - q.2)) t = r.2 - q.2 := by
    intro t; simp
  rw [e] at h
  simpa [hd] using h

/-- A loop in the plane with angle `1`. -/
lemma loop_angle : ∃ a : Real.Angle, a ≠ 0 ∧ Travel wf Set.univ ((1:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ)) a := by
  obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_slope Real.smoothTransition zero_lt_one
    (Real.smoothTransition.contDiff (n := 1)).continuous.continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)).differentiableOn
  have hc1 : deriv Real.smoothTransition c = 1 := by
    rw [hdc]; simp
  have hdw : deriv wf (-c) = -1 := by
    have hh : wf = fun x => 1 + Real.smoothTransition (-x) := rfl
    rw [hh]
    have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition c) c :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) c).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => Real.smoothTransition (-x))
        (deriv Real.smoothTransition c * (-1)) (-c) := by
      have hd' : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition c) (-(-c)) := by
        rw [neg_neg]; exact hd
      have := hd'.scomp (-c) (hasDerivAt_neg (-c))
      simpa [Function.comp_def] using this
    have h3 := h2.const_add 1
    rw [h3.deriv, hc1]; norm_num
  have hd1 : deriv wf 1 = 0 := deriv_wf_zero zero_lt_one
  have s0 : Travel wf Set.univ ((1:ℝ), (0:ℝ)) ((1:ℝ), (0:ℝ)) 0 := Travel.start (Set.mem_univ _)
  have s1 := step_lin s0 (-c, 0)
  have s2 := step_lin s1 (-c, -1)
  have s3 := step_lin s2 (1, -1)
  have s4 := step_lin s3 (1, 0)
  refine ⟨_, ?_, s4⟩
  simp [hd1, hdw]
  intro h
  rw [Real.Angle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi := Real.pi_gt_three
  have h1 : (n : ℝ) * (2 * Real.pi) = 1 := by simpa using hn
  have : (n : ℝ) ≠ 0 := by
    intro h0; rw [h0] at h1; norm_num at h1
  rcases lt_or_gt_of_ne this with hneg | hpos
  · have : (n : ℝ) ≤ -1 := by
      have : n ≤ -1 := by
        have : n < 0 := by exact_mod_cast hneg
        omega
      exact_mod_cast this
    nlinarith
  · have : (1 : ℝ) ≤ n := by
      have : 1 ≤ n := by
        have : 0 < n := by exact_mod_cast hpos
        omega
      exact_mod_cast this
    nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242239.main) := by
  intro H
  have h := H wf wf_smooth wf_pos 0 ((1:ℝ), (0:ℝ)) (by norm_num)
  obtain ⟨a, ha, hT⟩ := loop_angle
  have hmem : a ∈ hol wf Set.univ ((1:ℝ), (0:ℝ)) := hT
  rw [← h] at hmem
  have := (travel_right hmem (by norm_num)).2
  exact ha this
