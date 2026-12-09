import OMAStatements.S_mo_273746

open OMA.S_mo_273746 Metric Filter Topology

namespace Mo273746

/-- The Euclidean strip `ℝ × [0, 1]`. -/
abbrev Strip := {p : EuclideanSpace ℝ (Fin 2) // 0 ≤ p 1 ∧ p 1 ≤ 1}

/-- The point `(a, b)` of the strip. -/
noncomputable def mk (a b : ℝ) (hb : 0 ≤ b ∧ b ≤ 1) : Strip :=
  ⟨WithLp.toLp 2 ![a, b], by simpa using hb⟩

lemma mk0 (a b : ℝ) (hb : 0 ≤ b ∧ b ≤ 1) : (mk a b hb).1 0 = a := by
  simp [mk]

lemma mk1 (a b : ℝ) (hb : 0 ≤ b ∧ b ≤ 1) : (mk a b hb).1 1 = b := by
  simp [mk]

lemma ext' (p q : Strip) (h0 : p.1 0 = q.1 0) (h1 : p.1 1 = q.1 1) : p = q := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1

lemma dist_eq' (p q : Strip) :
    dist p q = Real.sqrt ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2) := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs]

lemma dist_ge (p q : Strip) : |p.1 0 - q.1 0| ≤ dist p q := by
  rw [dist_eq']
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (p.1 1 - q.1 1)])

lemma dist_le (p q : Strip) : dist p q ≤ |p.1 0 - q.1 0| + 1 := by
  rw [dist_eq']
  have hb : (p.1 1 - q.1 1) ^ 2 ≤ 1 := by nlinarith [p.2.1, p.2.2, q.2.1, q.2.2]
  calc Real.sqrt ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2)
      ≤ Real.sqrt ((|p.1 0 - q.1 0| + 1) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_abs (p.1 0 - q.1 0), abs_nonneg (p.1 0 - q.1 0)])
    _ = |p.1 0 - q.1 0| + 1 := Real.sqrt_sq (by positivity)

lemma dist_vert (p q : Strip) (h : p.1 0 = q.1 0) : dist p q = |p.1 1 - q.1 1| := by
  rw [dist_eq', h, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]

/-! ### The real line is `0`-hyperbolic; the strip is `2`-hyperbolic -/

lemma line4 (a b c e : ℝ) :
    |a - e| + |c - e| - |a - c| ≤ |a - e| + |b - e| - |a - b| ∨
    |b - e| + |c - e| - |b - c| ≤ |a - e| + |b - e| - |a - b| := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  rcases abs_cases (a - e) with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases abs_cases (b - e) with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases abs_cases (c - e) with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases abs_cases (a - b) with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases abs_cases (a - c) with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases abs_cases (b - c) with ⟨_, _⟩ | ⟨_, _⟩ <;>
  linarith

lemma strip_hyp : IsHyperbolic Strip 2 := by
  intro w x y z
  unfold gromovProduct
  have a1 := dist_ge x w
  have a2 := dist_le x w
  have a3 := dist_ge y w
  have a4 := dist_le y w
  have a5 := dist_ge z w
  have a6 := dist_le z w
  have a7 := dist_ge x y
  have a8 := dist_le x y
  have a9 := dist_ge x z
  have a10 := dist_le x z
  have a11 := dist_ge y z
  have a12 := dist_le y z
  rcases line4 (x.1 0) (y.1 0) (z.1 0) (w.1 0) with h | h
  · have := min_le_left ((dist x w + dist z w - dist x z) / 2) ((dist y w + dist z w - dist y z) / 2)
    linarith
  · have := min_le_right ((dist x w + dist z w - dist x z) / 2) ((dist y w + dist z w - dist y z) / 2)
    linarith

/-! ### Clamping to `[0, 1]` -/

/-- Clamp a real number to `[0, 1]`. -/
noncomputable def clamp (t : ℝ) : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)

lemma clamp_mem (t : ℝ) : 0 ≤ clamp t ∧ clamp t ≤ 1 := (Set.projIcc (0 : ℝ) 1 zero_le_one t).2

lemma clamp_of_mem {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 1) : clamp t = t := by
  unfold clamp
  rw [Set.projIcc_of_mem zero_le_one h]

lemma clamp_lip (s t : ℝ) : |clamp s - clamp t| ≤ |s - t| :=
  Set.abs_projIcc_sub_projIcc zero_le_one

lemma clamp_mono : Monotone clamp := fun _ _ hst => Set.monotone_projIcc zero_le_one hst

/-! ### The strip is a geodesic space -/

lemma geod_mem (x y : Strip) (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) :
    0 ≤ x.1 1 + c * (y.1 1 - x.1 1) ∧ x.1 1 + c * (y.1 1 - x.1 1) ≤ 1 := by
  have hx := x.2
  have hy := y.2
  constructor
  · nlinarith [mul_nonneg hc.1 hy.1, mul_nonneg (sub_nonneg.mpr hc.2) hx.1]
  · nlinarith [mul_nonneg hc.1 (sub_nonneg.mpr hy.2), mul_nonneg (sub_nonneg.mpr hc.2)
      (sub_nonneg.mpr hx.2)]

/-- The segment from `x` to `y`, parametrized by arc length. -/
noncomputable def geod (x y : Strip) (t : ℝ) : Strip :=
  mk (x.1 0 + clamp (t / dist x y) * (y.1 0 - x.1 0)) (x.1 1 + clamp (t / dist x y) * (y.1 1 - x.1 1))
    (geod_mem x y _ (clamp_mem _))

lemma strip_geod : IsGeodesicSpace Strip := by
  intro x y
  refine ⟨geod x y, ?_, ?_, ?_⟩
  · have hc : clamp (0 / dist x y) = 0 := by
      rw [zero_div]
      exact clamp_of_mem ⟨le_rfl, zero_le_one⟩
    apply ext'
    · rw [geod, mk0, hc]
      ring
    · rw [geod, mk1, hc]
      ring
  · by_cases hd : dist x y = 0
    · have hxy : x = y := dist_eq_zero.mp hd
      have hc : clamp (dist x y / dist x y) = 0 := by
        rw [hd, zero_div]
        exact clamp_of_mem ⟨le_rfl, zero_le_one⟩
      apply ext'
      · rw [geod, mk0, hc, hxy]
        ring
      · rw [geod, mk1, hc, hxy]
        ring
    · have hc : clamp (dist x y / dist x y) = 1 := by
        rw [div_self hd]
        exact clamp_of_mem ⟨zero_le_one, le_rfl⟩
      apply ext'
      · rw [geod, mk0, hc]
        ring
      · rw [geod, mk1, hc]
        ring
  · intro s hs t ht
    have hd2 : dist x y ^ 2 = (y.1 0 - x.1 0) ^ 2 + (y.1 1 - x.1 1) ^ 2 := by
      rw [dist_eq', Real.sq_sqrt (by positivity)]
      ring
    have key : dist (geod x y s) (geod x y t) =
        |clamp (s / dist x y) - clamp (t / dist x y)| * dist x y := by
      rw [dist_eq' (geod x y s) (geod x y t), geod, geod, mk0, mk0, mk1, mk1]
      have e : (x.1 0 + clamp (s / dist x y) * (y.1 0 - x.1 0) -
            (x.1 0 + clamp (t / dist x y) * (y.1 0 - x.1 0))) ^ 2 +
          (x.1 1 + clamp (s / dist x y) * (y.1 1 - x.1 1) -
            (x.1 1 + clamp (t / dist x y) * (y.1 1 - x.1 1))) ^ 2 =
          ((clamp (s / dist x y) - clamp (t / dist x y)) * dist x y) ^ 2 := by
        rw [mul_pow, hd2]
        ring
      rw [e, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg dist_nonneg]
    rw [key]
    by_cases hd : dist x y = 0
    · have hs0 : s = 0 := by
        have := hs.2
        rw [hd] at this
        linarith [hs.1]
      have ht0 : t = 0 := by
        have := ht.2
        rw [hd] at this
        linarith [ht.1]
      rw [hd, hs0, ht0]
      simp
    · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
      have hs' : s / dist x y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1 hpos.le, (div_le_one hpos).mpr hs.2⟩
      have ht' : t / dist x y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 hpos.le, (div_le_one hpos).mpr ht.2⟩
      rw [clamp_of_mem hs', clamp_of_mem ht', ← sub_div, abs_div, abs_of_pos hpos,
        div_mul_cancel₀ _ hd]

/-! ### The ray, its Busemann function, horoball and horosphere -/

/-- The geodesic ray `t ↦ (t, 0)`. -/
noncomputable def ray (t : ℝ) : Strip := mk t 0 ⟨le_rfl, zero_le_one⟩

lemma ray_geod : IsGeodesicRay ray := by
  intro s t _ _
  rw [dist_eq', ray, ray, mk0, mk0, mk1, mk1, sub_self, zero_pow two_ne_zero, add_zero,
    Real.sqrt_sq_eq_abs]

lemma busemann_eq (p : Strip) : busemann ray p = -(p.1 0) := by
  unfold busemann
  apply Tendsto.limUnder_eq
  have hb := p.2
  have hdist : ∀ t, dist p (ray t) = Real.sqrt ((p.1 0 - t) ^ 2 + (p.1 1) ^ 2) := by
    intro t
    rw [dist_eq', ray, mk0, mk1, sub_zero]
  have hlow : ∀ t, p.1 0 ≤ t → -(p.1 0) ≤ dist p (ray t) - t := by
    intro t ht
    have h1 : |p.1 0 - t| ≤ dist p (ray t) := by
      rw [hdist]
      exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (p.1 1)])
    rw [abs_of_nonpos (by linarith)] at h1
    linarith
  have hup : ∀ t, p.1 0 < t → dist p (ray t) - t ≤ -(p.1 0) + (t - p.1 0)⁻¹ := by
    intro t ht
    have hu : 0 < t - p.1 0 := by linarith
    have huv : (t - p.1 0) * (t - p.1 0)⁻¹ = 1 := mul_inv_cancel₀ hu.ne'
    have hv : 0 < (t - p.1 0)⁻¹ := inv_pos.mpr hu
    have hb2 : (p.1 1) ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
    have h1 : dist p (ray t) ≤ (t - p.1 0) + (t - p.1 0)⁻¹ := by
      rw [hdist]
      calc Real.sqrt ((p.1 0 - t) ^ 2 + (p.1 1) ^ 2)
          ≤ Real.sqrt (((t - p.1 0) + (t - p.1 0)⁻¹) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((t - p.1 0)⁻¹)])
        _ = (t - p.1 0) + (t - p.1 0)⁻¹ := Real.sqrt_sq (by positivity)
    linarith
  have hlim : Tendsto (fun t : ℝ => -(p.1 0) + (t - p.1 0)⁻¹) atTop (𝓝 (-(p.1 0))) := by
    have h1 : Tendsto (fun t : ℝ => t - p.1 0) atTop atTop :=
      tendsto_atTop_atTop.mpr (fun c => ⟨c + p.1 0, fun t ht => by linarith⟩)
    have h2 := (tendsto_const_nhds : Tendsto (fun _ : ℝ => -(p.1 0)) atTop (𝓝 (-(p.1 0)))).add
      (tendsto_inv_atTop_zero.comp h1)
    rw [add_zero] at h2
    exact h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (eventually_atTop.mpr ⟨p.1 0, fun t ht => hlow t ht⟩)
    (eventually_atTop.mpr ⟨p.1 0 + 1, fun t ht => hup t (by linarith)⟩)

lemma mem_horosphere (p : Strip) : p ∈ horosphere ray ↔ p.1 0 = 0 := by
  show busemann ray p = 0 ↔ _
  rw [busemann_eq, neg_eq_zero]

lemma not_mem_horoball (p : Strip) : p ∉ horoball ray ↔ p.1 0 < 0 := by
  show ¬ (busemann ray p ≤ 0) ↔ _
  rw [busemann_eq, not_le, neg_pos]

/-! ### The nearest point projection -/

/-- The projection `(x, s) ↦ (0, s)`. -/
noncomputable def proj (p : Strip) : Strip := mk 0 (p.1 1) p.2

lemma proj_nearest : IsNearestProj (horosphere ray) proj := by
  intro p
  constructor
  · rw [mem_horosphere, proj, mk0]
  · intro h hh hne
    rw [mem_horosphere] at hh
    have h1 : h.1 1 ≠ p.1 1 := by
      intro e
      apply hne
      exact ext' h (proj p) (by rw [hh, proj, mk0]) (by rw [e, proj, mk1])
    rw [dist_eq', dist_eq', proj, mk0, mk1, hh]
    apply Real.sqrt_lt_sqrt (by positivity)
    have hpos : 0 < (p.1 1 - h.1 1) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm h1))))
    have e : (p.1 1 - p.1 1) ^ 2 = 0 := by ring
    linarith

/-! ### The vertical path -/

/-- The vertical path `t ↦ (-2, t)`. -/
noncomputable def vpath (t : ℝ) : Strip := mk (-2) (clamp t) (clamp_mem t)

lemma vpath0 (t : ℝ) : (vpath t).1 0 = -2 := mk0 _ _ _

lemma vpath1 (t : ℝ) : (vpath t).1 1 = clamp t := mk1 _ _ _

lemma proj0 (p : Strip) : (proj p).1 0 = 0 := mk0 _ _ _

lemma proj1 (p : Strip) : (proj p).1 1 = p.1 1 := mk1 _ _ _

lemma vpath_dist (s t : ℝ) : dist (vpath s) (vpath t) = |clamp s - clamp t| := by
  rw [dist_vert (vpath s) (vpath t) (by rw [vpath0, vpath0]), vpath1, vpath1]

lemma pvpath_dist (s t : ℝ) : dist (proj (vpath s)) (proj (vpath t)) = |clamp s - clamp t| := by
  rw [dist_vert (proj (vpath s)) (proj (vpath t)) (by rw [proj0, proj0]), proj1, proj1,
    vpath1, vpath1]

lemma vpath_cont : ContinuousOn vpath (Set.Icc 0 1) := by
  have hl : LipschitzWith 1 vpath := LipschitzWith.of_dist_le_mul (fun s t => by
    rw [NNReal.coe_one, one_mul, vpath_dist, Real.dist_eq]
    exact clamp_lip s t)
  exact hl.continuous.continuousOn

lemma vpath_ok (t : ℝ) : vpath t ∉ horoball ray ∧ 1 ≤ infDist (vpath t) (horosphere ray) := by
  constructor
  · rw [not_mem_horoball, vpath0]
    norm_num
  · have hne : (horosphere ray).Nonempty := ⟨proj (vpath t), (proj_nearest (vpath t)).1⟩
    rw [le_infDist hne]
    intro h hh
    rw [mem_horosphere] at hh
    have := dist_ge (vpath t) h
    rw [vpath0, hh] at this
    norm_num at this
    linarith

lemma var_eq (f : ℝ → Strip) (hf : ∀ s t, dist (f s) (f t) = |clamp s - clamp t|) :
    eVariationOn f (Set.Icc 0 1) = 1 := by
  have hed : ∀ s t, edist (f s) (f t) = edist (clamp s) (clamp t) := by
    intro s t
    rw [edist_dist, edist_dist, hf, Real.dist_eq]
  have e : eVariationOn f (Set.Icc 0 1) = eVariationOn clamp (Set.Icc 0 1) := by
    unfold eVariationOn
    simp_rw [hed]
  rw [e]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have := (clamp_mono.monotoneOn (Set.Icc (0 : ℝ) 1)).eVariationOn_eq h0 h1
  rw [Set.inter_self, clamp_of_mem h1, clamp_of_mem h0, sub_zero, ENNReal.ofReal_one] at this
  exact this

end Mo273746

open Mo273746

theorem OMA.solution : type_of% @OMA.S_mo_273746.main := by
  constructor
  · intro H
    have H' := H Strip
    unfold ExpContraction at H'
    obtain ⟨α, hα, hcon⟩ := H' 2 strip_hyp strip_geod ray ray_geod proj proj_nearest
    have h := hcon 1 one_pos vpath vpath_cont (fun t _ => vpath_ok t)
    have hc : eVariationOn (proj ∘ vpath) (Set.Icc 0 1) = 1 :=
      var_eq (proj ∘ vpath) (fun s t => pvpath_dist s t)
    rw [hc, var_eq vpath vpath_dist, mul_one, ENNReal.one_le_ofReal] at h
    have h2 : Real.exp (-(α * 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  · intro H
    have H' := H Strip
    unfold ExpDivergence at H'
    obtain ⟨α, hα, hcon⟩ := H' 2 strip_hyp strip_geod ray ray_geod proj proj_nearest
    have h := hcon 1 one_pos vpath vpath_cont (fun t _ => vpath_ok t)
    rw [pvpath_dist, vpath_dist, clamp_of_mem (t := 0) ⟨le_rfl, zero_le_one⟩,
      clamp_of_mem (t := 1) ⟨zero_le_one, le_rfl⟩, zero_sub, abs_neg, abs_one, mul_one] at h
    have h2 : 1 < Real.exp (α * 1) := Real.one_lt_exp_iff.mpr (by linarith)
    linarith
