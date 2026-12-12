import OMAStatements.S_mo_223016

open OMA.S_mo_223016

private noncomputable def f0 (p : V) : ℝ :=
  1 + (p.2.1 * Real.cos p.1 + p.2.2 * Real.sin p.1) ^ 2

private lemma deriv_f0_line (t x y : ℝ) :
    deriv (fun s : ℝ => f0 (t, s * x, s * y)) 0 = 0 := by
  have hfn : (fun s : ℝ => f0 (t, s * x, s * y)) =
      (fun s : ℝ => 1 + (x * Real.cos t + y * Real.sin t) ^ 2 * s ^ 2) := by
    ext s
    unfold f0
    ring
  rw [hfn]
  have hd : HasDerivAt (fun s : ℝ => 1 + (x * Real.cos t + y * Real.sin t) ^ 2 * s ^ 2)
      ((x * Real.cos t + y * Real.sin t) ^ 2 * (2 * (0 : ℝ))) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * (0 : ℝ)) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    have h2 := h1.const_mul ((x * Real.cos t + y * Real.sin t) ^ 2)
    simpa using h2.const_add (1 : ℝ)
  rw [hd.deriv]
  ring

private lemma K_f0 (t : ℝ) (a b : V) :
    K f0 t a b = -2 * ((a.1 * b.2.1 - b.1 * a.2.1) * Real.cos t +
      (a.1 * b.2.2 - b.1 * a.2.2) * Real.sin t) ^ 2 := by
  unfold K
  set c : ℝ := (a.1 * b.2.1 - b.1 * a.2.1) * Real.cos t +
    (a.1 * b.2.2 - b.1 * a.2.2) * Real.sin t
  have hfn : (fun s : ℝ => f0 (t, s * (a.1 * b.2.1 - b.1 * a.2.1),
      s * (a.1 * b.2.2 - b.1 * a.2.2))) = (fun s : ℝ => 1 + c ^ 2 * s ^ 2) := by
    ext s
    unfold f0
    dsimp [c]
    ring
  rw [hfn]
  have hd1 : deriv (fun s : ℝ => 1 + c ^ 2 * s ^ 2) = fun s : ℝ => 2 * c ^ 2 * s := by
    ext s
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s ^ (2 - 1)) s := hasDerivAt_pow 2 s
    have h2 := (h1.const_mul (c ^ 2)).const_add (1 : ℝ)
    rw [h2.deriv]
    ring
  rw [hd1]
  have hd2 : HasDerivAt (fun s : ℝ => 2 * c ^ 2 * s) (2 * c ^ 2 * 1) 0 := by
    exact (hasDerivAt_id (0 : ℝ)).const_mul (2 * c ^ 2)
  rw [hd2.deriv]
  ring

private lemma K_f0_ge_neg_two (t : ℝ) (a b : V) (hfr : frame a b) :
    -2 ≤ K f0 t a b := by
  rw [K_f0]
  rcases hfr with ⟨ha, hb, hab⟩
  unfold dot at ha hb hab
  set u := a.1 * b.2.1 - b.1 * a.2.1
  set w := a.1 * b.2.2 - b.1 * a.2.2
  set r := a.2.1 * b.2.2 - b.2.1 * a.2.2
  have hlag : u ^ 2 + w ^ 2 + r ^ 2 =
      (a.1 * a.1 + a.2.1 * a.2.1 + a.2.2 * a.2.2) *
      (b.1 * b.1 + b.2.1 * b.2.1 + b.2.2 * b.2.2) -
      (a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2) ^ 2 := by
    dsimp [u, w, r]; ring
  rw [ha, hb, hab] at hlag
  have huw : u ^ 2 + w ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
  have hcs : (u * Real.cos t + w * Real.sin t) ^ 2 ≤
      (u ^ 2 + w ^ 2) * (Real.cos t ^ 2 + Real.sin t ^ 2) := by
    nlinarith [sq_nonneg (u * Real.sin t - w * Real.cos t)]
  rw [Real.cos_sq_add_sin_sq] at hcs
  nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223016.main) := by
  intro hmain
  have hf_smooth : ContDiff ℝ ⊤ f0 := by
    unfold f0
    fun_prop
  have hf_pos : ∀ p : V, 0 < f0 p := by
    intro p
    unfold f0
    positivity
  have hf_axis : ∀ t : ℝ, f0 (t, 0, 0) = 1 := by
    intro t
    unfold f0
    simp
  have hf_deriv : ∀ t x y : ℝ, deriv (fun s : ℝ => f0 (t, s * x, s * y)) 0 = 0 :=
    deriv_f0_line
  have hex : ∃ v : ℝ → V, ContDiff ℝ ⊤ v ∧ ∀ t, least f0 t (v t) := by
    refine ⟨fun t => (0, Real.cos t, Real.sin t), by fun_prop, ?_⟩
    intro t
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · unfold axis dot; norm_num
    · unfold dot
      have hsc := Real.cos_sq_add_sin_sq t
      nlinarith
    · unfold axis dot; ring
    · intro a b hfr
      have hge := K_f0_ge_neg_two t a b hfr
      have heq : K f0 t axis (0, Real.cos t, Real.sin t) = -2 := by
        rw [K_f0]
        unfold axis
        have hsc := Real.cos_sq_add_sin_sq t
        have h1 : (1 * Real.cos t - 0 * 0) * Real.cos t +
            (1 * Real.sin t - 0 * 0) * Real.sin t = 1 := by nlinarith
        rw [h1]
        ring
      linarith
  obtain ⟨v, hv⟩ := hmain f0 hf_smooth hf_pos hf_axis hf_deriv hex
  have h0 := hv 0
  have hpi := hv (Real.pi / 2)
  have hframe0 : frame axis (0, 1, 0) := by unfold axis frame dot; norm_num
  have hframe1 : frame axis (0, 0, 1) := by unfold axis frame dot; norm_num
  have hk0 := h0.2 axis (0, 1, 0) hframe0
  have hk1 := hpi.2 axis (0, 0, 1) hframe1
  rw [K_f0, K_f0] at hk0 hk1
  unfold axis at hk0 hk1
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two] at hk0 hk1
  have hv_norm : dot v v = 1 := h0.1.2.1
  unfold dot at hv_norm
  nlinarith [sq_nonneg v.1]
