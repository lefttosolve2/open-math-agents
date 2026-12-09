import OMAStatements.S_mo_358064

open OMA.S_mo_358064 Set

namespace OMA.P_mo_358064

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A-priori bound for a geodesic with small initial velocity: it stays in a small ball and its
speed stays small, as long as `Γ` is bounded by `K` on the ball. -/
theorem geo_bound (Γ : E → E →L[ℝ] E →L[ℝ] E) (γ dγ : ℝ → E) (y : E) {K r β : ℝ}
    (hK : 0 < K) (hβ : 0 < β) (hKβ : 2 * K * β ≤ 1) (hr : 2 * β < r)
    (hΓ : ∀ z, ‖z - y‖ < r → ‖Γ z‖ ≤ K)
    (h0 : γ 0 = y) (hd0 : 2 * ‖dγ 0‖ ≤ β) (hg : IsGeodesicOn01 Γ γ dγ) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - y‖ ≤ β * (1 + t) ∧ 2 * ‖dγ t‖ ≤ β * (1 + t) := by
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => (γ s - y, (2 : ℝ) • dγ s))
      (dγ t, (2 : ℝ) • (-(Γ (γ t) (dγ t) (dγ t)))) t := by
    intro t ht
    obtain ⟨h1, h2⟩ := hg t ht
    exact (h1.sub_const y).prodMk (h2.const_smul (2 : ℝ))
  have hB : ∀ t : ℝ, HasDerivAt (fun s : ℝ => β * (1 + s)) β t := by
    intro t
    have := ((hasDerivAt_id' t).const_add 1).const_mul β
    simpa using this
  have key := image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    (f := fun s => (γ s - y, (2 : ℝ) • dγ s)) (a := 0) (b := 1)
    (f' := fun t => (dγ t, (2 : ℝ) • (-(Γ (γ t) (dγ t) (dγ t)))))
    (B := fun s => β * (1 + s)) (B' := fun _ => β)
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by
      simp only [Prod.norm_mk, h0, sub_self, norm_zero, norm_smul, Real.norm_eq_abs, abs_two,
        add_zero, mul_one]
      exact max_le hβ.le hd0)
    hB
    (by
      intro t ht hFt
      simp only [Prod.norm_mk, norm_smul, Real.norm_eq_abs, abs_two, norm_neg] at hFt ⊢
      have hγt : ‖γ t - y‖ ≤ β * (1 + t) := by
        rw [← hFt]
        exact le_max_left _ _
      have hdt : 2 * ‖dγ t‖ ≤ β * (1 + t) := by
        rw [← hFt]
        exact le_max_right _ _
      have ht1 : t < 1 := ht.2
      have ht0 : 0 ≤ t := ht.1
      have hin : ‖γ t - y‖ < r := by nlinarith
      have hΓt := hΓ _ hin
      have hu : ‖dγ t‖ < β := by nlinarith
      have hu0 : 0 ≤ ‖dγ t‖ := norm_nonneg _
      have hacc : ‖Γ (γ t) (dγ t) (dγ t)‖ ≤ K * ‖dγ t‖ * ‖dγ t‖ := by
        calc ‖Γ (γ t) (dγ t) (dγ t)‖ ≤ ‖Γ (γ t)‖ * ‖dγ t‖ * ‖dγ t‖ :=
              ContinuousLinearMap.le_opNorm₂ _ _ _
          _ ≤ K * ‖dγ t‖ * ‖dγ t‖ := by gcongr
      have h2K : 2 * K * ‖dγ t‖ ≤ 1 := by nlinarith
      have hsq : 2 * (K * ‖dγ t‖ * ‖dγ t‖) ≤ ‖dγ t‖ := by nlinarith
      exact max_lt hu (by linarith))
  intro t ht
  have h := key ht
  simp only [Prod.norm_mk, norm_smul, Real.norm_eq_abs, abs_two] at h
  exact ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩

/-- Second-order Taylor estimate for the geodesic: `‖γ(1) - y - γ'(0)‖ ≤ K β² / 2`. -/
theorem geo_taylor (Γ : E → E →L[ℝ] E →L[ℝ] E) (γ dγ : ℝ → E) (y : E) {K r β : ℝ}
    (hK : 0 < K) (hβ : 0 < β) (hKβ : 2 * K * β ≤ 1) (hr : 2 * β < r)
    (hΓ : ∀ z, ‖z - y‖ < r → ‖Γ z‖ ≤ K)
    (h0 : γ 0 = y) (hd0 : 2 * ‖dγ 0‖ ≤ β) (hg : IsGeodesicOn01 Γ γ dγ) :
    ‖γ 1 - y - dγ 0‖ ≤ K * β ^ 2 / 2 := by
  have hb := geo_bound Γ γ dγ y hK hβ hKβ hr hΓ h0 hd0 hg
  have hacc : ∀ t ∈ Icc (0 : ℝ) 1, ‖-(Γ (γ t) (dγ t) (dγ t))‖ ≤ K * β ^ 2 := by
    intro t ht
    obtain ⟨h1, h2⟩ := hb t ht
    have ht1 : t ≤ 1 := ht.2
    have ht0 : 0 ≤ t := ht.1
    have hin : ‖γ t - y‖ < r := by nlinarith
    have hΓt := hΓ _ hin
    have hu : ‖dγ t‖ ≤ β := by nlinarith
    have hu0 : 0 ≤ ‖dγ t‖ := norm_nonneg _
    rw [norm_neg]
    calc ‖Γ (γ t) (dγ t) (dγ t)‖ ≤ ‖Γ (γ t)‖ * ‖dγ t‖ * ‖dγ t‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ K * β * β := by gcongr
      _ = K * β ^ 2 := by ring
  have s1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖dγ t - dγ 0‖ ≤ K * β ^ 2 * t := by
    have := norm_image_sub_le_of_norm_deriv_right_le_segment (f := dγ) (a := 0) (b := 1)
      (f' := fun t => -(Γ (γ t) (dγ t) (dγ t))) (C := K * β ^ 2)
      (fun t ht => (hg t ht).2.continuousAt.continuousWithinAt)
      (fun t ht => (hg t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt)
      (fun t ht => hacc t (Ico_subset_Icc_self ht))
    intro t ht
    simpa using this t ht
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => γ s - y - s • dγ 0) (dγ t - dγ 0) t := by
    intro t ht
    have := ((hg t ht).1.sub_const y).sub ((hasDerivAt_id' t).smul_const (dγ 0))
    rwa [one_smul] at this
  have hB : ∀ t : ℝ, HasDerivAt (fun s : ℝ => K * β ^ 2 * (s * s) / 2) (K * β ^ 2 * t) t := by
    intro t
    have := (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (K * β ^ 2)).div_const 2
    refine this.congr_deriv ?_
    ring
  have s2 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun s => γ s - y - s • dγ 0) (a := 0) (b := 1) (f' := fun t => dγ t - dγ 0)
    (B := fun s => K * β ^ 2 * (s * s) / 2) (B' := fun t => K * β ^ 2 * t)
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [h0]) hB (fun t ht => s1 t (Ico_subset_Icc_self ht))
  have h1 := s2 (x := 1) ⟨zero_le_one, le_rfl⟩
  simpa using h1

/-- A-priori bound for the exact flow: it moves at most at speed `2 (M + 1)`. -/
theorem flow_bound (V : E → E) (φ : ℝ → E) (y : E) {M r h : ℝ} (hM : 0 ≤ M)
    (hr : 2 * (M + 1) * h < r) (hV : ∀ z, ‖z - y‖ < r → ‖V z‖ ≤ M)
    (h0 : φ 0 = y) (hφ : ∀ t ∈ Icc 0 h, HasDerivAt φ (V (φ t)) t) :
    ∀ t ∈ Icc 0 h, ‖φ t - y‖ ≤ 2 * (M + 1) * t := by
  have hB : ∀ t : ℝ, HasDerivAt (fun s : ℝ => 2 * (M + 1) * s) (2 * (M + 1)) t := by
    intro t
    simpa using (hasDerivAt_id' t).const_mul (2 * (M + 1))
  exact image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    (f := fun s => φ s - y) (a := 0) (b := h) (f' := fun t => V (φ t))
    (B := fun s => 2 * (M + 1) * s) (B' := fun _ => 2 * (M + 1))
    (fun t ht => ((hφ t ht).sub_const y).continuousAt.continuousWithinAt)
    (fun t ht => ((hφ t (Ico_subset_Icc_self ht)).sub_const y).hasDerivWithinAt)
    (by simp [h0]) hB
    (by
      intro t ht hft
      have ht2 : t < h := ht.2
      have hle : 2 * (M + 1) * t ≤ 2 * (M + 1) * h := by
        apply mul_le_mul_of_nonneg_left ht2.le
        linarith
      have hlt : ‖φ t - y‖ < r := by
        have : ‖φ t - y‖ = 2 * (M + 1) * t := hft
        linarith
      have := hV _ hlt
      show ‖V (φ t)‖ < 2 * (M + 1)
      linarith)

/-- Second-order Taylor estimate for the exact flow. -/
theorem flow_taylor (V : E → E) (φ : ℝ → E) (y : E) {M r h L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hh : 0 ≤ h) (hr : 2 * (M + 1) * h < r) (hV : ∀ z, ‖z - y‖ < r → ‖V z‖ ≤ M)
    (hLip : ∀ z, ‖z - y‖ < r → ‖V z - V y‖ ≤ L * ‖z - y‖)
    (h0 : φ 0 = y) (hφ : ∀ t ∈ Icc 0 h, HasDerivAt φ (V (φ t)) t) :
    ‖φ h - y - h • V y‖ ≤ L * (M + 1) * h ^ 2 := by
  have hb := flow_bound V φ y hM hr hV h0 hφ
  have hderiv : ∀ t ∈ Icc 0 h,
      HasDerivAt (fun s => φ s - y - s • V y) (V (φ t) - V y) t := by
    intro t ht
    have := ((hφ t ht).sub_const y).sub ((hasDerivAt_id' t).smul_const (V y))
    rwa [one_smul] at this
  have hB : ∀ t : ℝ, HasDerivAt (fun s : ℝ => L * (M + 1) * (s * s))
      (2 * L * (M + 1) * t) t := by
    intro t
    have := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (L * (M + 1))
    refine this.congr_deriv ?_
    ring
  have s2 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun s => φ s - y - s • V y) (a := 0) (b := h) (f' := fun t => V (φ t) - V y)
    (B := fun s => L * (M + 1) * (s * s)) (B' := fun t => 2 * L * (M + 1) * t)
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [h0]) hB
    (by
      intro t ht
      have htI : t ∈ Icc 0 h := Ico_subset_Icc_self ht
      have h1 := hb t htI
      have hle : 2 * (M + 1) * t ≤ 2 * (M + 1) * h := by
        apply mul_le_mul_of_nonneg_left htI.2
        linarith
      have hlt : ‖φ t - y‖ < r := by linarith
      have h2 := hLip _ hlt
      have h3 : L * ‖φ t - y‖ ≤ L * (2 * (M + 1) * t) := mul_le_mul_of_nonneg_left h1 hL
      show ‖V (φ t) - V y‖ ≤ 2 * L * (M + 1) * t
      nlinarith)
  have h1 := s2 (x := h) ⟨hh, le_rfl⟩
  have e : L * (M + 1) * h ^ 2 = L * (M + 1) * (h * h) := by ring
  rw [e]
  exact h1

/-- The upper bound: local error `O(h²)`, locally uniformly in the base point. -/
theorem upper : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Γ : E → E →L[ℝ] E →L[ℝ] E) (V : E → E), Continuous Γ → ContDiff ℝ 1 V →
      ∀ x : E, ∃ δ > 0, ∃ C : ℝ, ∀ y : E, dist y x < δ → ∀ h : ℝ, 0 < h → h ≤ δ →
        ∀ z₁ z₂ : E, IsExpValue Γ y (h • V y) z₁ → IsFlowValue V y h z₂ →
          ‖z₁ - z₂‖ ≤ C * h ^ 2 := by
  intro E _ _ Γ V hΓ hV x
  -- `Γ` is bounded near `x`
  obtain ⟨r₁, hr₁, hΓr⟩ : ∃ r₁ > 0, ∀ z, dist z x < r₁ → ‖Γ z‖ ≤ ‖Γ x‖ + 1 := by
    obtain ⟨δ, hδ, h⟩ :=
      (Metric.continuous_iff (β := E →L[ℝ] E →L[ℝ] E) (f := Γ)).1 hΓ x 1 one_pos
    refine ⟨δ, hδ, fun z hz => ?_⟩
    have h1 : ‖Γ z - Γ x‖ < 1 := by
      calc ‖Γ z - Γ x‖ = dist (Γ z) (Γ x) := (dist_eq_norm (Γ z) (Γ x)).symm
        _ < 1 := h z hz
    have h2 : ‖Γ z‖ ≤ ‖Γ x‖ + ‖Γ z - Γ x‖ := by
      calc ‖Γ z‖ = ‖Γ x + (Γ z - Γ x)‖ := by congr 1; abel
        _ ≤ ‖Γ x‖ + ‖Γ z - Γ x‖ := norm_add_le (Γ x) (Γ z - Γ x)
    linarith
  -- `V` is Lipschitz near `x`
  obtain ⟨L, t, ht, hLip⟩ := (hV.contDiffAt (x := x)).exists_lipschitzOnWith
  obtain ⟨r₂, hr₂, hball⟩ := Metric.mem_nhds_iff.1 ht
  set r := min r₁ r₂ with hrdef
  have hr : 0 < r := lt_min hr₁ hr₂
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hLip' : ∀ z z', dist z x < r → dist z' x < r → ‖V z - V z'‖ ≤ L * ‖z - z'‖ := by
    intro z z' hz hz'
    have hz2 : z ∈ t := hball (Metric.mem_ball.2 (lt_of_lt_of_le hz (min_le_right _ _)))
    have hz2' : z' ∈ t := hball (Metric.mem_ball.2 (lt_of_lt_of_le hz' (min_le_right _ _)))
    have := hLip.dist_le_mul z hz2 z' hz2'
    simpa [dist_eq_norm] using this
  set M := ‖V x‖ + L * r with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hVM : ∀ z, dist z x < r → ‖V z‖ ≤ M := by
    intro z hz
    have h1 := hLip' z x hz (by simpa using hr)
    have h2 := norm_sub_norm_le (V z) (V x)
    have h3 : ‖z - x‖ ≤ r := by rw [← dist_eq_norm]; exact hz.le
    have h4 : L * ‖z - x‖ ≤ L * r := mul_le_mul_of_nonneg_left h3 hL0
    linarith
  set K := ‖Γ x‖ + 1 with hKdef
  have hK : 0 < K := by positivity
  set A := M + 1 with hAdef
  have hA : 0 < A := by positivity
  refine ⟨min (r / 2) (min (r / (16 * A)) (1 / (4 * K * A))), ?_,
    2 * K * A ^ 2 + L * A, ?_⟩
  · apply lt_min (by positivity) (lt_min (by positivity) (by positivity))
  intro y hy h hh hhδ z₁ z₂ hz₁ hz₂
  have hδ1 : min (r / 2) (min (r / (16 * A)) (1 / (4 * K * A))) ≤ r / 2 := min_le_left _ _
  have hδ2 : min (r / 2) (min (r / (16 * A)) (1 / (4 * K * A))) ≤ r / (16 * A) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ3 : min (r / 2) (min (r / (16 * A)) (1 / (4 * K * A))) ≤ 1 / (4 * K * A) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hyx : dist y x < r / 2 := lt_of_lt_of_le hy hδ1
  -- points of the ball of radius `r / 2` around `y` lie in the ball of radius `r` around `x`
  have hin : ∀ z, ‖z - y‖ < r / 2 → dist z x < r := by
    intro z hz
    have h1 := dist_triangle z y x
    rw [dist_eq_norm z y] at h1
    linarith
  have hyr : dist y x < r := by linarith
  have hVy : ‖V y‖ ≤ M := hVM y hyr
  have hh1 : h ≤ r / (16 * A) := le_trans hhδ hδ2
  have hh2 : h ≤ 1 / (4 * K * A) := le_trans hhδ hδ3
  have hAh : 16 * A * h ≤ r := by
    rw [le_div_iff₀ (by positivity)] at hh1
    linarith
  have hKAh : 4 * K * A * h ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hh2
    linarith
  obtain ⟨γ, dγ, hγ0, hdγ0, hgeo, hγ1⟩ := hz₁
  obtain ⟨φ, hφ0, hφ, hφh⟩ := hz₂
  -- the geodesic step
  have hgeo_est : ‖γ 1 - y - dγ 0‖ ≤ K * (2 * h * A) ^ 2 / 2 := by
    refine geo_taylor Γ γ dγ y (r := r / 2) hK (by positivity) ?_ ?_ ?_ hγ0 ?_ hgeo
    · nlinarith
    · nlinarith
    · intro z hz
      exact hΓr z (lt_of_lt_of_le (hin z hz) (min_le_left _ _))
    · rw [hdγ0, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
      nlinarith
  -- the exact flow
  have hflow_est : ‖φ h - y - h • V y‖ ≤ L * (M + 1) * h ^ 2 := by
    refine flow_taylor V φ y (r := r / 2) hM0 hL0 hh.le ?_ ?_ ?_ hφ0 hφ
    · nlinarith
    · intro z hz
      exact hVM z (hin z hz)
    · intro z hz
      exact hLip' z y (hin z hz) hyr
  rw [← hγ1, ← hφh]
  have hsplit : γ 1 - φ h = (γ 1 - y - dγ 0) - (φ h - y - h • V y) := by
    rw [hdγ0]
    abel
  rw [hsplit]
  calc ‖(γ 1 - y - dγ 0) - (φ h - y - h • V y)‖
      ≤ ‖γ 1 - y - dγ 0‖ + ‖φ h - y - h • V y‖ := norm_sub_le _ _
    _ ≤ K * (2 * h * A) ^ 2 / 2 + L * (M + 1) * h ^ 2 := add_le_add hgeo_est hflow_est
    _ = (2 * K * A ^ 2 + L * A) * h ^ 2 := by rw [hAdef]; ring

/-- Sharpness: on the flat line with `V(x) = x`, the error is at least `h² / 2`. -/
theorem lower : ∀ h : ℝ, 0 < h → ∀ z₁ z₂ : ℝ,
    IsExpValue (fun _ => (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) 1 (h • (fun x : ℝ => x) 1) z₁ →
    IsFlowValue (fun x : ℝ => x) 1 h z₂ → h ^ 2 / 2 ≤ ‖z₁ - z₂‖ := by
  intro h hh z₁ z₂ hz₁ hz₂
  obtain ⟨γ, dγ, hγ0, hdγ0, hgeo, hγ1⟩ := hz₁
  obtain ⟨φ, hφ0, hφ, hφh⟩ := hz₂
  have hdγ : ∀ t ∈ Icc (0 : ℝ) 1, dγ t = h := by
    have hc := constant_of_has_deriv_right_zero (f := dγ) (a := 0) (b := 1)
      (fun t ht => (hgeo t ht).2.continuousAt.continuousWithinAt)
      (fun t ht => by
        have := (hgeo t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt (s := Ici t)
        simpa using this)
    intro t ht
    rw [hc t ht, hdγ0]
    simp
  have hγ : γ 1 = 1 + h := by
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => γ s - h * s) 0 t := by
      intro t ht
      refine ((hgeo t ht).1.sub ((hasDerivAt_id' t).const_mul h)).congr_deriv ?_
      rw [hdγ t ht]
      ring
    have hc := constant_of_has_deriv_right_zero (f := fun s => γ s - h * s) (a := 0) (b := 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      1 ⟨zero_le_one, le_rfl⟩
    rw [hγ0] at hc
    linarith
  have hφe : φ h = Real.exp h := by
    have hd : ∀ t ∈ Icc 0 h, HasDerivAt (fun s => φ s * Real.exp (-s)) 0 t := by
      intro t ht
      have h1 := hφ t ht
      have h2 : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (hasDerivAt_neg t).exp
      refine (h1.mul h2).congr_deriv ?_
      show φ t * Real.exp (-t) + φ t * (Real.exp (-t) * -1) = 0
      ring
    have hc := constant_of_has_deriv_right_zero (f := fun s => φ s * Real.exp (-s))
      (a := 0) (b := h)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      h ⟨hh.le, le_rfl⟩
    simp only [hφ0, neg_zero, Real.exp_zero, mul_one] at hc
    calc φ h = φ h * Real.exp (-h) * Real.exp h := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = Real.exp h := by rw [hc, one_mul]
  rw [← hγ1, ← hφh, hγ, hφe, Real.norm_eq_abs]
  have hq := Real.quadratic_le_exp_of_nonneg hh.le
  rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
  linarith

/-- Taylor estimate for a map whose derivative is Lipschitz on a ball. -/
theorem taylor_lip (V : E → E) (DV : E → E →L[ℝ] E) (y : E) {ρ LD : ℝ} (hLD : 0 ≤ LD)
    (hd : ∀ z, ‖z - y‖ < ρ → HasFDerivAt V (DV z) z)
    (hL : ∀ z, ‖z - y‖ < ρ → ‖DV z - DV y‖ ≤ LD * ‖z - y‖) (z : E) (hz : ‖z - y‖ < ρ) :
    ‖V z - V y - DV y (z - y)‖ ≤ LD * ‖z - y‖ ^ 2 := by
  have hs : ∀ w ∈ Metric.closedBall y ‖z - y‖, ‖w - y‖ < ρ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    exact lt_of_le_of_lt hw hz
  have key := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun w => V w - DV y w) (f' := fun w => DV w - DV y)
    (s := Metric.closedBall y ‖z - y‖) (C := LD * ‖z - y‖) (x := y) (y := z)
    (fun w hw => ((hd w (hs w hw)).sub (DV y).hasFDerivAt).hasFDerivWithinAt)
    (fun w hw => by
      have h1 := hL w (hs w hw)
      have h2 : ‖w - y‖ ≤ ‖z - y‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hw
        exact hw
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hLD))
    (convex_closedBall y _) (Metric.mem_closedBall_self (norm_nonneg _))
    (Metric.mem_closedBall.2 (le_of_eq (dist_eq_norm z y)))
  have e : V z - V y - DV y (z - y) = (V z - DV y z) - (V y - DV y y) := by
    rw [map_sub]
    abel
  rw [e, sq, ← mul_assoc]
  exact key

/-- Third-order Taylor estimate for the geodesic:
`γ(1) = y + γ'(0) - (1/2) Γ(y)(γ'(0), γ'(0)) + O(β³)`. -/
theorem geo_taylor2 (Γ : E → E →L[ℝ] E →L[ℝ] E) (γ dγ : ℝ → E) (y : E) {K r β LΓ : ℝ}
    (hK : 0 < K) (hβ : 0 < β) (hKβ : 2 * K * β ≤ 1) (hr : 2 * β < r)
    (hΓ : ∀ z, ‖z - y‖ < r → ‖Γ z‖ ≤ K) (hLΓ : 0 ≤ LΓ)
    (hΓL : ∀ z, ‖z - y‖ < r → ‖Γ z - Γ y‖ ≤ LΓ * ‖z - y‖)
    (h0 : γ 0 = y) (hd0 : 2 * ‖dγ 0‖ ≤ β) (hg : IsGeodesicOn01 Γ γ dγ) :
    ‖γ 1 - y - dγ 0 + (1 / 2 : ℝ) • Γ y (dγ 0) (dγ 0)‖ ≤ (LΓ + K ^ 2) * β ^ 3 := by
  have hb := geo_bound Γ γ dγ y hK hβ hKβ hr hΓ h0 hd0 hg
  have hyK : ‖Γ y‖ ≤ K := hΓ y (by rw [sub_self, norm_zero]; linarith)
  have hw : ‖dγ 0‖ ≤ β := by
    have := norm_nonneg (dγ 0)
    linarith
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - y‖ ≤ 2 * β ∧ ‖dγ t‖ ≤ β ∧ ‖γ t - y‖ < r := by
    intro t ht
    obtain ⟨h1, h2⟩ := hb t ht
    have ht1 : t ≤ 1 := ht.2
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hacc : ∀ t ∈ Icc (0 : ℝ) 1, ‖-(Γ (γ t) (dγ t) (dγ t))‖ ≤ K * β ^ 2 := by
    intro t ht
    obtain ⟨_, hu, hin⟩ := hloc t ht
    have hΓt := hΓ _ hin
    rw [norm_neg]
    calc ‖Γ (γ t) (dγ t) (dγ t)‖ ≤ ‖Γ (γ t)‖ * ‖dγ t‖ * ‖dγ t‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ K * β * β := by gcongr
      _ = K * β ^ 2 := by ring
  have s1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖dγ t - dγ 0‖ ≤ K * β ^ 2 * t := by
    have := norm_image_sub_le_of_norm_deriv_right_le_segment (f := dγ) (a := 0) (b := 1)
      (f' := fun t => -(Γ (γ t) (dγ t) (dγ t))) (C := K * β ^ 2)
      (fun t ht => (hg t ht).2.continuousAt.continuousWithinAt)
      (fun t ht => (hg t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt)
      (fun t ht => hacc t (Ico_subset_Icc_self ht))
    intro t ht
    simpa using this t ht
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖-(Γ (γ t) (dγ t) (dγ t)) + Γ y (dγ 0) (dγ 0)‖ ≤ 2 * (LΓ + K ^ 2) * β ^ 3 := by
    intro t ht
    obtain ⟨hγt, hu, hin⟩ := hloc t ht
    have hdw : ‖dγ t - dγ 0‖ ≤ K * β ^ 2 := by
      have h1 := s1 t ht
      have ht1 : t ≤ 1 := ht.2
      have hKb : 0 ≤ K * β ^ 2 := by positivity
      nlinarith
    have hL1 : ‖Γ (γ t) - Γ y‖ ≤ LΓ * (2 * β) :=
      (hΓL _ hin).trans (mul_le_mul_of_nonneg_left hγt hLΓ)
    have e : -(Γ (γ t) (dγ t) (dγ t)) + Γ y (dγ 0) (dγ 0) =
        -((Γ (γ t) - Γ y) (dγ t) (dγ t) + Γ y (dγ t - dγ 0) (dγ t) +
          Γ y (dγ 0) (dγ t - dγ 0)) := by
      simp only [sub_apply, map_sub]
      abel
    rw [e, norm_neg]
    calc ‖(Γ (γ t) - Γ y) (dγ t) (dγ t) + Γ y (dγ t - dγ 0) (dγ t) +
          Γ y (dγ 0) (dγ t - dγ 0)‖
        ≤ ‖(Γ (γ t) - Γ y) (dγ t) (dγ t)‖ + ‖Γ y (dγ t - dγ 0) (dγ t)‖ +
            ‖Γ y (dγ 0) (dγ t - dγ 0)‖ := norm_add₃_le
      _ ≤ ‖Γ (γ t) - Γ y‖ * ‖dγ t‖ * ‖dγ t‖ + ‖Γ y‖ * ‖dγ t - dγ 0‖ * ‖dγ t‖ +
            ‖Γ y‖ * ‖dγ 0‖ * ‖dγ t - dγ 0‖ := by
          gcongr <;> exact ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ LΓ * (2 * β) * β * β + K * (K * β ^ 2) * β + K * β * (K * β ^ 2) := by
          gcongr
      _ = 2 * (LΓ + K ^ 2) * β ^ 3 := by ring
  have hfd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => dγ s - dγ 0 + s • Γ y (dγ 0) (dγ 0))
      (-(Γ (γ t) (dγ t) (dγ t)) + Γ y (dγ 0) (dγ 0)) t := by
    intro t ht
    have := ((hg t ht).2.sub_const (dγ 0)).add
      ((hasDerivAt_id' t).smul_const (Γ y (dγ 0) (dγ 0)))
    rwa [one_smul] at this
  have s2 : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖dγ t - dγ 0 + t • Γ y (dγ 0) (dγ 0)‖ ≤ 2 * (LΓ + K ^ 2) * β ^ 3 * t := by
    have := norm_image_sub_le_of_norm_deriv_right_le_segment
      (f := fun s => dγ s - dγ 0 + s • Γ y (dγ 0) (dγ 0)) (a := 0) (b := 1)
      (f' := fun t => -(Γ (γ t) (dγ t) (dγ t)) + Γ y (dγ 0) (dγ 0))
      (C := 2 * (LΓ + K ^ 2) * β ^ 3)
      (fun t ht => (hfd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hfd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => hdiff t (Ico_subset_Icc_self ht))
    intro t ht
    simpa using this t ht
  have hgd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => γ s - y - s • dγ 0 + (s * s / 2) • Γ y (dγ 0) (dγ 0))
        (dγ t - dγ 0 + t • Γ y (dγ 0) (dγ 0)) t := by
    intro t ht
    have h1 := ((hg t ht).1.sub_const y).sub ((hasDerivAt_id' t).smul_const (dγ 0))
    have h2 := (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 2).smul_const
      (Γ y (dγ 0) (dγ 0))
    refine (h1.add h2).congr_deriv ?_
    rw [one_smul]
    congr 2
    ring
  have hB : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (LΓ + K ^ 2) * β ^ 3 * (s * s))
      (2 * (LΓ + K ^ 2) * β ^ 3 * t) t := by
    intro t
    refine (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul
      ((LΓ + K ^ 2) * β ^ 3)).congr_deriv ?_
    ring
  have s3 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun s => γ s - y - s • dγ 0 + (s * s / 2) • Γ y (dγ 0) (dγ 0)) (a := 0) (b := 1)
    (f' := fun t => dγ t - dγ 0 + t • Γ y (dγ 0) (dγ 0))
    (B := fun s => (LΓ + K ^ 2) * β ^ 3 * (s * s))
    (B' := fun t => 2 * (LΓ + K ^ 2) * β ^ 3 * t)
    (fun t ht => (hgd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hgd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [h0]) hB (fun t ht => s2 t (Ico_subset_Icc_self ht))
  have h1 : ‖γ 1 - y - (1 : ℝ) • dγ 0 + ((1 : ℝ) * 1 / 2) • Γ y (dγ 0) (dγ 0)‖ ≤
      (LΓ + K ^ 2) * β ^ 3 * (1 * 1) := s3 ⟨zero_le_one, le_rfl⟩
  rw [one_smul, one_mul, mul_one] at h1
  exact h1

/-- Third-order Taylor estimate for the exact flow. -/
theorem flow_taylor2 (V : E → E) (DV : E →L[ℝ] E) (φ : ℝ → E) (y : E) {M r h L LD : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hLD : 0 ≤ LD) (hh : 0 ≤ h) (hr : 2 * (M + 1) * h < r)
    (hV : ∀ z, ‖z - y‖ < r → ‖V z‖ ≤ M)
    (hLip : ∀ z, ‖z - y‖ < r → ‖V z - V y‖ ≤ L * ‖z - y‖)
    (hT : ∀ z, ‖z - y‖ < r → ‖V z - V y - DV (z - y)‖ ≤ LD * ‖z - y‖ ^ 2)
    (h0 : φ 0 = y) (hφ : ∀ t ∈ Icc 0 h, HasDerivAt φ (V (φ t)) t) :
    ‖φ h - y - h • V y - (h * h / 2) • DV (V y)‖ ≤
      (4 * LD * (M + 1) ^ 2 + ‖DV‖ * L * (M + 1)) * h ^ 3 := by
  set C2 := 4 * LD * (M + 1) ^ 2 + ‖DV‖ * L * (M + 1) with hC2def
  have hC2 : 0 ≤ C2 := by positivity
  have hb := flow_bound V φ y hM hr hV h0 hφ
  have hft : ∀ t ∈ Icc 0 h, ‖φ t - y - t • V y‖ ≤ L * (M + 1) * t ^ 2 := by
    intro t ht
    have hrt : 2 * (M + 1) * t < r := by
      have : 2 * (M + 1) * t ≤ 2 * (M + 1) * h :=
        mul_le_mul_of_nonneg_left ht.2 (by linarith)
      linarith
    exact flow_taylor V φ y hM hL ht.1 hrt hV hLip h0
      (fun s hs => hφ s ⟨hs.1, hs.2.trans ht.2⟩)
  have hderiv : ∀ t ∈ Icc 0 h,
      HasDerivAt (fun s => φ s - y - s • V y - (s * s / 2) • DV (V y))
        (V (φ t) - V y - t • DV (V y)) t := by
    intro t ht
    have h1 := ((hφ t ht).sub_const y).sub ((hasDerivAt_id' t).smul_const (V y))
    have h2 := (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 2).smul_const (DV (V y))
    refine (h1.sub h2).congr_deriv ?_
    rw [one_smul]
    congr 2
    ring
  have hB : ∀ t : ℝ, HasDerivAt (fun s : ℝ => C2 * (s * s * s) / 3) (C2 * t ^ 2) t := by
    intro t
    refine (((((hasDerivAt_id' t).mul (hasDerivAt_id' t)).mul (hasDerivAt_id' t)).const_mul
      C2).div_const 3).congr_deriv ?_
    simp only [Pi.mul_apply]
    ring
  have s2 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun s => φ s - y - s • V y - (s * s / 2) • DV (V y)) (a := 0) (b := h)
    (f' := fun t => V (φ t) - V y - t • DV (V y))
    (B := fun s => C2 * (s * s * s) / 3) (B' := fun t => C2 * t ^ 2)
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [h0]) hB
    (by
      intro t ht
      have htI : t ∈ Icc 0 h := Ico_subset_Icc_self ht
      have h1 := hb t htI
      have h2 := hft t htI
      have hle : 2 * (M + 1) * t ≤ 2 * (M + 1) * h :=
        mul_le_mul_of_nonneg_left htI.2 (by linarith)
      have hlt : ‖φ t - y‖ < r := by linarith
      have h3 := hT _ hlt
      have e : V (φ t) - V y - t • DV (V y) =
          (V (φ t) - V y - DV (φ t - y)) + DV (φ t - y - t • V y) := by
        simp only [map_sub, map_smul]
        abel
      show ‖V (φ t) - V y - t • DV (V y)‖ ≤ C2 * t ^ 2
      rw [e]
      have h4 : ‖DV (φ t - y - t • V y)‖ ≤ ‖DV‖ * (L * (M + 1) * t ^ 2) :=
        (DV.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      have h5 : LD * ‖φ t - y‖ ^ 2 ≤ LD * (2 * (M + 1) * t) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hLD
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      calc ‖(V (φ t) - V y - DV (φ t - y)) + DV (φ t - y - t • V y)‖
          ≤ ‖V (φ t) - V y - DV (φ t - y)‖ + ‖DV (φ t - y - t • V y)‖ := norm_add_le _ _
        _ ≤ LD * (2 * (M + 1) * t) ^ 2 + ‖DV‖ * (L * (M + 1) * t ^ 2) := by linarith
        _ = C2 * t ^ 2 := by rw [hC2def]; ring)
  have h1 := s2 (x := h) ⟨hh, le_rfl⟩
  calc _ ≤ C2 * (h * h * h) / 3 := h1
    _ ≤ C2 * h ^ 3 := by
      have : 0 ≤ C2 * h ^ 3 := by positivity
      nlinarith

/-- The algebraic identity behind the order-two method. -/
theorem third_term (G : E →L[ℝ] E →L[ℝ] E) (D : E →L[ℝ] E) (v : E) (h : ℝ) :
    (h • v + (h ^ 2 / 2) • (D v + G v v)) - h • v - (h * h / 2) • D v -
        (1 / 2 : ℝ) • G (h • v + (h ^ 2 / 2) • (D v + G v v))
          (h • v + (h ^ 2 / 2) • (D v + G v v)) =
      -((1 / 2 : ℝ) • (G (h • v) ((h ^ 2 / 2) • (D v + G v v)) +
        G ((h ^ 2 / 2) • (D v + G v v)) (h • v + (h ^ 2 / 2) • (D v + G v v)))) := by
  simp only [map_add, map_smul, add_apply, smul_apply]
  module

omit [NormedSpace ℝ E] in
/-- Triangle inequality for three terms. -/
theorem norm3 (a b c : E) : ‖a - b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  calc ‖a - b + c‖ ≤ ‖a - b‖ + ‖c‖ := norm_add_le _ _
    _ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by linarith [norm_sub_le a b]

set_option maxHeartbeats 1000000 in
/-- The order-two intrinsic Taylor method has local error `O(h³)`. -/
theorem upper2 : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Γ : E → E →L[ℝ] E →L[ℝ] E) (V : E → E), ContDiff ℝ 1 Γ → ContDiff ℝ 2 V →
      ∀ x : E, ∃ δ > 0, ∃ C : ℝ, ∀ y : E, dist y x < δ → ∀ h : ℝ, 0 < h → h ≤ δ →
        ∀ z₁ z₂ : E,
          IsExpValue Γ y (h • V y + (h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y))) z₁ →
          IsFlowValue V y h z₂ → ‖z₁ - z₂‖ ≤ C * h ^ 3 := by
  intro E _ _ Γ V hΓ hV x
  have hΓc : Continuous Γ := hΓ.continuous
  -- `Γ` is bounded near `x`
  obtain ⟨r₁, hr₁, hΓr⟩ : ∃ r₁ > 0, ∀ z, dist z x < r₁ → ‖Γ z‖ ≤ ‖Γ x‖ + 1 := by
    obtain ⟨δ, hδ, h⟩ :=
      (Metric.continuous_iff (β := E →L[ℝ] E →L[ℝ] E) (f := Γ)).1 hΓc x 1 one_pos
    refine ⟨δ, hδ, fun z hz => ?_⟩
    have h1 : ‖Γ z - Γ x‖ < 1 := by
      calc ‖Γ z - Γ x‖ = dist (Γ z) (Γ x) := (dist_eq_norm (Γ z) (Γ x)).symm
        _ < 1 := h z hz
    have h2 : ‖Γ z‖ ≤ ‖Γ x‖ + ‖Γ z - Γ x‖ := by
      calc ‖Γ z‖ = ‖Γ x + (Γ z - Γ x)‖ := by congr 1; abel
        _ ≤ ‖Γ x‖ + ‖Γ z - Γ x‖ := norm_add_le (Γ x) (Γ z - Γ x)
    linarith
  -- Lipschitz constants near `x`
  obtain ⟨LΓ, t₃, ht₃, hLipΓ⟩ := (hΓ.contDiffAt (x := x)).exists_lipschitzOnWith
  obtain ⟨r₃, hr₃, hball₃⟩ := Metric.mem_nhds_iff.1 ht₃
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by norm_num)
  obtain ⟨L, t₂, ht₂, hLip⟩ := (hV1.contDiffAt (x := x)).exists_lipschitzOnWith
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 ht₂
  have hDV : ContDiff ℝ 1 (fderiv ℝ V) := hV.fderiv_right (by norm_num)
  obtain ⟨LD, t₄, ht₄, hLipD⟩ := (hDV.contDiffAt (x := x)).exists_lipschitzOnWith
  obtain ⟨r₄, hr₄, hball₄⟩ := Metric.mem_nhds_iff.1 ht₄
  have hdiffV : ∀ z, HasFDerivAt V (fderiv ℝ V z) z := fun z =>
    ((hV.differentiable (by norm_num)) z).hasFDerivAt
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min (min r₁ r₂) (min r₃ r₄) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; exact lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄)
  have hr1 : r ≤ r₁ := by rw [hrdef]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hr2 : r ≤ r₂ := by rw [hrdef]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hr3 : r ≤ r₃ := by rw [hrdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hr4 : r ≤ r₄ := by rw [hrdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hLΓ0 : (0 : ℝ) ≤ LΓ := LΓ.2
  have hLD0 : (0 : ℝ) ≤ LD := LD.2
  have hLipV : ∀ z z', dist z x < r → dist z' x < r → ‖V z - V z'‖ ≤ L * ‖z - z'‖ := by
    intro z z' hz hz'
    have hz2 : z ∈ t₂ := hball₂ (Metric.mem_ball.2 (lt_of_lt_of_le hz hr2))
    have hz2' : z' ∈ t₂ := hball₂ (Metric.mem_ball.2 (lt_of_lt_of_le hz' hr2))
    have := hLip.dist_le_mul z hz2 z' hz2'
    simpa [dist_eq_norm] using this
  have hLipΓ' : ∀ z z', dist z x < r → dist z' x < r → ‖Γ z - Γ z'‖ ≤ LΓ * ‖z - z'‖ := by
    intro z z' hz hz'
    have hz2 : z ∈ t₃ := hball₃ (Metric.mem_ball.2 (lt_of_lt_of_le hz hr3))
    have hz2' : z' ∈ t₃ := hball₃ (Metric.mem_ball.2 (lt_of_lt_of_le hz' hr3))
    calc ‖Γ z - Γ z'‖ = dist (Γ z) (Γ z') := (dist_eq_norm (Γ z) (Γ z')).symm
      _ ≤ LΓ * dist z z' := hLipΓ.dist_le_mul z hz2 z' hz2'
      _ = LΓ * ‖z - z'‖ := by rw [dist_eq_norm]
  have hLipD' : ∀ z z', dist z x < r → dist z' x < r →
      ‖fderiv ℝ V z - fderiv ℝ V z'‖ ≤ LD * ‖z - z'‖ := by
    intro z z' hz hz'
    have hz2 : z ∈ t₄ := hball₄ (Metric.mem_ball.2 (lt_of_lt_of_le hz hr4))
    have hz2' : z' ∈ t₄ := hball₄ (Metric.mem_ball.2 (lt_of_lt_of_le hz' hr4))
    calc ‖fderiv ℝ V z - fderiv ℝ V z'‖ = dist (fderiv ℝ V z) (fderiv ℝ V z') :=
          (dist_eq_norm (fderiv ℝ V z) (fderiv ℝ V z')).symm
      _ ≤ LD * dist z z' := hLipD.dist_le_mul z hz2 z' hz2'
      _ = LD * ‖z - z'‖ := by rw [dist_eq_norm]
  have hxr : dist x x < r := by simpa using hr
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ‖V x‖ + L * r := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  have hVM : ∀ z, dist z x < r → ‖V z‖ ≤ M := by
    intro z hz
    have h1 := hLipV z x hz hxr
    have h2 := norm_sub_norm_le (V z) (V x)
    have h3 : ‖z - x‖ ≤ r := by rw [← dist_eq_norm]; exact hz.le
    have h4 : L * ‖z - x‖ ≤ L * r := mul_le_mul_of_nonneg_left h3 hL0
    linarith
  obtain ⟨D0, hD0def⟩ : ∃ D0 : ℝ, D0 = ‖fderiv ℝ V x‖ + LD * r := ⟨_, rfl⟩
  have hD00 : 0 ≤ D0 := by rw [hD0def]; positivity
  have hDM : ∀ z, dist z x < r → ‖fderiv ℝ V z‖ ≤ D0 := by
    intro z hz
    have h1 := hLipD' z x hz hxr
    have h2 : ‖fderiv ℝ V z‖ ≤ ‖fderiv ℝ V x‖ + ‖fderiv ℝ V z - fderiv ℝ V x‖ := by
      calc ‖fderiv ℝ V z‖ = ‖fderiv ℝ V x + (fderiv ℝ V z - fderiv ℝ V x)‖ := by
            congr 1; abel
        _ ≤ ‖fderiv ℝ V x‖ + ‖fderiv ℝ V z - fderiv ℝ V x‖ :=
            norm_add_le (fderiv ℝ V x) (fderiv ℝ V z - fderiv ℝ V x)
    have h3 : ‖z - x‖ ≤ r := by rw [← dist_eq_norm]; exact hz.le
    have h4 : LD * ‖z - x‖ ≤ LD * r := mul_le_mul_of_nonneg_left h3 hLD0
    linarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ‖Γ x‖ + 1 := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKdef]; positivity
  obtain ⟨Aa, hAadef⟩ : ∃ Aa : ℝ, Aa = D0 * M + K * M ^ 2 := ⟨_, rfl⟩
  have hAa : 0 ≤ Aa := by rw [hAadef]; positivity
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = M + 1 + Aa := ⟨_, rfl⟩
  have hA : 0 < A := by rw [hAdef]; positivity
  refine ⟨min (r / 2) (min (r / (16 * A)) (min (1 / (4 * K * A)) 1)), ?_,
    8 * (LΓ + K ^ 2) * A ^ 3 + (4 * LD * (M + 1) ^ 2 + D0 * L * (M + 1)) +
      K * Aa * (M + A) / 4, ?_⟩
  · exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) one_pos))
  intro y hy h hh hhδ z₁ z₂ hz₁ hz₂
  have hδ1 : min (r / 2) (min (r / (16 * A)) (min (1 / (4 * K * A)) 1)) ≤ r / 2 :=
    min_le_left _ _
  have hδ2 : min (r / 2) (min (r / (16 * A)) (min (1 / (4 * K * A)) 1)) ≤ r / (16 * A) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ3 : min (r / 2) (min (r / (16 * A)) (min (1 / (4 * K * A)) 1)) ≤ 1 / (4 * K * A) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ4 : min (r / 2) (min (r / (16 * A)) (min (1 / (4 * K * A)) 1)) ≤ 1 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hyx : dist y x < r / 2 := lt_of_lt_of_le hy hδ1
  have hin : ∀ z, ‖z - y‖ < r / 2 → dist z x < r := by
    intro z hz
    have h1 := dist_triangle z y x
    rw [dist_eq_norm z y] at h1
    linarith
  have hyr : dist y x < r := by linarith
  have hh1 : h ≤ 1 := le_trans hhδ hδ4
  have hAh : 16 * A * h ≤ r := by
    have := le_trans hhδ hδ2
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hKAh : 4 * K * A * h ≤ 1 := by
    have := le_trans hhδ hδ3
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨γ, dγ, hγ0, hdγ0, hgeo, hγ1⟩ := hz₁
  obtain ⟨φ, hφ0, hφ, hφh⟩ := hz₂
  -- bounds at `y`
  have hVy : ‖V y‖ ≤ M := hVM y hyr
  have hDy : ‖fderiv ℝ V y‖ ≤ D0 := hDM y hyr
  have hΓy : ‖Γ y‖ ≤ K := by rw [hKdef]; exact hΓr y (lt_of_lt_of_le hyr hr1)
  have ha : ‖fderiv ℝ V y (V y) + Γ y (V y) (V y)‖ ≤ Aa := by
    have h1 : ‖fderiv ℝ V y (V y)‖ ≤ D0 * M :=
      ((fderiv ℝ V y).le_opNorm _).trans (by gcongr)
    have h2 : ‖Γ y (V y) (V y)‖ ≤ K * M ^ 2 := by
      calc ‖Γ y (V y) (V y)‖ ≤ ‖Γ y‖ * ‖V y‖ * ‖V y‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ K * M * M := by gcongr
        _ = K * M ^ 2 := by ring
    calc _ ≤ ‖fderiv ℝ V y (V y)‖ + ‖Γ y (V y) (V y)‖ := norm_add_le _ _
      _ ≤ D0 * M + K * M ^ 2 := add_le_add h1 h2
      _ = Aa := hAadef.symm
  have hu : ‖h • V y‖ ≤ h * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left hVy hh.le
  have he : ‖(h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y))‖ ≤ h ^ 2 / 2 * Aa := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  have hwn : ‖dγ 0‖ ≤ h * A := by
    rw [hdγ0]
    calc _ ≤ ‖h • V y‖ + ‖(h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y))‖ :=
          norm_add_le _ _
      _ ≤ h * M + h ^ 2 / 2 * Aa := add_le_add hu he
      _ ≤ h * A := by
          have h1 : h * (h * Aa) ≤ 1 * (h * Aa) :=
            mul_le_mul_of_nonneg_right hh1 (mul_nonneg hh.le hAa)
          have h2 : 0 ≤ h * Aa := mul_nonneg hh.le hAa
          rw [hAdef]
          linarith
  -- the geodesic part
  have hG := geo_taylor2 Γ γ dγ y (K := K) (r := r / 2) (β := 2 * h * A) (LΓ := LΓ) hK
    (by positivity) (by linarith) (by linarith)
    (fun z hz => by rw [hKdef]; exact hΓr z (lt_of_lt_of_le (hin z hz) hr1)) hLΓ0
    (fun z hz => hLipΓ' z y (hin z hz) hyr) hγ0 (by linarith) hgeo
  -- the flow part
  have hF := flow_taylor2 V (fderiv ℝ V y) φ y (r := r / 2) (L := L) (LD := LD) hM0 hL0 hLD0
    hh.le (by
      have hMA : (M + 1) * h ≤ A * h := mul_le_mul_of_nonneg_right (by linarith) hh.le
      linarith) (fun z hz => hVM z (hin z hz))
    (fun z hz => hLipV z y (hin z hz) hyr)
    (fun z hz => taylor_lip V (fderiv ℝ V) y (ρ := r / 2) hLD0 (fun w _ => hdiffV w)
      (fun w hw => hLipD' w y (hin w hw) hyr) z hz) hφ0 hφ
  -- the algebraic third term
  have hT3 := third_term (Γ y) (fderiv ℝ V y) (V y) h
  have hT3n : ‖-((1 / 2 : ℝ) • (Γ y (h • V y) ((h ^ 2 / 2) • (fderiv ℝ V y (V y) +
      Γ y (V y) (V y))) + Γ y ((h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y)))
        (h • V y + (h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y)))))‖ ≤
      K * Aa * (M + A) / 4 * h ^ 3 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hw' : ‖h • V y + (h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y))‖ ≤ h * A := by
      rw [← hdγ0]; exact hwn
    have g1 : ‖Γ y (h • V y) ((h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y)))‖ ≤
        K * (h * M) * (h ^ 2 / 2 * Aa) :=
      (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (by gcongr)
    have g2 : ‖Γ y ((h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y)))
        (h • V y + (h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y)))‖ ≤
        K * (h ^ 2 / 2 * Aa) * (h * A) :=
      (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (by gcongr)
    have g3 := norm_add_le (Γ y (h • V y) ((h ^ 2 / 2) • (fderiv ℝ V y (V y) +
      Γ y (V y) (V y)))) (Γ y ((h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y)))
        (h • V y + (h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y))))
    linarith
  -- combine
  rw [← hγ1, ← hφh]
  have hsplit : γ 1 - φ h =
      (γ 1 - y - dγ 0 + (1 / 2 : ℝ) • Γ y (dγ 0) (dγ 0)) -
        (φ h - y - h • V y - (h * h / 2) • fderiv ℝ V y (V y)) +
        ((h • V y + (h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y))) - h • V y -
          (h * h / 2) • fderiv ℝ V y (V y) - (1 / 2 : ℝ) •
            Γ y (h • V y + (h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y)))
              (h • V y + (h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y)))) := by
    rw [← hdγ0]
    abel
  rw [hsplit, hT3]
  have hβ3 : (LΓ + K ^ 2) * (2 * h * A) ^ 3 = 8 * (LΓ + K ^ 2) * A ^ 3 * h ^ 3 := by ring
  have hC2 : (4 * LD * (M + 1) ^ 2 + ‖fderiv ℝ V y‖ * L * (M + 1)) * h ^ 3 ≤
      (4 * LD * (M + 1) ^ 2 + D0 * L * (M + 1)) * h ^ 3 := by
    have h1 : ‖fderiv ℝ V y‖ * L * (M + 1) ≤ D0 * L * (M + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDy hL0) (by linarith)
    have hh3 : 0 ≤ h ^ 3 := by positivity
    exact mul_le_mul_of_nonneg_right (add_le_add (le_refl _) h1) hh3
  calc ‖(γ 1 - y - dγ 0 + (1 / 2 : ℝ) • Γ y (dγ 0) (dγ 0)) -
        (φ h - y - h • V y - (h * h / 2) • fderiv ℝ V y (V y)) +
        -((1 / 2 : ℝ) • (Γ y (h • V y) ((h ^ 2 / 2) • (fderiv ℝ V y (V y) +
          Γ y (V y) (V y))) + Γ y ((h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y)))
            (h • V y + (h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y)))))‖
      ≤ ‖γ 1 - y - dγ 0 + (1 / 2 : ℝ) • Γ y (dγ 0) (dγ 0)‖ +
          ‖φ h - y - h • V y - (h * h / 2) • fderiv ℝ V y (V y)‖ +
          ‖-((1 / 2 : ℝ) • (Γ y (h • V y) ((h ^ 2 / 2) • (fderiv ℝ V y (V y) +
            Γ y (V y) (V y))) + Γ y ((h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y)))
              (h • V y + (h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y)))))‖ :=
        norm3 _ _ _
    _ ≤ 8 * (LΓ + K ^ 2) * A ^ 3 * h ^ 3 +
          (4 * LD * (M + 1) ^ 2 + D0 * L * (M + 1)) * h ^ 3 +
          K * Aa * (M + A) / 4 * h ^ 3 := by
        rw [← hβ3]
        linarith
    _ = (8 * (LΓ + K ^ 2) * A ^ 3 + (4 * LD * (M + 1) ^ 2 + D0 * L * (M + 1)) +
          K * Aa * (M + A) / 4) * h ^ 3 := by ring

end OMA.P_mo_358064

theorem OMA.solution : type_of% @OMA.S_mo_358064.main :=
  ⟨OMA.P_mo_358064.upper, OMA.P_mo_358064.lower, OMA.P_mo_358064.upper2⟩
