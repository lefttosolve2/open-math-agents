import OMAStatements.S_mo_439385

open Filter OMA.S_mo_439385
open scoped ContDiff Topology

private def cusp (z : ℂ) : ℂ × ℂ := (z ^ 2, z ^ 3)

private theorem cusp_injective : Function.Injective cusp := by
  intro z w h
  have h₂ : z ^ 2 = w ^ 2 := congrArg Prod.fst h
  have h₃ : z ^ 3 = w ^ 3 := congrArg Prod.snd h
  by_cases hz : z = 0
  · rw [hz, zero_pow (by decide : 2 ≠ 0)] at h₂
    by_contra hne
    have hw : w ≠ 0 := fun hw => hne (hz.trans hw.symm)
    exact (pow_ne_zero 2 hw) h₂.symm
  · apply mul_left_cancel₀ (pow_ne_zero 2 hz)
    calc
      z ^ 2 * z = z ^ 3 := by ring
      _ = w ^ 3 := h₃
      _ = w ^ 2 * w := by ring
      _ = z ^ 2 * w := by rw [h₂]

private theorem boundary_powers {z : ℂ} (hz : z ∈ boundary) (n : ℕ) :
    z ^ n = ((z.re ^ n : ℝ) : ℂ) := by
  have hreal : (z.re : ℂ) = z := by
    apply Complex.ext
    · simp
    · simp [hz.2]
  rw [Complex.ofReal_pow, hreal]

private theorem cusp_maps_boundary : Set.MapsTo cusp boundary realPlane := by
  intro z hz
  change (z ^ 2).im = 0 ∧ (z ^ 3).im = 0
  rw [boundary_powers hz 2, boundary_powers hz 3]
  exact ⟨Complex.ofReal_im _, Complex.ofReal_im _⟩

private theorem real_plane_totally_real (w : ℂ × ℂ) (hw : w ∈ realPlane)
    (hi : Complex.I • w ∈ realPlane) : w = 0 := by
  change w.1.im = 0 ∧ w.2.im = 0 at hw
  change (Complex.I * w.1).im = 0 ∧ (Complex.I * w.2).im = 0 at hi
  have h₁ : w.1.re = 0 := by simpa [Complex.mul_im] using hi.1
  have h₂ : w.2.re = 0 := by simpa [Complex.mul_im] using hi.2
  apply Prod.ext
  · apply Complex.ext <;> simp [h₁, hw.1]
  · apply Complex.ext <;> simp [h₂, hw.2]

private theorem cusp_near_zero {w : ℂ × ℂ} (hw : w ∈ cusp '' boundary)
    (hsmall : w.1.re < 1) : 0 ≤ w.1.re + w.2.re ∧ 0 ≤ w.1.re - w.2.re := by
  rcases hw with ⟨z, hz, rfl⟩
  change (z ^ 2).re < 1 at hsmall
  change 0 ≤ (z ^ 2).re + (z ^ 3).re ∧ 0 ≤ (z ^ 2).re - (z ^ 3).re
  rw [boundary_powers hz 2, Complex.ofReal_re] at hsmall
  rw [boundary_powers hz 2, boundary_powers hz 3, Complex.ofReal_re, Complex.ofReal_re]
  have habs : |z.re| < 1 := by
    simpa using (sq_lt_sq.mp (show z.re ^ 2 < (1 : ℝ) ^ 2 by simpa using hsmall))
  obtain ⟨hleft, hright⟩ := abs_lt.mp habs
  constructor
  · nlinarith [mul_nonneg (sq_nonneg z.re) (show 0 ≤ 1 + z.re by linarith)]
  · nlinarith [mul_nonneg (sq_nonneg z.re) (show 0 ≤ 1 - z.re by linarith)]

private theorem coordinate_deriv (l : (ℂ × ℂ) →L[ℝ] ℝ) {γ : ℝ → ℂ × ℂ} {v : ℂ × ℂ}
    (hγ : HasDerivAt γ v 0) : HasDerivAt (fun t => l (γ t)) (l v) 0 :=
  l.hasFDerivAt.comp_hasDerivAt 0 hγ

private theorem cusp_no_regular_param (γ : ℝ → ℂ × ℂ) (v : ℂ × ℂ)
    (hzero : γ 0 = 0) (hγ : HasDerivAt γ v 0)
    (hstay : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ cusp '' boundary) : v = 0 := by
  have hx : HasDerivAt (fun t => (γ t).1.re) v.1.re 0 :=
    coordinate_deriv (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) hγ
  have hy : HasDerivAt (fun t => (γ t).2.re) v.2.re 0 :=
    coordinate_deriv (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) hγ
  have hix : HasDerivAt (fun t => (γ t).1.im) v.1.im 0 :=
    coordinate_deriv (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) hγ
  have hiy : HasDerivAt (fun t => (γ t).2.im) v.2.im 0 :=
    coordinate_deriv (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) hγ
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).1.re < 1 :=
    hx.continuousAt.tendsto.eventually (gt_mem_nhds (by simp [hzero] : (γ 0).1.re < 1))
  have hsign : ∀ᶠ t in 𝓝 (0 : ℝ),
      0 ≤ (γ t).1.re + (γ t).2.re ∧ 0 ≤ (γ t).1.re - (γ t).2.re := by
    filter_upwards [hstay, hsmall] with t ht hs
    exact cusp_near_zero ht hs
  have hreal_add : IsLocalMin (fun t => (γ t).1.re + (γ t).2.re) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), (γ 0).1.re + (γ 0).2.re ≤ (γ t).1.re + (γ t).2.re
    simpa [hzero] using hsign.mono (fun _ ht => ht.1)
  have hreal_sub : IsLocalMin (fun t => (γ t).1.re - (γ t).2.re) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), (γ 0).1.re - (γ 0).2.re ≤ (γ t).1.re - (γ t).2.re
    simpa [hzero] using hsign.mono (fun _ ht => ht.2)
  have himage : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).1.im = 0 ∧ (γ t).2.im = 0 := by
    filter_upwards [hstay] with t ht
    rcases ht with ⟨z, hz, heq⟩
    rw [← heq]
    exact cusp_maps_boundary hz
  have himag_fst : IsLocalMin (fun t => (γ t).1.im) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), (γ 0).1.im ≤ (γ t).1.im
    filter_upwards [himage] with t ht
    simp [hzero, ht.1]
  have himag_snd : IsLocalMin (fun t => (γ t).2.im) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), (γ 0).2.im ≤ (γ t).2.im
    filter_upwards [himage] with t ht
    simp [hzero, ht.2]
  have hv_add := hreal_add.hasDerivAt_eq_zero (hx.add hy)
  have hv_sub := hreal_sub.hasDerivAt_eq_zero (hx.sub hy)
  have hvim₁ := himag_fst.hasDerivAt_eq_zero hix
  have hvim₂ := himag_snd.hasDerivAt_eq_zero hiy
  apply Prod.ext
  · apply Complex.ext
    · simp only [Prod.fst_zero, Complex.zero_re]
      linarith
    · simpa using hvim₁
  · apply Complex.ext
    · simp only [Prod.snd_zero, Complex.zero_re]
      linarith
    · simpa using hvim₂

theorem OMA.solution : type_of% @OMA.S_mo_439385.main := by
  refine ⟨cusp, ?_, cusp_injective, cusp_maps_boundary, real_plane_totally_real,
    ?_, cusp_no_regular_param⟩
  · exact (contDiff_id.pow 2).prodMk (contDiff_id.pow 3)
  · refine ⟨(0 : ℂ), ?_, by simp [cusp]⟩
    exact ⟨⟨by simp, by simp, Ne.symm Complex.I_ne_zero⟩, by simp⟩
