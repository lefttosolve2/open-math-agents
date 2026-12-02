import OMAStatements.S_mo_196114

open Filter Topology

namespace OMA.P_mo_196114

open OMA.S_mo_196114

lemma hasFDerivAt_g (p : C4) : HasFDerivAt g
    ((2 * p 0) • ContinuousLinearMap.proj 0 + (4 * p 1 ^ 3) • ContinuousLinearMap.proj 1 +
      (4 * p 2 ^ 3) • ContinuousLinearMap.proj 2 + (3 * p 3 ^ 2) • ContinuousLinearMap.proj 3 :
      C4 →L[ℂ] ℂ) p := by
  have h0 := (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 4 => ℂ) 0 p).pow 2
  have h1 := (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 4 => ℂ) 1 p).pow 4
  have h2 := (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 4 => ℂ) 2 p).pow 4
  have h3 := (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 4 => ℂ) 3 p).pow 3
  refine (((h0.add h1).add h2).add h3).congr_fderiv ?_
  ext v
  simp

lemma fderiv_g (p : C4) : fderiv ℂ g p =
    ((2 * p 0) • ContinuousLinearMap.proj 0 + (4 * p 1 ^ 3) • ContinuousLinearMap.proj 1 +
      (4 * p 2 ^ 3) • ContinuousLinearMap.proj 2 + (3 * p 3 ^ 2) • ContinuousLinearMap.proj 3 :
      C4 →L[ℂ] ℂ) :=
  (hasFDerivAt_g p).fderiv

lemma eq_zero_of_punctured {F : ℂ → ℂ} (hF : ContinuousAt F 0)
    (hev : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), F ζ = 0) : F 0 = 0 := by
  have h1 : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 (F 0)) := hF.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  exact tendsto_nhds_unique h1 h2

lemma no_section : ¬ ∃ f : ℂ → C4, IsLocalHolSectionAtZero f := by
  rintro ⟨f, hfa, hf0, hev⟩
  set U : Set ℂ := {z | AnalyticAt ℂ f z} with hUdef
  have hU : U ∈ 𝓝 (0 : ℂ) := hfa.eventually_analyticAt
  have hdiff : ∀ i : Fin 4, DifferentiableOn ℂ (fun ζ => f ζ i) U := fun i z hz =>
    (differentiableAt_pi.1 (AnalyticAt.differentiableAt hz) i).differentiableWithinAt
  set x : ℂ → ℂ := fun ζ => f ζ 0 with hxdef
  set y : ℂ → ℂ := fun ζ => f ζ 1 with hydef
  set z : ℂ → ℂ := fun ζ => f ζ 2 with hzdef
  have hx0 : x 0 = 0 := by simp [hxdef, hf0]
  have hy0 : y 0 = 0 := by simp [hydef, hf0]
  have hz0 : z 0 = 0 := by simp [hzdef, hf0]
  set x1 := dslope x 0 with hx1def
  set y1 := dslope y 0 with hy1def
  set z1 := dslope z 0 with hz1def
  set x2 := dslope x1 0 with hx2def
  have hx : ∀ ζ, x ζ = ζ * x1 ζ := fun ζ => by
    have := sub_smul_dslope x 0 ζ
    simp only [sub_zero, smul_eq_mul, hx0] at this
    exact this.symm
  have hy : ∀ ζ, y ζ = ζ * y1 ζ := fun ζ => by
    have := sub_smul_dslope y 0 ζ
    simp only [sub_zero, smul_eq_mul, hy0] at this
    exact this.symm
  have hz : ∀ ζ, z ζ = ζ * z1 ζ := fun ζ => by
    have := sub_smul_dslope z 0 ζ
    simp only [sub_zero, smul_eq_mul, hz0] at this
    exact this.symm
  have hx1 : ∀ ζ, x1 ζ = x1 0 + ζ * x2 ζ := fun ζ => by
    have := sub_smul_dslope x1 0 ζ
    simp only [sub_zero, smul_eq_mul] at this
    rw [this]; ring
  have hxd : DifferentiableAt ℂ x 0 := (hdiff 0).differentiableAt hU
  have hyd : DifferentiableAt ℂ y 0 := (hdiff 1).differentiableAt hU
  have hzd : DifferentiableAt ℂ z 0 := (hdiff 2).differentiableAt hU
  have hx1d : DifferentiableAt ℂ x1 0 :=
    ((Complex.differentiableOn_dslope hU).2 (hdiff 0)).differentiableAt hU
  have cx1 : ContinuousAt x1 0 := continuousAt_dslope_same.2 hxd
  have cy1 : ContinuousAt y1 0 := continuousAt_dslope_same.2 hyd
  have cz1 : ContinuousAt z1 0 := continuousAt_dslope_same.2 hzd
  have cx2 : ContinuousAt x2 0 := continuousAt_dslope_same.2 hx1d
  -- the equation of `X` along the section, on a punctured neighbourhood
  have hev' : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ),
      x ζ ^ 2 + y ζ ^ 4 + z ζ ^ 4 + ζ ^ 3 = 0 ∧ ζ ≠ 0 := by
    refine ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).mono ?_
    rintro ζ ⟨⟨hg, hh⟩, hne⟩
    refine ⟨?_, hne⟩
    simp only [g, h] at hg hh
    rw [hh] at hg
    exact hg
  -- first step: `x1 0 = 0`
  have step1 : x1 0 ^ 2 = 0 := by
    have := eq_zero_of_punctured (F := fun ζ => x1 ζ ^ 2 + ζ ^ 2 * (y1 ζ ^ 4 + z1 ζ ^ 4) + ζ)
      (by fun_prop) (hev'.mono ?_)
    · simpa using this
    rintro ζ ⟨he, hne⟩
    have key : ζ ^ 2 * (x1 ζ ^ 2 + ζ ^ 2 * (y1 ζ ^ 4 + z1 ζ ^ 4) + ζ) = 0 := by
      rw [hx ζ, hy ζ, hz ζ] at he
      linear_combination he
    exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero _ hne)
  have hx10 : x1 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 step1
  -- second step: contradiction
  have step2 := eq_zero_of_punctured
    (F := fun ζ => ζ * (x2 ζ ^ 2 + y1 ζ ^ 4 + z1 ζ ^ 4) + 1) (by fun_prop) (hev'.mono ?_)
  · simp at step2
  rintro ζ ⟨he, hne⟩
  have key : ζ ^ 3 * (ζ * (x2 ζ ^ 2 + y1 ζ ^ 4 + z1 ζ ^ 4) + 1) = 0 := by
    rw [hx ζ, hy ζ, hz ζ, hx1 ζ, hx10] at he
    linear_combination he
  exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero _ hne)

end OMA.P_mo_196114

open OMA.S_mo_196114 OMA.P_mo_196114 in
theorem OMA.solution : type_of% @OMA.S_mo_196114.main := by
  refine ⟨by simp [g], ?_, ?_, ?_, no_section⟩
  · rw [fderiv_g]
    ext v
    simp
  · intro p hp hd
    rw [fderiv_g] at hd
    have e : ∀ i : Fin 4, (((2 * p 0) • ContinuousLinearMap.proj 0 +
        (4 * p 1 ^ 3) • ContinuousLinearMap.proj 1 + (4 * p 2 ^ 3) • ContinuousLinearMap.proj 2 +
        (3 * p 3 ^ 2) • ContinuousLinearMap.proj 3 : C4 →L[ℂ] ℂ)) (Pi.single i 1) = 0 :=
      fun i => by rw [hd]; rfl
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have e3 := e 3
    simp at e0 e1 e2 e3
    funext i
    fin_cases i <;> simp_all
  · intro t
    refine ⟨fun _ => t, ?_, rfl⟩
    simp [zariskiTangent, fderiv_g]
