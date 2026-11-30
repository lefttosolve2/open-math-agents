import OMAStatements.S_mo_336823

namespace OMA.X_mo_336823
open OMA.S_mo_336823
open scoped Manifold ContDiff

theorem smul_deriv (U : Set Sphere) (hU : IsOpen U) (f : Sphere → Plane)
    (hf : ContMDiffOn (𝓡 2) (𝓡 2) ∞ f U) (c : ℝ) (p : Sphere) (hp : p ∈ U)
    (v : TangentSpace (𝓡 2) p) :
    mvfderiv (𝓡 2) (fun q => c • f q) p v = c • mvfderiv (𝓡 2) f p v := by
  have hd : MDifferentiableAt (𝓡 2) (𝓡 2) f p :=
    ((hf p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (fun _ : Sphere => c) p := mdifferentiableAt_const
  rw [mvfderiv_fun_smul hc hd]
  simp [mvfderiv_const]

end OMA.X_mo_336823

open OMA.X_mo_336823 in
open scoped Manifold ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_336823.main := by
  intro U hU
  constructor
  · rintro ⟨ε, hε, ⟨f, hf1, hf2⟩, H⟩
    by_contra hne
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨v0, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
    let v : TangentSpace (𝓡 2) p := v0
    have hr : 0 < OMA.S_mo_336823.roundNorm p v := by
      unfold OMA.S_mo_336823.roundNorm
      apply norm_pos_iff.mpr
      intro h0
      apply hv
      have : Fact (Module.finrank ℝ OMA.S_mo_336823.Space = 2 + 1) := ⟨by simp⟩
      have := injective_mvfderiv_subtypeVal_sphere (n := 2) p (a₁ := v) (a₂ := 0)
        (by rw [h0, map_zero])
      exact this
    set c : ℝ := max 0 (1 - ε) with hcdef
    have hc0 : 0 ≤ c := le_max_left _ _
    have hc1 : c ≤ 1 := max_le zero_le_one (by linarith)
    have hc2 : 1 - ε ≤ c := le_max_right _ _
    have hc3 : c * (1 + ε) < 1 := by
      rcases le_total ε 1 with h | h
      · have : c = 1 - ε := max_eq_right (by linarith)
        rw [this]; nlinarith
      · have : c = 0 := max_eq_left (by linarith)
        rw [this]; norm_num
    have hadm : OMA.S_mo_336823.AdmissibleMap U ε (fun q => c • f q) := by
      refine ⟨?_, fun q hq w => ?_⟩
      · exact (contMDiffOn_const (c := c) (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ))).smul hf1
      rw [smul_deriv U hU f hf1 c q hq w, norm_smul, Real.norm_of_nonneg hc0]
      have h1 := H f ⟨hf1, hf2⟩ q hq w
      have h2 := (hf2 q hq w).2
      have hr0 : 0 ≤ OMA.S_mo_336823.roundNorm p v := hr.le
      have hrq : 0 ≤ OMA.S_mo_336823.roundNorm q w := norm_nonneg _
      constructor
      · nlinarith
      · nlinarith
    have h3 := H _ hadm p hp v
    rw [smul_deriv U hU f hf1 c p hp v, norm_smul, Real.norm_of_nonneg hc0] at h3
    have h2 := (hf2 p hp v).2
    nlinarith
  · rintro rfl
    refine ⟨1, one_pos, ⟨0, ?_, fun p hp => hp.elim⟩, fun f _ p hp => hp.elim⟩
    exact contMDiffOn_empty
