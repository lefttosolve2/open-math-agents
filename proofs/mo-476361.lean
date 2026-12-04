import OMAStatements.S_mo_476361

namespace OMA.P_mo_476361

open OMA.S_mo_476361 MeasureTheory Filter
open scoped Topology ENNReal

theorem solution : type_of% @OMA.S_mo_476361.main := by
  intro X _ μ _ p Y hY_comp hY_conv
  let E := EuclideanSpace ℝ (Fin p)
  let H := Lp E 2 μ
  let S : Set H := {f : H | ∀ᵐ x ∂μ, f x ∈ Y}
  -- Step 1: S is convex!
  have hS_conv : Convex ℝ S := by
    intro f hf g hg a b ha hb hab
    filter_upwards [hf, hg, Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g]
      with x hfx hgx hadd hsa hsb
    rw [hadd, Pi.add_apply, hsa, Pi.smul_apply, hsb, Pi.smul_apply]
    exact hY_conv hfx hgx ha hb hab
  -- Step 2: S is closed in H (norm topology)!
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro u f hu hlim
    -- From L² convergence u n → f, extract a subsequence converging a.e.!
    have hmeas : TendstoInMeasure μ (fun n x => (u n : X → E) x) atTop (f : X → E) :=
      tendstoInMeasure_of_tendsto_Lp hlim
    obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas.exists_seq_tendsto_ae
    have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, (u (ns n) : X → E) x ∈ Y :=
      ae_all_iff.mpr fun n => hu (ns n)
    filter_upwards [hns_ae, hall] with x hx_tend hx_mem
    exact hY_comp.isClosed.mem_of_tendsto hx_tend (Eventually.of_forall hx_mem)
  -- Step 3: S is bounded in H!
  have hS_bdd : Bornology.IsBounded S := by
    obtain ⟨R, hR⟩ := hY_comp.isBounded.subset_closedBall (0 : E)
    have hR0 : 0 ≤ max R 0 := le_max_right R 0
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨max R 0 * (μ Set.univ).toReal ^ (1 / 2 : ℝ), ?_⟩
    intro f hf
    rw [Metric.mem_closedBall, dist_zero_right]
    have hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ max R 0 := by
      filter_upwards [hf] with x hfx
      have h1 : dist (f x) 0 ≤ R := hR hfx
      rw [dist_zero_right] at h1
      exact h1.trans (le_max_left R 0)
    have hnorm := Lp.norm_le_of_ae_bound (p := 2) (μ := μ) (f := f) (C := max R 0) hR0 hbound
    have hnorm' : ‖f‖ ≤ (μ Set.univ).toReal ^ (1 / 2 : ℝ) * max R 0 := by
      have h1 : ((measureUnivNNReal μ : ℝ) ^ (2 : ℝ)⁻¹) = (μ Set.univ).toReal ^ (1 / 2 : ℝ) := by
        have hcoe : (measureUnivNNReal μ : ℝ) = (μ Set.univ).toReal := rfl
        rw [hcoe]
        norm_num
      simpa [h1] using hnorm
    linarith
  -- Step 4: H is a Hilbert space, so inclusionInDoubleDualWeak ℝ H is surjective!
  have hrange : Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ H) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro Φ
    let e := InnerProductSpace.toDual ℝ H
    -- Pull Φ back along e : H ≃ₗᵢ[ℝ] StrongDual ℝ H to get a continuous linear functional on H!
    let ψ : StrongDual ℝ H := (WeakDual.toStrongDual Φ).comp e.toContinuousLinearEquiv.toContinuousLinearMap
    let x : H := e.symm ψ
    refine ⟨toWeakSpace ℝ H x, ?_⟩
    apply ContinuousLinearMap.ext
    intro f
    change f x = Φ f
    have hfx : f x = inner ℝ (e.symm f) x := by
      have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (y := f) (x := x)
      exact this.symm
    have hsymm : inner ℝ (e.symm f) x = inner ℝ x (e.symm f) := real_inner_comm _ _
    have hψ : inner ℝ x (e.symm f) = ψ (e.symm f) :=
      InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (y := ψ) (x := e.symm f)
    have hΦ : ψ (e.symm f) = Φ f := by
      change (WeakDual.toStrongDual Φ) (e (e.symm f)) = Φ f
      rw [LinearIsometryEquiv.apply_symm_apply]
      rfl
    exact hfx.trans (hsymm.trans (hψ.trans hΦ))
  -- Step 5: Combine Convex.toWeakSpace_closure + NormedSpace.isCompact_closure_of_isBounded!
  have hcl : closure (toWeakSpace ℝ H '' S) = toWeakSpace ℝ H '' S := by
    rw [← hS_conv.toWeakSpace_closure (𝕜 := ℝ), hS_closed.closure_eq]
  rw [← hcl]
  refine NormedSpace.isCompact_closure_of_isBounded ℝ H (toWeakSpace ℝ H '' S) ?_ ?_
  · rw [Set.preimage_image_eq S (toWeakSpace ℝ H).injective]
    exact hS_bdd
  · rw [hrange]
    exact Set.subset_univ _

end OMA.P_mo_476361

theorem OMA.solution : type_of% @OMA.S_mo_476361.main :=
  OMA.P_mo_476361.solution
