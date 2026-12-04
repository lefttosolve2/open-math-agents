import OMAStatements.S_arxiv_2611_05527

namespace OMA.P_arxiv_2611_05527

open OMA.S_arxiv_2611_05527 Filter
open scoped Topology

theorem solution : type_of% @OMA.S_arxiv_2611_05527.main := by
  intro d F G L c hF hG hG_conv x y
  dsimp only
  let H : EuclideanSpace ℝ (Fin d) → ℝ := fun z => F z + G z + (L z + c)
  have hH_deriv : HasFDerivAt H (fderiv ℝ F x + fderiv ℝ G x + L) x :=
    ((hF x).hasFDerivAt.add (hG x).hasFDerivAt).add (L.hasFDerivAt.add_const c)
  have hdiv_eq : divergence H y x = divergence F y x + divergence G y x := by
    unfold divergence
    rw [hH_deriv.fderiv]
    simp only [H, FunLike.coe_add, Pi.add_apply, map_sub]
    ring
  have hG_nonneg : 0 ≤ divergence G y x := by
    let φ : ℝ → ℝ := fun t => G (x + t • (y - x))
    have hγ : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • (y - x)) ((1 : ℝ) • (y - x)) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const (y - x)
      rw [one_smul] at h1
      exact h1.const_add x
    have hφ : HasDerivAt φ (fderiv ℝ G x (y - x)) 0 := by
      have hGx : HasFDerivAt G (fderiv ℝ G x) (x + (0 : ℝ) • (y - x)) := by
        simpa using (hG x).hasFDerivAt
      exact hGx.comp_hasDerivAt 0 hγ
    rw [hasDerivAt_iff_tendsto_slope] at hφ
    have hφ_pos : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 (fderiv ℝ G x (y - x))) :=
      hφ.mono_left (nhdsWithin_mono 0 fun t ht => ne_of_gt ht)
    have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, slope φ 0 t ≤ G y - G x := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      rw [slope_def_field, sub_zero]
      have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
        rw [smul_sub, sub_smul, one_smul]
        abel
      have hconv := hG_conv.2 (Set.mem_univ x) (Set.mem_univ y) (by linarith : 0 ≤ 1 - t)
        ht0.le (by ring)
      change G ((1 - t) • x + t • y) ≤ (1 - t) * G x + t * G y at hconv
      have hφ0 : φ 0 = G x := by simp [φ]
      have hφt : φ t ≤ (1 - t) * G x + t * G y := by simpa [φ, hcomb] using hconv
      rw [hφ0, div_le_iff₀ ht0]
      linarith
    have hlim_le : fderiv ℝ G x (y - x) ≤ G y - G x :=
      le_of_tendsto hφ_pos hle_ev
    unfold divergence
    linarith
  exact ⟨hdiv_eq, by linarith⟩

end OMA.P_arxiv_2611_05527

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_05527.main :=
  OMA.P_arxiv_2611_05527.solution
