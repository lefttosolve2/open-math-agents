import OMAStatements.S_mo_461119
import Mathlib
open OMA.S_mo_461119 Set Filter Topology
private noncomputable def reflH (z : H) : H := ⟨⟨-z.re,z.im⟩, z.im_pos⟩
private lemma rr (z : H) : reflH (reflH z) = z := by
 apply UpperHalfPlane.coe_injective
 apply Complex.ext <;> simp [reflH]
private lemma rd (z w : H) : dist (reflH z) (reflH w) = dist z w := by
 rw [UpperHalfPlane.dist_eq, UpperHalfPlane.dist_eq]
 congr 3
 simp [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply, reflH] <;> ring_nf
private noncomputable def flipMap : D ≃ᵢ D where
 toFun p := (p.1,reflH p.2)
 invFun p := (p.1,reflH p.2)
 left_inv p := by simp [rr]
 right_inv p := by simp [rr]
 isometry_toFun := Isometry.of_dist_eq (by intro x y; simp [Prod.dist_eq, rd])
private noncomputable def v (r t : ℝ) : H := ⟨⟨r,Real.exp t⟩,Real.exp_pos _⟩
private def diag (z : H) : D := (z,z)
private lemma di : Isometry diag := Isometry.of_dist_eq (by simp [diag,Prod.dist_eq])
private lemma vi (r : ℝ) : Isometry (v r) := Isometry.of_dist_eq (by intro x y; rw [UpperHalfPlane.dist_of_re_eq (by rfl)]; simp [v])
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461119.main) := by
 intro h
 have idh : Hol (fun z : H => (z : ℂ)) := ⟨id,analyticOnNhd_id,fun _ => rfl⟩
 obtain ⟨g,⟨ig,⟨F,hF,eF⟩,⟨G,hG,eG⟩⟩,ha,hb⟩ := h .standardProduct .standardProduct flipMap.toEquiv flipMap.isometry.dist_eq (diag ∘ v 0) (diag ∘ v 1) (di.comp (vi 0)).dist_eq (di.comp (vi 1)).dist_eq ⟨diag,⟨di.dist_eq,idh,idh⟩,Set.range_comp_subset_range ..,Set.range_comp_subset_range ..⟩
 have A (t : ℝ) : ∃ u, g u = diag (v 0 t) := by
  obtain ⟨u,hu⟩ := ha (mem_range_self t)
  refine ⟨u,hu.trans ?_⟩
  change (v 0 t, reflH (v 0 t)) = (v 0 t,v 0 t)
  simp [v,reflH]
 choose u hu using A
 change ∀ x y, dist (α := D) (g x) (g y) = dist x y at ig
 have ui : Isometry u := Isometry.of_dist_eq (by intro x y; rw [← ig,hu,hu,di.dist_eq,(vi 0).dist_eq])
 have ct : Continuous (fun t => (u t : ℂ)) := UpperHalfPlane.continuous_coe.comp ui.continuous
 have inj : Function.Injective (fun t => (u t : ℂ)) := UpperHalfPlane.coe_injective.comp ui.injective
 have lim : Tendsto (fun t => (u t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (u 0 : ℂ)) := tendsto_nhdsWithin_iff.mpr ⟨ct.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono (fun t ht he => ht (inj he))⟩
 have eqn := hF.eqOn_of_preconnected_of_frequently_eq hG (by exact (convex_halfSpace_im_gt 0).isPreconnected) (u 0).im_pos (lim.frequently (Eventually.of_forall (fun t => show F (u t) = G (u t) by simp only [eF,eG,hu]; rfl)).frequently)
 obtain ⟨w,hw⟩ := hb (mem_range_self 0)
 have E := eqn w.im_pos
 simp only [eF,eG,hw] at E
 have := congrArg Complex.re E
 change (1 : ℝ) = -1 at this
 norm_num at this
