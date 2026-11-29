import OMAReductions.R_Erdos706_erdos_706_R1

-- Credit: @Oceanswave
/-! Coordinate squared-distance coloring and `chromaticNumber_le_iff_colorable` bridge
(`Erdos706.erdos_706.R1.H1`). -/

open Filter
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos706_erdos_706_R1.H1 := by
  rintro ⟨C, R₀, hH2⟩
  refine ⟨C, ?_⟩
  rw [eventually_atTop]
  refine ⟨R₀, fun r hr P A hAcard hApos => ?_⟩
  let n := P.card
  let e : {p : ℝ² // p ∈ (P : Set ℝ²)} ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simp [n])
  let x : Fin n → ℝ := fun i => (e.symm i).1 0
  let y : Fin n → ℝ := fun i => (e.symm i).1 1
  let S : Finset ℝ := A.image fun a => a ^ 2
  have hS_inj : Set.InjOn (fun a : ℝ => a ^ 2) (A : Set ℝ) := by
    intro a ha b hb heq
    have ha' : 0 < a := hApos a (Finset.mem_coe.mp ha)
    have hb' : 0 < b := hApos b (Finset.mem_coe.mp hb)
    nlinarith
  have hScard : S.card = r := by
    rw [Finset.card_image_of_injOn hS_inj, hAcard]
  have hSpos : ∀ s ∈ S, 0 < s := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    have ha' := hApos a ha
    positivity
  obtain ⟨col, hcol⟩ := hH2 r hr n x y S hScard hSpos
  refine SimpleGraph.chromaticNumber_le_iff_colorable.mpr ?_
  refine ⟨SimpleGraph.Coloring.mk (fun v => col (e v)) ?_⟩
  intro u v huv
  have hdist_mem : dist u.1 v.1 ∈ A := Finset.mem_coe.mp huv.2
  have hsq_eq : (x (e u) - x (e v)) ^ 2 + (y (e u) - y (e v)) ^ 2 = (dist u.1 v.1) ^ 2 := by
    simp only [x, y, Equiv.symm_apply_apply]
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  have hsq_mem : (x (e u) - x (e v)) ^ 2 + (y (e u) - y (e v)) ^ 2 ∈ S := by
    rw [hsq_eq]
    exact Finset.mem_image.mpr ⟨dist u.1 v.1, hdist_mem, rfl⟩
  exact hcol (e u) (e v) hsq_mem
