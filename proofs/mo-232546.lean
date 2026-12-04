import OMAStatements.S_mo_232546

open OMA.S_mo_232546 Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_232546.main := by
  intro M _ _ hCAT S
  have hhull {K : Set M} (hS : S ⊆ K) (hK : GeodesicallyConvex K) : geodesicHull S ⊆ K :=
    sInter_subset_of_mem ⟨hS, hK⟩
  have hS : S ⊆ geodesicHull S := by
    intro x hx
    exact mem_sInter.mpr fun K hK => hK.1 hx
  refine le_antisymm ?_ (ediam_mono hS)
  by_cases htop : ediam S = ⊤
  · rw [htop]
    exact le_top
  have hball (c : M) (r : ℝ) (hr : 0 ≤ r) : GeodesicallyConvex (closedBall c r) := by
    intro x y z hx hy hz
    rw [mem_closedBall] at hx hy ⊢
    by_cases hxy : x = y
    · subst y
      rw [dist_self] at hz
      have hzero : dist x z = 0 := le_antisymm (by linarith [dist_nonneg (x := z) (y := x)]) dist_nonneg
      simpa [dist_eq_zero.mp hzero] using hx
    · have hpos := dist_pos.mpr hxy
      let t := dist x z / dist x y
      have ht : 0 ≤ t := div_nonneg dist_nonneg hpos.le
      have ht' : t ≤ 1 := (div_le_one hpos).mpr (by linarith [dist_nonneg (x := z) (y := y)])
      have hxt : dist x z = t * dist x y := (div_mul_cancel₀ _ hpos.ne').symm
      have hzt : dist z y = (1 - t) * dist x y := by
        rw [sub_mul, one_mul, ← hxt]
        linarith
      have hsq := hCAT.2 x y z c t ht ht' hxt hzt
      have hsx := (sq_le_sq₀ dist_nonneg hr).2 hx
      have hsy := (sq_le_sq₀ dist_nonneg hr).2 hy
      have herr : 0 ≤ t * (1 - t) * dist x y ^ 2 := by
        exact mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg _)
      apply (sq_le_sq₀ dist_nonneg hr).mp
      nlinarith only [hsq, mul_le_mul_of_nonneg_left hsx (sub_nonneg.mpr ht'),
        mul_le_mul_of_nonneg_left hsy ht, herr]
  have hd : 0 ≤ diam S := ENNReal.toReal_nonneg
  have h₁ (x : M) (hx : x ∈ S) : geodesicHull S ⊆ closedBall x (diam S) :=
    hhull (fun y hy => mem_closedBall.mpr (dist_le_diam_of_mem' htop hy hx)) (hball _ _ hd)
  have h₂ (x : M) (hx : x ∈ geodesicHull S) : geodesicHull S ⊆ closedBall x (diam S) :=
    hhull (fun y hy => mem_closedBall.mpr (by
      rw [dist_comm]
      exact mem_closedBall.mp (h₁ y hy hx))) (hball _ _ hd)
  have he := ediam_le_of_forall_dist_le (s := geodesicHull S)
    (C := diam S) (fun x hx y hy => mem_closedBall.mp (h₂ y hy hx))
  simpa [diam, ENNReal.ofReal_toReal htop] using he
