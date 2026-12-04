import OMAStatements.S_mo_232546

namespace OMA.P_mo_232546

open OMA.S_mo_232546
open Set Metric

private lemma closedBall_geodesicallyConvex {M : Type*} [MetricSpace M]
    (hcat : CATZero (M := M)) (c : M) (r : ℝ) :
    GeodesicallyConvex (closedBall c r) := by
  intro x y z hx hy hseg
  rw [mem_closedBall] at hx hy ⊢
  by_cases hxy : dist x y = 0
  · have hxz : dist x z = 0 := by
      have h1 : 0 ≤ dist x z := dist_nonneg
      have h2 : 0 ≤ dist z y := dist_nonneg
      linarith
    have hzx : z = x := (dist_eq_zero.mp hxz).symm
    rwa [hzx]
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
    set t : ℝ := dist x z / dist x y
    have ht0 : 0 ≤ t := div_nonneg dist_nonneg (le_of_lt hpos)
    have ht1 : t ≤ 1 := by
      rw [div_le_one hpos]
      linarith [hseg, dist_nonneg (x := z) (y := y)]
    have h1 : dist x z = t * dist x y := (div_mul_cancel₀ _ hxy).symm
    have h2 : dist z y = (1 - t) * dist x y := by linear_combination hseg - h1
    have hsq := hcat.2 x y z c t ht0 ht1 h1 h2
    have hr0 : 0 ≤ r := le_trans dist_nonneg hx
    have hxc2 : dist x c ^ 2 ≤ r ^ 2 := by nlinarith [dist_nonneg (x := x) (y := c)]
    have hyc2 : dist y c ^ 2 ≤ r ^ 2 := by nlinarith [dist_nonneg (x := y) (y := c)]
    have hterm : 0 ≤ t * (1 - t) * dist x y ^ 2 :=
      mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg (dist x y))
    have hzc2 : dist z c ^ 2 ≤ r ^ 2 := by nlinarith
    nlinarith [dist_nonneg (x := z) (y := c)]

private lemma subset_geodesicHull {M : Type*} [MetricSpace M] (S : Set M) :
    S ⊆ geodesicHull S := by
  intro x hx
  rw [geodesicHull, mem_sInter]
  intro K hK
  exact hK.1 hx

private lemma geodesicHull_subset {M : Type*} [MetricSpace M] {S K : Set M}
    (hSK : S ⊆ K) (hK : GeodesicallyConvex K) : geodesicHull S ⊆ K := by
  intro x hx
  rw [geodesicHull, mem_sInter] at hx
  exact hx K ⟨hSK, hK⟩

theorem solution : type_of% @OMA.S_mo_232546.main := by
  intro M _ _ hcat S
  apply le_antisymm
  · by_cases htop : ediam S = ⊤
    · rw [htop]
      exact le_top
    · set r : ℝ := (ediam S).toReal
      have hr_eq : ENNReal.ofReal r = ediam S := ENNReal.ofReal_toReal htop
      have hS_ball : ∀ x ∈ S, geodesicHull S ⊆ closedBall x r := by
        intro x hx
        apply geodesicHull_subset _ (closedBall_geodesicallyConvex hcat x r)
        intro y hy
        rw [mem_closedBall, dist_comm]
        have hle : edist x y ≤ ediam S := edist_le_ediam_of_mem hx hy
        rw [← hr_eq, edist_dist] at hle
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
      have hH_ball : ∀ y ∈ geodesicHull S, geodesicHull S ⊆ closedBall y r := by
        intro y hy
        apply geodesicHull_subset _ (closedBall_geodesicallyConvex hcat y r)
        intro x hx
        rw [mem_closedBall, dist_comm]
        exact mem_closedBall.mp (hS_ball x hx hy)
      rw [← hr_eq]
      apply Metric.ediam_le
      intro y hy z hz
      rw [edist_dist]
      have hdist : dist y z ≤ r := by
        rw [dist_comm]
        exact mem_closedBall.mp (hH_ball y hy hz)
      exact ENNReal.ofReal_le_ofReal hdist
  · exact ediam_mono (subset_geodesicHull S)

end OMA.P_mo_232546

theorem OMA.solution : type_of% @OMA.S_mo_232546.main :=
  OMA.P_mo_232546.solution
