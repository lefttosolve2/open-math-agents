import OMAStatements.S_mo_338461
import Mathlib

open OMA.S_mo_338461

theorem OMA.solution : type_of% @OMA.S_mo_338461.main := by
  intro ι k E _ _ _ _ _ _ α lam
  let c := -rho (𝕜 := k) α
  let r := ‖lam + rho (𝕜 := k) α‖
  have hs : X (𝕜 := k) α lam ⊆ Metric.sphere c r := by
    intro x hx
    change Relation.ReflTransGen _ _ _ at hx
    change dist x c = r
    induction hx with
    | refl => simp [dist_eq_norm, c, r]
    | tail h step ih =>
      obtain ⟨⟨i, rfl⟩, _⟩ := step
      simp only [dist_eq_norm, c, sub_neg_eq_add] at ih ⊢
      rwa [dot, sub_add_cancel, LinearIsometryEquiv.norm_map]
  refine ⟨hs, Set.Subset.antisymm extremePoints_convexHull_subset ?_⟩
  have hb := convexHull_min (hs.trans Metric.sphere_subset_closedBall) (convex_closedBall c r)
  intro x hx
  refine mem_extremePoints.mpr ⟨subset_convexHull ℝ _ hx, ?_⟩
  intro y hy z hz hseg
  have he : y = z := by
    by_contra hn
    have hi := (strictConvex_closedBall ℝ c r).openSegment_subset (hb hy) (hb hz) hn hseg
    by_cases hr : r = 0
    · have hy' := hb hy
      have hz' := hb hz
      simp [hr] at hy' hz'
      exact hn (hy'.trans hz'.symm)
    · rw [interior_closedBall c hr, Metric.mem_ball] at hi
      exact (ne_of_lt hi) (hs hx)
  subst z
  simp at hseg
  exact ⟨hseg.symm, hseg.symm⟩
