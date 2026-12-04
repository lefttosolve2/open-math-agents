import OMAStatements.S_mo_476147

namespace OMA.P_mo_476147

open OMA.S_mo_476147

theorem solution : type_of% @OMA.S_mo_476147.main := by
  intro k hk ⟨e⟩
  have htd : TotallyDisconnectedSpace (OrderSpace k) := inferInstance
  have hconv : Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    convex_closedBall 0 1
  have hconn : IsPreconnected (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    hconv.isPreconnected
  have hpre : PreconnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    isPreconnected_iff_preconnectedSpace.mp hconn
  have hpre_ord : PreconnectedSpace (OrderSpace k) :=
    { isPreconnected_univ := by
        have h := hpre.isPreconnected_univ.image e.symm e.symm.continuous.continuousOn
        rwa [Set.image_univ, e.symm.surjective.range_eq] at h }
  have hsub_ord : Subsingleton (OrderSpace k) := by
    refine ⟨fun x y => ?_⟩
    have hsub := htd.isTotallyDisconnected_univ Set.univ (Set.Subset.rfl) hpre_ord.isPreconnected_univ
    exact hsub (Set.mem_univ x) (Set.mem_univ y)
  have hsub_ball : Subsingleton (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    e.symm.injective.subsingleton
  let x₀ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let i₀ : Fin k := ⟨0, hk⟩
  let v : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i₀ (1 : ℝ)
  have hv_norm : ‖v‖ = 1 := by
    simp [v]
  let x₁ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 :=
    ⟨v, by rw [Metric.mem_closedBall, dist_zero_right, hv_norm]⟩
  have heq : x₀ = x₁ := Subsingleton.elim x₀ x₁
  have hval : (0 : EuclideanSpace ℝ (Fin k)) = v := congrArg Subtype.val heq
  have hnorm0 : (0 : ℝ) = 1 := by
    rw [← norm_zero (E := EuclideanSpace ℝ (Fin k)), hval, hv_norm]
  norm_num at hnorm0

end OMA.P_mo_476147

theorem OMA.solution : type_of% @OMA.S_mo_476147.main :=
  OMA.P_mo_476147.solution
