import OMAStatements.S_mo_476147
import Mathlib

/-!
The order space is a subspace of a product of discrete spaces, hence totally disconnected. The
closed unit ball is convex, hence preconnected, so every continuous map from it to the order space
is constant. The inverse of a homeomorphism would then identify the centre 0 with a point of norm
one, which is absurd.
-/

theorem OMA.solution : type_of% @OMA.S_mo_476147.main := by
  intro k hk ⟨e⟩
  have : PreconnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have p0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 :=
    Metric.mem_closedBall_self zero_le_one
  have p1 : EuclideanSpace.single (⟨0, hk⟩ : Fin k) (1 : ℝ) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 :=
    Metric.mem_closedBall.mpr (by simp)
  have h := TotallyDisconnectedSpace.eq_of_continuous e.symm e.symm.continuous ⟨_, p0⟩ ⟨_, p1⟩
  have h2 : (0 : EuclideanSpace ℝ (Fin k)) = EuclideanSpace.single (⟨0, hk⟩ : Fin k) (1 : ℝ) :=
    congrArg Subtype.val (e.symm.injective h)
  have h3 := congrArg norm h2
  simp at h3
