import OMAStatements.S_mo_217688

open OMA.S_mo_217688
open scoped BigOperators

open Filter Function Metric Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_217688.main := by
  intro m N σ η z c r q _ _ hr hq hmax hH x hx
  let E := EuclideanSpace ℝ (Fin m)
  let T : E → E := fun y => y + η • gradient (objective σ z) y
  have hfix : IsFixedPt T c := by
    change c + η • gradient (objective σ z) c = c
    simp [gradient, hmax.fderiv_eq_zero]
  have hc : c ∈ closedBall c r := mem_closedBall_self hr.le
  have hl : LipschitzOnWith q T (closedBall c r) := by
    apply (convex_closedBall c r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun y => ContinuousLinearMap.id ℝ E +
        η • fderiv ℝ (gradient (objective σ z)) y)
    · intro y hy
      exact ((hasFDerivAt_id y).add ((hH y hy).1.hasFDerivAt.const_smul η)).hasFDerivWithinAt
    · exact fun y hy => (hH y hy).2
  have hm : MapsTo T (closedBall c r) (closedBall c r) := by
    intro y hy
    rw [mem_closedBall] at hy ⊢
    calc
      dist (T y) c = dist (T y) (T c) := congrArg (dist (T y)) hfix.eq.symm
      _ ≤ (q : ℝ) * dist y c := hl.dist_le_mul y (mem_closedBall.mpr hy) c hc
      _ ≤ dist y c := mul_le_of_le_one_left dist_nonneg (by exact_mod_cast hq.le)
      _ ≤ r := hy
  have hcon : ContractingWith q (hm.restrict T _ _) := ⟨hq, hl.mapsToRestrict hm⟩
  obtain ⟨y, hy, hfy, ht, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm hcon hx (edist_ne_top _ _)
  have hfy' : IsFixedPt (hm.restrict T _ _) (⟨y, hy⟩ : closedBall c r) := by
    apply Subtype.ext
    exact hfy.eq
  have hfix' : IsFixedPt (hm.restrict T _ _) (⟨c, hc⟩ : closedBall c r) := by
    apply Subtype.ext
    exact hfix.eq
  have heq := (hcon.eq_or_edist_eq_top_of_fixedPoints hfy' hfix').resolve_right
    (edist_ne_top _ _)
  have hyc : y = c := congrArg Subtype.val heq
  subst y
  exact ht
