import OMAStatements.S_mo_405619
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_mo_405619.main := by
  classical
  intro X Y _ _ _ _ D R P hp hr localize
  constructor
  · intro finite
    have bd (x : X) : ‖D x‖ ≤ P * ‖R x‖ := by
      by_contra! h
      let ε := (‖D x‖ - P*‖R x‖)/(P+1)
      have pos : 0 < ε := div_pos (sub_pos.mpr h) (by linarith)
      have eq : ε * (P+1) = ‖D x‖ - P*‖R x‖ := div_mul_cancel₀ _ (by linarith)
      obtain ⟨z,hz,hb⟩ := localize x ε pos
      have hh := (finite z).trans (mul_le_mul_of_nonneg_left hb hp)
      rw [hz] at hh
      linarith
    have desc (x y : X) (h : R x = R y) : D x = D y := by
      have hh := bd (x-y)
      rw [map_sub, map_sub, h, sub_self, norm_zero, mul_zero] at hh
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
    choose g hg using (fun y : LinearMap.range R => (show ∃ x, R x = y.val from y.property))
    let f : LinearMap.range R →ₗ[ℝ] ℝ :=
      { toFun := fun y => D (g y)
        map_add' := by
          intro u v
          rw [← map_add]
          apply desc
          rw [hg, map_add, hg, hg]
          rfl
        map_smul' := by
          intro a u
          change D (g (a • u)) = a • D (g u)
          rw [← map_smul]
          apply desc
          rw [hg, map_smul, hg]
          rfl }
    have bound (y : LinearMap.range R) : ‖f y‖ ≤ P * ‖y‖ := by
      have h := bd (g y)
      rw [hg] at h
      exact h
    obtain ⟨μ, hm, hn⟩ := exists_extension_norm_eq _ (f.mkContinuous P bound)
    refine ⟨μ, hn.le.trans (ContinuousLinearMap.opNorm_le_bound _ hp bound), fun x => ?_⟩
    let y : LinearMap.range R := ⟨R x,x,rfl⟩
    exact (desc x (g y) (hg y).symm).trans (hm y).symm
  · rintro ⟨μ,hp',he⟩ x
    rw [he]
    exact (μ.le_opNorm _).trans (mul_le_mul hp' (hr x) (norm_nonneg _) hp)
