import OMAStatements.S_mo_352366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352366.main := by
  intro V E _ _ _ _ src tgt w
  let L : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ E :=
    { toFun := fun φ => WithLp.toLp 2 (OMA.S_mo_352366.grad src tgt φ)
      map_add' := by
        intro a b; ext e; simp [OMA.S_mo_352366.grad]; ring
      map_smul' := by
        intro c a; ext e; simp [OMA.S_mo_352366.grad]; ring }
  let K := LinearMap.range L
  let x : EuclideanSpace ℝ E := WithLp.toLp 2 w
  have hp := K.starProjection_apply_mem x
  have ho := K.sub_starProjection_mem_orthogonal x
  obtain ⟨φ, hφ⟩ := hp
  refine ⟨fun e => (x - K.starProjection x) e, fun e => (K.starProjection x) e, ?_, ⟨φ, ?_⟩, ?_⟩
  · intro v0
    have h := (Submodule.mem_orthogonal' K _).1 ho (L (Pi.single v0 1)) ⟨_, rfl⟩
    rw [PiLp.inner_apply] at h
    rw [← h]
    simp only [OMA.S_mo_352366.div]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    simp only [L, OMA.S_mo_352366.grad, Pi.single_apply, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> simp_all
  · funext e
    rw [← hφ]
    simp [L]
  · funext e
    simp [x]
