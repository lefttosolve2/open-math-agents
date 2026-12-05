import OMAStatements.S_mo_352366
import Mathlib

/-! Orthogonal projection on the edge space gives the gradient component.
Pairing the residual with the gradient of a single vertex indicator reads
off its divergence, including the cancellation of loops. -/

open OMA.S_mo_352366
open scoped InnerProductSpace

private noncomputable def edgeGradient {V E : Type*} [Fintype E] (src tgt : E → V) :
    (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ E where
  toFun φ := WithLp.toLp 2 (grad src tgt φ)
  map_add' f g := by ext e; change (f _ + g _) - (f _ + g _) = (f _ - f _) + (g _ - g _); ring
  map_smul' c f := by ext e; change c * f _ - c * f _ = c * (f _ - f _); ring

private theorem test_vertex {V E : Type*} [Fintype E] [DecidableEq V] (src tgt : E → V)
    (u : EuclideanSpace ℝ E) (v : V) :
    ⟪edgeGradient src tgt (fun i => if i = v then 1 else 0), u⟫_ℝ =
      OMA.S_mo_352366.div src tgt u v := by
  rw [PiLp.inner_apply]
  unfold OMA.S_mo_352366.div
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : tgt e = v <;> by_cases k : src e = v <;>
    simp [edgeGradient, grad, h, k]

theorem OMA.solution : type_of% @OMA.S_mo_352366.main := by
  intro V E _ _ _ _ src tgt w
  let G := edgeGradient src tgt
  obtain ⟨y, ⟨φ, rfl⟩, z, hz, heq⟩ :=
    G.range.exists_add_mem_mem_orthogonal (WithLp.toLp 2 w)
  refine ⟨fun e => z e, grad src tgt φ, ?_, ⟨φ,rfl⟩, ?_⟩
  · intro v
    rw [← test_vertex src tgt z v]
    exact hz _ ⟨_,rfl⟩
  · funext e
    have h := congrArg (fun x : EuclideanSpace ℝ E => x e) heq
    simpa [G, edgeGradient, add_comm] using h
