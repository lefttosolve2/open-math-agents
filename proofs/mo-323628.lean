import OMAStatements.S_mo_323628
import Mathlib
open OMA.S_mo_323628

namespace BoundaryProof
lemma navier_sub (α : ℝ) (u z : Vec → Vec) (x n τ : Vec)
    (hu : DifferentiableAt ℝ u x) (hz : DifferentiableAt ℝ z x) :
    navier α (u - z) x n τ = navier α u x n τ - navier α z x n τ := by
  have hj : jacobian (u - z) x = jacobian u x - jacobian z x := by
    ext i j
    simp [jacobian, fderiv_sub hu hz]
  have hs : strain (u - z) x = strain u x - strain z x := by
    unfold strain
    rw [hj, Matrix.transpose_sub]
    module
  unfold navier
  rw [hs, Matrix.sub_mulVec, sub_dotProduct]
  change 2 * _ + α * ((u x - z x) ⬝ᵥ τ) = _
  rw [sub_dotProduct]
  ring

end BoundaryProof

theorem OMA.solution : type_of% @OMA.S_mo_323628.main := by
  intro Ω α n τ u z _ hu hz hbc
  have hdata : ∀ x ∈ frontier Ω,
      (u - z) x ⬝ᵥ n x = -(z x ⬝ᵥ n x) ∧
      navier α (u - z) x (n x) (τ x) = -navier α z x (n x) (τ x) := by
    intro x hx
    obtain ⟨hn, ht⟩ := hbc x hx
    constructor
    · change (u x - z x) ⬝ᵥ n x = _
      rw [sub_dotProduct, hn, zero_sub]
    · rw [BoundaryProof.navier_sub α u z x (n x) (τ x) (hu x hx) (hz x hx), ht, zero_sub]
  refine ⟨hdata, ?_⟩
  unfold HomogeneousBC
  constructor
  · intro h x hx
    obtain ⟨ha, hb⟩ := h x hx
    rw [(hdata x hx).1] at ha
    rw [(hdata x hx).2] at hb
    exact ⟨neg_eq_zero.mp ha, neg_eq_zero.mp hb⟩
  · intro h x hx
    obtain ⟨ha, hb⟩ := h x hx
    rw [(hdata x hx).1, (hdata x hx).2, ha, hb]
    simp
