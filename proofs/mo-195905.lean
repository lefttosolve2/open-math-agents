import OMAStatements.S_mo_195905
import Mathlib

-- Problem: mo-195905, is every planar point set the projection of a neighborly 4-polytope
-- Upstream: formal-conjectures statements/mo-195905.lean:0 (declaration OMA.S_mo_195905.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- This file REFUTES the target (OMA.disproof). No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: the statement is false in the way it is written, for a simple
-- reason: it allows collinear points. The five points (i, 0), i = 0, ..., 4, lie on a line, so
-- every lift (i, 0, z, w) lies in the hyperplane of points whose second coordinate vanishes, and
-- the lifted points cannot affinely span the four-dimensional space. This says nothing about
-- point sets in general position, which is the interesting case of MathOverflow question 195905.

namespace OMA.Mo195905

/-- The hyperplane of points of the four-dimensional space whose second coordinate vanishes. -/
def hyp : AffineSubspace ℝ (Fin 4 → ℝ) :=
  (LinearMap.ker (LinearMap.proj 1 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)).toAffineSubspace

theorem mem_hyp (x : Fin 4 → ℝ) : x ∈ hyp ↔ x 1 = 0 := by
  unfold hyp
  rw [Submodule.mem_toAffineSubspace, LinearMap.mem_ker]
  rfl

end OMA.Mo195905

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195905.main) := by
  intro h
  obtain ⟨z, w, hspan, _⟩ := h 5 (fun i => ((i : ℕ), (0 : ℝ))) le_rfl (by
    intro i j hij
    have h1 := congrArg Prod.fst hij
    simp only [Nat.cast_inj] at h1
    exact Fin.ext h1)
  have hle : affineSpan ℝ (Set.range fun i : Fin 5 =>
      OMA.S_mo_195905.lift (((i : ℕ) : ℝ), (0 : ℝ)) (z i) (w i)) ≤ OMA.Mo195905.hyp := by
    rw [affineSpan_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, OMA.Mo195905.mem_hyp]
    simp [OMA.S_mo_195905.lift]
  rw [hspan] at hle
  have hmem : (fun _ : Fin 4 => (1 : ℝ)) ∈ OMA.Mo195905.hyp := hle (AffineSubspace.mem_top ℝ _ _)
  rw [OMA.Mo195905.mem_hyp] at hmem
  exact one_ne_zero hmem
