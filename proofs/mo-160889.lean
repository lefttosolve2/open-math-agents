import OMAStatements.S_mo_160889
import Mathlib

namespace OMA.P160889

open OMA.S_mo_160889

theorem main : ∀ (p : ℕ) [Fact p.Prime] (D : Type) [Field D] [Infinite D] [Algebra (ZMod p) D],
    ∃ H : Submodule (ZMod p) (D × D), Module.finrank (ZMod p) ((D × D) ⧸ H) = 1 ∧
      ∀ U : Submodule D (D × D), (∀ z ∈ U, z ∈ H) → U = ⊥ := by
  intro p _ D _ _ _
  let F := ZMod p
  obtain ⟨h, h1⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1:D) ≠ 0)
  let A : D →ₗ[F] (D →ₗ[F] F) := (LinearMap.mul F D).compr₂ h
  have hr : Cardinal.aleph0 ≤ Module.rank F D := by
    by_contra! small
    have := Module.rank_lt_aleph0_iff.mp small
    have : Finite D := Module.finite_of_finite F
    exact not_finite D
  have ns : ¬ Function.Surjective A := fun ha =>
    (rank_lt_rank_dual hr).not_ge (A.rank_le_of_surjective ha)
  unfold Function.Surjective at ns
  push Not at ns
  obtain ⟨g,hg⟩ := ns
  let L : (D × D) →ₗ[F] F := h.coprod g
  have L1 : L (1,0) = 1 := by simpa [L] using h1
  have hL : L ≠ 0 := by intro hz; simp [hz] at L1
  refine ⟨LinearMap.ker L, ?_, ?_⟩
  · simpa using (L.quotKerEquivOfSurjective (LinearMap.surjective hL)).finrank_eq
  · intro U hU
    apply le_antisymm _ bot_le
    rintro ⟨x,y⟩ hz
    have all (t : D) : h (t*x) + g (t*y) = 0 :=
      hU _ (U.smul_mem t hz)
    by_cases hy : y = 0
    · subst y
      have hx : x = 0 := by
        by_contra hx
        simpa [hx,h1] using all x⁻¹
      simp [hx]
    · exfalso
      apply hg (-x/y)
      ext z
      change h ((-x / y) * z) = g z
      have e := all (z/y)
      rw [div_mul_cancel₀ z hy] at e
      rw [show (-x/y)*z = -((z/y)*x) by ring, map_neg]
      exact neg_eq_of_add_eq_zero_left (by rwa [add_comm])

end OMA.P160889

theorem OMA.solution : type_of% @OMA.S_mo_160889.main := OMA.P160889.main
