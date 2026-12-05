import OMAStatements.S_mo_81123
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_81123.main := by
  intro G _ _
  have : NeZero ((Nat.card G : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  refine ⟨n, d, e, fun i => Nat.pos_of_ne_zero (hd i).ne, fun a => ?_⟩
  have h1 : (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a).det = 0 ↔ ¬ IsUnit a := by
    rw [← Algebra.lmul_isUnit_iff (R := ℂ), LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      not_not]
  have h2 : IsUnit a ↔ ∀ i, IsUnit (e a i) := by
    rw [← Pi.isUnit_iff]
    exact ⟨fun h => h.map e, fun h => by simpa using h.map e.symm⟩
  rw [h1, h2]
  push Not
  exact exists_congr fun i => by rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
