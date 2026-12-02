import OMAStatements.S_mo_144367
import Mathlib

namespace OMA.S_mo_144367

private theorem w_disproof :
    ¬ (∀ (d : ℕ) (A B : GL (Fin d) ℝ), A * B = B * A →
      ∀ W : Submodule ℝ (Fin d → ℝ),
        (Invariant (A : Matrix (Fin d) (Fin d) ℝ) W ↔ Invariant (B : Matrix (Fin d) (Fin d) ℝ) W)) := by
  intro h
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hM2 : M * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Matrix.one_apply]
  let B : GL (Fin 2) ℝ := ⟨M, M, hM2, hM2⟩
  let W : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {![(1 : ℝ), 0]}
  have hcomm : (1 : GL (Fin 2) ℝ) * B = B * 1 := by simp
  have hiff := h 2 1 B hcomm W
  have hinv1 : Invariant ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) W := by
    intro v hv
    simpa using hv
  have hinvB : Invariant (B : Matrix (Fin 2) (Fin 2) ℝ) W := hiff.mp hinv1
  have hmem : M.mulVec ![(1 : ℝ), 0] ∈ W :=
    hinvB ![(1 : ℝ), 0] (Submodule.subset_span (Set.mem_singleton _))
  rw [Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨c, hc⟩
  have h1 := congrFun hc 1
  simp [M, Matrix.mulVec, dotProduct] at h1

end OMA.S_mo_144367

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144367.main) := OMA.S_mo_144367.w_disproof
