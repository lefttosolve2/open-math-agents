import OMAStatements.S_mo_461278
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_461278

lemma wedge_comb {m : ℕ} (u v : Fin m → ℂ) (a b c d : ℂ) :
    wedge (a • u + b • v) (c • u + d • v) = (a * d - b * c) • wedge u v := by
  ext i j
  simp [wedge, Matrix.vecMulVec_apply]
  ring

lemma wedge_ne {m : ℕ} (u v : Fin m → ℂ) (h : LinearIndependent ℂ ![u, v]) :
    ∃ i j, wedge u v i j ≠ 0 := by
  by_contra hc
  push_neg at hc
  rw [LinearIndependent.pair_iff] at h
  have hu : u = 0 := by
    funext i
    have := h (v i) (-u i) (by
      funext j
      have := hc i j
      simp [wedge, Matrix.vecMulVec_apply] at this ⊢
      linear_combination -this)
    simpa using this.2
  have := h 1 0 (by simp [hu])
  simp at this

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_461278.main := by
  intro m u v h a b c d
  rw [OMA_Helpers.wedge_comb]
  obtain ⟨i, j, hij⟩ := OMA_Helpers.wedge_ne u v h
  constructor
  · intro e
    have := congrFun (congrFun e i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    have h2 : (a * d - b * c - 1) * OMA.S_mo_461278.wedge u v i j = 0 := by
      linear_combination this
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linear_combination h3
    · exact absurd h3 hij
  · intro e
    rw [e, one_smul]
