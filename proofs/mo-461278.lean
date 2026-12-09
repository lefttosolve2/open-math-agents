import OMAStatements.S_mo_461278
import Mathlib

-- Problem: mo-461278
-- Upstream: https://mathoverflow.net/questions/461278
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux461278
open OMA.S_mo_461278

theorem key {m : ℕ} (u v : Fin m → ℂ) (a b c d : ℂ) :
    wedge (a • u + b • v) (c • u + d • v) = (a * d - b * c) • wedge u v := by
  ext i j
  simp only [wedge, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem nz {m : ℕ} (u v : Fin m → ℂ) (h : LinearIndependent ℂ ![u, v]) : wedge u v ≠ 0 := by
  intro hw
  rw [LinearIndependent.pair_iff] at h
  have hu : u = 0 := by
    funext i
    have hc : (v i) • u + (-(u i)) • v = 0 := by
      funext k
      have := congrFun (congrFun hw k) i
      simp only [wedge, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.zero_apply] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination this
    exact neg_eq_zero.1 (h _ _ hc).2
  have := h 1 0 (by simp [hu])
  exact one_ne_zero this.1

end OMA.Aux461278

open OMA.Aux461278 OMA.S_mo_461278 in
theorem OMA.solution : type_of% @OMA.S_mo_461278.main := by
  intro m u v h a b c d
  rw [key]
  have hw := nz u v h
  constructor
  · intro he
    have h2 : (a * d - b * c - 1) • wedge u v = 0 := by rw [sub_smul, he, one_smul, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · linear_combination h3
    · exact absurd h3 hw
  · intro he; rw [he, one_smul]
