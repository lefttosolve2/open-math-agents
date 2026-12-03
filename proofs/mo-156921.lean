import OMAStatements.S_mo_156921
import Mathlib.Tactic.FinCases

namespace OMA.P_mo_156921

open Finset OMA.S_mo_156921

theorem solution : type_of% @OMA.S_mo_156921.main := by
  intro β _ p f hp_nonneg hp_sum hdep hindep b z
  by_cases hconst : f 0 = f 1
  · -- `f` is constant: `Z = f(Y)` is deterministic, hence independent of `Y`.
    have hpY_sum : pY p 0 + pY p 1 = 1 := by
      simp only [pY, Fin.sum_univ_two] at hp_sum ⊢
      rw [add_add_add_comm, hp_sum]
    have hfb : f b = f 0 := by fin_cases b <;> [rfl; exact hconst.symm]
    by_cases hz : f 0 = z
    · have hfilt : univ.filter (fun b' : Fin 2 => f b' = z) = univ := by
        ext b'
        simp only [mem_filter, mem_univ, true_and, iff_true]
        fin_cases b' <;> [exact hz; exact hconst.symm.trans hz]
      rw [if_pos (hfb.trans hz), hfilt, Fin.sum_univ_two, hpY_sum, mul_one]
    · have hfilt : univ.filter (fun b' : Fin 2 => f b' = z) = ∅ := by
        ext b'
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        fin_cases b' <;> [exact hz; exact fun h => hz (hconst.trans h)]
      rw [if_neg (fun h => hz (hfb.symm.trans h)), hfilt, sum_empty, mul_zero]
  · -- `f` is injective: independence of `X` and `f(Y)` implies independence of `X` and `Y`.
    exfalso
    rcases hdep with ⟨a, b₀, hne⟩
    have hspec := hindep a (f b₀)
    have hfilt : univ.filter (fun b' : Fin 2 => f b' = f b₀) = {b₀} := by
      ext b'
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h
        fin_cases b' <;> fin_cases b₀
        · rfl
        · exact absurd h hconst
        · exact absurd h.symm hconst
        · rfl
      · rintro rfl; rfl
    rw [hfilt, sum_singleton, sum_singleton] at hspec
    exact hne hspec

end OMA.P_mo_156921

theorem OMA.solution : type_of% @OMA.S_mo_156921.main :=
  OMA.P_mo_156921.solution
