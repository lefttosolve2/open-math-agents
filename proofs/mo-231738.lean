import OMAStatements.S_mo_231738
import Mathlib

namespace OMA.X_mo_231738

open Matrix Filter OMA.S_mo_231738
open scoped Topology

def vv : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]

lemma fixed : step vv (initial 2) = initial 2 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [step, initial, vv, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] <;>
    norm_num

end OMA.X_mo_231738

open OMA.X_mo_231738 OMA.S_mo_231738 Matrix Filter in
theorem OMA.solution : type_of% @OMA.S_mo_231738.main := by
  intro h
  obtain ⟨L, -, hLL, -, hT⟩ := h 2 4 (by norm_num) (by norm_num) vv
    (by
      intro a b hab
      have h0 := congrFun hab 0
      have h1 := congrFun hab 1
      fin_cases a <;> fin_cases b <;> simp [vv] at h0 h1 ⊢ <;> norm_num at h0 h1)
    (by
      intro a ha
      fin_cases a <;> simp [vv, funext_iff, Fin.forall_fin_two] at ha)
    (by
      rw [Submodule.eq_top_iff']
      intro x
      have h0 : (![1, 0] : Fin 2 → ℝ) ∈ Submodule.span ℝ (Set.range vv) :=
        Submodule.subset_span ⟨0, rfl⟩
      have h1 : (![0, 1] : Fin 2 → ℝ) ∈ Submodule.span ℝ (Set.range vv) :=
        Submodule.subset_span ⟨1, rfl⟩
      have hx : x = x 0 • (![1, 0] : Fin 2 → ℝ) + x 1 • ![0, 1] := by
        funext i; fin_cases i <;> simp
      rw [hx]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1))
    (by
      intro hp
      have := hp (show (0 : Fin 4) ≠ 2 by decide)
      simp [vv, dotProduct, Fin.sum_univ_two] at this)
  have hconst : (fun k : ℕ => (step vv)^[k] (initial 2)) = fun _ => initial 2 := by
    funext k
    exact Function.iterate_fixed fixed k
  rw [hconst] at hT
  have hL : L = initial 2 := tendsto_nhds_unique hT tendsto_const_nhds
  subst hL
  have := congrFun (congrFun hLL 0) 0
  simp [initial, mul_apply, Fin.sum_univ_two] at this
