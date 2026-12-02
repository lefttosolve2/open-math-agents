import OMAStatements.S_mo_231738
import Mathlib

namespace OMA.P_mo_231738

open Filter OMA.S_mo_231738
open scoped Matrix Topology

private def vecs : Fin 4 → Fin 2 → ℝ :=
  ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]

private lemma vecs_inj : Function.Injective vecs := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first
    | rfl
    | (have h0 := congrFun hab 0; have h1 := congrFun hab 1
       simp [vecs] at h0 h1 <;> linarith)

private lemma vecs_ne_zero : ∀ a, vecs a ≠ 0 := by
  intro a ha
  fin_cases a <;>
    (have h0 := congrFun ha 0; have h1 := congrFun ha 1
     simp [vecs] at h0 h1)

private lemma vecs_span : Submodule.span ℝ (Set.range vecs) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = x 0 • vecs 0 + x 1 • vecs 2 := by
    ext i
    fin_cases i <;> simp [vecs]
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

private lemma vecs_not_pairwise : ¬ Pairwise (fun a b => vecs a ⬝ᵥ vecs b = 0) := by
  intro hp
  have h01 := hp (show (0 : Fin 4) ≠ 1 by decide)
  simp [vecs, dotProduct, Fin.sum_univ_two] at h01

private lemma step_initial : step vecs (initial 2) = initial 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [step, initial, vecs, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_two] <;>
    norm_num

end OMA.P_mo_231738

theorem OMA.solution : type_of% @OMA.S_mo_231738.main := by
  intro h
  obtain ⟨L, _, hLL, _, htend⟩ := h 2 4 (by decide) (by decide)
    OMA.P_mo_231738.vecs
    OMA.P_mo_231738.vecs_inj
    OMA.P_mo_231738.vecs_ne_zero
    OMA.P_mo_231738.vecs_span
    OMA.P_mo_231738.vecs_not_pairwise
  have hiter : (fun k : ℕ => (OMA.S_mo_231738.step OMA.P_mo_231738.vecs)^[k]
      (OMA.S_mo_231738.initial 2)) = fun _ => OMA.S_mo_231738.initial 2 := by
    funext k
    exact Function.iterate_fixed OMA.P_mo_231738.step_initial k
  rw [hiter] at htend
  have hL : L = OMA.S_mo_231738.initial 2 :=
    tendsto_nhds_unique htend tendsto_const_nhds
  rw [hL] at hLL
  have h00 := congrFun (congrFun hLL 0) 0
  simp [OMA.S_mo_231738.initial, Matrix.mul_apply, Fin.sum_univ_two] at h00
