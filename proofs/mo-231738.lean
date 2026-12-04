import OMAStatements.S_mo_231738
import Mathlib

open OMA.S_mo_231738 Filter Topology

/-- Four vectors forming a tight frame of the plane. -/
def OMA.v231738 : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]

theorem OMA.fix231738 : step OMA.v231738 (initial 2) = initial 2 := by
  ext i j
  unfold step initial
  simp only [Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [OMA.v231738, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;>
    norm_num

theorem OMA.solution : type_of% @OMA.S_mo_231738.main := by
  intro h
  have hinj : Function.Injective OMA.v231738 := by
    intro a b hab
    have h1 := congrArg (fun w : Fin 2 → ℝ => w 0 + 2 * w 1) hab
    fin_cases a <;> fin_cases b <;> simp [OMA.v231738] at h1 ⊢ <;> norm_num at h1
  have hne : ∀ a, OMA.v231738 a ≠ 0 := by
    intro a ha
    have h1 := congrArg (fun w : Fin 2 → ℝ => w 0 * w 0 + w 1 * w 1) ha
    fin_cases a <;> simp [OMA.v231738] at h1 <;> norm_num at h1
  have hspan : Submodule.span ℝ (Set.range OMA.v231738) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w = w 0 • OMA.v231738 0 + w 1 • OMA.v231738 1 := by
      ext i
      fin_cases i <;> simp [OMA.v231738]
    rw [hw]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hnp : ¬ Pairwise (fun a b => OMA.v231738 a ⬝ᵥ OMA.v231738 b = 0) := by
    intro hp
    have h1 := hp (show (0 : Fin 4) ≠ 2 by decide)
    simp [OMA.v231738, dotProduct, Fin.sum_univ_two] at h1
  obtain ⟨L, -, hLL, -, hlim⟩ := h 2 4 (by norm_num) (by norm_num) OMA.v231738 hinj hne hspan hnp
  have hconst : ∀ k : ℕ, (step OMA.v231738)^[k] (initial 2) = initial 2 :=
    fun k => Function.iterate_fixed OMA.fix231738 k
  have hL : L = initial 2 := by
    refine tendsto_nhds_unique hlim ?_
    simp only [hconst]
    exact tendsto_const_nhds
  rw [hL] at hLL
  have h00 := congrFun (congrFun hLL 0) 0
  simp [initial, Matrix.mul_apply, Matrix.one_apply] at h00
