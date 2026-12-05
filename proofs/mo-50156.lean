import OMAStatements.S_mo_50156
import Mathlib

namespace OMA.S_mo_50156

def sumL : Vec →ₗ[ℝ] ℝ where
  toFun x := x 0 + x 1 + x 2
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def V0 : Submodule ℝ Vec := LinearMap.ker sumL

lemma finrank_V0 : Module.finrank ℝ V0 = 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker sumL
  have hr : LinearMap.range sumL = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    exact ⟨fun _ => r / 3, by show r / 3 + r / 3 + r / 3 = r; ring⟩
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  show Module.finrank ℝ (LinearMap.ker sumL) = 2
  omega

lemma ej_mem (W : Submodule ℝ Vec)
    (hW : ∀ x ∈ V0, ‖x‖ = sSup (pairing x '' testBall W)) (j : Fin 3) :
    (fun i => if j = i then (1 : ℝ) else 0 : Vec) ∈ W := by
  have hxV : (fun i => if j = i then (2 : ℝ) else -1 : Vec) ∈ V0 := by
    show sumL _ = 0
    fin_cases j <;> simp [sumL] <;> norm_num
  have h2 : (2 : ℝ) ≤ ‖(fun i => if j = i then (2 : ℝ) else -1 : Vec)‖ := by
    have := norm_le_pi_norm (fun i => if j = i then (2 : ℝ) else -1 : Vec) j
    simpa using this
  have hcl : IsClosed (W : Set Vec) := W.closed_of_finiteDimensional
  have hgoal : (fun i => if j = i then (1 : ℝ) else 0 : Vec) ∈ closure (W : Set Vec) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hne : (pairing (fun i => if j = i then (2 : ℝ) else -1) '' testBall W).Nonempty :=
      ⟨_, 0, ⟨W.zero_mem, by simp⟩, rfl⟩
    have hlt : 2 - ε <
        sSup (pairing (fun i => if j = i then (2 : ℝ) else -1) '' testBall W) := by
      rw [← hW _ hxV]; linarith
    obtain ⟨_, ⟨y, ⟨hyW, hy1⟩, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne hlt
    refine ⟨y, hyW, ?_⟩
    rw [dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    simp only [pairing, Fin.sum_univ_three] at hy hy1
    have a0 := le_abs_self (y 0)
    have b0 := neg_abs_le (y 0)
    have a1 := le_abs_self (y 1)
    have b1 := neg_abs_le (y 1)
    have a2 := le_abs_self (y 2)
    have b2 := neg_abs_le (y 2)
    rw [abs_lt]
    fin_cases j <;> fin_cases i <;> simp at hy ⊢ <;> (constructor <;> linarith)
  rwa [hcl.closure_eq] at hgoal

end OMA.S_mo_50156

open OMA.S_mo_50156 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50156.main) := by
  intro h
  obtain ⟨W, hW2, hW⟩ := h V0 finrank_V0
  have htop : W = ⊤ := by
    rw [eq_top_iff]
    intro y _
    rw [pi_eq_sum_univ y]
    exact W.sum_mem (fun j _ => W.smul_mem _ (ej_mem W hW j))
  rw [htop, finrank_top, Module.finrank_fin_fun] at hW2
  omega
