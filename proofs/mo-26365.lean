import OMAStatements.S_mo_26365
import Mathlib

namespace OMA.X_mo_26365

open OMA.S_mo_26365 Filter Topology

def A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; 1, 1, 0; -1, 0, 1]

def b : Fin 3 → ℝ := ![2, -1, 0]

lemma jac_eq (x : Fin 3 → ℝ) : jacobi A b x = ![2 - x 1 - x 2, -1 - x 0, x 0] := by
  funext i
  unfold jacobi
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_three]
  fin_cases i <;> simp [A, b] <;> ring

lemma jac3 (x : Fin 3 → ℝ) : jacobi A b (jacobi A b (jacobi A b x)) = ![3, -4, 3] := by
  rw [jac_eq x, jac_eq, jac_eq]
  funext i
  fin_cases i <;> simp <;> ring

lemma F_eq (x : Fin 3 → ℝ) :
    (projection ∘ jacobi A b) x = ![max (2 - x 1 - x 2) 0, max (-1 - x 0) 0, max (x 0) 0] := by
  funext i
  simp only [Function.comp, projection, jac_eq]
  fin_cases i <;> simp

lemma F4 : (projection ∘ jacobi A b)^[4] 0 = 0 := by
  have h1 : (projection ∘ jacobi A b) 0 = ![2, 0, 0] := by
    rw [F_eq]; funext i; fin_cases i <;> simp <;> norm_num
  have h2 : (projection ∘ jacobi A b) ![2, 0, 0] = ![2, 0, 2] := by
    rw [F_eq]; funext i; fin_cases i <;> simp <;> norm_num
  have h3 : (projection ∘ jacobi A b) ![2, 0, 2] = ![0, 0, 2] := by
    rw [F_eq]; funext i; fin_cases i <;> simp <;> norm_num
  have h4 : (projection ∘ jacobi A b) ![0, 0, 2] = 0 := by
    rw [F_eq]; funext i; fin_cases i <;> simp <;> norm_num
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4]

lemma F1 : (projection ∘ jacobi A b) 0 = ![2, 0, 0] := by
  rw [F_eq]; funext i; fin_cases i <;> simp <;> norm_num

end OMA.X_mo_26365

open OMA.S_mo_26365 OMA.X_mo_26365 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26365.main) := by
  intro h
  have hdiag : ∀ i, A i i ≠ 0 := by
    intro i; fin_cases i <;> simp [A]
  have hconv : ∀ x, convergesFrom (jacobi A b) x := by
    intro x
    refine ⟨![3, -4, 3], tendsto_atTop_of_eventually_const (i₀ := 3) fun k hk => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = 3 + m := ⟨k - 3, by omega⟩
    rw [Function.iterate_add_apply]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    exact jac3 _
  obtain ⟨y, hy⟩ := h 3 A b hdiag hconv 0 (fun i => le_refl _)
  set F := projection ∘ jacobi A b with hF
  have hmul : ∀ k, F^[4 * k] 0 = 0 := by
    intro k
    rw [Function.iterate_mul]
    exact Function.iterate_fixed F4 k
  have t1 : Tendsto (fun k : ℕ => F^[4 * k] 0) atTop (𝓝 y) :=
    hy.comp (f := fun k => 4 * k) (tendsto_atTop_atTop.2 fun c => ⟨c, fun a ha => by omega⟩)
  have t2 :=
    hy.comp (f := fun k => 4 * k + 1) (tendsto_atTop_atTop.2 fun c => ⟨c, fun a ha => by omega⟩)
  simp only [hmul] at t1
  simp only [Function.comp_def, Function.iterate_succ_apply', hmul] at t2
  have e1 := tendsto_nhds_unique t1 tendsto_const_nhds
  have e2 := tendsto_nhds_unique t2 tendsto_const_nhds
  rw [e1, hF, F1] at e2
  have := congrFun e2 0
  simp at this
