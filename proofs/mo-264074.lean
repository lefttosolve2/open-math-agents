import OMAStatements.S_mo_264074
import Mathlib

namespace OMA.X_mo_264074
open Matrix

noncomputable def Vm (e d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![e, 0, -d; 0, 1, 0; d, 0, e]
noncomputable def Ax (e d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![e, 0, d; 0, 1, 0; 0, 0, 0]

theorem lin (e d : ℝ) (he : e ≠ 0) :
    LinearIndependent ℝ (fun j : Fin 2 => (Ax e d).col (Fin.castLE (by norm_num : 2 ≤ 3) j)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  simp [Fin.sum_univ_two, Matrix.col, Ax] at h0 h1
  fin_cases i
  · rcases h0 with h0 | h0
    · exact h0
    · exact absurd h0 he
  · simpa using h1

theorem spn (e d : ℝ) (he : e ≠ 0) : ∀ j, (Ax e d).col j ∈ Submodule.span ℝ
          (Set.range fun l : Fin 2 => (Ax e d).col (Fin.castLE (by norm_num : 2 ≤ 3) l)) := by
  intro j
  fin_cases j
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.subset_span ⟨1, rfl⟩
  · have : (Ax e d).col 2 = (d / e) • (Ax e d).col 0 := by
      ext r; fin_cases r <;> simp [Matrix.col, Ax] <;> field_simp
    show (Ax e d).col 2 ∈ _
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

theorem case0 (e d : ℝ) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin 3 => 2 - 1 ≤ r.val),
      (∑ j, Vm e d (Equiv.swap (Fin.castLE (by norm_num : 2 ≤ 3) (0 : Fin 2)) ⟨2 - 1, by omega⟩ r) j
        * (![0, 1, 0] : Fin 3 → ℝ) j) ^ 2 = 0 := by
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp [Fin.sum_univ_three, Vm, Equiv.swap_apply_def, Fin.castLE]

theorem case1 (e d : ℝ) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin 3 => 2 - 1 ≤ r.val),
      (∑ j, Vm e d (Equiv.swap (Fin.castLE (by norm_num : 2 ≤ 3) (1 : Fin 2)) ⟨2 - 1, by omega⟩ r) j
        * (![0, 0, 1] : Fin 3 → ℝ) j) ^ 2 = e ^ 2 := by
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp [Fin.sum_univ_three, Vm, Fin.castLE]

theorem orth (e d : ℝ) (h : e ^ 2 + d ^ 2 = 1) : (Vm e d)ᵀ * Vm e d = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Vm, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [h]

theorem Am (e d : ℝ) : Ax e d = (1 : Matrix (Fin 3) (Fin 3) ℝ) * (Matrix.of fun (r : Fin 3) (j : Fin 3) =>
      if r.val = j.val then (![1, 1, 0] : Fin 3 → ℝ) j else 0) * (Vm e d)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Vm, Ax, Matrix.mul_apply, Fin.sum_univ_three]

theorem anti : Antitone (![1, 1, 0] : Fin 3 → ℝ) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab ⊢

theorem pos : ∀ j : Fin 3, 0 < (![1, 1, 0] : Fin 3 → ℝ) j ↔ j.val < 2 := by
  intro j; fin_cases j <;> simp

theorem nonneg : ∀ j : Fin 3, 0 ≤ (![1, 1, 0] : Fin 3 → ℝ) j := by
  intro j; fin_cases j <;> simp

end OMA.X_mo_264074

open OMA.X_mo_264074 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264074.main) := by
  intro h
  obtain ⟨c, hc, H⟩ := h 3 3 2 le_rfl (by norm_num) (by norm_num)
  set e : ℝ := min (c / 2) (1 / 2) with he
  have he0 : 0 < e := lt_min (by linarith) (by norm_num)
  have hec : e < c := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have he1 : e ≤ 1 / 2 := min_le_right _ _
  set d : ℝ := Real.sqrt (1 - e ^ 2) with hd
  have hd2 : e ^ 2 + d ^ 2 = 1 := by
    rw [hd, Real.sq_sqrt (by nlinarith)]; ring
  obtain ⟨i, hi⟩ := H (Ax e d) 1 (Vm e d) ![1, 1, 0] (by simp) (orth e d hd2) anti nonneg pos
    (Am e d) (lin e d he0.ne') (spn e d he0.ne')
  clear H
  clear_value e d
  have hi2 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi2 with rfl | rfl
  · have := hi ![0, 1, 0] (by intro j hj; fin_cases j <;> first | rfl | (simp at hj))
    rw [case0] at this
    have h1 : ∑ j, (![0, 1, 0] : Fin 3 → ℝ) j ^ 2 = 1 := by simp [Fin.sum_univ_three]
    rw [h1] at this
    nlinarith
  · have := hi ![0, 0, 1] (by intro j hj; fin_cases j <;> first | rfl | (simp at hj))
    rw [case1] at this
    have h1 : ∑ j, (![0, 0, 1] : Fin 3 → ℝ) j ^ 2 = 1 := by simp [Fin.sum_univ_three]
    rw [h1] at this
    nlinarith
