import OMAStatements.S_mo_325410
import Mathlib

open Matrix OMA.S_mo_325410

theorem OMA.sel325410 {m n : ℕ} (e : Fin n ↪ Fin m) (A : Matrix (Fin m) (Fin m) ℂ) :
    Aᴴ * selected e * A = (rows e A)ᴴ * rows e A := by
  classical
  ext j k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∀ i, (Aᴴ * selected e) j i = (if i ∈ Set.range e then star (A i j) else 0) := by
    intro i
    unfold selected
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    split_ifs <;> simp
  simp only [h1]
  have h2 : ∀ l, (rows e A)ᴴ j l * rows e A l k = star (A (e l) j) * A (e l) k := fun l => rfl
  simp only [h2]
  rw [← Finset.sum_map Finset.univ e (fun i => star (A i j) * A i k)]
  rw [← Finset.univ_inter (Finset.univ.map e), ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ Set.range e
  · have h' : i ∈ Finset.univ.map e := by
      obtain ⟨l, rfl⟩ := h
      exact Finset.mem_map_of_mem _ (Finset.mem_univ l)
    rw [if_pos h, if_pos h']
  · have h' : i ∉ Finset.univ.map e := by
      intro hc
      obtain ⟨l, _, rfl⟩ := Finset.mem_map.1 hc
      exact h ⟨l, rfl⟩
    rw [if_neg h, if_neg h', zero_mul]

theorem OMA.form325410 {m n : ℕ} (U : Matrix (Fin n) (Fin m) ℂ) (d : Fin m → ℝ) (t : ℂ)
    (ht : ∀ i, t ≠ (d i : ℂ)) :
    (Uᴴ * U + diagonal (fun i => (d i : ℂ))).charpoly.eval t
      = (∏ i, (t - (d i : ℂ))) *
        (1 - U * diagonal (fun i => (t - (d i : ℂ))⁻¹) * Uᴴ).det := by
  rw [Matrix.eval_charpoly]
  have h1 : (fun i => (t - (d i : ℂ)) * (t - (d i : ℂ))⁻¹) = fun _ => (1 : ℂ) := by
    funext i
    exact mul_inv_cancel₀ (sub_ne_zero.2 (ht i))
  have e1 : diagonal (fun i => t - (d i : ℂ))
      * (diagonal (fun i => (t - (d i : ℂ))⁻¹) * Uᴴ * U) = Uᴴ * U := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, h1,
      Matrix.diagonal_one, Matrix.one_mul]
  have e2 : Matrix.scalar (Fin m) t - diagonal (fun i => (d i : ℂ))
      = diagonal (fun i => t - (d i : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.diagonal_apply]
  have hΛ : Matrix.scalar (Fin m) t - (Uᴴ * U + diagonal (fun i => (d i : ℂ)))
      = diagonal (fun i => t - (d i : ℂ))
        * (1 - diagonal (fun i => (t - (d i : ℂ))⁻¹) * Uᴴ * U) := by
    rw [Matrix.mul_sub, Matrix.mul_one, e1, ← e2]
    abel
  rw [hΛ, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_one_sub_mul_comm, ← Matrix.mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_325410.main := by
  intro m n e A d
  intro C U
  have hC : C = Uᴴ * U + diagonal (fun i => (d i : ℂ)) := by
    show Aᴴ * selected e * A + diagonal (fun i => (d i : ℂ)) = _
    rw [OMA.sel325410]
  have hform : ∀ t : ℂ, (∀ i, t ≠ (d i : ℂ)) → C.charpoly.eval t
      = (∏ i, (t - (d i : ℂ))) *
        (1 - U * diagonal (fun i => (t - (d i : ℂ))⁻¹) * Uᴴ).det := by
    intro t ht
    rw [hC]
    exact OMA.form325410 U d t ht
  refine ⟨hform, ?_⟩
  intro p hp
  apply Polynomial.eq_of_infinite_eval_eq
  have hinf : ({t : ℂ | ∀ i, t ≠ (d i : ℂ)} : Set ℂ).Infinite := by
    have hfin : (Set.range fun i => (d i : ℂ)).Finite := Set.finite_range _
    refine hfin.infinite_compl.mono ?_
    intro t ht i hti
    exact ht ⟨i, hti.symm⟩
  refine hinf.mono ?_
  intro t ht
  show p.eval t = C.charpoly.eval t
  rw [hp t ht, hform t ht]
