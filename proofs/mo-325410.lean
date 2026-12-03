import OMAStatements.S_mo_325410

namespace OMA.X_mo_325410
open Matrix OMA.S_mo_325410

theorem gram {m n : ℕ} (e : Fin n ↪ Fin m) (A : Matrix (Fin m) (Fin m) ℂ) :
    Aᴴ * selected e * A = (rows e A)ᴴ * rows e A := by
  classical
  ext j k
  simp only [selected]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, rows, conjTranspose_apply]
  calc (∑ l, star (A l j) * (if l ∈ Set.range e then (1:ℂ) else 0) * A l k)
      = ∑ l ∈ Finset.univ.map e, star (A l j) * (if l ∈ Set.range e then (1:ℂ) else 0) * A l k := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro l _ hl
        have : l ∉ Set.range e := by
          rintro ⟨i, rfl⟩; exact hl (Finset.mem_map_of_mem e (Finset.mem_univ i))
        rw [if_neg this]; ring
    _ = ∑ l ∈ Finset.univ.map e, star (A l j) * A l k := by
        refine Finset.sum_congr rfl (fun l hl => ?_)
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hl
        rw [if_pos ⟨i, rfl⟩]; ring
    _ = ∑ i, star (A (e i) j) * A (e i) k := Finset.sum_map _ _ _

theorem part1 {m n : ℕ} (e : Fin n ↪ Fin m) (A : Matrix (Fin m) (Fin m) ℂ) (d : Fin m → ℝ)
    (t : ℂ) (ht : ∀ i, t ≠ (d i : ℂ)) :
    (Aᴴ * selected e * A + diagonal (fun i => (d i : ℂ))).charpoly.eval t =
      (∏ i, (t - (d i : ℂ))) *
        (1 - rows e A * diagonal (fun i => (t - (d i : ℂ))⁻¹) * (rows e A)ᴴ).det := by
  rw [Matrix.eval_charpoly, gram]
  set U := rows e A
  set Δ' : Matrix (Fin m) (Fin m) ℂ := diagonal (fun i => (t - (d i : ℂ))⁻¹)
  have hone : diagonal (fun i => t - (d i : ℂ)) * Δ' = 1 := by
    simp only [Δ', diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (sub_ne_zero.mpr (ht i))
  have hC : Matrix.scalar (Fin m) t - (Uᴴ * U + diagonal (fun i => (d i : ℂ))) =
      diagonal (fun i => t - (d i : ℂ)) * (1 - Δ' * Uᴴ * U) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hone,
      Matrix.one_mul]
    ext i j
    simp only [Matrix.scalar_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  rw [hC, det_mul, det_diagonal, det_one_sub_mul_comm, ← Matrix.mul_assoc]

end OMA.X_mo_325410

open OMA.X_mo_325410 in
theorem OMA.solution : type_of% @OMA.S_mo_325410.main := by
  intro m n e A d
  dsimp only
  refine ⟨fun t ht => part1 e A d t ht, ?_⟩
  intro p hp
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.finite_range (fun i => (d i : ℂ))).infinite_compl
  intro x hx
  have hx' : ∀ i, x ≠ (d i : ℂ) := fun i h => hx ⟨i, h.symm⟩
  show p.eval x = _
  rw [hp x hx', part1 e A d x hx']
