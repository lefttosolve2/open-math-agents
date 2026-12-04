import OMAStatements.S_mo_325410

-- Problem: Is there a fast way to compute the lowest eigenvalue of this symmetric PD matrix in this specific scenario?
-- Upstream: formal-conjectures statements/mo-325410.lean:0 (declaration OMA.S_mo_325410.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
`Aᴴ (selected e) A = Uᴴ U` for the selected rows `U`. For `t` off the diagonal entries,
`t - C = T (1 - Λ Uᴴ U)` with `T = diag(t - dᵢ)`, `Λ = T⁻¹`, so
`charpoly C (t) = ∏ (t - dᵢ) · det(1 - (Λ Uᴴ) U) = ∏ (t - dᵢ) · det(1 - U Λ Uᴴ)`
(Weinstein–Aronszajn). A polynomial agreeing with `charpoly C` off a finite set is equal to it.
-/

namespace OMA.MO325410
open Matrix OMA.S_mo_325410

lemma gram_eq {m n : ℕ} (e : Fin n ↪ Fin m) (A : Matrix (Fin m) (Fin m) ℂ) :
    Aᴴ * selected e * A = (rows e A)ᴴ * rows e A := by
  classical
  ext j k
  have hP : Aᴴ * selected e = Matrix.of fun j l =>
      star (A l j) * (if l ∈ Set.range e then 1 else 0) := by
    ext j l
    simp [selected, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  rw [hP]
  simp only [Matrix.mul_apply, Matrix.of_apply, rows, Matrix.conjTranspose_apply]
  have hs : (Finset.univ.filter fun l : Fin m => l ∈ Set.range e) = Finset.univ.map e := by
    ext l; simp
  calc ∑ l, star (A l j) * (if l ∈ Set.range e then 1 else 0) * A l k
      = ∑ l ∈ Finset.univ.filter (fun l : Fin m => l ∈ Set.range e), star (A l j) * A l k := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> simp
    _ = ∑ i, star (A (e i) j) * A (e i) k := by rw [hs, Finset.sum_map]

theorem solution_main' : type_of% @OMA.S_mo_325410.main := by
  intro m n e A d C U
  have hC : C = Uᴴ * U + diagonal (fun i => (d i : ℂ)) := by
    simp only [C, U]
    rw [gram_eq]
  have key : ∀ t : ℂ, (∀ i, t ≠ (d i : ℂ)) →
      C.charpoly.eval t = (∏ i, (t - (d i : ℂ))) *
        (1 - U * diagonal (fun i => (t - (d i : ℂ))⁻¹) * Uᴴ).det := by
    intro t ht
    rw [Matrix.eval_charpoly, hC]
    set Λ := diagonal (fun i => (t - (d i : ℂ))⁻¹) with hΛ
    set T := diagonal (fun i => t - (d i : ℂ)) with hT
    have hTΛ : T * Λ = 1 := by
      rw [hT, hΛ, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      exact mul_inv_cancel₀ (sub_ne_zero.2 (ht i))
    have hTs : T = Matrix.scalar (Fin m) t - diagonal (fun i => (d i : ℂ)) := by
      rw [hT, Matrix.scalar_apply, ← Matrix.diagonal_sub]
    have hfac : Matrix.scalar (Fin m) t - (Uᴴ * U + diagonal (fun i => (d i : ℂ))) =
        T * (1 - Λ * (Uᴴ * U)) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hTΛ, Matrix.one_mul, hTs]
      abel
    rw [hfac, Matrix.det_mul, hT, Matrix.det_diagonal]
    congr 1
    rw [← Matrix.mul_assoc, Matrix.det_one_sub_mul_comm, Matrix.mul_assoc]
  refine ⟨key, fun p hp => ?_⟩
  apply Polynomial.eq_of_infinite_eval_eq
  have hfin : (Set.range (fun i => (d i : ℂ))).Finite := Set.finite_range _
  refine Set.Infinite.mono ?_ hfin.infinite_compl
  intro t ht
  simp only [Set.mem_compl_iff, Set.mem_range, not_exists] at ht
  have ht' : ∀ i, t ≠ (d i : ℂ) := fun i h => ht i h.symm
  simp only [Set.mem_ofPred_eq]
  rw [hp t ht', key t ht']

end OMA.MO325410

theorem OMA.solution : type_of% @OMA.S_mo_325410.main := OMA.MO325410.solution_main'
