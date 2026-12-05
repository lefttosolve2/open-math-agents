import OMAStatements.S_mo_385948
import Mathlib

open OMA.S_mo_385948 in
theorem OMA.solution : type_of% @OMA.S_mo_385948.main := by
  intro p n _ _ A B _ _
  constructor
  · intro h s
    have h1 := h (fun j => if j ∈ s then 1 else 0) (fun j => if j ∈ s then 0 else 1)
    have heq : A * Matrix.diagonal (fun j => if j ∈ s then (1 : ZMod p) else 0) +
        B * Matrix.diagonal (fun j => if j ∈ s then (0 : ZMod p) else 1) = mixedColumns A B s := by
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_diagonal, mixedColumns]
      split_ifs <;> simp
    rw [heq] at h1
    exact h1
  · intro h l m
    unfold Matrix.permanent
    simp only [Matrix.add_apply, Matrix.mul_diagonal]
    simp only [Fintype.prod_add]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro t _
    have key : ∀ σ : Equiv.Perm (Fin n),
        (∏ a ∈ t, A (σ a) a * l a) * ∏ a ∈ tᶜ, B (σ a) a * m a =
          ((∏ a ∈ t, l a) * ∏ a ∈ tᶜ, m a) * ∏ a, mixedColumns A B t (σ a) a := by
      intro σ
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have h2 : ∏ a, mixedColumns A B t (σ a) a =
          (∏ a ∈ t, A (σ a) a) * ∏ a ∈ tᶜ, B (σ a) a := by
        rw [← Finset.prod_mul_prod_compl t]
        congr 1
        · exact Finset.prod_congr rfl (fun a ha => by simp [mixedColumns, ha])
        · exact Finset.prod_congr rfl (fun a ha => by simp [mixedColumns, Finset.mem_compl.1 ha])
      rw [h2]
      ring
    rw [Finset.sum_congr rfl (fun σ _ => key σ), ← Finset.mul_sum]
    have h3 := h t
    unfold Matrix.permanent at h3
    rw [h3, mul_zero]
