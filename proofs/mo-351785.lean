import OMAStatements.S_mo_351785
import Mathlib

open OMA.S_mo_351785

theorem sp241_sign_mul {n : ℕ} (a b : Equiv.Perm (Fin n)) :
    sign (a * b) = sign a * sign b := by
  simp [sign, Equiv.Perm.sign_mul]

theorem sp241_sign_sq {n : ℕ} (a : Equiv.Perm (Fin n)) :
    sign a * sign a = 1 := by
  unfold sign
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_351785.main := by
  refine ⟨?_, ?_⟩
  · intro n r T τ
    unfold cayley
    rw [mul_div_assoc']
    congr 1
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => ?_)
    have e1 : ∀ j, ((Equiv.mulLeft τ) σ) j = τ j * σ j := fun j => rfl
    simp only [e1, Equiv.Perm.mul_apply, sp241_sign_mul, Finset.prod_mul_distrib]
    have h1 : (∏ j, sign (τ j)) * ∏ j, sign (τ j) = 1 := by
      rw [← Finset.prod_mul_distrib]; simp [sp241_sign_sq]
    linear_combination (-((∏ j, sign (σ j)) *
      ∏ i, T (fun j => τ j (σ j i)))) * h1
  · intro n r T hn hr
    have hab : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h
    set τ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ with hτdef
    have hτ : sign τ = -1 := by
      simp [sign, hτdef, Equiv.Perm.sign_swap hab]
    unfold cayley
    suffices hS : (∑ σ : Fin r → Equiv.Perm (Fin n),
        (∏ j, sign (σ j)) * ∏ i : Fin n, T (fun j => σ j i)) = 0 by
      rw [hS, zero_div]
    have key := Fintype.sum_equiv (Equiv.mulRight (fun _ : Fin r => τ))
      (fun σ : Fin r → Equiv.Perm (Fin n) =>
        (∏ j, sign (σ j)) * ∏ i : Fin n, T (fun j => σ j i))
      (fun σ => -((∏ j, sign (σ j)) * ∏ i : Fin n, T (fun j => σ j i)))
      (fun σ => by
        have e1 : ∀ j, ((Equiv.mulRight (fun _ : Fin r => τ)) σ) j = σ j * τ := fun j => rfl
        simp only [e1, Equiv.Perm.mul_apply, sp241_sign_mul, hτ, Finset.prod_mul_distrib]
        rw [Equiv.prod_comp τ (fun i => T (fun j => σ j i))]
        simp [Finset.prod_const, hr.neg_one_pow])
    rw [Finset.sum_neg_distrib] at key
    linarith
