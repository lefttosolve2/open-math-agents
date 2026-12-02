import OMAStatements.S_mo_351785
import Mathlib

open OMA.S_mo_351785

private lemma sign_mul' {n : ℕ} (σ π : Equiv.Perm (Fin n)) : sign (σ * π) = sign σ * sign π := by
  simp [sign, Equiv.Perm.sign_mul]

private lemma sign_sq' {n : ℕ} (σ : Equiv.Perm (Fin n)) : sign σ * sign σ = 1 := by
  unfold sign
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_351785.main := by
  refine ⟨fun n r T τ => ?_, fun n r T hn hr => ?_⟩
  · unfold cayley
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.piCongrRight fun j => Equiv.mulLeft (τ j)) _ _ (fun σ => ?_)
    simp only [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.coe_mulLeft, Equiv.Perm.mul_apply,
      sign_mul', Finset.prod_mul_distrib]
    have hs : (∏ j, sign (τ j)) * ∏ j, sign (τ j) = 1 := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one (fun j _ => sign_sq' (τ j))
    linear_combination (-((∏ j, sign (σ j)) * ∏ i, T (fun j => τ j (σ j i)))) * hs
  · unfold cayley
    have h0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    set π := Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
    have hπ : sign π = -1 := by simp [π, sign, Equiv.Perm.sign_swap h0]
    set f : (Fin r → Equiv.Perm (Fin n)) → ℝ :=
      fun σ => (∏ j, sign (σ j)) * ∏ i : Fin n, T (fun j => σ j i) with hf
    have key : ∀ σ, f (fun j => σ j * π) = - f σ := by
      intro σ
      simp only [hf, sign_mul', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hπ, hr.neg_one_pow, Equiv.Perm.mul_apply]
      rw [Equiv.prod_comp π (fun i => T (fun j => σ j i))]
      ring
    have hS : ∑ σ, f σ = - ∑ σ, f σ := by
      rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.piCongrRight fun _ => Equiv.mulRight π) f]
      exact Finset.sum_congr rfl (fun σ _ => key σ)
    have : ∑ σ, f σ = 0 := by linarith
    rw [show (∑ σ : Fin r → Equiv.Perm (Fin n), (∏ j, sign (σ j)) * ∏ i : Fin n, T (fun j => σ j i))
      = ∑ σ, f σ from rfl, this, zero_div]
