import OMAStatements.S_mo_351785
import Mathlib

lemma OMA.sign_mul351785 {n : ℕ} (a b : Equiv.Perm (Fin n)) :
    OMA.S_mo_351785.sign (a * b) = OMA.S_mo_351785.sign a * OMA.S_mo_351785.sign b := by
  simp [OMA.S_mo_351785.sign, Equiv.Perm.sign_mul]

lemma OMA.sign_sq351785 {n : ℕ} (a : Equiv.Perm (Fin n)) :
    OMA.S_mo_351785.sign a * OMA.S_mo_351785.sign a = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign a) with h | h <;> simp [OMA.S_mo_351785.sign, h]

theorem OMA.solution : type_of% @OMA.S_mo_351785.main := by
  refine ⟨?_, ?_⟩
  · intro n r T τ
    unfold OMA.S_mo_351785.cayley
    rw [← mul_div_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.piCongrRight (fun j => Equiv.mulLeft (τ j))) _ _ ?_
    intro σ
    have h1 : (∏ j, OMA.S_mo_351785.sign (τ j)) * (∏ j, OMA.S_mo_351785.sign (τ j * σ j))
        = ∏ j, OMA.S_mo_351785.sign (σ j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [OMA.sign_mul351785, ← mul_assoc, OMA.sign_sq351785, one_mul]
    have h2 : ∀ j, (Equiv.piCongrRight (fun j => Equiv.mulLeft (τ j))) σ j = τ j * σ j :=
      fun j => rfl
    simp only [h2, Equiv.Perm.mul_apply]
    rw [← mul_assoc, h1]
  · intro n r T hn hr
    unfold OMA.S_mo_351785.cayley
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h
      simp [Fin.ext_iff] at h
    have hρ : OMA.S_mo_351785.sign (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩) = -1 := by
      simp [OMA.S_mo_351785.sign, Equiv.Perm.sign_swap h01]
    generalize Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ = ρ at hρ
    have key : ∀ σ : Fin r → Equiv.Perm (Fin n),
        (∏ j, OMA.S_mo_351785.sign (σ j * ρ)) * ∏ i : Fin n, T (fun j => (σ j * ρ) i)
          = -((∏ j, OMA.S_mo_351785.sign (σ j)) * ∏ i : Fin n, T (fun j => σ j i)) := by
      intro σ
      have a1 : (∏ j, OMA.S_mo_351785.sign (σ j * ρ)) = -(∏ j, OMA.S_mo_351785.sign (σ j)) := by
        simp only [OMA.sign_mul351785, hρ]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          hr.neg_one_pow]
        ring
      have a2 : (∏ i : Fin n, T (fun j => (σ j * ρ) i)) = ∏ i : Fin n, T (fun j => σ j i) := by
        simp only [Equiv.Perm.mul_apply]
        exact Equiv.prod_comp ρ (fun i => T (fun j => σ j i))
      rw [a1, a2]
      ring
    have hN : (∑ σ : Fin r → Equiv.Perm (Fin n),
        (∏ j, OMA.S_mo_351785.sign (σ j)) * ∏ i : Fin n, T (fun j => σ j i))
        = ∑ σ : Fin r → Equiv.Perm (Fin n),
          (∏ j, OMA.S_mo_351785.sign (σ j * ρ)) * ∏ i : Fin n, T (fun j => (σ j * ρ) i) := by
      refine (Fintype.sum_equiv (Equiv.piCongrRight (fun _ => Equiv.mulRight ρ)) _ _ ?_).symm
      intro σ
      rfl
    have hN0 : (∑ σ : Fin r → Equiv.Perm (Fin n),
        (∏ j, OMA.S_mo_351785.sign (σ j)) * ∏ i : Fin n, T (fun j => σ j i)) = 0 := by
      have h3 := hN
      simp only [key, Finset.sum_neg_distrib] at h3
      linarith
    rw [hN0, zero_div]
