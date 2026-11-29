import OMAStatements.S_mo_362256

/-!
# A weighted insertion argument for the wreath product

Source: https://mathoverflow.net/questions/362256
-/

open OMA.S_mo_362256
open scoped BigOperators

namespace WreathCycleProof

variable {G : Type*} [Group G] [Fintype G]

/-- Left multiplication of a single edge label permutes all labelings. -/
private theorem sum_update_mul {n : ℕ} (j : Fin n) (a : G) (F : (Fin n → G) → ℤ) :
    (∑ v, F (Function.update v j (a * v j))) = ∑ v, F v := by
  classical
  let e : (Fin n → G) ≃ (Fin n → G) :=
    { toFun := fun v => Function.update v j (a * v j)
      invFun := fun v => Function.update v j (a⁻¹ * v j)
      left_inv := by
        intro v
        funext i
        by_cases h : i = j <;> simp [Function.update, h]
      right_inv := by
        intro v
        funext i
        by_cases h : i = j <;> simp [Function.update, h] }
  exact e.sum_comp F

private theorem singleton_sum (χ : G → ℤ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∑ g : Fin (n+1) → G, weight χ (Equiv.Perm.decomposeFin.symm (0, σ)) g) =
      (∑ a : G, χ a) * ∑ v : Fin n → G, weight χ σ v := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => G)).sum_comp]
  simp [Fintype.sum_prod_type, Fin.consEquiv, weight, cycleProducts,
    ← Finset.mul_sum, Finset.sum_mul]

private theorem insert_sum (χ : G → ℤ) {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (∑ g : Fin (n+1) → G, weight χ (Equiv.Perm.decomposeFin.symm (j.succ, σ)) g) =
      (Fintype.card G : ℤ) * ∑ v : Fin n → G, weight χ σ v := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => G)).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk, weight,
    cycleProducts, Equiv.apply_symm_apply, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ]
  change (∑ a : G, ∑ v : Fin n → G, weight χ σ (Function.update v j (a * v j))) = _
  simp [sum_update_mul]
  rfl

theorem weighted_sum (χ : G → ℤ) (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), ∑ g : Fin n → G, weight χ σ g) =
      ∏ j ∈ Finset.range n, ((∑ x : G, χ x) + (j : ℤ) * Fintype.card G) := by
  classical
  induction n with
  | zero => simp [weight, cycleProducts]
  | succ n ih =>
    rw [← (Equiv.Perm.decomposeFin (n := n)).symm.sum_comp, Fintype.sum_prod_type,
      Fin.sum_univ_succ]
    simp only [singleton_sum, insert_sum, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.prod_range_succ]
    rw [ih]
    ring

end WreathCycleProof

theorem OMA.solution : type_of% @OMA.S_mo_362256.main := by
  intro G _ _ χ _ n
  exact WreathCycleProof.weighted_sum χ n
