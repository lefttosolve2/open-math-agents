import OMAStatements.S_mo_351785

namespace OMA.X_mo_351785

open OMA.S_mo_351785
open scoped BigOperators

private theorem sign_mul {n : ℕ} (a b : Equiv.Perm (Fin n)) :
    sign (a * b) = sign a * sign b := by
  simp [sign, Equiv.Perm.sign_mul]

private theorem sign_left_cancel {n : ℕ} (a b : Equiv.Perm (Fin n)) :
    sign a * sign (a * b) = sign b := by
  have h : sign a⁻¹ = sign a := by simp [sign, Equiv.Perm.sign_inv]
  rw [← h, ← sign_mul, ← mul_assoc, inv_mul_cancel, one_mul]

private theorem relabel (n r : ℕ) (T : (Fin r → Fin n) → ℝ)
    (τ : Fin r → Equiv.Perm (Fin n)) :
    cayley n r (fun x => T (fun j => τ j (x j))) = (∏ j, sign (τ j)) * cayley n r T := by
  classical
  unfold cayley
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  let e := Equiv.piCongrRight (fun j => Equiv.mulLeft (τ j))
  apply Fintype.sum_equiv e
  intro σ
  change (∏ j, sign (σ j)) * (∏ i, T (fun j => τ j (σ j i))) =
    (∏ j, sign (τ j)) * ((∏ j, sign (τ j * σ j)) * ∏ i, T (fun j => (τ j * σ j) i))
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [sign_left_cancel, Equiv.Perm.mul_apply]

private theorem vanish_odd (n r : ℕ) (T : (Fin r → Fin n) → ℝ) (hn : 2 ≤ n) (hr : Odd r) :
    cayley n r T = 0 := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hh := congrArg Fin.val h
    contradiction
  let t := Equiv.swap a b
  have ht : sign t = -1 := by simp [sign, t, Equiv.Perm.sign_swap hab]
  let e := Equiv.piCongrRight (fun _ : Fin r => Equiv.mulRight t)
  let summand := fun σ : Fin r → Equiv.Perm (Fin n) =>
    (∏ j, sign (σ j)) * ∏ i, T (fun j => σ j i)
  have hs : ∑ σ, summand σ = ∑ σ, -summand σ := by
    apply Fintype.sum_equiv e
    intro σ
    have hp : (∏ i, T (fun j => σ j i)) = ∏ i, T (fun j => σ j (t i)) :=
      Fintype.prod_equiv t _ _ (fun _ => by simp [t])
    change (∏ j, sign (σ j)) * (∏ i, T (fun j => σ j i)) =
      -((∏ j, sign (σ j * t)) * ∏ i, T (fun j => σ j (t i)))
    rw [hp]
    simp_rw [sign_mul]
    rw [Finset.prod_mul_distrib]
    simp [ht, hr.neg_one_pow]
  rw [Finset.sum_neg_distrib] at hs
  have hzero : ∑ σ, summand σ = 0 := by linarith
  unfold cayley
  change (∑ σ, summand σ) / _ = 0
  rw [hzero, zero_div]

end OMA.X_mo_351785

open OMA.X_mo_351785 in
theorem OMA.solution : type_of% @OMA.S_mo_351785.main := by
  exact ⟨relabel, vanish_odd⟩
