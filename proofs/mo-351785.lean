import OMAStatements.S_mo_351785

open OMA.S_mo_351785

private theorem tensor_sign_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    sign (σ * τ) = sign σ * sign τ := by
  simp [sign, map_mul]

private theorem sign_sq {n : ℕ} (σ : Equiv.Perm (Fin n)) : sign σ ^ 2 = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [sign, h]

private theorem permute (n r : ℕ) (T : (Fin r → Fin n) → ℝ)
    (τ : Fin r → Equiv.Perm (Fin n)) :
    cayley n r (fun x => T (fun j => τ j (x j))) =
      (∏ j, sign (τ j)) * cayley n r T := by
  let F (σ : Fin r → Equiv.Perm (Fin n)) : ℝ :=
    (∏ j, sign (σ j)) * ∏ i : Fin n, T (fun j => σ j i)
  let e := Equiv.piCongrRight (fun j => Equiv.mulLeft (τ j))
  have he (σ : Fin r → Equiv.Perm (Fin n)) (j : Fin r) : e σ j = τ j * σ j := rfl
  let s : ℝ := ∏ j, sign (τ j)
  have hsq : s ^ 2 = 1 := by
    dsimp [s]
    rw [← Finset.prod_pow]
    simp [sign_sq]
  have hterm (σ : Fin r → Equiv.Perm (Fin n)) :
      (∏ j, sign (σ j)) * (∏ i : Fin n, T (fun j => τ j (σ j i))) = s * F (e σ) := by
    simp only [F, he, tensor_sign_mul, Finset.prod_mul_distrib, Equiv.Perm.mul_apply]
    change (∏ j, sign (σ j)) * _ = s * ((s * ∏ j, sign (σ j)) * _)
    rw [← mul_assoc, ← mul_assoc, ← sq, hsq, one_mul]
  simp only [cayley, hterm, ← Finset.mul_sum, Equiv.sum_comp e F, mul_div_assoc, F]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_351785.main := by
  refine ⟨permute, ?_⟩
  intro n r T hn hr
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; have hval := congrArg Fin.val h; simp [a, b] at hval
  let τ : Equiv.Perm (Fin n) := Equiv.swap a b
  have hτ : sign τ = -1 := by simp [τ, sign, Equiv.Perm.sign_swap hab]
  let F (σ : Fin r → Equiv.Perm (Fin n)) : ℝ :=
    (∏ j, sign (σ j)) * ∏ i : Fin n, T (fun j => σ j i)
  let e : (Fin r → Equiv.Perm (Fin n)) ≃ (Fin r → Equiv.Perm (Fin n)) :=
    Equiv.piCongrRight (fun _ => Equiv.mulRight τ)
  have he (σ : Fin r → Equiv.Perm (Fin n)) (j : Fin r) : e σ j = σ j * τ := rfl
  have hterm (σ : Fin r → Equiv.Perm (Fin n)) : F (e σ) = -F σ := by
    have hprod := Equiv.prod_comp τ (fun i => T (fun j => σ j i))
    simp only [F, he, tensor_sign_mul, Finset.prod_mul_distrib, Equiv.Perm.mul_apply]
    rw [hprod]
    simp [hτ, hr.neg_one_pow, mul_assoc]
  have hsum := Equiv.sum_comp e F
  simp only [hterm, Finset.sum_neg_distrib] at hsum
  have hz : ∑ σ, F σ = 0 := by linarith
  change (∑ σ, F σ) / (n.factorial : ℝ) = 0
  rw [hz, zero_div]
