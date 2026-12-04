import OMAStatements.S_mo_351785

open OMA.S_mo_351785

private lemma cayley_sign_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    sign (σ * τ) = sign σ * sign τ := by
  simp only [sign, map_mul, Units.val_mul, Int.cast_mul]

theorem OMA.solution : type_of% @OMA.S_mo_351785.main := by
  constructor
  · intro n r T τ
    simp only [cayley]
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    let e : (Fin r → Equiv.Perm (Fin n)) ≃ (Fin r → Equiv.Perm (Fin n)) :=
      Equiv.piCongrRight fun j => Equiv.mulLeft (τ j)
    refine Fintype.sum_equiv e _ _ fun σ => ?_
    have he : ∀ j, e σ j = τ j * σ j := fun _ => rfl
    have hprod : (∏ j : Fin r, sign (e σ j)) =
        (∏ j : Fin r, sign (τ j)) * (∏ j : Fin r, sign (σ j)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [he j, cayley_sign_mul]
    have hsign_sq : ∀ j : Fin r, sign (τ j) * sign (τ j) = 1 := by
      intro j
      simp only [sign]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (τ j)) with h | h <;> simp [h]
    have hprod_sq : (∏ j : Fin r, sign (τ j)) * (∏ j : Fin r, sign (τ j)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ => hsign_sq j
    have hterm : (∏ i : Fin n, T (fun j => τ j (σ j i))) =
        (∏ i : Fin n, T (fun j => (e σ j) i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
    rw [hterm, hprod]
    calc
      (∏ j : Fin r, sign (σ j)) * ∏ i : Fin n, T (fun j => (e σ j) i)
          = 1 * ((∏ j : Fin r, sign (σ j)) * ∏ i : Fin n, T (fun j => (e σ j) i)) := by ring
      _ = ((∏ j : Fin r, sign (τ j)) * (∏ j : Fin r, sign (τ j))) *
            ((∏ j : Fin r, sign (σ j)) * ∏ i : Fin n, T (fun j => (e σ j) i)) := by
            rw [hprod_sq]
      _ = (∏ j : Fin r, sign (τ j)) *
            ((∏ j : Fin r, sign (τ j)) * (∏ j : Fin r, sign (σ j)) *
              ∏ i : Fin n, T (fun j => (e σ j) i)) := by ring
  · intro n r T hn hodd
    have h0 : 0 < n := by omega
    have h1 : 1 < n := by omega
    let sw : Equiv.Perm (Fin n) := Equiv.swap ⟨0, h0⟩ ⟨1, h1⟩
    have hne : (⟨0, h0⟩ : Fin n) ≠ ⟨1, h1⟩ := by simp [Fin.ext_iff]
    have hsign_sw : sign sw = -1 := by
      simp [sign, sw, Equiv.Perm.sign_swap hne]
    let e : (Fin r → Equiv.Perm (Fin n)) ≃ (Fin r → Equiv.Perm (Fin n)) :=
      Equiv.piCongrRight fun _ => Equiv.mulRight sw
    have hneg : cayley n r T = -cayley n r T := by
      simp only [cayley, ← neg_div]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv e _ _ fun σ => ?_
      have hprod_sign : (∏ j : Fin r, sign (e σ j)) = -(∏ j : Fin r, sign (σ j)) := by
        calc
          (∏ j : Fin r, sign (e σ j))
              = ∏ j : Fin r, (sign (σ j) * sign sw) := by
                refine Finset.prod_congr rfl fun j _ => cayley_sign_mul (σ j) sw
          _ = (∏ j : Fin r, sign (σ j)) * (∏ _j : Fin r, (-1 : ℝ)) := by
                rw [Finset.prod_mul_distrib]
                congr 1
                exact Finset.prod_congr rfl fun _ _ => hsign_sw
          _ = (∏ j : Fin r, sign (σ j)) * (-1 : ℝ) ^ r := by
                simp
          _ = (∏ j : Fin r, sign (σ j)) * (-1 : ℝ) := by
                rw [hodd.neg_one_pow]
          _ = -(∏ j : Fin r, sign (σ j)) := by ring
      have hprod_T : (∏ i : Fin n, T (fun j => (e σ j) i)) =
          (∏ i : Fin n, T (fun j => σ j i)) := by
        refine Fintype.prod_equiv sw _ _ fun i => ?_
        rfl
      rw [hprod_sign, hprod_T]
      ring
    linarith
