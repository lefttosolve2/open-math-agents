import OMAStatements.S_mo_489033

open Polynomial OMA.S_mo_489033

private lemma derivative_formula (m j : ℕ) :
    derivative^[j] (seed m) = j.factorial • (∑ k ∈ Finset.range (j + 1),
      (m.choose (j - k) * m.choose k) •
        ((X - C (1 : ℝ)) ^ (m - (j - k)) * (X - C (-1)) ^ (m - k))) := by
  rw [seed, iterate_derivative_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcoef : j.choose k * m.descFactorial (j - k) * m.descFactorial k =
      j.factorial * (m.choose (j - k) * m.choose k) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    calc
      _ = (j.choose k * k.factorial * (j - k).factorial) *
            (m.choose (j - k) * m.choose k) := by ac_rfl
      _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial hkj]
  rw [iterate_derivative_X_sub_pow, iterate_derivative_X_sub_pow]
  simp only [nsmul_eq_mul, Nat.cast_mul]
  calc
    _ = ((j.choose k : ℝ[X]) * (m.descFactorial (j - k) : ℝ[X]) * (m.descFactorial k : ℝ[X])) *
          ((X - C (1 : ℝ)) ^ (m - (j - k)) * (X - C (-1)) ^ (m - k)) := by ac_rfl
    _ = _ := by
      have hcast := congrArg (fun n : ℕ => (n : ℝ[X])) hcoef
      push_cast at hcast
      rw [hcast, mul_assoc]

private lemma separate_factors {R : Type*} [CommSemiring R] (u v : ℕ)
    (l₁ l₂ r₁ r₂ : R) :
    (u * v) • ((l₁ * l₂) * (r₁ * r₂)) = (l₁ * r₁) * ((v * u) • (l₂ * r₂)) := by
  simp only [nsmul_eq_mul, Nat.cast_mul]
  ring

private lemma lower_order (n a : ℕ) :
    derivative^[n] (seed (n + a)) =
      n.factorial • (((X - C (1 : ℝ)) * (X - C (-1))) ^ a * jacobiScaled n a) := by
  refine (derivative_formula (n + a) n).trans (congrArg (fun p : ℝ[X] => n.factorial • p) ?_)
  unfold jacobiScaled
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have he₁ : n + a - (n - k) = a + k := by omega
  have he₂ : n + a - k = a + (n - k) := by omega
  rw [he₁, he₂, pow_add, pow_add, mul_pow]
  exact separate_factors ((n + a).choose (n - k)) ((n + a).choose k) _ _ _ _

private lemma higher_order (n a : ℕ) :
    derivative^[n + 2 * a] (seed (n + a)) =
      (n + 2 * a).factorial • jacobiScaled n a := by
  rw [derivative_formula, jacobiScaled]
  congr 1
  let F (k : ℕ) : ℝ[X] := ((n + a).choose (n + 2 * a - k) * (n + a).choose k) •
    ((X - C (1 : ℝ)) ^ (n + a - (n + 2 * a - k)) * (X - C (-1)) ^ (n + a - k))
  have hsub : Finset.Icc a (n + a) ⊆ Finset.range (n + 2 * a + 1) := by
    intro k hk
    have h := (Finset.mem_Icc.mp hk).2
    apply Finset.mem_range.mpr
    omega
  have hz : ∀ k ∈ Finset.range (n + 2 * a + 1), k ∉ Finset.Icc a (n + a) → F k = 0 := by
    intro k _ hk
    by_cases h : k < a
    · have he : n + a < n + 2 * a - k := by omega
      simp [F, Nat.choose_eq_zero_of_lt he]
    · have he : n + a < k := by
        by_contra! hle
        exact hk (Finset.mem_Icc.mpr ⟨by omega, hle⟩)
      simp [F, Nat.choose_eq_zero_of_lt he]
  change (∑ k ∈ Finset.range (n + 2 * a + 1), F k) = _
  rw [← Finset.sum_subset hsub hz, ← Finset.Ico_succ_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]
  change (∑ k ∈ Finset.range (n + a + 1 - a), F (a + k)) = _
  rw [show n + a + 1 - a = n + 1 by omega]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have he₁ : n + 2 * a - (a + k) = n + a - k := by omega
  have he₂ : n + a - (n + a - k) = k := by omega
  have he₃ : n + a - (a + k) = n - k := by omega
  have hc₁ := Nat.choose_symm (n := n + a) (k := k) (by omega)
  have hc₂ : (n + a).choose (a + k) = (n + a).choose (n - k) := by
    simpa only [he₃] using (Nat.choose_symm (n := n + a) (k := a + k) (by omega)).symm
  dsimp only [F]
  rw [he₁, he₂, he₃, hc₁, hc₂]

theorem OMA.solution : type_of% @OMA.S_mo_489033.main := by
  refine ⟨lower_order, fun n a => ⟨higher_order n a, ?_⟩⟩
  intro x
  rw [higher_order]
  simp only [Polynomial.IsRoot, nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast]
  rw [mul_eq_zero, or_iff_right (by exact_mod_cast Nat.factorial_ne_zero (n + 2 * a))]
