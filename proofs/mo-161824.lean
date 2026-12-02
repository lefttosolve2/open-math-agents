import OMAStatements.S_mo_161824

theorem OMA.solution : type_of% @OMA.S_mo_161824.main := by
  intro n A hA hn
  have hsq : ∀ i j : Fin n, A i j * A i j = 1 := by
    intro i j
    have hmem : star (A i j) * A i j = 1 := (hA.1 i j).1
    simpa using hmem
  have hpm : ∀ i j : Fin n, A i j = 1 ∨ A i j = -1 := by
    intro i j
    have h := hsq i j
    have h0 : (A i j - 1) * (A i j + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have horth : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ∑ j : Fin n, A i₁ j * A i₂ j = 0 := by
    intro i₁ i₂ hne
    have hmul : A * A.conjTranspose = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
      simpa using hA.2
    have hentry := congrFun (congrFun hmul i₁) i₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
      Matrix.one_apply, if_neg hne, smul_zero] at hentry
    exact hentry
  let r0 : Fin n := ⟨0, by omega⟩
  let r1 : Fin n := ⟨1, by omega⟩
  let r2 : Fin n := ⟨2, by omega⟩
  have h01 : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; simp [r0, r1] at this
  have h02 : r0 ≠ r2 := by intro h; have := congrArg Fin.val h; simp [r0, r2] at this
  have h12 : r1 ≠ r2 := by intro h; have := congrArg Fin.val h; simp [r1, r2] at this
  -- Sum (1 + A r0 j * A r1 j) * (1 + A r0 j * A r2 j) over all j : Fin n
  have hsum_eq : ∑ j : Fin n, (1 + A r0 j * A r1 j) * (1 + A r0 j * A r2 j) = (n : ℤ) := by
    have hexp : ∀ j : Fin n,
        (1 + A r0 j * A r1 j) * (1 + A r0 j * A r2 j) =
        1 + A r0 j * A r1 j + A r0 j * A r2 j + A r1 j * A r2 j := by
      intro j
      have h0sq := hsq r0 j
      linear_combination A r1 j * A r2 j * h0sq
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [horth r0 r1 h01, horth r0 r2 h02, horth r1 r2 h12]
    simp
  have hdvd : (4 : ℤ) ∣ ∑ j : Fin n, (1 + A r0 j * A r1 j) * (1 + A r0 j * A r2 j) := by
    refine Finset.dvd_sum fun j _ => ?_
    rcases hpm r0 j with h0 | h0 <;> rcases hpm r1 j with h1 | h1 <;> rcases hpm r2 j with h2 | h2 <;>
      simp [h0, h1, h2]
  rw [hsum_eq] at hdvd
  exact_mod_cast hdvd
