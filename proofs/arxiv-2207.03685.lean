import OMAStatements.S_arxiv_2207_03685

open OMA.S_arxiv_2207_03685 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03685.main := by
  intro r hr μ hsum hint
  have hr0 : 0 < r := by omega
  haveI : NeZero r := ⟨by omega⟩
  let i0 : Fin r := ⟨0, hr0⟩
  choose a ha using fun i => hint i i0
  -- c = r * μ i0
  set c : ℤ := -∑ i, a i with hc
  have hcq : (c : ℚ) = r * μ i0 := by
    have h1 : ∑ i, μ i = ∑ i, (μ i0 + (a i : ℚ)) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← ha i]; ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    rw [hc]; push_cast
    linarith
  set k : ℕ := (c % (r : ℤ)).toNat with hk
  have hkr : k < r := by
    have h1 : c % (r : ℤ) < r := Int.emod_lt_of_pos c (by exact_mod_cast hr0)
    have h2 : 0 ≤ c % (r : ℤ) := Int.emod_nonneg c (by exact_mod_cast hr0.ne')
    omega
  have hkc : (k : ℤ) = c % (r : ℤ) := by
    have h2 : 0 ≤ c % (r : ℤ) := Int.emod_nonneg c (by exact_mod_cast hr0.ne')
    omega
  let σ : Equiv.Perm (Fin r) := Equiv.addRight (⟨k, hkr⟩ : Fin r)
  have hσ : ∀ i : Fin r, ((σ i : Fin r) : ℕ) = (i.val + k) % r := by
    intro i
    simp [σ, Fin.val_add]
  let v : Fin r → ℤ := fun i => c / r + a i + (((i.val + k) / r : ℕ) : ℤ)
  have hv : ∀ i : Fin r, (r : ℤ) * v i = c + r * a i + i.val - ((σ i : Fin r) : ℕ) := by
    intro i
    rw [hσ]
    have e1 := Int.emod_add_mul_ediv c r
    have e2 := Nat.mod_add_div (i.val + k) r
    simp only [v]
    have e2' : (((i.val + k) % r : ℕ) : ℤ) + (r : ℤ) * (((i.val + k) / r : ℕ) : ℤ) =
        (i.val : ℤ) + (k : ℤ) := by exact_mod_cast e2
    linear_combination e1 + e2' + hkc
  refine ⟨σ.symm, v, ?_, fun i => ?_⟩
  · have hsumv : (r : ℤ) * ∑ i, v i = 0 := by
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => hv i)]
      have hperm : ∑ i : Fin r, (((σ i : Fin r) : ℕ) : ℤ) = ∑ i : Fin r, ((i : ℕ) : ℤ) :=
        Equiv.sum_comp σ (fun j : Fin r => ((j : ℕ) : ℤ))
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hperm, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, nsmul_eq_mul]
      rw [hc]
      ring
    rcases mul_eq_zero.1 hsumv with h | h
    · exact absurd h (by exact_mod_cast hr0.ne')
    · exact h
  · simp only [Equiv.symm_symm]
    have hvq : ((r : ℤ) * v i : ℤ) = c + r * a i + i.val - ((σ i : Fin r) : ℕ) := hv i
    have hvq' : ((r : ℚ) * (v i : ℚ)) = (c : ℚ) + r * (a i : ℚ) + (i.val : ℚ) -
        (((σ i : Fin r) : ℕ) : ℚ) := by exact_mod_cast hvq
    rw [hvq']
    unfold weylVector
    rw [hcq, ← ha i]
    ring
