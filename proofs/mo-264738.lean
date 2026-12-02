import OMAStatements.S_mo_264738

namespace OMA.X_mo_264738

open Function Polynomial Polynomial.Gal Ideal

noncomputable def Φ : ℚ[X] := X ^ 5 - C (81 : ℚ) * X + C (33 : ℚ)

theorem degree_Phi : Φ.degree = ((5 : ℕ) : WithBot ℕ) := by
  unfold Φ; compute_degree!

theorem natDegree_Phi : Φ.natDegree = 5 :=
  natDegree_eq_of_degree_eq_some degree_Phi

theorem monic_Phi : Φ.Monic := by
  unfold Φ; monicity!

noncomputable def ΦZ : ℤ[X] := X ^ 5 - C (81 : ℤ) * X + C (33 : ℤ)

theorem map_PhiZ : ΦZ.map (Int.castRingHom ℚ) = Φ := by
  simp only [ΦZ, Φ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    map_X, map_C]
  norm_num

theorem degree_PhiZ : ΦZ.degree = ((5 : ℕ) : WithBot ℕ) := by
  unfold ΦZ; compute_degree!

theorem monic_PhiZ : ΦZ.Monic := by
  unfold ΦZ; monicity!

theorem irreducible_Phi : Irreducible Φ := by
  rw [← map_PhiZ, ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast monic_PhiZ.isPrimitive]
  apply irreducible_of_eisenstein_criterion (P := Ideal.span {(3 : ℤ)})
  · rw [span_singleton_prime (by norm_num), Int.prime_iff_natAbs_prime]; norm_num
  · rw [monic_PhiZ.leadingCoeff, mem_span_singleton]; norm_num
  · intro n hn
    rw [mem_span_singleton]
    rw [degree_PhiZ] at hn; norm_cast at hn
    interval_cases n <;> simp [ΦZ, coeff_X_pow, coeff_X] <;> norm_num
  · simp only [degree_PhiZ, ← WithBot.coe_zero]; decide
  · rw [span_singleton_pow, mem_span_singleton]
    simp [ΦZ, coeff_X_pow]
  · exact monic_PhiZ.isPrimitive

theorem real_roots_Phi_le : Fintype.card (Φ.rootSet ℝ) ≤ 3 := by
  rw [Φ, ← one_mul (X ^ 5), ← C_1]
  apply (card_rootSet_le_derivative _).trans
    (Nat.succ_le_succ ((card_rootSet_le_derivative _).trans (Nat.succ_le_succ _)))
  suffices (Polynomial.rootSet (C (20 : ℚ) * X ^ 3) ℝ).Subsingleton by
    norm_num [Fintype.card_le_one_iff_subsingleton, ← mul_assoc, map_ofNat] at *
    exact this
  rw [rootSet_C_mul_X_pow] <;>
  norm_num

theorem aeval_Phi (x : ℝ) : aeval x Φ = x ^ 5 - 81 * x + 33 := by
  simp [Φ]

theorem real_roots_Phi_ge : 2 ≤ Fintype.card (Φ.rootSet ℝ) := by
  have q_ne_zero : Φ ≠ 0 := monic_Phi.ne_zero
  have hc : ∀ s : Set ℝ, ContinuousOn (fun x : ℝ => aeval x Φ) s := fun s => Φ.continuousOn_aeval
  obtain ⟨x, ⟨hx0, hx1⟩, hx⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) (hc _)
    (show (0 : ℝ) ∈ Set.Icc (aeval (1 : ℝ) Φ) (aeval (0 : ℝ) Φ) by
      rw [aeval_Phi, aeval_Phi]; norm_num)
  obtain ⟨y, ⟨hy0, hy1⟩, hy⟩ := intermediate_value_Icc (show (1 : ℝ) ≤ 10 by norm_num) (hc _)
    (show (0 : ℝ) ∈ Set.Icc (aeval (1 : ℝ) Φ) (aeval (10 : ℝ) Φ) by
      rw [aeval_Phi, aeval_Phi]; norm_num)
  have hxy : x ≠ y := by
    intro h; subst h
    have : x = 1 := le_antisymm hx1 hy0
    subst this; simp only at hx; rw [aeval_Phi] at hx; norm_num at hx
  have key : ↑({x, y} : Finset ℝ) ⊆ Φ.rootSet ℝ := by
    simp [Set.insert_subset, mem_rootSet_of_ne q_ne_zero, hx, hy]
  convert Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ key)
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_singleton,
    Finset.card_insert_of_notMem (mt Finset.mem_singleton.mp hxy)]

theorem complex_roots_Phi : Fintype.card (Φ.rootSet ℂ) = 5 :=
  (card_rootSet_eq_natDegree irreducible_Phi.separable (IsAlgClosed.splits _)).trans natDegree_Phi

theorem not_solvable (z : ℂ) (hz : aeval z Φ = 0) : z ∉ solvableByRad ℚ ℂ := by
  have : Fact ((Φ.map (algebraMap ℚ ℂ)).Splits) := splits_ℚ_ℂ
  have hbij : Bijective (galActionHom Φ ℂ) := by
    apply galActionHom_bijective_of_prime_degree' irreducible_Phi
    · rw [natDegree_Phi]; decide
    · rw [complex_roots_Phi]
      exact Nat.succ_le_succ (real_roots_Phi_le.trans (Nat.le_succ 3))
    · rw [complex_roots_Phi]
      have := real_roots_Phi_ge
      omega
  apply mt (isSolvable_gal_of_irreducible · irreducible_Phi hz)
  intro h
  refine Equiv.Perm.not_isSolvable _ (le_of_eq ?_)
    (Group.isSolvable_of_surjective hbij.2)
  rw_mod_cast [Cardinal.mk_fintype, complex_roots_Phi]

end OMA.X_mo_264738

namespace OMA.X_mo_264738

theorem elim (x0 x1 x2 : ℝ) (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : x2 ≠ 0)
    (e0 : 2 * x0 + 44 * x1 + 113 * x2 + -7 + 113 / x0 = 0)
    (e1 : x0 + -1 + 1 / x1 = 0)
    (e2 : 2 * x0 + 3 * x1 + 1 + 1 / x2 = 0) :
    (x0 - 1) ^ 5 - 81 * (x0 - 1) + 33 = 0 := by
  have r0 : x0 * (2 * x0 + 44 * x1 + 113 * x2 - 7) + 113 = 0 := by
    have h := congrArg (fun t => t * x0) e0
    simp only [zero_mul] at h
    rw [← h]; field_simp; ring
  have r1 : (x0 - 1) * x1 + 1 = 0 := by
    have h := congrArg (fun t => t * x1) e1
    simp only [zero_mul] at h
    rw [← h]; field_simp; ring
  have r2 : x2 * (2 * x0 + 3 * x1 + 1) + 1 = 0 := by
    have h := congrArg (fun t => t * x2) e2
    simp only [zero_mul] at h
    rw [← h]; field_simp
  set u := x0 - 1 with hu
  set N := 2 * x0 ^ 2 - x0 - 4 with hN
  linear_combination (1 / 4 : ℝ) * ((u * N) * r0 - 44 * x0 * N * r1 - 113 * x0 * u * (u * r2 - 3 * x2 * r1))
theorem eq0_aux (y : ℝ) (hyne : y ≠ 0) (hy1' : y + 1 ≠ 0) (hN : 2 * y ^ 2 + 3 * y - 3 ≠ 0) (hy : y ^ 5 - 81 * y + 33 = 0) :
    2 * (y + 1) + 44 * (-1 / y) + 113 * (-y / (2 * y ^ 2 + 3 * y - 3)) + -7 + 113 / (y + 1) = 0 := by
  obtain ⟨N, hNdef⟩ : ∃ N, N = 2 * y ^ 2 + 3 * y - 3 := ⟨_, rfl⟩
  rw [← hNdef] at hN ⊢
  have key : 2 * (y + 1) + 44 * (-1 / y) + 113 * (-y / N) + -7 + 113 / (y + 1)
      = ((2 * (y + 1) - 7) * y * N * (y + 1) - 44 * N * (y + 1) - 113 * y ^ 2 * (y + 1) + 113 * y * N) /
        (y * N * (y + 1)) := by
    field_simp
    ring
  rw [key]
  have : (2 * (y + 1) - 7) * y * N * (y + 1) - 44 * N * (y + 1) - 113 * y ^ 2 * (y + 1) + 113 * y * N
      = 4 * (y ^ 5 - 81 * y + 33) := by rw [hNdef]; ring
  rw [this, hy]; simp

end OMA.X_mo_264738

open OMA.X_mo_264738 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264738.main) := by
  intro h
  set A : Matrix (Fin 3) (Fin 3) ℚ := !![2, 44, 113; 1, 0, 0; 2, 3, 0] with hA
  set b : Fin 3 → ℚ := ![-7, -1, 1] with hb
  set c : Fin 3 → ℚ := ![113, 1, 1] with hc
  have hAnn : ∀ i j, 0 ≤ A i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [hA]
  have hcpos : ∀ i, 0 < c i := by
    intro i; fin_cases i <;> simp [hc]
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_fin_three]; simp [hA]
  -- a real root of the quintic in (0, 1)
  have hcont : ContinuousOn (fun y : ℝ => y ^ 5 - 81 * y + 33) (Set.Icc 0 1) := by fun_prop
  obtain ⟨y, ⟨hy0, hy1⟩, hy⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hcont
    (show (0 : ℝ) ∈ Set.Icc ((fun y : ℝ => y ^ 5 - 81 * y + 33) 1)
      ((fun y : ℝ => y ^ 5 - 81 * y + 33) 0) by simp only [Set.mem_Icc]; norm_num)
  simp only at hy
  have hypos : 0 < y := by
    rcases eq_or_lt_of_le hy0 with h0 | h0
    · subst h0; norm_num at hy
    · exact h0
  have hN : 2 * y ^ 2 + 3 * y - 3 ≠ 0 := by
    intro h2
    have : y ^ 5 - 81 * y + 33 = (y ^ 3 / 2 - 3 * y ^ 2 / 4 + 15 * y / 8 - 63 / 16) *
        (2 * y ^ 2 + 3 * y - 3) + (-(1017 : ℝ) / 16 * y + 339 / 16) := by ring
    rw [hy, h2, mul_zero, zero_add] at this
    have hyv : y = 1 / 3 := by linarith
    rw [hyv] at h2; norm_num at h2
  have hy1' : y + 1 ≠ 0 := by linarith
  set x : Fin 3 → ℝ := ![y + 1, -1 / y, -y / (2 * y ^ 2 + 3 * y - 3)] with hx
  have hx0 : ∀ i, x i ≠ 0 := by
    intro i; fin_cases i
    · simp [hx]; linarith
    · simp [hx]; exact hypos.ne'
    · simp [hx]; exact ⟨hypos.ne', hN⟩
  have hsol : ∀ i, ∑ j, (A i j : ℝ) * x j + (b i : ℝ) + (c i : ℝ) / x i = 0 := by
    intro i
    have hyne := hypos.ne'
    have hN' : -3 + y * 3 + y ^ 2 * 2 ≠ 0 := by
      intro h'; apply hN; linear_combination h'
    fin_cases i
    · simp [hA, hb, hc, hx, Fin.sum_univ_three]
      exact eq0_aux y hyne hy1' hN hy
    · simp [hA, hb, hc, hx, Fin.sum_univ_three]
      field_simp
      ring
    · simp [hA, hb, hc, hx, Fin.sum_univ_three]
      field_simp
      ring
  obtain ⟨x', hx'0, hx'sol, hrad⟩ := h 3 A b c hAnn hcpos hdet ⟨x, hx0, hsol⟩
  have e0 : 2 * x' 0 + 44 * x' 1 + 113 * x' 2 + -7 + 113 / x' 0 = 0 := by
    have := hx'sol 0; simp [hA, hb, hc, Fin.sum_univ_three] at this; linarith
  have e1 : x' 0 + -1 + 1 / x' 1 = 0 := by
    have := hx'sol 1; simp [hA, hb, hc, Fin.sum_univ_three] at this; rw [one_div]; linarith
  have e2 : 2 * x' 0 + 3 * x' 1 + 1 + 1 / x' 2 = 0 := by
    have := hx'sol 2; simp [hA, hb, hc, Fin.sum_univ_three] at this; rw [one_div]; linarith
  have hroot := elim (x' 0) (x' 1) (x' 2) (hx'0 0) (hx'0 1) (hx'0 2) e0 e1 e2
  have hz : ((x' 0 : ℝ) : ℂ) - 1 ∈ solvableByRad ℚ ℂ :=
    sub_mem (hrad 0) (one_mem _)
  apply not_solvable (((x' 0 : ℝ) : ℂ) - 1) _ hz
  have : aeval (((x' 0 : ℝ) : ℂ) - 1) Φ = (((x' 0 - 1) ^ 5 - 81 * (x' 0 - 1) + 33 : ℝ) : ℂ) := by
    simp [Φ]
  rw [this, hroot]; simp
