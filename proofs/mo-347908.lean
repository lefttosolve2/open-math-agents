import OMAStatements.S_mo_347908

open Polynomial
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_347908.main := by
  intro K L _ _ _ _ _ _ _ n f α perm g _ _ _ _ hperm
  dsimp only
  set y : L := MvPolynomial.aeval α g
  set S : Finset L := Finset.univ.image fun σ : L ≃ₐ[K] L =>
    MvPolynomial.aeval (fun i => α (perm σ i)) g
  have hσy : ∀ σ : L ≃ₐ[K] L, MvPolynomial.aeval (fun i => α (perm σ i)) g = σ y := by
    intro σ
    dsimp [y]
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, hperm]
  have hS_eq : S = Finset.univ.image (fun σ : L ≃ₐ[K] L => σ y) := by
    dsimp [S]
    congr 1; funext σ; exact hσy σ
  set Q : Polynomial L := ∏ z ∈ S, (X - C z)
  set M : Polynomial L := (minpoly K y).map (algebraMap K L)
  have hint : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  have hM_monic : M.Monic := (minpoly.monic hint).map _
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun z _ => Polynomial.monic_X_sub_C z
  -- 1. Q ∣ M
  have hQM : Q ∣ M := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      exact Polynomial.pairwise_coprime_X_sub_C Function.injective_id hab
    · intro z hz
      rw [hS_eq, Finset.mem_image] at hz
      obtain ⟨σ, _, rfl⟩ := hz
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map]
      change aeval (σ y) (minpoly K y) = 0
      rw [Polynomial.aeval_algHom_apply]
      simp [minpoly.aeval K y]
  -- 2. Q is Galois-invariant
  have hQ_inv : ∀ τ : L ≃ₐ[K] L, Q.map τ.toRingHom = Q := by
    intro τ
    dsimp [Q]
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_bij (fun z _ => τ z) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz
      rw [hS_eq, Finset.mem_image] at hz ⊢
      obtain ⟨σ, _, rfl⟩ := hz
      exact ⟨τ * σ, Finset.mem_univ _, rfl⟩
    · intro z₁ _ z₂ _ heq
      exact τ.injective heq
    · intro w hw
      rw [hS_eq, Finset.mem_image] at hw
      obtain ⟨σ, _, rfl⟩ := hw
      refine ⟨(τ⁻¹ * σ) y, ?_, ?_⟩
      · rw [hS_eq, Finset.mem_image]
        exact ⟨τ⁻¹ * σ, Finset.mem_univ _, rfl⟩
      · simp
  -- 3. Q descends to K[X]
  have hcoeff_mem : ∀ k : ℕ, ∃ c : K, algebraMap K L c = Q.coeff k := by
    intro k
    have hfix : Q.coeff k ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
      intro ⟨τ, _⟩
      have h := congr_arg (fun p : Polynomial L => p.coeff k) (hQ_inv τ)
      simpa [Polynomial.coeff_map] using h
    rw [IsGalois.fixedField_top] at hfix
    exact IntermediateField.mem_bot.mp hfix
  choose c hc using hcoeff_mem
  let P : Polynomial K := ∑ k ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial k (c k)
  have hP_map : P.map (algebraMap K L) = Q := by
    ext k
    rw [Polynomial.coeff_map]
    dsimp [P]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    by_cases hk : k < Q.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp [hc k]
      · intro j _ hjk; simp [hjk]
      · intro hk'; exact (hk' (Finset.mem_range.mpr hk)).elim
    · rw [Finset.sum_eq_zero]
      · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      · intro j hj
        rw [Finset.mem_range] at hj
        simp [show j ≠ k by omega]
  -- 4. M ∣ Q
  have hyS : y ∈ S := by
    rw [hS_eq, Finset.mem_image]
    exact ⟨1, Finset.mem_univ _, rfl⟩
  have hPy : aeval y P = 0 := by
    have h1 : aeval y P = Q.eval y := by
      rw [← hP_map, Polynomial.eval_map]; rfl
    rw [h1]
    dsimp [Q]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hyS (by simp)
  have hMP : minpoly K y ∣ P := minpoly.dvd K y hPy
  have hMQ : M ∣ Q := by
    rw [← hP_map]
    exact Polynomial.map_dvd (algebraMap K L) hMP
  have hMeqQ : M = Q := Polynomial.eq_of_monic_of_associated hM_monic hQ_monic
    (associated_of_dvd_dvd hMQ hQM)
  refine ⟨hMeqQ, fun P' hP' => ?_⟩
  exact Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective (hP'.trans hMeqQ.symm)
