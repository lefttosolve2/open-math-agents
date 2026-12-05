import OMAStatements.S_mo_441049

namespace OMA.P_mo_441049

open OMA.S_mo_441049
open MeasureTheory Matrix MvPolynomial

theorem sep_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Set E) (hS : S ⊆ Metric.closedBall 0 1)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 ≤ ‖x - y‖) : S.Finite := by
  obtain ⟨t, ht, hcov⟩ :=
    Metric.totallyBounded_iff.1 (isCompact_closedBall (0 : E) 1).totallyBounded 1 one_pos
  have hex : ∀ x ∈ S, ∃ y ∈ t, x ∈ Metric.ball y 1 := by
    intro x hx
    have hx' := hcov (hS hx)
    simp only [Set.mem_iUnion] at hx'
    obtain ⟨y, hy, hxy⟩ := hx'
    exact ⟨y, hy, hxy⟩
  choose! f hft hfb using hex
  refine Set.Finite.of_finite_image (f := f) (ht.subset ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hft x hx
  · intro x hx y hy hxy
    by_contra hne
    have h1 := hfb x hx
    have h2 := hfb y hy
    rw [hxy] at h1
    rw [Metric.mem_ball] at h1 h2
    have h3 : dist x y < 2 := by
      calc dist x y ≤ dist x (f y) + dist (f y) y := dist_triangle _ _ _
        _ < 1 + 1 := by rw [dist_comm (f y) y]; exact add_lt_add h1 h2
        _ = 2 := by norm_num
    rw [dist_eq_norm] at h3
    exact absurd (hsep x hx y hy hne) (not_le.2 h3)

theorem no_inj {G : Type} [Group G] [Infinite G] (h2 : ∀ g : G, g * g = 1) (n : ℕ)
    (ρ : G →* (Euclid n ≃ᵢ Euclid n)) (hρ : Function.Injective ρ) : False := by
  let ℓ : G → (Euclid n →L[ℝ] Euclid n) := fun g =>
    (ρ g).toRealLinearIsometryEquiv.toLinearIsometry.toContinuousLinearMap
  have hℓ : ∀ g x, ℓ g x = ρ g x - ρ g 0 := by
    intro g x
    simp [ℓ]
  have hmul : ∀ g h x, ρ (g * h) x = ρ g (ρ h x) := by
    intro g h x
    rw [map_mul]
    rfl
  have hone : ∀ x, ρ 1 x = x := by
    intro x
    rw [map_one]
    rfl
  have hcomp : ∀ g h x, ℓ (g * h) x = ℓ g (ℓ h x) := by
    intro g h x
    rw [hℓ (g * h), hmul, hmul, hℓ h, map_sub, hℓ g (ρ h x), hℓ g (ρ h 0)]
    abel
  have hinv : ∀ g x, ℓ g (ℓ g x) = x := by
    intro g x
    rw [← hcomp, h2, hℓ, hone, hone, sub_zero]
  have hkey : ∀ k, (∀ x, ℓ k x = x) → k = 1 := by
    intro k hk
    have hb : ρ k (ρ k 0) = 0 := by rw [← hmul, h2, hone]
    have h3 : ρ k (ρ k 0) - ρ k 0 = ρ k 0 := by rw [← hℓ]; exact hk _
    rw [hb, zero_sub] at h3
    have h4 : (2 : ℝ) • ρ k 0 = 0 := by
      rw [two_smul]
      calc ρ k 0 + ρ k 0 = -(ρ k 0) + ρ k 0 := by rw [h3]
        _ = 0 := neg_add_cancel _
    have h5 : ρ k 0 = 0 := (smul_eq_zero.1 h4).resolve_left two_ne_zero
    apply hρ
    rw [map_one]
    ext x
    have h6 := hk x
    rw [hℓ, h5, sub_zero] at h6
    rw [h6]
    rfl
  have hinj : Function.Injective ℓ := by
    intro g h hgh
    have h6 : ∀ x, ℓ (g * h) x = x := by
      intro x
      rw [hcomp, hgh, hinv]
    have h7 := hkey _ h6
    calc g = g * h * h := by rw [mul_assoc, h2, mul_one]
      _ = h := by rw [h7, one_mul]
  have hsep : ∀ g h, g ≠ h → 2 ≤ ‖ℓ g - ℓ h‖ := by
    intro g h hne
    have hk : g * h ≠ 1 := by
      intro H
      apply hne
      calc g = g * h * h := by rw [mul_assoc, h2, mul_one]
        _ = h := by rw [H, one_mul]
    have hnot : ¬ ∀ x, ℓ (g * h) x = x := fun H => hk (hkey _ H)
    obtain ⟨v, hv⟩ := not_forall.1 hnot
    have hu0 : v - ℓ (g * h) v ≠ 0 := sub_ne_zero.2 (Ne.symm hv)
    have hCu : ℓ (g * h) (v - ℓ (g * h) v) = -(v - ℓ (g * h) v) := by
      rw [map_sub, hinv]
      abel
    have hw : (ℓ g - ℓ h) (ℓ h (v - ℓ (g * h) v)) = -((2 : ℝ) • (v - ℓ (g * h) v)) := by
      rw [_root_.sub_apply, ← hcomp, hinv, hCu, two_smul]
      abel
    have hn : ‖ℓ h (v - ℓ (g * h) v)‖ = ‖v - ℓ (g * h) v‖ :=
      (ρ h).toRealLinearIsometryEquiv.norm_map _
    have hle := (ℓ g - ℓ h).le_opNorm (ℓ h (v - ℓ (g * h) v))
    rw [hw, hn, norm_neg, norm_smul] at hle
    have hpos : 0 < ‖v - ℓ (g * h) v‖ := norm_pos_iff.2 hu0
    have h2n : ‖(2 : ℝ)‖ = 2 := by norm_num
    rw [h2n] at hle
    exact le_of_mul_le_mul_right hle hpos
  have hball : ∀ g, ℓ g ∈ Metric.closedBall (0 : Euclid n →L[ℝ] Euclid n) 1 := by
    intro g
    rw [mem_closedBall_zero_iff]
    exact LinearIsometry.norm_toContinuousLinearMap_le _
  have hfin : (Set.range ℓ).Finite := by
    apply sep_finite
    · rintro _ ⟨g, rfl⟩
      exact hball g
    · rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩ hne
      exact hsep g h (fun H => hne (by rw [H]))
  have hG : Finite G := by
    have := hfin.to_subtype
    exact Finite.of_injective (Set.rangeFactorization ℓ)
      (fun a b hab => hinj (congrArg Subtype.val hab))
  exact not_finite G

theorem part1 : ¬ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G], admitsAction G := by
  intro h
  obtain ⟨n, ρ, hρ, -⟩ := h (ℕ → Multiplicative (ZMod 2))
  refine no_inj (G := ℕ → Multiplicative (ZMod 2)) ?_ n ρ hρ
  intro g
  funext i
  exact CharTwo.add_self_eq_zero (Multiplicative.toAdd (g i))

theorem part2 (n : ℕ) : fullAverageZero n := by
  unfold fullAverageZero
  intro O μ hμ _ x
  let _inst : MeasurableSpace O := borel O
  have hB : BorelSpace O := ⟨rfl⟩
  have hc : (-1 : Mat n) ∈ O := by
    simp [O, Matrix.mem_orthogonalGroup_iff]
  let c : O := ⟨-1, hc⟩
  have key : ∀ g : O, x ⬝ᵥ (((c * g : O) : Mat n) *ᵥ x) = -(x ⬝ᵥ ((g : Mat n) *ᵥ x)) := by
    intro g
    simp [c, Matrix.neg_mulVec, dotProduct_neg]
  have h1 := integral_mul_left_eq_self (μ := μ) (fun g : O => x ⬝ᵥ ((g : Mat n) *ᵥ x)) c
  simp only [key, integral_neg] at h1
  linarith

theorem quad_add {n : ℕ} (A B : Mat n) : quad (A + B) = quad A + quad B := by
  simp only [quad, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem quad_sub {n : ℕ} (A B : Mat n) : quad (A - B) = quad A - quad B := by
  simp only [quad, Matrix.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem quad_smul {n : ℕ} (c : ℝ) (A : Mat n) : quad (c • A) = C c * quad A := by
  simp only [quad, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

theorem quad_single {n : ℕ} (i j : Fin n) : quad (Matrix.single i j (1 : ℝ)) = X i * X j := by
  unfold quad
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hb), map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j) h
  · intro a _ ha
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [Matrix.single_apply_of_row_ne (Ne.symm ha), map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem one_mem_I (n : ℕ) : quad (1 : Mat n) ∈ finiteIdeal n := by
  have hmem : C ((({1} : Finset (Mat n)).card : ℝ))⁻¹ * ∑ B ∈ ({1} : Finset (Mat n)), quad B
      ∈ finiteIdeal n := by
    apply Ideal.subset_span
    refine ⟨{1}, Finset.mem_singleton_self _, ?_, ?_, rfl⟩
    · intro B hB
      rw [Finset.mem_singleton.1 hB]
      simp
    · intro B hB B' hB'
      rw [Finset.mem_singleton.1 hB, Finset.mem_singleton.1 hB', one_mul]
      exact Finset.mem_singleton_self _
  simpa using hmem

theorem pair_mem {n : ℕ} (A : Mat n) (hA : A ≠ 1) (h1 : A * Aᵀ = 1) (h2 : A * A = 1) :
    quad A ∈ finiteIdeal n := by
  classical
  have hne : (1 : Mat n) ≠ A := Ne.symm hA
  have hmem : C ((({1, A} : Finset (Mat n)).card : ℝ))⁻¹ * ∑ B ∈ ({1, A} : Finset (Mat n)), quad B
      ∈ finiteIdeal n := by
    apply Ideal.subset_span
    refine ⟨{1, A}, Finset.mem_insert_self _ _, ?_, ?_, rfl⟩
    · intro B hB
      rcases Finset.mem_insert.1 hB with hB | hB
      · rw [hB]
        simp
      · rw [Finset.mem_singleton.1 hB]
        exact h1
    · intro B hB B' hB'
      rcases Finset.mem_insert.1 hB with hB | hB <;> rcases Finset.mem_insert.1 hB' with hB' | hB'
      · rw [hB, hB', one_mul]
        exact Finset.mem_insert_self _ _
      · rw [hB, Finset.mem_singleton.1 hB', one_mul]
        exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton_self _))
      · rw [Finset.mem_singleton.1 hB, hB', mul_one]
        exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton_self _))
      · rw [Finset.mem_singleton.1 hB, Finset.mem_singleton.1 hB', h2]
        exact Finset.mem_insert_self _ _
  rw [Finset.card_pair hne, Finset.sum_pair hne] at hmem
  have h3 := Ideal.mul_mem_left _ (C (2 : ℝ)) hmem
  have h4 : C (2 : ℝ) * (C ((2 : ℕ) : ℝ)⁻¹ * (quad 1 + quad A)) = quad (1 : Mat n) + quad A := by
    rw [← mul_assoc, ← map_mul]
    norm_num
  rw [h4] at h3
  have h5 := Ideal.sub_mem _ h3 (one_mem_I n)
  simpa using h5

noncomputable def D {n : ℕ} (k : Fin n) : Mat n :=
  Matrix.diagonal (fun l => if l = k then (-1 : ℝ) else 1)

theorem D_mem {n : ℕ} (k : Fin n) : quad (D k) ∈ finiteIdeal n := by
  apply pair_mem
  · intro h
    have h' := congrFun (congrFun h k) k
    simp [D] at h'
    norm_num at h'
  · rw [D, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext l
    split_ifs <;> norm_num
  · rw [D, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext l
    split_ifs <;> norm_num

theorem single_diag {n : ℕ} (k : Fin n) :
    Matrix.single k k (1 : ℝ) = (2 : ℝ)⁻¹ • ((1 : Mat n) - D k) := by
  ext a b
  simp only [D, Matrix.single_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    by_cases hak : a = k
    · subst hak
      norm_num
    · simp [hak, Ne.symm hak]
  · simp only [hab, if_false, mul_zero, sub_zero, ite_eq_right_iff, one_ne_zero, imp_false,
      not_and]
    rintro rfl rfl
    exact hab rfl

theorem sq_mem {n : ℕ} (k : Fin n) : X k * X k ∈ finiteIdeal n := by
  rw [← quad_single, single_diag, quad_smul, quad_sub]
  exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (one_mem_I n) (D_mem k))

theorem P_mem {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    quad ((Equiv.swap i j).permMatrix ℝ) ∈ finiteIdeal n := by
  apply pair_mem
  · intro h
    have h' := congrFun (congrFun h i) j
    simp [PEquiv.toMatrix_apply, hij] at h'
  · rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, Equiv.swap_inv, Equiv.swap_mul_self,
      Matrix.permMatrix_one]
  · rw [← Matrix.permMatrix_mul, Equiv.swap_mul_self, Matrix.permMatrix_one]

theorem cross_eq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Matrix.single i j (1 : ℝ) + Matrix.single j i 1 =
      (Equiv.swap i j).permMatrix ℝ - 1 + Matrix.single i i 1 + Matrix.single j j 1 := by
  ext a b
  have hji : j ≠ i := Ne.symm hij
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.one_apply,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  by_cases hai : a = i
  · rw [hai, Equiv.swap_apply_left]
    simp [hji]
  · by_cases haj : a = j
    · rw [haj, Equiv.swap_apply_right]
      simp [hij]
    · rw [Equiv.swap_apply_of_ne_of_ne hai haj]
      simp [Ne.symm hai, Ne.symm haj]

theorem part3 (n : ℕ) : finiteIdeal n = Ideal.span {p | ∃ i j : Fin n, p = X i * X j} := by
  apply le_antisymm
  · unfold finiteIdeal
    rw [Ideal.span_le]
    rintro p ⟨s, -, -, -, rfl⟩
    apply Ideal.mul_mem_left
    apply Ideal.sum_mem
    intro A _
    apply Ideal.sum_mem
    intro i _
    apply Ideal.sum_mem
    intro j _
    apply Ideal.mul_mem_left
    exact Ideal.subset_span ⟨i, j, rfl⟩
  · rw [Ideal.span_le]
    rintro p ⟨i, j, rfl⟩
    by_cases hij : i = j
    · subst hij
      exact sq_mem i
    · have hsum : quad (Matrix.single i j (1 : ℝ) + Matrix.single j i 1) ∈ finiteIdeal n := by
        rw [cross_eq hij, quad_add, quad_add, quad_sub, quad_single, quad_single]
        exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.sub_mem _ (P_mem hij) (one_mem_I n))
          (sq_mem i)) (sq_mem j)
      rw [quad_add, quad_single, quad_single, mul_comm (X j) (X i), ← two_mul] at hsum
      have h3 := Ideal.mul_mem_left _ (C (2 : ℝ)⁻¹) hsum
      have h4 : C (2 : ℝ)⁻¹ * (2 * (X i * X j)) = (X i * X j : Poly n) := by
        rw [← mul_assoc]
        have h5 : (C (2 : ℝ)⁻¹ : Poly n) * 2 = 1 := by
          rw [show (2 : Poly n) = C 2 from (map_ofNat C 2).symm, ← map_mul]
          norm_num
        rw [h5, one_mul]
      rw [h4] at h3
      exact h3

theorem main_proof :
    (¬ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G], admitsAction G) ∧
    (∀ n, fullAverageZero n) ∧
    ∀ n, finiteIdeal n = Ideal.span {p | ∃ i j : Fin n, p = X i * X j} :=
  ⟨part1, part2, part3⟩

end OMA.P_mo_441049

theorem OMA.solution : type_of% @OMA.S_mo_441049.main := OMA.P_mo_441049.main_proof
