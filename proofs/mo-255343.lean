import OMAStatements.S_mo_255343

open MeasureTheory Complex ContinuousLinearMap
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace MO255343Proof

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev T1 := AddCircle (1 : ℝ)
abbrev μ1 : Measure T1 := @AddCircle.haarAddCircle 1 _
abbrev E := Lp ℂ 2 μ1

noncomputable def fb : HilbertBasis ℤ ℂ E := @fourierBasis 1 _

-- ============================================================================
-- Part 1: Hilbert-Schmidt & Basis-Invariance Lemmas on any Hilbert space
-- ============================================================================

section HilbertSchmidt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- Parseval for any HilbertBasis: ∑' i, ‖inner ℂ (b i) x‖^2 = ‖x‖^2
lemma parseval_norm_sq {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i : ι => ‖inner ℂ (b i) x‖ ^ 2) (‖x‖ ^ 2) := by
  have h1 : HasSum (fun i : ι => ‖b.repr x i‖ ^ 2) (‖b.repr x‖ ^ 2) := by
    have := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) (b.repr x)
    simpa [Real.rpow_two] using this
  have hnorm : ‖b.repr x‖ = ‖x‖ := b.repr.norm_map x
  rw [hnorm] at h1
  refine h1.congr_fun fun i => ?_
  rw [b.repr_apply_apply]

lemma tsum_inner_sq_eq_norm_sq {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    ∑' i : ι, ‖inner ℂ (b i) x‖ ^ 2 = ‖x‖ ^ 2 :=
  (parseval_norm_sq b x).tsum_eq

-- Basis invariance of Hilbert-Schmidt norm squared via adjoint:
-- If S and T satisfy ∀ x y, inner ℂ x (T y) = inner ℂ (S x) y, then
-- ∑' i, ‖T (b1 i)‖^2 = ∑' j, ‖S (b2 j)‖^2 in ℝ≥0∞, and when one is summable, both are equal in ℝ!
lemma hs_adjoint_eq_ennreal {ι₁ ι₂ : Type*}
    (b1 : HilbertBasis ι₁ ℂ H) (b2 : HilbertBasis ι₂ ℂ H)
    (T S : H →L[ℂ] H) (hadj : ∀ x y : H, inner ℂ x (T y) = inner ℂ (S x) y) :
    (∑' i : ι₁, ENNReal.ofReal (‖T (b1 i)‖ ^ 2)) =
      ∑' j : ι₂, ENNReal.ofReal (‖S (b2 j)‖ ^ 2) := by
  have hL : ∀ i : ι₁, ENNReal.ofReal (‖T (b1 i)‖ ^ 2) =
      ∑' j : ι₂, ENNReal.ofReal (‖inner ℂ (b2 j) (T (b1 i))‖ ^ 2) := fun i => by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) (parseval_norm_sq b2 (T (b1 i))).summable,
      tsum_inner_sq_eq_norm_sq]
  have hR : ∀ j : ι₂, ENNReal.ofReal (‖S (b2 j)‖ ^ 2) =
      ∑' i : ι₁, ENNReal.ofReal (‖inner ℂ (b1 i) (S (b2 j))‖ ^ 2) := fun j => by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) (parseval_norm_sq b1 (S (b2 j))).summable,
      tsum_inner_sq_eq_norm_sq]
  simp_rw [hL, hR]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun j => tsum_congr fun i => ?_
  congr 2
  rw [hadj (b2 j) (b1 i), ← inner_conj_symm, RCLike.norm_conj]

lemma hs_adjoint_eq_real {ι₁ ι₂ : Type*}
    (b1 : HilbertBasis ι₁ ℂ H) (b2 : HilbertBasis ι₂ ℂ H)
    (T S : H →L[ℂ] H) (hadj : ∀ x y : H, inner ℂ x (T y) = inner ℂ (S x) y)
    (hT : Summable (fun i : ι₁ => ‖T (b1 i)‖ ^ 2)) :
    Summable (fun j : ι₂ => ‖S (b2 j)‖ ^ 2) ∧
      (∑' i : ι₁, ‖T (b1 i)‖ ^ 2) = ∑' j : ι₂, ‖S (b2 j)‖ ^ 2 := by
  have heq := hs_adjoint_eq_ennreal b1 b2 T S hadj
  have hfin : (∑' i : ι₁, ENNReal.ofReal (‖T (b1 i)‖ ^ 2)) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hT]
    exact ENNReal.ofReal_ne_top
  have hfinS : (∑' j : ι₂, ENNReal.ofReal (‖S (b2 j)‖ ^ 2)) ≠ ⊤ := heq ▸ hfin
  have hS : Summable (fun j : ι₂ => ‖S (b2 j)‖ ^ 2) := by
    refine summable_of_sum_le (c := (∑' j : ι₂, ENNReal.ofReal (‖S (b2 j)‖ ^ 2)).toReal)
      (fun _ => sq_nonneg _) fun s => ?_
    have hle : (∑ j ∈ s, ENNReal.ofReal (‖S (b2 j)‖ ^ 2)) ≤
        ∑' j : ι₂, ENNReal.ofReal (‖S (b2 j)‖ ^ 2) := ENNReal.sum_le_tsum s
    have hle' := ENNReal.toReal_mono hfinS hle
    rwa [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hle'
  refine ⟨hS, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hT,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hS] at heq
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _)
    (tsum_nonneg fun _ => sq_nonneg _)).mp heq

lemma hs_basis_invariance {ι₁ ι₂ : Type*}
    (b1 : HilbertBasis ι₁ ℂ H) (b2 : HilbertBasis ι₂ ℂ H)
    (T S : H →L[ℂ] H) (hadj : ∀ x y : H, inner ℂ x (T y) = inner ℂ (S x) y)
    (hT : Summable (fun i : ι₁ => ‖T (b1 i)‖ ^ 2)) :
    Summable (fun j : ι₂ => ‖T (b2 j)‖ ^ 2) ∧
      (∑' i : ι₁, ‖T (b1 i)‖ ^ 2) = ∑' j : ι₂, ‖T (b2 j)‖ ^ 2 := by
  have h1 := hs_adjoint_eq_real b1 b1 T S hadj hT
  have hadj' : ∀ x y : H, inner ℂ x (S y) = inner ℂ (T x) y := fun x y => by
    rw [← inner_conj_symm, ← hadj y x, inner_conj_symm]
  have h2 := hs_adjoint_eq_real b1 b2 S T hadj' h1.1
  exact ⟨h2.1, h1.2.trans h2.2⟩

-- Compactness of any Hilbert-Schmidt operator (norm limit of finite-rank projections)
lemma isCompactOperator_of_hs (b : HilbertBasis ℤ ℂ H) (T : H →L[ℂ] H)
    (hT : Summable (fun k : ℤ => ‖T (b k)‖ ^ 2)) :
    IsCompactOperator T := by
  -- Rank-1 operator: x ↦ inner ℂ (b k) x • T (b k)
  let R1 (k : ℤ) : H →L[ℂ] H :=
    (InnerProductSpace.toDual ℂ H (b k)).smulRight (T (b k))
  have hR1_compact : ∀ k : ℤ, IsCompactOperator (R1 k) := fun k => by
    have hid : IsCompactOperator (ContinuousLinearMap.id ℂ ℂ) :=
      (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := ℂ)).mpr inferInstance
    let f1 : H →L[ℂ] ℂ := InnerProductSpace.toDual ℂ H (b k)
    let f2 : ℂ →L[ℂ] H := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (T (b k))
    have hcomp : (R1 k : H → H) = (f2 ∘L (ContinuousLinearMap.id ℂ ℂ ∘L f1) : H →L[ℂ] H) := by
      ext x; simp [R1, f1, f2]
    rw [hcomp]
    exact (hid.comp_clm f1).clm_comp f2
  -- Finite-rank approximations F N = ∑ k ∈ Icc (-N) N, R1 k
  let F (N : ℕ) : H →L[ℂ] H := ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), R1 k
  have hF_compact : ∀ N : ℕ, IsCompactOperator (F N) := fun N => by
    dsimp only [F]
    induction (Finset.Icc (-(N : ℤ)) (N : ℤ)) using Finset.cons_induction with
    | empty =>
      rw [Finset.sum_empty]
      exact isCompactOperator_zero
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      exact (hR1_compact a).add ih
  -- Show F N → T in operator norm!
  have htail_tendsto : Filter.Tendsto
      (fun N : ℕ => ∑' k : ℤ, if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ) else ‖T (b k)‖ ^ 2)
      Filter.atTop (nhds 0) := by
    have hsum_Icc : Filter.Tendsto
        (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖T (b k)‖ ^ 2)
        Filter.atTop (nhds (∑' k : ℤ, ‖T (b k)‖ ^ 2)) := by
      have hhas : Filter.Tendsto (fun s : Finset ℤ => ∑ k ∈ s, ‖T (b k)‖ ^ 2)
          Filter.atTop (nhds (∑' k : ℤ, ‖T (b k)‖ ^ 2)) := hT.hasSum
      refine hhas.comp ?_
      rw [Filter.tendsto_atTop_atTop]
      intro s
      by_cases hs : s.Nonempty
      · let M : ℕ := (s.image Int.natAbs).max' (hs.image _)
        refine ⟨M, fun N hN k hk => ?_⟩
        rw [Finset.mem_Icc]
        have hle : k.natAbs ≤ M := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hk)
        have hleN : k.natAbs ≤ N := hle.trans hN
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        exact ⟨0, fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
    have hdiff : ∀ N : ℕ,
        (∑' k : ℤ, if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ) else ‖T (b k)‖ ^ 2) =
        (∑' k : ℤ, ‖T (b k)‖ ^ 2) - ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖T (b k)‖ ^ 2 := by
      intro N
      have h1 : Summable (fun k : ℤ => if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then ‖T (b k)‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun k hk => by simp [hk])
      have h2 : Summable (fun k : ℤ => if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ) else ‖T (b k)‖ ^ 2) := by
        refine hT.of_nonneg_of_le (fun k => by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
          (fun k => by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
      have hadd := h1.tsum_add h2
      have hfn : (fun k : ℤ => (if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then ‖T (b k)‖ ^ 2 else 0) +
          (if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0 else ‖T (b k)‖ ^ 2)) =
          fun k : ℤ => ‖T (b k)‖ ^ 2 := by
        ext k; split_ifs <;> simp
      rw [hfn] at hadd
      have hfin : (∑' k : ℤ, if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then ‖T (b k)‖ ^ 2 else 0) =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖T (b k)‖ ^ 2 := by
        rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun k hk => by simp [hk])]
        exact Finset.sum_congr rfl fun k hk => by simp [hk]
      linarith
    simp_rw [hdiff]
    have hc : Filter.Tendsto (fun _ : ℕ => ∑' k : ℤ, ‖T (b k)‖ ^ 2) Filter.atTop
        (nhds (∑' k : ℤ, ‖T (b k)‖ ^ 2)) := tendsto_const_nhds
    simpa [sub_self] using hc.sub hsum_Icc
  have hnorm_bound : ∀ N : ℕ, ‖T - F N‖ ≤
      Real.sqrt (∑' k : ℤ, if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ) else ‖T (b k)‖ ^ 2) := by
    intro N
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have hx_sum : HasSum (fun k : ℤ => b.repr x k • b k) x := b.hasSum_repr x
    have hTx_sum : HasSum (fun k : ℤ => b.repr x k • T (b k)) (T x) := by
      have := hx_sum.map T T.continuous
      simpa [Function.comp_def, map_smul] using this
    have hFNx : F N x = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), b.repr x k • T (b k) := by
      simp [F, R1, b.repr_apply_apply]
    -- Residual series g k = if k ∈ Icc (-N) N then 0 else b.repr x k • T (b k)
    let g : ℤ → H := fun k =>
      if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0 else b.repr x k • T (b k)
    have hfin_sum : HasSum (fun k : ℤ => if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then b.repr x k • T (b k) else 0) (F N x) := by
      rw [hFNx]
      have hhas : HasSum (fun k : ℤ => if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then b.repr x k • T (b k) else 0)
          (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then b.repr x k • T (b k) else 0) :=
        hasSum_sum_of_ne_finset_zero (fun k hk => by simp [hk])
      have hsum_eq : (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then b.repr x k • T (b k) else 0) =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), b.repr x k • T (b k) :=
        Finset.sum_congr rfl fun k hk => by simp [hk]
      rwa [hsum_eq] at hhas
    have hg_sum : HasSum g ((T - F N) x) := by
      have hsub := hTx_sum.sub hfin_sum
      refine hsub.congr_fun fun k => ?_
      dsimp only [g]; split_ifs <;> simp
    -- Bound ‖∑' k, g k‖ ≤ ∑' k, ‖g k‖ ≤ √(tail sum of ‖T(b k)‖²) * ‖x‖ via Cauchy-Schwarz!
    have hnorm_g_sum : Summable (fun k : ℤ => ‖g k‖) := by
      have h2 : Summable (fun k : ℤ => ‖b.repr x k‖ ^ 2) := by
        have := (parseval_norm_sq b x).summable
        simpa [b.repr_apply_apply] using this
      refine (h2.add hT).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
      dsimp only [g]
      split_ifs
      · simp; positivity
      · rw [norm_smul]
        nlinarith [sq_nonneg (‖b.repr x k‖ - ‖T (b k)‖)]
    have hle_tsum : ‖(T - F N) x‖ ≤ ∑' k : ℤ, ‖g k‖ := by
      rw [← hg_sum.tsum_eq]
      exact norm_tsum_le_tsum_norm hnorm_g_sum
    -- Prove (∑' k, ‖g k‖) ≤ √(tail_T) * ‖x‖ by checking finite partial sums!
    have hcs_fin : ∀ s : Finset ℤ,
        ∑ k ∈ s, ‖g k‖ ≤
          Real.sqrt (∑' k : ℤ, if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ) else ‖T (b k)‖ ^ 2) * ‖x‖ := by
      intro s
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt s
        (fun k => if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ) else ‖T (b k)‖)
        (fun k => ‖b.repr x k‖)
      have hlhs : ∑ k ∈ s, ‖g k‖ =
          ∑ k ∈ s, (if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ) else ‖T (b k)‖) * ‖b.repr x k‖ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [g]; split_ifs <;> simp [norm_smul, mul_comm]
      rw [hlhs]
      refine hcs.trans ?_
      refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · apply Real.sqrt_le_sqrt
        have hsq_eq : ∑ k ∈ s, (if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ) else ‖T (b k)‖) ^ 2 =
            ∑ k ∈ s, (if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ) else ‖T (b k)‖ ^ 2) := by
          refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
        rw [hsq_eq]
        have htail_sum : Summable (fun k : ℤ => if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ) else ‖T (b k)‖ ^ 2) :=
          hT.of_nonneg_of_le (fun k => by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
            (fun k => by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
        exact htail_sum.sum_le_tsum s (fun k _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
      · have hx_sum2 : Summable (fun k : ℤ => ‖b.repr x k‖ ^ 2) := by
          have := (parseval_norm_sq b x).summable
          simpa [b.repr_apply_apply] using this
        have hsum_le : ∑ k ∈ s, ‖b.repr x k‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [← tsum_inner_sq_eq_norm_sq b x]
          have heq_f : (fun k : ℤ => ‖inner ℂ (b k) x‖ ^ 2) = fun k => ‖b.repr x k‖ ^ 2 := by
            ext k; rw [b.repr_apply_apply]
          rw [heq_f]
          exact hx_sum2.sum_le_tsum s (fun _ _ => sq_nonneg _)
        calc Real.sqrt (∑ k ∈ s, ‖b.repr x k‖ ^ 2)
            ≤ Real.sqrt (‖x‖ ^ 2) := Real.sqrt_le_sqrt hsum_le
          _ = ‖x‖ := Real.sqrt_sq (norm_nonneg x)
    have htsum_le : (∑' k : ℤ, ‖g k‖) ≤
        Real.sqrt (∑' k : ℤ, if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ) else ‖T (b k)‖ ^ 2) * ‖x‖ :=
      hnorm_g_sum.tsum_le_of_sum_le hcs_fin
    exact hle_tsum.trans htsum_le
  have hF_tendsto : Filter.Tendsto F Filter.atTop (nhds T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt0 : Filter.Tendsto
        (fun N : ℕ => Real.sqrt (∑' k : ℤ, if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ) else ‖T (b k)‖ ^ 2))
        Filter.atTop (nhds 0) := by
      have hcomp := (Real.continuous_sqrt.continuousAt.tendsto).comp htail_tendsto
      simpa [Function.comp_def] using hcomp
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hsqrt0
    rw [norm_sub_rev]
    exact hnorm_bound N
  exact isCompactOperator_of_tendsto hF_tendsto (Filter.Eventually.of_forall hF_compact)

end HilbertSchmidt

-- ============================================================================
-- Part 2: Unitary symbol f ∈ L²(AddCircle 1) with |f| = 1 a.e.
-- ============================================================================

lemma memLp_mul_bounded (u : T1 → ℂ) (hu_meas : AEStronglyMeasurable u μ1)
    (hu_le : ∀ᵐ t ∂μ1, ‖u t‖ ≤ 1) (g : E) :
    MemLp (fun t : T1 => u t * g t) 2 μ1 := by
  refine (Lp.memLp g).mono (hu_meas.mul (Lp.aestronglyMeasurable g)) ?_
  filter_upwards [hu_le] with t ht
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ht

lemma norm_fourier_le_one (k : ℤ) (t : T1) : ‖@fourier 1 k t‖ ≤ 1 := by
  rw [fourier_apply]
  exact (Circle.norm_coe _).le

lemma memLp_mul_fourier (k : ℤ) (g : E) :
    MemLp (fun t : T1 => @fourier 1 k t * g t) 2 μ1 :=
  memLp_mul_bounded _ (@fourier 1 k).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_fourier_le_one k)) g

lemma fourierBasis_repr_mul_fourier (k : ℤ) (g : E) (n : ℤ) :
    fb.repr ((memLp_mul_fourier k g).toLp _) n = fb.repr g (n - k) := by
  rw [fb, fourierBasis_repr, fourierBasis_repr]
  unfold fourierCoeff
  refine integral_congr_ae ?_
  filter_upwards [(memLp_mul_fourier k g).coeFn_toLp] with t ht
  rw [ht, smul_eq_mul, smul_eq_mul]
  have hmul : @fourier 1 (-n) t * @fourier 1 k t = @fourier 1 (-(n - k)) t := by
    rw [← fourier_add]; congr 1; ring
  rw [← mul_assoc, hmul]

-- From a : ℤ → ℂ with ∑ |n| |a n|² < ∞ and ∑ a_n conj(a_{n+k}) = δ₀(k),
-- construct f : E with fb.repr f = a and prove ∀ᵐ t, ‖f t‖ = 1!
lemma exists_unit_symbol (a : ℤ → ℂ)
    (h1 : Summable (fun n : ℤ => |(n : ℝ)| * ‖a n‖ ^ 2))
    (h2 : ∀ k : ℤ, ∑' n : ℤ, a n * conj (a (n + k)) = if k = 0 then 1 else 0) :
    ∃ f : E, (∀ n : ℤ, fb.repr f n = a n) ∧ (∀ᵐ t ∂μ1, ‖(f : T1 → ℂ) t‖ = 1) := by
  -- Step 2a: a ∈ ℓ²(ℤ)
  have hsum_sq : Summable (fun n : ℤ => ‖a n‖ ^ 2) := by
    have h0 : Summable (fun n : ℤ => if n = 0 then ‖a 0‖ ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp [Finset.mem_singleton.not.mp hn])
    refine (h1.add h0).of_nonneg_of_le (fun _ => sq_nonneg _) fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp
    · have h1le : (1 : ℝ) ≤ |(n : ℝ)| := by
        have hpos : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
        have hcast : ((1 : ℤ) : ℝ) ≤ ((|n| : ℤ) : ℝ) := Int.cast_le.mpr hpos
        simpa [Int.cast_abs] using hcast
      simp only [hn, ite_false, add_zero]
      nlinarith [sq_nonneg ‖a n‖]
  have ha_mem : Memℓp a 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    simpa [Real.rpow_two] using hsum_sq
  let a_lp : lp (fun _ : ℤ => ℂ) 2 := ⟨a, ha_mem⟩
  let f : E := fb.repr.symm a_lp
  have hf_repr : ∀ n : ℤ, fb.repr f n = a n := fun n => by
    simp [f, a_lp]
  -- Step 2b: For every k : ℤ, ∫ (‖f t‖² : ℂ) * fourier k t = ∫ fourier k t
  have hint_fourier : ∀ k : ℤ,
      ∫ t : T1, ((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) * @fourier 1 k t ∂μ1 =
        ∫ t : T1, @fourier 1 k t ∂μ1 := by
    intro k
    let g : E := (memLp_mul_fourier (-k) f).toLp _
    have hinner1 : inner ℂ g f =
        ∫ t : T1, ((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) * @fourier 1 k t ∂μ1 := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_mul_fourier (-k) f).coeFn_toLp] with t ht
      rw [ht, RCLike.inner_apply', map_mul, ← fourier_neg, neg_neg]
      have hnorm : conj ((f : T1 → ℂ) t) * (f : T1 → ℂ) t = ((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      linear_combination @fourier 1 k t * hnorm
    have hinner2 : inner ℂ g f = if k = 0 then 1 else 0 := by
      rw [← fb.repr.inner_map_map g f, lp.inner_eq_tsum]
      have hterm : ∀ n : ℤ, inner ℂ (fb.repr g n) (fb.repr f n) = a n * conj (a (n + k)) := by
        intro n
        rw [RCLike.inner_apply', hf_repr n, fourierBasis_repr_mul_fourier (-k) f n, hf_repr, sub_neg_eq_add, mul_comm]
      simp_rw [hterm]
      exact h2 k
    have hinner3 : ∫ t : T1, @fourier 1 k t ∂μ1 = if k = 0 then 1 else 0 := by
      have hfc := congrFun (@fourierCoeff_fourier 1 _ 0) (-k)
      unfold fourierCoeff at hfc
      simp only [neg_neg, fourier_zero, Pi.one_apply, smul_eq_mul, mul_one, Pi.single_apply] at hfc
      rw [hfc]
      split_ifs with h0 h1
      · rfl
      · omega
      · omega
      · rfl
    rw [← hinner1, hinner2, hinner3]
  -- Step 2c: Extend to all continuous φ : C(T1, ℂ) via span_fourier_closure_eq_top
  have hnorm_sq_int : Integrable (fun t : T1 => ‖(f : T1 → ℂ) t‖ ^ 2) μ1 :=
    (Lp.memLp f).integrable_norm_rpow (by norm_num) (by norm_num) |> fun h => by
      simpa [Real.rpow_two] using h
  have hg_int : Integrable (fun t : T1 => ((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1) μ1 :=
    hnorm_sq_int.ofReal.sub (integrable_const 1)
  have hint_zero_cont : ∀ φ : C(T1, ℂ),
      ∫ t : T1, (((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1) * φ t ∂μ1 = 0 := by
    let S : Submodule ℂ C(T1, ℂ) :=
      { carrier := {φ | ∫ t : T1, (((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1) * φ t ∂μ1 = 0}
        zero_mem' := by simp
        add_mem' := fun {φ₁ φ₂} h₁ h₂ => by
          have hi1 : Integrable (fun t : T1 => (((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1) * φ₁ t) μ1 :=
            hg_int.mul_bdd φ₁.continuous.aestronglyMeasurable
              (Filter.Eventually.of_forall fun t => ContinuousMap.norm_coe_le_norm φ₁ t)
          have hi2 : Integrable (fun t : T1 => (((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1) * φ₂ t) μ1 :=
            hg_int.mul_bdd φ₂.continuous.aestronglyMeasurable
              (Filter.Eventually.of_forall fun t => ContinuousMap.norm_coe_le_norm φ₂ t)
          change ∫ t : T1, (((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1) * (φ₁ t + φ₂ t) ∂μ1 = 0
          simp_rw [mul_add]
          rw [integral_add hi1 hi2, h₁, h₂, add_zero]
        smul_mem' := fun c {φ} hφ => by
          change ∫ t : T1, (((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1) * (c * φ t) ∂μ1 = 0
          have heq : (fun t : T1 => (((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1) * (c * φ t)) =
              fun t => c * ((((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1) * φ t) := by ext t; ring
          rw [heq, integral_const_mul, hφ, mul_zero] }
    have hS_closed : IsClosed (S : Set C(T1, ℂ)) := by
      let L : C(T1, ℂ) → ℂ := fun φ => ∫ t : T1, (((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1) * φ t ∂μ1
      have hL_cont : Continuous L := by
        rw [Metric.continuous_iff]
        intro φ ε hε
        let M : ℝ := ∫ t : T1, ‖(((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1)‖ ∂μ1
        have hM_nonneg : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
        refine ⟨ε / (M + 1), by positivity, fun ψ hψ => ?_⟩
        rw [dist_eq_norm] at hψ ⊢
        have hi1 : Integrable (fun t : T1 => (((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1) * ψ t) μ1 :=
          hg_int.mul_bdd ψ.continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall fun t => ContinuousMap.norm_coe_le_norm ψ t)
        have hi2 : Integrable (fun t : T1 => (((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1) * φ t) μ1 :=
          hg_int.mul_bdd φ.continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall fun t => ContinuousMap.norm_coe_le_norm φ t)
        have hsub : L ψ - L φ = ∫ t : T1, (((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1) * (ψ t - φ t) ∂μ1 := by
          dsimp only [L]; rw [← integral_sub hi1 hi2]
          congr 1; ext t; ring
        rw [hsub]
        have hsub_int : Integrable (fun t : T1 => (((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1) * (ψ t - φ t)) μ1 := by
          refine (hi1.sub hi2).congr (Filter.Eventually.of_forall fun t => ?_)
          dsimp; ring
        calc ‖∫ t : T1, (((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1) * (ψ t - φ t) ∂μ1‖
            ≤ ∫ t : T1, ‖(((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1) * (ψ t - φ t)‖ ∂μ1 :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ t : T1, ‖(((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1)‖ * ‖ψ - φ‖ ∂μ1 := by
              refine integral_mono hsub_int.norm (hg_int.norm.mul_const _) fun t => ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (ψ - φ) t) (norm_nonneg _)
          _ = M * ‖ψ - φ‖ := integral_mul_const _ _
          _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hψ.le hM_nonneg
          _ < ε := by
              have h1 : M / (M + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
              calc M * (ε / (M + 1)) = (M / (M + 1)) * ε := by ring
                _ < 1 * ε := mul_lt_mul_of_pos_right h1 hε
                _ = ε := one_mul ε
      exact isClosed_singleton.preimage hL_cont
    have hspan_le : Submodule.span ℂ (Set.range (@fourier 1)) ≤ S := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      change ∫ t : T1, (((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1) * @fourier 1 k t ∂μ1 = 0
      have hi1 : Integrable (fun t : T1 => ((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) * @fourier 1 k t) μ1 :=
        hnorm_sq_int.ofReal.mul_bdd (@fourier 1 k).continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall (norm_fourier_le_one k))
      have hi2 : Integrable (fun t : T1 => @fourier 1 k t) μ1 :=
        (@fourier 1 k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp_rw [sub_mul, one_mul]
      rw [integral_sub hi1 hi2, hint_fourier k, sub_self]
    have htop : (⊤ : Submodule ℂ C(T1, ℂ)) ≤ S := by
      rw [← @span_fourier_closure_eq_top 1 _]
      exact Submodule.topologicalClosure_minimal _ hspan_le hS_closed
    intro φ
    exact htop Submodule.mem_top
  -- Step 2d: Riesz uniqueness of regular finite measures on AddCircle 1 ⇒ ‖f t‖ = 1 a.e.!
  let ν : Measure T1 := μ1.withDensity (fun t => ENNReal.ofReal (‖(f : T1 → ℂ) t‖ ^ 2))
  have hν_fin : IsFiniteMeasure ν := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hfin := hnorm_sq_int.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hfin
    exact hfin
  have hν_eq : ν = μ1 := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun φ => ?_
    let φC : C(T1, ℂ) := ⟨fun t => (φ t : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
    have h0 := hint_zero_cont φC
    have hre := congrArg Complex.re h0
    have hre_eq : (∫ t : T1, (((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1) * φC t ∂μ1).re =
        ∫ t : T1, (‖(f : T1 → ℂ) t‖ ^ 2 - 1) * φ t ∂μ1 := by
      have hintC : Integrable (fun t : T1 => (((‖(f : T1 → ℂ) t‖ ^ 2 : ℝ) : ℂ) - 1) * φC t) μ1 :=
        hg_int.mul_bdd φC.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => ContinuousMap.norm_coe_le_norm φC t)
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hintC]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp [φC, ← Complex.ofReal_pow]
    rw [hre_eq, Complex.zero_re] at hre
    have hi1 : Integrable (fun t : T1 => ‖(f : T1 → ℂ) t‖ ^ 2 * φ t) μ1 :=
      hnorm_sq_int.mul_bdd φ.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t =>
          ContinuousMap.norm_coe_le_norm (⟨φ, φ.continuous⟩ : C(T1, ℝ)) t)
    have hi2 : Integrable (fun t : T1 => φ t) μ1 :=
      φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    simp_rw [sub_mul, one_mul] at hre
    rw [integral_sub hi1 hi2, sub_eq_zero] at hre
    rw [integral_withDensity_eq_integral_toReal_smul₀ (hnorm_sq_int.aemeasurable.ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] using hre
  have hae_eq : (fun t => ENNReal.ofReal (‖(f : T1 → ℂ) t‖ ^ 2)) =ᵐ[μ1] (1 : T1 → ENNReal) := by
    have h1 : μ1.withDensity (fun t => ENNReal.ofReal (‖(f : T1 → ℂ) t‖ ^ 2)) = μ1.withDensity 1 := by
      rw [withDensity_one]; exact hν_eq
    exact (withDensity_eq_iff_of_sigmaFinite (hnorm_sq_int.aemeasurable.ennreal_ofReal) aemeasurable_const).mp h1
  refine ⟨f, hf_repr, ?_⟩
  filter_upwards [hae_eq] with t ht
  have hsq : ‖(f : T1 → ℂ) t‖ ^ 2 = 1 := by
    have := congrArg ENNReal.toReal ht
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using this
  nlinarith [norm_nonneg ((f : T1 → ℂ) t)]

-- ============================================================================
-- Part 3: Unitary multiplication operator U and Hardy projection P
-- ============================================================================

lemma memLp_mul_unit (f : E) (hf1 : ∀ᵐ t ∂μ1, ‖(f : T1 → ℂ) t‖ = 1) (g : E) :
    MemLp (fun t : T1 => (f : T1 → ℂ) t * g t) 2 μ1 :=
  memLp_mul_bounded (fun t => (f : T1 → ℂ) t) (Lp.aestronglyMeasurable f)
    (by filter_upwards [hf1] with t ht; exact ht.le) g

lemma memLp_mul_conj_unit (f : E) (hf1 : ∀ᵐ t ∂μ1, ‖(f : T1 → ℂ) t‖ = 1) (g : E) :
    MemLp (fun t : T1 => conj ((f : T1 → ℂ) t) * g t) 2 μ1 :=
  memLp_mul_bounded (fun t => conj ((f : T1 → ℂ) t))
    (continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    (by filter_upwards [hf1] with t ht; rw [RCLike.norm_conj]; exact ht.le) g

noncomputable def mulUnitEquiv (f : E) (hf1 : ∀ᵐ t ∂μ1, ‖(f : T1 → ℂ) t‖ = 1) : E ≃ₗᵢ[ℂ] E where
  toFun g := (memLp_mul_unit f hf1 g).toLp _
  invFun g := (memLp_mul_conj_unit f hf1 g).toLp _
  map_add' g₁ g₂ := by
    apply Lp.ext_iff.mpr
    filter_upwards [(memLp_mul_unit f hf1 (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_mul_unit f hf1 g₁).toLp _) ((memLp_mul_unit f hf1 g₂).toLp _),
      (memLp_mul_unit f hf1 g₁).coeFn_toLp, (memLp_mul_unit f hf1 g₂).coeFn_toLp,
      Lp.coeFn_add g₁ g₂] with t h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h2 h5
    rw [h1, h2, h3, h4, h5, mul_add]
  map_smul' c g := by
    apply Lp.ext_iff.mpr
    filter_upwards [(memLp_mul_unit f hf1 (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_mul_unit f hf1 g).toLp _),
      (memLp_mul_unit f hf1 g).coeFn_toLp, Lp.coeFn_smul c g] with t h1 h2 h3 h4
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4]; ring
  left_inv g := by
    apply Lp.ext_iff.mpr
    filter_upwards [(memLp_mul_conj_unit f hf1 _).coeFn_toLp,
      (memLp_mul_unit f hf1 g).coeFn_toLp, hf1] with t h1 h2 ht
    rw [h1, h2, ← mul_assoc, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]
    simp
  right_inv g := by
    apply Lp.ext_iff.mpr
    filter_upwards [(memLp_mul_unit f hf1 _).coeFn_toLp,
      (memLp_mul_conj_unit f hf1 g).coeFn_toLp, hf1] with t h1 h2 ht
    rw [h1, h2, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]
    simp
  norm_map' g := by
    change ‖(memLp_mul_unit f hf1 g).toLp _‖ = ‖g‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae ?_
    filter_upwards [(memLp_mul_unit f hf1 g).coeFn_toLp, hf1] with t h1 ht
    rw [h1, norm_mul, ht, one_mul]

lemma inner_fb_mulUnit (f : E) (hf1 : ∀ᵐ t ∂μ1, ‖(f : T1 → ℂ) t‖ = 1) (k j : ℤ) :
    inner ℂ (fb k) (mulUnitEquiv f hf1 (fb j)) = fb.repr f (k - j) := by
  rw [MeasureTheory.L2.inner_def, fb, fourierBasis_repr]
  unfold fourierCoeff
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourierLp 2 k, coeFn_fourierLp 2 j,
    (memLp_mul_unit f hf1 (fb j)).coeFn_toLp] with t hk hj hm
  change inner ℂ ((fb k : T1 → ℂ) t) (((memLp_mul_unit f hf1 (fb j)).toLp _ : T1 → ℂ) t) =
    @fourier 1 (-(k - j)) t • (f : T1 → ℂ) t
  rw [hm]
  dsimp only [fb]
  rw [coe_fourierBasis, RCLike.inner_apply', hk, hj, smul_eq_mul]
  have hmul : @fourier 1 (-k) t * @fourier 1 j t = @fourier 1 (-(k - j)) t := by
    rw [← fourier_add]; congr 1; ring
  calc conj (@fourier 1 k t) * ((f : T1 → ℂ) t * @fourier 1 j t)
      = (@fourier 1 (-k) t * @fourier 1 j t) * (f : T1 → ℂ) t := by rw [← fourier_neg]; ring
    _ = @fourier 1 (-(k - j)) t * (f : T1 → ℂ) t := by rw [hmul]

noncomputable def lieToCLM {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (e : F ≃ₗᵢ[ℂ] G) : F →L[ℂ] G :=
  e.toLinearIsometry.toContinuousLinearMap

@[simp] lemma lieToCLM_apply {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (e : F ≃ₗᵢ[ℂ] G) (x : F) :
    lieToCLM e x = e x := rfl

-- Hardy projection P on E: keeps modes n ≥ 0
noncomputable def hardyProjLp : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => if 0 ≤ n then x n else 0, by
        change Memℓp (fun n : ℤ => if 0 ≤ n then x n else 0) 2
        rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
        have hx : Summable (fun n : ℤ => ‖x n‖ ^ (2 : ENNReal).toReal) :=
          (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (lp.memℓp x)
        refine hx.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
        split_ifs
        · exact le_rfl
        · simp⟩
      map_add' := fun x y => by
        apply lp.ext
        ext n
        change (if 0 ≤ n then (x + y) n else 0) =
          (if 0 ≤ n then x n else 0) + (if 0 ≤ n then y n else 0)
        simp only [lp.coeFn_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c x => by
        apply lp.ext
        ext n
        change (if 0 ≤ n then (c • x) n else 0) = c * (if 0 ≤ n then x n else 0)
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp }
    1
    (fun x => by
      have hp : 0 < (2 : ENNReal).toReal := by norm_num
      rw [one_mul, lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) ?_ (by positivity)
      have hx : Summable (fun n : ℤ => ‖x n‖ ^ (2 : ENNReal).toReal) :=
        (memℓp_gen_iff hp).mp (lp.memℓp x)
      refine Summable.tsum_le_tsum (fun n => ?_) ?_ hx
      · change ‖if 0 ≤ n then x n else 0‖ ^ (2 : ENNReal).toReal ≤ ‖x n‖ ^ (2 : ENNReal).toReal
        split_ifs
        · exact le_rfl
        · simp
      · refine hx.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
        change ‖if 0 ≤ n then x n else 0‖ ^ (2 : ENNReal).toReal ≤ ‖x n‖ ^ (2 : ENNReal).toReal
        split_ifs
        · exact le_rfl
        · simp)

noncomputable def hardyP : E →L[ℂ] E :=
  lieToCLM fb.repr.symm ∘L hardyProjLp ∘L lieToCLM fb.repr

@[simp] lemma fb_repr_hardyP (x : E) (n : ℤ) :
    fb.repr (hardyP x) n = if 0 ≤ n then fb.repr x n else 0 := by
  simp only [hardyP, ContinuousLinearMap.comp_apply, lieToCLM_apply,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

lemma hardyP_fb (n : ℤ) : hardyP (fb n) = if 0 ≤ n then fb n else 0 := by
  apply fb.repr.injective
  apply lp.ext
  ext m
  rw [fb_repr_hardyP]
  by_cases hn : 0 ≤ n
  · simp only [hn, ite_true, fb.repr_self, lp.single_apply]
    by_cases hmn : m = n
    · subst hmn; simp [hn]
    · simp [hmn]
  · simp only [hn, ite_false, map_zero, lp.coeFn_zero, Pi.zero_apply, fb.repr_self, lp.single_apply]
    by_cases hm : 0 ≤ m
    · simp only [hm, ite_true]
      by_cases hmn : m = n
      · subst hmn; exact absurd hm hn
      · simp [hmn]
    · simp [hm]

lemma hardyP_idem : hardyP * hardyP = hardyP := by
  refine ContinuousLinearMap.ext fun x => ?_
  apply fb.repr.injective
  apply lp.ext
  ext n
  change fb.repr (hardyP (hardyP x)) n = fb.repr (hardyP x) n
  rw [fb_repr_hardyP, fb_repr_hardyP]
  split_ifs <;> rfl

lemma hardyP_isSymmetric : hardyP.IsSymmetric := by
  intro x y
  rw [← fb.repr.inner_map_map, ← fb.repr.inner_map_map, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  change inner ℂ (fb.repr (hardyP x) n) (fb.repr y n) = inner ℂ (fb.repr x n) (fb.repr (hardyP y) n)
  rw [fb_repr_hardyP, fb_repr_hardyP]
  split_ifs <;> simp

-- ============================================================================
-- Part 4: Avron-Seiler-Simon spectral proof of Boutet de Monvel - Gabber
-- ============================================================================

def intEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl k => Int.ofNat k
    | Sum.inr k => Int.negSucc k
  invFun
    | Int.ofNat k => Sum.inl k
    | Int.negSucc k => Sum.inr k
  left_inv := by rintro (k | k) <;> rfl
  right_inv := by rintro (k | k) <;> rfl

lemma intEquiv_inl (k : ℕ) : intEquiv (Sum.inl k) = (k : ℤ) := rfl
lemma intEquiv_inr (k : ℕ) : intEquiv (Sum.inr k) = -(k : ℤ) - 1 := by
  change Int.negSucc k = -(k : ℤ) - 1
  rw [Int.negSucc_eq]; omega

def fibPairEquiv (m : ℕ) : Fin (m + 1) ≃ {p : ℕ × ℕ // p.1 + p.2 = m} where
  toFun i := ⟨(i.val, m - i.val), by omega⟩
  invFun p := ⟨p.1.1, by have := p.2; omega⟩
  left_inv i := Fin.ext rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have := p.2; dsimp; omega

lemma tsum_int_split (g : ℤ → ℝ) (hg : Summable g) :
    (∑' n : ℤ, g n) = (∑' k : ℕ, g (k : ℤ)) + ∑' k : ℕ, g (-(k : ℤ) - 1) := by
  rw [← Equiv.tsum_eq intEquiv]
  have he : Summable (g ∘ intEquiv) := hg.comp_injective intEquiv.injective
  have hl : Summable ((g ∘ intEquiv) ∘ Sum.inl) := he.comp_injective Sum.inl_injective
  have hr : Summable ((g ∘ intEquiv) ∘ Sum.inr) := he.comp_injective Sum.inr_injective
  change (∑' x : ℕ ⊕ ℕ, (g ∘ intEquiv) x) = _
  rw [Summable.tsum_sum hl hr]
  congr 1
  refine tsum_congr fun k => ?_
  dsimp [Function.comp]
  rw [intEquiv_inr]

lemma tsum_sum_zero_left {α β : Type*} (f : β → ℝ) (hf : Summable f) :
    (∑' x : α ⊕ β, match x with | Sum.inl _ => (0 : ℝ) | Sum.inr b => f b) = ∑' b : β, f b := by
  let F : α ⊕ β → ℝ := fun x => match x with | Sum.inl _ => 0 | Sum.inr b => f b
  have hl : Summable (F ∘ Sum.inl) := summable_zero
  have hr : Summable (F ∘ Sum.inr) := hf
  change (∑' x : α ⊕ β, F x) = _
  rw [Summable.tsum_sum hl hr]
  simp [F]

-- General diagonal sum over ℕ × ℕ: ∑_{p} w(p.1 + p.2) = ∑_{m} (m+1) * w(m)
lemma sum_diag_nat (w : ℕ → ℝ) (hw_nn : ∀ n, 0 ≤ w n)
    (hw : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * w m)) :
    Summable (fun p : ℕ × ℕ => w (p.1 + p.2)) ∧
      (∑' p : ℕ × ℕ, w (p.1 + p.2)) = ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * w m := by
  let φ : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  have hfiber : ∀ m : ℕ,
      (∑' (x : {p : ℕ × ℕ // φ p = m}), w (x.1.1 + x.1.2)) = ((m + 1 : ℕ) : ℝ) * w m := by
    intro m
    rw [← Equiv.tsum_eq (fibPairEquiv m), tsum_fintype]
    have hconst : ∀ i : Fin (m + 1), w ((fibPairEquiv m i).1.1 + (fibPairEquiv m i).1.2) = w m := fun i => by
      congr 1; exact (fibPairEquiv m i).2
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsig_fin : ∀ m : ℕ, Summable (fun x : {p : ℕ × ℕ // φ p = m} => w (x.1.1 + x.1.2)) := fun m => by
    have : Finite {p : ℕ × ℕ // φ p = m} := Finite.of_equiv _ (fibPairEquiv m)
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  have hsig_sum : Summable (fun c : (m : ℕ) × {p : ℕ × ℕ // φ p = m} => w (c.2.1.1 + c.2.1.2)) := by
    rw [summable_sigma_of_nonneg (fun _ => hw_nn _)]
    exact ⟨hsig_fin, by simpa [hfiber] using hw⟩
  have hprod_sum : Summable (fun p : ℕ × ℕ => w (p.1 + p.2)) :=
    (Equiv.sigmaFiberEquiv φ).summable_iff.mp hsig_sum
  refine ⟨hprod_sum, ?_⟩
  rw [← (Equiv.sigmaFiberEquiv φ).tsum_eq]
  change (∑' c : (m : ℕ) × {p : ℕ × ℕ // φ p = m}, w (c.2.1.1 + c.2.1.2)) = _
  rw [Summable.tsum_sigma' hsig_fin hsig_sum]
  exact tsum_congr hfiber

-- Fiberwise double sum over (j ≥ 0, k < 0) gives ∑_{n ≥ 1} n * ‖a (-n)‖^2
lemma sum_neg_wedge (a : ℤ → ℂ) (h1 : Summable (fun n : ℤ => |(n : ℝ)| * ‖a n‖ ^ 2)) :
    Summable (fun p : ℕ × ℕ => ‖a (-(p.1 : ℤ) - 1 - (p.2 : ℤ))‖ ^ 2) ∧
      (∑' p : ℕ × ℕ, ‖a (-(p.1 : ℤ) - 1 - (p.2 : ℤ))‖ ^ 2) =
        ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖a (-((m + 1 : ℕ) : ℤ))‖ ^ 2 := by
  have hm_sum : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * ‖a (-((m + 1 : ℕ) : ℤ))‖ ^ 2) := by
    have hinj : Function.Injective (fun m : ℕ => -((m + 1 : ℕ) : ℤ)) := fun m₁ m₂ h =>
      Nat.succ.inj (Int.ofNat.inj (neg_inj.mp h))
    refine (h1.comp_injective hinj).congr fun m => ?_
    dsimp [Function.comp]
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
  have hdiag := sum_diag_nat (fun m => ‖a (-((m + 1 : ℕ) : ℤ))‖ ^ 2) (fun _ => sq_nonneg _) hm_sum
  have hfun : (fun p : ℕ × ℕ => ‖a (-((p.1 + p.2 + 1 : ℕ) : ℤ))‖ ^ 2) =
      fun p : ℕ × ℕ => ‖a (-(p.1 : ℤ) - 1 - (p.2 : ℤ))‖ ^ 2 := by
    ext p; congr 2; push_cast; ring
  rw [hfun] at hdiag
  exact hdiag

-- Fiberwise double sum over (j < 0, k ≥ 0) gives ∑_{n ≥ 1} n * ‖a n‖^2
lemma sum_pos_wedge (a : ℤ → ℂ) (h1 : Summable (fun n : ℤ => |(n : ℝ)| * ‖a n‖ ^ 2)) :
    Summable (fun p : ℕ × ℕ => ‖a ((p.1 : ℤ) + (p.2 : ℤ) + 1)‖ ^ 2) ∧
      (∑' p : ℕ × ℕ, ‖a ((p.1 : ℤ) + (p.2 : ℤ) + 1)‖ ^ 2) =
        ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖a ((m + 1 : ℕ) : ℤ)‖ ^ 2 := by
  have hm_sum : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * ‖a ((m + 1 : ℕ) : ℤ)‖ ^ 2) := by
    have hinj : Function.Injective (fun m : ℕ => ((m + 1 : ℕ) : ℤ)) := fun m₁ m₂ h =>
      Nat.succ.inj (Int.ofNat.inj h)
    refine (h1.comp_injective hinj).congr fun m => ?_
    dsimp [Function.comp]
    push_cast
    rw [abs_of_nonneg (by positivity)]
  have hdiag := sum_diag_nat (fun m => ‖a ((m + 1 : ℕ) : ℤ)‖ ^ 2) (fun _ => sq_nonneg _) hm_sum
  have hfun : (fun p : ℕ × ℕ => ‖a ((p.1 + p.2 + 1 : ℕ) : ℤ)‖ ^ 2) =
      fun p : ℕ × ℕ => ‖a ((p.1 : ℤ) + (p.2 : ℤ) + 1)‖ ^ 2 := by
    ext p
    have hz : ((p.1 + p.2 + 1 : ℕ) : ℤ) = (p.1 : ℤ) + (p.2 : ℤ) + 1 := by push_cast; ring
    rw [hz]
  rw [hfun] at hdiag
  exact hdiag

def intSplitEquiv : (Unit ⊕ ℕ) ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl (Sum.inl ()) => Int.ofNat 0
    | Sum.inl (Sum.inr m) => Int.ofNat (m + 1)
    | Sum.inr m => Int.negSucc m
  invFun
    | Int.ofNat 0 => Sum.inl (Sum.inl ())
    | Int.ofNat (m + 1) => Sum.inl (Sum.inr m)
    | Int.negSucc m => Sum.inr m
  left_inv := by rintro ((⟨⟩ | m) | m) <;> rfl
  right_inv := by rintro ((_ | m) | m) <;> rfl

-- Split ∑' n : ℤ, n * ‖a n‖^2 = (∑' m : ℕ, (m+1) * ‖a (m+1)‖^2) - (∑' m : ℕ, (m+1) * ‖a (-(m+1))‖^2)
lemma hasSum_int_eq_pos_sub_neg (a : ℤ → ℂ) (h1 : Summable (fun n : ℤ => |(n : ℝ)| * ‖a n‖ ^ 2)) :
    HasSum (fun n : ℤ => (n : ℝ) * ‖a n‖ ^ 2)
      ((∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖a ((m + 1 : ℕ) : ℤ)‖ ^ 2) -
       (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖a (-((m + 1 : ℕ) : ℤ))‖ ^ 2)) := by
  have hsum_z : Summable (fun n : ℤ => (n : ℝ) * ‖a n‖ ^ 2) := by
    refine Summable.of_norm_bounded h1 fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖a n‖)]
  have hsplit : (∑' n : ℤ, (n : ℝ) * ‖a n‖ ^ 2) =
      (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖a ((m + 1 : ℕ) : ℤ)‖ ^ 2) -
      (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖a (-((m + 1 : ℕ) : ℤ))‖ ^ 2) := by
    rw [← Equiv.tsum_eq intSplitEquiv]
    have hsum_e : Summable (fun x => (intSplitEquiv x : ℝ) * ‖a (intSplitEquiv x)‖ ^ 2) :=
      hsum_z.comp_injective intSplitEquiv.injective
    have hsum_l : Summable (fun x : Unit ⊕ ℕ => (intSplitEquiv (Sum.inl x) : ℝ) * ‖a (intSplitEquiv (Sum.inl x))‖ ^ 2) :=
      hsum_e.comp_injective Sum.inl_injective
    have hsum_r : Summable (fun m : ℕ => (intSplitEquiv (Sum.inr m) : ℝ) * ‖a (intSplitEquiv (Sum.inr m))‖ ^ 2) :=
      hsum_e.comp_injective Sum.inr_injective
    rw [Summable.tsum_sum (f := fun x => (intSplitEquiv x : ℝ) * ‖a (intSplitEquiv x)‖ ^ 2) hsum_l hsum_r]
    have hsum_lu : Summable (fun _ : Unit => (intSplitEquiv (Sum.inl (Sum.inl ())) : ℝ) * ‖a (intSplitEquiv (Sum.inl (Sum.inl ())))‖ ^ 2) :=
      summable_of_hasFiniteSupport (Set.toFinite _)
    have hsum_ln : Summable (fun m : ℕ => (intSplitEquiv (Sum.inl (Sum.inr m)) : ℝ) * ‖a (intSplitEquiv (Sum.inl (Sum.inr m)))‖ ^ 2) :=
      hsum_l.comp_injective Sum.inr_injective
    rw [Summable.tsum_sum (f := fun x : Unit ⊕ ℕ => (intSplitEquiv (Sum.inl x) : ℝ) * ‖a (intSplitEquiv (Sum.inl x))‖ ^ 2) hsum_lu hsum_ln]
    have h0 : (∑' _ : Unit, (intSplitEquiv (Sum.inl (Sum.inl ())) : ℝ) * ‖a (intSplitEquiv (Sum.inl (Sum.inl ())))‖ ^ 2) = 0 := by
      simp [intSplitEquiv]
    have hl : (∑' m : ℕ, (intSplitEquiv (Sum.inl (Sum.inr m)) : ℝ) * ‖a (intSplitEquiv (Sum.inl (Sum.inr m)))‖ ^ 2) =
        ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖a ((m + 1 : ℕ) : ℤ)‖ ^ 2 := by
      refine tsum_congr fun m => by rfl
    have hr : (∑' m : ℕ, (intSplitEquiv (Sum.inr m) : ℝ) * ‖a (intSplitEquiv (Sum.inr m))‖ ^ 2) =
        -(∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖a (-((m + 1 : ℕ) : ℤ))‖ ^ 2) := by
      rw [← tsum_neg]
      refine tsum_congr fun m => ?_
      have he : intSplitEquiv (Sum.inr m) = -((m + 1 : ℕ) : ℤ) := by
        change Int.negSucc m = -((m + 1 : ℕ) : ℤ)
        rw [Int.negSucc_eq]; push_cast; ring
      rw [he]
      push_cast
      ring
    rw [h0, zero_add, hl, hr, sub_eq_add_neg]
  rw [← hsplit]
  exact hsum_z.hasSum

lemma summable_int_ite_nonneg (g : ℤ → ℝ) (hg : Summable (fun k : ℕ => g (k : ℤ))) :
    Summable (fun j : ℤ => if 0 ≤ j then g j else 0) := by
  rw [← intEquiv.summable_iff]
  let F : ℕ ⊕ ℕ → ℝ := fun x => if 0 ≤ intEquiv x then g (intEquiv x) else 0
  refine Summable.sum F ?_ ?_
  · refine hg.congr fun k => ?_
    dsimp [F, Function.comp]
    rw [intEquiv_inl, if_pos (by omega)]
  · have h0 : F ∘ Sum.inr = fun _ => 0 := by
      ext k; dsimp [F, Function.comp]; rw [intEquiv_inr, if_neg (by omega)]
    rw [h0]; exact summable_zero

lemma summable_int_ite_neg (g : ℤ → ℝ) (hg : Summable (fun k : ℕ => g (-(k : ℤ) - 1))) :
    Summable (fun j : ℤ => if j < 0 then g j else 0) := by
  rw [← intEquiv.summable_iff]
  let F : ℕ ⊕ ℕ → ℝ := fun x => if intEquiv x < 0 then g (intEquiv x) else 0
  refine Summable.sum F ?_ ?_
  · have h0 : F ∘ Sum.inl = fun _ => 0 := by
      ext k; dsimp [F, Function.comp]; rw [intEquiv_inl, if_neg (by omega)]
    rw [h0]; exact summable_zero
  · refine hg.congr fun k => ?_
    dsimp [F, Function.comp]
    rw [intEquiv_inr, if_pos (by omega)]

noncomputable def TnegOp (f : E) (hf1 : ∀ᵐ t ∂μ1, ‖(f : T1 → ℂ) t‖ = 1) : E →L[ℂ] E :=
  (1 - hardyP) ∘L lieToCLM (mulUnitEquiv f hf1) ∘L hardyP

noncomputable def TposOp (f : E) (hf1 : ∀ᵐ t ∂μ1, ‖(f : T1 → ℂ) t‖ = 1) : E →L[ℂ] E :=
  hardyP ∘L lieToCLM (mulUnitEquiv f hf1) ∘L (1 - hardyP)

lemma Tneg_norm_sq (a : ℤ → ℂ)
    (f : E) (hf_repr : ∀ n : ℤ, fb.repr f n = a n) (hf1 : ∀ᵐ t ∂μ1, ‖(f : T1 → ℂ) t‖ = 1) (j : ℤ) :
    ‖TnegOp f hf1 (fb j)‖ ^ 2 =
      if 0 ≤ j then ∑' k : ℕ, ‖a (-(k : ℤ) - 1 - j)‖ ^ 2 else 0 := by
  let U : E ≃ₗᵢ[ℂ] E := mulUnitEquiv f hf1
  have hPsymm' : ∀ x y : E, inner ℂ (hardyP x) y = inner ℂ x (hardyP y) := hardyP_isSymmetric
  by_cases hj : 0 ≤ j
  · simp only [hj, ite_true]
    rw [← tsum_inner_sq_eq_norm_sq fb (TnegOp f hf1 (fb j))]
    have hcoeff : ∀ k : ℤ, ‖inner ℂ (fb k) (TnegOp f hf1 (fb j))‖ ^ 2 =
        if k < 0 then ‖a (k - j)‖ ^ 2 else 0 := by
      intro k
      have hPfb : hardyP (fb j) = fb j := by simp [hardyP_fb, hj]
      have h1P : inner ℂ (fb k) ((1 - hardyP) (U (fb j))) =
          if k < 0 then a (k - j) else 0 := by
        change inner ℂ (fb k) (U (fb j) - hardyP (U (fb j))) = _
        rw [inner_sub_right, ← hPsymm' (fb k) (U (fb j)), hardyP_fb]
        by_cases hk : k < 0
        · have hk' : ¬ (0 ≤ k) := by omega
          simp only [hk, hk', ite_true, ite_false, inner_zero_left, sub_zero]
          rw [inner_fb_mulUnit, hf_repr]
        · have hk' : 0 ≤ k := by omega
          simp only [hk, hk', ite_true, ite_false, sub_self]
      have hTapp : TnegOp f hf1 (fb j) = (1 - hardyP) (U (hardyP (fb j))) := rfl
      rw [hTapp, hPfb, h1P]
      split_ifs <;> simp
    simp_rw [hcoeff]
    have hsum_all := (parseval_norm_sq fb (TnegOp f hf1 (fb j))).summable
    simp_rw [hcoeff] at hsum_all
    rw [tsum_int_split _ hsum_all]
    have hl : (∑' k : ℕ, if (k : ℤ) < 0 then ‖a ((k : ℤ) - j)‖ ^ 2 else 0) = 0 := by
      have h0 : (fun k : ℕ => if (k : ℤ) < 0 then ‖a ((k : ℤ) - j)‖ ^ 2 else 0) = fun _ => 0 := by
        ext k; rw [if_neg (by omega)]
      rw [h0, tsum_zero]
    rw [hl, zero_add]
    refine tsum_congr fun k => by rw [if_pos (by omega)]
  · simp only [hj, ite_false]
    have hPfb : hardyP (fb j) = 0 := by simp [hardyP_fb, hj]
    have hTapp : TnegOp f hf1 (fb j) = (1 - hardyP) (U (hardyP (fb j))) := rfl
    rw [hTapp, hPfb, map_zero, map_zero, norm_zero, zero_pow two_ne_zero]

lemma tsum_nat_nat_swap (f : ℕ → ℕ → ℝ) (hf : Summable (fun p : ℕ × ℕ => f p.1 p.2)) :
    Summable (fun j : ℕ => ∑' k : ℕ, f k j) ∧
      (∑' j : ℕ, ∑' k : ℕ, f k j) = ∑' p : ℕ × ℕ, f p.1 p.2 := by
  have hswap : Summable (fun p : ℕ × ℕ => f p.2 p.1) :=
    hf.comp_injective Prod.swap_injective
  refine ⟨hswap.prod, ?_⟩
  have hrow : ∀ j : ℕ, Summable (fun k : ℕ => f k j) := fun j =>
    hswap.comp_injective (Prod.mk_right_injective j)
  rw [← Summable.tsum_prod' hswap hrow]
  exact Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) (fun p : ℕ × ℕ => f p.1 p.2)

lemma Tneg_hs_eval (a : ℤ → ℂ) (h1 : Summable (fun n : ℤ => |(n : ℝ)| * ‖a n‖ ^ 2))
    (f : E) (hf_repr : ∀ n : ℤ, fb.repr f n = a n) (hf1 : ∀ᵐ t ∂μ1, ‖(f : T1 → ℂ) t‖ = 1) :
    Summable (fun j : ℤ => ‖TnegOp f hf1 (fb j)‖ ^ 2) ∧
      (∑' j : ℤ, ‖TnegOp f hf1 (fb j)‖ ^ 2) =
        ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖a (-((m + 1 : ℕ) : ℤ))‖ ^ 2 := by
  simp_rw [Tneg_norm_sq a f hf_repr hf1]
  obtain ⟨hw_sum, hw_eq⟩ := sum_neg_wedge a h1
  obtain ⟨hsum_nat, htsum_nat⟩ :=
    tsum_nat_nat_swap (fun k j : ℕ => ‖a (-(k : ℤ) - 1 - (j : ℤ))‖ ^ 2) hw_sum
  have hsum_z : Summable (fun j : ℤ => if 0 ≤ j then ∑' k : ℕ, ‖a (-(k : ℤ) - 1 - j)‖ ^ 2 else 0) :=
    summable_int_ite_nonneg (fun j => ∑' k : ℕ, ‖a (-(k : ℤ) - 1 - j)‖ ^ 2) hsum_nat
  refine ⟨hsum_z, ?_⟩
  rw [tsum_int_split _ hsum_z]
  have hr : (∑' j : ℕ, if 0 ≤ -(j : ℤ) - 1 then ∑' k : ℕ, ‖a (-(k : ℤ) - 1 - (-(j : ℤ) - 1))‖ ^ 2 else 0) = 0 := by
    have h0 : (fun j : ℕ => if 0 ≤ -(j : ℤ) - 1 then ∑' k : ℕ, ‖a (-(k : ℤ) - 1 - (-(j : ℤ) - 1))‖ ^ 2 else 0) = fun _ => 0 := by
      ext j; rw [if_neg (by omega)]
    rw [h0, tsum_zero]
  rw [hr, add_zero]
  calc (∑' j : ℕ, if 0 ≤ (j : ℤ) then ∑' k : ℕ, ‖a (-(k : ℤ) - 1 - (j : ℤ))‖ ^ 2 else 0)
      = ∑' j : ℕ, ∑' k : ℕ, ‖a (-(k : ℤ) - 1 - (j : ℤ))‖ ^ 2 :=
        tsum_congr fun j => if_pos (by omega)
    _ = ∑' p : ℕ × ℕ, ‖a (-(p.1 : ℤ) - 1 - (p.2 : ℤ))‖ ^ 2 := htsum_nat
    _ = ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖a (-((m + 1 : ℕ) : ℤ))‖ ^ 2 := hw_eq

lemma Tpos_norm_sq (a : ℤ → ℂ)
    (f : E) (hf_repr : ∀ n : ℤ, fb.repr f n = a n) (hf1 : ∀ᵐ t ∂μ1, ‖(f : T1 → ℂ) t‖ = 1) (j : ℤ) :
    ‖TposOp f hf1 (fb j)‖ ^ 2 =
      if j < 0 then ∑' k : ℕ, ‖a ((k : ℤ) - j)‖ ^ 2 else 0 := by
  let U : E ≃ₗᵢ[ℂ] E := mulUnitEquiv f hf1
  have hPsymm' : ∀ x y : E, inner ℂ (hardyP x) y = inner ℂ x (hardyP y) := hardyP_isSymmetric
  by_cases hj : j < 0
  · simp only [hj, ite_true]
    rw [← tsum_inner_sq_eq_norm_sq fb (TposOp f hf1 (fb j))]
    have hcoeff : ∀ k : ℤ, ‖inner ℂ (fb k) (TposOp f hf1 (fb j))‖ ^ 2 =
        if 0 ≤ k then ‖a (k - j)‖ ^ 2 else 0 := by
      intro k
      have h1Pfb : (1 - hardyP) (fb j) = fb j := by
        simp [hardyP_fb, show ¬ (0 ≤ j) by omega]
      have hP' : inner ℂ (fb k) (hardyP (U (fb j))) =
          if 0 ≤ k then a (k - j) else 0 := by
        rw [← hPsymm' (fb k) (U (fb j)), hardyP_fb]
        split_ifs with hk
        · rw [inner_fb_mulUnit, hf_repr]
        · simp
      have hTapp : TposOp f hf1 (fb j) = hardyP (U ((1 - hardyP) (fb j))) := rfl
      rw [hTapp, h1Pfb, hP']
      split_ifs <;> simp
    simp_rw [hcoeff]
    have hsum_all := (parseval_norm_sq fb (TposOp f hf1 (fb j))).summable
    simp_rw [hcoeff] at hsum_all
    rw [tsum_int_split _ hsum_all]
    have hr : (∑' k : ℕ, if 0 ≤ -(k : ℤ) - 1 then ‖a (-(k : ℤ) - 1 - j)‖ ^ 2 else 0) = 0 := by
      have h0 : (fun k : ℕ => if 0 ≤ -(k : ℤ) - 1 then ‖a (-(k : ℤ) - 1 - j)‖ ^ 2 else 0) = fun _ => 0 := by
        ext k; rw [if_neg (by omega)]
      rw [h0, tsum_zero]
    rw [hr, add_zero]
    refine tsum_congr fun k => by rw [if_pos (by omega)]
  · simp only [hj, ite_false]
    have h1Pfb : (1 - hardyP) (fb j) = 0 := by
      simp [hardyP_fb, show 0 ≤ j by omega]
    have hTapp : TposOp f hf1 (fb j) = hardyP (U ((1 - hardyP) (fb j))) := rfl
    rw [hTapp, h1Pfb, map_zero, map_zero, norm_zero, zero_pow two_ne_zero]

lemma Tpos_hs_eval (a : ℤ → ℂ) (h1 : Summable (fun n : ℤ => |(n : ℝ)| * ‖a n‖ ^ 2))
    (f : E) (hf_repr : ∀ n : ℤ, fb.repr f n = a n) (hf1 : ∀ᵐ t ∂μ1, ‖(f : T1 → ℂ) t‖ = 1) :
    Summable (fun j : ℤ => ‖TposOp f hf1 (fb j)‖ ^ 2) ∧
      (∑' j : ℤ, ‖TposOp f hf1 (fb j)‖ ^ 2) =
        ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖a ((m + 1 : ℕ) : ℤ)‖ ^ 2 := by
  simp_rw [Tpos_norm_sq a f hf_repr hf1]
  obtain ⟨hw_sum, hw_eq⟩ := sum_pos_wedge a h1
  obtain ⟨hsum_nat, htsum_nat⟩ :=
    tsum_nat_nat_swap (fun k j : ℕ => ‖a ((k : ℤ) + (j : ℤ) + 1)‖ ^ 2) hw_sum
  have hsum_nat' : Summable (fun j : ℕ => ∑' k : ℕ, ‖a ((k : ℤ) - (-(j : ℤ) - 1))‖ ^ 2) :=
    hsum_nat.congr fun j => tsum_congr fun k => by
      have hz : (k : ℤ) + (j : ℤ) + 1 = (k : ℤ) - (-(j : ℤ) - 1) := by ring
      rw [hz]
  have hsum_z : Summable (fun j : ℤ => if j < 0 then ∑' k : ℕ, ‖a ((k : ℤ) - j)‖ ^ 2 else 0) :=
    summable_int_ite_neg (fun j => ∑' k : ℕ, ‖a ((k : ℤ) - j)‖ ^ 2) hsum_nat'
  refine ⟨hsum_z, ?_⟩
  rw [tsum_int_split _ hsum_z]
  have hl : (∑' j : ℕ, if (j : ℤ) < 0 then ∑' k : ℕ, ‖a ((k : ℤ) - (j : ℤ))‖ ^ 2 else 0) = 0 := by
    have h0 : (fun j : ℕ => if (j : ℤ) < 0 then ∑' k : ℕ, ‖a ((k : ℤ) - (j : ℤ))‖ ^ 2 else 0) = fun _ => 0 := by
      ext j; rw [if_neg (by omega)]
    rw [h0, tsum_zero]
  rw [hl, zero_add]
  calc (∑' j : ℕ, if -(j : ℤ) - 1 < 0 then ∑' k : ℕ, ‖a ((k : ℤ) - (-(j : ℤ) - 1))‖ ^ 2 else 0)
      = ∑' j : ℕ, ∑' k : ℕ, ‖a ((k : ℤ) + (j : ℤ) + 1)‖ ^ 2 := by
        refine tsum_congr fun j => ?_
        rw [if_pos (by omega)]
        refine tsum_congr fun k => by
          have hz : (k : ℤ) - (-(j : ℤ) - 1) = (k : ℤ) + (j : ℤ) + 1 := by ring
          rw [hz]
    _ = ∑' p : ℕ × ℕ, ‖a ((p.1 : ℤ) + (p.2 : ℤ) + 1)‖ ^ 2 := htsum_nat
    _ = ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖a ((m + 1 : ℕ) : ℤ)‖ ^ 2 := hw_eq

-- Main theorem proof
theorem main_proof (a : ℤ → ℂ)
    (h1 : Summable (fun n : ℤ => |(n : ℝ)| * ‖a n‖ ^ 2))
    (h2 : ∀ k : ℤ, ∑' n : ℤ, a n * conj (a (n + k)) = if k = 0 then 1 else 0) :
    ∃ m : ℤ, HasSum (fun n : ℤ => (n : ℝ) * ‖a n‖ ^ 2) (m : ℝ) := by
  obtain ⟨f, hf_repr, hf1⟩ := exists_unit_symbol a h1 h2
  let U : E ≃ₗᵢ[ℂ] E := mulUnitEquiv f hf1
  let P : E →L[ℂ] E := hardyP
  let Q : E →L[ℂ] E := lieToCLM U ∘L P ∘L lieToCLM U.symm
  let A : E →L[ℂ] E := P - Q
  let B : E →L[ℂ] E := 1 - P - Q
  -- Basic projection identities
  have hP2 : P * P = P := hardyP_idem
  have hPsymm : P.IsSymmetric := hardyP_isSymmetric
  have hPsymm' : ∀ x y : E, inner ℂ (P x) y = inner ℂ x (P y) := hPsymm
  have hU_adj : ∀ x y : E, inner ℂ x (U y) = inner ℂ (U.symm x) y := fun x y => by
    rw [← U.inner_map_map (U.symm x) y, U.apply_symm_apply]
  have hQ2 : Q * Q = Q := by
    refine ContinuousLinearMap.ext fun x => ?_
    change U (P (U.symm (U (P (U.symm x))))) = U (P (U.symm x))
    rw [U.symm_apply_apply]
    have := congrArg (fun T : E →L[ℂ] E => T (U.symm x)) hP2
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [this]
  have hQsymm : Q.IsSymmetric := fun x y => by
    change inner ℂ (U (P (U.symm x))) y = inner ℂ x (U (P (U.symm y)))
    rw [hU_adj, ← hPsymm', ← U.inner_map_map (P (U.symm x)) (U.symm y), U.apply_symm_apply]
  have hQsymm' : ∀ x y : E, inner ℂ (Q x) y = inner ℂ x (Q y) := hQsymm
  have hAsymm : A.IsSymmetric := fun x y => by
    change inner ℂ (P x - Q x) y = inner ℂ x (P y - Q y)
    rw [inner_sub_left, inner_sub_right, hPsymm' x y, hQsymm' x y]
  have hAsymm' : ∀ x y : E, inner ℂ (A x) y = inner ℂ x (A y) := hAsymm
  have hAB : A * B = -(B * A) := by
    have hP2' : P * P = P := hP2
    have hQ2' : Q * Q = Q := hQ2
    dsimp only [A, B]
    have h1' : (P - Q) * (1 - P - Q) = Q * P - P * Q := by
      simp only [mul_sub, sub_mul, mul_one, hP2', hQ2']; abel
    have h2' : (1 - P - Q) * (P - Q) = P * Q - Q * P := by
      simp only [mul_sub, sub_mul, one_mul, hP2', hQ2']; abel
    rw [h1', h2']; abel
  have hA2B2 : A * A + B * B = 1 := by
    dsimp only [A, B]
    simp only [mul_sub, sub_mul, mul_one, one_mul, hP2, hQ2]
    abel
  -- Compute HS norm squared of (1 - P) U P and P U (1 - P) in basis fb
  let Tpos : E →L[ℂ] E := TposOp f hf1
  let Tneg : E →L[ℂ] E := TnegOp f hf1
  have hTneg_hs := Tneg_hs_eval a h1 f hf_repr hf1
  have hTpos_hs := Tpos_hs_eval a h1 f hf_repr hf1
  -- Relate P A and Q A to Tpos and Tneg via unitary basis U ∘ fb!
  let fbU : HilbertBasis ℤ ℂ E := HilbertBasis.ofRepr (U.symm.trans fb.repr)
  have hfbU_apply : ∀ j : ℤ, fbU j = U (fb j) := fun j => rfl
  have hPA_eq : ∀ j : ℤ, ‖(P * A) (fbU j)‖ ^ 2 = ‖Tpos (fb j)‖ ^ 2 := fun j => by
    rw [hfbU_apply]
    have h1' : (P * A) (U (fb j)) = Tpos (fb j) := by
      change P (P (U (fb j)) - U (P (U.symm (U (fb j))))) = P (U (fb j - P (fb j)))
      rw [U.symm_apply_apply, map_sub, map_sub, map_sub]
      have hPP := congrArg (fun T : E →L[ℂ] E => T (U (fb j))) hP2
      simp only [ContinuousLinearMap.mul_apply] at hPP
      rw [hPP]
    rw [h1']
  have hAQ_eq : ∀ j : ℤ, ‖(A * Q) (fbU j)‖ ^ 2 = ‖Tneg (fb j)‖ ^ 2 := fun j => by
    rw [hfbU_apply]
    have h1' : (A * Q) (U (fb j)) = -Tneg (fb j) := by
      change P (U (P (U.symm (U (fb j))))) - U (P (U.symm (U (P (U.symm (U (fb j))))))) =
        -(U (P (fb j)) - P (U (P (fb j))))
      rw [U.symm_apply_apply, U.symm_apply_apply]
      have hPP := congrArg (fun T : E →L[ℂ] E => T (fb j)) hP2
      simp only [ContinuousLinearMap.mul_apply] at hPP
      rw [hPP, neg_sub]
    rw [h1', norm_neg]
  have h1PA_eq : ∀ j : ℤ, ‖((1 - P) * A) (fbU j)‖ ^ 2 = ‖Tneg (fb j)‖ ^ 2 := fun j => by
    rw [hfbU_apply]
    have h1' : ((1 - P) * A) (U (fb j)) = -Tneg (fb j) := by
      change (P (U (fb j)) - U (P (U.symm (U (fb j))))) -
          P (P (U (fb j)) - U (P (U.symm (U (fb j))))) =
        -(U (P (fb j)) - P (U (P (fb j))))
      rw [U.symm_apply_apply, map_sub]
      have hPP := congrArg (fun T : E →L[ℂ] E => T (U (fb j))) hP2
      simp only [ContinuousLinearMap.mul_apply] at hPP
      rw [hPP]
      abel
    rw [h1', norm_neg]
  -- A is Hilbert-Schmidt on fbU, hence compact
  have hPA_hs : Summable (fun j : ℤ => ‖(P * A) (fbU j)‖ ^ 2) := by
    simpa only [hPA_eq] using hTpos_hs.1
  have hAQ_hs : Summable (fun j : ℤ => ‖(A * Q) (fbU j)‖ ^ 2) := by
    simpa only [hAQ_eq] using hTneg_hs.1
  have hA_hs : Summable (fun j : ℤ => ‖A (fbU j)‖ ^ 2) := by
    refine ((hTpos_hs.1.add hTneg_hs.1).mul_left 2).of_nonneg_of_le (fun _ => sq_nonneg _) fun j => ?_
    have hsplit : A (fbU j) = (P * A) (fbU j) + ((1 - P) * A) (fbU j) := by
      change A (fbU j) = P (A (fbU j)) + (A (fbU j) - P (A (fbU j)))
      abel
    have htri : ‖A (fbU j)‖ ≤ ‖(P * A) (fbU j)‖ + ‖((1 - P) * A) (fbU j)‖ := by
      rw [hsplit]; exact norm_add_le _ _
    have hsq : ‖A (fbU j)‖ ^ 2 ≤ 2 * (‖(P * A) (fbU j)‖ ^ 2 + ‖((1 - P) * A) (fbU j)‖ ^ 2) := by
      nlinarith [sq_nonneg (‖(P * A) (fbU j)‖ - ‖((1 - P) * A) (fbU j)‖), norm_nonneg (A (fbU j))]
    rw [hPA_eq j, h1PA_eq j] at hsq
    exact hsq
  have hA_compact : IsCompactOperator A := isCompactOperator_of_hs fbU A hA_hs
  -- Build a HilbertBasis of eigenvectors of A
  let eig : ℂ → Submodule ℂ E := fun μ => Module.End.eigenspace (A : Module.End ℂ E) μ
  have heig_closed : ∀ μ : ℂ, IsClosed (eig μ : Set E) := fun μ => by
    have hpre : (eig μ : Set E) = (A - μ • ContinuousLinearMap.id ℂ E) ⁻¹' {0} := by
      ext x
      simp [eig, sub_eq_zero]
    rw [hpre]
    exact isClosed_singleton.preimage (A - μ • ContinuousLinearMap.id ℂ E).continuous
  have : CompleteSpace (eig 0) := (heig_closed 0).completeSpace_coe
  obtain ⟨w0, b0, _⟩ := exists_hilbertBasis ℂ (eig 0)
  let d : ℂ → ℕ := fun μ => Module.finrank ℂ (eig μ)
  let bnz : ∀ μ : ℂ, μ ≠ 0 → OrthonormalBasis (Fin (d μ)) ℂ (eig μ) := fun μ hμ => by
    have : FiniteDimensional ℂ (eig μ) := A.finite_dimensional_eigenspace hA_compact μ hμ
    exact stdOrthonormalBasis ℂ (eig μ)
  let ι := (w0 : Type) ⊕ (Σ μ : {μ : ℂ // μ ≠ 0}, Fin (d μ.1))
  let vFun : ι → E := fun
    | Sum.inl i => ((b0 i : eig 0) : E)
    | Sum.inr ⟨⟨μ, hμ⟩, i⟩ => ((bnz μ hμ i : eig μ) : E)
  have hv_ortho : Orthonormal ℂ vFun := by
    classical
    rw [orthonormal_iff_ite]
    intro x y
    rcases x with i | ⟨⟨μ, hμ⟩, i⟩ <;> rcases y with j | ⟨⟨ν, hν⟩, j⟩
    · dsimp only [vFun]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        have := orthonormal_iff_ite.mp b0.orthonormal i i
        simpa using this
      · have hne : (Sum.inl i : ι) ≠ Sum.inl j := fun h => hij (Sum.inl.inj h)
        simp only [hne, ite_false]
        have := orthonormal_iff_ite.mp b0.orthonormal i j
        simpa [hij] using this
    · simp only [vFun, reduceCtorEq, ite_false]
      exact hAsymm.orthogonalFamily_eigenspaces (Ne.symm hν) (b0 i) (bnz ν hν j)
    · simp only [vFun, reduceCtorEq, ite_false]
      exact hAsymm.orthogonalFamily_eigenspaces hμ (bnz μ hμ i) (b0 j)
    · dsimp only [vFun]
      by_cases hμν : μ = ν
      · subst hμν
        by_cases hij : i = j
        · subst hij
          simp only [ite_true]
          have h1' := orthonormal_iff_ite.mp (bnz μ hμ).orthonormal i i
          rw [if_pos rfl] at h1'
          exact h1'
        · have hne : (Sum.inr ⟨⟨μ, hμ⟩, i⟩ : ι) ≠ Sum.inr ⟨⟨μ, hν⟩, j⟩ := by
            intro h
            have h1 := Sum.inr.inj h
            have h2 := eq_of_heq (Sigma.mk.inj h1).2
            exact hij h2
          simp only [hne, ite_false]
          have h0' := orthonormal_iff_ite.mp (bnz μ hμ).orthonormal i j
          rw [if_neg hij] at h0'
          exact h0'
      · have hne : (Sum.inr ⟨⟨μ, hμ⟩, i⟩ : ι) ≠ Sum.inr ⟨⟨ν, hν⟩, j⟩ := by
          intro h; exact hμν (congrArg (fun c => c.1.1) (Sum.inr.inj h))
        simp only [hne, ite_false]
        exact hAsymm.orthogonalFamily_eigenspaces hμν (bnz μ hμ i) (bnz ν hν j)
  have hv_orth_bot : (Submodule.span ℂ (Set.range vFun))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx_eig : x ∈ (⨆ μ : ℂ, eig μ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      let K : Submodule ℂ E := (Submodule.span ℂ {x})ᗮ
      have hle : (⨆ μ : ℂ, eig μ) ≤ K := by
        rw [iSup_le_iff]
        intro μ y hy
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        by_cases hμ : μ = 0
        · subst hμ
          let y0 : eig 0 := ⟨y, hy⟩
          have hhas := b0.hasSum_repr y0
          let φ : eig 0 →L[ℂ] ℂ :=
            (InnerProductSpace.toDual ℂ E x).comp (eig 0).subtypeL
          have hφ := hhas.map φ φ.continuous
          have hzero : ∀ i : w0, φ (b0.repr y0 i • b0 i) = 0 := fun i => by
            rw [map_smul]
            have hmem : vFun (Sum.inl i) ∈ Submodule.span ℂ (Set.range vFun) :=
              Submodule.subset_span ⟨Sum.inl i, rfl⟩
            have h0 : inner ℂ (vFun (Sum.inl i)) x = 0 :=
              (Submodule.mem_orthogonal _ _).mp hx _ hmem
            have h0' : inner ℂ x (vFun (Sum.inl i)) = 0 := by
              rw [← inner_conj_symm, h0, map_zero]
            simp [φ, vFun, h0']
          have hsum0 : HasSum (fun _ : w0 => (0 : ℂ)) (φ y0) := by
            simpa only [Function.comp_def, hzero] using hφ
          have hφy0 : φ y0 = 0 := hsum0.unique hasSum_zero
          have hixy : inner ℂ x y = 0 := hφy0
          rw [← inner_conj_symm, hixy, map_zero]
        · let yμ : eig μ := ⟨y, hy⟩
          have hsum := (bnz μ hμ).sum_repr' yμ
          have hy_mem : y ∈ Submodule.span ℂ (Set.range vFun) := by
            have hval : y = ∑ i : Fin (d μ), inner ℂ (bnz μ hμ i) yμ • vFun (Sum.inr ⟨⟨μ, hμ⟩, i⟩) := by
              have := congrArg Subtype.val hsum
              simpa [vFun, Submodule.coe_sum] using this.symm
            rw [hval]
            refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
            exact Submodule.subset_span ⟨Sum.inr ⟨⟨μ, hμ⟩, i⟩, rfl⟩
          exact (Submodule.mem_orthogonal _ _).mp hx y hy_mem
      have hzK := hle hz
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hzK
    have hbot := A.orthogonalComplement_iSup_eigenspaces_eq_bot hA_compact hAsymm
    rw [hbot] at hx_eig
    exact hx_eig
  let v : HilbertBasis ι ℂ E := HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_orth_bot
  have hv_apply : ∀ x : ι, v x = vFun x := fun x =>
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho hv_orth_bot) x
  -- Adjoint relations for P * A and A * Q
  have hadj_PA : ∀ x y : E, inner ℂ x ((P * A) y) = inner ℂ ((A * P) x) y := fun x y => by
    change inner ℂ x (P (A y)) = inner ℂ (A (P x)) y
    rw [← hPsymm', ← hAsymm']
  have hadj_AQ : ∀ x y : E, inner ℂ x ((A * Q) y) = inner ℂ ((Q * A) x) y := fun x y => by
    change inner ℂ x (A (Q y)) = inner ℂ (Q (A x)) y
    rw [← hAsymm', ← hQsymm']
  have hPA_v := hs_basis_invariance fbU v (P * A) (A * P) hadj_PA hPA_hs
  have hQA_v := hs_adjoint_eq_real fbU v (A * Q) (Q * A) hadj_AQ hAQ_hs
  -- Compute ‖(P * A) (v x)‖^2 - ‖(Q * A) (v x)‖^2 on each basis vector v x
  have hdiff_v : ∀ x : ι, ‖(P * A) (v x)‖ ^ 2 - ‖(Q * A) (v x)‖ ^ 2 =
      match x with
      | Sum.inl _ => 0
      | Sum.inr ⟨⟨μ, _⟩, _⟩ => μ.re ^ 3 := by
    intro x
    rw [hv_apply]
    rcases x with i | ⟨⟨μ, hμ⟩, i⟩
    · have hA0 : A (vFun (Sum.inl i)) = 0 := by
        have hm := (b0 i).2
        rw [Module.End.mem_eigenspace_iff] at hm
        simpa [vFun] using hm
      change ‖P (A (vFun (Sum.inl i)))‖ ^ 2 - ‖Q (A (vFun (Sum.inl i)))‖ ^ 2 = 0
      simp [hA0]
    · have hAμ : A (vFun (Sum.inr ⟨⟨μ, hμ⟩, i⟩)) = μ • vFun (Sum.inr ⟨⟨μ, hμ⟩, i⟩) := by
        have hm := (bnz μ hμ i).2
        rw [Module.End.mem_eigenspace_iff] at hm
        simpa [vFun] using hm
      set u : E := vFun (Sum.inr ⟨⟨μ, hμ⟩, i⟩)
      have hu_norm : ‖u‖ = 1 := (bnz μ hμ).orthonormal.1 i
      have hinner_uu : inner ℂ u u = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hu_norm]; simp
      have hμ_conj : conj μ = μ := by
        have h1' : inner ℂ u (A u) = μ := by
          rw [hAμ, inner_smul_right, hinner_uu, mul_one]
        have h2' : inner ℂ (A u) u = conj μ := by
          rw [hAμ, inner_smul_left, hinner_uu, mul_one]
        rw [← h2', hAsymm' u u, h1']
      have hμ_im : μ.im = 0 := by
        have := congrArg Complex.im hμ_conj
        simp at this
        linarith
      have hμ_norm_sq : ‖μ‖ ^ 2 = μ.re ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hμ_im]; ring
      have hPnorm : ‖P u‖ ^ 2 = (inner ℂ u (P u)).re := by
        have h1' : ((‖P u‖ ^ 2 : ℝ) : ℂ) = inner ℂ (P u) (P u) := by
          simpa [Complex.ofReal_pow] using (inner_self_eq_norm_sq_to_K (P u)).symm
        have h2' : inner ℂ (P u) (P u) = inner ℂ u (P u) := by
          rw [hPsymm' u (P u)]
          have hPP := congrArg (fun T : E →L[ℂ] E => T u) hP2
          simp only [ContinuousLinearMap.mul_apply] at hPP
          rw [hPP]
        have hre := congrArg Complex.re (h1'.trans h2')
        rw [Complex.ofReal_re] at hre
        exact hre
      have hQnorm : ‖Q u‖ ^ 2 = (inner ℂ u (Q u)).re := by
        have h1' : ((‖Q u‖ ^ 2 : ℝ) : ℂ) = inner ℂ (Q u) (Q u) := by
          simpa [Complex.ofReal_pow] using (inner_self_eq_norm_sq_to_K (Q u)).symm
        have h2' : inner ℂ (Q u) (Q u) = inner ℂ u (Q u) := by
          rw [hQsymm' u (Q u)]
          have hQQ := congrArg (fun T : E →L[ℂ] E => T u) hQ2
          simp only [ContinuousLinearMap.mul_apply] at hQQ
          rw [hQQ]
        have hre := congrArg Complex.re (h1'.trans h2')
        rw [Complex.ofReal_re] at hre
        exact hre
      have hPAu : ‖(P * A) u‖ ^ 2 = μ.re ^ 2 * ‖P u‖ ^ 2 := by
        change ‖P (A u)‖ ^ 2 = _
        rw [hAμ, map_smul, norm_smul, mul_pow, hμ_norm_sq]
      have hQAu : ‖(Q * A) u‖ ^ 2 = μ.re ^ 2 * ‖Q u‖ ^ 2 := by
        change ‖Q (A u)‖ ^ 2 = _
        rw [hAμ, map_smul, norm_smul, mul_pow, hμ_norm_sq]
      have hPQ_re : ‖P u‖ ^ 2 - ‖Q u‖ ^ 2 = μ.re := by
        rw [hPnorm, hQnorm, ← Complex.sub_re, ← inner_sub_right]
        have hAu : P u - Q u = A u := rfl
        rw [hAu, hAμ, inner_smul_right, hinner_uu, mul_one]
      rw [hPAu, hQAu]
      calc μ.re ^ 2 * ‖P u‖ ^ 2 - μ.re ^ 2 * ‖Q u‖ ^ 2
          = μ.re ^ 2 * (‖P u‖ ^ 2 - ‖Q u‖ ^ 2) := by ring
        _ = μ.re ^ 2 * μ.re := by rw [hPQ_re]
        _ = μ.re ^ 3 := by ring
  -- Total difference equals ∑' μ ≠ 0, d(μ) * μ.re^3
  have hdiff_sum : Summable (fun x : ι => ‖(P * A) (v x)‖ ^ 2 - ‖(Q * A) (v x)‖ ^ 2) :=
    hPA_v.1.sub hQA_v.1
  have hdiff_tsum :
      (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖a ((m + 1 : ℕ) : ℤ)‖ ^ 2) -
      (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖a (-((m + 1 : ℕ) : ℤ))‖ ^ 2) =
      ∑' μ : {μ : ℂ // μ ≠ 0}, (d μ.1 : ℝ) * μ.1.re ^ 3 := by
    have hL1 : (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖a ((m + 1 : ℕ) : ℤ)‖ ^ 2) =
        ∑' x : ι, ‖(P * A) (v x)‖ ^ 2 := by
      rw [← hTpos_hs.2, ← hPA_v.2]
      exact tsum_congr fun j => (hPA_eq j).symm
    have hL2 : (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖a (-((m + 1 : ℕ) : ℤ))‖ ^ 2) =
        ∑' x : ι, ‖(Q * A) (v x)‖ ^ 2 := by
      rw [← hTneg_hs.2, ← hQA_v.2]
      exact tsum_congr fun j => (hAQ_eq j).symm
    rw [hL1, hL2, ← hPA_v.1.tsum_sub hQA_v.1]
    simp_rw [hdiff_v]
    have hsum_inr : Summable (fun c : (Σ μ : {μ : ℂ // μ ≠ 0}, Fin (d μ.1)) => c.1.1.re ^ 3) := by
      have := hdiff_sum.comp_injective Sum.inr_injective
      simpa only [Function.comp_def, hdiff_v] using this
    have hsplit_zero : (∑' x : ι, match x with | Sum.inl _ => (0 : ℝ) | Sum.inr ⟨⟨μ, _⟩, _⟩ => μ.re ^ 3) =
        ∑' c : (Σ μ : {μ : ℂ // μ ≠ 0}, Fin (d μ.1)), c.1.1.re ^ 3 := by
      have h1' := tsum_sum_zero_left (α := (w0 : Type))
        (fun c : (Σ μ : {μ : ℂ // μ ≠ 0}, Fin (d μ.1)) => c.1.1.re ^ 3) hsum_inr
      convert h1' using 1
      refine tsum_congr fun x => ?_
      rcases x with i | ⟨⟨μ, hμ⟩, i⟩ <;> rfl
    refine hsplit_zero.trans ?_
    rw [Summable.tsum_sigma' (fun _ => summable_of_hasFiniteSupport (Set.toFinite _)) hsum_inr]
    refine tsum_congr fun μ => ?_
    rw [tsum_fintype]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- B conjugates eig μ to eig (-μ) for μ ≠ 1, -1, so d μ = d (-μ)!
  have hd_sym : ∀ μ : ℂ, μ ≠ 1 → μ ≠ -1 → d μ = d (-μ) := by
    intro μ h1' hm1
    have h1m : (1 : ℂ) - μ ^ 2 ≠ 0 := by
      intro h0
      have hsq : (μ - 1) * (μ + 1) = 0 := by linear_combination -h0
      rcases mul_eq_zero.mp hsq with h | h
      · exact h1' (sub_eq_zero.mp h)
      · exact hm1 (eq_neg_of_add_eq_zero_left h)
    have hB_map : ∀ ν : ℂ, ∀ x ∈ eig ν, B x ∈ eig (-ν) := by
      intro ν x hx
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      have hABx := congrArg (fun T : E →L[ℂ] E => T x) hAB
      change A (B x) = -(B (A x)) at hABx
      change A (B x) = (-ν) • B x
      rw [hABx, show A x = ν • x from hx, map_smul, neg_smul]
    have hB2_eig : ∀ ν : ℂ, ∀ x ∈ eig ν, B (B x) = (1 - ν ^ 2) • x := by
      intro ν x hx
      rw [Module.End.mem_eigenspace_iff] at hx
      have hAx : A x = ν • x := hx
      have hA2B2x := congrArg (fun T : E →L[ℂ] E => T x) hA2B2
      change A (A x) + B (B x) = x at hA2B2x
      have hA2x : A (A x) = (ν ^ 2) • x := by
        rw [hAx, map_smul, hAx, smul_smul, sq]
      rw [hA2x] at hA2B2x
      rw [sub_smul, one_smul]
      exact eq_sub_of_add_eq' hA2B2x
    let eB : eig μ ≃ₗ[ℂ] eig (-μ) :=
      { toFun := fun x => ⟨B x.1, hB_map μ x.1 x.2⟩
        invFun := fun y => ⟨(1 - μ ^ 2)⁻¹ • B y.1,
          Submodule.smul_mem _ _ (by simpa using hB_map (-μ) y.1 y.2)⟩
        map_add' := fun x y => by ext; simp
        map_smul' := fun c x => by ext; simp
        left_inv := fun x => by
          ext
          dsimp
          rw [hB2_eig μ x.1 x.2, smul_smul, inv_mul_cancel₀ h1m, one_smul]
        right_inv := fun y => by
          ext
          dsimp
          rw [map_smul, hB2_eig (-μ) y.1 y.2, neg_sq, smul_smul, inv_mul_cancel₀ h1m, one_smul] }
    exact eB.finrank_eq
  -- Cancel all terms μ ≠ 1, -1 via negation involution!
  let g : {μ : ℂ // μ ≠ 0} → ℝ := fun μ => (d μ.1 : ℝ) * μ.1.re ^ 3
  have hg_sum : Summable g := by
    have hsum_inr : Summable (fun c : (Σ μ : {μ : ℂ // μ ≠ 0}, Fin (d μ.1)) => c.1.1.re ^ 3) := by
      have := hdiff_sum.comp_injective Sum.inr_injective
      simpa only [Function.comp_def, hdiff_v] using this
    have hsig : Summable (fun μ : {μ : ℂ // μ ≠ 0} => ∑' _ : Fin (d μ.1), μ.1.re ^ 3) :=
      hsum_inr.sigma
    refine hsig.congr fun μ => ?_
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let p1 : {μ : ℂ // μ ≠ 0} := ⟨1, one_ne_zero⟩
  let pm1 : {μ : ℂ // μ ≠ 0} := ⟨-1, neg_ne_zero.mpr one_ne_zero⟩
  have hpne : p1 ≠ pm1 := by
    intro h
    have : (1 : ℂ) = -1 := congrArg Subtype.val h
    norm_num at this
  let g_end : {μ : ℂ // μ ≠ 0} → ℝ := fun μ => if μ = p1 ∨ μ = pm1 then g μ else 0
  let g_mid : {μ : ℂ // μ ≠ 0} → ℝ := fun μ => if μ = p1 ∨ μ = pm1 then 0 else g μ
  have hg_end_sum : Summable g_end := by
    refine summable_of_ne_finset_zero (s := {p1, pm1}) fun μ hμ => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hμ
    simp [g_end, hμ.1, hμ.2]
  have hg_mid_eq : g_mid = fun μ => g μ - g_end μ := by
    ext μ; dsimp [g_mid, g_end]; split_ifs <;> ring
  have hg_mid_sum : Summable g_mid := by
    rw [hg_mid_eq]; exact hg_sum.sub hg_end_sum
  have hg_end_tsum : (∑' μ, g_end μ) = (d 1 : ℝ) - (d (-1) : ℝ) := by
    rw [tsum_eq_sum (s := {p1, pm1}) fun μ hμ => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hμ
      simp [g_end, hμ.1, hμ.2]]
    rw [Finset.sum_pair hpne]
    simp [g_end, g, p1, pm1]
    ring
  let negE : {μ : ℂ // μ ≠ 0} ≃ {μ : ℂ // μ ≠ 0} :=
    { toFun := fun μ => ⟨-μ.1, neg_ne_zero.mpr μ.2⟩
      invFun := fun μ => ⟨-μ.1, neg_ne_zero.mpr μ.2⟩
      left_inv := fun μ => by ext; simp
      right_inv := fun μ => by ext; simp }
  have hg_mid_odd : ∀ μ : {μ : ℂ // μ ≠ 0}, g_mid (negE μ) = -g_mid μ := by
    intro μ
    by_cases h : μ = p1 ∨ μ = pm1
    · have h' : negE μ = p1 ∨ negE μ = pm1 := by
        rcases h with rfl | rfl
        · right; ext; simp [negE, p1, pm1]
        · left; ext; simp [negE, p1, pm1]
      simp [g_mid, h, h']
    · have h' : ¬ (negE μ = p1 ∨ negE μ = pm1) := by
        intro hc
        apply h
        rcases hc with hc | hc
        · right; ext; have := congrArg Subtype.val hc; dsimp [negE, p1, pm1] at this ⊢; linear_combination -this
        · left; ext; have := congrArg Subtype.val hc; dsimp [negE, p1, pm1] at this ⊢; linear_combination -this
      have hne1 : μ.1 ≠ 1 := fun h1' => h (Or.inl (Subtype.ext h1'))
      have hnem1 : μ.1 ≠ -1 := fun hm1' => h (Or.inr (Subtype.ext hm1'))
      simp only [g_mid, h, h', ite_false]
      simp only [g, negE, Equiv.coe_fn_mk]
      rw [← hd_sym μ.1 hne1 hnem1]
      simp only [Complex.neg_re]
      ring
  have hg_mid_tsum : (∑' μ, g_mid μ) = 0 := by
    have h1' : (∑' μ, g_mid μ) = ∑' μ, g_mid (negE μ) := (Equiv.tsum_eq negE g_mid).symm
    have h2' : (∑' μ, g_mid (negE μ)) = -(∑' μ, g_mid μ) := by
      simp_rw [hg_mid_odd, tsum_neg]
    linarith
  have hg_tsum : (∑' μ, g μ) = ((d 1 : ℤ) - (d (-1) : ℤ) : ℤ) := by
    have hadd : g = fun μ => g_end μ + g_mid μ := by
      ext μ; dsimp [g_end, g_mid]; split_ifs <;> ring
    rw [hadd, hg_end_sum.tsum_add hg_mid_sum, hg_end_tsum, hg_mid_tsum, add_zero]
    push_cast
    rfl
  refine ⟨(d 1 : ℤ) - (d (-1) : ℤ), ?_⟩
  have hhas := hasSum_int_eq_pos_sub_neg a h1
  rw [hdiff_tsum] at hhas
  simpa only [g, hg_tsum] using hhas

end

end MO255343Proof

theorem OMA.solution : type_of% @OMA.S_mo_255343.main :=
  MO255343Proof.main_proof
