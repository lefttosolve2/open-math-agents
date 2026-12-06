import OMAStatements.S_mo_269642
import Mathlib

/-!
# Proof of OMA.S_mo_269642.main

Establishes both parts of the exchangeable Gaussian bipartite adjacency theorem:
- Part 1 (`gaussian_doubleCenter`): Using `IsGaussian.memLp_id`, every matrix entry lies in `L^2(μ)`;
  expanding the variance of a 2x2 alternating block yields `0 <= τ`. Self-adjointness and
  zero row/column sums of `doubleCenter` show that for every linear functional `L`,
  `L ∘ doubleCenter` has mean `0` and variance `τ * ‖doubleCenter L‖₂²`, matching
  `independentLaw m n τ` on `charFunDual` via `IsGaussian.charFunDual_eq`, `charFun_gaussianReal`,
  and Fubini (`integral_fintype_prod_eq_prod`). `Measure.ext_of_charFunDual` concludes equality of laws.
- Part 2 (`doubleCenter_spectralCDF_bound`): `X - doubleCenter X` is a sum of row-constant and
  column-constant matrices (`rank ≤ 2`), so the symmetric perturbation
  `adjacency C D X - adjacency C D (doubleCenter X)` has rank at most `4`. Using `IsHermitian`
  spectral diagonalization (`spectral_theorem`, `eigenvectorBasis`) and subspace dimension
  counting on `ker (A - B)`, the spectral CDF jumps by at most `4 / (m + n)`.
-/

namespace OMA.P_mo_269642

open MeasureTheory ProbabilityTheory Matrix OMA.S_mo_269642
open scoped BigOperators InnerProductSpace ENNReal

local instance matrixMeasurable (m n : ℕ) : MeasurableSpace (Block m n) :=
  inferInstanceAs (MeasurableSpace (Fin m → Fin n → ℝ))

section Prelim

private def toBlock {m n : ℕ} (v : EuclideanSpace ℝ (Fin m × Fin n)) : Block m n :=
  fun i j => v (i, j)

private lemma vectorize_toBlock {m n : ℕ} (v : EuclideanSpace ℝ (Fin m × Fin n)) :
    vectorize (toBlock v) = v := by
  ext ij
  rfl

private lemma toBlock_vectorize {m n : ℕ} (X : Block m n) :
    toBlock (vectorize X) = X :=
  rfl

private lemma measurable_vectorize (m n : ℕ) :
    Measurable (vectorize (m := m) (n := n)) := by
  have h1 : Measurable (fun X : Block m n => fun ij : Fin m × Fin n => X ij.1 ij.2) :=
    measurable_pi_lambda _ fun ij =>
      (measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1)
  have h2 : Continuous (WithLp.linearEquiv 2 ℝ (Fin m × Fin n → ℝ)).symm :=
    (WithLp.linearEquiv 2 ℝ (Fin m × Fin n → ℝ)).symm.continuous_of_finiteDimensional
  exact h2.measurable.comp h1

private lemma measurable_toBlock (m n : ℕ) :
    Measurable (toBlock (m := m) (n := n)) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  have hc : Continuous fun v : EuclideanSpace ℝ (Fin m × Fin n) =>
      ((WithLp.linearEquiv 2 ℝ (Fin m × Fin n → ℝ)) v) (i, j) :=
    (continuous_apply (i, j)).comp
      (WithLp.linearEquiv 2 ℝ (Fin m × Fin n → ℝ)).continuous_of_finiteDimensional
  exact hc.measurable

private noncomputable def doubleCenterE (m n : ℕ) :
    EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m × Fin n) :=
  let L : EuclideanSpace ℝ (Fin m × Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin n) :=
    { toFun := fun v => vectorize (doubleCenter (toBlock v))
      map_add' := fun u v => by
        ext ⟨i, j⟩
        simp [vectorize, doubleCenter, toBlock, Finset.sum_add_distrib]
        ring
      map_smul' := fun c u => by
        ext ⟨i, j⟩
        simp [vectorize, doubleCenter, toBlock, ← Finset.mul_sum]
        ring }
  ⟨L, L.continuous_of_finiteDimensional⟩

private lemma measurable_doubleCenter (m n : ℕ) :
    Measurable (doubleCenter (m := m) (n := n)) := by
  have h : (doubleCenter (m := m) (n := n)) =
      fun X => toBlock (doubleCenterE m n (vectorize X)) := rfl
  rw [h]
  exact (measurable_toBlock m n).comp
    ((doubleCenterE m n).continuous.measurable.comp (measurable_vectorize m n))

private noncomputable def coordE {m n : ℕ} (i : Fin m) (j : Fin n) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin m × Fin n)) :=
  let L : EuclideanSpace ℝ (Fin m × Fin n) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v (i, j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  ⟨L, L.continuous_of_finiteDimensional⟩

private noncomputable def unitVecE {m n : ℕ} (i : Fin m) (j : Fin n) :
    EuclideanSpace ℝ (Fin m × Fin n) :=
  WithLp.toLp 2 (Pi.single (i, j) (1 : ℝ))

private lemma dual_eq_sum_coords {m n : ℕ} (L : StrongDual ℝ (EuclideanSpace ℝ (Fin m × Fin n)))
    (v : EuclideanSpace ℝ (Fin m × Fin n)) :
    L v = ∑ i : Fin m, ∑ j : Fin n, L (unitVecE i j) * v (i, j) := by
  let e := WithLp.linearEquiv 2 ℝ (Fin m × Fin n → ℝ)
  have hv : v = ∑ i : Fin m, ∑ j : Fin n, v (i, j) • unitVecE i j := by
    apply e.injective
    ext ⟨i₀, j₀⟩
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i₀]
    · rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j₀]
      · simp [e, unitVecE]
      · intro j _ hne
        simp [e, unitVecE, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro i _ hne
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [e, unitVecE, hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma doubleCenter_sum_row {m n : ℕ} (hn : 0 < n) (c : Block m n) (i : Fin m) :
    ∑ j : Fin n, doubleCenter c i j = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let c' : Fin m → Fin n → ℝ := c
  change ∑ j : Fin n, (c' i j - (∑ l : Fin n, c' i l) / (n : ℝ) -
    (∑ k : Fin m, c' k j) / (m : ℝ) + (∑ k : Fin m, ∑ l : Fin n, c' k l) / ((m : ℝ) * n)) = 0
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  have hs1 : ∑ j : Fin n, (∑ k : Fin m, c' k j) / (m : ℝ) =
      (∑ k : Fin m, ∑ j : Fin n, c' k j) / (m : ℝ) := by
    rw [← Finset.sum_div, Finset.sum_comm]
  have hs2 : (n : ℝ) * ((∑ l : Fin n, c' i l) / (n : ℝ)) = ∑ j : Fin n, c' i j := by
    field_simp [hn0]
  have hs3 : (n : ℝ) * ((∑ k : Fin m, ∑ l : Fin n, c' k l) / ((m : ℝ) * (n : ℝ))) =
      (∑ k : Fin m, ∑ j : Fin n, c' k j) / (m : ℝ) := by
    field_simp [hn0]
  rw [hs1, hs2, hs3]
  ring

private lemma doubleCenter_sum_col {m n : ℕ} (hm : 0 < m) (c : Block m n) (j : Fin n) :
    ∑ i : Fin m, doubleCenter c i j = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let c' : Fin m → Fin n → ℝ := c
  change ∑ i : Fin m, (c' i j - (∑ l : Fin n, c' i l) / (n : ℝ) -
    (∑ k : Fin m, c' k j) / (m : ℝ) + (∑ k : Fin m, ∑ l : Fin n, c' k l) / ((m : ℝ) * n)) = 0
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  have hs1 : ∑ i : Fin m, (∑ l : Fin n, c' i l) / (n : ℝ) =
      (∑ i : Fin m, ∑ l : Fin n, c' i l) / (n : ℝ) := by
    rw [← Finset.sum_div]
  have hs2 : (m : ℝ) * ((∑ k : Fin m, c' k j) / (m : ℝ)) = ∑ i : Fin m, c' i j := by
    field_simp [hm0]
  have hs3 : (m : ℝ) * ((∑ k : Fin m, ∑ l : Fin n, c' k l) / ((m : ℝ) * (n : ℝ))) =
      (∑ i : Fin m, ∑ l : Fin n, c' i l) / (n : ℝ) := by
    field_simp [hm0]
  rw [hs1, hs2, hs3]
  ring

private lemma doubleCenter_selfAdjoint {m n : ℕ} (c X : Block m n) :
    ∑ i : Fin m, ∑ j : Fin n, c i j * doubleCenter X i j =
      ∑ i : Fin m, ∑ j : Fin n, doubleCenter c i j * X i j := by
  let c' : Fin m → Fin n → ℝ := c
  let X' : Fin m → Fin n → ℝ := X
  change ∑ i : Fin m, ∑ j : Fin n, c' i j * doubleCenter X i j =
    ∑ i : Fin m, ∑ j : Fin n, doubleCenter c i j * X' i j
  simp only [doubleCenter, mul_add, mul_sub, sub_mul, add_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hrow : ∑ i : Fin m, ∑ j : Fin n, c' i j * ((∑ l : Fin n, X' i l) / (n : ℝ)) =
      ∑ i : Fin m, ∑ j : Fin n, ((∑ l : Fin n, c' i l) / (n : ℝ)) * X' i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hcol : ∑ i : Fin m, ∑ j : Fin n, c' i j * ((∑ k : Fin m, X' k j) / (m : ℝ)) =
      ∑ i : Fin m, ∑ j : Fin n, ((∑ k : Fin m, c' k j) / (m : ℝ)) * X' i j := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have htot : ∑ i : Fin m, ∑ j : Fin n, c' i j * ((∑ k : Fin m, ∑ l : Fin n, X' k l) / ((m : ℝ) * n)) =
      ∑ i : Fin m, ∑ j : Fin n, ((∑ k : Fin m, ∑ l : Fin n, c' k l) / ((m : ℝ) * n)) * X' i j := by
    have h1 : ∑ i : Fin m, ∑ j : Fin n, c' i j * ((∑ k : Fin m, ∑ l : Fin n, X' k l) / ((m : ℝ) * n)) =
        (∑ i : Fin m, ∑ j : Fin n, c' i j) * ((∑ k : Fin m, ∑ l : Fin n, X' k l) / ((m : ℝ) * n)) := by
      simp_rw [← Finset.sum_mul]
    have h2 : ∑ i : Fin m, ∑ j : Fin n, ((∑ k : Fin m, ∑ l : Fin n, c' k l) / ((m : ℝ) * n)) * X' i j =
        ((∑ k : Fin m, ∑ l : Fin n, c' k l) / ((m : ℝ) * n)) * (∑ i : Fin m, ∑ j : Fin n, X' i j) := by
      simp_rw [← Finset.mul_sum]
    rw [h1, h2]
    ring
  change (∑ i : Fin m, ∑ j : Fin n, c' i j * X' i j -
      ∑ i : Fin m, ∑ j : Fin n, c' i j * ((∑ l : Fin n, X' i l) / (n : ℝ)) -
      ∑ i : Fin m, ∑ j : Fin n, c' i j * ((∑ k : Fin m, X' k j) / (m : ℝ)) +
      ∑ i : Fin m, ∑ j : Fin n, c' i j * ((∑ k : Fin m, ∑ l : Fin n, X' k l) / ((m : ℝ) * n))) =
    (∑ i : Fin m, ∑ j : Fin n, c' i j * X' i j -
      ∑ i : Fin m, ∑ j : Fin n, ((∑ l : Fin n, c' i l) / (n : ℝ)) * X' i j -
      ∑ i : Fin m, ∑ j : Fin n, ((∑ k : Fin m, c' k j) / (m : ℝ)) * X' i j +
      ∑ i : Fin m, ∑ j : Fin n, ((∑ k : Fin m, ∑ l : Fin n, c' k l) / ((m : ℝ) * n)) * X' i j)
  rw [hrow, hcol, htot]

end Prelim

section GaussianPart

private lemma memLp_entry {m n : ℕ} (μ : Measure (Block m n)) [IsProbabilityMeasure μ]
    (hgauss : IsGaussian (μ.map vectorize)) (i : Fin m) (j : Fin n) :
    MemLp (fun X : Block m n => X i j) 2 μ := by
  have hid : MemLp (id : EuclideanSpace ℝ (Fin m × Fin n) → EuclideanSpace ℝ (Fin m × Fin n))
      2 (μ.map vectorize) := IsGaussian.memLp_id _ _ (by norm_num)
  have hcoord_mem : MemLp (coordE i j) 2 (μ.map vectorize) := by
    refine (hid.norm.const_mul ‖coordE i j‖).mono (coordE i j).continuous.aestronglyMeasurable ?_
    filter_upwards with v
    have hle := (coordE i j).le_opNorm v
    have hnn : 0 ≤ ‖coordE i j‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hle
  have hmeas_vec : AEMeasurable (vectorize (m := m) (n := n)) μ :=
    (measurable_vectorize m n).aemeasurable
  have hmp := (memLp_map_measure_iff hcoord_mem.aestronglyMeasurable hmeas_vec).mp hcoord_mem
  have heq : (coordE i j ∘ vectorize) = fun X : Block m n => X i j := rfl
  rwa [heq] at hmp

private lemma integrable_entry {m n : ℕ} (μ : Measure (Block m n)) [IsProbabilityMeasure μ]
    (hgauss : IsGaussian (μ.map vectorize)) (i : Fin m) (j : Fin n) :
    Integrable (fun X : Block m n => X i j) μ :=
  (memLp_entry μ hgauss i j).integrable one_le_two

private lemma cov_double_sum {m n : ℕ} (μ : Measure (Block m n)) [IsProbabilityMeasure μ]
    (hgauss : IsGaussian (μ.map vectorize)) (a b : Fin m → Fin n → ℝ) :
    covariance (fun X : Block m n => ∑ i : Fin m, ∑ j : Fin n, a i j * X i j)
      (fun X : Block m n => ∑ k : Fin m, ∑ l : Fin n, b k l * X k l) μ =
      ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin m, ∑ l : Fin n,
        a i j * b k l * covariance (fun X => X i j) (fun X => X k l) μ := by
  have hint : ∀ i j, Integrable (fun X : Block m n => X i j) μ :=
    fun i j => integrable_entry μ hgauss i j
  have hmem : ∀ i j, MemLp (fun X : Block m n => X i j) 2 μ :=
    fun i j => memLp_entry μ hgauss i j
  have hmean_a : ∫ X, (∑ i : Fin m, ∑ j : Fin n, a i j * X i j) ∂μ =
      ∑ i : Fin m, ∑ j : Fin n, a i j * (∫ Y, Y i j ∂μ) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hint i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hmean_b : ∫ X, (∑ k : Fin m, ∑ l : Fin n, b k l * X k l) ∂μ =
      ∑ k : Fin m, ∑ l : Fin n, b k l * (∫ Y, Y k l ∂μ) := by
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hint k l).const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => (hint k l).const_mul _]
    refine Finset.sum_congr rfl fun l _ => integral_const_mul _ _
  let Z : Fin m → Fin n → Block m n → ℝ := fun i j X => X i j - ∫ Y, Y i j ∂μ
  have hZ_mem : ∀ i j, MemLp (Z i j) 2 μ := fun i j =>
    (hmem i j).sub (memLp_const _)
  have hprod_int : ∀ i j k l, Integrable (fun X => a i j * b k l * (Z i j X * Z k l X)) μ :=
    fun i j k l => ((hZ_mem i j).integrable_mul (hZ_mem k l)).const_mul _
  simp only [covariance]
  rw [hmean_a, hmean_b]
  have hsub_a : ∀ X, (∑ i : Fin m, ∑ j : Fin n, a i j * X i j) -
      (∑ i : Fin m, ∑ j : Fin n, a i j * ∫ Y, Y i j ∂μ) =
      ∑ i : Fin m, ∑ j : Fin n, a i j * Z i j X := fun X => by
    simp only [Z, mul_sub, Finset.sum_sub_distrib]
  have hsub_b : ∀ X, (∑ k : Fin m, ∑ l : Fin n, b k l * X k l) -
      (∑ k : Fin m, ∑ l : Fin n, b k l * ∫ Y, Y k l ∂μ) =
      ∑ k : Fin m, ∑ l : Fin n, b k l * Z k l X := fun X => by
    simp only [Z, mul_sub, Finset.sum_sub_distrib]
  simp_rw [hsub_a, hsub_b]
  have hexpand : ∀ X, (∑ i : Fin m, ∑ j : Fin n, a i j * Z i j X) *
      (∑ k : Fin m, ∑ l : Fin n, b k l * Z k l X) =
      ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin m, ∑ l : Fin n, a i j * b k l * (Z i j X * Z k l X) := by
    intro X
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ =>
        integrable_finsetSum _ fun l _ => hprod_int i j k l]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun l _ => hprod_int i j k l]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => hprod_int i j k l]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hprod_int i j k l]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul]

private lemma tau_nonneg {m n : ℕ} (μ : Measure (Block m n)) [IsProbabilityMeasure μ]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hgauss : IsGaussian (μ.map vectorize))
    (variance sameRow sameColumn disjoint : ℝ)
    (hcov : ∀ (i k : Fin m) (j l : Fin n),
      covariance (fun X => X i j) (fun X => X k l) μ =
        if i = k then (if j = l then variance else sameRow)
        else (if j = l then sameColumn else disjoint)) :
    0 ≤ variance - sameRow - sameColumn + disjoint := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hj : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  let a : Fin m → Fin n → ℝ := fun i j =>
    (if i = i₀ then 1 else if i = i₁ then -1 else 0) *
    (if j = j₀ then 1 else if j = j₁ then -1 else 0)
  let F : Block m n → ℝ := fun X => ∑ i : Fin m, ∑ j : Fin n, a i j * X i j
  have hcov_nn : 0 ≤ covariance F F μ := by
    simp only [covariance]
    exact integral_nonneg fun X => mul_self_nonneg _
  rw [cov_double_sum μ hgauss a a] at hcov_nn
  have sum_two : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (x₀ x₁ : κ) (hx : x₀ ≠ x₁)
      (g : κ → ℝ), (∀ x, x ≠ x₀ → x ≠ x₁ → g x = 0) → ∑ x : κ, g x = g x₀ + g x₁ := by
    intro κ _ _ x₀ x₁ hx g hg
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ x₀)]
    rw [← Finset.add_sum_erase (Finset.univ.erase x₀) g
      (Finset.mem_erase.mpr ⟨hx.symm, Finset.mem_univ x₁⟩)]
    have h0 : ∑ x ∈ (Finset.univ.erase x₀).erase x₁, g x = 0 := by
      refine Finset.sum_eq_zero fun x hx_mem => ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx_mem
      exact hg x hx_mem.2 hx_mem.1
    rw [h0, add_zero]
  have heval : ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin m, ∑ l : Fin n,
      a i j * a k l * covariance (fun X => X i j) (fun X => X k l) μ =
      4 * (variance - sameRow - sameColumn + disjoint) := by
    have hsum1 : ∀ f : Fin m → Fin n → ℝ,
        ∑ i : Fin m, ∑ j : Fin n, a i j * f i j =
          f i₀ j₀ - f i₀ j₁ - f i₁ j₀ + f i₁ j₁ := by
      intro f
      have hrow : ∀ i : Fin m, ∑ j : Fin n, a i j * f i j =
          (if i = i₀ then 1 else if i = i₁ then -1 else 0) * (f i j₀ - f i j₁) := by
        intro i
        rw [sum_two j₀ j₁ hj (fun j => a i j * f i j) (fun j hj0 hj1 => by dsimp [a]; simp [hj0, hj1])]
        by_cases h0 : i = i₀ <;> by_cases h1 : i = i₁ <;>
          simp [a, h0, h1, hi.symm, hj.symm] <;> ring
      simp_rw [hrow]
      rw [sum_two i₀ i₁ hi (fun i => (if i = i₀ then 1 else if i = i₁ then -1 else 0) * (f i j₀ - f i j₁))
        (fun i hi0 hi1 => by simp [hi0, hi1])]
      simp [hi.symm]
      ring
    have hinner : ∀ i j, ∑ k : Fin m, ∑ l : Fin n,
        a i j * a k l * covariance (fun X => X i j) (fun X => X k l) μ =
        a i j * (covariance (fun X => X i j) (fun X => X i₀ j₀) μ -
                 covariance (fun X => X i j) (fun X => X i₀ j₁) μ -
                 covariance (fun X => X i j) (fun X => X i₁ j₀) μ +
                 covariance (fun X => X i j) (fun X => X i₁ j₁) μ) := by
      intro i j
      have hr : ∑ k : Fin m, ∑ l : Fin n,
          a i j * a k l * covariance (fun X => X i j) (fun X => X k l) μ =
          a i j * ∑ k : Fin m, ∑ l : Fin n,
            a k l * covariance (fun X => X i j) (fun X => X k l) μ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hr]
      congr 1
      exact hsum1 fun k l => covariance (fun X => X i j) (fun X => X k l) μ
    simp_rw [hinner]
    rw [hsum1 fun i j => covariance (fun X => X i j) (fun X => X i₀ j₀) μ -
      covariance (fun X => X i j) (fun X => X i₀ j₁) μ -
      covariance (fun X => X i j) (fun X => X i₁ j₀) μ +
      covariance (fun X => X i j) (fun X => X i₁ j₁) μ]
    simp only [hcov, hi, hi.symm, hj, hj.symm, ↓reduceIte]
    ring
  rw [heval] at hcov_nn
  linarith

private lemma gaussian_doubleCenter {m n : ℕ} (μ : Measure (Block m n)) [IsProbabilityMeasure μ]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hgauss : IsGaussian (μ.map vectorize))
    (mean variance sameRow sameColumn disjoint : ℝ)
    (hmean : ∀ i j, (∫ X, X i j ∂μ) = mean)
    (hcov : ∀ (i k : Fin m) (j l : Fin n),
      covariance (fun X => X i j) (fun X => X k l) μ =
        if i = k then (if j = l then variance else sameRow)
        else (if j = l then sameColumn else disjoint)) :
    let τ := variance - sameRow - sameColumn + disjoint
    0 ≤ τ ∧ μ.map doubleCenter = (independentLaw m n τ).map doubleCenter := by
  intro τ
  have hτ : 0 ≤ τ := tau_nonneg μ hm hn hgauss variance sameRow sameColumn disjoint hcov
  refine ⟨hτ, ?_⟩
  let ν : Measure (Block m n) := independentLaw m n τ
  have hprob_ν : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin m =>
      (Measure.pi fun _ : Fin n => gaussianReal 0 τ.toNNReal : Measure (Fin n → ℝ)))
    infer_instance
  have hvec_meas : Measurable (vectorize (m := m) (n := n)) := measurable_vectorize m n
  have hdc_meas : Measurable (doubleCenterE m n) := (doubleCenterE m n).continuous.measurable
  have hto_meas : Measurable (toBlock (m := m) (n := n)) := measurable_toBlock m n
  have hmap_eq : (μ.map vectorize).map (doubleCenterE m n) =
      (ν.map vectorize).map (doubleCenterE m n) := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    let M : StrongDual ℝ (EuclideanSpace ℝ (Fin m × Fin n)) := L.comp (doubleCenterE m n)
    let c : Block m n := fun i j => L (unitVecE i j)
    let d : Fin m → Fin n → ℝ := doubleCenter c
    have hM_eval : ∀ X : Block m n, M (vectorize X) = ∑ i : Fin m, ∑ j : Fin n, d i j * X i j := by
      intro X
      change L (vectorize (doubleCenter (toBlock (vectorize X)))) = _
      rw [toBlock_vectorize, dual_eq_sum_coords L]
      exact doubleCenter_selfAdjoint c X
    have hrow0 : ∀ i : Fin m, ∑ j : Fin n, d i j = 0 :=
      doubleCenter_sum_row (by omega) c
    have hcol0 : ∀ j : Fin n, ∑ i : Fin m, d i j = 0 :=
      doubleCenter_sum_col (by omega) c
    have htot0 : ∑ i : Fin m, ∑ j : Fin n, d i j = 0 := by
      simp [hrow0]
    have hcf_μ : charFunDual ((μ.map vectorize).map (doubleCenterE m n)) L =
        charFunDual (μ.map vectorize) M := by
      rw [charFunDual_apply, charFunDual_apply]
      rw [integral_map hdc_meas.aemeasurable (Continuous.aestronglyMeasurable (by continuity))]
      rfl
    have hcf_ν : charFunDual ((ν.map vectorize).map (doubleCenterE m n)) L =
        ∫ X, Complex.exp (↑(∑ i : Fin m, ∑ j : Fin n, d i j * X i j) * Complex.I) ∂ν := by
      rw [charFunDual_apply]
      rw [integral_map hdc_meas.aemeasurable (Continuous.aestronglyMeasurable (by continuity))]
      rw [integral_map hvec_meas.aemeasurable (Continuous.aestronglyMeasurable (by continuity))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
      change Complex.exp (↑(M (vectorize X)) * Complex.I) = _
      rw [hM_eval X]
    have hμ_gauss := hgauss.charFunDual_eq M
    have hint_entries : ∀ i j, Integrable (fun X : Block m n => X i j) μ :=
      fun i j => integrable_entry μ hgauss i j
    have hmem_entries : ∀ i j, MemLp (fun X : Block m n => X i j) 2 μ :=
      fun i j => memLp_entry μ hgauss i j
    have hM_mean : ∫ y, (M y : ℝ) ∂(μ.map vectorize) = 0 := by
      rw [integral_map hvec_meas.aemeasurable M.continuous.aestronglyMeasurable]
      simp_rw [hM_eval]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hint_entries i j).const_mul _]
      have hs : ∀ i, ∫ X, (∑ j : Fin n, d i j * X i j) ∂μ = mean * ∑ j : Fin n, d i j := by
        intro i
        rw [integral_finsetSum _ fun j _ => (hint_entries i j).const_mul _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, hmean i j, mul_comm]
      simp_rw [hs, hrow0, mul_zero, Finset.sum_const_zero]
    have hM_mem : MemLp (⇑M) 2 (μ.map vectorize) := by
      have hid := IsGaussian.memLp_id (μ.map vectorize) 2 (by norm_num)
      refine (hid.norm.const_mul ‖M‖).mono M.continuous.aestronglyMeasurable ?_
      filter_upwards with v
      have hle := M.le_opNorm v
      have hnn : 0 ≤ ‖M‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hle
    have hM_mean_C : ∫ y, (M y : ℂ) ∂(μ.map vectorize) = 0 := by
      simpa [hM_mean] using Complex.ofRealCLM.integral_comp_comm (hM_mem.integrable one_le_two)
    have hM_var : ProbabilityTheory.variance (⇑M) (μ.map vectorize) =
        τ * ∑ i : Fin m, ∑ j : Fin n, (d i j) ^ 2 := by
      rw [← covariance_self hM_mem.aemeasurable]
      have hcov_map : covariance (⇑M) (⇑M) (μ.map vectorize) =
          covariance (fun X => M (vectorize X)) (fun X => M (vectorize X)) μ := by
        simp only [covariance]
        have hmean_eq : ∫ y, M y ∂(μ.map vectorize) = ∫ X, M (vectorize X) ∂μ :=
          integral_map hvec_meas.aemeasurable M.continuous.aestronglyMeasurable
        rw [hmean_eq]
        exact integral_map hvec_meas.aemeasurable
          ((M.continuous.sub continuous_const).mul (M.continuous.sub continuous_const)).aestronglyMeasurable
      rw [hcov_map]
      simp_rw [hM_eval]
      rw [cov_double_sum μ hgauss d d]
      have hsplit : ∀ i j k l,
          d i j * d k l * covariance (fun X => X i j) (fun X => X k l) μ =
            d i j * d k l * disjoint +
            (if i = k then d i j * d k l * (sameRow - disjoint) else 0) +
            (if j = l then d i j * d k l * (sameColumn - disjoint) else 0) +
            (if i = k ∧ j = l then d i j * d k l * τ else 0) := by
        intro i j k l
        rw [hcov i k j l]
        by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl, τ] <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have t1 : ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin m, ∑ l : Fin n, d i j * d k l * disjoint = 0 := by
        have hin : ∀ i j k, (∑ l : Fin n, d i j * d k l * disjoint) = 0 := fun i j k => by
          have hfac : ∑ l : Fin n, d i j * d k l * disjoint = (d i j * disjoint) * ∑ l : Fin n, d k l := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
          rw [hfac, hrow0, mul_zero]
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
          Finset.sum_eq_zero fun k _ => hin i j k
      have t2 : ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin m, ∑ l : Fin n,
          (if i = k then d i j * d k l * (sameRow - disjoint) else 0) = 0 := by
        have hin : ∀ i j k, (∑ l : Fin n, if i = k then d i j * d k l * (sameRow - disjoint) else 0) = 0 := by
          intro i j k
          split_ifs
          · have hfac : ∑ l : Fin n, d i j * d k l * (sameRow - disjoint) =
                (d i j * (sameRow - disjoint)) * ∑ l : Fin n, d k l := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
            rw [hfac, hrow0, mul_zero]
          · simp
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
          Finset.sum_eq_zero fun k _ => hin i j k
      have t3 : ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin m, ∑ l : Fin n,
          (if j = l then d i j * d k l * (sameColumn - disjoint) else 0) = 0 := by
        have hs : ∀ i j, (∑ k : Fin m, ∑ l : Fin n,
            if j = l then d i j * d k l * (sameColumn - disjoint) else 0) = 0 := by
          intro i j
          have hlk : ∀ k : Fin m, (∑ l : Fin n, if j = l then d i j * d k l * (sameColumn - disjoint) else 0) =
              d i j * d k j * (sameColumn - disjoint) := fun k => by
            rw [Finset.sum_eq_single j]
            · simp
            · intro l _ hne; simp [hne.symm]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          simp_rw [hlk]
          have hfac : ∑ k : Fin m, d i j * d k j * (sameColumn - disjoint) =
              (d i j * (sameColumn - disjoint)) * ∑ k : Fin m, d k j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hfac, hcol0, mul_zero]
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => hs i j
      have t4 : ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin m, ∑ l : Fin n,
          (if i = k ∧ j = l then d i j * d k l * τ else 0) = τ * ∑ i : Fin m, ∑ j : Fin n, (d i j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp; ring
          · intro l _ hne; simp [hne.symm]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro k _ hne; simp [hne.symm]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [t1, t2, t3, t4, zero_add, zero_add, zero_add]
    have hμ_val : charFunDual ((μ.map vectorize).map (doubleCenterE m n)) L =
        Complex.exp (-((τ : ℂ) * ∑ i : Fin m, ∑ j : Fin n, (d i j : ℂ) ^ 2) / 2) := by
      rw [hcf_μ, hμ_gauss, hM_mean_C, hM_var]
      push_cast
      simp only [zero_mul, zero_sub]
      congr 1
      ring
    have hν_val : charFunDual ((ν.map vectorize).map (doubleCenterE m n)) L =
        Complex.exp (-((τ : ℂ) * ∑ i : Fin m, ∑ j : Fin n, (d i j : ℂ) ^ 2) / 2) := by
      rw [hcf_ν]
      have hexp_prod : ∀ X : Block m n,
          Complex.exp (↑(∑ i : Fin m, ∑ j : Fin n, d i j * X i j) * Complex.I) =
            ∏ i : Fin m, ∏ j : Fin n, Complex.exp (↑(d i j * X i j) * Complex.I) := fun X => by
        push_cast
        rw [Finset.sum_mul, Complex.exp_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Complex.exp_sum]
      simp_rw [hexp_prod]
      change (∫ X : Fin m → Fin n → ℝ,
          ∏ i : Fin m, ∏ j : Fin n, Complex.exp (↑(d i j * X i j) * Complex.I) ∂
            (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => gaussianReal 0 τ.toNNReal)) =
        Complex.exp (-((τ : ℂ) * ∑ i : Fin m, ∑ j : Fin n, (d i j : ℂ) ^ 2) / 2)
      rw [integral_fintype_prod_eq_prod fun (i : Fin m) (row : Fin n → ℝ) =>
        ∏ j : Fin n, Complex.exp (↑(d i j * row j) * Complex.I)]
      have h1d : ∀ i : Fin m, (∫ row : Fin n → ℝ,
          ∏ j : Fin n, Complex.exp (↑(d i j * row j) * Complex.I) ∂
            (Measure.pi fun _ : Fin n => gaussianReal 0 τ.toNNReal)) =
          ∏ j : Fin n, Complex.exp (-((τ : ℂ) * (d i j : ℂ) ^ 2) / 2) := fun i => by
        rw [integral_fintype_prod_eq_prod fun (j : Fin n) (x : ℝ) =>
          Complex.exp (↑(d i j * x) * Complex.I)]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hcf_g : (∫ x : ℝ, Complex.exp (↑(d i j * x) * Complex.I) ∂gaussianReal 0 τ.toNNReal) =
            charFun (gaussianReal 0 τ.toNNReal) (d i j) := by
          rw [charFun_apply_real]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          push_cast
          ring_nf
        rw [hcf_g, charFun_gaussianReal]
        simp [Real.coe_toNNReal _ hτ, mul_comm, neg_div]
      simp_rw [h1d, ← Complex.exp_sum]
      congr 1
      simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [hμ_val, hν_val]
  have h1 : μ.map doubleCenter = ((μ.map vectorize).map (doubleCenterE m n)).map toBlock := by
    rw [Measure.map_map hto_meas hdc_meas, Measure.map_map (hto_meas.comp hdc_meas) hvec_meas]
    rfl
  have h2 : ν.map doubleCenter = ((ν.map vectorize).map (doubleCenterE m n)).map toBlock := by
    rw [Measure.map_map hto_meas hdc_meas, Measure.map_map (hto_meas.comp hdc_meas) hvec_meas]
    rfl
  rw [h1]
  change _ = Measure.map doubleCenter ν
  rw [h2, hmap_eq]

end GaussianPart

section SpectralPart

private lemma rank_sub_doubleCenter_le {m n : ℕ} (X : Block m n) :
    (X - doubleCenter X).rank ≤ 2 := by
  let r : Fin m → ℝ := fun i =>
    (∑ l : Fin n, X i l) / (n : ℝ) - (∑ k : Fin m, ∑ l : Fin n, X k l) / ((m : ℝ) * n)
  let c : Fin n → ℝ := fun j => (∑ k : Fin m, X k j) / (m : ℝ)
  have hdiff : ∀ i j, (X - doubleCenter X) i j = r i + c j := fun i j => by
    simp only [Matrix.sub_apply, doubleCenter, r, c]
    ring
  let S : Set (Fin m → ℝ) := {r, fun _ => (1 : ℝ)}
  have hle : LinearMap.range (X - doubleCenter X).mulVecLin ≤ Submodule.span ℝ S := by
    rintro _ ⟨v, rfl⟩
    have hv : (X - doubleCenter X).mulVecLin v =
        (∑ j : Fin n, v j) • r + (∑ j : Fin n, c j * v j) • (fun _ => (1 : ℝ)) := by
      ext i
      simp only [mulVecLin_apply, mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hdiff, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  calc
    (X - doubleCenter X).rank = Module.finrank ℝ (LinearMap.range (X - doubleCenter X).mulVecLin) := rfl
    _ ≤ Module.finrank ℝ (Submodule.span ℝ S) := Submodule.finrank_mono hle
    _ ≤ (Finset.card ({r, fun _ => (1 : ℝ)} : Finset (Fin m → ℝ))) := by
      simpa [S] using finrank_span_le_card (R := ℝ) S
    _ ≤ 2 := Finset.card_le_two

private lemma rank_adj_diff_le {m n : ℕ} (C : Block m m) (D : Block n n) (X : Block m n) :
    (adjacency C D X - adjacency C D (doubleCenter X)).rank ≤ 4 := by
  let r : Fin m → ℝ := fun i =>
    (∑ l : Fin n, X i l) / (n : ℝ) - (∑ k : Fin m, ∑ l : Fin n, X k l) / ((m : ℝ) * n)
  let c : Fin n → ℝ := fun j => (∑ k : Fin m, X k j) / (m : ℝ)
  have hdiff : ∀ i j, X i j - doubleCenter X i j = r i + c j := fun i j => by
    simp only [doubleCenter, r, c]
    ring
  let v₁ : Fin m ⊕ Fin n → ℝ := Sum.elim r 0
  let v₂ : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ => 1) 0
  let v₃ : Fin m ⊕ Fin n → ℝ := Sum.elim 0 c
  let v₄ : Fin m ⊕ Fin n → ℝ := Sum.elim 0 (fun _ => 1)
  let S : Set (Fin m ⊕ Fin n → ℝ) := {v₁, v₂, v₃, v₄}
  have hle : LinearMap.range (adjacency C D X - adjacency C D (doubleCenter X)).mulVecLin ≤
      Submodule.span ℝ S := by
    rintro _ ⟨x, rfl⟩
    have hmul : (adjacency C D X - adjacency C D (doubleCenter X)).mulVecLin x =
        (∑ j : Fin n, x (Sum.inr j)) • v₁ +
        (∑ j : Fin n, c j * x (Sum.inr j)) • v₂ +
        (∑ i : Fin m, x (Sum.inl i)) • v₃ +
        (∑ i : Fin m, r i * x (Sum.inl i)) • v₄ := by
      let Δm : Fin m ⊕ Fin n → Fin m ⊕ Fin n → ℝ := fun a b =>
        adjacency C D X a b - adjacency C D (doubleCenter X) a b
      have hm_eq : ∀ a, (adjacency C D X - adjacency C D (doubleCenter X)).mulVecLin x a =
          ∑ b : Fin m ⊕ Fin n, Δm a b * x b := fun _ => rfl
      ext (i | j)
      · rw [hm_eq, Fintype.sum_sum_type]
        have hL : ∑ i' : Fin m, Δm (Sum.inl i) (Sum.inl i') * x (Sum.inl i') = 0 := by
          refine Finset.sum_eq_zero fun i' _ => ?_
          simp [Δm, adjacency]
        have hR : ∑ j' : Fin n, Δm (Sum.inl i) (Sum.inr j') * x (Sum.inr j') =
            ∑ j' : Fin n, (r i + c j') * x (Sum.inr j') := by
          refine Finset.sum_congr rfl fun j' _ => ?_
          have he : Δm (Sum.inl i) (Sum.inr j') = r i + c j' := by
            simpa [Δm, adjacency] using hdiff i j'
          rw [he]
        rw [hL, zero_add, hR]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₁, v₂, v₃, v₄, Sum.elim_inl,
          Pi.zero_apply, mul_zero, add_zero, add_mul, Finset.sum_add_distrib]
        rw [← Finset.mul_sum]
        ring
      · rw [hm_eq, Fintype.sum_sum_type]
        have hR : ∑ j' : Fin n, Δm (Sum.inr j) (Sum.inr j') * x (Sum.inr j') = 0 := by
          refine Finset.sum_eq_zero fun j' _ => ?_
          simp [Δm, adjacency]
        have hL : ∑ i' : Fin m, Δm (Sum.inr j) (Sum.inl i') * x (Sum.inl i') =
            ∑ i' : Fin m, (r i' + c j) * x (Sum.inl i') := by
          refine Finset.sum_congr rfl fun i' _ => ?_
          have he : Δm (Sum.inr j) (Sum.inl i') = r i' + c j := by
            simpa [Δm, adjacency] using hdiff i' j
          rw [he]
        rw [hR, add_zero, hL]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₁, v₂, v₃, v₄, Sum.elim_inr,
          Pi.zero_apply, mul_zero, zero_add, add_mul, Finset.sum_add_distrib]
        rw [← Finset.mul_sum]
        ring
    rw [hmul]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S]))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S]))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S]))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S]))
  calc
    (adjacency C D X - adjacency C D (doubleCenter X)).rank =
        Module.finrank ℝ (LinearMap.range (adjacency C D X - adjacency C D (doubleCenter X)).mulVecLin) := rfl
    _ ≤ Module.finrank ℝ (Submodule.span ℝ S) := Submodule.finrank_mono hle
    _ ≤ ({v₁, v₂, v₃, v₄} : Finset (Fin m ⊕ Fin n → ℝ)).card := by
      simpa [S] using finrank_span_le_card (R := ℝ) S
    _ ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans ?_
      have h3 : ({v₂, v₃, v₄} : Finset (Fin m ⊕ Fin n → ℝ)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      omega

private lemma adjacency_isHermitian {m n : ℕ} (C : Block m m) (D : Block n n)
    (hC : C.transpose = C) (hD : D.transpose = D) (X : Block m n) :
    (adjacency C D X).IsHermitian := by
  ext (i | i) (j | j) <;>
    simp [adjacency, Matrix.conjTranspose_apply, star_trivial]
  · exact (congr_fun (congr_fun hC j) i).symm
  · exact (congr_fun (congr_fun hD j) i).symm

private lemma hermitian_charpoly_roots_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (t : ℝ) :
    (A.charpoly.roots.filter fun a => a ≤ t).card =
      (Finset.univ.filter fun i : ι => hA.eigenvalues i ≤ t).card := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  have hU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hspec : A = (U * Matrix.diagonal hA.eigenvalues) * star U := by
    simpa [U, Matrix.mul_assoc] using hA.spectral_theorem
  have hchar : A.charpoly = (Matrix.diagonal hA.eigenvalues).charpoly := by
    conv_lhs => rw [hspec]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [hchar, Matrix.charpoly_diagonal]
  have hroots : (∏ i : ι, (Polynomial.X - Polynomial.C (hA.eigenvalues i))).roots =
      Finset.univ.val.map hA.eigenvalues := by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
    simp [Polynomial.roots_X_sub_C]
  rw [hroots, Multiset.filter_map, Multiset.card_map]
  rfl

private lemma hermitian_inner_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (x : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin x⟫_ℝ = ∑ i : ι, hA.eigenvalues i * (⟪hA.eigenvectorBasis i, x⟫_ℝ) ^ 2 := by
  let b := hA.eigenvectorBasis
  have hx : x = ∑ i : ι, ⟪b i, x⟫_ℝ • b i := (b.sum_repr' x).symm
  have hAx : A.toEuclideanLin x = ∑ i : ι, (hA.eigenvalues i * ⟪b i, x⟫_ℝ) • b i := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    have hmul : A.toEuclideanLin (b i) = hA.eigenvalues i • b i := by
      ext j
      simpa [Matrix.toLpLin_apply] using congr_fun (hA.mulVec_eigenvectorBasis i) j
    rw [hmul, smul_smul, mul_comm]
  have heq : ⟪x, A.toEuclideanLin x⟫_ℝ =
      ⟪∑ i : ι, ⟪b i, x⟫_ℝ • b i, ∑ i : ι, (hA.eigenvalues i * ⟪b i, x⟫_ℝ) • b i⟫_ℝ := by
    rw [hAx]
    nth_rw 1 [hx]
  rw [heq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    simp only [starRingEnd_apply, star_trivial]
    ring
  · intro j _ hne
    rw [inner_smul_right, b.orthonormal.2 hne.symm, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma hermitian_norm_sq_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (x : EuclideanSpace ℝ ι) :
    ⟪x, x⟫_ℝ = ∑ i : ι, (⟪hA.eigenvectorBasis i, x⟫_ℝ) ^ 2 := by
  let b := hA.eigenvectorBasis
  have hx : x = ∑ i : ι, ⟪b i, x⟫_ℝ • b i := (b.sum_repr' x).symm
  conv_lhs => rw [hx]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    simp only [starRingEnd_apply, star_trivial]
    ring
  · intro j _ hne
    rw [inner_smul_right, b.orthonormal.2 hne.symm, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma hermitian_cdf_diff_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hrank : (A - B).rank ≤ 4) (t : ℝ) :
    ((Finset.univ.filter fun i : ι => hA.eigenvalues i ≤ t).card : ℝ) -
      ((Finset.univ.filter fun i : ι => hB.eigenvalues i ≤ t).card : ℝ) ≤ 4 := by
  let V := EuclideanSpace ℝ ι
  let Em : Submodule ℝ V :=
    Submodule.span ℝ (Set.range fun i : {i : ι // hA.eigenvalues i ≤ t} => hA.eigenvectorBasis i.1)
  let Ep : Submodule ℝ V :=
    Submodule.span ℝ (Set.range fun j : {j : ι // t < hB.eigenvalues j} => hB.eigenvectorBasis j.1)
  let W : Submodule ℝ V := LinearMap.ker (A - B).toEuclideanLin
  have hEm_dim : Module.finrank ℝ Em =
      (Finset.univ.filter fun i : ι => hA.eigenvalues i ≤ t).card := by
    have hli : LinearIndependent ℝ
        (fun i : {i : ι // hA.eigenvalues i ≤ t} => hA.eigenvectorBasis i.1) :=
      hA.eigenvectorBasis.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hli, Fintype.card_subtype]
  have hEp_dim : Module.finrank ℝ Ep =
      (Finset.univ.filter fun j : ι => t < hB.eigenvalues j).card := by
    have hli : LinearIndependent ℝ
        (fun j : {j : ι // t < hB.eigenvalues j} => hB.eigenvectorBasis j.1) :=
      hB.eigenvectorBasis.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hli, Fintype.card_subtype]
  have hcard_sum : (Finset.univ.filter fun j : ι => hB.eigenvalues j ≤ t).card +
      (Finset.univ.filter fun j : ι => t < hB.eigenvalues j).card = Fintype.card ι := by
    have hnot : (Finset.univ.filter fun j : ι => t < hB.eigenvalues j) =
        Finset.univ.filter fun j : ι => ¬ hB.eigenvalues j ≤ t := by
      ext j
      simp [not_le]
    rw [hnot, Finset.card_filter_add_card_filter_not]
    simp
  have hW_dim : Module.finrank ℝ W + (A - B).rank = Fintype.card ι := by
    let e : EuclideanSpace ℝ ι ≃ₗ[ℝ] (ι → ℝ) := WithLp.linearEquiv 2 ℝ (ι → ℝ)
    have hmap : LinearMap.range (A - B).mulVecLin =
        Submodule.map e.toLinearMap (LinearMap.range (A - B).toEuclideanLin) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨(A - B).toEuclideanLin (e.symm x), ⟨e.symm x, rfl⟩, ?_⟩
        ext i
        rfl
      · rintro ⟨v, ⟨x, rfl⟩, rfl⟩
        refine ⟨e x, ?_⟩
        ext i
        rfl
    have hrank_eq : Module.finrank ℝ (LinearMap.range (A - B).toEuclideanLin) = (A - B).rank := by
      change _ = Module.finrank ℝ (LinearMap.range (A - B).mulVecLin)
      rw [hmap]
      exact (Submodule.equivMapOfInjective e.toLinearMap e.injective
        (LinearMap.range (A - B).toEuclideanLin)).finrank_eq
    have hnull := LinearMap.finrank_range_add_finrank_ker (A - B).toEuclideanLin
    rw [hrank_eq, finrank_euclideanSpace, add_comm] at hnull
    change Module.finrank ℝ W + (A - B).rank = Fintype.card ι at hnull
    exact hnull
  have hEm_orth : ∀ x ∈ Em, ∀ i : ι, t < hA.eigenvalues i → ⟪hA.eigenvectorBasis i, x⟫_ℝ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i₀, rfl⟩
      intro i hi
      have hne : i ≠ i₀.1 := fun heq => by
        have hle := i₀.2
        rw [← heq] at hle
        linarith
      exact hA.eigenvectorBasis.orthonormal.inner_eq_zero hne
    | zero => intro i _; exact inner_zero_right _
    | add x y _ _ ihx ihy => intro i hi; rw [inner_add_right, ihx i hi, ihy i hi, add_zero]
    | smul c x _ ihx => intro i hi; rw [inner_smul_right, ihx i hi, mul_zero]
  have hEp_orth : ∀ y ∈ Ep, ∀ j : ι, hB.eigenvalues j ≤ t → ⟪hB.eigenvectorBasis j, y⟫_ℝ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨j₀, rfl⟩
      intro j hj
      have hne : j ≠ j₀.1 := fun heq => by
        have hlt := j₀.2
        rw [← heq] at hlt
        linarith
      exact hB.eigenvectorBasis.orthonormal.inner_eq_zero hne
    | zero => intro j _; exact inner_zero_right _
    | add x y _ _ ihx ihy => intro j hj; rw [inner_add_right, ihx j hj, ihy j hj, add_zero]
    | smul c x _ ihx => intro j hj; rw [inner_smul_right, ihx j hj, mul_zero]
  have hEm_le : ∀ x ∈ Em, ⟪x, A.toEuclideanLin x⟫_ℝ ≤ t * ⟪x, x⟫_ℝ := by
    intro x hx
    rw [hermitian_inner_spectral A hA x, hermitian_norm_sq_spectral A hA x, Finset.mul_sum]
    rw [← sub_nonpos, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases hi : hA.eigenvalues i ≤ t
    · have h1 : hA.eigenvalues i * (⟪hA.eigenvectorBasis i, x⟫_ℝ) ^ 2 -
          t * (⟪hA.eigenvectorBasis i, x⟫_ℝ) ^ 2 =
          (hA.eigenvalues i - t) * (⟪hA.eigenvectorBasis i, x⟫_ℝ) ^ 2 := by ring
      rw [h1]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (sq_nonneg _)
    · rw [not_le] at hi
      rw [hEm_orth x hx i hi]
      simp
  have hEp_gt : ∀ y ∈ Ep, y ≠ 0 → t * ⟪y, y⟫_ℝ < ⟪y, B.toEuclideanLin y⟫_ℝ := by
    intro y hy hne
    rw [hermitian_inner_spectral B hB y, hermitian_norm_sq_spectral B hB y, Finset.mul_sum]
    rw [← sub_pos, ← Finset.sum_sub_distrib]
    have hnorm_pos : 0 < ∑ j : ι, (⟪hB.eigenvectorBasis j, y⟫_ℝ) ^ 2 := by
      rw [← hermitian_norm_sq_spectral B hB y, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hex : ∃ j₀ : ι, ⟪hB.eigenvectorBasis j₀, y⟫_ℝ ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : ∑ j : ι, (⟪hB.eigenvectorBasis j, y⟫_ℝ) ^ 2 = 0 := by simp [h]
      linarith
    obtain ⟨j₀, hj₀⟩ := hex
    have hj₀_gt : t < hB.eigenvalues j₀ := by
      by_contra hle
      rw [not_lt] at hle
      exact hj₀ (hEp_orth y hy j₀ hle)
    refine Finset.sum_pos' (fun j _ => ?_) ⟨j₀, Finset.mem_univ _, ?_⟩
    · by_cases hj : hB.eigenvalues j ≤ t
      · rw [hEp_orth y hy j hj]
        simp
      · rw [not_le] at hj
        have h1 : hB.eigenvalues j * (⟪hB.eigenvectorBasis j, y⟫_ℝ) ^ 2 -
            t * (⟪hB.eigenvectorBasis j, y⟫_ℝ) ^ 2 =
            (hB.eigenvalues j - t) * (⟪hB.eigenvectorBasis j, y⟫_ℝ) ^ 2 := by ring
        rw [h1]
        exact mul_nonneg (sub_nonneg.mpr hj.le) (sq_nonneg _)
    · have h1 : hB.eigenvalues j₀ * (⟪hB.eigenvectorBasis j₀, y⟫_ℝ) ^ 2 -
          t * (⟪hB.eigenvectorBasis j₀, y⟫_ℝ) ^ 2 =
          (hB.eigenvalues j₀ - t) * (⟪hB.eigenvectorBasis j₀, y⟫_ℝ) ^ 2 := by ring
      rw [h1]
      exact mul_pos (sub_pos.mpr hj₀_gt) (sq_pos_of_ne_zero hj₀)
  have hinter_bot : (Em ⊓ Ep) ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨⟨hz_m, hz_p⟩, hz_w⟩
    rw [Submodule.mem_bot]
    by_contra hne
    have hker : A.toEuclideanLin z = B.toEuclideanLin z := by
      have hz0 : (A - B).toEuclideanLin z = 0 := hz_w
      have hsub : (A - B).toEuclideanLin z = A.toEuclideanLin z - B.toEuclideanLin z := by
        ext i
        simp [Matrix.toLpLin_apply]
      rw [hsub, sub_eq_zero] at hz0
      exact hz0
    have h1 := hEm_le z hz_m
    have h2 := hEp_gt z hz_p hne
    rw [hker] at h1
    linarith
  have hdim_sum : Module.finrank ℝ Em + Module.finrank ℝ Ep + Module.finrank ℝ W ≤
      2 * Fintype.card ι := by
    have hV_dim : Module.finrank ℝ V = Fintype.card ι := finrank_euclideanSpace
    have h1 : Module.finrank ℝ ↥(Em ⊔ Ep) + Module.finrank ℝ ↥(Em ⊓ Ep) =
        Module.finrank ℝ Em + Module.finrank ℝ Ep :=
      Submodule.finrank_sup_add_finrank_inf_eq Em Ep
    have h2 : Module.finrank ℝ ↥((Em ⊓ Ep) ⊔ W) + Module.finrank ℝ ↥((Em ⊓ Ep) ⊓ W) =
        Module.finrank ℝ ↥(Em ⊓ Ep) + Module.finrank ℝ W :=
      Submodule.finrank_sup_add_finrank_inf_eq (Em ⊓ Ep) W
    have hle1 : Module.finrank ℝ ↥(Em ⊔ Ep) ≤ Fintype.card ι :=
      (Submodule.finrank_le (Em ⊔ Ep)).trans_eq hV_dim
    have hle2 : Module.finrank ℝ ↥((Em ⊓ Ep) ⊔ W) ≤ Fintype.card ι :=
      (Submodule.finrank_le ((Em ⊓ Ep) ⊔ W)).trans_eq hV_dim
    rw [hinter_bot, finrank_bot, add_zero] at h2
    omega
  rw [hEm_dim, hEp_dim] at hdim_sum
  have hnat : (Finset.univ.filter fun i : ι => hA.eigenvalues i ≤ t).card ≤
      (Finset.univ.filter fun i : ι => hB.eigenvalues i ≤ t).card + 4 := by
    omega
  have hr : ((Finset.univ.filter fun i : ι => hA.eigenvalues i ≤ t).card : ℝ) ≤
      ((Finset.univ.filter fun i : ι => hB.eigenvalues i ≤ t).card : ℝ) + 4 := by
    exact_mod_cast hnat
  linarith

private lemma doubleCenter_spectralCDF_bound {m n : ℕ} (X : Block m n) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (X - doubleCenter X).rank ≤ 2 ∧
    ∀ (C : Block m m) (D : Block n n), C.transpose = C → D.transpose = D →
      ∀ t : ℝ, |spectralCDF C D X t - spectralCDF C D (doubleCenter X) t| ≤
        4 / ((m : ℝ) + n) := by
  refine ⟨rank_sub_doubleCenter_le X, fun C D hC hD t => ?_⟩
  let A := adjacency C D X
  let B := adjacency C D (doubleCenter X)
  have hA : A.IsHermitian := adjacency_isHermitian C D hC hD X
  have hB : B.IsHermitian := adjacency_isHermitian C D hC hD (doubleCenter X)
  have hrankAB : (A - B).rank ≤ 4 := rank_adj_diff_le C D X
  have hrankBA : (B - A).rank ≤ 4 := by
    have hrange : LinearMap.range (B - A).mulVecLin = LinearMap.range (A - B).mulVecLin := by
      ext y
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply,
        show B - A = -(A - B) from (neg_sub A B).symm, Matrix.neg_mulVec]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨-x, by simp [Matrix.mulVec_neg]⟩
      · rintro ⟨x, rfl⟩; exact ⟨-x, by simp [Matrix.mulVec_neg]⟩
    change Module.finrank ℝ (LinearMap.range (B - A).mulVecLin) ≤ 4
    rw [hrange]
    exact hrankAB
  have hpos : (0 : ℝ) < (m : ℝ) + n := by positivity
  have h1 := hermitian_cdf_diff_le A B hA hB hrankAB t
  have h2 := hermitian_cdf_diff_le B A hB hA hrankBA t
  rw [← hermitian_charpoly_roots_count A hA t, ← hermitian_charpoly_roots_count B hB t] at h1 h2
  dsimp [spectralCDF]
  rw [abs_le]
  constructor
  · have h3 : -4 ≤ ((A.charpoly.roots.filter fun a => a ≤ t).card : ℝ) -
        ((B.charpoly.roots.filter fun a => a ≤ t).card : ℝ) := by linarith
    calc
      -(4 / ((m : ℝ) + n)) = (-4) / ((m : ℝ) + n) := by ring
      _ ≤ (((A.charpoly.roots.filter fun a => a ≤ t).card : ℝ) -
          ((B.charpoly.roots.filter fun a => a ≤ t).card : ℝ)) / ((m : ℝ) + n) :=
        div_le_div_of_nonneg_right h3 hpos.le
      _ = _ := by ring
  · calc
      ((A.charpoly.roots.filter fun a => a ≤ t).card : ℝ) / ((m : ℝ) + n) -
          ((B.charpoly.roots.filter fun a => a ≤ t).card : ℝ) / ((m : ℝ) + n) =
        (((A.charpoly.roots.filter fun a => a ≤ t).card : ℝ) -
          ((B.charpoly.roots.filter fun a => a ≤ t).card : ℝ)) / ((m : ℝ) + n) := by ring
      _ ≤ 4 / ((m : ℝ) + n) := div_le_div_of_nonneg_right h1 hpos.le

end SpectralPart

end OMA.P_mo_269642

open MeasureTheory ProbabilityTheory OMA.S_mo_269642 OMA.P_mo_269642

theorem OMA.solution : type_of% @OMA.S_mo_269642.main :=
  ⟨fun _m _n μ hμ hm hn hgauss mean variance sameRow sameColumn disjoint hmean hcov =>
      @gaussian_doubleCenter _ _ μ hμ hm hn hgauss mean variance sameRow sameColumn disjoint hmean hcov,
   fun _m _n X hm hn =>
      doubleCenter_spectralCDF_bound X hm hn⟩
