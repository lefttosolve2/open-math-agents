import OMAStatements.S_arxiv_2302_14194
import Mathlib

namespace W294
open Finset in
theorem key {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ι → E) (w : ι → ℝ) (hw : ∑ i, w i = 1) :
    ∑ i, ∑ j, w i * w j * ‖x i - x j‖ ^ 2
      = 2 * ∑ i, w i * ‖x i‖ ^ 2 - 2 * ‖∑ i, w i • x i‖ ^ 2 := by
  have h1 : ‖∑ i, w i • x i‖ ^ 2 = ∑ i, ∑ j, w i * w j * inner ℝ (x i) (x j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [h1]
  simp_rw [norm_sub_sq_real, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  have h2 : ∀ i, ∑ j, w i * w j * ‖x i‖ ^ 2 = w i * ‖x i‖ ^ 2 := by
    intro i
    rw [← sum_mul, ← mul_sum, hw]; ring
  have h3 : ∑ i, ∑ j, w i * w j * ‖x j‖ ^ 2 = ∑ j, w j * ‖x j‖ ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul, ← sum_mul, hw]; ring
  simp_rw [h2, h3]
  have h4 : ∀ i, ∑ j, w i * w j * (2 * inner ℝ (x i) (x j))
      = 2 * ∑ j, w i * w j * inner ℝ (x i) (x j) := by
    intro i; rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; ring
  simp_rw [h4, ← mul_sum]
  ring

theorem congr_iso {d : ℕ} (p q : AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)))
    (h : ∀ i j, ‖q i - q j‖ = ‖p i - p j‖) :
    ∃ e : EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d), Isometry e ∧ ∀ i, e (p i) = q i := by
  let b := p.basisOf 0
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    b.constr ℝ (fun j => q j - q 0)
  have hL : ∀ j, L (p j - p 0) = q j - q 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj; simp
    · have := b.constr_basis ℝ (fun j => q j - q 0) ⟨j, hj⟩
      rw [AffineBasis.basisOf_apply, vsub_eq_sub] at this
      exact this
  have pol : ∀ (a c : EuclideanSpace ℝ (Fin d)),
      inner ℝ a c = (‖a‖ ^ 2 + ‖c‖ ^ 2 - ‖a - c‖ ^ 2) / 2 := by
    intro a c; rw [norm_sub_sq_real]; ring
  have hB : (innerₗ (EuclideanSpace ℝ (Fin d))).compl₁₂ L L = innerₗ (EuclideanSpace ℝ (Fin d)) := by
    refine LinearMap.ext_basis b b fun i j => ?_
    show inner ℝ (L (b i)) (L (b j)) = inner ℝ (b i) (b j)
    simp only [b, AffineBasis.basisOf_apply, vsub_eq_sub, hL]
    rw [pol, pol (p i - p 0)]
    have e1 : q (i:Fin (d+1)) - q 0 - (q j - q 0) = q i - q j := by abel
    have e2 : p (i:Fin (d+1)) - p 0 - (p j - p 0) = p i - p j := by abel
    rw [e1, e2, h, h, h]
  have hinner : ∀ x y, inner ℝ (L x) (L y) = inner ℝ x y := by
    intro x y
    have := congrArg (fun B => B x y) hB
    simpa using this
  let LI := L.isometryOfInner hinner
  let LE := LI.toLinearIsometryEquiv rfl
  let E := ((IsometryEquiv.addRight (-p 0)).trans LE.toIsometryEquiv).trans
    (IsometryEquiv.addRight (q 0))
  refine ⟨E.toEquiv, E.isometry, fun i => ?_⟩
  show L (p i + -p 0) + q 0 = q i
  rw [← sub_eq_add_neg, hL]; abel
end W294

open W294 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14194.main := by
  intro d p q hint hedge hrad
  rw [AffineBasis.interior_convexHull] at hint
  set w : Fin (d + 1) → ℝ := fun i => q.coord i 0 with hwdef
  have hpos : ∀ i, 0 < w i := hint
  have hsum : ∑ i, w i = 1 := q.sum_coord_apply_eq_one 0
  have hcomb : ∑ i, w i • q i = 0 := q.linear_combination_coord_eq_self 0
  have kp := key (fun i => p i) w hsum
  have kq := key (fun i => q i) w hsum
  rw [hcomb, norm_zero] at kq
  have hed : ∀ i j, ‖q i - q j‖ ≤ ‖p i - p j‖ := by
    intro i j; have := hedge i j; rwa [dist_eq_norm, dist_eq_norm] at this
  have hra : ∀ i, ‖p i‖ ≤ ‖q i‖ := by
    intro i; have := hrad i; rwa [dist_zero_right, dist_zero_right] at this
  have hrs : ∑ i, w i * ‖p i‖ ^ 2 ≤ ∑ i, w i * ‖q i‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := hra i
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) this 2) (hpos i).le
  have hzero : ∑ i, ∑ j, w i * w j * (‖p i - p j‖ ^ 2 - ‖q i - q j‖ ^ 2) = 0 := by
    have hsub : ∑ i, ∑ j, w i * w j * (‖p i - p j‖ ^ 2 - ‖q i - q j‖ ^ 2)
        = (∑ i, ∑ j, w i * w j * ‖p i - p j‖ ^ 2) - ∑ i, ∑ j, w i * w j * ‖q i - q j‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hnn : 0 ≤ ∑ i, ∑ j, w i * w j * (‖p i - p j‖ ^ 2 - ‖q i - q j‖ ^ 2) := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      refine mul_nonneg (mul_pos (hpos i) (hpos j)).le ?_
      have := pow_le_pow_left₀ (norm_nonneg _) (hed i j) 2
      linarith
    have hsq := sq_nonneg ‖∑ i, w i • p i‖
    rw [hsub] at hnn ⊢
    rw [kp, kq] at hnn ⊢
    linarith
  have hall : ∀ i j, ‖q i - q j‖ = ‖p i - p j‖ := by
    intro i j
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, w i * w j * (‖p i - p j‖ ^ 2 - ‖q i - q j‖ ^ 2) := by
      intro i _
      refine Finset.sum_nonneg fun j _ => ?_
      refine mul_nonneg (mul_pos (hpos i) (hpos j)).le ?_
      have := pow_le_pow_left₀ (norm_nonneg _) (hed i j) 2
      linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hzero i (Finset.mem_univ _)
    have hnn2 : ∀ j ∈ Finset.univ, 0 ≤ w i * w j * (‖p i - p j‖ ^ 2 - ‖q i - q j‖ ^ 2) := by
      intro j _
      refine mul_nonneg (mul_pos (hpos i) (hpos j)).le ?_
      have := pow_le_pow_left₀ (norm_nonneg _) (hed i j) 2
      linarith
    have hij := (Finset.sum_eq_zero_iff_of_nonneg hnn2).1 hi j (Finset.mem_univ _)
    have hw0 : w i * w j ≠ 0 := (mul_pos (hpos i) (hpos j)).ne'
    have hsq : ‖p i - p j‖ ^ 2 = ‖q i - q j‖ ^ 2 := by
      have := (mul_eq_zero.1 hij).resolve_left hw0
      linarith
    exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq).symm
  exact congr_iso p q hall
