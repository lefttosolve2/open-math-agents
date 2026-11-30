import OMAStatements.S_mo_220367
import Mathlib

namespace OMA.X_mo_220367
open OMA.S_mo_220367 RealInnerProductSpace

theorem sum_sub_centroid {n : ℕ} (hn : 1 ≤ n) (x : Fin n → E3) : ∑ i, (x i - centroid x) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, centroid]
  have : (n : ℝ) * (n : ℝ)⁻¹ = 1 := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, this, one_smul, sub_self]

theorem decomp {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → E3) (W : Submodule ℝ E3) (R : E3 →ₗ[ℝ] E3)
    (v : E3) (hv : v ∈ W) :
    cost p q R v = rotCost W p q R +
      (n : ℝ) * ‖W.starProjection (centroid q - R (centroid p)) - v‖ ^ 2 := by
  set D := centroid q - R (centroid p) with hD
  set e : Fin n → E3 := fun i => (q i - centroid q) - R (p i - centroid p) with he
  have hsum : ∑ i, e i = 0 := by
    simp only [he, Finset.sum_sub_distrib, ← map_sum]
    rw [← Finset.sum_sub_distrib, sum_sub_centroid hn, ← Finset.sum_sub_distrib,
      sum_sub_centroid hn, map_zero, sub_zero]
  have hsplit : ∀ i, q i - R (p i) - v = e i + (D - v) := by
    intro i; simp only [he, hD, map_sub]; abel
  have h1 : cost p q R v = ∑ i, ‖e i‖ ^ 2 + (n : ℝ) * ‖D - v‖ ^ 2 := by
    unfold cost
    simp only [hsplit, norm_add_sq_real]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hsum,
      inner_zero_left, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have h2 : ‖D - v‖ ^ 2 = ‖Wᗮ.starProjection D‖ ^ 2 + ‖W.starProjection D - v‖ ^ 2 := by
    have hDv : D - v = Wᗮ.starProjection D + (W.starProjection D - v) := by
      rw [Submodule.starProjection_orthogonal_val]; abel
    have h0 : ⟪Wᗮ.starProjection D, W.starProjection D - v⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (K := W) (W.sub_mem (W.starProjection_apply_mem D) hv)
        (Wᗮ.starProjection_apply_mem D)
    rw [hDv, norm_add_sq_real, h0, mul_zero, add_zero]
  rw [h1, h2, rotCost]
  ring

theorem part1 {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → E3) (G : Set (E3 →ₗ[ℝ] E3)) (W : Submodule ℝ E3)
    (R : E3 →ₗ[ℝ] E3) (hR : R ∈ G) (v : E3) (hv : v ∈ W) :
    ((∀ R' ∈ G, ∀ v' ∈ W, cost p q R v ≤ cost p q R' v') ↔
      (v = W.starProjection (centroid q - R (centroid p)) ∧
        ∀ R' ∈ G, rotCost W p q R ≤ rotCost W p q R')) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  constructor
  · intro h
    have h1 := h R hR _ (W.starProjection_apply_mem (centroid q - R (centroid p)))
    rw [decomp hn p q W R v hv, decomp hn p q W R _ (W.starProjection_apply_mem _), sub_self,
      norm_zero] at h1
    have h2 : ‖W.starProjection (centroid q - R (centroid p)) - v‖ ^ 2 = 0 := by
      have := sq_nonneg ‖W.starProjection (centroid q - R (centroid p)) - v‖
      nlinarith
    have hv' : W.starProjection (centroid q - R (centroid p)) - v = 0 := by
      simpa using h2
    refine ⟨(sub_eq_zero.mp hv').symm, fun R' hR' => ?_⟩
    have h3 := h R' hR' _ (W.starProjection_apply_mem (centroid q - R' (centroid p)))
    rw [decomp hn p q W R v hv, decomp hn p q W R' _ (W.starProjection_apply_mem _), sub_self,
      norm_zero, hv'] at h3
    simpa using h3
  · rintro ⟨rfl, hmin⟩ R' hR' v' hv'
    rw [decomp hn p q W R _ hv, decomp hn p q W R' v' hv', sub_self, norm_zero]
    have := hmin R' hR'
    have : 0 ≤ (n : ℝ) * ‖W.starProjection (centroid q - R' (centroid p)) - v'‖ ^ 2 := by positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    linarith

noncomputable def rotL (θ : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun := rotZ θ
  map_add' x y := by
    ext i; fin_cases i <;> simp [rotZ] <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp [rotZ] <;> ring

theorem rotL_apply (θ : ℝ) (x : E3) : rotL θ x = rotZ θ x := rfl

theorem rot_adj (θ : ℝ) (u y : E3) : ⟪u, rotZ θ y⟫ = ⟪rotZ (-θ) u, y⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, rotZ, Real.cos_neg, Real.sin_neg]
  simp
  ring

theorem rot_comm (W : Submodule ℝ E3) (hW : ∀ (θ : ℝ), ∀ w ∈ W, rotZ θ w ∈ W) (θ : ℝ) (x : E3) :
    W.starProjection (rotZ θ x) = rotZ θ (W.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal' (hW θ _ (W.starProjection_apply_mem x))
    (z := rotZ θ (x - W.starProjection x))
  · rw [Submodule.mem_orthogonal]
    intro u hu
    rw [rot_adj]
    exact Submodule.inner_right_of_mem_orthogonal (hW (-θ) u hu) (W.sub_starProjection_mem_orthogonal x)
  · rw [← rotL_apply, ← rotL_apply, ← rotL_apply, ← map_add, add_sub_cancel]

theorem rotCost_eq {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → E3) (W : Submodule ℝ E3)
    (hW : ∀ (θ : ℝ), ∀ w ∈ W, rotZ θ w ∈ W) (θ : ℝ) :
    rotCost W p q (rotL θ) = ∑ i, (‖shifted W q i‖ ^ 2 + ‖shifted W p i‖ ^ 2 -
        2 * (shifted W q i 2 * shifted W p i 2)) -
      2 * (sumC W p q * Real.cos θ + sumS W p q * Real.sin θ) := by
  have h := decomp hn p q W (rotL θ) _ (W.starProjection_apply_mem (centroid q - rotL θ (centroid p)))
  rw [sub_self, norm_zero] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h
  rw [← h, cost]
  have hv : ∀ i, q i - rotL θ (p i) - W.starProjection (centroid q - rotL θ (centroid p)) =
      shifted W q i - rotZ θ (shifted W p i) := by
    intro i
    rw [map_sub, rotL_apply, rotL_apply, rot_comm W hW]
    simp only [shifted, ← rotL_apply, map_sub]
    abel
  simp only [hv, sumC, sumS]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three, PiLp.sub_apply, rotZ]
  simp
  linear_combination (shifted W p i 0 ^ 2 + shifted W p i 1 ^ 2) * Real.sin_sq_add_cos_sq θ

theorem trig (A C S θ : ℝ) :
    (∀ θ' : ℝ, A - 2 * (C * Real.cos θ + S * Real.sin θ) ≤ A - 2 * (C * Real.cos θ' + S * Real.sin θ')) ↔
      ((C, S) ≠ (0, 0) → ∃ k : ℤ, θ = Complex.arg ((C : ℂ) + (S : ℂ) * Complex.I) + (k : ℝ) * (2 * Real.pi)) := by
  set z : ℂ := (C : ℂ) + (S : ℂ) * Complex.I with hz
  have hre : z.re = C := by simp [hz]
  have him : z.im = S := by simp [hz]
  have hC : ‖z‖ * Real.cos (Complex.arg z) = C := by rw [Complex.norm_mul_cos_arg, hre]
  have hS : ‖z‖ * Real.sin (Complex.arg z) = S := by rw [Complex.norm_mul_sin_arg, him]
  have hform : ∀ t : ℝ, C * Real.cos t + S * Real.sin t = ‖z‖ * Real.cos (t - Complex.arg z) := by
    intro t; rw [Real.cos_sub, ← hC, ← hS]; ring
  simp only [hform]
  constructor
  · intro h hCS
    have hz0 : z ≠ 0 := by
      intro h0; apply hCS; rw [← hre, ← him, h0]; simp
    have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have := h (Complex.arg z)
    rw [sub_self, Real.cos_zero, mul_one] at this
    have hc : 1 ≤ Real.cos (θ - Complex.arg z) := by nlinarith
    have hc1 : Real.cos (θ - Complex.arg z) = 1 := le_antisymm (Real.cos_le_one _) hc
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hc1
    exact ⟨k, by linarith⟩
  · intro h θ'
    by_cases hCS : (C, S) = (0, 0)
    · simp only [Prod.mk.injEq] at hCS
      obtain ⟨rfl, rfl⟩ := hCS
      have : z = 0 := by simp [hz]
      simp [this]
    · obtain ⟨k, hk⟩ := h hCS
      have h1 : Real.cos (θ - Complex.arg z) = 1 := (Real.cos_eq_one_iff _).mpr ⟨k, by linarith⟩
      rw [h1]
      have := Real.cos_le_one (θ' - Complex.arg z)
      have := norm_nonneg z
      nlinarith

end OMA.X_mo_220367

open OMA.X_mo_220367 OMA.S_mo_220367 in
theorem OMA.solution : type_of% @OMA.S_mo_220367.main := by
  refine ⟨fun n hn p q G W R hR v hv => part1 hn p q G W R hR v hv, ?_⟩
  intro n hn p q W hW θ v hv
  have key := part1 hn p q (Set.range rotL) W (rotL θ) ⟨θ, rfl⟩ v hv
  have e1 : (∀ (θ' : ℝ), ∀ v' ∈ W, cost p q (rotZ θ) v ≤ cost p q (rotZ θ') v') ↔
      (∀ R' ∈ Set.range rotL, ∀ v' ∈ W, cost p q (rotL θ) v ≤ cost p q R' v') := by
    constructor
    · rintro h _ ⟨θ', rfl⟩ v' hv'; exact h θ' v' hv'
    · intro h θ' v' hv'; exact h (rotL θ') ⟨θ', rfl⟩ v' hv'
  have e2 : (∀ R' ∈ Set.range rotL, rotCost W p q (rotL θ) ≤ rotCost W p q R') ↔
      ∀ θ' : ℝ, rotCost W p q (rotL θ) ≤ rotCost W p q (rotL θ') := by
    constructor
    · intro h θ'; exact h _ ⟨θ', rfl⟩
    · rintro h _ ⟨θ', rfl⟩; exact h θ'
  rw [e1, key, e2]
  simp only [rotCost_eq hn p q W hW]
  rw [trig]
  rfl
