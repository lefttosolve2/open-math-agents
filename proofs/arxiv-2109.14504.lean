import OMAStatements.S_arxiv_2109_14504
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2109.14504`: Quasi-norm recovery error versus the radius of a section

Let `K ⊆ V m` be symmetric (`-K = K`) with `K + K ⊆ CK • K` (`CK ≥ 2`), `N : V m →ₗ[ℝ] V n`,
and `q : V m → ℝ≥0` an absolutely homogeneous `CX`-quasi-norm (`CX > 0`).

- **Lower bound:** Fix any recovery map `φ : V n → V m` and any `x ∈ K ∩ ker N`. Then `-x ∈ K`
  and `N (-x) = 0 = N x`, so `2 • x = (x - φ (N x)) + -((-x) - φ (N (-x)))`. Applying the
  quasi-triangle inequality and `q (-w) = q w` gives
  `2 * q x ≤ CX * (q (x - φ (N x)) + q ((-x) - φ (N (-x)))) ≤ 2 * CX * sup_{y ∈ K} q (y - φ (N y))`.
  Canceling `2` and taking suprema over `x` and infima over `φ` yields
  `CX⁻¹ * sectionRadius K N q ≤ recoveryError K N q`.

- **Upper bound:** Choose `φ : V n → V m` selecting for each `y ∈ N '' K` some `x₀ ∈ K` with
  `N x₀ = y`. For every `x ∈ K`, both `x` and `-φ (N x)` lie in `K`, so `x - φ (N x) = CK • z`
  for some `z ∈ K`. Since `CK ≥ 2 > 0` and `N (x - φ (N x)) = 0`, we have `z ∈ K ∩ ker N`,
  whence `q (x - φ (N x)) = CK * q z ≤ CK * sectionRadius K N q`.
-/

namespace OMA.S_arxiv_2109_14504.ProofAux

open scoped NNReal ENNReal

private lemma main_proof : ∀ (m n : ℕ) (K : Set (V m)) (N : V m →ₗ[ℝ] V n)
    (q : V m → ℝ≥0) (CK CX : ℝ≥0),
    2 ≤ CK → 0 < CX →
    (∀ x ∈ K, -x ∈ K) →
    (∀ x ∈ K, ∀ y ∈ K, ∃ z ∈ K, x + y = (CK : ℝ) • z) →
    (∀ x, q x = 0 ↔ x = 0) →
    (∀ (a : ℝ) x, q (a • x) = ‖a‖₊ * q x) →
    (∀ x y, q (x + y) ≤ CX * (q x + q y)) →
    (CX : ℝ≥0∞)⁻¹ * sectionRadius K N q ≤ recoveryError K N q ∧
      recoveryError K N q ≤ (CK : ℝ≥0∞) * sectionRadius K N q := by
  intro m n K N q CK CX hCK hCX hsym hadd _ hq_smul hq_tri
  have hneg : ∀ w : V m, q (-w) = q w := by
    intro w
    have h := hq_smul (-1 : ℝ) w
    rw [neg_one_smul, nnnorm_neg, nnnorm_one, one_mul] at h
    exact h
  constructor
  · have hCX0 : (CX : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hCX.ne'
    have hCXtop : (CX : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    unfold recoveryError
    refine le_iInf fun φ => ?_
    rw [ENNReal.inv_mul_le_iff hCX0 hCXtop]
    unfold sectionRadius
    refine iSup₂_le fun x hx => ?_
    rcases hx with ⟨hxK, hxker⟩
    have hNx0 : N x = 0 := LinearMap.mem_ker.1 hxker
    have hNx : N (-x) = N x := by rw [map_neg, hNx0, neg_zero]
    have h2x : (2 : ℝ) • x = (x - φ (N x)) + -((-x) - φ (N (-x))) := by
      rw [hNx, show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
      abel
    have htwo : ‖(2 : ℝ)‖₊ = (2 : ℝ≥0) := by
      ext
      simp
    have hq2 : q x + q x ≤ CX * (q (x - φ (N x)) + q ((-x) - φ (N (-x)))) := by
      calc q x + q x
          = (2 : ℝ≥0) * q x := (two_mul (q x)).symm
        _ = q ((2 : ℝ) • x) := by rw [hq_smul, htwo]
        _ = q ((x - φ (N x)) + -((-x) - φ (N (-x)))) := by rw [h2x]
        _ ≤ CX * (q (x - φ (N x)) + q (-((-x) - φ (N (-x))))) := hq_tri _ _
        _ = CX * (q (x - φ (N x)) + q ((-x) - φ (N (-x)))) := by rw [hneg]
    have hq2e : (2 : ℝ≥0∞) * (q x : ℝ≥0∞) ≤
        (CX : ℝ≥0∞) * ((q (x - φ (N x)) : ℝ≥0∞) + (q ((-x) - φ (N (-x))) : ℝ≥0∞)) := by
      rw [two_mul]
      simpa only [ENNReal.coe_mul, ENNReal.coe_add] using ENNReal.coe_le_coe.2 hq2
    set M : ℝ≥0∞ := ⨆ (y : V m) (_ : y ∈ K), (q (y - φ (N y)) : ℝ≥0∞)
    have hm1 : (q (x - φ (N x)) : ℝ≥0∞) ≤ M :=
      le_iSup₂ (f := fun (y : V m) (_ : y ∈ K) => (q (y - φ (N y)) : ℝ≥0∞)) x hxK
    have hm2 : (q ((-x) - φ (N (-x))) : ℝ≥0∞) ≤ M :=
      le_iSup₂ (f := fun (y : V m) (_ : y ∈ K) => (q (y - φ (N y)) : ℝ≥0∞)) (-x) (hsym x hxK)
    have h2le : (2 : ℝ≥0∞) * (q x : ℝ≥0∞) ≤ (2 : ℝ≥0∞) * ((CX : ℝ≥0∞) * M) := by
      calc (2 : ℝ≥0∞) * (q x : ℝ≥0∞)
          ≤ (CX : ℝ≥0∞) * ((q (x - φ (N x)) : ℝ≥0∞) + (q ((-x) - φ (N (-x))) : ℝ≥0∞)) := hq2e
        _ ≤ (CX : ℝ≥0∞) * (M + M) := mul_le_mul' le_rfl (add_le_add hm1 hm2)
        _ = (CX : ℝ≥0∞) * ((2 : ℝ≥0∞) * M) := by rw [two_mul]
        _ = (2 : ℝ≥0∞) * ((CX : ℝ≥0∞) * M) := mul_left_comm _ _ _
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) ENNReal.ofNat_ne_top).1 h2le
  · classical
    let φ : V n → V m := fun y => if h : ∃ x₀ ∈ K, N x₀ = y then h.choose else 0
    unfold recoveryError
    refine iInf_le_of_le φ (iSup₂_le fun x hx => ?_)
    have hex : ∃ x₀ ∈ K, N x₀ = N x := ⟨x, hx, rfl⟩
    have hφ : φ (N x) = hex.choose := dif_pos hex
    obtain ⟨z, hzK, hz_eq⟩ := hadd x hx (-hex.choose) (hsym hex.choose hex.choose_spec.1)
    have hz_sub : x - hex.choose = (CK : ℝ) • z := by
      rw [sub_eq_add_neg]
      exact hz_eq
    have hCK_ne : (CK : ℝ) ≠ 0 := by
      have h2 : (2 : ℝ) ≤ (CK : ℝ) := by
        simpa only [NNReal.coe_ofNat] using NNReal.coe_le_coe.2 hCK
      linarith
    have hNz : (CK : ℝ) • N z = 0 := by
      rw [← map_smul, ← hz_sub, map_sub, hex.choose_spec.2, sub_self]
    have hNz0 : N z = 0 := (smul_eq_zero.1 hNz).resolve_left hCK_ne
    have hz_mem : z ∈ K ∩ (N.ker : Set (V m)) := ⟨hzK, LinearMap.mem_ker.2 hNz0⟩
    have hCK_nn : ‖(CK : ℝ)‖₊ = CK := by
      ext
      exact Real.norm_of_nonneg CK.coe_nonneg
    have hq_eq : q (x - φ (N x)) = CK * q z := by
      rw [hφ, hz_sub, hq_smul, hCK_nn]
    rw [hq_eq, ENNReal.coe_mul]
    unfold sectionRadius
    exact mul_le_mul' le_rfl
      (le_iSup₂ (f := fun (y : V m) (_ : y ∈ K ∩ (N.ker : Set (V m))) => (q y : ℝ≥0∞)) z hz_mem)

end OMA.S_arxiv_2109_14504.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_14504.main :=
  OMA.S_arxiv_2109_14504.ProofAux.main_proof
