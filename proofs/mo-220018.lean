import OMAStatements.S_mo_220018
import Mathlib

namespace MO220018

open Matrix OMA.S_mo_220018

section L2
open scoped Matrix.Norms.L2Operator

lemma sa_norm_le {n : Type*} [Fintype n] [DecidableEq n] (a : Matrix n n ℂ) (ha : IsSelfAdjoint a)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ μ ∈ spectrum ℂ a, ‖μ‖ ≤ r) : ‖a‖ ≤ r := by
  have h1 := ha.spectralRadius_eq_nnnorm
  have h2 : spectralRadius ℂ a ≤ ((Real.toNNReal r : NNReal) : ENNReal) := by
    unfold spectralRadius
    refine iSup₂_le fun μ hμ => ?_
    exact ENNReal.coe_le_coe.mpr ((Real.le_toNNReal_iff_coe_le hr).mpr (h μ hμ))
  rw [h1] at h2
  exact (Real.le_toNNReal_iff_coe_le hr).mp (ENNReal.coe_le_coe.mp h2)

end L2

lemma affine_mem {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] (h2 : (2 : 𝕜) ≠ 0) (a : A) (z : 𝕜) :
    (2 * z - 1) ∈ spectrum 𝕜 ((2 : 𝕜) • a - 1) ↔ z ∈ spectrum 𝕜 a := by
  rw [spectrum.mem_iff, spectrum.mem_iff]
  have : algebraMap 𝕜 A (2 * z - 1) - ((2 : 𝕜) • a - 1)
      = (Units.mk0 2 h2) • (algebraMap 𝕜 A z - a) := by
    simp [Algebra.algebraMap_eq_smul_one, Units.smul_def, smul_sub, sub_smul, mul_smul]
  rw [this, isUnit_smul_iff]

lemma exists_eigvec {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (μ : ℂ)
    (h : μ ∈ spectrum ℂ M) : ∃ w : n → ℂ, w ≠ 0 ∧ M *ᵥ w = μ • w := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at h
  obtain ⟨w, hw, hw2⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine ⟨w, hw, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hw2
  rw [← hw2, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma sa_of_symm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    IsSelfAdjoint ((2 : ℂ) • A.map Complex.ofRealHom - 1) := by
  rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
  ext i j
  have := hA.apply i j
  simp only [star_trivial] at this
  by_cases hij : i = j
  · subst hij
    simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij, this]

lemma blockD_symm (d c : ℕ) (κ : ℝ) (x : Fin d → Fin c → ℝ) : (blockD κ x).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  obtain ⟨j1, b1⟩ := i
  obtain ⟨j2, b2⟩ := j
  simp only [blockD, star_trivial]
  by_cases h : j1 = j2
  · subst h
    simp [eq_comm, mul_comm]
  · simp [h, Ne.symm h]

lemma D_row (d c : ℕ) (κ : ℝ) (x : Fin d → Fin c → ℝ) (w : Fin d × Fin c → ℂ) (j : Fin d)
    (b : Fin c) :
    ((blockD κ x).map Complex.ofRealHom *ᵥ w) (j, b) =
      if κ < blockNorm x j then
        ((1 - κ / blockNorm x j : ℝ) : ℂ) * w (j, b) +
          ((κ / blockNorm x j * x j b / (blockNorm x j) ^ 2 : ℝ) : ℂ) *
            ∑ b', (x j b' : ℂ) * w (j, b')
      else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · split_ifs with h
    · simp only [Matrix.map_apply, blockD, h, and_true, if_true,
        Complex.ofRealHom_eq_coe]
      have key : ∀ b' : Fin c,
          (((if b = b' then (1 : ℝ) else 0) - κ / blockNorm x j *
            ((if b = b' then (1 : ℝ) else 0) - x j b * x j b' / blockNorm x j ^ 2) : ℝ) : ℂ)
            * w (j, b') =
          (if b = b' then ((1 - κ / blockNorm x j : ℝ) : ℂ) * w (j, b') else 0) +
            ((κ / blockNorm x j * x j b / blockNorm x j ^ 2 : ℝ) : ℂ) *
              ((x j b' : ℂ) * w (j, b')) := by
        intro b'
        split_ifs <;> push_cast <;> ring
      simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        ← Finset.mul_sum]
    · simp [blockD, h]
  · intro j' _ hj'
    simp [blockD, Ne.symm hj']
  · simp

lemma D_eig (d c : ℕ) (κ : ℝ) (hκ : 0 < κ) (x : Fin d → Fin c → ℝ) (w : Fin d × Fin c → ℂ)
    (hw : w ≠ 0) (ν : ℂ) (h : (blockD κ x).map Complex.ofRealHom *ᵥ w = ν • w) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ν = (r : ℂ) := by
  obtain ⟨⟨j, a⟩, hja⟩ := Function.ne_iff.mp hw
  simp only [Pi.zero_apply] at hja
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = ∑ b', (x j b' : ℂ) * w (j, b') := ⟨_, rfl⟩
  have hrow : ∀ b, (if κ < blockNorm x j then
        ((1 - κ / blockNorm x j : ℝ) : ℂ) * w (j, b) +
          ((κ / blockNorm x j * x j b / (blockNorm x j) ^ 2 : ℝ) : ℂ) * s
      else 0) = ν * w (j, b) := by
    intro b
    rw [hs, ← D_row, h]
    rfl
  by_cases hact : κ < blockNorm x j
  · simp only [hact, if_true] at hrow
    have hN2 : ∑ b, (x j b) ^ 2 = (blockNorm x j) ^ 2 := by
      rw [blockNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = blockNorm x j := ⟨_, rfl⟩
    rw [← hN] at hrow hN2 hact
    have hNpos : 0 < N := hκ.trans hact
    have e1 : ∑ b, (x j b : ℂ) * (ν * w (j, b)) = ν * s := by
      rw [hs, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    have e2 : ∑ b, (x j b : ℂ) * (((1 - κ / N : ℝ) : ℂ) * w (j, b) +
        ((κ / N * x j b / N ^ 2 : ℝ) : ℂ) * s) = s := by
      have e : ∀ b, (x j b : ℂ) * (((1 - κ / N : ℝ) : ℂ) * w (j, b) +
          ((κ / N * x j b / N ^ 2 : ℝ) : ℂ) * s) =
          ((1 - κ / N : ℝ) : ℂ) * ((x j b : ℂ) * w (j, b)) +
            ((κ / N / N ^ 2 : ℝ) : ℂ) * s * (((x j b) ^ 2 : ℝ) : ℂ) := by
        intro b
        push_cast
        ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← hs, ← Complex.ofReal_sum, hN2]
      have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
      push_cast
      field_simp
      ring
    have e3 : ν * s = s := by
      rw [← e1, ← e2]
      exact Finset.sum_congr rfl fun b _ => by rw [hrow b]
    have e4 : (ν - 1) * s = 0 := by rw [sub_mul, e3, one_mul, sub_self]
    rcases mul_eq_zero.mp e4 with h1 | h1
    · exact ⟨1, zero_le_one, le_refl _, by rw [sub_eq_zero.mp h1]; simp⟩
    · have ha := hrow a
      rw [h1, mul_zero, add_zero] at ha
      refine ⟨1 - κ / N, ?_, ?_, (mul_right_cancel₀ hja ha).symm⟩
      · rw [sub_nonneg, div_le_one hNpos]
        exact hact.le
      · have : 0 ≤ κ / N := div_nonneg hκ.le hNpos.le
        linarith
  · simp only [hact, if_false] at hrow
    have ha := hrow a
    rcases mul_eq_zero.mp ha.symm with h1 | h1
    · exact ⟨0, le_refl _, zero_le_one, by simp [h1]⟩
    · exact absurd h1 hja

section L2b
open scoped Matrix.Norms.L2Operator

theorem part2 (d c : ℕ) (hd : 0 < d) (hc : 0 < c) (κ : ℝ) (hκ : 0 < κ) (x : Fin d → Fin c → ℝ)
    (G : Matrix (Fin d × Fin c) (Fin d × Fin c) ℝ) (hG : G.PosSemidef) (R : ℝ) (hR : 0 ≤ R)
    (hspec : ∀ l ∈ spectrum ℝ (G.map Complex.ofRealHom), |2 * l - 1| ≤ R)
    (z : ℂ) (hz : z ∈ spectrum ℂ ((productAB κ x G).map Complex.ofRealHom)) :
    ‖2 * z - 1‖ ≤ R := by
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero c := ⟨hc.ne'⟩
  have hSsa := sa_of_symm G hG.isHermitian
  have hTsa := sa_of_symm (blockD κ x) (blockD_symm d c κ x)
  have hprod : (2 : ℂ) • (productAB κ x G).map Complex.ofRealHom - 1 =
      ((2 : ℂ) • G.map Complex.ofRealHom - 1) * ((2 : ℂ) • (blockD κ x).map Complex.ofRealHom - 1) := by
    have e : (productAB κ x G).map Complex.ofRealHom =
        G.map Complex.ofRealHom * (blockD κ x).map Complex.ofRealHom +
          (1 - G.map Complex.ofRealHom) * (1 - (blockD κ x).map Complex.ofRealHom) := by
      simp [productAB, Matrix.map_add, Matrix.map_mul, Matrix.map_sub]
    rw [e]
    simp only [two_smul]
    noncomm_ring
  have h1 : (2 * z - 1) ∈ spectrum ℂ (((2 : ℂ) • G.map Complex.ofRealHom - 1) *
      ((2 : ℂ) • (blockD κ x).map Complex.ofRealHom - 1)) := by
    rw [← hprod]
    exact (affine_mem two_ne_zero _ _).mpr hz
  have hS : ‖(2 : ℂ) • G.map Complex.ofRealHom - 1‖ ≤ R := by
    refine sa_norm_le _ hSsa R hR fun μ hμ => ?_
    have hre : μ = (μ.re : ℂ) := hSsa.mem_spectrum_eq_re hμ
    have h3 : (μ.re : ℂ) = 2 * (((μ.re + 1) / 2 : ℝ) : ℂ) - 1 := by
      push_cast
      ring
    rw [hre, h3, affine_mem two_ne_zero] at hμ
    have h4 : (μ.re + 1) / 2 ∈ spectrum ℝ (G.map Complex.ofRealHom) :=
      (spectrum.algebraMap_mem_iff ℂ).mp hμ
    have h5 := hspec _ h4
    rw [hre, Complex.norm_real, Real.norm_eq_abs]
    have : 2 * ((μ.re + 1) / 2) - 1 = μ.re := by ring
    rwa [this] at h5
  have hT : ‖(2 : ℂ) • (blockD κ x).map Complex.ofRealHom - 1‖ ≤ 1 := by
    refine sa_norm_le _ hTsa 1 zero_le_one fun μ hμ => ?_
    have h3 : μ = 2 * ((μ + 1) / 2) - 1 := by ring
    rw [h3, affine_mem two_ne_zero] at hμ
    obtain ⟨w, hw, hw2⟩ := exists_eigvec _ _ hμ
    obtain ⟨r, hr0, hr1, hr⟩ := D_eig d c κ hκ x w hw _ hw2
    have h4 : μ = ((2 * r - 1 : ℝ) : ℂ) := by
      push_cast
      rw [← hr]
      ring
    rw [h4, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  calc ‖2 * z - 1‖ ≤ ‖((2 : ℂ) • G.map Complex.ofRealHom - 1) *
        ((2 : ℂ) • (blockD κ x).map Complex.ofRealHom - 1)‖ := spectrum.norm_le_norm_of_mem h1
    _ ≤ ‖(2 : ℂ) • G.map Complex.ofRealHom - 1‖ *
        ‖(2 : ℂ) • (blockD κ x).map Complex.ofRealHom - 1‖ := norm_mul_le _ _
    _ ≤ R * 1 := mul_le_mul hS hT (norm_nonneg _) hR
    _ = R := mul_one R

end L2b

noncomputable def x0 : Fin 2 → Fin 1 → ℝ := fun j _ => if j = 0 then 2 else 0

noncomputable def e0 : Fin 2 × Fin 1 → ℝ := fun i => if i.1 = 0 then 1 else 0

noncomputable def e1 : Fin 2 × Fin 1 → ℝ := fun i => if i.1 = 0 then 0 else 1

lemma bn0 : blockNorm x0 0 = 2 := by
  simp [blockNorm, x0]

lemma bn1 : blockNorm x0 1 = 0 := by
  simp [blockNorm, x0]

lemma blockD_x0 : blockD 1 x0 = Matrix.diagonal e0 := by
  ext ⟨j, a⟩ ⟨j', b⟩
  have hab : a = b := Subsingleton.elim _ _
  subst hab
  fin_cases j <;> fin_cases j' <;> norm_num [blockD, bn0, bn1, x0, e0, Matrix.diagonal]

lemma prodAB_diag (g : Fin 2 × Fin 1 → ℝ) :
    productAB 1 x0 (Matrix.diagonal g) =
      Matrix.diagonal (fun i => g i * e0 i + (1 - g i) * (1 - e0 i)) := by
  have h1 : (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) = Matrix.diagonal (fun _ => 1) :=
    Matrix.diagonal_one.symm
  rw [productAB, blockD_x0, h1, Matrix.diagonal_sub, Matrix.diagonal_sub,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]

lemma one_sub_e0 : (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) - Matrix.diagonal e0 =
    Matrix.diagonal e1 := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  congr 1
  funext i
  simp only [e0, e1]
  split_ifs <;> norm_num

lemma one_sub_e1 : (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) - Matrix.diagonal e1 =
    Matrix.diagonal e0 := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  congr 1
  funext i
  simp only [e0, e1]
  split_ifs <;> norm_num

lemma psd_e0 : (Matrix.diagonal e0).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i => by
    simp only [e0, Pi.zero_apply]
    split_ifs <;> norm_num

lemma psd_e1 : (Matrix.diagonal e1).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i => by
    simp only [e1, Pi.zero_apply]
    split_ifs <;> norm_num

theorem part1 : ¬ SpectralDetermination := by
  intro h
  have key := h 2 1 (by norm_num) (by norm_num) 1 one_pos x0 ?_ (Matrix.diagonal e0)
    (Matrix.diagonal e1) psd_e0 (one_sub_e0 ▸ psd_e1) psd_e1 (one_sub_e1 ▸ psd_e0) ?_
  · have h1 : productAB 1 x0 (Matrix.diagonal e0) = 1 := by
      rw [prodAB_diag, ← Matrix.diagonal_one]
      congr 1
      funext i
      simp only [e0]
      split_ifs <;> norm_num
    have h2 : productAB 1 x0 (Matrix.diagonal e1) = 0 := by
      rw [prodAB_diag, ← Matrix.diagonal_zero]
      congr 1
      funext i
      simp only [e0, e1]
      split_ifs <;> norm_num
    rw [h1, h2, Matrix.charpoly_one, Matrix.charpoly_zero] at key
    have := congrArg (Polynomial.eval 0) key
    simp at this
  · intro j
    fin_cases j
    · simp [bn0]
    · simp [bn1]
  · rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal, Fintype.prod_prod_type,
      Fintype.prod_prod_type]
    simp [Fin.prod_univ_two, e0, e1]
    ring

end MO220018

theorem OMA.solution : type_of% @OMA.S_mo_220018.main := by
  exact ⟨MO220018.part1, fun d c hd hc κ hκ x _ G hG _ R hR hspec z hz =>
    MO220018.part2 d c hd hc κ hκ x G hG R hR hspec z hz⟩
