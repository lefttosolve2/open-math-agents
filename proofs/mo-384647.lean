import OMAStatements.S_mo_384647
import Mathlib

namespace OMA.P_mo_384647

open OMA.S_mo_384647
open Matrix

private lemma norm_eq_one_iff_star_mul {z : ℂ} : ‖z‖ = 1 ↔ star z * z = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  constructor
  · intro h; norm_cast; rw [h]; norm_num
  · intro h
    have h1 : ‖z‖ ^ 2 = 1 := by exact_mod_cast h
    have h0 : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith

private lemma norm_eq_one_iff_mul_star {z : ℂ} : ‖z‖ = 1 ↔ z * star z = 1 := by
  rw [mul_comm]; exact norm_eq_one_iff_star_mul

private lemma exists_circle_sqrt {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ μ ^ 2 = w := by
  refine ⟨Complex.exp ((w.arg / 2 : ℝ) * Complex.I), ?_, ?_⟩
  · exact Complex.norm_exp_ofReal_mul_I _
  · rw [sq, ← Complex.exp_add]
    have h1 : ((w.arg / 2 : ℝ) : ℂ) * Complex.I + ((w.arg / 2 : ℝ) : ℂ) * Complex.I =
        (w.arg : ℂ) * Complex.I := by push_cast; ring
    rw [h1]
    have h2 := Complex.norm_mul_exp_arg_mul_I w
    rw [hw] at h2
    simpa using h2

private lemma exists_circle_fourth_root {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ α ^ 4 = w := by
  obtain ⟨μ, hμ, hμ2⟩ := exists_circle_sqrt hw
  obtain ⟨α, hα, hα2⟩ := exists_circle_sqrt hμ
  refine ⟨α, hα, ?_⟩
  calc α ^ 4 = (α ^ 2) ^ 2 := by ring
    _ = μ ^ 2 := by rw [hα2]
    _ = w := hμ2

private lemma mul_conj_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A ∈ Matrix.unitaryGroup n ℂ) : A * Aᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hA

private lemma conj_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A ∈ Matrix.unitaryGroup n ℂ) : Aᴴ * A = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp hA

private lemma det_eq_one_of_SU {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A ∈ Matrix.specialUnitaryGroup n ℂ) : A.det = 1 :=
  (Matrix.mem_specialUnitaryGroup_iff.mp hA).2

private lemma det_norm_one_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A ∈ Matrix.unitaryGroup n ℂ) : ‖A.det‖ = 1 := by
  rw [norm_eq_one_iff_mul_star]
  have h1 : A * Aᴴ = 1 := mul_conj_eq_one hA
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h2
  simpa [Complex.star_def] using h2

private lemma conj_mem_SU4 (A : Matrix.specialUnitaryGroup (Fin 4) ℂ) :
    A.1.map (starRingEnd ℂ) ∈ Matrix.specialUnitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff]
    change A.1.map (starRingEnd ℂ) * (A.1.map (starRingEnd ℂ))ᴴ = 1
    have hA : A.1 * A.1ᴴ = 1 := mul_conj_eq_one A.2.1
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => star (M i j)) hA
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.map_apply,
      map_sum, map_mul, Complex.star_def] at hij ⊢
    convert hij using 1
    by_cases h : i = j <;> simp [h]
  · rw [show A.1.map (starRingEnd ℂ) = (starRingEnd ℂ).mapMatrix A.1 from rfl,
      ← RingHom.map_det, det_eq_one_of_SU A.2, map_one]

private lemma rhoMat_mul (A₁ A₂ : Matrix (Fin 4) (Fin 4) ℂ)
    (B₁ B₂ C₁ C₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    rhoMat A₁ B₁ C₁ * rhoMat A₂ B₂ C₂ = rhoMat (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) := by
  ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
  simp only [Matrix.mul_apply, rhoMat, Fintype.sum_prod_type]
  by_cases hs : s₁ = s₂
  · subst hs
    rw [Finset.sum_eq_single s₁]
    · by_cases h0 : s₁ = 0
      · subst h0
        simp only [↓reduceIte, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; ring
      · simp only [h0, ↓reduceIte, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [Complex.star_def, map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        simp only [map_mul, ← Complex.star_def]; ring
    · intro s _ hne
      simp [hne, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hs, ↓reduceIte]
    apply Finset.sum_eq_zero; intro s _
    by_cases h1 : s₁ = s
    · subst h1; simp [hs]
    · simp [h1]

private lemma rhoMat_one : rhoMat 1 1 1 = 1 := by
  ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
  simp only [rhoMat, Matrix.one_apply, Prod.mk.injEq]
  by_cases hs : s₁ = s₂ <;> by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
    simp [hs, hi, hj]

private lemma rhoMat_conjTranspose (A : Matrix (Fin 4) (Fin 4) ℂ)
    (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    (rhoMat A B C)ᴴ = rhoMat Aᴴ Bᴴ Cᴴ := by
  ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
  simp only [Matrix.conjTranspose_apply, rhoMat]
  by_cases hs : s₁ = s₂
  · subst hs
    by_cases h0 : s₁ = 0
    · subst h0; simp
    · simp [h0]
  · have hs' : s₂ ≠ s₁ := Ne.symm hs
    simp [hs, hs']

private lemma rhoMat_mem_unitaryGroup {A : Matrix (Fin 4) (Fin 4) ℂ}
    {B C : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin 4) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hC : C ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    rhoMat A B C ∈ Matrix.unitaryGroup Idx ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change rhoMat A B C * (rhoMat A B C)ᴴ = 1
  rw [rhoMat_conjTranspose, rhoMat_mul, mul_conj_eq_one hA,
    mul_conj_eq_one hB, mul_conj_eq_one hC, rhoMat_one]

private def rhoU (A : Matrix.specialUnitaryGroup (Fin 4) ℂ)
    (B C : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix.unitaryGroup Idx ℂ :=
  ⟨rhoMat A.1 B.1 C.1, rhoMat_mem_unitaryGroup A.2.1 B.2.1 C.2.1⟩

private lemma rhoU_mem_HSet (A : Matrix.specialUnitaryGroup (Fin 4) ℂ)
    (B C : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    rhoU A B C ∈ HSet :=
  ⟨A, B, C, rfl⟩

private lemma swapMat_conjTranspose : swapMatᴴ = swapMat := by
  ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
  simp only [Matrix.conjTranspose_apply, swapMat]
  fin_cases s₁ <;> fin_cases s₂ <;> by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
  all_goals first
    | (subst hi; subst hj; simp)
    | (subst hi; simp [hj, Ne.symm hj])
    | (subst hj; simp [hi, Ne.symm hi])
    | simp [hi, Ne.symm hi]

private lemma swapMat_mul_swapMat : swapMat * swapMat = 1 := by
  ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
  simp only [Matrix.mul_apply, swapMat, Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
  fin_cases s₁ <;> fin_cases s₂
  · rw [Fin.sum_univ_two]
    simp only [Fin.zero_eta, ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, zero_add, Fin.zero_eq_one_iff, true_and]
    rw [Finset.sum_eq_single i₁]
    · rw [Finset.sum_eq_single j₁]
      · by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
      · intro j _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Fin.sum_univ_two]; simp
  · rw [Fin.sum_univ_two]; simp
  · rw [Fin.sum_univ_two]
    simp only [Fin.mk_one, ne_eq, Fin.one_eq_zero_iff, true_and, not_true_eq_false, false_and,
      ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i₁]
    · rw [Finset.sum_eq_single j₁]
      · by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
      · intro j _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

private def swapU : Matrix.unitaryGroup Idx ℂ :=
  ⟨swapMat, by
    rw [Matrix.mem_unitaryGroup_iff]
    change swapMat * swapMatᴴ = 1
    rw [swapMat_conjTranspose, swapMat_mul_swapMat]⟩

private lemma swapMat_mul_rhoMat_mul_swapMat (A : Matrix (Fin 4) (Fin 4) ℂ)
    (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    swapMat * rhoMat A B C * swapMat = rhoMat (A.map (starRingEnd ℂ)) C B := by
  have hL : ∀ (M : Matrix Idx Idx ℂ) s₁ i₁ j₁ s₂ i₂ j₂,
      (swapMat * M) (s₁, i₁, j₁) (s₂, i₂, j₂) = M (1 - s₁, i₁, j₁) (s₂, i₂, j₂) := by
    intro M s₁ i₁ j₁ s₂ i₂ j₂
    simp only [Matrix.mul_apply, swapMat, Fintype.sum_prod_type]
    rw [Fin.sum_univ_two]
    fin_cases s₁
    · simp only [Fin.zero_eta, ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_mul,
        Finset.sum_const_zero, zero_add, Fin.zero_eq_one_iff, sub_zero]
      rw [Finset.sum_eq_single i₁]
      · rw [Finset.sum_eq_single j₁]
        · simp
        · intro j _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [Fin.mk_one, ne_eq, Fin.one_eq_zero_iff, not_true_eq_false, false_and,
        ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero, sub_self]
      rw [Finset.sum_eq_single i₁]
      · rw [Finset.sum_eq_single j₁]
        · simp
        · intro j _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∀ (M : Matrix Idx Idx ℂ) s₁ i₁ j₁ s₂ i₂ j₂,
      (M * swapMat) (s₁, i₁, j₁) (s₂, i₂, j₂) = M (s₁, i₁, j₁) (1 - s₂, i₂, j₂) := by
    intro M s₁ i₁ j₁ s₂ i₂ j₂
    simp only [Matrix.mul_apply, swapMat, Fintype.sum_prod_type]
    rw [Fin.sum_univ_two]
    fin_cases s₂
    · simp only [Fin.zero_eta, ne_eq, not_true_eq_false, false_and, ↓reduceIte, mul_zero,
        Finset.sum_const_zero, zero_add, Fin.one_eq_zero_iff, sub_zero]
      rw [Finset.sum_eq_single i₂]
      · rw [Finset.sum_eq_single j₂]
        · simp
        · intro j _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [Fin.mk_one, ne_eq, Fin.zero_eq_one_iff, not_true_eq_false, false_and,
        ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, sub_self]
      rw [Finset.sum_eq_single i₂]
      · rw [Finset.sum_eq_single j₂]
        · simp
        · intro j _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
  rw [hR, hL]
  fin_cases s₁ <;> fin_cases s₂ <;> simp [rhoMat]

private lemma blockScalar_mul (z₁ z₂ : ℂ) (M : Matrix Idx Idx ℂ) :
    blockScalar z₁ z₂ * M =
      fun (s₁, i₁, j₁) p₂ => (if s₁ = 0 then z₁ else z₂) * M (s₁, i₁, j₁) p₂ := by
  ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
  simp only [Matrix.mul_apply, blockScalar, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s₁]
  · rw [Finset.sum_eq_single i₁]
    · rw [Finset.sum_eq_single j₁]
      · simp
      · intro j _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro s _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mul_blockScalar (M : Matrix Idx Idx ℂ) (z₁ z₂ : ℂ) :
    M * blockScalar z₁ z₂ =
      fun p₁ (s₂, i₂, j₂) => M p₁ (s₂, i₂, j₂) * (if s₂ = 0 then z₁ else z₂) := by
  ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
  simp only [Matrix.mul_apply, blockScalar, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s₂]
  · rw [Finset.sum_eq_single i₂]
    · rw [Finset.sum_eq_single j₂]
      · simp
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro s _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma blockScalar_comm_rhoMat (z₁ z₂ : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    blockScalar z₁ z₂ * rhoMat A B C = rhoMat A B C * blockScalar z₁ z₂ := by
  rw [blockScalar_mul, mul_blockScalar]
  ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
  by_cases hs : s₁ = s₂
  · subst hs
    by_cases h0 : s₁ = 0 <;> simp [rhoMat, h0] <;> ring
  · simp [rhoMat, hs]

private lemma blockScalar_mem_unitaryGroup {z₁ z₂ : ℂ} (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1) :
    blockScalar z₁ z₂ ∈ Matrix.unitaryGroup Idx ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change blockScalar z₁ z₂ * (blockScalar z₁ z₂)ᴴ = 1
  rw [blockScalar_mul]
  ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
  simp only [Matrix.conjTranspose_apply, blockScalar, Matrix.one_apply, Prod.mk.injEq]
  by_cases hs : s₁ = s₂ <;> by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
  · subst hs hi hj
    by_cases h0 : s₁ = 0
    · simp only [h0, ↓reduceIte]
      exact norm_eq_one_iff_mul_star.mp h₁
    · simp only [h0, ↓reduceIte]
      exact norm_eq_one_iff_mul_star.mp h₂
  · simp [hs, hi, hj, Ne.symm hj]
  · simp [hs, hi, Ne.symm hi, hj]
  · simp [hs, hi, Ne.symm hi, hj]
  · simp [hs, Ne.symm hs]
  · simp [hs, Ne.symm hs]
  · simp [hs, Ne.symm hs]
  · simp [hs, Ne.symm hs]

-- Explicit SU(2) and SU(4) test matrices

private def su2NegOne : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨-1, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1)ᴴ = 1; simp
    · simp [Matrix.det_neg]⟩

private def su2DiagI : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![Complex.I, -Complex.I], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · change Matrix.diagonal ![Complex.I, -Complex.I] * (Matrix.diagonal ![Complex.I, -Complex.I])ᴴ = 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.det_diagonal, Fin.prod_univ_two]⟩

private def su2Swap : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![0, -1; 1, 0], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · change !![(0 : ℂ), -1; 1, 0] * !![(0 : ℂ), -1; 1, 0]ᴴ = 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.det_fin_two]⟩

private def su4Diag1 : Matrix.specialUnitaryGroup (Fin 4) ℂ :=
  ⟨Matrix.diagonal ![Complex.I, -Complex.I, 1, 1], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · change Matrix.diagonal ![Complex.I, -Complex.I, 1, 1] *
          (Matrix.diagonal ![Complex.I, -Complex.I, 1, 1])ᴴ = 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
    · simp [Matrix.det_diagonal, Fin.prod_univ_four]⟩

private def su4Diag2 : Matrix.specialUnitaryGroup (Fin 4) ℂ :=
  ⟨Matrix.diagonal ![Complex.I, 1, -Complex.I, 1], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · change Matrix.diagonal ![Complex.I, 1, -Complex.I, 1] *
          (Matrix.diagonal ![Complex.I, 1, -Complex.I, 1])ᴴ = 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
    · simp [Matrix.det_diagonal, Fin.prod_univ_four]⟩

private noncomputable def cInvSqrt2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private lemma cInvSqrt2_conj : (starRingEnd ℂ) cInvSqrt2 = cInvSqrt2 := by
  simp [cInvSqrt2]

private lemma cInvSqrt2_sq : cInvSqrt2 * cInvSqrt2 = (2 : ℂ)⁻¹ := by
  simp only [cInvSqrt2, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private noncomputable def su4Rot01 : Matrix.specialUnitaryGroup (Fin 4) ℂ :=
  let s := cInvSqrt2
  ⟨!![s, -s, 0, 0; s, s, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · change !![s, -s, 0, 0; s, s, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] *
          !![s, -s, 0, 0; s, s, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]ᴴ = 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, s, cInvSqrt2_conj] <;>
        try (rw [cInvSqrt2_sq]; norm_num)
    · rw [Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, s]
      rw [cInvSqrt2_sq]; norm_num⟩

private noncomputable def su4Rot12 : Matrix.specialUnitaryGroup (Fin 4) ℂ :=
  let s := cInvSqrt2
  ⟨!![1, 0, 0, 0; 0, s, -s, 0; 0, s, s, 0; 0, 0, 0, 1], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · change !![1, 0, 0, 0; 0, s, -s, 0; 0, s, s, 0; 0, 0, 0, 1] *
          !![1, 0, 0, 0; 0, s, -s, 0; 0, s, s, 0; 0, 0, 0, 1]ᴴ = 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, s, cInvSqrt2_conj] <;>
        try (rw [cInvSqrt2_sq]; norm_num)
    · rw [Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, s]
      rw [cInvSqrt2_sq]; norm_num⟩

private noncomputable def su4Rot23 : Matrix.specialUnitaryGroup (Fin 4) ℂ :=
  let s := cInvSqrt2
  ⟨!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, s, -s; 0, 0, s, s], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · change !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, s, -s; 0, 0, s, s] *
          !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, s, -s; 0, 0, s, s]ᴴ = 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, s, cInvSqrt2_conj] <;>
        try (rw [cInvSqrt2_sq]; norm_num)
    · rw [Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, s]
      rw [cInvSqrt2_sq]; norm_num⟩

-- Helper: any 4x4 matrix commuting with the squares of su4Diag1, su4Diag2, su4Rot01, su4Rot12, su4Rot23 is scalar
private lemma scalar_of_comm_su4_squares {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hcomm : ∀ A : Matrix.specialUnitaryGroup (Fin 4) ℂ, M * (A.1 * A.1) = (A.1 * A.1) * M) :
    ∃ μ : ℂ, M = μ • 1 := by
  have hd1 : (su4Diag1.1 * su4Diag1.1) = Matrix.diagonal ![-1, -1, 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [su4Diag1, Matrix.mul_apply, Fin.sum_univ_four]
  have hd2 : (su4Diag2.1 * su4Diag2.1) = Matrix.diagonal ![-1, 1, -1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [su4Diag2, Matrix.mul_apply, Fin.sum_univ_four]
  have hr01 : (su4Rot01.1 * su4Rot01.1) = !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [su4Rot01, Matrix.mul_apply, Fin.sum_univ_four] <;>
      try (rw [cInvSqrt2_sq]; norm_num)
  have hr12 : (su4Rot12.1 * su4Rot12.1) = !![1, 0, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [su4Rot12, Matrix.mul_apply, Fin.sum_univ_four] <;>
      try (rw [cInvSqrt2_sq]; norm_num)
  have hr23 : (su4Rot23.1 * su4Rot23.1) = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [su4Rot23, Matrix.mul_apply, Fin.sum_univ_four] <;>
      try (rw [cInvSqrt2_sq]; norm_num)
  have hc1 := hcomm su4Diag1; rw [hd1] at hc1
  have hc2 := hcomm su4Diag2; rw [hd2] at hc2
  have hc01 := hcomm su4Rot01; rw [hr01] at hc01
  have hc12 := hcomm su4Rot12; rw [hr12] at hc12
  have hc23 := hcomm su4Rot23; rw [hr23] at hc23
  have hoff : ∀ i j : Fin 4, i ≠ j → M i j = 0 := by
    intro i j hij
    have e1 := congrFun (congrFun hc1 i) j
    have e2 := congrFun (congrFun hc2 i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at e1 e2
    fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at e1 e2 ⊢
    all_goals first
      | exact absurd rfl hij
      | (simp at e1; exact mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by linear_combination -e1))
      | (simp at e1; exact mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by linear_combination e1))
      | (simp at e2; exact mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by linear_combination -e2))
      | (simp at e2; exact mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by linear_combination e2))
  have h01 : M 0 0 = M 1 1 := by
    have e := congrFun (congrFun hc01 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_four, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_two, Fin.isValue] at e
    simp [hoff 0 2 (by decide), hoff 0 3 (by decide),
          hoff 2 1 (by decide), hoff 3 1 (by decide)] at e
    exact e
  have h12 : M 1 1 = M 2 2 := by
    have e := congrFun (congrFun hc12 1) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_four, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_two, Fin.isValue] at e
    simp [hoff 1 0 (by decide), hoff 1 3 (by decide),
          hoff 0 2 (by decide), hoff 3 2 (by decide)] at e
    exact e
  have h23 : M 2 2 = M 3 3 := by
    have e := congrFun (congrFun hc23 2) 3
    simp only [Matrix.mul_apply, Fin.sum_univ_four, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_two, Fin.isValue] at e
    simp [hoff 2 0 (by decide), hoff 2 1 (by decide),
          hoff 0 3 (by decide), hoff 1 3 (by decide)] at e
    exact e
  refine ⟨M 0 0, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> simp [h01, h12, h23]
  · simp [hoff i j hij, hij]

-- Part 3: Kernel of rhoMat
private lemma kernel_aux {A : Matrix (Fin 4) (Fin 4) ℂ} {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ Matrix.specialUnitaryGroup (Fin 4) ℂ)
    (hB : B ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hAB : ∀ i₁ i₂ j₁ j₂, A i₁ i₂ * B j₁ j₂ = if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0) :
    (A = 1 ∧ B = 1) ∨ (A = -1 ∧ B = -1) := by
  have hBne : ∃ j₁ j₂, B j₁ j₂ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hB0 : B = 0 := by ext j₁ j₂; exact hall j₁ j₂
    have h1 := mul_conj_eq_one hB.1
    rw [hB0, zero_mul] at h1
    exact zero_ne_one (congrFun (congrFun h1 0) 0)
  have hAne : ∃ i₁ i₂, A i₁ i₂ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hA0 : A = 0 := by ext i₁ i₂; exact hall i₁ i₂
    have h1 := mul_conj_eq_one hA.1
    rw [hA0, zero_mul] at h1
    exact zero_ne_one (congrFun (congrFun h1 0) 0)
  have hAdiag : ∀ i₁ i₂, i₁ ≠ i₂ → A i₁ i₂ = 0 := by
    intro i₁ i₂ hne
    obtain ⟨j₁, j₂, hj⟩ := hBne
    have h := hAB i₁ i₂ j₁ j₂
    simp only [hne, false_and, ↓reduceIte] at h
    exact (mul_eq_zero.mp h).resolve_right hj
  have hBdiag : ∀ j₁ j₂, j₁ ≠ j₂ → B j₁ j₂ = 0 := by
    intro j₁ j₂ hne
    obtain ⟨i₁, i₂, hi⟩ := hAne
    have h := hAB i₁ i₂ j₁ j₂
    simp only [hne, and_false, ↓reduceIte] at h
    exact (mul_eq_zero.mp h).resolve_left hi
  have hA0B0 : A 0 0 * B 0 0 = 1 := by simpa using hAB 0 0 0 0
  have hA0_ne : A 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hA0B0
  have hB0_ne : B 0 0 ≠ 0 := right_ne_zero_of_mul_eq_one hA0B0
  have hB_eq : ∀ j, B j j = B 0 0 := by
    intro j
    have hj : A 0 0 * B j j = 1 := by simpa using hAB 0 0 j j
    exact mul_left_cancel₀ hA0_ne (hj.trans hA0B0.symm)
  have hA_eq : ∀ i, A i i = A 0 0 := by
    intro i
    have hi : A i i * B 0 0 = 1 := by simpa using hAB i i 0 0
    exact mul_right_cancel₀ hB0_ne (hi.trans hA0B0.symm)
  have hBsq : B 0 0 * B 0 0 = 1 := by
    have hdet := det_eq_one_of_SU hB
    rw [Matrix.det_fin_two, hBdiag 0 1 (by decide), hBdiag 1 0 (by decide), hB_eq 1] at hdet
    simpa using hdet
  have hBval : B 0 0 = 1 ∨ B 0 0 = -1 := sq_eq_one_iff.mp (by simpa [sq] using hBsq)
  rcases hBval with h1 | hm1
  · left
    have hA1 : A 0 0 = 1 := by rw [h1, mul_one] at hA0B0; exact hA0B0
    constructor
    · ext i₁ i₂; by_cases h : i₁ = i₂
      · subst h; simp [hA_eq i₁, hA1]
      · simp [hAdiag i₁ i₂ h, h]
    · ext j₁ j₂; by_cases h : j₁ = j₂
      · subst h; simp [hB_eq j₁, h1]
      · simp [hBdiag j₁ j₂ h, h]
  · right
    have hAm1 : A 0 0 = -1 := by rw [hm1] at hA0B0; linear_combination -hA0B0
    constructor
    · ext i₁ i₂; by_cases h : i₁ = i₂
      · subst h; simp [hA_eq i₁, hAm1]
      · simp [hAdiag i₁ i₂ h, h]
    · ext j₁ j₂; by_cases h : j₁ = j₂
      · subst h; simp [hB_eq j₁, hm1]
      · simp [hBdiag j₁ j₂ h, h]

private lemma kernel_part (A : Matrix.specialUnitaryGroup (Fin 4) ℂ)
    (B C : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    rhoMat A.1 B.1 C.1 = 1 ↔
      (A.1 = 1 ∧ B.1 = 1 ∧ C.1 = 1) ∨ (A.1 = -1 ∧ B.1 = -1 ∧ C.1 = -1) := by
  constructor
  · intro h
    have h0 : ∀ i₁ i₂ j₁ j₂, A.1 i₁ i₂ * B.1 j₁ j₂ = if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 := by
      intro i₁ i₂ j₁ j₂
      have e := congrFun (congrFun h (0, i₁, j₁)) (0, i₂, j₂)
      simpa [rhoMat, Matrix.one_apply] using e
    have h1 : ∀ i₁ i₂ j₁ j₂, (A.1.map (starRingEnd ℂ)) i₁ i₂ * C.1 j₁ j₂ =
        if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 := by
      intro i₁ i₂ j₁ j₂
      have e := congrFun (congrFun h (1, i₁, j₁)) (1, i₂, j₂)
      simpa [rhoMat, Matrix.one_apply, Complex.star_def] using e
    rcases kernel_aux A.2 B.2 h0 with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · left
      refine ⟨hA, hB, ?_⟩
      ext j₁ j₂
      have := h1 0 0 j₁ j₂
      simp [hA] at this
      simpa [Matrix.one_apply] using this
    · right
      refine ⟨hA, hB, ?_⟩
      ext j₁ j₂
      have := h1 0 0 j₁ j₂
      simp [hA] at this
      by_cases hj : j₁ = j₂
      · subst hj; simp at this ⊢; linear_combination -this
      · simp [hj] at this ⊢; exact this
  · rintro (⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩)
    · rw [hA, hB, hC, rhoMat_one]
    · rw [hA, hB, hC]
      ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
      by_cases hs : s₁ = s₂ <;> by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
        simp [rhoMat, Matrix.one_apply, hs, hi, hj]

-- Part 1: Centralizer
private lemma centralizer_part (U : Matrix.unitaryGroup Idx ℂ) :
    (∀ h ∈ HSet, U * h = h * U) ↔
      ∃ z₁ z₂ : ℂ, ‖z₁‖ = 1 ∧ ‖z₂‖ = 1 ∧ U.1 = blockScalar z₁ z₂ := by
  constructor
  · intro hcomm
    have hM : ∀ (A : Matrix.specialUnitaryGroup (Fin 4) ℂ)
        (B C : Matrix.specialUnitaryGroup (Fin 2) ℂ),
        U.1 * rhoMat A.1 B.1 C.1 = rhoMat A.1 B.1 C.1 * U.1 := by
      intro A B C
      exact congrArg Subtype.val (hcomm (rhoU A B C) (rhoU_mem_HSet A B C))
    -- 1. Block-diagonal via J = rhoMat 1 (-1) 1
    have hJ : U.1 * rhoMat (1 : Matrix (Fin 4) (Fin 4) ℂ) su2NegOne.1 1 =
        rhoMat (1 : Matrix (Fin 4) (Fin 4) ℂ) su2NegOne.1 1 * U.1 := hM 1 su2NegOne 1
    have hJ_eq : rhoMat (1 : Matrix (Fin 4) (Fin 4) ℂ) su2NegOne.1 1 = blockScalar (-1) 1 := by
      ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
      by_cases hs : s₁ = s₂ <;> by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
        simp [rhoMat, blockScalar, su2NegOne, Matrix.one_apply, hs, hi, hj]
    rw [hJ_eq, mul_blockScalar, blockScalar_mul] at hJ
    have hblock : ∀ s₁ s₂ i₁ i₂ j₁ j₂, s₁ ≠ s₂ → U.1 (s₁, i₁, j₁) (s₂, i₂, j₂) = 0 := by
      intro s₁ s₂ i₁ i₂ j₁ j₂ hne
      have e := congrFun (congrFun hJ (s₁, i₁, j₁)) (s₂, i₂, j₂)
      fin_cases s₁ <;> fin_cases s₂ <;> simp only [Fin.zero_eta, Fin.mk_one] at e ⊢
      · exact absurd rfl hne
      · simp at e; exact mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by linear_combination e)
      · simp at e; exact mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by linear_combination -e)
      · exact absurd rfl hne
    -- 2. For each block s ∈ {0, 1}, commuting with I_4 ⊗ su2DiagI and I_4 ⊗ su2Swap forces block s = M_s ⊗ I_2
    have h_su2 : ∀ (s : Fin 2) (B : Matrix.specialUnitaryGroup (Fin 2) ℂ) i₁ i₂ j₁ j₂,
        ∑ j, U.1 (s, i₁, j) (s, i₂, j₂) * B.1 j j₁ =
        ∑ j, B.1 j₁ j * U.1 (s, i₁, j) (s, i₂, j₂) → True := fun _ _ _ _ _ _ _ => trivial
    -- Cleaner: directly evaluate U * rhoMat 1 B B = rhoMat 1 B B * U on each block!
    have hcomm_B : ∀ (s : Fin 2) (B : Matrix.specialUnitaryGroup (Fin 2) ℂ) i₁ i₂ j₁ j₂,
        ∑ j, U.1 (s, i₁, j₁) (s, i₂, j) * B.1 j j₂ =
        ∑ j, B.1 j₁ j * U.1 (s, i₁, j) (s, i₂, j₂) := by
      intro s B i₁ i₂ j₁ j₂
      have e := congrFun (congrFun (hM 1 B B) (s, i₁, j₁)) (s, i₂, j₂)
      simp only [Matrix.mul_apply, rhoMat, Fintype.sum_prod_type, OneMemClass.coe_one] at e
      have hL : (∑ x : Fin 2, ∑ i : Fin 4, ∑ j : Fin 2,
          U.1 (s, i₁, j₁) (x, i, j) *
            if x = s then if x = 0 then (1 : Matrix (Fin 4) (Fin 4) ℂ) i i₂ * B.1 j j₂
              else star ((1 : Matrix (Fin 4) (Fin 4) ℂ) i i₂) * B.1 j j₂ else 0) =
          ∑ j : Fin 2, U.1 (s, i₁, j₁) (s, i₂, j) * B.1 j j₂ := by
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single i₂]
          · apply Finset.sum_congr rfl; intro j _
            by_cases h0 : s = 0 <;> simp [h0]
          · intro i _ hne; apply Finset.sum_eq_zero; intro j _
            by_cases h0 : s = 0 <;> simp [h0, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR : (∑ x : Fin 2, ∑ i : Fin 4, ∑ j : Fin 2,
          (if s = x then if s = 0 then (1 : Matrix (Fin 4) (Fin 4) ℂ) i₁ i * B.1 j₁ j
            else star ((1 : Matrix (Fin 4) (Fin 4) ℂ) i₁ i) * B.1 j₁ j else 0) *
            U.1 (x, i, j) (s, i₂, j₂)) =
          ∑ j : Fin 2, B.1 j₁ j * U.1 (s, i₁, j) (s, i₂, j₂) := by
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single i₁]
          · apply Finset.sum_congr rfl; intro j _
            by_cases h0 : s = 0 <;> simp [h0]
          · intro i _ hne; apply Finset.sum_eq_zero; intro j _
            by_cases h0 : s = 0 <;> simp [h0, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR] at e; exact e
    have hU_j_off : ∀ s i₁ i₂ j₁ j₂, j₁ ≠ j₂ → U.1 (s, i₁, j₁) (s, i₂, j₂) = 0 := by
      intro s i₁ i₂ j₁ j₂ hne
      have e := hcomm_B s su2DiagI i₁ i₂ j₁ j₂
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at e
      fin_cases j₁ <;> fin_cases j₂ <;> simp only [Fin.zero_eta, Fin.mk_one] at e ⊢
      · exact absurd rfl hne
      · simp [su2DiagI] at e
        have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
        exact mul_left_cancel₀ h2I (by linear_combination -e)
      · simp [su2DiagI] at e
        have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
        exact mul_left_cancel₀ h2I (by linear_combination e)
      · exact absurd rfl hne
    have hU_j_eq : ∀ s i₁ i₂, U.1 (s, i₁, 0) (s, i₂, 0) = U.1 (s, i₁, 1) (s, i₂, 1) := by
      intro s i₁ i₂
      have e := hcomm_B s su2Swap i₁ i₂ 0 1
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at e
      simp [su2Swap, hU_j_off s i₁ i₂ 0 1 (by decide)] at e
      exact e
    -- 3. Now extract M₀, M₁ : Matrix (Fin 4) (Fin 4) ℂ and apply scalar_of_comm_su4_squares
    let M0 : Matrix (Fin 4) (Fin 4) ℂ := fun i₁ i₂ => U.1 (0, i₁, 0) (0, i₂, 0)
    let M1 : Matrix (Fin 4) (Fin 4) ℂ := fun i₁ i₂ => U.1 (1, i₁, 0) (1, i₂, 0)
    have hM0_comm : ∀ A : Matrix.specialUnitaryGroup (Fin 4) ℂ, M0 * (A.1 * A.1) = (A.1 * A.1) * M0 := by
      intro A
      have hA2 := hM (A * A) 1 1
      ext i₁ i₂
      have e := congrFun (congrFun hA2 (0, i₁, 0)) (0, i₂, 0)
      simp only [Matrix.mul_apply, rhoMat, Fintype.sum_prod_type, OneMemClass.coe_one,
        ↓reduceIte] at e ⊢
      have hL : (∑ x : Fin 2, ∑ i : Fin 4, ∑ j : Fin 2,
          U.1 (0, i₁, 0) (x, i, j) *
            if x = 0 then if x = 0 then (A * A).1 i i₂ * (1 : Matrix (Fin 2) (Fin 2) ℂ) j 0
              else star ((A * A).1 i i₂) * (1 : Matrix (Fin 2) (Fin 2) ℂ) j 0 else 0) =
          ∑ i : Fin 4, M0 i₁ i * (A.1 * A.1) i i₂ := by
        rw [Finset.sum_eq_single (0 : Fin 2)]
        · apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_eq_single (0 : Fin 2)]
          · simp [M0]
          · intro j _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR : (∑ x : Fin 2, ∑ i : Fin 4, ∑ j : Fin 2,
          (if (0 : Fin 2) = x then (A * A).1 i₁ i * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 j else 0) *
            U.1 (x, i, j) (0, i₂, 0)) =
          ∑ i : Fin 4, (A.1 * A.1) i₁ i * M0 i i₂ := by
        rw [Finset.sum_eq_single (0 : Fin 2)]
        · apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_eq_single (0 : Fin 2)]
          · simp [M0]
          · intro j _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR] at e; exact e
    have hM1_comm : ∀ A : Matrix.specialUnitaryGroup (Fin 4) ℂ, M1 * (A.1 * A.1) = (A.1 * A.1) * M1 := by
      intro A
      let Ac : Matrix.specialUnitaryGroup (Fin 4) ℂ := ⟨A.1.map (starRingEnd ℂ), conj_mem_SU4 A⟩
      have hA2 := hM (Ac * Ac) 1 1
      ext i₁ i₂
      have e := congrFun (congrFun hA2 (1, i₁, 0)) (1, i₂, 0)
      have hstarAc : ∀ i j, star ((Ac * Ac).1 i j) = (A.1 * A.1) i j := by
        intro i j
        change star ((A.1.map (starRingEnd ℂ) * A.1.map (starRingEnd ℂ)) i j) = (A.1 * A.1) i j
        simp [Matrix.mul_apply]
      simp only [Matrix.mul_apply, rhoMat, Fintype.sum_prod_type, OneMemClass.coe_one] at e ⊢
      have hL : (∑ x : Fin 2, ∑ i : Fin 4, ∑ j : Fin 2,
          U.1 (1, i₁, 0) (x, i, j) *
            if x = 1 then if x = 0 then (Ac * Ac).1 i i₂ * (1 : Matrix (Fin 2) (Fin 2) ℂ) j 0
              else star ((Ac * Ac).1 i i₂) * (1 : Matrix (Fin 2) (Fin 2) ℂ) j 0 else 0) =
          ∑ i : Fin 4, M1 i₁ i * (A.1 * A.1) i i₂ := by
        rw [Finset.sum_eq_single (1 : Fin 2)]
        · apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_eq_single (0 : Fin 2)]
          · simp only [↓reduceIte, one_ne_zero, Matrix.one_apply_eq, mul_one, hstarAc, M1]
          · intro j _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR : (∑ x : Fin 2, ∑ i : Fin 4, ∑ j : Fin 2,
          (if (1 : Fin 2) = x then if (1 : Fin 2) = 0 then (Ac * Ac).1 i₁ i * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 j
            else star ((Ac * Ac).1 i₁ i) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 j else 0) *
            U.1 (x, i, j) (1, i₂, 0)) =
          ∑ i : Fin 4, (A.1 * A.1) i₁ i * M1 i i₂ := by
        rw [Finset.sum_eq_single (1 : Fin 2)]
        · apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_eq_single (0 : Fin 2)]
          · simp only [↓reduceIte, one_ne_zero, Matrix.one_apply_eq, mul_one, hstarAc, M1]
          · intro j _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR] at e; exact e
    obtain ⟨z₁, hz₁⟩ := scalar_of_comm_su4_squares hM0_comm
    obtain ⟨z₂, hz₂⟩ := scalar_of_comm_su4_squares hM1_comm
    have hUeq : U.1 = blockScalar z₁ z₂ := by
      ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
      by_cases hs : s₁ = s₂
      · subst hs
        by_cases hj : j₁ = j₂
        · subst hj
          have hjeq : U.1 (s₁, i₁, j₁) (s₁, i₂, j₁) = U.1 (s₁, i₁, 0) (s₁, i₂, 0) := by
            fin_cases j₁
            · rfl
            · exact (hU_j_eq s₁ i₁ i₂).symm
          rw [hjeq]
          fin_cases s₁
          · have e := congrFun (congrFun hz₁ i₁) i₂
            by_cases hi : i₁ = i₂ <;> simp [M0, blockScalar, hi] at e ⊢ <;> exact e
          · have e := congrFun (congrFun hz₂ i₁) i₂
            by_cases hi : i₁ = i₂ <;> simp [M1, blockScalar, hi] at e ⊢ <;> exact e
        · simp [blockScalar, hj, hU_j_off s₁ i₁ i₂ j₁ j₂ hj]
      · simp [blockScalar, hs, hblock s₁ s₂ i₁ i₂ j₁ j₂ hs]
    refine ⟨z₁, z₂, ?_, ?_, hUeq⟩
    · rw [norm_eq_one_iff_mul_star]
      have h1 := mul_conj_eq_one U.2
      rw [hUeq] at h1
      have e := congrFun (congrFun h1 (0, 0, 0)) (0, 0, 0)
      rw [blockScalar_mul] at e
      simpa [Matrix.conjTranspose_apply, blockScalar, Matrix.one_apply] using e
    · rw [norm_eq_one_iff_mul_star]
      have h1 := mul_conj_eq_one U.2
      rw [hUeq] at h1
      have e := congrFun (congrFun h1 (1, 0, 0)) (1, 0, 0)
      rw [blockScalar_mul] at e
      simpa [Matrix.conjTranspose_apply, blockScalar, Matrix.one_apply] using e
  · rintro ⟨z₁, z₂, _, _, hUeq⟩ h ⟨A, B, C, hh⟩
    apply Subtype.ext
    change U.1 * h.1 = h.1 * U.1
    rw [hUeq, hh, blockScalar_comm_rhoMat]

-- Helper for Normalizer Step 2: any T ∈ SU(2) with T * T = -1 is SU(2)-conjugate to su2DiagI
private lemma exists_su2_conj_diagI (T : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hT2 : T.1 * T.1 = -1) :
    ∃ V : Matrix.specialUnitaryGroup (Fin 2) ℂ, V.1ᴴ * T.1 * V.1 = su2DiagI.1 := by
  set a := T.1 0 0
  set b := T.1 0 1
  set c := T.1 1 0
  set d := T.1 1 1
  have hunit := mul_conj_eq_one T.2.1
  have hunit' := conj_mul_eq_one T.2.1
  have hdet := det_eq_one_of_SU T.2
  rw [Matrix.det_fin_two] at hdet
  have hu00 : a * star a + b * star b = 1 := by
    have e := congrFun (congrFun hunit 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, a, b] using e
  have hu01 : a * star c + b * star d = 0 := by
    have e := congrFun (congrFun hunit 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d] using e
  have hu11 : c * star c + d * star d = 1 := by
    have e := congrFun (congrFun hunit 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, c, d] using e
  have hup00 : star a * a + star c * c = 1 := by
    have e := congrFun (congrFun hunit' 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, a, c] using e
  have hup01 : star a * b + star c * d = 0 := by
    have e := congrFun (congrFun hunit' 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d] using e
  -- Standard SU(2) relations: d = star a and c = -star b
  have hadj : T.1ᴴ = !![d, -b; -c, a] := by
    have hinv : T.1 * !![d, -b; -c, a] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d]
      · exact hdet
      · ring
      · ring
      · linear_combination hdet
    calc T.1ᴴ = T.1ᴴ * 1 := (Matrix.mul_one _).symm
      _ = T.1ᴴ * (T.1 * !![d, -b; -c, a]) := by rw [hinv]
      _ = (T.1ᴴ * T.1) * !![d, -b; -c, a] := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * !![d, -b; -c, a] := by rw [hunit']
      _ = !![d, -b; -c, a] := Matrix.one_mul _
  have hd_eq : d = star a := by
    have e := congrFun (congrFun hadj 0) 0
    simpa [Matrix.conjTranspose_apply, a] using e.symm
  have hc_eq : c = -star b := by
    have e := congrFun (congrFun hadj 1) 0
    simp only [Matrix.conjTranspose_apply, of_apply, cons_val', cons_val_one, cons_val_zero,
      Fin.isValue] at e
    change star b = -c at e
    linear_combination e
  -- From T^2 = -1: a^2 + b * c = -1, i.e., a^2 - b * star b = -1
  have hsq00 : a * a + b * c = -1 := by
    have e := congrFun (congrFun hT2 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, a, b, c] using e
  have ha_imag : a + star a = 0 := by
    have h1 : a * (a + star a) = 0 := by
      rw [hc_eq] at hsq00
      linear_combination hsq00 + hu00
    rcases mul_eq_zero.mp h1 with ha0 | hsum
    · simp [ha0]
    · exact hsum
  have ha_re : a.re = 0 := by
    have := congrArg Complex.re ha_imag
    simp at this
    linarith
  set r : ℝ := a.im
  have ha_val : a = (r : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [r, ha_re]
  have hd_val : d = -((r : ℂ) * Complex.I) := by
    rw [hd_eq, ha_val]; simp
  have hnorm_eq : r ^ 2 + Complex.normSq b = 1 := by
    have ha_star : a * star a = ((r ^ 2 : ℝ) : ℂ) := by
      rw [ha_val, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring_nf; simp [Complex.I_sq]
    have hb_star : b * star b = (Complex.normSq b : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.normSq_eq_conj_mul_self]
    rw [ha_star, hb_star] at hu00
    exact_mod_cast hu00
  by_cases hb0 : b = 0
  · have hr2 : r ^ 2 = 1 := by simpa [hb0] using hnorm_eq
    have hr : r = 1 ∨ r = -1 := sq_eq_one_iff.mp hr2
    rcases hr with hr1 | hrm1
    · refine ⟨1, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [su2DiagI, a, b, c, d, ha_val, hd_val, hc_eq, hb0, hr1]
    · refine ⟨su2Swap, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [su2Swap, su2DiagI, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, ha_val, hd_val,
          hc_eq, hb0, hrm1]
  · have hbnorm : 0 < Complex.normSq b := Complex.normSq_pos.mpr hb0
    have hr_lt : r < 1 := by nlinarith
    have h1mr_pos : 0 < 1 - r := by linarith
    set s : ℝ := Real.sqrt (2 * (1 - r))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s * s = 2 * (1 - r) := Real.mul_self_sqrt (by linarith)
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
    set u : ℂ := b / (s : ℂ)
    set v : ℂ := ((1 - r : ℝ) : ℂ) * Complex.I / (s : ℂ)
    have huv_norm : u * star u + v * star v = 1 := by
      have hbu : b * (starRingEnd ℂ) b = (Complex.normSq b : ℂ) := by
        rw [mul_comm, Complex.normSq_eq_conj_mul_self]
      have h1 : u * star u + v * star v =
          ((Complex.normSq b + (1 - r) ^ 2 : ℝ) : ℂ) / ((s * s : ℝ) : ℂ) := by
        simp only [u, v, Complex.star_def, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I]
        rw [div_mul_div_comm, div_mul_div_comm, ← add_div]
        congr 1
        · calc b * (starRingEnd ℂ) b +
                ((1 - r : ℝ) : ℂ) * Complex.I * (((1 - r : ℝ) : ℂ) * -Complex.I)
              = (Complex.normSq b : ℂ) + ((1 - r : ℝ) : ℂ) ^ 2 * (-(Complex.I ^ 2)) := by
                  rw [hbu]; ring
            _ = ((Complex.normSq b + (1 - r) ^ 2 : ℝ) : ℂ) := by
                  rw [Complex.I_sq]; push_cast; ring
        · push_cast; ring
      rw [h1, hs_sq]
      have hnum : Complex.normSq b + (1 - r) ^ 2 = 2 * (1 - r) := by nlinarith
      rw [hnum, div_self]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    have huv_norm_conj : u * (starRingEnd ℂ) u + v * (starRingEnd ℂ) v = 1 := huv_norm
    let Vm : Matrix (Fin 2) (Fin 2) ℂ := !![u, -star v; v, star u]
    have hVmem : Vm ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      constructor
      · change Vm * Vmᴴ = 1
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Vm, Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination huv_norm_conj
        · ring
        · ring
        · linear_combination huv_norm_conj
      · simp only [Vm, Matrix.det_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one,
          Fin.isValue, Complex.star_def]
        linear_combination huv_norm_conj
    refine ⟨⟨Vm, hVmem⟩, ?_⟩
    have hTV : T.1 * Vm = Vm * su2DiagI.1 := by
      have hbu : b * star b = (Complex.normSq b : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.normSq_eq_conj_mul_self]
      have h00 : a * u + b * v = u * Complex.I := by
        simp only [u, v, ha_val]
        field_simp [hs_ne]
        push_cast; ring
      have h10 : c * u + d * v = v * Complex.I := by
        simp only [u, v, hc_eq, hd_val]
        field_simp [hs_ne]
        have hnb : (star b * b : ℂ) = ((1 - r ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, hbu]; congr 1; linarith
        rw [hnb, Complex.I_sq]; push_cast; ring
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Vm, su2DiagI, Matrix.mul_apply, Fin.sum_univ_two]
      · exact h00
      · have h1 := congrArg (starRingEnd ℂ) h10
        simp only [map_add, map_mul, Complex.conj_I, hc_eq, hd_eq, Complex.star_def, map_neg,
          RingHomCompTriple.comp_apply, RingHom.id_apply] at h1
        linear_combination -h1
      · exact h10
      · have h1 := congrArg (starRingEnd ℂ) h00
        simp only [map_add, map_mul, Complex.conj_I] at h1
        change -(c * (starRingEnd ℂ) v) + d * (starRingEnd ℂ) u = -((starRingEnd ℂ) u * Complex.I)
        rw [hc_eq, hd_eq]; simp only [Complex.star_def]
        linear_combination h1
    calc Vmᴴ * T.1 * Vm = Vmᴴ * (T.1 * Vm) := Matrix.mul_assoc _ _ _
      _ = Vmᴴ * (Vm * su2DiagI.1) := by rw [hTV]
      _ = (Vmᴴ * Vm) * su2DiagI.1 := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * su2DiagI.1 := by rw [conj_mul_eq_one hVmem.1]
      _ = su2DiagI.1 := Matrix.one_mul _

private def liftB (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
  fun (i₁, j₁) (i₂, j₂) => if i₁ = i₂ then B j₁ j₂ else 0

-- Helper for Normalizer Step 2: if U_blk ∈ U(Fin 4 × Fin 2) normalizes I_4 ⊗ SU(2), then
-- U_blk = A₀ ⊗ B₀ for some A₀ ∈ U(4), B₀ ∈ SU(2)
private lemma block_tensor_decomp (W : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin 4 × Fin 2) ℂ)
    (hnorm : ∀ B : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ B' : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        W * liftB B.1 * Wᴴ = liftB B'.1) :
    ∃ (A₀ : Matrix.unitaryGroup (Fin 4) ℂ) (B₀ : Matrix.specialUnitaryGroup (Fin 2) ℂ),
      W = fun (i₁, j₁) (i₂, j₂) => A₀.1 i₁ i₂ * B₀.1 j₁ j₂ := by
  have hlift_mul : ∀ B₁ B₂, liftB B₁ * liftB B₂ = liftB (B₁ * B₂) := by
    intro B₁ B₂; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.mul_apply, liftB, Fintype.sum_prod_type]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro i _ hne; simp [hne, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hi, ↓reduceIte]
      apply Finset.sum_eq_zero; intro i _
      by_cases h1 : i₁ = i
      · subst h1; simp [hi]
      · simp [h1]
  have hlift_inj : ∀ B₁ B₂, liftB B₁ = liftB B₂ → B₁ = B₂ := by
    intro B₁ B₂ h; ext j₁ j₂
    simpa [liftB] using congrFun (congrFun h (0, j₁)) (0, j₂)
  have hlift_conj : ∀ B, (liftB B)ᴴ = liftB Bᴴ := by
    intro B; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    by_cases hi : i₁ = i₂ <;> simp [liftB, hi, Ne.symm]
  have hlift_unit : ∀ B : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      liftB B.1 ∈ Matrix.unitaryGroup (Fin 4 × Fin 2) ℂ := by
    intro B; rw [Matrix.mem_unitaryGroup_iff]
    change liftB B.1 * (liftB B.1)ᴴ = 1
    rw [hlift_conj, hlift_mul, mul_conj_eq_one B.2.1]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [liftB, Matrix.one_apply, hi, hj]
  -- 1. Conjugate T₁ = image of su2DiagI to su2DiagI
  obtain ⟨T₁, hT₁⟩ := hnorm su2DiagI
  have hT₁_sq : T₁.1 * T₁.1 = -1 := by
    apply hlift_inj
    rw [← hlift_mul, ← hT₁]
    have h1 : W * liftB su2DiagI.1 * Wᴴ * (W * liftB su2DiagI.1 * Wᴴ) =
        W * liftB (su2DiagI.1 * su2DiagI.1) * Wᴴ := by
      rw [← hlift_mul]
      have hWW : Wᴴ * W = 1 := conj_mul_eq_one hW
      calc W * liftB su2DiagI.1 * Wᴴ * (W * liftB su2DiagI.1 * Wᴴ)
          = W * liftB su2DiagI.1 * (Wᴴ * W) * liftB su2DiagI.1 * Wᴴ := by simp [Matrix.mul_assoc]
        _ = W * (liftB su2DiagI.1 * liftB su2DiagI.1) * Wᴴ := by rw [hWW]; simp [Matrix.mul_assoc]
    have hS1sq : su2DiagI.1 * su2DiagI.1 = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [su2DiagI, Matrix.mul_apply, Fin.sum_univ_two]
    have hlift_neg1 : liftB (-1) = -1 := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [liftB, hi, hj]
    rw [h1, hS1sq, hlift_neg1, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul,
      mul_conj_eq_one hW]
  obtain ⟨V₁, hV₁⟩ := exists_su2_conj_diagI T₁ hT₁_sq
  set W₁ := liftB V₁.1ᴴ * W
  have hW₁_unit : W₁ ∈ Matrix.unitaryGroup (Fin 4 × Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change (liftB V₁.1ᴴ * W) * (liftB V₁.1ᴴ * W)ᴴ = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W,
      mul_conj_eq_one hW, Matrix.one_mul, hlift_conj, Matrix.conjTranspose_conjTranspose,
      hlift_mul, conj_mul_eq_one V₁.2.1]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [liftB, Matrix.one_apply, hi, hj]
  have hW₁_S1 : W₁ * liftB su2DiagI.1 * W₁ᴴ = liftB su2DiagI.1 := by
    calc W₁ * liftB su2DiagI.1 * W₁ᴴ
        = liftB V₁.1ᴴ * (W * liftB su2DiagI.1 * Wᴴ) * liftB V₁.1 := by
            simp only [W₁, Matrix.conjTranspose_mul, hlift_conj, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = liftB V₁.1ᴴ * liftB T₁.1 * liftB V₁.1 := by rw [hT₁]
      _ = liftB (V₁.1ᴴ * T₁.1 * V₁.1) := by rw [hlift_mul, hlift_mul]
      _ = liftB su2DiagI.1 := by rw [hV₁]
  -- 2. Look at W₁ * liftB su2Swap * W₁ᴴ = liftB T₂
  obtain ⟨T₂', hT₂'⟩ := hnorm su2Swap
  let T₂ : Matrix.specialUnitaryGroup (Fin 2) ℂ := V₁⁻¹ * T₂' * V₁
  have hW₁_S2 : W₁ * liftB su2Swap.1 * W₁ᴴ = liftB T₂.1 := by
    have hT₂_val : T₂.1 = V₁.1ᴴ * T₂'.1 * V₁.1 := rfl
    rw [hT₂_val, ← hlift_mul, ← hlift_mul, ← hT₂']
    simp only [W₁, Matrix.conjTranspose_mul, hlift_conj, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hanti : su2DiagI.1 * T₂.1 = -(T₂.1 * su2DiagI.1) := by
    apply hlift_inj
    have hS12 : su2DiagI.1 * su2Swap.1 = -(su2Swap.1 * su2DiagI.1) := by
      ext i j
      simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [su2DiagI, su2Swap]
    have h1 : liftB (su2DiagI.1 * T₂.1) = W₁ * liftB (su2DiagI.1 * su2Swap.1) * W₁ᴴ := by
      rw [← hlift_mul, ← hW₁_S1, ← hW₁_S2, ← hlift_mul]
      have hWW : W₁ᴴ * W₁ = 1 := conj_mul_eq_one hW₁_unit
      calc W₁ * liftB su2DiagI.1 * W₁ᴴ * (W₁ * liftB su2Swap.1 * W₁ᴴ)
          = W₁ * liftB su2DiagI.1 * (W₁ᴴ * W₁) * liftB su2Swap.1 * W₁ᴴ := by simp [Matrix.mul_assoc]
        _ = W₁ * (liftB su2DiagI.1 * liftB su2Swap.1) * W₁ᴴ := by rw [hWW]; simp [Matrix.mul_assoc]
    have h2 : liftB (T₂.1 * su2DiagI.1) = W₁ * liftB (su2Swap.1 * su2DiagI.1) * W₁ᴴ := by
      rw [← hlift_mul, ← hW₁_S1, ← hW₁_S2, ← hlift_mul]
      have hWW : W₁ᴴ * W₁ = 1 := conj_mul_eq_one hW₁_unit
      calc W₁ * liftB su2Swap.1 * W₁ᴴ * (W₁ * liftB su2DiagI.1 * W₁ᴴ)
          = W₁ * liftB su2Swap.1 * (W₁ᴴ * W₁) * liftB su2DiagI.1 * W₁ᴴ := by simp [Matrix.mul_assoc]
        _ = W₁ * (liftB su2Swap.1 * liftB su2DiagI.1) * W₁ᴴ := by rw [hWW]; simp [Matrix.mul_assoc]
    have hlift_neg : ∀ B, liftB (-B) = -liftB B := by
      intro B; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; by_cases hi : i₁ = i₂ <;> simp [liftB, hi]
    rw [h1, hS12, hlift_neg, hlift_neg, Matrix.mul_neg, Matrix.neg_mul, ← h2]
  -- From su2DiagI * T₂ = - T₂ * su2DiagI, T₂ is off-diagonal: T₂ 0 0 = 0, T₂ 1 1 = 0
  have hT2_00 : T₂.1 0 0 = 0 := by
    have e := congrFun (congrFun hanti 0) 0
    simp [su2DiagI, Matrix.mul_apply, Fin.sum_univ_two] at e
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    exact mul_left_cancel₀ h2I (by linear_combination e)
  have hT2_11 : T₂.1 1 1 = 0 := by
    have e := congrFun (congrFun hanti 1) 1
    simp [su2DiagI, Matrix.mul_apply, Fin.sum_univ_two] at e
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    exact mul_left_cancel₀ h2I (by linear_combination -e)
  set w := T₂.1 1 0
  have hT2_01 : T₂.1 0 1 = -star w := by
    have hdet := det_eq_one_of_SU T₂.2
    rw [Matrix.det_fin_two, hT2_00, hT2_11] at hdet
    have hu11 : w * star w = 1 := by
      have e := congrFun (congrFun (mul_conj_eq_one T₂.2.1) 1) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hT2_11, w] using e
    have hbw : -(T₂.1 0 1 * w) = 1 := by simpa using hdet
    calc T₂.1 0 1 = T₂.1 0 1 * (w * star w) := by rw [hu11, mul_one]
      _ = (T₂.1 0 1 * w) * star w := (mul_assoc _ _ _).symm
      _ = (-1) * star w := by rw [show T₂.1 0 1 * w = -1 by linear_combination -hbw]
      _ = -star w := by ring
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_eq_one_iff_mul_star]
    have e := congrFun (congrFun (mul_conj_eq_one T₂.2.1) 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hT2_11, w] using e
  obtain ⟨μ, hμ_norm, hμ_sq⟩ := exists_circle_sqrt hw_norm
  have hμ_star : μ * (starRingEnd ℂ) μ = 1 := norm_eq_one_iff_mul_star.mp hμ_norm
  have hμ_star' : (starRingEnd ℂ) μ * μ = 1 := norm_eq_one_iff_star_mul.mp hμ_norm
  let D : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    ⟨Matrix.diagonal ![star μ, μ], by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      constructor
      · change Matrix.diagonal ![star μ, μ] * (Matrix.diagonal ![star μ, μ])ᴴ = 1
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hμ_star, hμ_star']
      · simp [Matrix.det_diagonal, Fin.prod_univ_two, hμ_star']⟩
  have hD_S1 : D.1ᴴ * su2DiagI.1 * D.1 = su2DiagI.1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, su2DiagI, Matrix.mul_apply, Fin.sum_univ_two]
    · calc μ * Complex.I * (starRingEnd ℂ) μ = Complex.I * (μ * (starRingEnd ℂ) μ) := by ring
        _ = Complex.I := by rw [hμ_star, mul_one]
    · calc (starRingEnd ℂ) μ * Complex.I * μ = Complex.I * ((starRingEnd ℂ) μ * μ) := by ring
        _ = Complex.I := by rw [hμ_star', mul_one]
  have hD_T2 : D.1ᴴ * T₂.1 * D.1 = su2Swap.1 := by
    have hw_mul : w * (starRingEnd ℂ) w = 1 := norm_eq_one_iff_mul_star.mp hw_norm
    have hw_mul' : (starRingEnd ℂ) w * w = 1 := norm_eq_one_iff_star_mul.mp hw_norm
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, su2Swap, Matrix.mul_apply, Fin.sum_univ_two, hT2_00, hT2_11, hT2_01, w]
    · calc μ * (starRingEnd ℂ) w * μ = μ ^ 2 * (starRingEnd ℂ) w := by ring
        _ = w * (starRingEnd ℂ) w := by rw [hμ_sq]
        _ = 1 := hw_mul
    · calc (starRingEnd ℂ) μ * w * (starRingEnd ℂ) μ
          = (starRingEnd ℂ) (μ ^ 2) * w := by simp [sq]; ring
        _ = (starRingEnd ℂ) w * w := by rw [hμ_sq]
        _ = 1 := hw_mul'
  set W₂ := liftB D.1ᴴ * W₁
  have hW₂_unit : W₂ ∈ Matrix.unitaryGroup (Fin 4 × Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change (liftB D.1ᴴ * W₁) * (liftB D.1ᴴ * W₁)ᴴ = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W₁,
      mul_conj_eq_one hW₁_unit, Matrix.one_mul, hlift_conj,
      Matrix.conjTranspose_conjTranspose, hlift_mul, conj_mul_eq_one D.2.1]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [liftB, Matrix.one_apply, hi, hj]
  have hW₂_comm_S1 : W₂ * liftB su2DiagI.1 = liftB su2DiagI.1 * W₂ := by
    have hconj : W₂ * liftB su2DiagI.1 * W₂ᴴ = liftB su2DiagI.1 := by
      calc W₂ * liftB su2DiagI.1 * W₂ᴴ
          = liftB D.1ᴴ * (W₁ * liftB su2DiagI.1 * W₁ᴴ) * liftB D.1 := by
              simp only [W₂, Matrix.conjTranspose_mul, hlift_conj,
                Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = liftB D.1ᴴ * liftB su2DiagI.1 * liftB D.1 := by rw [hW₁_S1]
        _ = liftB (D.1ᴴ * su2DiagI.1 * D.1) := by rw [hlift_mul, hlift_mul]
        _ = liftB su2DiagI.1 := by rw [hD_S1]
    calc W₂ * liftB su2DiagI.1 = (W₂ * liftB su2DiagI.1) * (W₂ᴴ * W₂) := by
            rw [conj_mul_eq_one hW₂_unit, Matrix.mul_one]
      _ = (W₂ * liftB su2DiagI.1 * W₂ᴴ) * W₂ := by simp [Matrix.mul_assoc]
      _ = liftB su2DiagI.1 * W₂ := by rw [hconj]
  have hW₂_comm_S2 : W₂ * liftB su2Swap.1 = liftB su2Swap.1 * W₂ := by
    have hconj : W₂ * liftB su2Swap.1 * W₂ᴴ = liftB su2Swap.1 := by
      calc W₂ * liftB su2Swap.1 * W₂ᴴ
          = liftB D.1ᴴ * (W₁ * liftB su2Swap.1 * W₁ᴴ) * liftB D.1 := by
              simp only [W₂, Matrix.conjTranspose_mul, hlift_conj,
                Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = liftB D.1ᴴ * liftB T₂.1 * liftB D.1 := by rw [hW₁_S2]
        _ = liftB (D.1ᴴ * T₂.1 * D.1) := by rw [hlift_mul, hlift_mul]
        _ = liftB su2Swap.1 := by rw [hD_T2]
    calc W₂ * liftB su2Swap.1 = (W₂ * liftB su2Swap.1) * (W₂ᴴ * W₂) := by
            rw [conj_mul_eq_one hW₂_unit, Matrix.mul_one]
      _ = (W₂ * liftB su2Swap.1 * W₂ᴴ) * W₂ := by simp [Matrix.mul_assoc]
      _ = liftB su2Swap.1 * W₂ := by rw [hconj]
  -- Now W₂ commutes with liftB su2DiagI and liftB su2Swap, so W₂ = A₀ ⊗ I₂!
  have hW₂_joff : ∀ i₁ i₂ j₁ j₂, j₁ ≠ j₂ → W₂ (i₁, j₁) (i₂, j₂) = 0 := by
    intro i₁ i₂ j₁ j₂ hne
    have e := congrFun (congrFun hW₂_comm_S1 (i₁, j₁)) (i₂, j₂)
    simp only [Matrix.mul_apply, liftB, Fintype.sum_prod_type] at e
    rw [Finset.sum_eq_single i₂, Finset.sum_eq_single i₁] at e
    · rw [Fin.sum_univ_two, Fin.sum_univ_two] at e
      fin_cases j₁ <;> fin_cases j₂ <;> simp only [Fin.zero_eta, Fin.mk_one] at e ⊢
      · exact absurd rfl hne
      · simp [su2DiagI] at e
        have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
        exact mul_left_cancel₀ h2I (by linear_combination -e)
      · simp [su2DiagI] at e
        have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
        exact mul_left_cancel₀ h2I (by linear_combination e)
      · exact absurd rfl hne
    · intro i _ h; simp [Ne.symm h]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ h; simp [h]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hW₂_jeq : ∀ i₁ i₂, W₂ (i₁, 0) (i₂, 0) = W₂ (i₁, 1) (i₂, 1) := by
    intro i₁ i₂
    have e := congrFun (congrFun hW₂_comm_S2 (i₁, 0)) (i₂, 1)
    simp only [Matrix.mul_apply, liftB, Fintype.sum_prod_type] at e
    rw [Finset.sum_eq_single i₂, Finset.sum_eq_single i₁] at e
    · rw [Fin.sum_univ_two, Fin.sum_univ_two] at e
      simp [su2Swap, hW₂_joff i₁ i₂ 0 1 (by decide)] at e
      exact e
    · intro i _ h; simp [Ne.symm h]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ h; simp [h]
    · intro h; exact absurd (Finset.mem_univ _) h
  let A₀m : Matrix (Fin 4) (Fin 4) ℂ := fun i₁ i₂ => W₂ (i₁, 0) (i₂, 0)
  have hA₀_unit : A₀m ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change A₀m * A₀mᴴ = 1
    ext i₁ i₂
    have e := congrFun (congrFun (mul_conj_eq_one hW₂_unit) (i₁, 0)) (i₂, 0)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
      and_true, Fintype.sum_prod_type] at e ⊢
    convert e using 1
    apply Finset.sum_congr rfl; intro i _
    rw [Fin.sum_univ_two]
    simp [A₀m, hW₂_joff i₁ i 0 1 (by decide)]
  let B₀ : Matrix.specialUnitaryGroup (Fin 2) ℂ := V₁ * D
  refine ⟨⟨A₀m, hA₀_unit⟩, B₀, ?_⟩
  have hW_eq : W = liftB B₀.1 * W₂ := by
    have hB0 : liftB B₀.1 * (liftB D.1ᴴ * liftB V₁.1ᴴ) = 1 := by
      rw [hlift_mul, hlift_mul]
      have h1 : B₀.1 * (D.1ᴴ * V₁.1ᴴ) = 1 := by
        change (V₁.1 * D.1) * (D.1ᴴ * V₁.1ᴴ) = 1
        calc (V₁.1 * D.1) * (D.1ᴴ * V₁.1ᴴ) = V₁.1 * (D.1 * D.1ᴴ) * V₁.1ᴴ := by simp [Matrix.mul_assoc]
          _ = V₁.1 * V₁.1ᴴ := by rw [mul_conj_eq_one D.2.1, Matrix.mul_one]
          _ = 1 := mul_conj_eq_one V₁.2.1
      rw [h1]
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [liftB, Matrix.one_apply, hi, hj]
    calc W = 1 * W := (Matrix.one_mul _).symm
      _ = (liftB B₀.1 * (liftB D.1ᴴ * liftB V₁.1ᴴ)) * W := by rw [hB0]
      _ = liftB B₀.1 * W₂ := by simp only [W₂, W₁, Matrix.mul_assoc]
  rw [hW_eq]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.mul_apply, liftB, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i₁]
  · rw [Finset.sum_eq_single j₂]
    · simp only [↓reduceIte]
      have : W₂ (i₁, j₂) (i₂, j₂) = A₀m i₁ i₂ := by
        fin_cases j₂
        · rfl
        · exact (hW₂_jeq i₁ i₂).symm
      rw [this, mul_comm]
    · intro j _ hne; simp [hW₂_joff i₁ i₂ j j₂ hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private def kronMat (A : Matrix (Fin 4) (Fin 4) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
  fun (i₁, j₁) (i₂, j₂) => A i₁ i₂ * B j₁ j₂

private lemma kronMat_mul (A₁ A₂ : Matrix (Fin 4) (Fin 4) ℂ)
    (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    kronMat A₁ B₁ * kronMat A₂ B₂ = kronMat (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.mul_apply, kronMat, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

private lemma kronMat_conjTranspose (A : Matrix (Fin 4) (Fin 4) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (kronMat A B)ᴴ = kronMat Aᴴ Bᴴ := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [Matrix.conjTranspose_apply, kronMat]

-- Part 2: Normalizer
private lemma normalizer_part (U : Matrix.unitaryGroup Idx ℂ) :
    (∀ h : Matrix.unitaryGroup Idx ℂ, U * h * U⁻¹ ∈ HSet ↔ h ∈ HSet) ↔
      ∃ (swap : Bool) (A : Matrix.specialUnitaryGroup (Fin 4) ℂ)
        (B C : Matrix.unitaryGroup (Fin 2) ℂ),
        U.1 = (if swap then swapMat else 1) * rhoMat A.1 B.1 C.1 := by
  have conj_U2_SU2 : ∀ (P : Matrix.unitaryGroup (Fin 2) ℂ)
      (Y : Matrix.specialUnitaryGroup (Fin 2) ℂ),
      P.1 * Y.1 * P.1ᴴ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    intro P Y
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      change (P.1 * Y.1 * P.1ᴴ) * (P.1 * Y.1 * P.1ᴴ)ᴴ = 1
      have hP := mul_conj_eq_one P.2
      have hP' := conj_mul_eq_one P.2
      have hY := mul_conj_eq_one Y.2.1
      calc (P.1 * Y.1 * P.1ᴴ) * (P.1 * Y.1 * P.1ᴴ)ᴴ
          = P.1 * Y.1 * (P.1ᴴ * P.1) * Y.1ᴴ * P.1ᴴ := by
              simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = P.1 * (Y.1 * Y.1ᴴ) * P.1ᴴ := by rw [hP']; simp [Matrix.mul_assoc]
        _ = P.1 * P.1ᴴ := by rw [hY, Matrix.mul_one]
        _ = 1 := hP
    · rw [Matrix.det_mul, Matrix.det_mul, det_eq_one_of_SU Y.2, mul_one, ← Matrix.det_mul,
        mul_conj_eq_one P.2, Matrix.det_one]
  have form_normalizes : ∀ (swap : Bool) (A : Matrix.specialUnitaryGroup (Fin 4) ℂ)
      (B C : Matrix.unitaryGroup (Fin 2) ℂ) (W : Matrix.unitaryGroup Idx ℂ),
      W.1 = (if swap then swapMat else 1) * rhoMat A.1 B.1 C.1 →
      ∀ h : Matrix.unitaryGroup Idx ℂ, W * h * W⁻¹ ∈ HSet ↔ h ∈ HSet := by
    -- Helper: forward conjugation preserves HSet for any W of this form
    have fwd : ∀ (swap : Bool) (A : Matrix.specialUnitaryGroup (Fin 4) ℂ)
        (B C : Matrix.unitaryGroup (Fin 2) ℂ) (W : Matrix.unitaryGroup Idx ℂ),
        W.1 = (if swap then swapMat else 1) * rhoMat A.1 B.1 C.1 →
        ∀ h ∈ HSet, W * h * W⁻¹ ∈ HSet := by
      intro swap A B C W hW h ⟨X, Y, Z, hh⟩
      have hW_inv : W⁻¹.1 = rhoMat A.1ᴴ B.1ᴴ C.1ᴴ * (if swap then swapMat else 1) := by
        change W.1ᴴ = _
        rw [hW, Matrix.conjTranspose_mul, rhoMat_conjTranspose]
        cases swap <;> simp [swapMat_conjTranspose]
      have hprod : (W * h * W⁻¹).1 =
          (if swap then swapMat else 1) *
            rhoMat (A.1 * X.1 * A.1ᴴ) (B.1 * Y.1 * B.1ᴴ) (C.1 * Z.1 * C.1ᴴ) *
            (if swap then swapMat else 1) := by
        change W.1 * h.1 * W⁻¹.1 = _
        rw [hW, hh, hW_inv]
        set S := if swap then swapMat else (1 : Matrix Idx Idx ℂ)
        calc S * rhoMat A.1 B.1 C.1 * rhoMat X.1 Y.1 Z.1 * (rhoMat A.1ᴴ B.1ᴴ C.1ᴴ * S)
            = S * (rhoMat A.1 B.1 C.1 * rhoMat X.1 Y.1 Z.1 * rhoMat A.1ᴴ B.1ᴴ C.1ᴴ) * S := by
                simp only [Matrix.mul_assoc]
          _ = S * rhoMat (A.1 * X.1 * A.1ᴴ) (B.1 * Y.1 * B.1ᴴ) (C.1 * Z.1 * C.1ᴴ) * S := by
                rw [rhoMat_mul, rhoMat_mul]
      let A' : Matrix.specialUnitaryGroup (Fin 4) ℂ := A * X * A⁻¹
      let B' : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨B.1 * Y.1 * B.1ᴴ, conj_U2_SU2 B Y⟩
      let C' : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨C.1 * Z.1 * C.1ᴴ, conj_U2_SU2 C Z⟩
      cases swap
      · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_mul, Matrix.mul_one] at hprod
        exact ⟨A', B', C', hprod⟩
      · simp only [↓reduceIte] at hprod
        rw [swapMat_mul_rhoMat_mul_swapMat] at hprod
        exact ⟨⟨A'.1.map (starRingEnd ℂ), conj_mem_SU4 A'⟩, C', B', hprod⟩
    intro swap A B C W hW h
    constructor
    · intro hconj
      have hWinv_form : ∃ (swap' : Bool) (A' : Matrix.specialUnitaryGroup (Fin 4) ℂ)
          (B' C' : Matrix.unitaryGroup (Fin 2) ℂ),
          W⁻¹.1 = (if swap' then swapMat else 1) * rhoMat A'.1 B'.1 C'.1 := by
        cases swap
        · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_mul] at hW
          refine ⟨false, A⁻¹, B⁻¹, C⁻¹, ?_⟩
          change W.1ᴴ = 1 * rhoMat A.1ᴴ B.1ᴴ C.1ᴴ
          rw [hW, rhoMat_conjTranspose, Matrix.one_mul]
        · simp only [↓reduceIte] at hW
          refine ⟨true, ⟨A.1ᴴ.map (starRingEnd ℂ), conj_mem_SU4 A⁻¹⟩, C⁻¹, B⁻¹, ?_⟩
          change W.1ᴴ = swapMat * rhoMat (A.1ᴴ.map (starRingEnd ℂ)) C.1ᴴ B.1ᴴ
          rw [hW, Matrix.conjTranspose_mul, swapMat_conjTranspose, rhoMat_conjTranspose,
            ← swapMat_mul_rhoMat_mul_swapMat, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            swapMat_mul_swapMat, Matrix.one_mul]
      obtain ⟨swap', A', B', C', hWinv⟩ := hWinv_form
      have := fwd swap' A' B' C' W⁻¹ hWinv (W * h * W⁻¹) hconj
      simpa [mul_assoc] using this
    · exact fwd swap A B C W hW h
  constructor
  swap
  · rintro ⟨swap, A, B, C, hU⟩
    exact form_normalizes swap A B C U hU
  · intro hnorm
    -- Step 1: Conjugating the central involution J = rhoU 1 su2NegOne 1 gives ±J
    let J : Matrix.unitaryGroup Idx ℂ := rhoU 1 su2NegOne 1
    have hJ_mem : J ∈ HSet := rhoU_mem_HSet 1 su2NegOne 1
    have hJ_val : J.1 = blockScalar (-1) 1 := by
      ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
      by_cases hs : s₁ = s₂ <;> by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
        simp [J, rhoU, rhoMat, blockScalar, su2NegOne, hs, hi, hj]
    have hK_cent : ∀ h ∈ HSet, (U * J * U⁻¹) * h = h * (U * J * U⁻¹) := by
      intro h hh
      have hconj_mem : U⁻¹ * h * U ∈ HSet := by
        rw [← hnorm]; simpa [mul_assoc] using hh
      have hJ_comm : J * (U⁻¹ * h * U) = (U⁻¹ * h * U) * J := by
        have := (centralizer_part J).mpr ⟨-1, 1, by simp, by simp, hJ_val⟩
        exact this _ hconj_mem
      calc (U * J * U⁻¹) * h = U * (J * (U⁻¹ * h * U)) * U⁻¹ := by group
        _ = U * ((U⁻¹ * h * U) * J) * U⁻¹ := by rw [hJ_comm]
        _ = h * (U * J * U⁻¹) := by group
    obtain ⟨z₁, z₂, _, _, hK_val⟩ := (centralizer_part (U * J * U⁻¹)).mp hK_cent
    have hK_sq : (U * J * U⁻¹).1 * (U * J * U⁻¹).1 = 1 := by
      have hJ_sq : J * J = 1 := by
        apply Subtype.ext; change J.1 * J.1 = 1
        rw [hJ_val, blockScalar_mul]; ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
        fin_cases s₁ <;> fin_cases s₂ <;> by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
          simp [blockScalar, Matrix.one_apply, hi, hj]
      have hsq : (U * J * U⁻¹) * (U * J * U⁻¹) = 1 := by
        calc (U * J * U⁻¹) * (U * J * U⁻¹) = U * (J * J) * U⁻¹ := by group
          _ = 1 := by rw [hJ_sq]; group
      exact congrArg Subtype.val hsq
    have hz1_sq : z₁ * z₁ = 1 := by
      have e := congrFun (congrFun hK_sq (0, 0, 0)) (0, 0, 0)
      rw [hK_val, blockScalar_mul] at e
      simpa [blockScalar, Matrix.one_apply] using e
    have hz2_sq : z₂ * z₂ = 1 := by
      have e := congrFun (congrFun hK_sq (1, 0, 0)) (1, 0, 0)
      rw [hK_val, blockScalar_mul] at e
      simpa [blockScalar, Matrix.one_apply] using e
    have hK_tr : Matrix.trace (U * J * U⁻¹).1 = 0 := by
      change Matrix.trace (U.1 * J.1 * U.1ᴴ) = 0
      rw [Matrix.trace_mul_cycle, conj_mul_eq_one U.2, Matrix.one_mul, hJ_val]
      simp [Matrix.trace, Matrix.diag, blockScalar, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_four]
      norm_num
    have hz_sum : 8 * z₁ + 8 * z₂ = 0 := by
      rw [hK_val] at hK_tr
      simp [Matrix.trace, Matrix.diag, blockScalar, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_four] at hK_tr
      linear_combination hK_tr
    have hz_cases : (z₁ = -1 ∧ z₂ = 1) ∨ (z₁ = 1 ∧ z₂ = -1) := by
      rcases sq_eq_one_iff.mp (by simpa [sq] using hz1_sq) with h1 | hm1
      · right; exact ⟨h1, by linear_combination (1 / 8 : ℂ) * hz_sum - h1⟩
      · left; exact ⟨hm1, by linear_combination (1 / 8 : ℂ) * hz_sum - hm1⟩
    -- Reduce to block-diagonal case via swap flag
    suffices hdiag_case : ∀ V : Matrix.unitaryGroup Idx ℂ,
        (∀ h : Matrix.unitaryGroup Idx ℂ, V * h * V⁻¹ ∈ HSet ↔ h ∈ HSet) →
        V * J * V⁻¹ = J →
        ∃ (A : Matrix.specialUnitaryGroup (Fin 4) ℂ) (B C : Matrix.unitaryGroup (Fin 2) ℂ),
          V.1 = rhoMat A.1 B.1 C.1 by
      rcases hz_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hUJU : U * J * U⁻¹ = J := Subtype.ext (hK_val.trans hJ_val.symm)
        obtain ⟨A, B, C, hUeq⟩ := hdiag_case U hnorm hUJU
        exact ⟨false, A, B, C, by simp [hUeq]⟩
      · let V := swapU * U
        have hswap_norm : ∀ h : Matrix.unitaryGroup Idx ℂ,
            swapU * h * swapU⁻¹ ∈ HSet ↔ h ∈ HSet :=
          form_normalizes true 1 1 1 swapU (by simp [swapU, rhoMat_one])
        have hV_norm : ∀ h : Matrix.unitaryGroup Idx ℂ, V * h * V⁻¹ ∈ HSet ↔ h ∈ HSet := by
          intro h
          have : V * h * V⁻¹ = swapU * (U * h * U⁻¹) * swapU⁻¹ := by simp [V, mul_assoc]
          rw [this, hswap_norm, hnorm]
        have hVJV : V * J * V⁻¹ = J := by
          apply Subtype.ext
          have h1 : (V * J * V⁻¹).1 = swapMat * (U * J * U⁻¹).1 * swapMat := by
            change (swapU * U * J * (swapU * U)⁻¹).1 = _
            have : (swapU * U)⁻¹ = U⁻¹ * swapU⁻¹ := mul_inv_rev swapU U
            rw [this]
            change swapMat * U.1 * J.1 * (U.1ᴴ * swapMatᴴ) = swapMat * (U.1 * J.1 * U.1ᴴ) * swapMat
            rw [swapMat_conjTranspose]; simp [Matrix.mul_assoc]
          rw [h1, hK_val, hJ_val]
          have hbs : blockScalar (1 : ℂ) (-1) = rhoMat 1 1 su2NegOne.1 := by
            ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
            by_cases hs : s₁ = s₂ <;> by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
              simp [rhoMat, blockScalar, su2NegOne, Matrix.one_apply, hs, hi, hj]
          rw [hbs, swapMat_mul_rhoMat_mul_swapMat]
          ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
          by_cases hs : s₁ = s₂ <;> by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
            simp [rhoMat, blockScalar, su2NegOne, Matrix.one_apply, hs, hi, hj]
        obtain ⟨A, B, C, hVeq⟩ := hdiag_case V hV_norm hVJV
        refine ⟨true, A, B, C, ?_⟩
        simp only [↓reduceIte]
        calc U.1 = (swapMat * swapMat) * U.1 := by rw [swapMat_mul_swapMat, Matrix.one_mul]
          _ = swapMat * V.1 := by simp [V, swapU, Matrix.mul_assoc]
          _ = swapMat * rhoMat A.1 B.1 C.1 := by rw [hVeq]
    -- Now prove hdiag_case!
    intro V hV_norm hVJV
    have hVJ_comm : V.1 * J.1 = J.1 * V.1 := by
      have : V * J = J * V := by
        calc V * J = (V * J * V⁻¹) * V := by group
          _ = J * V := by rw [hVJV]
      exact congrArg Subtype.val this
    rw [hJ_val, mul_blockScalar, blockScalar_mul] at hVJ_comm
    have hV_block : ∀ s₁ s₂ i₁ i₂ j₁ j₂, s₁ ≠ s₂ → V.1 (s₁, i₁, j₁) (s₂, i₂, j₂) = 0 := by
      intro s₁ s₂ i₁ i₂ j₁ j₂ hne
      have e := congrFun (congrFun hVJ_comm (s₁, i₁, j₁)) (s₂, i₂, j₂)
      fin_cases s₁ <;> fin_cases s₂ <;> simp only [Fin.zero_eta, Fin.mk_one] at e ⊢
      · exact absurd rfl hne
      · simp at e; exact mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by linear_combination e)
      · simp at e; exact mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by linear_combination -e)
      · exact absurd rfl hne
    -- Extract the two 8x8 blocks W₀, W₁ ∈ U(Fin 4 × Fin 2)
    let W0 : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
      fun (i₁, j₁) (i₂, j₂) => V.1 (0, i₁, j₁) (0, i₂, j₂)
    let W1 : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
      fun (i₁, j₁) (i₂, j₂) => V.1 (1, i₁, j₁) (1, i₂, j₂)
    have hW0_unit : W0 ∈ Matrix.unitaryGroup (Fin 4 × Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      change W0 * W0ᴴ = 1
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      have e := congrFun (congrFun (mul_conj_eq_one V.2) (0, i₁, j₁)) (0, i₂, j₂)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
        true_and, Fintype.sum_prod_type] at e ⊢
      rw [Fin.sum_univ_two (f := fun s : Fin 2 =>
          ∑ i : Fin 4, ∑ j : Fin 2, V.1 (0, i₁, j₁) (s, i, j) * star (V.1 (0, i₂, j₂) (s, i, j)))] at e
      have h0 : ∑ i : Fin 4, ∑ j : Fin 2, V.1 (0, i₁, j₁) (1, i, j) * star (V.1 (0, i₂, j₂) (1, i, j)) = 0 := by
        apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
        simp [hV_block 0 1 i₁ i j₁ j (by decide)]
      rw [h0, add_zero] at e
      exact e
    have hW1_unit : W1 ∈ Matrix.unitaryGroup (Fin 4 × Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      change W1 * W1ᴴ = 1
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      have e := congrFun (congrFun (mul_conj_eq_one V.2) (1, i₁, j₁)) (1, i₂, j₂)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
        true_and, Fintype.sum_prod_type] at e ⊢
      rw [Fin.sum_univ_two (f := fun s : Fin 2 =>
          ∑ i : Fin 4, ∑ j : Fin 2, V.1 (1, i₁, j₁) (s, i, j) * star (V.1 (1, i₂, j₂) (s, i, j)))] at e
      have h0 : ∑ i : Fin 4, ∑ j : Fin 2, V.1 (1, i₁, j₁) (0, i, j) * star (V.1 (1, i₂, j₂) (0, i, j)) = 0 := by
        apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
        simp [hV_block 1 0 i₁ i j₁ j (by decide)]
      rw [h0, zero_add] at e
      exact e
    -- Helper: how V * rhoU A B C * V⁻¹ acts on each block
    have hV_conj_blk0 : ∀ (A : Matrix.specialUnitaryGroup (Fin 4) ℂ)
        (B C : Matrix.specialUnitaryGroup (Fin 2) ℂ) i₁ i₂ j₁ j₂,
        (V * rhoU A B C * V⁻¹).1 (0, i₁, j₁) (0, i₂, j₂) =
        (W0 * kronMat A.1 B.1 * W0ᴴ) (i₁, j₁) (i₂, j₂) := by
      intro A B C i₁ i₂ j₁ j₂
      change ((V.1 * rhoMat A.1 B.1 C.1) * V.1ᴴ) (0, i₁, j₁) (0, i₂, j₂) = _
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rhoMat, kronMat, Fintype.sum_prod_type]
      rw [Fin.sum_univ_two]
      have hz1 : ∑ x : Fin 4, ∑ y : Fin 2,
          (∑ s : Fin 2, ∑ a : Fin 4, ∑ b : Fin 2,
            V.1 (0, i₁, j₁) (s, a, b) *
              if s = 1 then if s = 0 then A.1 a x * B.1 b y else star (A.1 a x) * C.1 b y else 0) *
          star (V.1 (0, i₂, j₂) (1, x, y)) = 0 := by
        apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
        simp [hV_block 0 1 i₂ x j₂ y (by decide)]
      rw [hz1, add_zero]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      congr 1
      rw [Fin.sum_univ_two]; simp [W0]
    have hV_conj_blk1 : ∀ (A : Matrix.specialUnitaryGroup (Fin 4) ℂ)
        (B C : Matrix.specialUnitaryGroup (Fin 2) ℂ) i₁ i₂ j₁ j₂,
        (V * rhoU A B C * V⁻¹).1 (1, i₁, j₁) (1, i₂, j₂) =
        (W1 * kronMat (A.1.map (starRingEnd ℂ)) C.1 * W1ᴴ) (i₁, j₁) (i₂, j₂) := by
      intro A B C i₁ i₂ j₁ j₂
      change ((V.1 * rhoMat A.1 B.1 C.1) * V.1ᴴ) (1, i₁, j₁) (1, i₂, j₂) = _
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rhoMat, kronMat, Matrix.map_apply,
        Fintype.sum_prod_type]
      rw [Fin.sum_univ_two]
      have hz0 : ∑ x : Fin 4, ∑ y : Fin 2,
          (∑ s : Fin 2, ∑ a : Fin 4, ∑ b : Fin 2,
            V.1 (1, i₁, j₁) (s, a, b) *
              if s = 0 then if s = 0 then A.1 a x * B.1 b y else star (A.1 a x) * C.1 b y else 0) *
          star (V.1 (1, i₂, j₂) (0, x, y)) = 0 := by
        apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
        simp [hV_block 1 0 i₂ x j₂ y (by decide)]
      rw [hz0, zero_add]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      congr 1
      rw [Fin.sum_univ_two]; simp [W1]
    -- Apply block_tensor_decomp to W0 and W1!
    have hW0_norm : ∀ B : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        ∃ B' : Matrix.specialUnitaryGroup (Fin 2) ℂ,
          W0 * liftB B.1 * W0ᴴ = liftB B'.1 := by
      intro B
      have hmem : V * rhoU 1 B 1 * V⁻¹ ∈ HSet := (hV_norm _).mpr (rhoU_mem_HSet 1 B 1)
      obtain ⟨A', B', C', hEq⟩ := hmem
      have h1 : ∀ i₁ i₂ j₁ j₂, (A'.1.map (starRingEnd ℂ)) i₁ i₂ * C'.1 j₁ j₂ =
          if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 := by
        intro i₁ i₂ j₁ j₂
        have e := hV_conj_blk1 1 B 1 i₁ i₂ j₁ j₂
        rw [hEq] at e
        simp only [OneMemClass.coe_one] at e
        have hI : kronMat ((1 : Matrix (Fin 4) (Fin 4) ℂ).map (starRingEnd ℂ))
            (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
          by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
            simp [kronMat, Matrix.one_apply, ha, hb]
        rw [hI, Matrix.mul_one, mul_conj_eq_one hW1_unit] at e
        simpa [rhoMat, Matrix.one_apply, Complex.star_def] using e
      rcases kernel_aux (conj_mem_SU4 A') C'.2 h1 with ⟨hAc, _⟩ | ⟨hAc, _⟩
      · have hA1 : A'.1 = 1 := by
          ext i j
          have := congrArg star (congrFun (congrFun hAc i) j)
          by_cases h : i = j <;> simpa [Matrix.one_apply, h, Complex.star_def] using this
        refine ⟨B', ?_⟩
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        have e := hV_conj_blk0 1 B 1 i₁ i₂ j₁ j₂
        rw [hEq, hA1] at e
        simp only [OneMemClass.coe_one] at e
        have hB1 : kronMat (1 : Matrix (Fin 4) (Fin 4) ℂ) B.1 = liftB B.1 := by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases ha : a₁ = a₂ <;> simp [kronMat, liftB, Matrix.one_apply, ha]
        rw [hB1] at e
        by_cases hi : i₁ = i₂ <;> simpa [liftB, rhoMat, Matrix.one_apply, hi] using e.symm
      · have hAm1 : A'.1 = -1 := by
          ext i j
          have := congrArg star (congrFun (congrFun hAc i) j)
          by_cases h : i = j <;> simpa [Matrix.one_apply, h, Complex.star_def] using this
        refine ⟨su2NegOne * B', ?_⟩
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        have e := hV_conj_blk0 1 B 1 i₁ i₂ j₁ j₂
        rw [hEq, hAm1] at e
        simp only [OneMemClass.coe_one] at e
        have hB1 : kronMat (1 : Matrix (Fin 4) (Fin 4) ℂ) B.1 = liftB B.1 := by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases ha : a₁ = a₂ <;> simp [kronMat, liftB, Matrix.one_apply, ha]
        rw [hB1] at e
        have hnegB : (su2NegOne * B').1 = -B'.1 := by
          change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * B'.1 = -B'.1; simp
        rw [hnegB]
        by_cases hi : i₁ = i₂ <;> simpa [liftB, rhoMat, Matrix.one_apply, hi] using e.symm
    have hW1_norm : ∀ C : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        ∃ C' : Matrix.specialUnitaryGroup (Fin 2) ℂ,
          W1 * liftB C.1 * W1ᴴ = liftB C'.1 := by
      intro C
      have hmem : V * rhoU 1 1 C * V⁻¹ ∈ HSet := (hV_norm _).mpr (rhoU_mem_HSet 1 1 C)
      obtain ⟨A', B', C', hEq⟩ := hmem
      have h0 : ∀ i₁ i₂ j₁ j₂, A'.1 i₁ i₂ * B'.1 j₁ j₂ =
          if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 := by
        intro i₁ i₂ j₁ j₂
        have e := hV_conj_blk0 1 1 C i₁ i₂ j₁ j₂
        rw [hEq] at e
        simp only [OneMemClass.coe_one] at e
        have hI : kronMat (1 : Matrix (Fin 4) (Fin 4) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
          by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
            simp [kronMat, Matrix.one_apply, ha, hb]
        rw [hI, Matrix.mul_one, mul_conj_eq_one hW0_unit] at e
        simpa [rhoMat, Matrix.one_apply] using e
      rcases kernel_aux A'.2 B'.2 h0 with ⟨hA1, _⟩ | ⟨hAm1, _⟩
      · refine ⟨C', ?_⟩
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        have e := hV_conj_blk1 1 1 C i₁ i₂ j₁ j₂
        rw [hEq, hA1] at e
        simp only [OneMemClass.coe_one] at e
        have hC1 : kronMat ((1 : Matrix (Fin 4) (Fin 4) ℂ).map (starRingEnd ℂ)) C.1 = liftB C.1 := by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases ha : a₁ = a₂ <;> simp [kronMat, liftB, ha]
        rw [hC1] at e
        by_cases hi : i₁ = i₂ <;> simpa [liftB, rhoMat, Matrix.one_apply, hi] using e.symm
      · refine ⟨su2NegOne * C', ?_⟩
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        have e := hV_conj_blk1 1 1 C i₁ i₂ j₁ j₂
        rw [hEq, hAm1] at e
        simp only [OneMemClass.coe_one] at e
        have hC1 : kronMat ((1 : Matrix (Fin 4) (Fin 4) ℂ).map (starRingEnd ℂ)) C.1 = liftB C.1 := by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases ha : a₁ = a₂ <;> simp [kronMat, liftB, ha]
        rw [hC1] at e
        have hnegC : (su2NegOne * C').1 = -C'.1 := by
          change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * C'.1 = -C'.1; simp
        rw [hnegC]
        by_cases hi : i₁ = i₂ <;> simpa [liftB, rhoMat, Matrix.one_apply, hi] using e.symm
    obtain ⟨A₀, B₀, hW0_eq⟩ := block_tensor_decomp W0 hW0_unit hW0_norm
    obtain ⟨A₁, C₀, hW1_eq⟩ := block_tensor_decomp W1 hW1_unit hW1_norm
    -- Step 3: Show M := (A₀-bar)ᴴ * A₁ is scalar!
    let A₀bar : Matrix.unitaryGroup (Fin 4) ℂ :=
      ⟨A₀.1.map (starRingEnd ℂ), by
        rw [Matrix.mem_unitaryGroup_iff]
        change A₀.1.map (starRingEnd ℂ) * (A₀.1.map (starRingEnd ℂ))ᴴ = 1
        have hA := mul_conj_eq_one A₀.2
        ext i j
        have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => star (M i j)) hA
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.map_apply,
          map_sum, map_mul, Complex.star_def] at hij ⊢
        convert hij using 1; by_cases h : i = j <;> simp [h]⟩
    let M : Matrix (Fin 4) (Fin 4) ℂ := A₀bar.1ᴴ * A₁.1
    have hM_comm : ∀ A : Matrix.specialUnitaryGroup (Fin 4) ℂ,
        M * (A.1 * A.1) = (A.1 * A.1) * M := by
      intro A
      -- Conjugate rhoU Ac 1 1 where Ac = A-bar ∈ SU(4)
      let Ac : Matrix.specialUnitaryGroup (Fin 4) ℂ := ⟨A.1.map (starRingEnd ℂ), conj_mem_SU4 A⟩
      have hmem : V * rhoU Ac 1 1 * V⁻¹ ∈ HSet := (hV_norm _).mpr (rhoU_mem_HSet Ac 1 1)
      obtain ⟨A', B', C', hEq⟩ := hmem
      -- Compute block 0: (A₀ * Ac * A₀ᴴ) ⊗ I₂ = A' ⊗ B'
      have hblk0 : ∀ i₁ i₂ j₁ j₂,
          (A₀.1 * Ac.1 * A₀.1ᴴ) i₁ i₂ * (1 : Matrix (Fin 2) (Fin 2) ℂ) j₁ j₂ =
          A'.1 i₁ i₂ * B'.1 j₁ j₂ := by
        intro i₁ i₂ j₁ j₂
        have e := hV_conj_blk0 Ac 1 1 i₁ i₂ j₁ j₂
        rw [hEq] at e
        simp only [OneMemClass.coe_one] at e
        have hW0k : W0 = kronMat A₀.1 B₀.1 := hW0_eq
        rw [hW0k, kronMat_conjTranspose, kronMat_mul, kronMat_mul, Matrix.mul_one,
          mul_conj_eq_one B₀.2.1] at e
        simpa [rhoMat, kronMat] using e.symm
      -- Compute block 1: (A₁ * A * A₁ᴴ) ⊗ I₂ = (A'-bar) ⊗ C'
      have hblk1 : ∀ i₁ i₂ j₁ j₂,
          (A₁.1 * A.1 * A₁.1ᴴ) i₁ i₂ * (1 : Matrix (Fin 2) (Fin 2) ℂ) j₁ j₂ =
          star (A'.1 i₁ i₂) * C'.1 j₁ j₂ := by
        intro i₁ i₂ j₁ j₂
        have e := hV_conj_blk1 Ac 1 1 i₁ i₂ j₁ j₂
        rw [hEq] at e
        simp only [OneMemClass.coe_one] at e
        have hAcmap : Ac.1.map (starRingEnd ℂ) = A.1 := by
          ext a x; simp [Ac]
        have hW1k : W1 = kronMat A₁.1 C₀.1 := hW1_eq
        rw [hAcmap, hW1k, kronMat_conjTranspose, kronMat_mul, kronMat_mul, Matrix.mul_one,
          mul_conj_eq_one C₀.2.1] at e
        simpa [rhoMat, kronMat] using e.symm
      -- From hblk0: B' = ε • 1 (ε = ±1) and A' = ε • (A₀ * Ac * A₀ᴴ)
      have hA'ne : ∃ i₁ i₂, A'.1 i₁ i₂ ≠ 0 := by
        by_contra hall; push Not at hall
        have h0 : A'.1 = 0 := by ext i₁ i₂; exact hall i₁ i₂
        have h1 := mul_conj_eq_one A'.2.1
        rw [h0, zero_mul] at h1
        exact zero_ne_one (congrFun (congrFun h1 0) 0)
      obtain ⟨i₀, j₀, hi₀⟩ := hA'ne
      have hB'diag : B'.1 0 1 = 0 ∧ B'.1 1 0 = 0 := by
        constructor
        · have h := hblk0 i₀ j₀ 0 1; simp at h; exact h.resolve_left hi₀
        · have h := hblk0 i₀ j₀ 1 0; simp at h; exact h.resolve_left hi₀
      have hB'eq : B'.1 0 0 = B'.1 1 1 := by
        have h0 := hblk0 i₀ j₀ 0 0; simp at h0
        have h1 := hblk0 i₀ j₀ 1 1; simp at h1
        exact mul_left_cancel₀ hi₀ (h0.symm.trans h1)
      have hB'sq : B'.1 0 0 * B'.1 0 0 = 1 := by
        have hdet := det_eq_one_of_SU B'.2
        rw [Matrix.det_fin_two, hB'diag.1, hB'diag.2, ← hB'eq] at hdet
        simpa using hdet
      have hC'diag : C'.1 0 1 = 0 ∧ C'.1 1 0 = 0 := by
        constructor
        · have h := hblk1 i₀ j₀ 0 1; simp at h; exact h.resolve_left hi₀
        · have h := hblk1 i₀ j₀ 1 0; simp at h; exact h.resolve_left hi₀
      have hC'eq : C'.1 0 0 = C'.1 1 1 := by
        have hsi₀ : star (A'.1 i₀ j₀) ≠ 0 := star_ne_zero.mpr hi₀
        have h0 := hblk1 i₀ j₀ 0 0; simp at h0
        have h1 := hblk1 i₀ j₀ 1 1; simp at h1
        exact mul_left_cancel₀ hsi₀ (h0.symm.trans h1)
      have hC'sq : C'.1 0 0 * C'.1 0 0 = 1 := by
        have hdet := det_eq_one_of_SU C'.2
        rw [Matrix.det_fin_two, hC'diag.1, hC'diag.2, ← hC'eq] at hdet
        simpa using hdet
      set ε := B'.1 0 0
      set η := C'.1 0 0
      have hε : ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp (by simpa [sq] using hB'sq)
      have hη : η = 1 ∨ η = -1 := sq_eq_one_iff.mp (by simpa [sq] using hC'sq)
      have hrel : A₁.1 * A.1 * A₁.1ᴴ = (ε * η) • (A₀bar.1 * A.1 * A₀bar.1ᴴ) := by
        ext i₁ i₂
        have e0 : (A₀.1 * Ac.1 * A₀.1ᴴ) i₁ i₂ = A'.1 i₁ i₂ * ε := by
          have := hblk0 i₁ i₂ 0 0; simp only [Matrix.one_apply_eq, mul_one] at this; exact this
        have e1 : (A₁.1 * A.1 * A₁.1ᴴ) i₁ i₂ = star (A'.1 i₁ i₂) * η := by
          have := hblk1 i₁ i₂ 0 0; simp only [Matrix.one_apply_eq, mul_one] at this; exact this
        have hconj0 : star ((A₀.1 * Ac.1 * A₀.1ᴴ) i₁ i₂) = (A₀bar.1 * A.1 * A₀bar.1ᴴ) i₁ i₂ := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A₀bar, Ac, Matrix.map_apply,
            map_sum, map_mul, Complex.star_def, RingHomCompTriple.comp_apply,
            RingHom.id_apply]
        have hε_star : star ε = ε := by rcases hε with h | h <;> rw [h] <;> simp
        have hA'star : star (A'.1 i₁ i₂) = ε * (A₀bar.1 * A.1 * A₀bar.1ᴴ) i₁ i₂ := by
          have h1 : A'.1 i₁ i₂ = ε * (A₀.1 * Ac.1 * A₀.1ᴴ) i₁ i₂ := by
            rcases hε with h | h
            · rw [h] at e0 ⊢; linear_combination -e0
            · rw [h] at e0 ⊢; linear_combination e0
          rw [h1, star_mul', hε_star, hconj0, mul_comm]
        rw [e1, hA'star]
        simp only [Matrix.smul_apply, smul_eq_mul]
        ring
      have hεη_sq : (ε * η) * (ε * η) = 1 := by
        rcases hε with h1 | h1 <;> rcases hη with h2 | h2 <;> rw [h1, h2] <;> norm_num
      have hrel_sq : A₁.1 * (A.1 * A.1) * A₁.1ᴴ = A₀bar.1 * (A.1 * A.1) * A₀bar.1ᴴ := by
        have hL : (A₁.1 * A.1 * A₁.1ᴴ) * (A₁.1 * A.1 * A₁.1ᴴ) = A₁.1 * (A.1 * A.1) * A₁.1ᴴ := by
          calc (A₁.1 * A.1 * A₁.1ᴴ) * (A₁.1 * A.1 * A₁.1ᴴ)
              = A₁.1 * A.1 * (A₁.1ᴴ * A₁.1) * A.1 * A₁.1ᴴ := by simp [Matrix.mul_assoc]
            _ = A₁.1 * (A.1 * A.1) * A₁.1ᴴ := by
                rw [conj_mul_eq_one A₁.2]; simp [Matrix.mul_assoc]
        have hR : (A₀bar.1 * A.1 * A₀bar.1ᴴ) * (A₀bar.1 * A.1 * A₀bar.1ᴴ) =
            A₀bar.1 * (A.1 * A.1) * A₀bar.1ᴴ := by
          calc (A₀bar.1 * A.1 * A₀bar.1ᴴ) * (A₀bar.1 * A.1 * A₀bar.1ᴴ)
              = A₀bar.1 * A.1 * (A₀bar.1ᴴ * A₀bar.1) * A.1 * A₀bar.1ᴴ := by simp [Matrix.mul_assoc]
            _ = A₀bar.1 * (A.1 * A.1) * A₀bar.1ᴴ := by
                rw [conj_mul_eq_one A₀bar.2]; simp [Matrix.mul_assoc]
        rw [← hL, hrel, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hεη_sq, one_smul, hR]
      calc M * (A.1 * A.1) = A₀bar.1ᴴ * (A₁.1 * (A.1 * A.1) * A₁.1ᴴ) * A₁.1 := by
              simp only [M, Matrix.mul_assoc]
              rw [conj_mul_eq_one A₁.2, Matrix.mul_one]
        _ = A₀bar.1ᴴ * (A₀bar.1 * (A.1 * A.1) * A₀bar.1ᴴ) * A₁.1 := by rw [hrel_sq]
        _ = (A₀bar.1ᴴ * A₀bar.1) * (A.1 * A.1) * (A₀bar.1ᴴ * A₁.1) := by simp [Matrix.mul_assoc]
        _ = (A.1 * A.1) * M := by rw [conj_mul_eq_one A₀bar.2, Matrix.one_mul]
    obtain ⟨μ, hμ⟩ := scalar_of_comm_su4_squares hM_comm
    have hA1_eq : A₁.1 = μ • A₀bar.1 := by
      calc A₁.1 = (A₀bar.1 * A₀bar.1ᴴ) * A₁.1 := by
              rw [mul_conj_eq_one A₀bar.2, Matrix.one_mul]
        _ = A₀bar.1 * M := Matrix.mul_assoc _ _ _
        _ = A₀bar.1 * (μ • 1) := by rw [hμ]
        _ = μ • A₀bar.1 := by rw [Matrix.mul_smul, Matrix.mul_one]
    have hμ_norm : ‖μ‖ = 1 := by
      rw [norm_eq_one_iff_mul_star]
      have h1 : A₁.1 * A₁.1ᴴ = 1 := mul_conj_eq_one A₁.2
      rw [hA1_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_conj_eq_one A₀bar.2] at h1
      simpa [Matrix.one_apply, Complex.star_def] using congrFun (congrFun h1 0) 0
    -- Factor A₀ = α • A with A ∈ SU(4), ‖α‖ = 1
    obtain ⟨α, hα_norm, hα4⟩ := exists_circle_fourth_root (det_norm_one_of_unitary A₀.2)
    have hα_star : α * star α = 1 := norm_eq_one_iff_mul_star.mp hα_norm
    have hα_star' : star α * α = 1 := norm_eq_one_iff_star_mul.mp hα_norm
    let A : Matrix.specialUnitaryGroup (Fin 4) ℂ :=
      ⟨star α • A₀.1, by
        rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
        constructor
        · change (star α • A₀.1) * (star α • A₀.1)ᴴ = 1
          rw [Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            mul_conj_eq_one A₀.2]
          have h1 : star α * α = 1 := hα_star'
          rw [h1, one_smul]
        · rw [Matrix.det_smul, Fintype.card_fin]
          calc star α ^ 4 * A₀.1.det = star α ^ 4 * α ^ 4 := by rw [hα4]
            _ = (star α * α) ^ 4 := by ring
            _ = 1 := by rw [hα_star', one_pow]⟩
    let B : Matrix.unitaryGroup (Fin 2) ℂ :=
      ⟨α • B₀.1, by
        rw [Matrix.mem_unitaryGroup_iff]
        change (α • B₀.1) * (α • B₀.1)ᴴ = 1
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          mul_conj_eq_one B₀.2.1]
        have h1 : α * star α = 1 := hα_star
        rw [h1, one_smul]⟩
    let C : Matrix.unitaryGroup (Fin 2) ℂ :=
      ⟨(μ * star α) • C₀.1, by
        rw [Matrix.mem_unitaryGroup_iff]
        change ((μ * star α) • C₀.1) * ((μ * star α) • C₀.1)ᴴ = 1
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          mul_conj_eq_one C₀.2.1]
        have h1 : (μ * star α) * star (μ * star α) = 1 := by
          rw [star_mul', star_star]
          calc μ * star α * (star μ * α) = (μ * star μ) * (star α * α) := by ring
            _ = 1 := by rw [norm_eq_one_iff_mul_star.mp hμ_norm, hα_star', mul_one]
        rw [h1, one_smul]⟩
    refine ⟨A, B, C, ?_⟩
    ext ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩
    by_cases hs : s₁ = s₂
    · subst hs
      fin_cases s₁
      · change W0 (i₁, j₁) (i₂, j₂) = _
        rw [hW0_eq]
        simp only [rhoMat, A, B, Matrix.smul_apply, smul_eq_mul, ↓reduceIte]
        calc A₀.1 i₁ i₂ * B₀.1 j₁ j₂ = (star α * α) * A₀.1 i₁ i₂ * B₀.1 j₁ j₂ := by
                rw [hα_star', one_mul]
          _ = star α * A₀.1 i₁ i₂ * (α * B₀.1 j₁ j₂) := by ring
      · change W1 (i₁, j₁) (i₂, j₂) = _
        rw [hW1_eq, hA1_eq]
        simp only [Fin.mk_one, rhoMat, A, C, A₀bar, Matrix.smul_apply, Matrix.map_apply,
          smul_eq_mul, ↓reduceIte, Fin.one_eq_zero_iff, star_mul', star_star]
        rw [← Complex.star_def]
        calc μ * star (A₀.1 i₁ i₂) * C₀.1 j₁ j₂
            = (α * star α) * μ * star (A₀.1 i₁ i₂) * C₀.1 j₁ j₂ := by rw [hα_star, one_mul]
          _ = α * star (A₀.1 i₁ i₂) * (μ * star α * C₀.1 j₁ j₂) := by ring
    · simp [rhoMat, hs, hV_block s₁ s₂ i₁ i₂ j₁ j₂ hs]

theorem main_proof : type_of% @OMA.S_mo_384647.main :=
  ⟨centralizer_part, normalizer_part, kernel_part⟩

end OMA.P_mo_384647

theorem OMA.solution : type_of% @OMA.S_mo_384647.main :=
  OMA.P_mo_384647.main_proof
