import OMAStatements.S_mo_38011
import Mathlib

namespace OMA.S_mo_38011

private lemma unitary_mul_ct {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : U * U.conjTranspose = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

private lemma unitary_ct_mul {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : U.conjTranspose * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private def antiDiag (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i.rev = j then 1 else 0

private lemma antiDiag_transpose (n : ℕ) : (antiDiag n).transpose = antiDiag n := by
  ext i j
  simp only [Matrix.transpose_apply, antiDiag, Matrix.of_apply]
  by_cases h : j.rev = i
  · have h' : i.rev = j := by rw [← h, Fin.rev_rev]
    simp [h, h']
  · have h' : i.rev ≠ j := fun hc => h (by rw [← hc, Fin.rev_rev])
    simp [h, h']

private lemma antiDiag_conjTranspose (n : ℕ) : (antiDiag n).conjTranspose = antiDiag n := by
  ext i j
  simp only [Matrix.conjTranspose_apply, antiDiag, Matrix.of_apply]
  by_cases h : j.rev = i
  · have h' : i.rev = j := by rw [← h, Fin.rev_rev]
    simp [h, h']
  · have h' : i.rev ≠ j := fun hc => h (by rw [← hc, Fin.rev_rev])
    simp [h, h']

private lemma antiDiag_mul_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (antiDiag n * M) i j = M i.rev j := by
  simp [Matrix.mul_apply, antiDiag]

private lemma mul_antiDiag_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (M * antiDiag n) i j = M i j.rev := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single j.rev]
  · simp [antiDiag]
  · intro k _ hk
    have : k.rev ≠ j := fun hc => hk (by rw [← hc, Fin.rev_rev])
    simp [antiDiag, this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma antiDiag_mul_antiDiag (n : ℕ) : antiDiag n * antiDiag n = 1 := by
  ext i j
  rw [antiDiag_mul_apply]
  simp [antiDiag, Matrix.one_apply]

private noncomputable def s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private lemma s2_mul_s2 : s2 * s2 = (2 : ℂ)⁻¹ := by
  rw [s2, ← mul_inv]
  congr 1
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma star_s2 : star s2 = s2 := by
  simp [s2]

private lemma star_I_mul_s2 : star (Complex.I * s2) = -(Complex.I * s2) := by
  rw [star_mul, star_s2, Complex.star_def, Complex.conj_I]
  ring

private noncomputable def conjMat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if j < j.rev then
      if i = j ∨ i = j.rev then s2 else 0
    else if j.rev < j then
      if i = j.rev then Complex.I * s2 else if i = j then -(Complex.I * s2) else 0
    else
      if i = j then 1 else 0

private lemma conjMat_eq_zero_of_ne {n : ℕ} {i j : Fin n} (h1 : i ≠ j) (h2 : i ≠ j.rev) :
    conjMat n i j = 0 := by
  simp only [conjMat, Matrix.of_apply]
  split_ifs <;> simp_all

private lemma conjMat_lt_self {n : ℕ} {j : Fin n} (hj : j < j.rev) :
    conjMat n j j = s2 := by
  simp [conjMat, hj]

private lemma conjMat_lt_rev {n : ℕ} {j : Fin n} (hj : j < j.rev) :
    conjMat n j.rev j = s2 := by
  simp [conjMat, hj]

private lemma conjMat_gt_rev {n : ℕ} {j : Fin n} (hj : j.rev < j) :
    conjMat n j.rev j = Complex.I * s2 := by
  simp [conjMat, not_lt.mpr hj.le, hj]

private lemma conjMat_gt_self {n : ℕ} {j : Fin n} (hj : j.rev < j) :
    conjMat n j j = -(Complex.I * s2) := by
  simp [conjMat, not_lt.mpr hj.le, hj, hj.ne']

private lemma conjMat_eq_self {n : ℕ} {j : Fin n} (hj : j = j.rev) :
    conjMat n j j = 1 := by
  simp [conjMat, ← hj]

private lemma conjMat_conjTranspose_mul (n : ℕ) :
    (conjMat n).conjTranspose * conjMat n = 1 := by
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply]
  rcases lt_trichotomy j j.rev with hj | hj | hj
  · have hne : j ≠ j.rev := hj.ne
    have hsum : ∑ i : Fin n, star (conjMat n i j) * conjMat n i k =
        star (conjMat n j j) * conjMat n j k +
        star (conjMat n j.rev j) * conjMat n j.rev k := by
      rw [← Finset.sum_subset (s₁ := {j, j.rev}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [conjMat_eq_zero_of_ne hi.1 hi.2, star_zero, zero_mul]
    rw [hsum, conjMat_lt_self hj, conjMat_lt_rev hj, star_s2]
    by_cases hkj : j = k
    · subst hkj
      rw [if_pos rfl, conjMat_lt_self hj, conjMat_lt_rev hj, s2_mul_s2]
      ring
    · rw [if_neg hkj]
      by_cases hkr : j.rev = k
      · subst hkr
        have hklt : j.rev.rev < j.rev := by simpa using hj
        have h1 : conjMat n j j.rev = Complex.I * s2 := by
          simpa [Fin.rev_rev] using conjMat_gt_rev hklt
        have h2 : conjMat n j.rev j.rev = -(Complex.I * s2) := conjMat_gt_self hklt
        rw [h1, h2]
        ring
      · have h1 : conjMat n j k = 0 :=
          conjMat_eq_zero_of_ne hkj (fun hc => hkr (by rw [hc, Fin.rev_rev]))
        have h2 : conjMat n j.rev k = 0 :=
          conjMat_eq_zero_of_ne hkr (fun hc => hkj (by
            have := congrArg Fin.rev hc; simpa using this))
        rw [h1, h2]; ring
  · have hsum : ∑ i : Fin n, star (conjMat n i j) * conjMat n i k =
        star (conjMat n j j) * conjMat n j k := by
      rw [Finset.sum_eq_single j]
      · intro i _ hij
        rw [conjMat_eq_zero_of_ne hij (by rwa [← hj]), star_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, conjMat_eq_self hj, star_one, one_mul]
    by_cases hkj : j = k
    · subst hkj; simp [conjMat_eq_self hj]
    · rw [if_neg hkj]
      exact conjMat_eq_zero_of_ne hkj (fun hc => hkj (by
        have := congrArg Fin.rev hc; simpa [← hj] using this))
  · have hne : j ≠ j.rev := hj.ne'
    have hsum : ∑ i : Fin n, star (conjMat n i j) * conjMat n i k =
        star (conjMat n j.rev j) * conjMat n j.rev k +
        star (conjMat n j j) * conjMat n j k := by
      rw [← Finset.sum_subset (s₁ := {j.rev, j}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne.symm]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [conjMat_eq_zero_of_ne hi.2 hi.1, star_zero, zero_mul]
    rw [hsum, conjMat_gt_rev hj, conjMat_gt_self hj, star_neg, star_I_mul_s2]
    by_cases hkj : j = k
    · subst hkj
      rw [if_pos rfl, conjMat_gt_rev hj, conjMat_gt_self hj]
      calc -(Complex.I * s2) * (Complex.I * s2) +
            -(-(Complex.I * s2)) * -(Complex.I * s2)
          = -((Complex.I * Complex.I) * (s2 * s2)) - ((Complex.I * Complex.I) * (s2 * s2)) := by
              ring
        _ = 1 := by rw [Complex.I_mul_I, s2_mul_s2]; norm_num
    · rw [if_neg hkj]
      by_cases hkr : j.rev = k
      · subst hkr
        have hklt : j.rev < j.rev.rev := by simpa using hj
        have h1 : conjMat n j.rev j.rev = s2 := conjMat_lt_self hklt
        have h2 : conjMat n j j.rev = s2 := by simpa [Fin.rev_rev] using conjMat_lt_rev hklt
        rw [h1, h2]
        ring
      · have h1 : conjMat n j.rev k = 0 :=
          conjMat_eq_zero_of_ne hkr (fun hc => hkj (by
            have := congrArg Fin.rev hc; simpa using this))
        have h2 : conjMat n j k = 0 :=
          conjMat_eq_zero_of_ne hkj (fun hc => hkr (by rw [hc, Fin.rev_rev]))
        rw [h1, h2]; ring

private lemma conjMat_mul_conjTranspose (n : ℕ) :
    conjMat n * (conjMat n).conjTranspose = 1 :=
  mul_eq_one_comm.mp (conjMat_conjTranspose_mul n)

private lemma conjMat_transpose_mul_antiDiag_mul (n : ℕ) :
    (conjMat n).transpose * antiDiag n * conjMat n = 1 := by
  rw [Matrix.mul_assoc]
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, antiDiag_mul_apply]
  rcases lt_trichotomy j j.rev with hj | hj | hj
  · have hne : j ≠ j.rev := hj.ne
    have hsum : ∑ i : Fin n, conjMat n i j * conjMat n i.rev k =
        conjMat n j j * conjMat n j.rev k +
        conjMat n j.rev j * conjMat n j.rev.rev k := by
      rw [← Finset.sum_subset (s₁ := {j, j.rev}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [conjMat_eq_zero_of_ne hi.1 hi.2, zero_mul]
    rw [hsum, Fin.rev_rev, conjMat_lt_self hj, conjMat_lt_rev hj]
    by_cases hkj : j = k
    · subst hkj
      rw [if_pos rfl, conjMat_lt_rev hj, conjMat_lt_self hj, s2_mul_s2]
      ring
    · rw [if_neg hkj]
      by_cases hkr : j.rev = k
      · subst hkr
        have hklt : j.rev.rev < j.rev := by simpa using hj
        have h1 : conjMat n j.rev j.rev = -(Complex.I * s2) := conjMat_gt_self hklt
        have h2 : conjMat n j j.rev = Complex.I * s2 := by
          simpa [Fin.rev_rev] using conjMat_gt_rev hklt
        rw [h1, h2]; ring
      · have h1 : conjMat n j.rev k = 0 :=
          conjMat_eq_zero_of_ne hkr (fun hc => hkj (by
            have := congrArg Fin.rev hc; simpa using this))
        have h2 : conjMat n j k = 0 :=
          conjMat_eq_zero_of_ne hkj (fun hc => hkr (by rw [hc, Fin.rev_rev]))
        rw [h1, h2]; ring
  · have hsum : ∑ i : Fin n, conjMat n i j * conjMat n i.rev k =
        conjMat n j j * conjMat n j.rev k := by
      rw [Finset.sum_eq_single j]
      · intro i _ hij
        rw [conjMat_eq_zero_of_ne hij (by rwa [← hj]), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, ← hj, conjMat_eq_self hj, one_mul]
    by_cases hkj : j = k
    · subst hkj; simp [conjMat_eq_self hj]
    · rw [if_neg hkj]
      exact conjMat_eq_zero_of_ne hkj (fun hc => hkj (by
        have := congrArg Fin.rev hc; simpa [← hj] using this))
  · have hne : j ≠ j.rev := hj.ne'
    have hsum : ∑ i : Fin n, conjMat n i j * conjMat n i.rev k =
        conjMat n j.rev j * conjMat n j.rev.rev k +
        conjMat n j j * conjMat n j.rev k := by
      rw [← Finset.sum_subset (s₁ := {j.rev, j}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne.symm]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [conjMat_eq_zero_of_ne hi.2 hi.1, zero_mul]
    rw [hsum, Fin.rev_rev, conjMat_gt_rev hj, conjMat_gt_self hj]
    by_cases hkj : j = k
    · subst hkj
      rw [if_pos rfl, conjMat_gt_self hj, conjMat_gt_rev hj]
      calc (Complex.I * s2) * -(Complex.I * s2) + -(Complex.I * s2) * (Complex.I * s2)
          = -((Complex.I * Complex.I) * (s2 * s2)) - ((Complex.I * Complex.I) * (s2 * s2)) := by
              ring
        _ = 1 := by rw [Complex.I_mul_I, s2_mul_s2]; norm_num
    · rw [if_neg hkj]
      by_cases hkr : j.rev = k
      · subst hkr
        have hklt : j.rev < j.rev.rev := by simpa using hj
        have h1 : conjMat n j j.rev = s2 := by simpa [Fin.rev_rev] using conjMat_lt_rev hklt
        have h2 : conjMat n j.rev j.rev = s2 := conjMat_lt_self hklt
        rw [h1, h2]; ring
      · have h1 : conjMat n j k = 0 :=
          conjMat_eq_zero_of_ne hkj (fun hc => hkr (by rw [hc, Fin.rev_rev]))
        have h2 : conjMat n j.rev k = 0 :=
          conjMat_eq_zero_of_ne hkr (fun hc => hkj (by
            have := congrArg Fin.rev hc; simpa using this))
        rw [h1, h2]; ring

private lemma conjMat_conjTranspose_transpose_mul (n : ℕ) :
    (conjMat n).conjTranspose.transpose * (conjMat n).conjTranspose = antiDiag n := by
  have h := conjMat_transpose_mul_antiDiag_mul n
  have h1 : (conjMat n).conjTranspose.transpose *
      ((conjMat n).transpose * antiDiag n * conjMat n) * (conjMat n).conjTranspose =
      (conjMat n).conjTranspose.transpose * 1 * (conjMat n).conjTranspose := by
    rw [h]
  simp only [Matrix.mul_one] at h1
  have h2 : (conjMat n).conjTranspose.transpose * (conjMat n).transpose = 1 := by
    rw [← Matrix.transpose_mul, conjMat_mul_conjTranspose, Matrix.transpose_one]
  calc (conjMat n).conjTranspose.transpose * (conjMat n).conjTranspose
      = (conjMat n).conjTranspose.transpose *
          ((conjMat n).transpose * antiDiag n * conjMat n) * (conjMat n).conjTranspose :=
        h1.symm
    _ = ((conjMat n).conjTranspose.transpose * (conjMat n).transpose) *
          antiDiag n * (conjMat n * (conjMat n).conjTranspose) := by
        simp only [Matrix.mul_assoc]
    _ = antiDiag n := by
        rw [h2, conjMat_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]

private lemma isUpperPosReal_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUpperPosReal n A) (hB : IsUpperPosReal n B) :
    IsUpperPosReal n (A * B) := by
  constructor
  · intro i j hji
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k < i
    · rw [hA.1 i k hki, zero_mul]
    · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
      rw [hB.1 k j hjk, mul_zero]
  · intro i
    rcases hA.2 i with ⟨a, ha, hai⟩
    rcases hB.2 i with ⟨b, hb, hbi⟩
    refine ⟨a * b, mul_pos ha hb, ?_⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hai, hbi, Complex.ofReal_mul]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hA.1 i k hlt, zero_mul]
      · rw [hB.1 k i hgt, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma isUpperPosReal_det_ne_zero {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hR : IsUpperPosReal n R) : R.det ≠ 0 := by
  have hut : R.IsUpperTriangular := fun i j h => hR.1 i j h
  rw [Matrix.det_of_isUpperTriangular hut]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  rcases hR.2 i with ⟨r, hr, hri⟩
  rw [hri]
  exact Complex.ofReal_ne_zero.mpr hr.ne'

private lemma isUpperPosReal_inv {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hR : IsUpperPosReal n R) : IsUpperPosReal n R⁻¹ := by
  have hdet : IsUnit R.det := isUnit_iff_ne_zero.mpr (isUpperPosReal_det_ne_zero hR)
  have hmul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hdet
  have hlow : ∀ (k : ℕ) (hk : k < n) (i : Fin n),
      (⟨k, hk⟩ : Fin n) < i → R⁻¹ i ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk i hki
      let j : Fin n := ⟨k, hk⟩
      have h0 : (R⁻¹ * R) i j = 0 := by
        rw [hmul, Matrix.one_apply_ne (ne_of_gt hki)]
      rw [Matrix.mul_apply] at h0
      have hsum : ∑ l : Fin n, R⁻¹ i l * R l j = R⁻¹ i j * R j j := by
        refine Finset.sum_eq_single j ?_ (fun h => absurd (Finset.mem_univ _) h)
        intro l _ hlj
        rcases lt_or_gt_of_ne hlj with hlt | hgt
        · have hl_lt_i : l < i := lt_trans hlt hki
          have hl0 : R⁻¹ i l = 0 := ih l.1 hlt l.2 i hl_lt_i
          rw [hl0, zero_mul]
        · rw [hR.1 l j hgt, mul_zero]
      rw [hsum] at h0
      rcases hR.2 j with ⟨r, hr, hrj⟩
      have hrne : R j j ≠ 0 := by rw [hrj]; exact Complex.ofReal_ne_zero.mpr hr.ne'
      exact (mul_eq_zero.mp h0).resolve_right hrne
  constructor
  · intro i j hji
    exact hlow j.1 j.2 i hji
  · intro i
    rcases hR.2 i with ⟨r, hr, hri⟩
    refine ⟨r⁻¹, inv_pos.mpr hr, ?_⟩
    have h1 : (R⁻¹ * R) i i = 1 := by rw [hmul, Matrix.one_apply_eq i]
    rw [Matrix.mul_apply] at h1
    have hsum : ∑ l : Fin n, R⁻¹ i l * R l i = R⁻¹ i i * R i i := by
      refine Finset.sum_eq_single i ?_ (fun h => absurd (Finset.mem_univ _) h)
      intro l _ hli
      rcases lt_or_gt_of_ne hli with hlt | hgt
      · rw [hlow l.1 l.2 i hlt, zero_mul]
      · rw [hR.1 l i hgt, mul_zero]
    rw [hsum, hri] at h1
    rw [Complex.ofReal_inv]
    exact eq_inv_of_mul_eq_one_left h1

private lemma qr_unique {n : ℕ} {U₁ U₂ R₁ R₂ : Matrix (Fin n) (Fin n) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hR₁ : IsUpperPosReal n R₁)
    (hR₂ : IsUpperPosReal n R₂)
    (heq : U₁ * R₁ = U₂ * R₂) :
    U₁ = U₂ ∧ R₁ = R₂ := by
  have hdet₁ : IsUnit R₁.det := isUnit_iff_ne_zero.mpr (isUpperPosReal_det_ne_zero hR₁)
  have hU₂_ct : U₂.conjTranspose * U₂ = 1 := unitary_ct_mul hU₂
  have hU₂_mc : U₂ * U₂.conjTranspose = 1 := unitary_mul_ct hU₂
  have hU₁_ct : U₁.conjTranspose * U₁ = 1 := unitary_ct_mul hU₁
  set D : Matrix (Fin n) (Fin n) ℂ := R₂ * R₁⁻¹
  have hD_up : IsUpperPosReal n D := isUpperPosReal_mul hR₂ (isUpperPosReal_inv hR₁)
  have hD_eq : D = U₂.conjTranspose * U₁ := by
    have h1 : U₂.conjTranspose * (U₁ * R₁) = U₂.conjTranspose * (U₂ * R₂) :=
      congrArg (U₂.conjTranspose * ·) heq
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU₂_ct, Matrix.one_mul] at h1
    have h2 : (U₂.conjTranspose * U₁ * R₁) * R₁⁻¹ = R₂ * R₁⁻¹ := congrArg (· * R₁⁻¹) h1
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv R₁ hdet₁, Matrix.mul_one] at h2
    exact h2.symm
  have hD_unit : D.conjTranspose * D = 1 := by
    rw [hD_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc U₂, hU₂_mc, Matrix.one_mul, hU₁_ct]
  have hD_inv : D⁻¹ = D.conjTranspose := by
    have hDdet : IsUnit D.det := isUnit_iff_ne_zero.mpr (isUpperPosReal_det_ne_zero hD_up)
    have h1 := congrArg (· * D⁻¹) hD_unit
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv D hDdet] using h1.symm
  have hD_inv_up : IsUpperPosReal n D⁻¹ := isUpperPosReal_inv hD_up
  have hD_one : D = 1 := by
    ext i j
    rw [Matrix.one_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [if_neg hij.ne]
      have h0 : D⁻¹ j i = 0 := hD_inv_up.1 j i hij
      rw [hD_inv, Matrix.conjTranspose_apply] at h0
      exact star_eq_zero.mp h0
    · rw [if_pos rfl]
      rcases hD_up.2 i with ⟨r, hr, hri⟩
      have h1 : (D.conjTranspose * D) i i = 1 := by rw [hD_unit, Matrix.one_apply_eq i]
      rw [Matrix.mul_apply] at h1
      have hsum : ∑ k : Fin n, D.conjTranspose i k * D k i =
          D.conjTranspose i i * D i i := by
        refine Finset.sum_eq_single i ?_ (fun h => absurd (Finset.mem_univ _) h)
        intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · have hk0 : D⁻¹ i k = 0 := hD_inv_up.1 i k hlt
          rw [hD_inv] at hk0
          rw [hk0, zero_mul]
        · rw [hD_up.1 k i hgt, mul_zero]
      rw [hsum, Matrix.conjTranspose_apply, hri] at h1
      have hr2 : r * r = 1 := by
        have h1' : ((r * r : ℝ) : ℂ) = (1 : ℂ) := by
          simpa [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul] using h1
        exact_mod_cast h1'
      have hr1 : r = 1 := by nlinarith
      rw [hri, hr1, Complex.ofReal_one]
    · rw [if_neg hij.ne']
      exact hD_up.1 i j hij
  have hR : R₁ = R₂ := by
    have h1 : D * R₁ = R₂ := by
      simp only [D, Matrix.mul_assoc, Matrix.nonsing_inv_mul R₁ hdet₁, Matrix.mul_one]
    rw [hD_one, Matrix.one_mul] at h1
    exact h1
  have hU : U₁ = U₂ := by
    have h1 : U₂ * D = U₁ := by
      rw [hD_eq, ← Matrix.mul_assoc, hU₂_mc, Matrix.one_mul]
    rw [hD_one, Matrix.mul_one] at h1
    exact h1.symm
  exact ⟨hU, hR⟩

private lemma qr_exists {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ∃ U R : Matrix (Fin n) (Fin n) ℂ,
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ IsUpperPosReal n R ∧ A.1 = U * R := by
  open InnerProductSpace in
  let f : Fin n → EuclideanSpace ℂ (Fin n) := fun j => WithLp.toLp 2 (fun i => A.1 i j)
  have hf : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : A.1.mulVec c = 0 := by
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℂ (Fin n) => v.ofLp i) hc
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
        WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.zero_apply] at hi
      simpa [Matrix.mulVec, dotProduct, f, mul_comm] using hi
    have h0 : A.inv.mulVec (A.1.mulVec c) = 0 := by rw [hmul, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, A.inv_val, Matrix.one_mulVec] at h0
    intro j
    exact congrFun h0 j
  let u : Fin n → EuclideanSpace ℂ (Fin n) := InnerProductSpace.gramSchmidtNormed ℂ f
  have hu : Orthonormal ℂ u := InnerProductSpace.gramSchmidtNormed_orthonormal hf
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => u j i
  have hU_mul : U.conjTranspose * U = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : inner ℂ (u j) (u k) = ∑ i : Fin n, star (u j i) * u k i := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have horth : inner ℂ (u j) (u k) = if j = k then 1 else 0 :=
      (orthonormal_iff_ite.mp hu) j k
    simpa [U, Matrix.conjTranspose_apply, hinner] using horth
  have hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact hU_mul
  let R : Matrix (Fin n) (Fin n) ℂ := U.conjTranspose * A.1
  have hUR : A.1 = U * R := by
    rw [show U * R = (U * U.conjTranspose) * A.1 from (Matrix.mul_assoc U U.conjTranspose A.1).symm,
      unitary_mul_ct hU, Matrix.one_mul]
  have hR_entry : ∀ i j : Fin n, R i j = inner ℂ (u i) (f j) := by
    intro i j
    simp [R, U, f, Matrix.mul_apply, Matrix.conjTranspose_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hR_up : IsUpperPosReal n R := by
    constructor
    · intro i j hji
      rw [hR_entry i j]
      simp only [u, InnerProductSpace.gramSchmidtNormed, inner_smul_left]
      rw [InnerProductSpace.gramSchmidt_inv_triangular ℂ f hji, mul_zero]
    · intro i
      have hne : InnerProductSpace.gramSchmidt ℂ f i ≠ 0 :=
        InnerProductSpace.gramSchmidt_ne_zero i hf
      have hpos : 0 < ‖InnerProductSpace.gramSchmidt ℂ f i‖ := norm_pos_iff.mpr hne
      refine ⟨‖InnerProductSpace.gramSchmidt ℂ f i‖, hpos, ?_⟩
      rw [hR_entry i i]
      simp only [u, InnerProductSpace.gramSchmidtNormed, inner_smul_left]
      have hinner : inner ℂ (InnerProductSpace.gramSchmidt ℂ f i) (f i) =
          inner ℂ (InnerProductSpace.gramSchmidt ℂ f i) (InnerProductSpace.gramSchmidt ℂ f i) := by
        nth_rw 1 [InnerProductSpace.gramSchmidt_def'' ℂ f i]
        simp only [inner_add_right, inner_sum, inner_smul_right]
        exact add_eq_left.mpr (Finset.sum_eq_zero fun k hk => by
          rw [InnerProductSpace.gramSchmidt_orthogonal ℂ f (ne_of_gt (Finset.mem_Iio.mp hk)),
            mul_zero])
      rw [hinner, inner_self_eq_norm_sq_to_K, map_inv₀, RCLike.conj_ofReal]
      have hneC : (‖InnerProductSpace.gramSchmidt ℂ f i‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hpos.ne'
      field_simp [hneC]
      rfl
  exact ⟨U, R, hU, hR_up, hUR⟩

private lemma iwasawa_preserves_J {n : ℕ} {g U R : Matrix (Fin n) (Fin n) ℂ}
    (hg : g.transpose * antiDiag n * g = antiDiag n)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hR : IsUpperPosReal n R)
    (heq : g = U * R) :
    U.transpose * antiDiag n * U = antiDiag n ∧
    R.transpose * antiDiag n * R = antiDiag n := by
  have hRdet : IsUnit R.det := isUnit_iff_ne_zero.mpr (isUpperPosReal_det_ne_zero hR)
  have hRinv_up : IsUpperPosReal n R⁻¹ := isUpperPosReal_inv hR
  let U' : Matrix (Fin n) (Fin n) ℂ := antiDiag n * U.map star * antiDiag n
  let R' : Matrix (Fin n) (Fin n) ℂ := antiDiag n * (R⁻¹).transpose * antiDiag n
  have hU_t_star : U.transpose * U.map star = 1 := by
    have hct : U.conjTranspose.transpose = U.map star := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [← hct, ← Matrix.transpose_mul, unitary_ct_mul hU, Matrix.transpose_one]
  have hU'_mem : U' ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hmap_ct : (U.map star).conjTranspose = U.transpose := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    calc U'.conjTranspose * U'
        = (antiDiag n * U.transpose * antiDiag n) * (antiDiag n * U.map star * antiDiag n) := by
          simp only [U', Matrix.conjTranspose_mul, antiDiag_conjTranspose, hmap_ct,
            Matrix.mul_assoc]
      _ = antiDiag n * U.transpose * (antiDiag n * antiDiag n) * U.map star * antiDiag n := by
          simp only [Matrix.mul_assoc]
      _ = antiDiag n * (U.transpose * U.map star) * antiDiag n := by
          rw [antiDiag_mul_antiDiag, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU_t_star, Matrix.mul_one, antiDiag_mul_antiDiag]
  have hR'_up : IsUpperPosReal n R' := by
    constructor
    · intro i j hji
      have hrev : i.rev < j.rev := Fin.rev_lt_rev.mpr hji
      have hentry : R' i j = R⁻¹ j.rev i.rev := by
        simp only [R', Matrix.mul_assoc, antiDiag_mul_apply, mul_antiDiag_apply,
          Matrix.transpose_apply]
      rw [hentry]
      exact hRinv_up.1 j.rev i.rev hrev
    · intro i
      rcases hRinv_up.2 i.rev with ⟨r, hr, hri⟩
      refine ⟨r, hr, ?_⟩
      have hentry : R' i i = R⁻¹ i.rev i.rev := by
        simp only [R', Matrix.mul_assoc, antiDiag_mul_apply, mul_antiDiag_apply,
          Matrix.transpose_apply]
      rw [hentry, hri]
  have hmul' : g.transpose * antiDiag n * (U' * R') = antiDiag n := by
    calc g.transpose * antiDiag n * (U' * R')
        = R.transpose * U.transpose * antiDiag n *
            (antiDiag n * U.map star * antiDiag n *
              (antiDiag n * (R⁻¹).transpose * antiDiag n)) := by
          rw [heq, Matrix.transpose_mul]
      _ = R.transpose * U.transpose * (antiDiag n * antiDiag n) * U.map star *
            (antiDiag n * antiDiag n) * (R⁻¹).transpose * antiDiag n := by
          simp only [Matrix.mul_assoc]
      _ = R.transpose * (U.transpose * U.map star) * (R⁻¹).transpose * antiDiag n := by
          rw [antiDiag_mul_antiDiag, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (R⁻¹ * R).transpose * antiDiag n := by
          rw [hU_t_star, Matrix.mul_one, Matrix.transpose_mul]
      _ = antiDiag n := by
          rw [Matrix.nonsing_inv_mul R hRdet, Matrix.transpose_one, Matrix.one_mul]
  have hg_eq : g = U' * R' := by
    have hUdet : IsUnit U.det := isUnit_iff_ne_zero.mpr (by
      intro h0
      have h1 : (U.conjTranspose * U).det = 1 := by
        rw [unitary_ct_mul hU, Matrix.det_one]
      rw [Matrix.det_mul, h0, mul_zero] at h1
      exact zero_ne_one h1)
    have hgdet : IsUnit g.det := by
      rw [heq, Matrix.det_mul]
      exact hUdet.mul hRdet
    have hgtJ_inv : (antiDiag n * (g.transpose)⁻¹) * (g.transpose * antiDiag n) = 1 := by
      have hgtdet : IsUnit g.transpose.det := by rwa [Matrix.det_transpose]
      calc (antiDiag n * (g.transpose)⁻¹) * (g.transpose * antiDiag n)
          = antiDiag n * ((g.transpose)⁻¹ * g.transpose) * antiDiag n := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.nonsing_inv_mul g.transpose hgtdet, Matrix.mul_one, antiDiag_mul_antiDiag]
    have hdiff : g.transpose * antiDiag n * g = g.transpose * antiDiag n * (U' * R') :=
      hg.trans hmul'.symm
    have hcancel := congrArg ((antiDiag n * (g.transpose)⁻¹) * ·) hdiff
    simpa only [← Matrix.mul_assoc, hgtJ_inv, Matrix.one_mul] using hcancel
  have hUR_eq : U = U' ∧ R = R' := qr_unique hU hU'_mem hR hR'_up (heq.symm.trans hg_eq)
  constructor
  · calc U.transpose * antiDiag n * U
        = U.transpose * antiDiag n * (antiDiag n * U.map star * antiDiag n) := by
          nth_rw 2 [hUR_eq.1]
      _ = U.transpose * (antiDiag n * antiDiag n) * U.map star * antiDiag n := by
          simp only [Matrix.mul_assoc]
      _ = (U.transpose * U.map star) * antiDiag n := by
          rw [antiDiag_mul_antiDiag, Matrix.mul_one]
      _ = antiDiag n := by rw [hU_t_star, Matrix.one_mul]
  · calc R.transpose * antiDiag n * R
        = R.transpose * antiDiag n * (antiDiag n * (R⁻¹).transpose * antiDiag n) := by
          nth_rw 2 [hUR_eq.2]
      _ = R.transpose * (antiDiag n * antiDiag n) * (R⁻¹).transpose * antiDiag n := by
          simp only [Matrix.mul_assoc]
      _ = (R⁻¹ * R).transpose * antiDiag n := by
          rw [antiDiag_mul_antiDiag, Matrix.mul_one, Matrix.transpose_mul]
      _ = antiDiag n := by
          rw [Matrix.nonsing_inv_mul R hRdet, Matrix.transpose_one, Matrix.one_mul]

private noncomputable def conjUnit (n : ℕ) : Matrix.GeneralLinearGroup (Fin n) ℂ where
  val := conjMat n
  inv := (conjMat n).conjTranspose
  val_inv := conjMat_mul_conjTranspose n
  inv_val := conjMat_conjTranspose_mul n

private lemma mem_O_iff_conj_J {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    A ∈ ComplexOrthogonalGroup n ↔
      (conjUnit n * A * (conjUnit n)⁻¹).1.transpose * antiDiag n *
        (conjUnit n * A * (conjUnit n)⁻¹).1 = antiDiag n := by
  have hval : (conjUnit n * A * (conjUnit n)⁻¹).1 =
      conjMat n * A.1 * (conjMat n).conjTranspose := rfl
  rw [hval]
  have hcalc : (conjMat n * A.1 * (conjMat n).conjTranspose).transpose * antiDiag n *
      (conjMat n * A.1 * (conjMat n).conjTranspose) =
      (conjMat n).conjTranspose.transpose * (A.1.transpose * A.1) * (conjMat n).conjTranspose := by
    calc (conjMat n * A.1 * (conjMat n).conjTranspose).transpose * antiDiag n *
            (conjMat n * A.1 * (conjMat n).conjTranspose)
        = (conjMat n).conjTranspose.transpose * A.1.transpose *
            ((conjMat n).transpose * antiDiag n * conjMat n) * A.1 * (conjMat n).conjTranspose := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (conjMat n).conjTranspose.transpose * (A.1.transpose * A.1) *
            (conjMat n).conjTranspose := by
          rw [conjMat_transpose_mul_antiDiag_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [hcalc]
  constructor
  · intro hA
    change A.1.transpose * A.1 = 1 at hA
    rw [hA, Matrix.mul_one, conjMat_conjTranspose_transpose_mul]
  · intro hJ
    rw [← conjMat_conjTranspose_transpose_mul n] at hJ
    have h1 := congrArg (fun M => (conjMat n).transpose * M * conjMat n) hJ
    have hct : (conjMat n).transpose * (conjMat n).conjTranspose.transpose = 1 := by
      rw [← Matrix.transpose_mul, conjMat_conjTranspose_mul, Matrix.transpose_one]
    change A.1.transpose * A.1 = 1
    calc A.1.transpose * A.1
        = ((conjMat n).transpose * (conjMat n).conjTranspose.transpose) *
            (A.1.transpose * A.1) * ((conjMat n).conjTranspose * conjMat n) := by
          rw [hct, conjMat_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
      _ = (conjMat n).transpose *
            ((conjMat n).conjTranspose.transpose * (A.1.transpose * A.1) *
              (conjMat n).conjTranspose) * conjMat n := by
          simp only [Matrix.mul_assoc]
      _ = (conjMat n).transpose *
            ((conjMat n).conjTranspose.transpose * (conjMat n).conjTranspose) * conjMat n := h1
      _ = ((conjMat n).transpose * (conjMat n).conjTranspose.transpose) *
            ((conjMat n).conjTranspose * conjMat n) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hct, conjMat_conjTranspose_mul, Matrix.mul_one]

end OMA.S_mo_38011

theorem OMA.solution : type_of% @OMA.S_mo_38011.main := by
  intro n
  open OMA.S_mo_38011 in
  let P := conjUnit n
  let φ : ComplexOrthogonalGroup n →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
    { toFun := fun g => P * g.1 * P⁻¹
      map_one' := by simp
      map_mul' := fun a b => by
        change P * (a.1 * b.1) * P⁻¹ = (P * a.1 * P⁻¹) * (P * b.1 * P⁻¹)
        group }
  refine ⟨n, φ, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    have h1 : P * a.1 * P⁻¹ = P * b.1 * P⁻¹ := hab
    exact mul_left_cancel (mul_right_cancel h1)
  · have hcont_coe : Continuous (fun g : ComplexOrthogonalGroup n =>
        (g.1 : Matrix (Fin n) (Fin n) ℂ)) :=
      (Units.continuous_val.comp continuous_subtype_val)
    have hfun : (fun g : ComplexOrthogonalGroup n => (φ g : Matrix (Fin n) (Fin n) ℂ)) =
        fun g => P.1 * (g.1 : Matrix (Fin n) (Fin n) ℂ) * P.inv := rfl
    rw [hfun]
    exact (continuous_const.mul hcont_coe).mul continuous_const
  · intro g
    rcases qr_exists (φ g) with ⟨U, R, hU, hR, hUR⟩
    refine ⟨(U, R), ⟨hU, hR, hUR⟩, ?_⟩
    rintro ⟨U', R'⟩ ⟨hU', hR', hUR'⟩
    have ⟨hu, hr⟩ := qr_unique hU' hU hR' hR (hUR'.symm.trans hUR)
    exact Prod.ext hu hr
  · intro g U R hU hR hUR
    have hgJ : (φ g : Matrix (Fin n) (Fin n) ℂ).transpose * antiDiag n *
        (φ g : Matrix (Fin n) (Fin n) ℂ) = antiDiag n :=
      (mem_O_iff_conj_J g.1).mp g.2
    have ⟨hUJ, hRJ⟩ := iwasawa_preserves_J hgJ hU hR hUR
    let Ugl : Matrix.GeneralLinearGroup (Fin n) ℂ :=
      ⟨U, U.conjTranspose, unitary_mul_ct hU, unitary_ct_mul hU⟩
    have hRdet : IsUnit R.det := isUnit_iff_ne_zero.mpr (isUpperPosReal_det_ne_zero hR)
    let Rgl : Matrix.GeneralLinearGroup (Fin n) ℂ :=
      ⟨R, R⁻¹, Matrix.mul_nonsing_inv R hRdet, Matrix.nonsing_inv_mul R hRdet⟩
    have hUmem : P⁻¹ * Ugl * P ∈ ComplexOrthogonalGroup n := by
      rw [mem_O_iff_conj_J]
      have : P * (P⁻¹ * Ugl * P) * P⁻¹ = Ugl := by group
      rw [this]
      exact hUJ
    have hRmem : P⁻¹ * Rgl * P ∈ ComplexOrthogonalGroup n := by
      rw [mem_O_iff_conj_J]
      have : P * (P⁻¹ * Rgl * P) * P⁻¹ = Rgl := by group
      rw [this]
      exact hRJ
    refine ⟨⟨⟨P⁻¹ * Ugl * P, hUmem⟩, ?_⟩, ⟨⟨P⁻¹ * Rgl * P, hRmem⟩, ?_⟩⟩
    · change (P * (P⁻¹ * Ugl * P) * P⁻¹).1 = U
      have : P * (P⁻¹ * Ugl * P) * P⁻¹ = Ugl := by group
      rw [this]
    · change (P * (P⁻¹ * Rgl * P) * P⁻¹).1 = R
      have : P * (P⁻¹ * Rgl * P) * P⁻¹ = Rgl := by group
      rw [this]
