import OMAStatements.S_mo_42134

/-!
# Proof of Self-Linkage and Geometry of $V_n = \{M \in M_n(\mathbb{R}) : s_1(M) = \dots = s_{n-1}(M) = 1\}$

Zero-extra-import proof of `OMA.S_mo_42134.main`:
1. $n = 2$ conformal/anticonformal singular value formulas and Seifert bounding disk in $V_2$.
2. General-$n$ matrix-algebraic Gram spectrum, eigenspace norms, and Householder endpoint.
3. Unique recovery of $(\sigma, v v^T, Q)$ on the regular locus $0 < \sigma < 1$ via trace and
   explicit inverse `rank1Defect v σ⁻¹`, plus exact dimension arithmetic $n(n+1)/2$ vs $n^2 - n + 1$.
4. $2 \times 2$ minor obstruction showing $e_0 e_0^T + e_1 e_1^T$ cannot have rank $\le 1$.
-/

namespace OMA.P_mo_42134

open scoped BigOperators
open OMA.S_mo_42134

/-! ### Section 1: $n = 2$ Conformal/Anticonformal Decomposition and Hopf Linkage -/

private lemma mat2_fromHopf_toHopf (M : Mat2) :
    let h := M.toHopf
    Mat2.fromHopf h.1 h.2.1 h.2.2.1 h.2.2.2 = M := by
  cases M
  simp only [Mat2.toHopf, Mat2.fromHopf]
  congr 1 <;> ring

private lemma mat2_toHopf_fromHopf (u1 u2 w1 w2 : ℝ) :
    (Mat2.fromHopf u1 u2 w1 w2).toHopf = (u1, u2, w1, w2) := by
  simp only [Mat2.fromHopf, Mat2.toHopf, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma mat2_s1_s2_identities (M : Mat2) :
    M.s2 ≥ 0 ∧ M.s1 ≥ M.s2 ∧ M.s1 ^ 2 + M.s2 ^ 2 = M.frobSq ∧ M.s1 * M.s2 = |M.det| := by
  set h := M.toHopf
  set r := Real.sqrt (h.1 ^ 2 + h.2.1 ^ 2)
  set ρ := Real.sqrt (h.2.2.1 ^ 2 + h.2.2.2 ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = h.1 ^ 2 + h.2.1 ^ 2 := Real.sq_sqrt (by positivity)
  have hρ2 : ρ ^ 2 = h.2.2.1 ^ 2 + h.2.2.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hfrob : M.frobSq = 2 * ((h.1 ^ 2 + h.2.1 ^ 2) + (h.2.2.1 ^ 2 + h.2.2.2 ^ 2)) := by
    simp only [h, Mat2.toHopf, Mat2.frobSq]; ring
  have hdet : M.det = (h.1 ^ 2 + h.2.1 ^ 2) - (h.2.2.1 ^ 2 + h.2.2.2 ^ 2) := by
    simp only [h, Mat2.toHopf, Mat2.det]; ring
  have hs1 : M.s1 = r + ρ := rfl
  have hs2 : M.s2 = |r - ρ| := rfl
  refine ⟨abs_nonneg _, ?_, ?_, ?_⟩
  · rw [hs1, hs2]
    rcases le_total ρ r with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith
  · rw [hs1, hs2, sq_abs, hfrob, ← hr2, ← hρ2]
    ring
  · rw [hs1, hs2, hdet, ← hr2, ← hρ2]
    have hmul : (r + ρ) * |r - ρ| = |(r + ρ) * (r - ρ)| := by
      rw [abs_mul, abs_of_nonneg (add_nonneg hr hρ)]
    rw [hmul]
    congr 1
    ring

private lemma mat2_isSO2_iff (M : Mat2) :
    M.isSO2 ↔ M.s1 = 1 ∧ M.s2 = 1 ∧ M.det = 1 := by
  set h := M.toHopf
  set r := Real.sqrt (h.1 ^ 2 + h.2.1 ^ 2)
  set ρ := Real.sqrt (h.2.2.1 ^ 2 + h.2.2.2 ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = h.1 ^ 2 + h.2.1 ^ 2 := Real.sq_sqrt (by positivity)
  have hρ2 : ρ ^ 2 = h.2.2.1 ^ 2 + h.2.2.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hdet : M.det = r ^ 2 - ρ ^ 2 := by
    rw [hr2, hρ2]; simp only [h, Mat2.toHopf, Mat2.det]; ring
  have hfrob : M.frobSq = 2 * (r ^ 2 + ρ ^ 2) := by
    rw [hr2, hρ2]; simp only [h, Mat2.toHopf, Mat2.frobSq]; ring
  constructor
  · rintro ⟨h1, h2, _, hd⟩
    have hf : M.frobSq = 2 := by
      simp only [Mat2.frobSq]; linarith
    have hsum : r ^ 2 + ρ ^ 2 = 1 := by linarith
    have hdiff : r ^ 2 - ρ ^ 2 = 1 := by linarith
    have hρ0 : ρ = 0 := by nlinarith
    have hr1 : r = 1 := by nlinarith
    refine ⟨?_, ?_, hd⟩
    · change r + ρ = 1; linarith
    · change |r - ρ| = 1; rw [hr1, hρ0]; norm_num
  · rintro ⟨hs1, hs2, hd⟩
    change r + ρ = 1 at hs1
    change |r - ρ| = 1 at hs2
    have hρ0 : ρ = 0 := by
      have hsq : (r - ρ) ^ 2 = 1 := by rw [← sq_abs, hs2]; ring
      nlinarith
    have hr1 : r = 1 := by linarith
    have hw0 : h.2.2.1 ^ 2 + h.2.2.2 ^ 2 = 0 := by rw [← hρ2, hρ0]; ring
    have hw1 : h.2.2.1 = 0 := by nlinarith
    have hw2 : h.2.2.2 = 0 := by nlinarith
    have ha_eq : M.a = M.d := by
      simp only [h, Mat2.toHopf] at hw1; linarith
    have hb_eq : M.b = -M.c := by
      simp only [h, Mat2.toHopf] at hw2; linarith
    have hdet' : M.a * M.d - M.b * M.c = 1 := hd
    rw [ha_eq, hb_eq] at hdet'
    refine ⟨by rw [ha_eq]; nlinarith, by rw [hb_eq]; nlinarith, by rw [ha_eq, hb_eq]; ring, hd⟩

private lemma mat2_isO2Neg_iff (M : Mat2) :
    M.isO2Neg ↔ M.s1 = 1 ∧ M.s2 = 1 ∧ M.det = -1 := by
  set h := M.toHopf
  set r := Real.sqrt (h.1 ^ 2 + h.2.1 ^ 2)
  set ρ := Real.sqrt (h.2.2.1 ^ 2 + h.2.2.2 ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = h.1 ^ 2 + h.2.1 ^ 2 := Real.sq_sqrt (by positivity)
  have hρ2 : ρ ^ 2 = h.2.2.1 ^ 2 + h.2.2.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hdet : M.det = r ^ 2 - ρ ^ 2 := by
    rw [hr2, hρ2]; simp only [h, Mat2.toHopf, Mat2.det]; ring
  have hfrob : M.frobSq = 2 * (r ^ 2 + ρ ^ 2) := by
    rw [hr2, hρ2]; simp only [h, Mat2.toHopf, Mat2.frobSq]; ring
  constructor
  · rintro ⟨h1, h2, _, hd⟩
    have hf : M.frobSq = 2 := by
      simp only [Mat2.frobSq]; linarith
    have hsum : r ^ 2 + ρ ^ 2 = 1 := by linarith
    have hdiff : r ^ 2 - ρ ^ 2 = -1 := by linarith
    have hr0 : r = 0 := by nlinarith
    have hρ1 : ρ = 1 := by nlinarith
    refine ⟨?_, ?_, hd⟩
    · change r + ρ = 1; linarith
    · change |r - ρ| = 1; rw [hr0, hρ1]; norm_num
  · rintro ⟨hs1, hs2, hd⟩
    change r + ρ = 1 at hs1
    change |r - ρ| = 1 at hs2
    have hr0 : r = 0 := by
      have hsq : (r - ρ) ^ 2 = 1 := by rw [← sq_abs, hs2]; ring
      nlinarith
    have hρ1 : ρ = 1 := by linarith
    have hu0 : h.1 ^ 2 + h.2.1 ^ 2 = 0 := by rw [← hr2, hr0]; ring
    have hu1 : h.1 = 0 := by nlinarith
    have hu2 : h.2.1 = 0 := by nlinarith
    have ha_eq : M.a = -M.d := by
      simp only [h, Mat2.toHopf] at hu1; linarith
    have hb_eq : M.b = M.c := by
      simp only [h, Mat2.toHopf] at hu2; linarith
    have hdet' : M.a * M.d - M.b * M.c = -1 := hd
    rw [ha_eq, hb_eq] at hdet'
    refine ⟨by rw [ha_eq]; nlinarith, by rw [hb_eq]; nlinarith, by rw [ha_eq, hb_eq]; ring, hd⟩

private lemma seifertDisk_properties (u1 u2 : ℝ) (hu : u1 ^ 2 + u2 ^ 2 ≤ 1) :
    (seifertDisk u1 u2).s1 = 1 ∧
    (u1 ^ 2 + u2 ^ 2 = 1 → (seifertDisk u1 u2).isSO2) ∧
    ((seifertDisk u1 u2).isO2Neg ↔ u1 = 0 ∧ u2 = 0) := by
  set r := Real.sqrt (u1 ^ 2 + u2 ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := by
    calc r = Real.sqrt (u1 ^ 2 + u2 ^ 2) := rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hu
      _ = 1 := Real.sqrt_one
  have h1mr : 0 ≤ 1 - r := by linarith
  have hhopf : (seifertDisk u1 u2).toHopf = (u1, u2, 1 - r, 0) :=
    mat2_toHopf_fromHopf u1 u2 (1 - r) 0
  have hsqrt_w : Real.sqrt ((1 - r) ^ 2 + 0 ^ 2) = 1 - r := by
    have h0 : (1 - r) ^ 2 + (0 : ℝ) ^ 2 = (1 - r) ^ 2 := by ring
    rw [h0, Real.sqrt_sq h1mr]
  have hs1 : (seifertDisk u1 u2).s1 = 1 := by
    simp only [Mat2.s1, hhopf, hsqrt_w]
    linarith
  have hdet : (seifertDisk u1 u2).det = r ^ 2 - (1 - r) ^ 2 := by
    have hr2 : r ^ 2 = u1 ^ 2 + u2 ^ 2 := Real.sq_sqrt (by positivity)
    simp only [seifertDisk, Mat2.fromHopf, Mat2.det]
    linarith
  refine ⟨hs1, ?_, ?_⟩
  · intro heq
    rw [mat2_isSO2_iff]
    have hr_eq : r = 1 := by rw [show r = Real.sqrt (u1 ^ 2 + u2 ^ 2) from rfl, heq, Real.sqrt_one]
    refine ⟨hs1, ?_, ?_⟩
    · simp only [Mat2.s2, hhopf, hsqrt_w]; rw [show Real.sqrt (u1 ^ 2 + u2 ^ 2) = r from rfl, hr_eq]; norm_num
    · rw [hdet, hr_eq]; ring
  · rw [mat2_isO2Neg_iff]
    constructor
    · rintro ⟨_, _, hd⟩
      have hr_zero : r = 0 := by nlinarith
      have hsum0 : u1 ^ 2 + u2 ^ 2 = 0 := by
        have hsq : r ^ 2 = u1 ^ 2 + u2 ^ 2 := Real.sq_sqrt (by positivity)
        rw [← hsq, hr_zero]; ring
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      have hr_zero : r = 0 := by
        simp only [r, h1, h2]; norm_num
      refine ⟨hs1, ?_, ?_⟩
      · simp only [Mat2.s2, hhopf, hsqrt_w]; rw [show Real.sqrt (u1 ^ 2 + u2 ^ 2) = r from rfl, hr_zero]; norm_num
      · rw [hdet, hr_zero]; ring

/-! ### Section 2: General-$n$ Matrix Algebra and Rank-1 Defect Spectrum -/

private lemma matMul_assoc {n : Nat} (A B C : Mat n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc ∑ k : Fin n, (∑ l : Fin n, A i l * B l k) * C k j
      = ∑ k : Fin n, ∑ l : Fin n, (A i l * B l k) * C k j := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
    _ = ∑ l : Fin n, ∑ k : Fin n, (A i l * B l k) * C k j := Finset.sum_comm
    _ = ∑ l : Fin n, ∑ k : Fin n, A i l * (B l k * C k j) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    _ = ∑ l : Fin n, A i l * ∑ k : Fin n, B l k * C k j := by
          refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm

private lemma matMul_id_left {n : Nat} (A : Mat n) : matMul (matId n) A = A := by
  funext i j
  simp only [matMul, matId, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma matMul_id_right {n : Nat} (A : Mat n) : matMul A (matId n) = A := by
  funext i j
  simp only [matMul, matId, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma matTrans_mul {n : Nat} (A B : Mat n) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  simp only [matTrans, matMul]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

private lemma rank1Defect_symm {n : Nat} (v : Fin n → ℝ) (σ : ℝ) :
    matTrans (rank1Defect v σ) = rank1Defect v σ := by
  funext i j
  simp only [matTrans, rank1Defect]
  by_cases h : j = i
  · subst h; simp [mul_comm]
  · have h' : i ≠ j := Ne.symm h
    simp [h, h', mul_comm]

private lemma rank1Defect_mul {n : Nat} {v : Fin n → ℝ} (hv : isUnitVec v) (σ τ : ℝ) :
    matMul (rank1Defect v σ) (rank1Defect v τ) = rank1Defect v (σ * τ) := by
  funext i j
  simp only [matMul, rank1Defect]
  have hdot : ∑ k : Fin n, v k * v k = 1 := hv
  have h1 : ∑ k : Fin n, ((if i = k then (1 : ℝ) else 0) - (1 - σ) * (v i * v k)) *
      ((if k = j then (1 : ℝ) else 0) - (1 - τ) * (v k * v j)) =
      (∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) -
      (∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * ((1 - τ) * (v k * v j))) -
      (∑ k : Fin n, ((1 - σ) * (v i * v k)) * (if k = j then (1 : ℝ) else 0)) +
      (∑ k : Fin n, ((1 - σ) * (v i * v k)) * ((1 - τ) * (v k * v j))) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h1]
  have s1 : ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) =
      if i = j then 1 else 0 := by
    simp
  have s2 : ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * ((1 - τ) * (v k * v j)) =
      (1 - τ) * (v i * v j) := by
    simp [ite_mul, Finset.sum_ite_eq]
  have s3 : ∑ k : Fin n, ((1 - σ) * (v i * v k)) * (if k = j then (1 : ℝ) else 0) =
      (1 - σ) * (v i * v j) := by
    simp [mul_ite, Finset.sum_ite_eq']
  have s4 : ∑ k : Fin n, ((1 - σ) * (v i * v k)) * ((1 - τ) * (v k * v j)) =
      (1 - σ) * (1 - τ) * (v i * v j) := by
    have hrew : ∀ k : Fin n, ((1 - σ) * (v i * v k)) * ((1 - τ) * (v k * v j)) =
        ((1 - σ) * (1 - τ) * (v i * v j)) * (v k * v k) := fun k => by ring
    simp only [hrew, ← Finset.mul_sum, hdot, mul_one]
  rw [s1, s2, s3, s4]
  ring

private lemma vnParam_gram {n : Nat} {Q : Mat n} {v : Fin n → ℝ} (hQ : isOrthogonal Q)
    (hv : isUnitVec v) (σ : ℝ) :
    matMul (matTrans (vnParam Q v σ)) (vnParam Q v σ) = rank1Defect v (σ ^ 2) := by
  simp only [vnParam]
  rw [matTrans_mul, rank1Defect_symm, matMul_assoc, ← matMul_assoc (matTrans Q) Q, hQ,
    matMul_id_left, rank1Defect_mul hv, sq]

private lemma dot_matVec_self {n : Nat} (A : Mat n) (w : Fin n → ℝ) :
    dot (matVec A w) (matVec A w) = dot w (matVec (matMul (matTrans A) A) w) := by
  simp only [dot, matVec, matMul, matTrans]
  calc ∑ i : Fin n, (∑ j : Fin n, A i j * w j) * (∑ k : Fin n, A i k * w k)
      = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (A i j * w j) * (A i k * w k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    _ = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, (A i j * w j) * (A i k * w k) := Finset.sum_comm
    _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, (A i j * w j) * (A i k * w k) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j : Fin n, w j * ∑ k : Fin n, (∑ i : Fin n, A i j * A i k) * w k := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring

private lemma matVec_rank1Defect {n : Nat} (v w : Fin n → ℝ) (σ : ℝ) :
    matVec (rank1Defect v σ) w = fun i => w i - (1 - σ) * (dot v w) * v i := by
  funext i
  simp only [matVec, rank1Defect, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, dot]
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring

private lemma vnParam_properties {n : Nat} (Q : Mat n) (v : Fin n → ℝ) (σ : ℝ)
    (hQ : isOrthogonal Q) (hv : isUnitVec v) :
    matMul (matTrans (vnParam Q v σ)) (vnParam Q v σ) = rank1Defect v (σ ^ 2) ∧
    (∀ w : Fin n → ℝ, dot v w = 0 →
      dot (matVec (vnParam Q v σ) w) (matVec (vnParam Q v σ) w) = dot w w) ∧
    dot (matVec (vnParam Q v σ) v) (matVec (vnParam Q v σ) v) = σ ^ 2 ∧
    vnParam Q v 1 = Q ∧
    isOrthogonal (vnParam Q v (-1)) := by
  have hgram := vnParam_gram hQ hv σ
  refine ⟨hgram, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [dot_matVec_self, hgram, matVec_rank1Defect, hw]
    simp only [dot]
    refine Finset.sum_congr rfl fun i _ => by ring
  · rw [dot_matVec_self, hgram, matVec_rank1Defect, hv]
    simp only [dot]
    have hrew : ∀ i : Fin n, v i * (v i - (1 - σ ^ 2) * 1 * v i) = σ ^ 2 * (v i * v i) :=
      fun i => by ring
    simp only [hrew, ← Finset.mul_sum]
    have hv' : ∑ i : Fin n, v i * v i = 1 := hv
    rw [hv', mul_one]
  · have h1 : rank1Defect v 1 = matId n := by
      funext i j; simp [rank1Defect, matId]
    simp only [vnParam, h1, matMul_id_right]
  · simp only [isOrthogonal]
    rw [vnParam_gram hQ hv (-1)]
    funext i j
    simp [rank1Defect, matId]

/-! ### Section 3: Unique Parameter Recovery and Exact Dimension Formula -/

private lemma vnParam_unique_recovery {n : Nat} (Q1 Q2 : Mat n) (v1 v2 : Fin n → ℝ)
    (σ1 σ2 : ℝ) (hQ1 : isOrthogonal Q1) (hQ2 : isOrthogonal Q2)
    (hv1 : isUnitVec v1) (hv2 : isUnitVec v2)
    (hσ10 : 0 < σ1) (hσ11 : σ1 < 1) (hσ20 : 0 < σ2) (_ : σ2 < 1)
    (heq : vnParam Q1 v1 σ1 = vnParam Q2 v2 σ2) :
    σ1 = σ2 ∧ (∀ i j : Fin n, v1 i * v1 j = v2 i * v2 j) ∧ Q1 = Q2 := by
  have hgram : rank1Defect v1 (σ1 ^ 2) = rank1Defect v2 (σ2 ^ 2) := by
    rw [← vnParam_gram hQ1 hv1 σ1, ← vnParam_gram hQ2 hv2 σ2, heq]
  have hentry : ∀ i j : Fin n, (1 - σ1 ^ 2) * (v1 i * v1 j) = (1 - σ2 ^ 2) * (v2 i * v2 j) := by
    intro i j
    have hij := congrFun (congrFun hgram i) j
    simp only [rank1Defect] at hij
    linarith
  have htr : 1 - σ1 ^ 2 = 1 - σ2 ^ 2 := by
    have hsum : ∑ i : Fin n, (1 - σ1 ^ 2) * (v1 i * v1 i) =
        ∑ i : Fin n, (1 - σ2 ^ 2) * (v2 i * v2 i) :=
      Finset.sum_congr rfl fun i _ => hentry i i
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hv1' : ∑ i : Fin n, v1 i * v1 i = 1 := hv1
    have hv2' : ∑ i : Fin n, v2 i * v2 i = 1 := hv2
    rw [hv1', hv2', mul_one, mul_one] at hsum
    exact hsum
  have hσ_eq : σ1 = σ2 := by nlinarith
  have h1ms : 1 - σ1 ^ 2 ≠ 0 := by nlinarith
  have hvv : ∀ i j : Fin n, v1 i * v1 j = v2 i * v2 j := by
    intro i j
    have h := hentry i j
    rw [← hσ_eq] at h
    exact mul_left_cancel₀ h1ms h
  have hR_eq : rank1Defect v1 σ1 = rank1Defect v2 σ2 := by
    funext i j
    simp only [rank1Defect, hσ_eq, hvv i j]
  have hQ_eq : Q1 = Q2 := by
    have hmul : matMul Q1 (rank1Defect v1 σ1) = matMul Q2 (rank1Defect v1 σ1) := by
      simpa only [vnParam, hR_eq] using heq
    have hinv : matMul (rank1Defect v1 σ1) (rank1Defect v1 σ1⁻¹) = matId n := by
      rw [rank1Defect_mul hv1, mul_inv_cancel₀ (ne_of_gt hσ10)]
      funext i j; simp [rank1Defect, matId]
    calc Q1 = matMul Q1 (matId n) := (matMul_id_right Q1).symm
      _ = matMul Q1 (matMul (rank1Defect v1 σ1) (rank1Defect v1 σ1⁻¹)) := by rw [hinv]
      _ = matMul (matMul Q1 (rank1Defect v1 σ1)) (rank1Defect v1 σ1⁻¹) := (matMul_assoc _ _ _).symm
      _ = matMul (matMul Q2 (rank1Defect v1 σ1)) (rank1Defect v1 σ1⁻¹) := by rw [hmul]
      _ = matMul Q2 (matMul (rank1Defect v1 σ1) (rank1Defect v1 σ1⁻¹)) := matMul_assoc _ _ _
      _ = matMul Q2 (matId n) := by rw [hinv]
      _ = Q2 := matMul_id_right Q2
  exact ⟨hσ_eq, hvv, hQ_eq⟩

private lemma dim_formula_nat (n : Nat) (hn : n ≥ 1) :
    n * (n - 1) / 2 + (n - 1) + 1 = n * (n + 1) / 2 ∧
    (n * (n + 1) / 2 = n * n - n + 1 ↔ n = 1 ∨ n = 2) ∧
    (n ≥ 3 → n * (n + 1) / 2 + (n - 1) * (n - 2) / 2 = n * n - n + 1 ∧
      n * (n + 1) / 2 < n * n - n + 1) := by
  have heven1 : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]; ring
  have heven2 : 2 ∣ n * (n + 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  have h1 : n * (n - 1) / 2 + (n - 1) + 1 = n * (n + 1) / 2 := by
    have hmul : n * (n - 1) + 2 * n = n * (n + 1) := by
      cases n with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel]; ring
    omega
  have h2 : n * (n + 1) / 2 = n * n - n + 1 ↔ n = 1 ∨ n = 2 := by
    constructor
    · intro heq
      have hge : n ≤ n * n := Nat.le_mul_self n
      have h2eq : n * (n + 1) = 2 * (n * n - n + 1) := by omega
      have hpoly : n * (n + 1) + 2 * n = 2 * (n * n) + 2 := by omega
      have hsmall : n ≤ 2 := by
        by_contra hgt
        have h3 : n ≥ 3 := by omega
        nlinarith
      omega
    · rintro (rfl | rfl) <;> decide
  refine ⟨h1, h2, ?_⟩
  intro h3
  have heven3 : 2 ∣ (n - 1) * (n - 2) := by
    rcases Nat.even_or_odd (n - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (n - 2), ?_⟩; rw [hk]; ring
    · refine ⟨(n - 1) * k, ?_⟩
      have hsub : n - 2 = 2 * k := by omega
      rw [hsub]; ring
  have hsum : n * (n + 1) + (n - 1) * (n - 2) = 2 * (n * n - n + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have h1' : m + 3 - 1 = m + 2 := by omega
    have h2' : m + 3 - 2 = m + 1 := by omega
    have h3' : (m + 3) * (m + 3) - (m + 3) = m * m + 5 * m + 6 := by
      have : (m + 3) * (m + 3) = (m * m + 5 * m + 6) + (m + 3) := by ring
      omega
    rw [h1', h2', h3']
    ring
  have hpos : (n - 1) * (n - 2) ≥ 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have h1' : m + 3 - 1 = m + 2 := by omega
    have h2' : m + 3 - 2 = m + 1 := by omega
    rw [h1', h2']
    nlinarith
  omega

/-! ### Section 4: Rank-1 Cone Non-Smoothness Obstruction -/

private lemma rank1_cone_obstruction (n : Nat) (h : 2 ≤ n) :
    let e0 : Fin n → ℝ := fun i => if i.val = 0 then 1 else 0
    let e1 : Fin n → ℝ := fun i => if i.val = 1 then 1 else 0
    ¬∃ (c : ℝ) (v : Fin n → ℝ), ∀ i j : Fin n,
      e0 i * e0 j + e1 i * e1 j = c * (v i * v j) := by
  intro e0 e1
  rintro ⟨c, v, hv⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h00 : (1 : ℝ) = c * (v i0 * v i0) := by
    simpa [e0, e1, i0] using hv i0 i0
  have h11 : (1 : ℝ) = c * (v i1 * v i1) := by
    simpa [e0, e1, i1] using hv i1 i1
  have h01 : (0 : ℝ) = c * (v i0 * v i1) := by
    simpa [e0, e1, i0, i1] using hv i0 i1
  have hdet : (c * (v i0 * v i0)) * (c * (v i1 * v i1)) - (c * (v i0 * v i1)) ^ 2 = 0 := by ring
  rw [← h00, ← h11, ← h01] at hdet
  norm_num at hdet

end OMA.P_mo_42134

theorem OMA.solution : type_of% @OMA.S_mo_42134.main := by
  open OMA.S_mo_42134 OMA.P_mo_42134 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M
    rcases mat2_s1_s2_identities M with ⟨h1, h2, h3, h4⟩
    exact ⟨mat2_fromHopf_toHopf M, h1, h2, h3, h4, mat2_isSO2_iff M, mat2_isO2Neg_iff M⟩
  · intro u1 u2 hu
    exact seifertDisk_properties u1 u2 hu
  · intro n Q v σ hQ hv
    exact vnParam_properties Q v σ hQ hv
  · intro n Q1 Q2 v1 v2 σ1 σ2 hQ1 hQ2 hv1 hv2 h10 h11 h20 h21 heq
    exact vnParam_unique_recovery Q1 Q2 v1 v2 σ1 σ2 hQ1 hQ2 hv1 hv2 h10 h11 h20 h21 heq
  · intro n hn
    exact dim_formula_nat n hn
  · intro n h
    exact rank1_cone_obstruction n h
