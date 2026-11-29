import OMAStatements.S_mo_469781

/-!
Proof of MathOverflow 469781 (minor inequality for orthonormal vectors `x, y, z ∈ ℝ^n`
and positive symmetric matrix `A`):

1. For any skew-symmetric `M : Fin n → Fin n → ℝ` and unit vector `z`, the exterior-interior
   Lagrange identity gives
     `∑_{i<j<k} (M j k * z i - M i k * z j + M i j * z k)^2 + ∑_k (∑_i M i k * z i)^2
       = (∑_i z i^2) * ∑_{i<j} M i j^2`.
2. Applying this to `M_full i j = x i * y j - x j * y i` (where `∑_i M_full i k * z i = 0`
   since `x ⊥ z` and `y ⊥ z`) yields equality `∑_{i<j<k} det3^2 = ∑_{i<j} det2^2`.
3. Applying it to the truncated skew-symmetric tensor `M_lt i j = 1_{A i j < t} (x i * y j - x j * y i)`
   and dropping the nonnegative interior contraction term gives
     `∑_{i<j<k, max(A i j, A i k, A j k) < t} det3^2 ≤ ∑_{i<j, A i j < t} det2^2`.
4. Subtracting (3) from (2) gives the upper-level-set inequality for every threshold `t : ℝ`.
5. Decomposing positive values of `A` as a nonnegative linear combination of upper-level-set
   indicators (layer-cake sum over the sorted distinct entries of `A`) yields the result.
-/

namespace MO469781Proof

open Matrix Finset

private lemma det3_expand {n : ℕ} (x y z : Fin n → ℝ) (i j k : Fin n) :
    Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k] =
      (x j * y k - x k * y j) * z i - (x i * y k - x k * y i) * z j +
        (x i * y j - x j * y i) * z k := by
  simp [Matrix.det_fin_three]
  ring

private lemma skew_lagrange_all {n : ℕ} (M : Fin n → Fin n → ℝ)
    (hskew : ∀ i j, M j i = -M i j) (z : Fin n → ℝ) :
    (∑ i, ∑ j, ∑ k, (M j k * z i - M i k * z j + M i j * z k) ^ 2) +
      6 * ∑ k, (∑ i, M i k * z i) ^ 2 =
      3 * (∑ i, z i ^ 2) * (∑ j, ∑ k, M j k ^ 2) := by
  have hexp : ∀ i j k : Fin n,
      (M j k * z i - M i k * z j + M i j * z k) ^ 2 =
        (M j k ^ 2 * z i ^ 2 + M i k ^ 2 * z j ^ 2 + M i j ^ 2 * z k ^ 2) -
        2 * (M j k * z i * (M i k * z j)) +
        2 * (M j k * z i * (M i j * z k)) -
        2 * (M i k * z j * (M i j * z k)) := fun i j k => by ring
  simp_rw [hexp]
  have hS1 : ∑ i, ∑ j, ∑ k, M j k ^ 2 * z i ^ 2 = (∑ i, z i ^ 2) * (∑ j, ∑ k, M j k ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hS2 : ∑ i, ∑ j, ∑ k, M i k ^ 2 * z j ^ 2 = (∑ i, z i ^ 2) * (∑ j, ∑ k, M j k ^ 2) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hS3 : ∑ i, ∑ j, ∑ k, M i j ^ 2 * z k ^ 2 = (∑ i, z i ^ 2) * (∑ j, ∑ k, M j k ^ 2) := by
    calc ∑ i, ∑ j, ∑ k, M i j ^ 2 * z k ^ 2
        = ∑ i, ∑ k, ∑ j, M i j ^ 2 * z k ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, M i j ^ 2 * z k ^ 2 := Finset.sum_comm
      _ = (∑ k, z k ^ 2) * (∑ i, ∑ j, M i j ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  have hC1 : ∑ i, ∑ j, ∑ k, M j k * z i * (M i k * z j) = ∑ k, (∑ i, M i k * z i) ^ 2 := by
    calc ∑ i, ∑ j, ∑ k, M j k * z i * (M i k * z j)
        = ∑ i, ∑ k, ∑ j, M j k * z i * (M i k * z j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, M j k * z i * (M i k * z j) := Finset.sum_comm
      _ = ∑ k, (∑ i, M i k * z i) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  have hC2 : ∑ i, ∑ j, ∑ k, M j k * z i * (M i j * z k) = -∑ j, (∑ i, M i j * z i) ^ 2 := by
    calc ∑ i, ∑ j, ∑ k, M j k * z i * (M i j * z k)
        = ∑ j, ∑ i, ∑ k, M j k * z i * (M i j * z k) := Finset.sum_comm
      _ = ∑ j, -((∑ i, M i j * z i) ^ 2) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sq, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hskew k j]
          ring
      _ = -∑ j, (∑ i, M i j * z i) ^ 2 := by rw [Finset.sum_neg_distrib]
  have hC3 : ∑ i, ∑ j, ∑ k, M i k * z j * (M i j * z k) = ∑ i, (∑ k, M k i * z k) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hskew k i, hskew j i]
    ring
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hS1, hS2, hS3]
  simp only [← Finset.mul_sum]
  rw [hC1, hC2, hC3]
  ring

private lemma sum_lt2_eq_half {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, f j i = f i j) (hdiag : ∀ i, f i i = 0) :
    2 * (∑ i, ∑ j, if i < j then f i j else 0) = ∑ i, ∑ j, f i j := by
  have hsplit : ∀ i j : Fin n, f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp [hdiag i]
    · simp [h, not_lt.mpr h.le]
  have hswap : (∑ i, ∑ j, if j < i then f i j else 0) = ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]
  have hsum : (∑ i, ∑ j, f i j) = 2 * (∑ i, ∑ j, if i < j then f i j else 0) := by
    calc ∑ i, ∑ j, f i j
        = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
      _ = (∑ i, ∑ j, if i < j then f i j else 0) + (∑ i, ∑ j, if j < i then f i j else 0) := by
          simp only [Finset.sum_add_distrib]
      _ = 2 * (∑ i, ∑ j, if i < j then f i j else 0) := by rw [hswap]; ring
  exact hsum.symm

private lemma sum_lt3_eq_sixth {n : ℕ} (g : Fin n → Fin n → Fin n → ℝ)
    (h12 : ∀ i j k, g j i k = g i j k) (h23 : ∀ i j k, g i k j = g i j k)
    (hd12 : ∀ i k, g i i k = 0) :
    6 * (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then g i j k else 0) = ∑ i, ∑ j, ∑ k, g i j k := by
  have hd13 : ∀ i j, g i j i = 0 := fun i j => by rw [← h23, hd12]
  have hd23 : ∀ i j, g i j j = 0 := fun i j => by rw [← h12, hd13]
  have hsplit : ∀ i j k : Fin n,
      g i j k =
        (if i < j ∧ j < k then g i j k else 0) +
        (if i < k ∧ k < j then g i j k else 0) +
        (if j < i ∧ i < k then g i j k else 0) +
        (if j < k ∧ k < i then g i j k else 0) +
        (if k < i ∧ i < j then g i j k else 0) +
        (if k < j ∧ j < i then g i j k else 0) := by
    intro i j k
    rcases lt_trichotomy i j with hij | rfl | hij
    · rcases lt_trichotomy j k with hjk | rfl | hjk
      · have hik : i < k := lt_trans hij hjk
        simp [hij, hjk, not_lt.mpr hij.le, not_lt.mpr hjk.le, not_lt.mpr hik.le]
      · simp [hd23 i j]
      · rcases lt_trichotomy i k with hik | rfl | hik
        · simp [hij, hjk, hik, not_lt.mpr hij.le, not_lt.mpr hjk.le, not_lt.mpr hik.le]
        · simp [hd13 i j]
        · simp [hij, hjk, hik, not_lt.mpr hij.le, not_lt.mpr hjk.le, not_lt.mpr hik.le]
    · simp [hd12 i k]
    · rcases lt_trichotomy i k with hik | rfl | hik
      · have hjk : j < k := lt_trans hij hik
        simp [hij, hik, hjk, not_lt.mpr hij.le, not_lt.mpr hik.le, not_lt.mpr hjk.le]
      · simp [hd13 i j]
      · rcases lt_trichotomy j k with hjk | rfl | hjk
        · simp [hij, hik, hjk, not_lt.mpr hij.le, not_lt.mpr hik.le, not_lt.mpr hjk.le]
        · simp [hd23 i j]
        · simp [hij, hik, hjk, not_lt.mpr hij.le, not_lt.mpr hik.le, not_lt.mpr hjk.le]
  let S := ∑ i, ∑ j, ∑ k, if i < j ∧ j < k then g i j k else 0
  have hT2 : (∑ i, ∑ j, ∑ k, if i < k ∧ k < j then g i j k else 0) = S := by
    calc ∑ i, ∑ j, ∑ k, (if i < k ∧ k < j then g i j k else 0)
        = ∑ i, ∑ k, ∑ j, (if i < k ∧ k < j then g i j k else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = S := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by rw [h23]
  have hT3 : (∑ i, ∑ j, ∑ k, if j < i ∧ i < k then g i j k else 0) = S := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by rw [h12]
  have hT4 : (∑ i, ∑ j, ∑ k, if j < k ∧ k < i then g i j k else 0) = S := by
    calc ∑ i, ∑ j, ∑ k, (if j < k ∧ k < i then g i j k else 0)
        = ∑ j, ∑ i, ∑ k, (if j < k ∧ k < i then g i j k else 0) := Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ i, (if j < k ∧ k < i then g i j k else 0) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = S := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by rw [h12, h23]
  have hT5 : (∑ i, ∑ j, ∑ k, if k < i ∧ i < j then g i j k else 0) = S := by
    calc ∑ i, ∑ j, ∑ k, (if k < i ∧ i < j then g i j k else 0)
        = ∑ i, ∑ k, ∑ j, (if k < i ∧ i < j then g i j k else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, (if k < i ∧ i < j then g i j k else 0) := Finset.sum_comm
      _ = S := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by rw [h23, h12]
  have hT6 : (∑ i, ∑ j, ∑ k, if k < j ∧ j < i then g i j k else 0) = S := by
    calc ∑ i, ∑ j, ∑ k, (if k < j ∧ j < i then g i j k else 0)
        = ∑ i, ∑ k, ∑ j, (if k < j ∧ j < i then g i j k else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, (if k < j ∧ j < i then g i j k else 0) := Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, (if k < j ∧ j < i then g i j k else 0) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = S := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by rw [h23, h12, h23]
  have hsum : (∑ i, ∑ j, ∑ k, g i j k) = 6 * S := by
    calc ∑ i, ∑ j, ∑ k, g i j k
        = ∑ i, ∑ j, ∑ k,
            ((if i < j ∧ j < k then g i j k else 0) +
             (if i < k ∧ k < j then g i j k else 0) +
             (if j < i ∧ i < k then g i j k else 0) +
             (if j < k ∧ k < i then g i j k else 0) +
             (if k < i ∧ i < j then g i j k else 0) +
             (if k < j ∧ j < i then g i j k else 0)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => hsplit i j k
      _ = S + S + S + S + S + S := by
          simp only [Finset.sum_add_distrib]
          rw [hT2, hT3, hT4, hT5, hT6]
      _ = 6 * S := by ring
  exact hsum.symm

private lemma skew_lagrange_ordered {n : ℕ} (M : Fin n → Fin n → ℝ)
    (hskew : ∀ i j, M j i = -M i j) (z : Fin n → ℝ) (hz : ∑ i, z i ^ 2 = 1) :
    (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then (M j k * z i - M i k * z j + M i j * z k) ^ 2 else 0) +
      ∑ k, (∑ i, M i k * z i) ^ 2 =
      ∑ i, ∑ j, if i < j then M i j ^ 2 else 0 := by
  have hdiag : ∀ i, M i i = 0 := fun i => by
    have := hskew i i; linarith
  have hall := skew_lagrange_all M hskew z
  rw [hz, mul_one] at hall
  have h2 := sum_lt2_eq_half (fun i j => M i j ^ 2)
    (fun i j => by rw [hskew]; ring) (fun i => by simp [hdiag i])
  have h3 := sum_lt3_eq_sixth (fun i j k => (M j k * z i - M i k * z j + M i j * z k) ^ 2)
    (fun i j k => by rw [hskew i j]; ring)
    (fun i j k => by rw [hskew k j]; ring)
    (fun i k => by simp [hdiag i])
  linarith

private lemma threshold_ineq {n : ℕ} (x y z : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hz : z ⬝ᵥ z = 1) (hxz : x ⬝ᵥ z = 0) (hyz : y ⬝ᵥ z = 0) (hAsym : A.IsSymm) (t : ℝ) :
    (∑ i, ∑ j, if i < j then (if t ≤ A i j then (x i * y j - x j * y i) ^ 2 else 0) else 0) ≤
      ∑ i, ∑ j, ∑ k, if i < j ∧ j < k then
        (if t ≤ max (A i j) (max (A i k) (A j k)) then
          (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2 else 0) else 0 := by
  have hz2 : ∑ i, z i ^ 2 = 1 := by
    simpa [dotProduct, sq] using hz
  have hAsym' : ∀ i j, A j i = A i j := fun i j => by
    have := congrFun (congrFun hAsym i) j
    simpa [Matrix.transpose_apply] using this
  let Mf : Fin n → Fin n → ℝ := fun i j => x i * y j - x j * y i
  have hMf_skew : ∀ i j, Mf j i = -Mf i j := fun i j => by dsimp only [Mf]; ring
  have hMf_zero : ∀ k, ∑ i, Mf i k * z i = 0 := fun k => by
    have hxz' : ∑ i, x i * z i = 0 := by simpa [dotProduct] using hxz
    have hyz' : ∑ i, y i * z i = 0 := by simpa [dotProduct] using hyz
    have hrew : ∀ i, Mf i k * z i = y k * (x i * z i) - x k * (y i * z i) := fun i => by
      dsimp only [Mf]; ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hxz', hyz']
    ring
  have heq := skew_lagrange_ordered Mf hMf_skew z hz2
  simp_rw [hMf_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero] at heq
  let Mlt : Fin n → Fin n → ℝ := fun i j => if A i j < t then Mf i j else 0
  have hMlt_skew : ∀ i j, Mlt j i = -Mlt i j := fun i j => by
    dsimp only [Mlt]
    rw [hAsym' i j, hMf_skew]
    split_ifs <;> ring
  have hlt_id := skew_lagrange_ordered Mlt hMlt_skew z hz2
  have hnonneg : 0 ≤ ∑ k, (∑ i, Mlt i k * z i) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hlt_le :
      (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then
          (if max (A i j) (max (A i k) (A j k)) < t then
            (Mf j k * z i - Mf i k * z j + Mf i j * z k) ^ 2 else 0) else 0) ≤
        ∑ i, ∑ j, if i < j then (if A i j < t then Mf i j ^ 2 else 0) else 0 := by
    have h1 :
        (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then
            (if max (A i j) (max (A i k) (A j k)) < t then
              (Mf j k * z i - Mf i k * z j + Mf i j * z k) ^ 2 else 0) else 0) ≤
          ∑ i, ∑ j, ∑ k, if i < j ∧ j < k then
            (Mlt j k * z i - Mlt i k * z j + Mlt i j * z k) ^ 2 else 0 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
      split_ifs with hij hmax
      · have h12 : A i j < t := lt_of_le_of_lt (le_max_left _ _) hmax
        have h13 : A i k < t := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hmax
        have h23 : A j k < t := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hmax
        simp [Mlt, h12, h13, h23]
      · exact sq_nonneg _
      · exact le_rfl
    have h2 : (∑ i, ∑ j, if i < j then Mlt i j ^ 2 else 0) =
        ∑ i, ∑ j, if i < j then (if A i j < t then Mf i j ^ 2 else 0) else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [Mlt]
      split_ifs <;> simp
    linarith
  have hcomp2 :
      (∑ i, ∑ j, if i < j then Mf i j ^ 2 else 0) =
        (∑ i, ∑ j, if i < j then (if A i j < t then Mf i j ^ 2 else 0) else 0) +
        (∑ i, ∑ j, if i < j then (if t ≤ A i j then Mf i j ^ 2 else 0) else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      by_cases h : A i j < t
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mp h]
    · simp [hij]
  have hcomp3 :
      (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then (Mf j k * z i - Mf i k * z j + Mf i j * z k) ^ 2 else 0) =
        (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then
            (if max (A i j) (max (A i k) (A j k)) < t then
              (Mf j k * z i - Mf i k * z j + Mf i j * z k) ^ 2 else 0) else 0) +
        (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then
            (if t ≤ max (A i j) (max (A i k) (A j k)) then
              (Mf j k * z i - Mf i k * z j + Mf i j * z k) ^ 2 else 0) else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    by_cases hijk : i < j ∧ j < k
    · simp only [if_pos hijk]
      by_cases h : max (A i j) (max (A i k) (A j k)) < t
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mp h]
    · simp only [if_neg hijk, add_zero]
  have hdet : ∀ i j k,
      (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2 =
        (Mf j k * z i - Mf i k * z j + Mf i j * z k) ^ 2 := fun i j k => by
    rw [det3_expand]
  simp_rw [hdet]
  linarith

private lemma layer_cake (L : List ℝ) (hsort : L.Pairwise (· < ·)) (hpos : ∀ v ∈ L, 0 < v) :
    ∃ w : Fin L.length → ℝ,
      (∀ m, 0 ≤ w m) ∧
      ∀ a ∈ L, a = ∑ m : Fin L.length, if L[m.val] ≤ a then w m else 0 := by
  let w : Fin L.length → ℝ := fun m =>
    if h : m.val = 0 then L[0]'(by omega) else L[m.val] - L[m.val - 1]'(by omega)
  refine ⟨w, fun m => ?_, fun a ha => ?_⟩
  · dsimp only [w]
    split_ifs with h0
    · exact (hpos _ (List.getElem_mem _)).le
    · have hlt : L[m.val - 1]'(by omega) < L[m.val] :=
        List.pairwise_iff_getElem.mp hsort (m.val - 1) m.val (by omega) m.isLt (by omega)
      linarith
  · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
    have hiff : ∀ m : Fin L.length, L[m.val] ≤ L[idx] ↔ m.val ≤ idx := fun m => by
      constructor
      · intro hle
        by_contra hgt
        push Not at hgt
        have := List.pairwise_iff_getElem.mp hsort idx m.val hidx m.isLt hgt
        linarith
      · intro hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hsort m.val idx m.isLt hidx hlt).le
    simp_rw [hiff]
    have htele : ∀ r (hr : r < L.length),
        ∑ m : Fin L.length, (if m.val ≤ r then w m else 0) = L[r] := by
      intro r
      induction r with
      | zero =>
        intro hr
        rw [Finset.sum_eq_single (⟨0, hr⟩ : Fin L.length)]
        · simp [w]
        · intro m _ hm
          have : ¬ m.val ≤ 0 := by intro h; exact hm (Fin.ext (by dsimp; omega))
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      | succ r ih =>
        intro hr
        have hstep : ∀ m : Fin L.length,
            (if m.val ≤ r + 1 then w m else 0) =
              (if m.val ≤ r then w m else 0) + (if m = ⟨r + 1, hr⟩ then w m else 0) := by
          intro m
          by_cases hm : m.val ≤ r
          · have hne : m ≠ ⟨r + 1, hr⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hle : m.val ≤ r + 1 := by omega
            simp [hm, hne, hle]
          · by_cases heq : m = ⟨r + 1, hr⟩
            · subst heq; simp [hm]
            · have hgt : ¬ m.val ≤ r + 1 := by
                intro h
                exact heq (Fin.ext (by dsimp; omega))
              simp [hm, heq, hgt]
        simp_rw [hstep, Finset.sum_add_distrib]
        rw [ih (by omega), Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, w, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceDIte, Nat.add_sub_cancel]
        ring
    exact (htele idx hidx).symm

end MO469781Proof

open Matrix MO469781Proof in
theorem OMA.solution : type_of% @OMA.S_mo_469781.main := by
  intro n _ x y z A _ _ hz _ hxz hyz hAsym hApos
  let S : Finset ℝ := (Finset.univ ×ˢ Finset.univ).image (fun p : Fin n × Fin n => A p.1 p.2)
  let L : List ℝ := S.sort (· ≤ ·)
  have hLsort : L.Pairwise (· < ·) := by
    have hle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    have hnd : L.Nodup := Finset.sort_nodup S (· ≤ ·)
    exact (hle.and hnd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  have hLpos : ∀ v ∈ L, 0 < v := fun v hv => by
    have hvS : v ∈ S := (Finset.mem_sort (· ≤ ·)).mp hv
    rcases Finset.mem_image.mp hvS with ⟨p, _, rfl⟩
    exact hApos p.1 p.2
  obtain ⟨w, hw0, hcake⟩ := layer_cake L hLsort hLpos
  have hA_mem : ∀ i j : Fin n, A i j ∈ L := fun i j =>
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have hmax_mem : ∀ i j k : Fin n, max (A i j) (max (A i k) (A j k)) ∈ L := fun i j k => by
    rcases le_total (A i k) (A j k) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total (A i j) (A j k) with h2 | h2
      · rw [max_eq_right h2]; exact hA_mem j k
      · rw [max_eq_left h2]; exact hA_mem i j
    · rw [max_eq_left h1]
      rcases le_total (A i j) (A i k) with h2 | h2
      · rw [max_eq_right h2]; exact hA_mem i k
      · rw [max_eq_left h2]; exact hA_mem i j
  have hLHS :
      (∑ i, ∑ j, if i < j then A i j * (x i * y j - x j * y i) ^ 2 else 0) =
        ∑ m : Fin L.length, w m *
          (∑ i, ∑ j, if i < j then (if L[m.val] ≤ A i j then (x i * y j - x j * y i) ^ 2 else 0) else 0) := by
    have hterm : ∀ i j : Fin n,
        (if i < j then A i j * (x i * y j - x j * y i) ^ 2 else 0) =
          ∑ m : Fin L.length, w m *
            (if i < j then (if L[m.val] ≤ A i j then (x i * y j - x j * y i) ^ 2 else 0) else 0) := by
      intro i j
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte]
        conv_lhs => rw [hcake (A i j) (hA_mem i j)]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
      · simp [hij]
    simp_rw [hterm]
    calc ∑ i, ∑ j, ∑ m : Fin L.length, w m *
            (if i < j then (if L[m.val] ≤ A i j then (x i * y j - x j * y i) ^ 2 else 0) else 0)
        = ∑ i, ∑ m : Fin L.length, ∑ j, w m *
            (if i < j then (if L[m.val] ≤ A i j then (x i * y j - x j * y i) ^ 2 else 0) else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ m : Fin L.length, ∑ i, ∑ j, w m *
            (if i < j then (if L[m.val] ≤ A i j then (x i * y j - x j * y i) ^ 2 else 0) else 0) :=
          Finset.sum_comm
      _ = ∑ m : Fin L.length, w m *
            (∑ i, ∑ j, if i < j then (if L[m.val] ≤ A i j then (x i * y j - x j * y i) ^ 2 else 0) else 0) :=
          Finset.sum_congr rfl fun m _ => by simp only [Finset.mul_sum]
  have hRHS :
      (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then
          max (A i j) (max (A i k) (A j k)) *
            (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2 else 0) =
        ∑ m : Fin L.length, w m *
          (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then
            (if L[m.val] ≤ max (A i j) (max (A i k) (A j k)) then
              (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2 else 0) else 0) := by
    have hterm : ∀ i j k : Fin n,
        (if i < j ∧ j < k then
            max (A i j) (max (A i k) (A j k)) *
              (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2 else 0) =
          ∑ m : Fin L.length, w m *
            (if i < j ∧ j < k then
              (if L[m.val] ≤ max (A i j) (max (A i k) (A j k)) then
                (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2 else 0) else 0) := by
      intro i j k
      by_cases hijk : i < j ∧ j < k
      · simp only [if_pos hijk]
        conv_lhs => rw [hcake _ (hmax_mem i j k)]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
      · simp [hijk]
    simp_rw [hterm]
    calc ∑ i, ∑ j, ∑ k, ∑ m : Fin L.length, w m *
            (if i < j ∧ j < k then
              (if L[m.val] ≤ max (A i j) (max (A i k) (A j k)) then
                (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2 else 0) else 0)
        = ∑ i, ∑ j, ∑ m : Fin L.length, ∑ k, w m *
            (if i < j ∧ j < k then
              (if L[m.val] ≤ max (A i j) (max (A i k) (A j k)) then
                (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2 else 0) else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ i, ∑ m : Fin L.length, ∑ j, ∑ k, w m *
            (if i < j ∧ j < k then
              (if L[m.val] ≤ max (A i j) (max (A i k) (A j k)) then
                (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2 else 0) else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ m : Fin L.length, ∑ i, ∑ j, ∑ k, w m *
            (if i < j ∧ j < k then
              (if L[m.val] ≤ max (A i j) (max (A i k) (A j k)) then
                (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2 else 0) else 0) :=
          Finset.sum_comm
      _ = ∑ m : Fin L.length, w m *
            (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then
              (if L[m.val] ≤ max (A i j) (max (A i k) (A j k)) then
                (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2 else 0) else 0) :=
          Finset.sum_congr rfl fun m _ => by simp only [Finset.mul_sum]
  rw [hLHS, hRHS]
  refine Finset.sum_le_sum fun m _ =>
    mul_le_mul_of_nonneg_left (threshold_ineq x y z A hz hxz hyz hAsym L[m.val]) (hw0 m)
