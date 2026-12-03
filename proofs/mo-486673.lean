import OMAStatements.S_mo_486673

namespace OMA.X_mo_486673
open Matrix OMA.S_mo_486673

theorem hT {n : ℕ} (M : Mat n) : Mᴴ = Mᵀ := conjTranspose_eq_transpose_of_trivial M

theorem lap_psd {n : ℕ} (A : Mat n) (h : Laplacian A) : A.PosSemidef := by
  obtain ⟨hs, -, hoff, hrow⟩ := h
  have hsym : ∀ i j, A i j = A j i := fun i j => congrFun (congrFun hs j) i
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · show Aᴴ = A
    rw [hT]; exact hs
  · intro x
    simp only [star_trivial, dotProduct, mulVec]
    have hcol : ∀ j, ∑ i, A i j = 0 := fun j => by
      rw [← hrow j]; exact Finset.sum_congr rfl fun i _ => hsym i j
    have t1 : ∑ i, ∑ j, A i j * x i ^ 2 = 0 := by simp [← Finset.sum_mul, hrow]
    have t2 : ∑ i, ∑ j, A i j * x j ^ 2 = 0 := by
      rw [Finset.sum_comm]; simp [← Finset.sum_mul, hcol]
    have hS : ∑ i, x i * ∑ j, A i j * x j = ∑ i, ∑ j, x i * (A i j * x j) := by
      simp [Finset.mul_sum]
    have key : ∑ i, ∑ j, A i j * (x i - x j) ^ 2 = ∑ i, ∑ j, A i j * x i ^ 2 +
        ∑ i, ∑ j, A i j * x j ^ 2 - 2 * ∑ i, ∑ j, x i * (A i j * x j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hle : ∑ i, ∑ j, A i j * (x i - x j) ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => by
        by_cases hij : i = j
        · subst hij; simp
        · exact mul_nonpos_of_nonpos_of_nonneg (hoff i j hij) (sq_nonneg _)
    rw [hS]; linarith

theorem swap_inv {n : ℕ} {U V H : Mat n} (hU : IsUnit U.det) (hV : IsUnit V.det)
    (h : V * H = H * U) : H * U⁻¹ = V⁻¹ * H :=
  calc H * U⁻¹ = V⁻¹ * V * H * U⁻¹ := by rw [nonsing_inv_mul _ hV, one_mul]
    _ = V⁻¹ * (V * H) * U⁻¹ := by rw [mul_assoc V⁻¹]
    _ = V⁻¹ * (H * U) * U⁻¹ := by rw [h]
    _ = V⁻¹ * H := by rw [mul_assoc, mul_assoc, mul_nonsing_inv _ hU, mul_one]

section core
variable {n : ℕ} (H B : Mat n) (hB : B.PosSemidef)
include hB

theorem K_psd : (H * B * Hᵀ).PosSemidef := by
  rw [← hT]; exact hB.mul_mul_conjTranspose_same H

theorem V_pd : (1 + H * B * Hᵀ).PosDef := PosDef.one.add_posSemidef (K_psd H B hB)

theorem V_unit : IsUnit (1 + H * B * Hᵀ).det :=
  (isUnit_iff_isUnit_det _).mp (V_pd H B hB).isUnit

theorem U_unit : IsUnit (1 + B * (Hᵀ * H)).det := by
  have : (1 + B * (Hᵀ * H)).det = (1 + H * B * Hᵀ).det := by
    rw [← mul_assoc, det_one_add_mul_comm, mul_assoc]
  rw [this]; exact V_unit H B hB

omit hB in
theorem comm1 : (1 + H * B * Hᵀ) * H = H * (1 + B * (Hᵀ * H)) := by noncomm_ring

omit hB in
theorem comm2 : (1 + B * (Hᵀ * H)) * (B * Hᵀ) = B * Hᵀ * (1 + H * B * Hᵀ) := by noncomm_ring

theorem HUinv : H * (1 + B * (Hᵀ * H))⁻¹ = (1 + H * B * Hᵀ)⁻¹ * H :=
  swap_inv (U_unit H B hB) (V_unit H B hB) (comm1 H B)

theorem UinvBH : (1 + B * (Hᵀ * H))⁻¹ * (B * Hᵀ) = B * Hᵀ * (1 + H * B * Hᵀ)⁻¹ :=
  (swap_inv (V_unit H B hB) (U_unit H B hB) (comm2 H B)).symm

theorem Q_eq : 1 - H * ((1 + B * (Hᵀ * H))⁻¹ * B) * Hᵀ = (1 + H * B * Hᵀ)⁻¹ := by
  have hV := V_unit H B hB
  have e : H * ((1 + B * (Hᵀ * H))⁻¹ * B) * Hᵀ = (1 + H * B * Hᵀ)⁻¹ * (H * B * Hᵀ) := by
    rw [← mul_assoc, HUinv H B hB]; simp only [mul_assoc]
  rw [e]
  have h1 : (1 + H * B * Hᵀ)⁻¹ * (1 + H * B * Hᵀ) = 1 := nonsing_inv_mul _ hV
  calc 1 - (1 + H * B * Hᵀ)⁻¹ * (H * B * Hᵀ)
      = (1 + H * B * Hᵀ)⁻¹ * (1 + H * B * Hᵀ) - (1 + H * B * Hᵀ)⁻¹ * (H * B * Hᵀ) := by rw [h1]
    _ = (1 + H * B * Hᵀ)⁻¹ := by rw [← mul_sub]; simp

theorem Y_psd : ((1 + B * (Hᵀ * H))⁻¹ * B).PosSemidef := by
  have hU := U_unit H B hB
  have hBs : Bᵀ = B := by rw [← hT]; exact hB.1
  have hUc : (1 + B * (Hᵀ * H))ᴴ = 1 + Hᵀ * H * B := by
    rw [hT]; simp [transpose_add, transpose_mul, hBs]
  have hP : (B + B * (Hᵀ * H) * B).PosSemidef := by
    refine hB.add ?_
    have := posSemidef_conjTranspose_mul_self (H * B)
    convert this using 1
    rw [hT, transpose_mul, hBs]; simp only [mul_assoc]
  have hUc_unit : IsUnit (1 + Hᵀ * H * B).det := by
    rw [← hUc, det_conjTranspose]; exact hU.star
  have := hP.mul_mul_conjTranspose_same (1 + B * (Hᵀ * H))⁻¹
  convert this using 1
  rw [conjTranspose_nonsing_inv, hUc]
  have e : B + B * (Hᵀ * H) * B = B * (1 + Hᵀ * H * B) := by noncomm_ring
  rw [e, mul_assoc, mul_assoc, mul_nonsing_inv _ hUc_unit, mul_one]

theorem gen_eq : generate H ((1 + B * (Hᵀ * H))⁻¹ * B) = B := by
  have hU := U_unit H B hB
  have hV := V_unit H B hB
  unfold generate
  rw [Q_eq H B hB, nonsing_inv_nonsing_inv _ hV]
  have e1 : (1 + B * (Hᵀ * H))⁻¹ * B * Hᵀ * (1 + H * B * Hᵀ) = B * Hᵀ := by
    rw [mul_assoc _ B, UinvBH H B hB, mul_assoc, nonsing_inv_mul _ hV, mul_one]
  rw [e1]
  calc (1 + B * (Hᵀ * H))⁻¹ * B + B * Hᵀ * H * ((1 + B * (Hᵀ * H))⁻¹ * B)
      = (1 + B * (Hᵀ * H)) * ((1 + B * (Hᵀ * H))⁻¹ * B) := by noncomm_ring
    _ = B := by rw [← mul_assoc, mul_nonsing_inv _ hU, one_mul]

theorem back (Y : Mat n) (hQ : (1 - H * Y * Hᵀ).PosDef) (hg : generate H Y = B) :
    (1 + B * (Hᵀ * H))⁻¹ * B = Y := by
  have hU := U_unit H B hB
  have hQu : IsUnit (1 - H * Y * Hᵀ).det := (isUnit_iff_isUnit_det _).mp hQ.isUnit
  have hPQ : (1 - H * Y * Hᵀ)⁻¹ * (1 - H * Y * Hᵀ) = 1 := nonsing_inv_mul _ hQu
  have hUY : (1 + B * (Hᵀ * H)) * Y = B := by
    rw [← hg]; unfold generate
    set P := (1 - H * Y * Hᵀ)⁻¹
    have hP1 : P * (H * Y * Hᵀ) = P - 1 := by
      have : P * (1 - H * Y * Hᵀ) = 1 := hPQ
      rw [mul_sub, mul_one] at this
      rw [← this]; abel
    have : Y * Hᵀ * P * H * Y * Hᵀ * H * Y = Y * Hᵀ * (P * (H * Y * Hᵀ)) * H * Y := by
      simp only [mul_assoc]
    calc (1 + (Y + Y * Hᵀ * P * H * Y) * (Hᵀ * H)) * Y
        = Y + Y * Hᵀ * H * Y + Y * Hᵀ * P * H * Y * Hᵀ * H * Y := by noncomm_ring
      _ = Y + Y * Hᵀ * P * H * Y := by rw [this, hP1]; noncomm_ring
  have hc := congrArg (fun M => (1 + B * (Hᵀ * H))⁻¹ * M) hUY
  rw [← hc, ← mul_assoc, nonsing_inv_mul _ hU, one_mul]

end core

end OMA.X_mo_486673

open scoped MatrixOrder in
open OMA.X_mo_486673 in
theorem OMA.solution : type_of% @OMA.S_mo_486673.main := by
  intro n A hA
  obtain ⟨H, hHs, -, hHA'⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    (lap_psd A hA).isHermitian (QuasispectrumRestricts.nnreal_of_nonneg (lap_psd A hA).nonneg)
  have hHA : H.transpose * H = A := by
    rw [← hT, ← Matrix.star_eq_conjTranspose, hHs.star_eq, hHA']
  refine ⟨H, hHA, ?_⟩
  intro m X
  simp only
  have hB : (X.transpose * X).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact Matrix.posSemidef_conjTranspose_mul_self X
  rw [← hHA]
  constructor
  · intro hd
    exact ⟨_, Y_psd H _ hB, by rw [Q_eq H _ hB]; exact (V_pd H _ hB).inv, hd, gen_eq H _ hB⟩
  · rintro ⟨Y, -, hQ, hd, hg⟩
    rw [back H _ hB Y hQ hg]; exact hd
