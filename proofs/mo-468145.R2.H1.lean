import OMAReductions.R_mo_468145_R2
import Mathlib

/-!
# Proof of `mo-468145.R2.H1`: Dimension Histogram for Rank-3 Block Manin Linear Fibers

Proves that for every finite field `K` (of any characteristic) with `q = |K|`, the linear fiber
dimension `d(A, B) = dim_K { (C, D) ∈ M_3(K)² | [A, C] = 0, [B, D] = 0, [A, D] + [B, C] = 0 }`
takes values exclusively in `{3, 4, 5, 6, 8, 10, 18}`, with exact polynomial stratum counts in `q`.

Structure of the proof:
1. Symmetry and invariance of `W(A, B)` and `Z(A, B) = Z(A) ∩ Z(B)` under scalar translations,
   `GL_3(K)`-conjugation, transpose, and `GL_2(K)`-change of basis on `(A, B)` (in all characteristics).
2. Complete classification of single `3 × 3` matrices into scalars (`dim Z = 9`), rank-1-mod-scalar
   matrices (conjugate to `c • E₀₀` or `E₀₁`, `dim Z = 5`), and regular matrices (admitting a cyclic
   vector, `Z(M) = span(1, M, M²)`, `dim Z = 3`).
3. Exact dimension classification of all 2-planes `P = span(A₀, B₀) ⊆ V₀ = {M | M 2 2 = 0}`:
   - rank-1 stars (`d = 8`),
   - commuting non-stars (`d = 6`),
   - non-commuting non-stars with `dim Z(A, B) = 2` (`d = 5`),
   - `dim Z(A, B) = 1` with a rank-1 line (`d = 4`, via Cayley-Hamilton `(AB+BA-μB, B²)`),
   - `dim Z(A, B) = 1` with no rank-1 line (`d = 3`, via `[X² + λX, Y] = 0`).
4. Exact characteristic-free counting of ordered pairs in `V₀ × V₀` for all 7 strata.
-/

namespace OMA_MO468145_H1

open Matrix Finset
open scoped BigOperators

section DefinitionsAndSymmetries

variable {K : Type*} [Field K]

abbrev Mat3 (K : Type*) := Matrix (Fin 3) (Fin 3) K
abbrev Vec3 (K : Type*) := Fin 3 → K

/-- Rank-1 outer product `u vᵀ`. -/
private def outer3 (u v : Vec3 K) : Mat3 K :=
  Matrix.of fun i j => u i * v j

/-- Standard matrix unit `E_{a,b}`. -/
private def E3 (a b : Fin 3) : Mat3 K :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

/-- Linear fiber `W(A, B) = { (C, D) | [A, C] = 0, [B, D] = 0, [A, D] + [B, C] = 0 }`. -/
private def Wsub (A B : Mat3 K) : Submodule K (Mat3 K × Mat3 K) where
  carrier := {Y | A * Y.1 = Y.1 * A ∧ B * Y.2 = Y.2 * B ∧ A * Y.2 - Y.2 * A = Y.1 * B - B * Y.1}
  zero_mem' := by simp
  add_mem' := by
    rintro Y Z ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨by change A * (Y.1 + Z.1) = (Y.1 + Z.1) * A; rw [mul_add, add_mul, h1, k1],
      by change B * (Y.2 + Z.2) = (Y.2 + Z.2) * B; rw [mul_add, add_mul, h2, k2], ?_⟩
    change A * (Y.2 + Z.2) - (Y.2 + Z.2) * A = (Y.1 + Z.1) * B - B * (Y.1 + Z.1)
    simp only [mul_add, add_mul]
    rw [show A * Y.2 + A * Z.2 - (Y.2 * A + Z.2 * A) =
          (A * Y.2 - Y.2 * A) + (A * Z.2 - Z.2 * A) by abel, h3, k3]
    abel
  smul_mem' := by
    rintro s Y ⟨h1, h2, h3⟩
    refine ⟨by change A * (s • Y.1) = (s • Y.1) * A; rw [mul_smul_comm, smul_mul_assoc, h1],
      by change B * (s • Y.2) = (s • Y.2) * B; rw [mul_smul_comm, smul_mul_assoc, h2], ?_⟩
    change A * (s • Y.2) - (s • Y.2) * A = (s • Y.1) * B - B * (s • Y.1)
    rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← smul_sub, h3]

private noncomputable def dDim (A B : Mat3 K) : ℕ :=
  Module.finrank K (Wsub A B)

private lemma span_Wsub_finrank (A B : Mat3 K) :
    Module.finrank K (Submodule.span K
      {Y : Mat3 K × Mat3 K | A * Y.1 = Y.1 * A ∧ B * Y.2 = Y.2 * B ∧
        A * Y.2 - Y.2 * A = Y.1 * B - B * Y.1}) = dDim A B := by
  change Module.finrank K (Submodule.span K (Wsub A B : Set (Mat3 K × Mat3 K))) = dDim A B
  rw [Submodule.span_eq]
  rfl

/-- Centralizer of a single matrix `A`. -/
private def Z1 (A : Mat3 K) : Submodule K (Mat3 K) where
  carrier := {Y | A * Y = Y * A}
  zero_mem' := by simp
  add_mem' := by
    intro Y Z hY hZ
    change A * (Y + Z) = (Y + Z) * A
    rw [mul_add, add_mul, hY, hZ]
  smul_mem' := by
    intro s Y hY
    change A * (s • Y) = (s • Y) * A
    rw [mul_smul_comm, smul_mul_assoc, hY]

/-- Common centralizer `Z(A) ∩ Z(B)`. -/
private def Z2 (A B : Mat3 K) : Submodule K (Mat3 K) :=
  Z1 A ⊓ Z1 B

private noncomputable def zDim (A B : Mat3 K) : ℕ :=
  Module.finrank K (Z2 A B)

private lemma mem_Z1_iff {A Y : Mat3 K} : Y ∈ Z1 A ↔ A * Y = Y * A := Iff.rfl

private lemma mem_Z2_iff {A B Y : Mat3 K} : Y ∈ Z2 A B ↔ A * Y = Y * A ∧ B * Y = Y * B := Iff.rfl

/-- Scalar-translation invariance of `Z1`, `Z2`, and `Wsub`. -/
private lemma Z1_add_smul_one (A : Mat3 K) (s : K) : Z1 (A + s • 1) = Z1 A := by
  ext Y
  simp only [mem_Z1_iff, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  exact ⟨fun h => add_right_cancel h, fun h => by rw [h]⟩

private lemma Z2_add_smul_one (A B : Mat3 K) (s t : K) :
    Z2 (A + s • 1) (B + t • 1) = Z2 A B := by
  simp only [Z2, Z1_add_smul_one]

private lemma Wsub_add_smul_one (A B : Mat3 K) (s t : K) :
    Wsub (A + s • 1) (B + t • 1) = Wsub A B := by
  ext ⟨C, D⟩
  change ((A + s • 1) * C = C * (A + s • 1) ∧ (B + t • 1) * D = D * (B + t • 1) ∧
      (A + s • 1) * D - D * (A + s • 1) = C * (B + t • 1) - (B + t • 1) * C) ↔
    (A * C = C * A ∧ B * D = D * B ∧ A * D - D * A = C * B - B * C)
  have h1 : (A + s • 1) * C = C * (A + s • 1) ↔ A * C = C * A := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    exact ⟨add_right_cancel, fun h => by rw [h]⟩
  have h2 : (B + t • 1) * D = D * (B + t • 1) ↔ B * D = D * B := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    exact ⟨add_right_cancel, fun h => by rw [h]⟩
  have h3 : (A + s • 1) * D - D * (A + s • 1) = A * D - D * A := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel
  have h4 : C * (B + t • 1) - (B + t • 1) * C = C * B - B * C := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel
  rw [h1, h2, h3, h4]

private lemma dDim_add_smul_one (A B : Mat3 K) (s t : K) :
    dDim (A + s • 1) (B + t • 1) = dDim A B :=
  congrArg (fun S : Submodule K (Mat3 K × Mat3 K) => Module.finrank K S) (Wsub_add_smul_one A B s t)

private lemma zDim_add_smul_one (A B : Mat3 K) (s t : K) :
    zDim (A + s • 1) (B + t • 1) = zDim A B :=
  congrArg (fun S : Submodule K (Mat3 K) => Module.finrank K S) (Z2_add_smul_one A B s t)

/-- Conjugation by `P ∈ GL_3(K)` preserves `Z1`, `Z2`, and `Wsub` up to linear equivalence. -/
private def conjEquiv (P : (Mat3 K)ˣ) : Mat3 K ≃ₗ[K] Mat3 K where
  toFun M := P.val * M * P⁻¹.val
  invFun M := P⁻¹.val * M * P.val
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp
  left_inv M := by
    simp [mul_assoc]
  right_inv M := by
    simp [mul_assoc]

private lemma conjEquiv_mul (P : (Mat3 K)ˣ) (X Y : Mat3 K) :
    conjEquiv P (X * Y) = conjEquiv P X * conjEquiv P Y := by
  simp only [conjEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  calc P.val * (X * Y) * P⁻¹.val
      = P.val * X * (P⁻¹.val * P.val) * Y * P⁻¹.val := by
        rw [Units.inv_mul, mul_one]; simp [mul_assoc]
    _ = (P.val * X * P⁻¹.val) * (P.val * Y * P⁻¹.val) := by simp [mul_assoc]

private lemma conj_Z1_finrank (P : (Mat3 K)ˣ) (A : Mat3 K) :
    Module.finrank K (Z1 (conjEquiv P A)) = Module.finrank K (Z1 A) := by
  symm
  refine LinearEquiv.finrank_eq
    { toFun := fun Y => ⟨conjEquiv P Y.1, ?_⟩
      invFun := fun Y => ⟨(conjEquiv P).symm Y.1, ?_⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      left_inv := fun Y => Subtype.ext ((conjEquiv P).symm_apply_apply Y.1)
      right_inv := fun Y => Subtype.ext ((conjEquiv P).apply_symm_apply Y.1) }
  · change conjEquiv P A * conjEquiv P Y.1 = conjEquiv P Y.1 * conjEquiv P A
    rw [← conjEquiv_mul, ← conjEquiv_mul, Y.2]
  · change A * (conjEquiv P).symm Y.1 = (conjEquiv P).symm Y.1 * A
    apply (conjEquiv P).injective
    rw [conjEquiv_mul, conjEquiv_mul, (conjEquiv P).apply_symm_apply]
    exact Y.2

private lemma zDim_conj (P : (Mat3 K)ˣ) (A B : Mat3 K) :
    zDim (conjEquiv P A) (conjEquiv P B) = zDim A B := by
  symm
  refine LinearEquiv.finrank_eq
    { toFun := fun Y => ⟨conjEquiv P Y.1, ?_, ?_⟩
      invFun := fun Y => ⟨(conjEquiv P).symm Y.1, ?_, ?_⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      left_inv := fun Y => Subtype.ext ((conjEquiv P).symm_apply_apply Y.1)
      right_inv := fun Y => Subtype.ext ((conjEquiv P).apply_symm_apply Y.1) }
  · change conjEquiv P A * conjEquiv P Y.1 = conjEquiv P Y.1 * conjEquiv P A
    rw [← conjEquiv_mul, ← conjEquiv_mul, Y.2.1]
  · change conjEquiv P B * conjEquiv P Y.1 = conjEquiv P Y.1 * conjEquiv P B
    rw [← conjEquiv_mul, ← conjEquiv_mul, Y.2.2]
  · change A * (conjEquiv P).symm Y.1 = (conjEquiv P).symm Y.1 * A
    apply (conjEquiv P).injective
    rw [conjEquiv_mul, conjEquiv_mul, (conjEquiv P).apply_symm_apply]
    exact Y.2.1
  · change B * (conjEquiv P).symm Y.1 = (conjEquiv P).symm Y.1 * B
    apply (conjEquiv P).injective
    rw [conjEquiv_mul, conjEquiv_mul, (conjEquiv P).apply_symm_apply]
    exact Y.2.2

private lemma dDim_conj (P : (Mat3 K)ˣ) (A B : Mat3 K) :
    dDim (conjEquiv P A) (conjEquiv P B) = dDim A B := by
  symm
  refine LinearEquiv.finrank_eq
    { toFun := fun Y => ⟨(conjEquiv P Y.1.1, conjEquiv P Y.1.2), ?_, ?_, ?_⟩
      invFun := fun Y => ⟨((conjEquiv P).symm Y.1.1, (conjEquiv P).symm Y.1.2), ?_, ?_, ?_⟩
      map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
      map_smul' := fun _ _ => Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _))
      left_inv := fun Y => Subtype.ext (Prod.ext ((conjEquiv P).symm_apply_apply _) ((conjEquiv P).symm_apply_apply _))
      right_inv := fun Y => Subtype.ext (Prod.ext ((conjEquiv P).apply_symm_apply _) ((conjEquiv P).apply_symm_apply _)) }
  · change conjEquiv P A * conjEquiv P Y.1.1 = conjEquiv P Y.1.1 * conjEquiv P A
    rw [← conjEquiv_mul, ← conjEquiv_mul, Y.2.1]
  · change conjEquiv P B * conjEquiv P Y.1.2 = conjEquiv P Y.1.2 * conjEquiv P B
    rw [← conjEquiv_mul, ← conjEquiv_mul, Y.2.2.1]
  · change conjEquiv P A * conjEquiv P Y.1.2 - conjEquiv P Y.1.2 * conjEquiv P A =
      conjEquiv P Y.1.1 * conjEquiv P B - conjEquiv P B * conjEquiv P Y.1.1
    rw [← conjEquiv_mul, ← conjEquiv_mul, ← conjEquiv_mul, ← conjEquiv_mul,
      ← map_sub, ← map_sub, Y.2.2.2]
  · change A * (conjEquiv P).symm Y.1.1 = (conjEquiv P).symm Y.1.1 * A
    apply (conjEquiv P).injective
    rw [conjEquiv_mul, conjEquiv_mul, (conjEquiv P).apply_symm_apply]
    exact Y.2.1
  · change B * (conjEquiv P).symm Y.1.2 = (conjEquiv P).symm Y.1.2 * B
    apply (conjEquiv P).injective
    rw [conjEquiv_mul, conjEquiv_mul, (conjEquiv P).apply_symm_apply]
    exact Y.2.2.1
  · change A * (conjEquiv P).symm Y.1.2 - (conjEquiv P).symm Y.1.2 * A =
      (conjEquiv P).symm Y.1.1 * B - B * (conjEquiv P).symm Y.1.1
    apply (conjEquiv P).injective
    rw [map_sub, map_sub, conjEquiv_mul, conjEquiv_mul, conjEquiv_mul, conjEquiv_mul,
      (conjEquiv P).apply_symm_apply, (conjEquiv P).apply_symm_apply]
    exact Y.2.2.2

/-- Transpose invariance of `zDim` and `dDim`. -/
private lemma zDim_transpose (A B : Mat3 K) : zDim Aᵀ Bᵀ = zDim A B := by
  symm
  refine LinearEquiv.finrank_eq
    { toFun := fun Y => ⟨Y.1ᵀ, ?_, ?_⟩
      invFun := fun Y => ⟨Y.1ᵀ, ?_, ?_⟩
      map_add' := fun _ _ => Subtype.ext (Matrix.transpose_add _ _)
      map_smul' := fun _ _ => Subtype.ext (Matrix.transpose_smul _ _)
      left_inv := fun _ => Subtype.ext (Matrix.transpose_transpose _)
      right_inv := fun _ => Subtype.ext (Matrix.transpose_transpose _) }
  · change Aᵀ * Y.1ᵀ = Y.1ᵀ * Aᵀ; rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, Y.2.1]
  · change Bᵀ * Y.1ᵀ = Y.1ᵀ * Bᵀ; rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, Y.2.2]
  · change A * Y.1ᵀ = Y.1ᵀ * A
    have h := congrArg Matrix.transpose Y.2.1
    simpa [Matrix.transpose_mul] using h.symm
  · change B * Y.1ᵀ = Y.1ᵀ * B
    have h := congrArg Matrix.transpose Y.2.2
    simpa [Matrix.transpose_mul] using h.symm

private lemma dDim_transpose (A B : Mat3 K) : dDim Aᵀ Bᵀ = dDim A B := by
  symm
  refine LinearEquiv.finrank_eq
    { toFun := fun Y => ⟨(Y.1.1ᵀ, Y.1.2ᵀ), ?_, ?_, ?_⟩
      invFun := fun Y => ⟨(Y.1.1ᵀ, Y.1.2ᵀ), ?_, ?_, ?_⟩
      map_add' := fun _ _ => Subtype.ext (Prod.ext (Matrix.transpose_add _ _) (Matrix.transpose_add _ _))
      map_smul' := fun _ _ => Subtype.ext (Prod.ext (Matrix.transpose_smul _ _) (Matrix.transpose_smul _ _))
      left_inv := fun _ => Subtype.ext (Prod.ext (Matrix.transpose_transpose _) (Matrix.transpose_transpose _))
      right_inv := fun _ => Subtype.ext (Prod.ext (Matrix.transpose_transpose _) (Matrix.transpose_transpose _)) }
  · change Aᵀ * Y.1.1ᵀ = Y.1.1ᵀ * Aᵀ; rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, Y.2.1]
  · change Bᵀ * Y.1.2ᵀ = Y.1.2ᵀ * Bᵀ; rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, Y.2.2.1]
  · change Aᵀ * Y.1.2ᵀ - Y.1.2ᵀ * Aᵀ = Y.1.1ᵀ * Bᵀ - Bᵀ * Y.1.1ᵀ
    have h := congrArg Matrix.transpose Y.2.2.2
    simp only [Matrix.transpose_sub, Matrix.transpose_mul] at h
    calc Aᵀ * Y.1.2ᵀ - Y.1.2ᵀ * Aᵀ = -(Y.1.2ᵀ * Aᵀ - Aᵀ * Y.1.2ᵀ) := by abel
      _ = -(Bᵀ * Y.1.1ᵀ - Y.1.1ᵀ * Bᵀ) := by rw [h]
      _ = Y.1.1ᵀ * Bᵀ - Bᵀ * Y.1.1ᵀ := by abel
  · change A * Y.1.1ᵀ = Y.1.1ᵀ * A
    have h := congrArg Matrix.transpose Y.2.1
    simpa [Matrix.transpose_mul] using h.symm
  · change B * Y.1.2ᵀ = Y.1.2ᵀ * B
    have h := congrArg Matrix.transpose Y.2.2.1
    simpa [Matrix.transpose_mul] using h.symm
  · change A * Y.1.2ᵀ - Y.1.2ᵀ * A = Y.1.1ᵀ * B - B * Y.1.1ᵀ
    have h := congrArg Matrix.transpose Y.2.2.2
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose] at h
    calc A * Y.1.2ᵀ - Y.1.2ᵀ * A = -(Y.1.2ᵀ * A - A * Y.1.2ᵀ) := by abel
      _ = -(B * Y.1.1ᵀ - Y.1.1ᵀ * B) := by rw [h]
      _ = Y.1.1ᵀ * B - B * Y.1.1ᵀ := by abel

/-- Forward `GL_2(K)` map on `Wsub` (valid in all characteristics, including char 2). -/
private lemma Wsub_gl2_mem {a b c d : K} {A B C D : Mat3 K} (h : (C, D) ∈ Wsub A B) :
    (a • C + b • D, c • C + d • D) ∈ Wsub (a • A + b • B) (c • A + d • B) := by
  obtain ⟨hAC, hBD, hmix⟩ := h
  have hAC0 : A * C - C * A = 0 := sub_eq_zero.mpr hAC
  have hBD0 : B * D - D * B = 0 := sub_eq_zero.mpr hBD
  have hmix0 : (A * D - D * A) + (B * C - C * B) = 0 := by
    rw [hmix]; abel
  have hcomb : ∀ (p q r s : K),
      (p • A + q • B) * (r • C + s • D) - (r • C + s • D) * (p • A + q • B) =
      (p * s - q * r) • (A * D - D * A) := by
    intro p q r s
    have h1 : (p • A + q • B) * (r • C + s • D) - (r • C + s • D) * (p • A + q • B) =
        (p * r) • (A * C - C * A) + (p * s) • (A * D - D * A) +
        (q * r) • (B * C - C * B) + (q * s) • (B * D - D * B) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
      module
    rw [h1, hAC0, hBD0, smul_zero, smul_zero, zero_add, add_zero]
    have hBC : B * C - C * B = -(A * D - D * A) := eq_neg_of_add_eq_zero_right hmix0
    rw [hBC, smul_neg, sub_smul]
    abel
  refine ⟨?_, ?_, ?_⟩
  · apply sub_eq_zero.mp
    rw [hcomb a b a b, mul_comm b a, sub_self, zero_smul]
  · apply sub_eq_zero.mp
    rw [hcomb c d c d, mul_comm d c, sub_self, zero_smul]
  · apply sub_eq_zero.mp
    have hL := hcomb a b c d
    have hR := hcomb c d a b
    have hsum : ((a • A + b • B) * (c • C + d • D) - (c • C + d • D) * (a • A + b • B)) +
        ((c • A + d • B) * (a • C + b • D) - (a • C + b • D) * (c • A + d • B)) = 0 := by
      rw [hL, hR, ← add_smul]
      have : (a * d - b * c) + (c * b - d * a) = 0 := by ring
      rw [this, zero_smul]
    calc ((a • A + b • B) * (c • C + d • D) - (c • C + d • D) * (a • A + b • B)) -
          ((a • C + b • D) * (c • A + d • B) - (c • A + d • B) * (a • C + b • D))
        = ((a • A + b • B) * (c • C + d • D) - (c • C + d • D) * (a • A + b • B)) +
          ((c • A + d • B) * (a • C + b • D) - (a • C + b • D) * (c • A + d • B)) := by abel
      _ = 0 := hsum

private lemma gl2_inv_ids {a b c d : K} (hΔ : a * d - b * c ≠ 0) :
    let Δ := a * d - b * c
    (d / Δ) * a + (-b / Δ) * c = 1 ∧ (d / Δ) * b + (-b / Δ) * d = 0 ∧
    (-c / Δ) * a + (a / Δ) * c = 0 ∧ (-c / Δ) * b + (a / Δ) * d = 1 ∧
    a * (d / Δ) + b * (-c / Δ) = 1 ∧ a * (-b / Δ) + b * (a / Δ) = 0 ∧
    c * (d / Δ) + d * (-c / Δ) = 0 ∧ c * (-b / Δ) + d * (a / Δ) = 1 := by
  intro Δ
  have hΔ' : Δ ≠ 0 := hΔ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ']; dsimp only [Δ]; ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ']; ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ']; ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ']; dsimp only [Δ]; ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hΔ']; dsimp only [Δ]; ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hΔ']; ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hΔ']; ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hΔ']; dsimp only [Δ]; ring

private lemma dDim_gl2 {a b c d : K} (hΔ : a * d - b * c ≠ 0) (A B : Mat3 K) :
    dDim (a • A + b • B) (c • A + d • B) = dDim A B := by
  let Δ := a * d - b * c
  let a' := d / Δ; let b' := -b / Δ; let c' := -c / Δ; let d' := a / Δ
  obtain ⟨h11, h12, h21, h22, k11, k12, k21, k22⟩ := gl2_inv_ids hΔ
  have hinvA : a' • (a • A + b • B) + b' • (c • A + d • B) = A := by
    calc a' • (a • A + b • B) + b' • (c • A + d • B)
        = (a' * a + b' * c) • A + (a' * b + b' * d) • B := by module
      _ = A := by rw [h11, h12, one_smul, zero_smul, add_zero]
  have hinvB : c' • (a • A + b • B) + d' • (c • A + d • B) = B := by
    calc c' • (a • A + b • B) + d' • (c • A + d • B)
        = (c' * a + d' * c) • A + (c' * b + d' * d) • B := by module
      _ = B := by rw [h21, h22, zero_smul, one_smul, zero_add]
  symm
  refine LinearEquiv.finrank_eq
    { toFun := fun Y => ⟨(a • Y.1.1 + b • Y.1.2, c • Y.1.1 + d • Y.1.2), Wsub_gl2_mem Y.2⟩
      invFun := fun Y => ⟨(a' • Y.1.1 + b' • Y.1.2, c' • Y.1.1 + d' • Y.1.2), by
        have h := Wsub_gl2_mem (a := a') (b := b') (c := c') (d := d') Y.2
        rwa [hinvA, hinvB] at h⟩
      map_add' := by
        rintro ⟨⟨C1, D1⟩, _⟩ ⟨⟨C2, D2⟩, _⟩
        exact Subtype.ext (Prod.ext
          (by change a • (C1 + C2) + b • (D1 + D2) = (a • C1 + b • D1) + (a • C2 + b • D2); module)
          (by change c • (C1 + C2) + d • (D1 + D2) = (c • C1 + d • D1) + (c • C2 + d • D2); module))
      map_smul' := by
        rintro r ⟨⟨C1, D1⟩, _⟩
        exact Subtype.ext (Prod.ext
          (by change a • (r • C1) + b • (r • D1) = r • (a • C1 + b • D1); module)
          (by change c • (r • C1) + d • (r • D1) = r • (c • C1 + d • D1); module))
      left_inv := fun Y => Subtype.ext (Prod.ext (by
        calc a' • (a • Y.1.1 + b • Y.1.2) + b' • (c • Y.1.1 + d • Y.1.2)
            = (a' * a + b' * c) • Y.1.1 + (a' * b + b' * d) • Y.1.2 := by module
          _ = Y.1.1 := by rw [h11, h12, one_smul, zero_smul, add_zero]) (by
        calc c' • (a • Y.1.1 + b • Y.1.2) + d' • (c • Y.1.1 + d • Y.1.2)
            = (c' * a + d' * c) • Y.1.1 + (c' * b + d' * d) • Y.1.2 := by module
          _ = Y.1.2 := by rw [h21, h22, zero_smul, one_smul, zero_add]))
      right_inv := fun Y => Subtype.ext (Prod.ext (by
        calc a • (a' • Y.1.1 + b' • Y.1.2) + b • (c' • Y.1.1 + d' • Y.1.2)
            = (a * a' + b * c') • Y.1.1 + (a * b' + b * d') • Y.1.2 := by module
          _ = Y.1.1 := by rw [k11, k12, one_smul, zero_smul, add_zero]) (by
        calc c • (a' • Y.1.1 + b' • Y.1.2) + d • (c' • Y.1.1 + d' • Y.1.2)
            = (c * a' + d * c') • Y.1.1 + (c * b' + d * d') • Y.1.2 := by module
          _ = Y.1.2 := by rw [k21, k22, zero_smul, one_smul, zero_add])) }

private lemma Z2_gl2 {a b c d : K} (hΔ : a * d - b * c ≠ 0) (A B : Mat3 K) :
    Z2 (a • A + b • B) (c • A + d • B) = Z2 A B := by
  let Δ := a * d - b * c
  let a' := d / Δ; let b' := -b / Δ; let c' := -c / Δ; let d' := a / Δ
  obtain ⟨h11, h12, h21, h22, -, -, -, -⟩ := gl2_inv_ids hΔ
  ext Y
  simp only [mem_Z2_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hlin : ∀ (p q : K), (p • (a • A + b • B) + q • (c • A + d • B)) * Y =
        Y * (p • (a • A + b • B) + q • (c • A + d • B)) := by
      intro p q
      rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, h1, h2]
    have hA : a' • (a • A + b • B) + b' • (c • A + d • B) = A := by
      calc a' • (a • A + b • B) + b' • (c • A + d • B)
          = (a' * a + b' * c) • A + (a' * b + b' * d) • B := by module
        _ = A := by rw [h11, h12, one_smul, zero_smul, add_zero]
    have hB : c' • (a • A + b • B) + d' • (c • A + d • B) = B := by
      calc c' • (a • A + b • B) + d' • (c • A + d • B)
          = (c' * a + d' * c) • A + (c' * b + d' * d) • B := by module
        _ = B := by rw [h21, h22, zero_smul, one_smul, zero_add]
    exact ⟨hA ▸ hlin a' b', hB ▸ hlin c' d'⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, h2]
    · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, h2]

private lemma zDim_gl2 {a b c d : K} (hΔ : a * d - b * c ≠ 0) (A B : Mat3 K) :
    zDim (a • A + b • B) (c • A + d • B) = zDim A B :=
  congrArg (fun S : Submodule K (Mat3 K) => Module.finrank K S) (Z2_gl2 hΔ A B)

private lemma dDim_swap (A B : Mat3 K) : dDim B A = dDim A B := by
  simpa using dDim_gl2 (a := (0 : K)) (b := 1) (c := 1) (d := 0) (by norm_num) A B

private lemma dDim_zero_right (A : Mat3 K) : dDim A 0 = 2 * Module.finrank K (Z1 A) := by
  have h : Wsub A (0 : Mat3 K) ≃ₗ[K] (Z1 A × Z1 A) :=
    { toFun := fun Y => (⟨Y.1.1, Y.2.1⟩, ⟨Y.1.2, by
        have h3 := Y.2.2.2
        simp only [mul_zero, zero_mul, sub_self] at h3
        exact sub_eq_zero.mp h3⟩)
      invFun := fun P => ⟨(P.1.1, P.2.1), P.1.2, by simp, by
        simp only [mul_zero, zero_mul, sub_self]
        exact sub_eq_zero.mpr P.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [dDim, h.finrank_eq, Module.finrank_prod, two_mul]

/-- The 8-dimensional complement `V0 = { M : Mat3 K // M 2 2 = 0 }` to `K • 1`. -/
private abbrev V0 (K : Type*) [Field K] := { M : Mat3 K // M 2 2 = 0 }

private def proj0 (M : Mat3 K) : V0 K :=
  ⟨M - M 2 2 • 1, by simp⟩

private lemma eq_proj0_add_smul (M : Mat3 K) : M = (proj0 M).1 + M 2 2 • 1 := by
  simp [proj0]

private lemma dDim_proj0 (A B : Mat3 K) : dDim A B = dDim (proj0 A).1 (proj0 B).1 := by
  conv_lhs => rw [eq_proj0_add_smul A, eq_proj0_add_smul B]
  exact dDim_add_smul_one _ _ _ _

private lemma zDim_proj0 (A B : Mat3 K) : zDim A B = zDim (proj0 A).1 (proj0 B).1 := by
  conv_lhs => rw [eq_proj0_add_smul A, eq_proj0_add_smul B]
  exact zDim_add_smul_one _ _ _ _

end DefinitionsAndSymmetries

section SingleMatrixClassification

variable {K : Type*} [Field K]

/-- A matrix `M` is rank-1 modulo scalars if `M - λ • 1 = u vᵀ` for some `u ≠ 0, v ≠ 0`. -/
private def IsRk1Mod (M : Mat3 K) : Prop :=
  ∃ (lam : K) (u v : Vec3 K), u ≠ 0 ∧ v ≠ 0 ∧ M - lam • 1 = outer3 u v

private lemma outer3_mul_vec (u v w : Vec3 K) :
    (outer3 u v).mulVec w = (dotProduct v w) • u := by
  ext i
  simp [outer3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private lemma outer3_mul_outer3 (u1 v1 u2 v2 : Vec3 K) :
    outer3 u1 v1 * outer3 u2 v2 = (dotProduct v1 u2) • outer3 u1 v2 := by
  ext i j
  simp [outer3, Matrix.mul_apply, dotProduct, Fin.sum_univ_three]
  ring

private lemma outer3_eq_zero_iff (u v : Vec3 K) : outer3 u v = 0 ↔ u = 0 ∨ v = 0 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne.1
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne.2
    have hij := congrFun (congrFun h i) j
    simp [outer3] at hij
    exact hij.elim hi hj
  · rintro (rfl | rfl) <;> ext i j <;> simp [outer3]

private lemma outer3_ne_smul_one {u v : Vec3 K} (hu : u ≠ 0) (hv : v ≠ 0) (c : K) :
    outer3 u v ≠ c • (1 : Mat3 K) := by
  intro h
  by_cases hc : c = 0
  · subst hc; rw [zero_smul] at h
    rcases (outer3_eq_zero_iff u v).mp h with rfl | rfl <;> contradiction
  · -- `c • 1` has `det = c^3 ≠ 0`, whereas `outer3 u v` has `det = 0`.
    have hdet0 : (outer3 u v).det = 0 := by
      simp [outer3, Matrix.det_fin_three]; ring
    have hdetc : (c • (1 : Mat3 K)).det = c ^ 3 := by
      simp [Matrix.det_smul, Fintype.card_fin]
    rw [h, hdetc] at hdet0
    exact pow_ne_zero 3 hc hdet0

/-- Building an invertible `3 × 3` matrix from 3 linearly independent columns. -/
private lemma unit_of_cols_linIndep {b0 b1 b2 : Vec3 K}
    (hli : LinearIndependent K (![b0, b1, b2] : Fin 3 → Vec3 K)) :
    ∃ P : (Mat3 K)ˣ, P.val = (Matrix.of ![b0, b1, b2])ᵀ := by
  let M : Mat3 K := (Matrix.of ![b0, b1, b2])ᵀ
  have hdet : M.det ≠ 0 := by
    intro hdet0
    obtain ⟨g, hg_ne, hMg⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hsum : ∑ i : Fin 3, g i • (![b0, b1, b2] : Fin 3 → Vec3 K) i = 0 := by
      ext j
      have hj := congrFun hMg j
      simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using hj
    have hg0 := Fintype.linearIndependent_iff.mp hli g hsum
    exact hg_ne (funext hg0)
  exact ⟨Matrix.nonsingInvUnit M (isUnit_iff_ne_zero.mpr hdet), rfl⟩

/-- Explicit centralizer dimensions: `dim Z1(E00) = 5` and `dim Z1(E01) = 5`. -/
private lemma finrank_Z1_E00 : Module.finrank K (Z1 (E3 (K := K) 0 0)) = 5 := by
  let e : Z1 (E3 (K := K) 0 0) ≃ₗ[K] (Fin 5 → K) :=
    { toFun := fun Y => ![Y.1 0 0, Y.1 1 1, Y.1 1 2, Y.1 2 1, Y.1 2 2]
      invFun := fun v => ⟨Matrix.of ![![v 0, 0, 0], ![0, v 1, v 2], ![0, v 3, v 4]], by
        ext i j; fin_cases i <;> fin_cases j <;> simp [E3, Matrix.mul_apply, Fin.sum_univ_three]⟩
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
      left_inv := fun Y => by
        apply Subtype.ext
        have hY := Y.2
        have h01 : Y.1 0 1 = 0 := by
          have := congrFun (congrFun hY 0) 1
          simp [E3, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
        have h02 : Y.1 0 2 = 0 := by
          have := congrFun (congrFun hY 0) 2
          simp [E3, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
        have h10 : Y.1 1 0 = 0 := by
          have := congrFun (congrFun hY 1) 0
          simp [E3, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this.symm
        have h20 : Y.1 2 0 = 0 := by
          have := congrFun (congrFun hY 2) 0
          simp [E3, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this.symm
        ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h02, h10, h20]
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma finrank_Z1_E01 : Module.finrank K (Z1 (E3 (K := K) 0 1)) = 5 := by
  let e : Z1 (E3 (K := K) 0 1) ≃ₗ[K] (Fin 5 → K) :=
    { toFun := fun Y => ![Y.1 0 0, Y.1 0 1, Y.1 0 2, Y.1 2 1, Y.1 2 2]
      invFun := fun v => ⟨Matrix.of ![![v 0, v 1, v 2], ![0, v 0, 0], ![0, v 3, v 4]], by
        ext i j; fin_cases i <;> fin_cases j <;> simp [E3, Matrix.mul_apply, Fin.sum_univ_three]⟩
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
      left_inv := fun Y => by
        apply Subtype.ext
        have hY := Y.2
        have h10 : Y.1 1 0 = 0 := by
          have := congrFun (congrFun hY 0) 0
          simp [E3, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
        have h11 : Y.1 1 1 = Y.1 0 0 := by
          have := congrFun (congrFun hY 0) 1
          simp [E3, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
        have h12 : Y.1 1 2 = 0 := by
          have := congrFun (congrFun hY 0) 2
          simp [E3, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
        have h20 : Y.1 2 0 = 0 := by
          have := congrFun (congrFun hY 2) 1
          simp [E3, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this.symm
        ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h11, h12, h20]
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- Every rank-1 matrix `outer3 u v` (`u ≠ 0, v ≠ 0`) is conjugate to `(v·u) • E00` or `E01`. -/
private lemma outer3_conj_normal {u v : Vec3 K} (hu : u ≠ 0) (hv : v ≠ 0) :
    (dotProduct v u ≠ 0 ∧ ∃ P : (Mat3 K)ˣ, conjEquiv P (outer3 u v) = (dotProduct v u) • E3 0 0) ∨
    (dotProduct v u = 0 ∧ ∃ P : (Mat3 K)ˣ, conjEquiv P (outer3 u v) = E3 0 1) := by
  let φv : Vec3 K →ₗ[K] K :=
    { toFun := dotProduct v
      map_add' := fun x y => dotProduct_add v x y
      map_smul' := fun c x => by simp [dotProduct_smul] }
  let kerV : Submodule K (Vec3 K) := LinearMap.ker φv
  have hkerV_dim : Module.finrank K kerV = 2 := by
    have hsurj : LinearMap.range φv = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro c
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
      refine ⟨(c / v j) • Pi.single j 1, ?_⟩
      fin_cases j <;> simp [φv, dotProduct, Fin.sum_univ_three, Pi.single_apply] <;>
        exact div_mul_cancel₀ c (by simpa using hj)
    have hrn := LinearMap.finrank_range_add_finrank_ker φv
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
    change Module.finrank K (LinearMap.ker φv) = 2
    omega
  by_cases hvu : dotProduct v u ≠ 0
  · left
    refine ⟨hvu, ?_⟩
    let bker := Module.finBasisOfFinrankEq K kerV hkerV_dim
    let w1 : Vec3 K := (bker 0).1
    let w2 : Vec3 K := (bker 1).1
    have hw1 : dotProduct v w1 = 0 := (bker 0).2
    have hw2 : dotProduct v w2 = 0 := (bker 1).2
    have hli : LinearIndependent K (![u, w1, w2] : Fin 3 → Vec3 K) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 = 0 := by
        have hd := congrArg (dotProduct v) hg
        have h2eq : (![u, w1, w2] : Fin 3 → Vec3 K) 2 = w2 := rfl
        simp only [Fin.sum_univ_three, dotProduct_add, dotProduct_smul, dotProduct_zero,
          Matrix.cons_val_zero, Matrix.cons_val_one, h2eq, hw1, hw2,
          smul_zero, mul_zero, add_zero, zero_add, smul_eq_mul] at hd
        exact (mul_eq_zero.mp hd).resolve_right hvu
      have h12 : g 1 • bker 0 + g 2 • bker 1 = 0 := by
        apply Subtype.ext
        simp only [Fin.sum_univ_three, h0, zero_smul, zero_add,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hg
        exact hg
      have hg12 := Fintype.linearIndependent_iff.mp bker.linearIndependent ![g 1, g 2] (by
        simpa [Fin.sum_univ_two] using h12)
      intro i; fin_cases i
      · exact h0
      · exact hg12 0
      · exact hg12 1
    obtain ⟨Q, hQ⟩ := unit_of_cols_linIndep hli
    refine ⟨Q⁻¹, ?_⟩
    -- Need `Q⁻¹ * outer3 u v * Q = (v·u) • E3 0 0`, equivalently `outer3 u v * Q = Q * ((v·u) • E3 0 0)`!
    change Q⁻¹.val * outer3 u v * Q.val = (dotProduct v u) • E3 0 0
    have heq : outer3 u v * Q.val = Q.val * ((dotProduct v u) • E3 0 0) := by
      ext i j
      fin_cases j
      · simp [hQ, outer3, E3, Matrix.mul_apply, dotProduct, Fin.sum_univ_three]; ring
      · have : v 0 * w1 0 + v 1 * w1 1 + v 2 * w1 2 = 0 := by
          simpa [dotProduct, Fin.sum_univ_three] using hw1
        simp [hQ, outer3, E3, Matrix.mul_apply, Fin.sum_univ_three]
        linear_combination u i * this
      · have : v 0 * w2 0 + v 1 * w2 1 + v 2 * w2 2 = 0 := by
          simpa [dotProduct, Fin.sum_univ_three] using hw2
        simp [hQ, outer3, E3, Matrix.mul_apply, Fin.sum_univ_three]
        linear_combination u i * this
    calc Q⁻¹.val * outer3 u v * Q.val
        = Q⁻¹.val * (outer3 u v * Q.val) := by rw [mul_assoc]
      _ = Q⁻¹.val * (Q.val * ((dotProduct v u) • E3 0 0)) := by rw [heq]
      _ = (dotProduct v u) • E3 0 0 := by rw [← mul_assoc, Units.inv_mul, one_mul]
  · push Not at hvu
    right
    refine ⟨hvu, ?_⟩
    -- Pick `w1 ∈ kerV` linearly independent of `u`, and `w2` with `dotProduct v w2 = 1`.
    have hu_ker : u ∈ kerV := hvu
    have hw1_ex : ∃ w1 ∈ kerV, ∀ c : K, w1 ≠ c • u := by
      by_contra hall
      push Not at hall
      have hle : kerV ≤ Submodule.span K ({u} : Set (Vec3 K)) := by
        intro w hw
        obtain ⟨c, rfl⟩ := hall w hw
        exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
      have hdim_le := Submodule.finrank_mono hle
      have hsp : Module.finrank K (Submodule.span K ({u} : Set (Vec3 K))) ≤ 1 := by
        simpa using finrank_span_le_card ({u} : Set (Vec3 K))
      omega
    obtain ⟨w1, hw1, hw1_nlin⟩ := hw1_ex
    obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hv
    let w2 : Vec3 K := (v j0)⁻¹ • Pi.single j0 1
    have hw2 : dotProduct v w2 = 1 := by
      fin_cases j0 <;> simp [w2, dotProduct, Fin.sum_univ_three, Pi.single_apply] <;>
        exact mul_inv_cancel₀ hj0
    have hli : LinearIndependent K (![u, w2, w1] : Fin 3 → Vec3 K) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h2eq : (![u, w2, w1] : Fin 3 → Vec3 K) 2 = w1 := rfl
      have h1 : g 1 = 0 := by
        have hd := congrArg (dotProduct v) hg
        simp only [Fin.sum_univ_three, dotProduct_add, dotProduct_smul, dotProduct_zero,
          Matrix.cons_val_zero, Matrix.cons_val_one, h2eq, hvu, hw2,
          show dotProduct v w1 = 0 from hw1, smul_zero, mul_zero, add_zero, zero_add, smul_eq_mul,
          mul_one] at hd
        exact hd
      have h2 : g 2 = 0 := by
        by_contra hg2
        simp only [Fin.sum_univ_three, h1, zero_smul, add_zero,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hg
        have heq : w1 = (-(g 0 / g 2)) • u := by
          have : g 2 • w1 = (-g 0) • u := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
          calc w1 = (g 2)⁻¹ • (g 2 • w1) := (inv_smul_smul₀ hg2 w1).symm
            _ = (g 2)⁻¹ • ((-g 0) • u) := by rw [this]
            _ = (-(g 0 / g 2)) • u := by rw [smul_smul]; congr 1; ring
        exact hw1_nlin (-(g 0 / g 2)) heq
      have h0 : g 0 = 0 := by
        simp only [Fin.sum_univ_three, h1, h2, zero_smul, add_zero,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hg
        exact (smul_eq_zero.mp hg).resolve_right hu
      intro i; fin_cases i <;> assumption
    obtain ⟨Q, hQ⟩ := unit_of_cols_linIndep hli
    refine ⟨Q⁻¹, ?_⟩
    change Q⁻¹.val * outer3 u v * Q.val = E3 0 1
    have heq : outer3 u v * Q.val = Q.val * E3 0 1 := by
      ext i j
      fin_cases j
      · have : v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = 0 := by
          simpa [dotProduct, Fin.sum_univ_three] using hvu
        simp [hQ, outer3, E3, Matrix.mul_apply, Fin.sum_univ_three]
        linear_combination u i * this
      · have : v 0 * w2 0 + v 1 * w2 1 + v 2 * w2 2 = 1 := by
          simpa [dotProduct, Fin.sum_univ_three] using hw2
        simp [hQ, outer3, E3, Matrix.mul_apply, Fin.sum_univ_three]
        linear_combination u i * this
      · have : v 0 * w1 0 + v 1 * w1 1 + v 2 * w1 2 = 0 := by
          simpa [dotProduct, Fin.sum_univ_three] using (show dotProduct v w1 = 0 from hw1)
        simp [hQ, outer3, E3, Matrix.mul_apply, Fin.sum_univ_three]
        linear_combination u i * this
    calc Q⁻¹.val * outer3 u v * Q.val
        = Q⁻¹.val * (outer3 u v * Q.val) := by rw [mul_assoc]
      _ = Q⁻¹.val * (Q.val * E3 0 1) := by rw [heq]
      _ = E3 0 1 := by rw [← mul_assoc, Units.inv_mul, one_mul]

private lemma finrank_Z1_of_isRk1Mod {M : Mat3 K} (h : IsRk1Mod M) :
    Module.finrank K (Z1 M) = 5 := by
  obtain ⟨lam, u, v, hu, hv, heq⟩ := h
  have hM : M = outer3 u v + lam • 1 := eq_add_of_sub_eq heq
  rw [hM, Z1_add_smul_one]
  rcases outer3_conj_normal hu hv with ⟨hvu, P, hP⟩ | ⟨_, P, hP⟩
  · rw [← conj_Z1_finrank P, hP]
    have hsm : Z1 ((dotProduct v u) • E3 (K := K) 0 0) = Z1 (E3 (K := K) 0 0) := by
      ext Y; simp only [mem_Z1_iff, smul_mul_assoc, mul_smul_comm]
      exact ⟨fun h => smul_right_injective (Mat3 K) hvu h, fun h => by rw [h]⟩
    rw [hsm]
    exact finrank_Z1_E00
  · rw [← conj_Z1_finrank P, hP]
    exact finrank_Z1_E01

/-- If a matrix `M` has a cyclic vector `v` (`v, M v, M² v` linearly independent),
then `Z1 M = span {1, M, M²}` and `finrank K (Z1 M) = 3`. -/
private lemma Z1_eq_span_of_cyclic {M : Mat3 K} {v : Vec3 K}
    (hcyc : LinearIndependent K (![v, M.mulVec v, (M * M).mulVec v] : Fin 3 → Vec3 K)) :
    Z1 M = Submodule.span K ({1, M, M * M} : Set (Mat3 K)) ∧ Module.finrank K (Z1 M) = 3 := by
  let b := Module.Basis.mk hcyc (by
    have hle : Module.finrank K (Submodule.span K (Set.range ![v, M.mulVec v, (M * M).mulVec v])) = 3 := by
      rw [finrank_span_eq_card hcyc, Fintype.card_fin]
    have htop := Submodule.eq_top_of_finrank_eq (by rw [hle, Module.finrank_fin_fun])
    exact le_of_eq htop.symm)
  have hb0 : b 0 = v := by simp [b]
  have hb1 : b 1 = M.mulVec v := by simp [b]
  have hb2 : b 2 = (M * M).mulVec v := by
    have h2 : (![v, M.mulVec v, (M * M).mulVec v] : Fin 3 → Vec3 K) 2 = (M * M).mulVec v := rfl
    simpa [b] using h2
  have hsp_eq : Z1 M = Submodule.span K ({1, M, M * M} : Set (Mat3 K)) := by
    apply le_antisymm
    · intro Y hY
      let c := b.repr (Y.mulVec v)
      have hYv : Y.mulVec v = (c 0 • 1 + c 1 • M + c 2 • (M * M)).mulVec v := by
        have hsum := (b.sum_repr (Y.mulVec v)).symm
        simp only [Fin.sum_univ_three, hb0, hb1, hb2] at hsum
        rw [hsum]
        simp [c, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      let D := Y - (c 0 • 1 + c 1 • M + c 2 • (M * M))
      have hD_comm : M * D = D * M := by
        dsimp only [D]
        have hY' : M * Y = Y * M := hY
        simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          mul_one, one_mul, hY', mul_assoc]
      have hDv : D.mulVec v = 0 := by
        dsimp only [D]
        rw [Matrix.sub_mulVec, hYv, sub_self]
      have hDMv : D.mulVec (M.mulVec v) = 0 := by
        rw [Matrix.mulVec_mulVec, ← hD_comm, ← Matrix.mulVec_mulVec, hDv, Matrix.mulVec_zero]
      have hDM2v : D.mulVec ((M * M).mulVec v) = 0 := by
        rw [Matrix.mulVec_mulVec, ← mul_assoc, ← hD_comm, mul_assoc, ← hD_comm,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDv, Matrix.mulVec_zero, Matrix.mulVec_zero]
      have hD0 : D = 0 := by
        have hmul : ∀ w : Vec3 K, D.mulVec w = 0 := by
          intro w
          have hw := (b.sum_repr w).symm
          simp only [Fin.sum_univ_three, hb0, hb1, hb2] at hw
          rw [hw, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Matrix.mulVec_smul, hDv, hDMv, hDM2v]
          simp
        ext i j
        have := congrFun (hmul (Pi.single j 1)) i
        simpa [Matrix.mulVec_single] using this
      have hYeq : Y = c 0 • 1 + c 1 • M + c 2 • (M * M) := sub_eq_zero.mp hD0
      rw [hYeq]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [Submodule.span_le]
      rintro X (h | h | h)
      · rw [h]; change M * 1 = 1 * M; simp
      · rw [h]; change M * M = M * M; rfl
      · rw [h]; change M * (M * M) = (M * M) * M; rw [mul_assoc]
  have hliM : LinearIndependent K (![1, M, M * M] : Fin 3 → Mat3 K) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgv := congrArg (fun X : Mat3 K => X.mulVec v) hg
    simp only [Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.zero_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hgv
    exact Fintype.linearIndependent_iff.mp hcyc g (by
      simpa [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using hgv)
  have hdim : Module.finrank K (Z1 M) = 3 := by
    have hset : ({1, M, M * M} : Set (Mat3 K)) = Set.range (![1, M, M * M] : Fin 3 → Mat3 K) := by
      ext X
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    rw [hsp_eq, hset, finrank_span_eq_card hliM, Fintype.card_fin]
  exact ⟨hsp_eq, hdim⟩

/-- A matrix `N` has `finrank (range N.mulVecLin) = 1` iff `N = outer3 u v` with `u ≠ 0, v ≠ 0`. -/
private lemma exists_outer3_of_finrank_range_eq_one {N : Mat3 K}
    (hrk : Module.finrank K (LinearMap.range N.mulVecLin) = 1) :
    ∃ u v : Vec3 K, u ≠ 0 ∧ v ≠ 0 ∧ N = outer3 u v := by
  let b := Module.finBasisOfFinrankEq K (LinearMap.range N.mulVecLin) hrk
  let u : Vec3 K := (b 0).1
  have hu : u ≠ 0 := by
    intro h0
    have := b.linearIndependent.ne_zero 0
    exact this (Subtype.ext h0)
  let v : Vec3 K := fun j => (b.repr ⟨N.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩) 0
  have hN : N = outer3 u v := by
    ext i j
    have hcol : N.mulVec (Pi.single j 1) = v j • u := by
      have hrep := (b.sum_repr ⟨N.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩).symm
      rw [Fin.sum_univ_one] at hrep
      exact congrArg Subtype.val hrep
    have hi := congrFun hcol i
    simpa [outer3, Matrix.mulVec_single, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
  have hv : v ≠ 0 := by
    intro hv0
    have hN0 : N = 0 := by rw [hN, hv0]; exact (outer3_eq_zero_iff u 0).mpr (Or.inr rfl)
    have h0 : N.mulVecLin = 0 := by rw [hN0]; ext w i; simp
    rw [h0, LinearMap.range_zero, finrank_bot] at hrk
    omega
  exact ⟨u, v, hu, hv, hN⟩

private lemma not_isRk1Mod_add_smul_one {M : Mat3 K} (h : ¬ IsRk1Mod M) (c : K) :
    ¬ IsRk1Mod (M + c • 1) := by
  rintro ⟨lam, u, v, hu, hv, heq⟩
  refine h ⟨lam - c, u, v, hu, hv, ?_⟩
  rw [← heq, sub_smul]
  abel

private lemma cyclic_add_smul_one {M : Mat3 K} {v : Vec3 K} (c : K)
    (hcyc : LinearIndependent K (![v, M.mulVec v, (M * M).mulVec v] : Fin 3 → Vec3 K)) :
    LinearIndependent K (![v, (M + c • 1).mulVec v, ((M + c • 1) * (M + c • 1)).mulVec v] : Fin 3 → Vec3 K) := by
  rw [Fintype.linearIndependent_iff] at hcyc ⊢
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hg
  have h1 : (M + c • 1).mulVec v = M.mulVec v + c • v := by
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h2 : ((M + c • 1) * (M + c • 1)).mulVec v =
      (M * M).mulVec v + (2 * c) • M.mulVec v + (c * c) • v := by
    have hm : (M + c • 1) * (M + c • 1) = M * M + (2 * c) • M + (c * c) • (1 : Mat3 K) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [hm]
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [h1, h2] at hg
  have hlin : (g 0 + g 1 * c + g 2 * (c * c)) • v +
      (g 1 + g 2 * (2 * c)) • M.mulVec v + g 2 • (M * M).mulVec v = 0 := by
    rw [← hg]; module
  have h0 := hcyc ![g 0 + g 1 * c + g 2 * (c * c), g 1 + g 2 * (2 * c), g 2] (by
    simpa [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using hlin)
  have hg2 : g 2 = 0 := h0 2
  have hg1 : g 1 = 0 := by have := h0 1; simp [hg2] at this; exact this
  have hg0 : g 0 = 0 := by have := h0 0; simp [hg1, hg2] at this; exact this
  intro i; fin_cases i <;> assumption

/-- Every non-scalar `3 × 3` matrix with `¬ IsRk1Mod M` admits a cyclic vector `v`. -/
private lemma exists_cyclic_of_not_isRk1Mod {M : Mat3 K}
    (hnsc : ∀ c : K, M ≠ c • 1) (hnrk : ¬ IsRk1Mod M) :
    ∃ v : Vec3 K, LinearIndependent K (![v, M.mulVec v, (M * M).mulVec v] : Fin 3 → Vec3 K) := by
  have hrk_ge2 : ∀ lam : K, 2 ≤ Module.finrank K (LinearMap.range (M - lam • 1).mulVecLin) := by
    intro lam
    by_contra hlt
    have hle : Module.finrank K (LinearMap.range (M - lam • 1).mulVecLin) ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · have hbot : LinearMap.range (M - lam • 1).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp h0
      have heq0 : M - lam • 1 = 0 := by
        ext i j
        have hmem : (M - lam • 1).mulVec (Pi.single j 1) ∈ LinearMap.range (M - lam • 1).mulVecLin :=
          ⟨Pi.single j 1, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        have hi := congrFun hmem i
        simpa [Matrix.mulVec_single] using hi
      exact hnsc lam (sub_eq_zero.mp heq0)
    · obtain ⟨u, v, hu, hv, heq⟩ := exists_outer3_of_finrank_range_eq_one h1
      exact hnrk ⟨lam, u, v, hu, hv, heq⟩
  by_cases heig : ∃ (lam : K) (e : Vec3 K), e ≠ 0 ∧ M.mulVec e = lam • e
  · obtain ⟨lam, e1, he1_ne, he1_eig⟩ := heig
    let N : Mat3 K := M - lam • 1
    have hM_eq : M = N + lam • 1 := (sub_add_cancel M (lam • 1)).symm
    suffices hN : ∃ v : Vec3 K,
        LinearIndependent K (![v, N.mulVec v, (N * N).mulVec v] : Fin 3 → Vec3 K) by
      obtain ⟨v, hv⟩ := hN
      exact ⟨v, hM_eq ▸ cyclic_add_smul_one lam hv⟩
    have hNe1 : N.mulVec e1 = 0 := by
      simp [N, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, he1_eig]
    have hker_pos : 1 ≤ Module.finrank K (LinearMap.ker N.mulVecLin) := by
      have hsub : Submodule.span K ({e1} : Set (Vec3 K)) ≤ LinearMap.ker N.mulVecLin := by
        rw [Submodule.span_le, Set.singleton_subset_iff]; exact hNe1
      have h1 : Module.finrank K (Submodule.span K ({e1} : Set (Vec3 K))) = 1 :=
        finrank_span_singleton he1_ne
      exact h1 ▸ Submodule.finrank_mono hsub
    have hrn := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    have him_dim : Module.finrank K (LinearMap.range N.mulVecLin) = 2 := by
      have hge := hrk_ge2 lam
      change 2 ≤ Module.finrank K (LinearMap.range N.mulVecLin) at hge
      omega
    have hker_dim : Module.finrank K (LinearMap.ker N.mulVecLin) = 1 := by omega
    have hker_eq : LinearMap.ker N.mulVecLin = Submodule.span K ({e1} : Set (Vec3 K)) := by
      symm
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hNe1
      · rw [finrank_span_singleton he1_ne, hker_dim]
    by_cases he1_im : e1 ∈ LinearMap.range N.mulVecLin
    · obtain ⟨e2, he2⟩ := he1_im
      change N.mulVec e2 = e1 at he2
      by_cases he2_im : e2 ∈ LinearMap.range N.mulVecLin
      · obtain ⟨e3, he3⟩ := he2_im
        change N.mulVec e3 = e2 at he3
        refine ⟨e3, ?_⟩
        rw [Fintype.linearIndependent_iff]
        intro g hg
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, he3, ← Matrix.mulVec_mulVec, he2] at hg
        have hg0 : g 0 = 0 := by
          have h := congrArg (fun x => N.mulVec (N.mulVec x)) hg
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero,
            he3, he2, hNe1, smul_zero, add_zero] at h
          exact (smul_eq_zero.mp h).resolve_right he1_ne
        have hg1 : g 1 = 0 := by
          have h := congrArg (fun x => N.mulVec x) hg
          simp only [hg0, zero_smul, zero_add, Matrix.mulVec_add, Matrix.mulVec_smul,
            Matrix.mulVec_zero, he2, hNe1, smul_zero, add_zero] at h
          exact (smul_eq_zero.mp h).resolve_right he1_ne
        have hg2 : g 2 = 0 := by
          simp only [hg0, hg1, zero_smul, zero_add] at hg
          exact (smul_eq_zero.mp hg).resolve_right he1_ne
        intro i; fin_cases i <;> assumption
      · -- `e1 ∈ im N`, `e2 ∉ im N`: find `w ∈ im N \ K•e1` and shift to an eigenvector `e3`!
        have hw_ex : ∃ w ∈ LinearMap.range N.mulVecLin, ∀ c : K, w ≠ c • e1 := by
          by_contra hall
          push Not at hall
          have hle : LinearMap.range N.mulVecLin ≤ Submodule.span K ({e1} : Set (Vec3 K)) := by
            intro w hw; obtain ⟨c, rfl⟩ := hall w hw
            exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
          have := Submodule.finrank_mono hle
          rw [him_dim, finrank_span_singleton he1_ne] at this; omega
        obtain ⟨w, hw_im, hw_nlin⟩ := hw_ex
        have hsp_im : Submodule.span K ({e1, w} : Set (Vec3 K)) = LinearMap.range N.mulVecLin := by
          apply Submodule.eq_of_le_of_finrank_eq
          · rw [Submodule.span_le]; rintro x (rfl | rfl)
            · exact ⟨e2, he2⟩
            · exact hw_im
          · rw [him_dim]
            have hli2 : LinearIndependent K (![e1, w] : Fin 2 → Vec3 K) := by
              rw [Fintype.linearIndependent_iff]
              intro g hg
              simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.head_cons, Matrix.tail_cons] at hg
              have hg1 : g 1 = 0 := by
                by_contra h1
                apply hw_nlin (-(g 0 / g 1))
                have : g 1 • w = (-g 0) • e1 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
                calc w = (g 1)⁻¹ • (g 1 • w) := (inv_smul_smul₀ h1 w).symm
                  _ = (g 1)⁻¹ • ((-g 0) • e1) := by rw [this]
                  _ = (-(g 0 / g 1)) • e1 := by rw [smul_smul]; congr 1; ring
              have hg0 : g 0 = 0 := by
                simp only [hg1, zero_smul, add_zero] at hg
                exact (smul_eq_zero.mp hg).resolve_right he1_ne
              intro i; fin_cases i <;> assumption
            have hset : ({e1, w} : Set (Vec3 K)) = Set.range (![e1, w] : Fin 2 → Vec3 K) := by
              ext x
              constructor
              · rintro (rfl | rfl)
                · exact ⟨0, rfl⟩
                · exact ⟨1, rfl⟩
              · rintro ⟨i, rfl⟩; fin_cases i <;> simp
            rw [hset, finrank_span_eq_card hli2, Fintype.card_fin]
        have hNw_im : N.mulVec w ∈ Submodule.span K ({e1, w} : Set (Vec3 K)) := by
          rw [hsp_im]; exact ⟨w, rfl⟩
        rw [Submodule.mem_span_pair] at hNw_im
        obtain ⟨b, a, hNw⟩ := hNw_im
        have ha : a ≠ 0 := by
          intro ha0
          rw [ha0, zero_smul, add_zero] at hNw
          have hker_mem : w - b • e2 ∈ LinearMap.ker N.mulVecLin := by
            change N.mulVec (w - b • e2) = 0
            rw [Matrix.mulVec_sub, Matrix.mulVec_smul, he2, ← hNw, sub_self]
          rw [hker_eq, Submodule.mem_span_singleton] at hker_mem
          obtain ⟨c, hc⟩ := hker_mem
          by_cases hb : b = 0
          · rw [hb, zero_smul, sub_zero] at hc
            exact hw_nlin c hc.symm
          · apply he2_im
            have he2_eq : e2 = b⁻¹ • (w - c • e1) := by
              have : b • e2 = w - c • e1 := by
                calc b • e2 = w - (w - b • e2) := by abel
                  _ = w - c • e1 := by rw [hc]
              calc e2 = b⁻¹ • (b • e2) := (inv_smul_smul₀ hb e2).symm
                _ = b⁻¹ • (w - c • e1) := by rw [this]
            rw [he2_eq]
            exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hw_im (Submodule.smul_mem _ _ ⟨e2, he2⟩))
        let e3 : Vec3 K := w + (b / a) • e1
        have he3_eig : N.mulVec e3 = a • e3 := by
          dsimp only [e3]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, hNe1, smul_zero, add_zero, ← hNw, smul_add, smul_smul]
          rw [mul_div_cancel₀ _ ha, add_comm]
        have he3_im : e3 ∈ LinearMap.range N.mulVecLin :=
          Submodule.add_mem _ hw_im (Submodule.smul_mem _ _ ⟨e2, he2⟩)
        have he3_nlin : ∀ c : K, e3 ≠ c • e1 := by
          intro c hc
          apply hw_nlin (c - b / a)
          dsimp only [e3] at hc
          rw [sub_smul]
          calc w = (w + (b / a) • e1) - (b / a) • e1 := by abel
            _ = c • e1 - (b / a) • e1 := by rw [hc]
        refine ⟨e2 + e3, ?_⟩
        have hNv : N.mulVec (e2 + e3) = e1 + a • e3 := by
          rw [Matrix.mulVec_add, he2, he3_eig]
        have hN2v : (N * N).mulVec (e2 + e3) = (a * a) • e3 := by
          rw [← Matrix.mulVec_mulVec, hNv, Matrix.mulVec_add, hNe1, zero_add,
            Matrix.mulVec_smul, he3_eig, smul_smul]
        rw [Fintype.linearIndependent_iff]
        intro g hg
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hNv, hN2v] at hg
        have hg0 : g 0 = 0 := by
          by_contra h0
          apply he2_im
          have he2_eq : e2 = (g 0)⁻¹ • (-(g 1 • e1 + (g 0 + g 1 * a + g 2 * (a * a)) • e3)) := by
            have hsum : g 0 • e2 + (g 1 • e1 + (g 0 + g 1 * a + g 2 * (a * a)) • e3) = 0 := by
              rw [← hg]; module
            have : g 0 • e2 = -(g 1 • e1 + (g 0 + g 1 * a + g 2 * (a * a)) • e3) :=
              eq_neg_of_add_eq_zero_left hsum
            calc e2 = (g 0)⁻¹ • (g 0 • e2) := (inv_smul_smul₀ h0 e2).symm
              _ = _ := by rw [this]
          rw [he2_eq]
          exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ ⟨e2, he2⟩) (Submodule.smul_mem _ _ he3_im)))
        simp only [hg0, zero_smul, zero_add] at hg
        have hg1 : g 1 = 0 := by
          by_contra h1
          have hcoef : g 1 • e1 + (g 1 * a + g 2 * (a * a)) • e3 = 0 := by
            rw [← hg]; module
          by_cases hc : g 1 * a + g 2 * (a * a) = 0
          · rw [hc, zero_smul, add_zero] at hcoef
            exact h1 ((smul_eq_zero.mp hcoef).resolve_right he1_ne)
          · apply he3_nlin (-(g 1 / (g 1 * a + g 2 * (a * a))))
            have : (g 1 * a + g 2 * (a * a)) • e3 = (-g 1) • e1 := by
              rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hcoef
            calc e3 = (g 1 * a + g 2 * (a * a))⁻¹ • ((g 1 * a + g 2 * (a * a)) • e3) :=
                (inv_smul_smul₀ hc e3).symm
              _ = (g 1 * a + g 2 * (a * a))⁻¹ • ((-g 1) • e1) := by rw [this]
              _ = _ := by rw [smul_smul]; congr 1; ring
        have hg2 : g 2 = 0 := by
          simp only [hg1, zero_smul, zero_add] at hg
          have he3_ne : e3 ≠ 0 := fun h0 => he3_nlin 0 (by simpa using h0)
          have h0 : g 2 * (a * a) = 0 := (smul_eq_zero.mp (by rwa [smul_smul] at hg)).resolve_right he3_ne
          exact (mul_eq_zero.mp h0).resolve_right (mul_ne_zero ha ha)
        intro i; fin_cases i <;> assumption
    · -- `e1 ∉ im N`: `N` is injective on `im N`, and not scalar on `im N`, so `∃ w ∈ im N` with `w, N w` lin indep!
      have hN_inj_im : ∀ x ∈ LinearMap.range N.mulVecLin, N.mulVec x = 0 → x = 0 := by
        intro x hx hNx
        have hmem : x ∈ LinearMap.ker N.mulVecLin := hNx
        rw [hker_eq, Submodule.mem_span_singleton] at hmem
        obtain ⟨c, rfl⟩ := hmem
        by_cases hc : c = 0
        · simp [hc]
        · exfalso; apply he1_im
          have : e1 = c⁻¹ • (c • e1) := (inv_smul_smul₀ hc e1).symm
          rw [this]; exact Submodule.smul_mem _ _ hx
      have hw_ex : ∃ w ∈ LinearMap.range N.mulVecLin, ∀ c : K, N.mulVec w ≠ c • w := by
        by_contra hall
        push Not at hall
        let b := Module.finBasisOfFinrankEq K (LinearMap.range N.mulVecLin) him_dim
        let u1 : Vec3 K := (b 0).1
        let u2 : Vec3 K := (b 1).1
        obtain ⟨a1, ha1⟩ := hall u1 (b 0).2
        obtain ⟨a2, ha2⟩ := hall u2 (b 1).2
        obtain ⟨a3, ha3⟩ := hall (u1 + u2) (Submodule.add_mem _ (b 0).2 (b 1).2)
        have hli_u : LinearIndependent K (![u1, u2] : Fin 2 → Vec3 K) := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have hsub : g 0 • b 0 + g 1 • b 1 = 0 := Subtype.ext (by simpa [Fin.sum_univ_two] using hg)
          exact Fintype.linearIndependent_iff.mp b.linearIndependent g (by simpa [Fin.sum_univ_two] using hsub)
        have heq12 : (a1 - a3) • u1 + (a2 - a3) • u2 = 0 := by
          rw [Matrix.mulVec_add, ha1, ha2, smul_add] at ha3
          rw [sub_smul, sub_smul]
          calc a1 • u1 - a3 • u1 + (a2 • u2 - a3 • u2)
              = (a1 • u1 + a2 • u2) - (a3 • u1 + a3 • u2) := by abel
            _ = 0 := sub_eq_zero.mpr ha3
        have h13 : a1 = a3 := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli_u ![a1 - a3, a2 - a3]
          (by simpa [Fin.sum_univ_two] using heq12) 0)
        have h23 : a2 = a3 := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli_u ![a1 - a3, a2 - a3]
          (by simpa [Fin.sum_univ_two] using heq12) 1)
        -- Then `N - a3 • 1 = M - (lam + a3) • 1` vanishes on all of `im N` (`dim = 2`), so `rk ≤ 1`!
        have hker_le : LinearMap.range N.mulVecLin ≤ LinearMap.ker (M - (lam + a3) • 1).mulVecLin := by
          intro x hx
          have hrep := (b.sum_repr ⟨x, hx⟩).symm
          rw [Fin.sum_univ_two] at hrep
          have hx_eq : x = (b.repr ⟨x, hx⟩ 0) • u1 + (b.repr ⟨x, hx⟩ 1) • u2 :=
            congrArg Subtype.val hrep
          have hMsub : M - (lam + a3) • 1 = N - a3 • 1 := by
            dsimp only [N]; rw [add_smul]; abel
          change (M - (lam + a3) • 1).mulVec x = 0
          rw [hMsub, hx_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ha1, ha2, h13, h23,
            smul_add, smul_smul, smul_smul, mul_comm _ a3, mul_comm _ a3, ← smul_smul, ← smul_smul, sub_self]
        have hker2 : 2 ≤ Module.finrank K (LinearMap.ker (M - (lam + a3) • 1).mulVecLin) :=
          him_dim ▸ Submodule.finrank_mono hker_le
        have hrn2 := LinearMap.finrank_range_add_finrank_ker (M - (lam + a3) • 1).mulVecLin
        rw [Module.finrank_fin_fun] at hrn2
        have := hrk_ge2 (lam + a3)
        omega
      obtain ⟨w, hw_im, hw_neig⟩ := hw_ex
      refine ⟨e1 + w, ?_⟩
      have hNv : N.mulVec (e1 + w) = N.mulVec w := by rw [Matrix.mulVec_add, hNe1, zero_add]
      have hN2v : (N * N).mulVec (e1 + w) = N.mulVec (N.mulVec w) := by
        rw [← Matrix.mulVec_mulVec, hNv]
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, hNv, hN2v] at hg
      have hg0 : g 0 = 0 := by
        by_contra h0
        apply he1_im
        have he1_eq : e1 = (g 0)⁻¹ • (-(g 0 • w + g 1 • N.mulVec w + g 2 • N.mulVec (N.mulVec w))) := by
          have hsum : g 0 • e1 + (g 0 • w + g 1 • N.mulVec w + g 2 • N.mulVec (N.mulVec w)) = 0 := by
            simp only [smul_add] at hg ⊢; rw [← hg]; abel
          have : g 0 • e1 = -(g 0 • w + g 1 • N.mulVec w + g 2 • N.mulVec (N.mulVec w)) :=
            eq_neg_of_add_eq_zero_left hsum
          calc e1 = (g 0)⁻¹ • (g 0 • e1) := (inv_smul_smul₀ h0 e1).symm
            _ = _ := by rw [this]
        rw [he1_eq]
        exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ hw_im) (Submodule.smul_mem _ _ ⟨w, rfl⟩))
          (Submodule.smul_mem _ _ ⟨N.mulVec w, rfl⟩)))
      simp only [hg0, zero_smul, zero_add] at hg
      have hcomb_ker : N.mulVec (g 1 • w + g 2 • N.mulVec w) = 0 := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; exact hg
      have hcomb_im : g 1 • w + g 2 • N.mulVec w ∈ LinearMap.range N.mulVecLin :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ hw_im) (Submodule.smul_mem _ _ ⟨w, rfl⟩)
      have hcomb0 : g 1 • w + g 2 • N.mulVec w = 0 := hN_inj_im _ hcomb_im hcomb_ker
      have hg2 : g 2 = 0 := by
        by_contra h2
        apply hw_neig (-(g 1 / g 2))
        have : g 2 • N.mulVec w = (-g 1) • w := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hcomb0
        calc N.mulVec w = (g 2)⁻¹ • (g 2 • N.mulVec w) := (inv_smul_smul₀ h2 _).symm
          _ = (g 2)⁻¹ • ((-g 1) • w) := by rw [this]
          _ = _ := by rw [smul_smul]; congr 1; ring
      have hg1 : g 1 = 0 := by
        simp only [hg2, zero_smul, add_zero] at hcomb0
        have hw0 : w ≠ 0 := fun h => hw_neig 0 (by simp [h])
        exact (smul_eq_zero.mp hcomb0).resolve_right hw0
      intro i; fin_cases i <;> assumption
  · -- Case A: `M` has NO eigenvalue in `K`. Any nonzero `v` is cyclic!
    push Not at heig
    let v : Vec3 K := ![1, 0, 0]
    have hv_ne : v ≠ 0 := by intro h; have := congrFun h 0; simp [v] at this
    refine ⟨v, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hg
    have hli2 : LinearIndependent K (![v, M.mulVec v] : Fin 2 → Vec3 K) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have hc1 : c 1 = 0 := by
        by_contra h1
        apply heig (-(c 0 / c 1)) v hv_ne
        have : c 1 • M.mulVec v = (-c 0) • v := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hc
        calc M.mulVec v = (c 1)⁻¹ • (c 1 • M.mulVec v) := (inv_smul_smul₀ h1 _).symm
          _ = (c 1)⁻¹ • ((-c 0) • v) := by rw [this]
          _ = _ := by rw [smul_smul]; congr 1; ring
      have hc0 : c 0 = 0 := by
        simp only [hc1, zero_smul, add_zero] at hc
        exact (smul_eq_zero.mp hc).resolve_right hv_ne
      intro i; fin_cases i <;> assumption
    have hg2 : g 2 = 0 := by
      by_contra h2
      -- `W = span {v, M v}` is 2-dimensional and `M`-invariant, so `W^⊥` gives a left eigenvector of `M`!
      let φ : Vec3 K →ₗ[K] (Fin 2 → K) :=
        { toFun := fun η => ![dotProduct η v, dotProduct η (M.mulVec v)]
          map_add' := fun x y => by ext i; fin_cases i <;> simp [add_dotProduct]
          map_smul' := fun c x => by ext i; fin_cases i <;> simp [smul_dotProduct] }
      have hker_pos : 1 ≤ Module.finrank K (LinearMap.ker φ) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        rw [Module.finrank_fin_fun] at hrn
        have hle : Module.finrank K (LinearMap.range φ) ≤ 2 := by
          calc Module.finrank K (LinearMap.range φ) ≤ Module.finrank K (Fin 2 → K) := Submodule.finrank_le _
            _ = 2 := Module.finrank_fin_fun K
        omega
      have hne_bot : LinearMap.ker φ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hker_pos; omega
      obtain ⟨η, hη_ker, hη_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hηv : dotProduct η v = 0 := congrFun hη_ker 0
      have hηMv : dotProduct η (M.mulVec v) = 0 := congrFun hη_ker 1
      have hM2v : (M * M).mulVec v = (-(g 0 / g 2)) • v + (-(g 1 / g 2)) • M.mulVec v := by
        have : g 2 • (M * M).mulVec v = -(g 0 • v + g 1 • M.mulVec v) :=
          eq_neg_of_add_eq_zero_right hg
        calc (M * M).mulVec v = (g 2)⁻¹ • (g 2 • (M * M).mulVec v) := (inv_smul_smul₀ h2 _).symm
          _ = (g 2)⁻¹ • (-(g 0 • v + g 1 • M.mulVec v)) := by rw [this]
          _ = _ := by rw [smul_neg, smul_add, neg_add, smul_smul, smul_smul, neg_smul, neg_smul]; congr 2 <;> ring
      have hdotT : ∀ w : Vec3 K, dotProduct (Mᵀ.mulVec η) w = dotProduct η (M.mulVec w) := by
        intro w; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
      have hMT_ker : Mᵀ.mulVec η ∈ LinearMap.ker φ := by
        ext i; fin_cases i
        · change dotProduct (Mᵀ.mulVec η) v = 0
          rw [hdotT, hηMv]
        · change dotProduct (Mᵀ.mulVec η) (M.mulVec v) = 0
          rw [hdotT, Matrix.mulVec_mulVec, hM2v,
            dotProduct_add, dotProduct_smul, dotProduct_smul, hηv, hηMv]
          simp
      -- Since `dim ker φ = 1`, `Mᵀ η = lam • η`!
      have hker_dim1 : Module.finrank K (LinearMap.ker φ) = 1 := by
        have hsurj : LinearMap.range φ = ⊤ := by
          rw [Submodule.eq_top_iff']
          intro target
          let b2 := Module.Basis.span hli2
          have hfin : ∃ f : Vec3 K →ₗ[K] K, f v = target 0 ∧ f (M.mulVec v) = target 1 := by
            let f0 : Submodule.span K (Set.range (![v, M.mulVec v] : Fin 2 → Vec3 K)) →ₗ[K] K :=
              b2.constr K target
            obtain ⟨f, hf⟩ := f0.exists_extend
            refine ⟨f, ?_, ?_⟩
            · have hv0 : f (b2 0).1 = target 0 := by
                have := congrArg (fun g => g (b2 0)) hf
                simpa [f0] using this
              simpa [b2] using hv0
            · have hv1 : f (b2 1).1 = target 1 := by
                have := congrArg (fun g => g (b2 1)) hf
                simpa [f0] using this
              simpa [b2] using hv1
          obtain ⟨f, hf0, hf1⟩ := hfin
          refine ⟨fun i => f (Pi.single i 1), ?_⟩
          have hf_dot : ∀ w : Vec3 K, dotProduct (fun i => f (Pi.single i 1)) w = f w := by
            intro w
            have hw : w = ∑ i : Fin 3, w i • Pi.single i (1 : K) := by
              ext j; simp [Pi.single_apply]
            conv_rhs => rw [hw]
            simp [dotProduct, Fin.sum_univ_three, map_add, map_smul, mul_comm]
          ext i; fin_cases i
          · simpa [φ, hf_dot] using hf0
          · simpa [φ, hf_dot] using hf1
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
        omega
      have hker_sp : LinearMap.ker φ = Submodule.span K ({η} : Set (Vec3 K)) := by
        symm
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hη_ker
        · rw [finrank_span_singleton hη_ne, hker_dim1]
      rw [hker_sp, Submodule.mem_span_singleton] at hMT_ker
      obtain ⟨lam, hlam⟩ := hMT_ker
      have hdetT : (Mᵀ - lam • 1).det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mp ⟨η, hη_ne, by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hlam, sub_self]⟩
      have hdetM : (M - lam • 1).det = 0 := by
        rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
        exact hdetT
      obtain ⟨e, he_ne, he_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetM
      exact heig lam e he_ne (sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using he_zero))
    simp only [hg2, zero_smul, add_zero] at hg
    have hg01 := Fintype.linearIndependent_iff.mp hli2 ![g 0, g 1] (by simpa [Fin.sum_univ_two] using hg)
    intro i; fin_cases i
    · exact hg01 0
    · exact hg01 1
    · exact hg2

private lemma Z1_of_regular {M : Mat3 K} (hnsc : ∀ c : K, M ≠ c • 1) (hnrk : ¬ IsRk1Mod M) :
    Z1 M = Submodule.span K ({1, M, M * M} : Set (Mat3 K)) ∧ Module.finrank K (Z1 M) = 3 := by
  obtain ⟨v, hv⟩ := exists_cyclic_of_not_isRk1Mod hnsc hnrk
  exact Z1_eq_span_of_cyclic hv

/-- A rank-1-mod-1 matrix `M` has `1, M, M²` linearly dependent. -/
private lemma quad_dep_of_isRk1Mod {M : Mat3 K} (h : IsRk1Mod M) :
    ∃ a b : K, M * M = a • M + b • 1 := by
  obtain ⟨lam, u, v, -, -, heq⟩ := h
  have hM : M = outer3 u v + lam • 1 := eq_add_of_sub_eq heq
  let μ := dotProduct v u
  refine ⟨μ + 2 * lam, -(lam * lam + μ * lam), ?_⟩
  have hsq : outer3 u v * outer3 u v = μ • outer3 u v := outer3_mul_outer3 u v u v
  rw [hM]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hsq]
  module

/-- Conversely, if `1, M, M²` are linearly dependent and `M` is non-scalar, then `IsRk1Mod M`. -/
private lemma isRk1Mod_of_quad_dep {M : Mat3 K} (hnsc : ∀ c : K, M ≠ c • 1)
    (hdep : ∃ a b : K, M * M = a • M + b • 1) : IsRk1Mod M := by
  by_contra hnrk
  obtain ⟨v, hv⟩ := exists_cyclic_of_not_isRk1Mod hnsc hnrk
  obtain ⟨a, b, hMM⟩ := hdep
  have h0 := Fintype.linearIndependent_iff.mp hv ![b, a, -1] (by
    rw [Fin.sum_univ_three]
    change b • v + a • M.mulVec v + (-1 : K) • (M * M).mulVec v = 0
    rw [hMM, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    module)
  have : (-1 : K) = 0 := h0 2
  exact one_ne_zero (neg_eq_zero.mp this)

end SingleMatrixClassification

section TwoPlaneDimensions

variable {K : Type*} [Field K]

/-- Column-star predicate: `A` and `B` are rank-1-mod-scalar with a shared column vector `u` and
linearly independent row vectors `v1, v2`. -/
private def IsColStar (A B : Mat3 K) : Prop :=
  ∃ (u v1 v2 : Vec3 K), u ≠ 0 ∧ LinearIndependent K (![v1, v2] : Fin 2 → Vec3 K) ∧
    (∃ l1 : K, A - l1 • 1 = outer3 u v1) ∧ (∃ l2 : K, B - l2 • 1 = outer3 u v2)

private def IsRowStar (A B : Mat3 K) : Prop :=
  IsColStar Aᵀ Bᵀ

private def IsStar (A B : Mat3 K) : Prop :=
  IsColStar A B ∨ IsRowStar A B

private lemma isColStar_add_smul_one {A B : Mat3 K} (h : IsColStar A B) (s t : K) :
    IsColStar (A + s • 1) (B + t • 1) := by
  obtain ⟨u, v1, v2, hu, hli, ⟨l1, h1⟩, ⟨l2, h2⟩⟩ := h
  refine ⟨u, v1, v2, hu, hli, ⟨l1 + s, ?_⟩, ⟨l2 + t, ?_⟩⟩
  · rw [← h1]; module
  · rw [← h2]; module

private lemma isRowStar_add_smul_one {A B : Mat3 K} (h : IsRowStar A B) (s t : K) :
    IsRowStar (A + s • 1) (B + t • 1) := by
  simpa [IsRowStar, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one] using
    isColStar_add_smul_one h s t

private lemma isStar_add_smul_one {A B : Mat3 K} (h : IsStar A B) (s t : K) :
    IsStar (A + s • 1) (B + t • 1) :=
  h.elim (fun hc => Or.inl (isColStar_add_smul_one hc s t))
    (fun hr => Or.inr (isRowStar_add_smul_one hr s t))

private lemma isColStar_conj {P : (Mat3 K)ˣ} {A B : Mat3 K} (h : IsColStar A B) :
    IsColStar (conjEquiv P A) (conjEquiv P B) := by
  obtain ⟨u, v1, v2, hu, hli, ⟨l1, h1⟩, ⟨l2, h2⟩⟩ := h
  let u' : Vec3 K := P.val.mulVec u
  let v1' : Vec3 K := (P⁻¹.val)ᵀ.mulVec v1
  let v2' : Vec3 K := (P⁻¹.val)ᵀ.mulVec v2
  have houter : ∀ v : Vec3 K, conjEquiv P (outer3 u v) = outer3 u' ((P⁻¹.val)ᵀ.mulVec v) := by
    intro v
    ext i j
    simp only [conjEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, outer3, u',
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.transpose_apply,
      Fin.sum_univ_three]
    ring
  have hu' : u' ≠ 0 := by
    intro h0
    have : u = 0 := by
      calc u = (P⁻¹.val * P.val).mulVec u := by rw [Units.inv_mul, Matrix.one_mulVec]
        _ = P⁻¹.val.mulVec u' := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    exact hu this
  have hli' : LinearIndependent K (![v1', v2'] : Fin 2 → Vec3 K) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg
    apply hli g
    have hmul := congrArg (fun w => P.valᵀ.mulVec w) hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_zero, v1', v2', Matrix.mulVec_mulVec,
      ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one, Matrix.one_mulVec] at hmul
    simpa [Fin.sum_univ_two] using hmul
  have hconj1 : conjEquiv P (1 : Mat3 K) = 1 := by
    simp [conjEquiv]
  refine ⟨u', v1', v2', hu', hli', ⟨l1, ?_⟩, ⟨l2, ?_⟩⟩
  · rw [← houter v1, ← h1, map_sub, map_smul, hconj1]
  · rw [← houter v2, ← h2, map_sub, map_smul, hconj1]

private lemma isStar_conj {P : (Mat3 K)ˣ} {A B : Mat3 K} (h : IsStar A B) :
    IsStar (conjEquiv P A) (conjEquiv P B) := by
  rcases h with hc | hr
  · exact Or.inl (isColStar_conj hc)
  · right
    let PT : (Mat3 K)ˣ :=
      { val := P⁻¹.valᵀ
        inv := P.valᵀ
        val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
        inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
    have hT : ∀ M : Mat3 K, (conjEquiv P M)ᵀ = conjEquiv PT Mᵀ := by
      intro M
      simp [conjEquiv, PT, Matrix.transpose_mul, mul_assoc]
    rw [IsRowStar, hT, hT]
    exact isColStar_conj hr

private lemma isColStar_gl2 {a b c d : K} (hΔ : a * d - b * c ≠ 0) {A B : Mat3 K}
    (h : IsColStar A B) : IsColStar (a • A + b • B) (c • A + d • B) := by
  obtain ⟨u, v1, v2, hu, hli, ⟨l1, h1⟩, ⟨l2, h2⟩⟩ := h
  have houter_lin : ∀ p q : K, p • outer3 u v1 + q • outer3 u v2 = outer3 u (p • v1 + q • v2) := by
    intro p q; ext i j; simp [outer3]; ring
  have hli' : LinearIndependent K (![a • v1 + b • v2, c • v1 + d • v2] : Fin 2 → Vec3 K) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hsum : (g 0 * a + g 1 * c) • v1 + (g 0 * b + g 1 * d) • v2 = 0 := by
      rw [← hg]; module
    have h01 := hli ![g 0 * a + g 1 * c, g 0 * b + g 1 * d] (by simpa [Fin.sum_univ_two] using hsum)
    have he1 : g 0 * a + g 1 * c = 0 := h01 0
    have he2 : g 0 * b + g 1 * d = 0 := h01 1
    have hg0 : g 0 = 0 := by
      have : g 0 * (a * d - b * c) = d * (g 0 * a + g 1 * c) - c * (g 0 * b + g 1 * d) := by ring
      rw [he1, he2, mul_zero, mul_zero, sub_self] at this
      exact (mul_eq_zero.mp this).resolve_right hΔ
    have hg1 : g 1 = 0 := by
      have : g 1 * (a * d - b * c) = a * (g 0 * b + g 1 * d) - b * (g 0 * a + g 1 * c) := by ring
      rw [he1, he2, mul_zero, mul_zero, sub_self] at this
      exact (mul_eq_zero.mp this).resolve_right hΔ
    intro i; fin_cases i <;> assumption
  refine ⟨u, a • v1 + b • v2, c • v1 + d • v2, hu, hli', ⟨a * l1 + b * l2, ?_⟩, ⟨c * l1 + d * l2, ?_⟩⟩
  · rw [← houter_lin a b, ← h1, ← h2]; module
  · rw [← houter_lin c d, ← h1, ← h2]; module

private lemma isStar_gl2 {a b c d : K} (hΔ : a * d - b * c ≠ 0) {A B : Mat3 K}
    (h : IsStar A B) : IsStar (a • A + b • B) (c • A + d • B) := by
  rcases h with hc | hr
  · exact Or.inl (isColStar_gl2 hΔ hc)
  · right
    simpa [IsRowStar, Matrix.transpose_add, Matrix.transpose_smul] using isColStar_gl2 hΔ hr

/-- Concrete fiber dimensions for the three normal forms `(E01, E02)`, `(E00, E01)`, `(E00, E11)`. -/
private lemma dDim_E01_E02 : dDim (E3 (K := K) 0 1) (E3 (K := K) 0 2) = 8 := by
  let e : Wsub (E3 (K := K) 0 1) (E3 (K := K) 0 2) ≃ₗ[K] (Fin 8 → K) :=
    { toFun := fun Y => ![Y.1.1 0 0, Y.1.1 0 1, Y.1.1 0 2, Y.1.1 2 2,
                          Y.1.2 0 0, Y.1.2 0 1, Y.1.2 0 2, Y.1.2 1 1]
      invFun := fun v =>
        ⟨(Matrix.of ![![v 0, v 1, v 2], ![0, v 0, 0], ![0, v 4 - v 7, v 3]],
          Matrix.of ![![v 4, v 5, v 6], ![0, v 7, v 0 - v 3], ![0, 0, v 4]]), by
          refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
            simp [E3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail] <;> ring⟩
      map_add' := by rintro ⟨⟨C1, D1⟩, _⟩ ⟨⟨C2, D2⟩, _⟩; ext i; fin_cases i <;> rfl
      map_smul' := by rintro r ⟨⟨C, D⟩, _⟩; ext i; fin_cases i <;> rfl
      left_inv := by
        rintro ⟨⟨C, D⟩, h1, h2, h3⟩
        apply Subtype.ext; apply Prod.ext
        · have hc10 : C 1 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h1 0) 0
          have hc11 : C 1 1 = C 0 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h1 0) 1
          have hc12 : C 1 2 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h1 0) 2
          have hc20 : C 2 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun h1 2) 1).symm
          have hc21 : C 2 1 = D 0 0 - D 1 1 := by
            have := congrFun (congrFun h3 0) 1
            simp [E3, Matrix.mul_apply, Fin.sum_univ_three] at this
            linear_combination this
          ext i j; fin_cases i <;> fin_cases j <;> simp [hc10, hc11, hc12, hc20, hc21]
        · have hd20 : D 2 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h2 0) 0
          have hd21 : D 2 1 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h2 0) 1
          have hd22 : D 2 2 = D 0 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h2 0) 2
          have hd10 : D 1 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun h2 1) 2).symm
          have hd12 : D 1 2 = C 0 0 - C 2 2 := by
            have := congrFun (congrFun h3 0) 2
            simp [E3, Matrix.mul_apply, Fin.sum_univ_three] at this
            linear_combination this
          ext i j; fin_cases i <;> fin_cases j <;> simp [hd20, hd21, hd22, hd10, hd12]
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  rw [dDim, e.finrank_eq, Module.finrank_fin_fun]

private lemma dDim_E00_E01 : dDim (E3 (K := K) 0 0) (E3 (K := K) 0 1) = 8 := by
  let e : Wsub (E3 (K := K) 0 0) (E3 (K := K) 0 1) ≃ₗ[K] (Fin 8 → K) :=
    { toFun := fun Y => ![Y.1.1 0 0, Y.1.1 1 1, Y.1.1 1 2, Y.1.1 2 1,
                          Y.1.1 2 2, Y.1.2 0 0, Y.1.2 2 1, Y.1.2 2 2]
      invFun := fun v =>
        ⟨(Matrix.of ![![v 0, 0, 0], ![0, v 1, v 2], ![0, v 3, v 4]],
          Matrix.of ![![v 5, v 0 - v 1, -v 2], ![0, v 5, 0], ![0, v 6, v 7]]), by
          refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
            simp [E3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail] <;> ring⟩
      map_add' := by rintro ⟨⟨C1, D1⟩, _⟩ ⟨⟨C2, D2⟩, _⟩; ext i; fin_cases i <;> rfl
      map_smul' := by rintro r ⟨⟨C, D⟩, _⟩; ext i; fin_cases i <;> rfl
      left_inv := by
        rintro ⟨⟨C, D⟩, h1, h2, h3⟩
        apply Subtype.ext; apply Prod.ext
        · have hc01 : C 0 1 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h1 0) 1
          have hc02 : C 0 2 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h1 0) 2
          have hc10 : C 1 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun h1 1) 0).symm
          have hc20 : C 2 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun h1 2) 0).symm
          ext i j; fin_cases i <;> fin_cases j <;> simp [hc01, hc02, hc10, hc20]
        · have hd10 : D 1 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h2 0) 0
          have hd11 : D 1 1 = D 0 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h2 0) 1
          have hd12 : D 1 2 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h2 0) 2
          have hd20 : D 2 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun h2 2) 1).symm
          have hd01 : D 0 1 = C 0 0 - C 1 1 := by
            have := congrFun (congrFun h3 0) 1
            simp [E3, Matrix.mul_apply, Fin.sum_univ_three] at this
            linear_combination this
          have hd02 : D 0 2 = -C 1 2 := by
            have := congrFun (congrFun h3 0) 2
            simp [E3, Matrix.mul_apply, Fin.sum_univ_three] at this
            linear_combination this
          ext i j; fin_cases i <;> fin_cases j <;> simp [hd10, hd11, hd12, hd20, hd01, hd02]
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  rw [dDim, e.finrank_eq, Module.finrank_fin_fun]

private lemma dDim_E00_E11 : dDim (E3 (K := K) 0 0) (E3 (K := K) 1 1) = 6 := by
  let e : Wsub (E3 (K := K) 0 0) (E3 (K := K) 1 1) ≃ₗ[K] (Fin 6 → K) :=
    { toFun := fun Y => ![Y.1.1 0 0, Y.1.1 1 1, Y.1.1 2 2, Y.1.2 0 0, Y.1.2 1 1, Y.1.2 2 2]
      invFun := fun v =>
        ⟨(Matrix.of ![![v 0, 0, 0], ![0, v 1, 0], ![0, 0, v 2]],
          Matrix.of ![![v 3, 0, 0], ![0, v 4, 0], ![0, 0, v 5]]), by
          refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
            simp [E3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]⟩
      map_add' := by rintro ⟨⟨C1, D1⟩, _⟩ ⟨⟨C2, D2⟩, _⟩; ext i; fin_cases i <;> rfl
      map_smul' := by rintro r ⟨⟨C, D⟩, _⟩; ext i; fin_cases i <;> rfl
      left_inv := by
        rintro ⟨⟨C, D⟩, h1, h2, h3⟩
        apply Subtype.ext; apply Prod.ext
        · have hc01 : C 0 1 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h1 0) 1
          have hc02 : C 0 2 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h1 0) 2
          have hc10 : C 1 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun h1 1) 0).symm
          have hc20 : C 2 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun h1 2) 0).symm
          have hc12 : C 1 2 = 0 := by
            have := congrFun (congrFun h3 1) 2
            simp [E3, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
          have hc21 : C 2 1 = 0 := by
            have := congrFun (congrFun h3 2) 1
            simp [E3, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this.symm
          ext i j; fin_cases i <;> fin_cases j <;> simp [hc01, hc02, hc10, hc20, hc12, hc21]
        · have hd01 : D 0 1 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun h2 0) 1).symm
          have hd10 : D 1 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h2 1) 0
          have hd12 : D 1 2 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h2 1) 2
          have hd21 : D 2 1 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun h2 2) 1).symm
          have hd02 : D 0 2 = 0 := by
            have := congrFun (congrFun h3 0) 2
            simp [E3, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
          have hd20 : D 2 0 = 0 := by
            have := congrFun (congrFun h3 2) 0
            simp [E3, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
          ext i j; fin_cases i <;> fin_cases j <;> simp [hd01, hd10, hd12, hd21, hd02, hd20]
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  rw [dDim, e.finrank_eq, Module.finrank_fin_fun]

/-- Linearly independent pair `(v1, v2)` in `K³` admits dual vectors `w1, w2` with
`v1·w1 = 1, v1·w2 = 0, v2·w1 = 0, v2·w2 = 1`, and a nonzero `w0 ∈ ker v1 ∩ ker v2`. -/
private lemma dual_pair_of_linIndep {v1 v2 : Vec3 K}
    (hli : LinearIndependent K (![v1, v2] : Fin 2 → Vec3 K)) :
    ∃ (w0 w1 w2 : Vec3 K), w0 ≠ 0 ∧
      dotProduct v1 w0 = 0 ∧ dotProduct v2 w0 = 0 ∧
      dotProduct v1 w1 = 1 ∧ dotProduct v2 w1 = 0 ∧
      dotProduct v1 w2 = 0 ∧ dotProduct v2 w2 = 1 := by
  let φ : Vec3 K →ₗ[K] (Fin 2 → K) :=
    { toFun := fun w => ![dotProduct v1 w, dotProduct v2 w]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [dotProduct_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [dotProduct_smul] }
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro target
    let b2 := Module.Basis.span hli
    let f0 : Submodule.span K (Set.range (![v1, v2] : Fin 2 → Vec3 K)) →ₗ[K] K := b2.constr K target
    obtain ⟨f, hf⟩ := f0.exists_extend
    refine ⟨fun i => f (Pi.single i 1), ?_⟩
    have hf_dot : ∀ v : Vec3 K, dotProduct v (fun i => f (Pi.single i 1)) = f v := by
      intro v
      have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : K) := by ext j; simp [Pi.single_apply]
      conv_rhs => rw [hv]
      simp [dotProduct, Fin.sum_univ_three, map_add, map_smul]
    ext i; fin_cases i
    · have h0 : f (b2 0).1 = target 0 := by simpa [f0] using congrArg (fun g => g (b2 0)) hf
      simpa [φ, hf_dot, b2] using h0
    · have h1 : f (b2 1).1 = target 1 := by simpa [f0] using congrArg (fun g => g (b2 1)) hf
      simpa [φ, hf_dot, b2] using h1
  have hker_dim : Module.finrank K (LinearMap.ker φ) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    omega
  have hker_ne : LinearMap.ker φ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hker_dim; omega
  obtain ⟨w0, hw0_ker, hw0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hw1_ex : (![1, 0] : Fin 2 → K) ∈ LinearMap.range φ := by rw [hsurj]; trivial
  have hw2_ex : (![0, 1] : Fin 2 → K) ∈ LinearMap.range φ := by rw [hsurj]; trivial
  obtain ⟨w1, hw1⟩ := hw1_ex
  obtain ⟨w2, hw2⟩ := hw2_ex
  exact ⟨w0, w1, w2, hw0_ne, congrFun hw0_ker 0, congrFun hw0_ker 1,
    congrFun hw1 0, congrFun hw1 1, congrFun hw2 0, congrFun hw2 1⟩

/-- Theorem 3.1: Every rank-1 star has `dDim A B = 8` and `zDim A B = 3`. -/
private lemma dDim_of_isColStar {A B : Mat3 K} (h : IsColStar A B) : dDim A B = 8 := by
  obtain ⟨u, v1, v2, hu, hli, ⟨l1, h1⟩, ⟨l2, h2⟩⟩ := h
  have hA : A = outer3 u v1 + l1 • 1 := eq_add_of_sub_eq h1
  have hB : B = outer3 u v2 + l2 • 1 := eq_add_of_sub_eq h2
  rw [hA, hB, dDim_add_smul_one]
  obtain ⟨w0, w1, w2, hw0_ne, hv1w0, hv2w0, hv1w1, hv2w1, hv1w2, hv2w2⟩ := dual_pair_of_linIndep hli
  by_cases h0 : dotProduct v1 u = 0 ∧ dotProduct v2 u = 0
  · -- Conjugate `(outer3 u v1, outer3 u v2)` to `(E01, E02)` via basis `(u, w1, w2)`!
    have hli3 : LinearIndependent K (![u, w1, w2] : Fin 3 → Vec3 K) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h2eq : (![u, w1, w2] : Fin 3 → Vec3 K) 2 = w2 := rfl
      have hg1 : g 1 = 0 := by
        have hd := congrArg (dotProduct v1) hg
        simp only [Fin.sum_univ_three, dotProduct_add, dotProduct_smul, dotProduct_zero,
          Matrix.cons_val_zero, Matrix.cons_val_one, h2eq, h0.1, hv1w1, hv1w2,
          smul_zero, mul_zero, add_zero, zero_add, smul_eq_mul, mul_one] at hd
        exact hd
      have hg2 : g 2 = 0 := by
        have hd := congrArg (dotProduct v2) hg
        simp only [Fin.sum_univ_three, dotProduct_add, dotProduct_smul, dotProduct_zero,
          Matrix.cons_val_zero, Matrix.cons_val_one, h2eq, h0.2, hv2w1, hv2w2,
          smul_zero, mul_zero, add_zero, zero_add, smul_eq_mul, mul_one] at hd
        exact hd
      have hg0 : g 0 = 0 := by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, h2eq,
          hg1, hg2, zero_smul, add_zero] at hg
        exact (smul_eq_zero.mp hg).resolve_right hu
      intro i; fin_cases i <;> assumption
    obtain ⟨Q, hQ⟩ := unit_of_cols_linIndep hli3
    rw [← dDim_conj Q⁻¹]
    have hconj : ∀ (v : Vec3 K) (b : Fin 3), (b = 1 ∨ b = 2) →
        dotProduct v u = 0 → dotProduct v w1 = (if b = 1 then 1 else 0) →
        dotProduct v w2 = (if b = 2 then 1 else 0) →
        conjEquiv Q⁻¹ (outer3 u v) = E3 0 b := by
      intro v b hb hvu hvw1 hvw2
      change Q⁻¹.val * outer3 u v * Q.val = E3 0 b
      have heq : outer3 u v * Q.val = Q.val * E3 0 b := by
        ext i j; fin_cases j
        · have hv0 : v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hvu
          rcases hb with rfl | rfl <;> simp [hQ, outer3, E3, Matrix.mul_apply, Fin.sum_univ_three] <;> linear_combination u i * hv0
        · have hv1' : v 0 * w1 0 + v 1 * w1 1 + v 2 * w1 2 = if b = 1 then 1 else 0 := by
            simpa [dotProduct, Fin.sum_univ_three] using hvw1
          rcases hb with rfl | rfl <;> simp [hQ, outer3, E3, Matrix.mul_apply, Fin.sum_univ_three] at hv1' ⊢ <;> linear_combination u i * hv1'
        · have hv2' : v 0 * w2 0 + v 1 * w2 1 + v 2 * w2 2 = if b = 2 then 1 else 0 := by
            simpa [dotProduct, Fin.sum_univ_three] using hvw2
          rcases hb with rfl | rfl <;> simp [hQ, outer3, E3, Matrix.mul_apply, Fin.sum_univ_three] at hv2' ⊢ <;> linear_combination u i * hv2'
      calc Q⁻¹.val * outer3 u v * Q.val = Q⁻¹.val * (outer3 u v * Q.val) := by rw [mul_assoc]
        _ = Q⁻¹.val * (Q.val * E3 0 b) := by rw [heq]
        _ = E3 0 b := by rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [hconj v1 1 (Or.inl rfl) h0.1 (by simp [hv1w1]) (by simp [hv1w2]),
        hconj v2 2 (Or.inr rfl) h0.2 (by simp [hv2w1]) (by simp [hv2w2])]
    exact dDim_E01_E02
  · -- At least one of `v1·u, v2·u` is nonzero: by `GL_2(K)`, make `v1'·u = 1` and `v2'·u = 0`!
    push Not at h0
    have hreduce : ∃ (v1' v2' : Vec3 K), LinearIndependent K (![v1', v2'] : Fin 2 → Vec3 K) ∧
        dotProduct v1' u = 1 ∧ dotProduct v2' u = 0 ∧
        dDim (outer3 u v1) (outer3 u v2) = dDim (outer3 u v1') (outer3 u v2') := by
      by_cases h1ne : dotProduct v1 u ≠ 0
      · let a := (dotProduct v1 u)⁻¹
        let c := -(dotProduct v2 u) / dotProduct v1 u
        have hΔ : a * 1 - 0 * c ≠ 0 := by simp [a, h1ne]
        have heq := (dDim_gl2 hΔ (outer3 u v1) (outer3 u v2)).symm
        have hm1 : a • outer3 u v1 + (0 : K) • outer3 u v2 = outer3 u (a • v1) := by
          ext i j; simp [outer3]; ring
        have hm2 : c • outer3 u v1 + (1 : K) • outer3 u v2 = outer3 u (c • v1 + v2) := by
          ext i j; simp [outer3]; ring
        rw [hm1, hm2] at heq
        refine ⟨a • v1, c • v1 + v2, ?_, ?_, ?_, heq⟩
        · rw [Fintype.linearIndependent_iff] at hli ⊢
          intro g hg
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
          have hsum : (g 0 * a + g 1 * c) • v1 + g 1 • v2 = 0 := by rw [← hg]; module
          have h01 := hli ![g 0 * a + g 1 * c, g 1] (by simpa [Fin.sum_univ_two] using hsum)
          have hg1 : g 1 = 0 := h01 1
          have hg0 : g 0 = 0 := by
            have := h01 0; simp [hg1] at this
            exact this.resolve_right (inv_ne_zero h1ne)
          intro i; fin_cases i <;> assumption
        · simp [a, smul_dotProduct, inv_mul_cancel₀ h1ne]
        · simp [c, add_dotProduct, smul_dotProduct, div_mul_cancel₀ _ h1ne]
      · push Not at h1ne
        have h2ne : dotProduct v2 u ≠ 0 := h0 h1ne
        let b := (dotProduct v2 u)⁻¹
        have hΔ : (0 : K) * 0 - b * 1 ≠ 0 := by simp [b, h2ne]
        have heq := (dDim_gl2 hΔ (outer3 u v1) (outer3 u v2)).symm
        have hm1 : (0 : K) • outer3 u v1 + b • outer3 u v2 = outer3 u (b • v2) := by
          ext i j; simp [outer3]; ring
        have hm2 : (1 : K) • outer3 u v1 + (0 : K) • outer3 u v2 = outer3 u v1 := by
          ext i j; simp [outer3]
        rw [hm1, hm2] at heq
        refine ⟨b • v2, v1, ?_, ?_, h1ne, heq⟩
        · rw [Fintype.linearIndependent_iff] at hli ⊢
          intro g hg
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
          have hsum : g 1 • v1 + (g 0 * b) • v2 = 0 := by rw [← hg]; module
          have h01 := hli ![g 1, g 0 * b] (by simpa [Fin.sum_univ_two] using hsum)
          have hg1 : g 1 = 0 := h01 0
          have hg0 : g 0 = 0 := (mul_eq_zero.mp (h01 1)).resolve_right (inv_ne_zero h2ne)
          intro i; fin_cases i <;> assumption
        · simp [b, smul_dotProduct, inv_mul_cancel₀ h2ne]
    obtain ⟨v1', v2', hli', hv1u, hv2u, hdim_eq⟩ := hreduce
    rw [hdim_eq]
    obtain ⟨w0', -, w2', hw0'_ne, hv1w0', hv2w0', -, -, hv1w2', hv2w2'⟩ := dual_pair_of_linIndep hli'
    have hli3 : LinearIndependent K (![u, w2', w0'] : Fin 3 → Vec3 K) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h2eq : (![u, w2', w0'] : Fin 3 → Vec3 K) 2 = w0' := rfl
      have hg0 : g 0 = 0 := by
        have hd := congrArg (dotProduct v1') hg
        simp only [Fin.sum_univ_three, dotProduct_add, dotProduct_smul, dotProduct_zero,
          Matrix.cons_val_zero, Matrix.cons_val_one, h2eq, hv1u, hv1w2', hv1w0',
          smul_zero, mul_zero, add_zero, zero_add, smul_eq_mul, mul_one] at hd
        exact hd
      have hg1 : g 1 = 0 := by
        have hd := congrArg (dotProduct v2') hg
        simp only [Fin.sum_univ_three, dotProduct_add, dotProduct_smul, dotProduct_zero,
          Matrix.cons_val_zero, Matrix.cons_val_one, h2eq, hv2u, hv2w2', hv2w0',
          smul_zero, mul_zero, add_zero, zero_add, smul_eq_mul, mul_one] at hd
        exact hd
      have hg2 : g 2 = 0 := by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, h2eq,
          hg0, hg1, zero_smul, zero_add] at hg
        exact (smul_eq_zero.mp hg).resolve_right hw0'_ne
      intro i; fin_cases i <;> assumption
    obtain ⟨Q, hQ⟩ := unit_of_cols_linIndep hli3
    rw [← dDim_conj Q⁻¹]
    have hconj0 : conjEquiv Q⁻¹ (outer3 u v1') = E3 0 0 := by
      change Q⁻¹.val * outer3 u v1' * Q.val = E3 0 0
      have heq : outer3 u v1' * Q.val = Q.val * E3 0 0 := by
        ext i j; fin_cases j
        · have hv : v1' 0 * u 0 + v1' 1 * u 1 + v1' 2 * u 2 = 1 := by simpa [dotProduct, Fin.sum_univ_three] using hv1u
          simp [hQ, outer3, E3, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination u i * hv
        · have hv : v1' 0 * w2' 0 + v1' 1 * w2' 1 + v1' 2 * w2' 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hv1w2'
          simp [hQ, outer3, E3, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination u i * hv
        · have hv : v1' 0 * w0' 0 + v1' 1 * w0' 1 + v1' 2 * w0' 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hv1w0'
          simp [hQ, outer3, E3, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination u i * hv
      calc Q⁻¹.val * outer3 u v1' * Q.val = Q⁻¹.val * (outer3 u v1' * Q.val) := by rw [mul_assoc]
        _ = Q⁻¹.val * (Q.val * E3 0 0) := by rw [heq]
        _ = E3 0 0 := by rw [← mul_assoc, Units.inv_mul, one_mul]
    have hconj1 : conjEquiv Q⁻¹ (outer3 u v2') = E3 0 1 := by
      change Q⁻¹.val * outer3 u v2' * Q.val = E3 0 1
      have heq : outer3 u v2' * Q.val = Q.val * E3 0 1 := by
        ext i j; fin_cases j
        · have hv : v2' 0 * u 0 + v2' 1 * u 1 + v2' 2 * u 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hv2u
          simp [hQ, outer3, E3, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination u i * hv
        · have hv : v2' 0 * w2' 0 + v2' 1 * w2' 1 + v2' 2 * w2' 2 = 1 := by simpa [dotProduct, Fin.sum_univ_three] using hv2w2'
          simp [hQ, outer3, E3, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination u i * hv
        · have hv : v2' 0 * w0' 0 + v2' 1 * w0' 1 + v2' 2 * w0' 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hv2w0'
          simp [hQ, outer3, E3, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination u i * hv
      calc Q⁻¹.val * outer3 u v2' * Q.val = Q⁻¹.val * (outer3 u v2' * Q.val) := by rw [mul_assoc]
        _ = Q⁻¹.val * (Q.val * E3 0 1) := by rw [heq]
        _ = E3 0 1 := by rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [hconj0, hconj1]
    exact dDim_E00_E01

private lemma dDim_of_isStar {A B : Mat3 K} (h : IsStar A B) : dDim A B = 8 := by
  rcases h with hc | hr
  · exact dDim_of_isColStar hc
  · rw [← dDim_transpose]; exact dDim_of_isColStar hr

/-- Two linearly independent vectors in `K²` span `K²`, used in the `2×2` annihilation lemma. -/
private lemma vec2_annihil_zero {M1 M2 : Matrix (Fin 2) (Fin 2) K}
    (hker : ∀ w : Fin 2 → K, M1.mulVec w = 0 → M2.mulVec w = 0 → w = 0)
    (him : ∀ u : Fin 2 → K, u ≠ 0 →
      ¬ ((∀ x, ∃ c : K, M1.mulVec x = c • u) ∧ (∀ x, ∃ c : K, M2.mulVec x = c • u)))
    {v1 v2 : Fin 2 → K}
    (h1 : M1.mulVec v1 = 0) (h2 : M2.mulVec v2 = 0)
    (h3 : M1.mulVec v2 + M2.mulVec v1 = 0) : v1 = 0 ∧ v2 = 0 := by
  by_cases hv1 : v1 = 0
  · subst hv1; rw [Matrix.mulVec_zero, add_zero] at h3; exact ⟨rfl, hker v2 h3 h2⟩
  by_cases hv2 : v2 = 0
  · subst hv2; rw [Matrix.mulVec_zero, zero_add] at h3; exact ⟨hker v1 h1 h3, rfl⟩
  exfalso
  let u : Fin 2 → K := M2.mulVec v1
  have hu : u ≠ 0 := fun hu0 => hv1 (hker v1 h1 hu0)
  have hM1v2 : M1.mulVec v2 = -u := eq_neg_of_add_eq_zero_left h3
  have hli : LinearIndependent K (![v1, v2] : Fin 2 → (Fin 2 → K)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hg0 : g 0 = 0 := by
      have hm := congrArg M2.mulVec hg
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h2, smul_zero, add_zero,
        Matrix.mulVec_zero] at hm
      exact (smul_eq_zero.mp hm).resolve_right hu
    have hg1 : g 1 = 0 := by
      simp only [hg0, zero_smul, zero_add] at hg
      exact (smul_eq_zero.mp hg).resolve_right hv2
    intro i; fin_cases i <;> assumption
  let b := Module.Basis.mk hli (by
    have hsp : Module.finrank K (Submodule.span K (Set.range (![v1, v2] : Fin 2 → (Fin 2 → K)))) = 2 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    exact le_of_eq (Submodule.eq_top_of_finrank_eq (by rw [hsp, Module.finrank_fin_fun])).symm)
  refine him u hu ⟨fun x => ?_, fun x => ?_⟩
  · have hx := (b.sum_repr x).symm
    rw [Fin.sum_univ_two] at hx
    have hx' : x = b.repr x 0 • v1 + b.repr x 1 • v2 := by simpa [b] using hx
    refine ⟨-(b.repr x 1), ?_⟩
    conv_lhs => rw [hx']
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h1, hM1v2]
    simp [smul_neg, neg_smul]
  · have hx := (b.sum_repr x).symm
    rw [Fin.sum_univ_two] at hx
    have hx' : x = b.repr x 0 • v1 + b.repr x 1 • v2 := by simpa [b] using hx
    refine ⟨b.repr x 0, ?_⟩
    conv_lhs => rw [hx']
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h2]
    simp [u]

/-- Theorem 3.2: Every commuting non-star 2-plane has `dDim A B = 6`. -/
private lemma dDim_of_comm_not_star {A B : Mat3 K}
    (hind : LinearIndependent K (![1, A, B] : Fin 3 → Mat3 K))
    (hcomm : A * B = B * A) (hnstar : ¬ IsStar A B) : dDim A B = 6 := by
  by_cases hreg : ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ ¬ IsRk1Mod (a • A + b • B)
  · obtain ⟨a, b, hab, hnrk⟩ := hreg
    have hred : ∃ M N : Mat3 K, LinearIndependent K (![1, M, N] : Fin 3 → Mat3 K) ∧
        M * N = N * M ∧ ¬ IsRk1Mod M ∧ dDim A B = dDim M N := by
      by_cases ha : a ≠ 0
      · have hΔ : a * 1 - b * 0 ≠ 0 := by simpa using ha
        refine ⟨a • A + b • B, B, ?_, ?_, hnrk, ?_⟩
        · rw [Fintype.linearIndependent_iff] at hind ⊢
          intro g hg
          have h2 : (![1, a • A + b • B, B] : Fin 3 → Mat3 K) 2 = B := rfl
          have h2' : (![1, A, B] : Fin 3 → Mat3 K) 2 = B := rfl
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, h2] at hg
          have hsum : g 0 • (1 : Mat3 K) + (g 1 * a) • A + (g 1 * b + g 2) • B = 0 := by rw [← hg]; module
          have h012 := hind ![g 0, g 1 * a, g 1 * b + g 2] (by
            simpa [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, h2'] using hsum)
          have hg0 : g 0 = 0 := h012 0
          have hg1 : g 1 = 0 := (mul_eq_zero.mp (h012 1)).resolve_right ha
          have hg2 : g 2 = 0 := by have := h012 2; simp [hg1] at this; exact this
          intro i; fin_cases i <;> assumption
        · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hcomm]
        · simpa using (dDim_gl2 hΔ A B).symm
      · push Not at ha
        have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
        have hΔ : a * 0 - b * 1 ≠ 0 := by simp [ha, hb]
        refine ⟨a • A + b • B, A, ?_, ?_, hnrk, ?_⟩
        · rw [Fintype.linearIndependent_iff] at hind ⊢
          intro g hg
          have h2 : (![1, a • A + b • B, A] : Fin 3 → Mat3 K) 2 = A := rfl
          have h2' : (![1, A, B] : Fin 3 → Mat3 K) 2 = B := rfl
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, h2] at hg
          have hsum : g 0 • (1 : Mat3 K) + g 2 • A + (g 1 * b) • B = 0 := by
            rw [ha, zero_smul, zero_add] at hg; rw [← hg]; module
          have h012 := hind ![g 0, g 2, g 1 * b] (by
            simpa [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, h2'] using hsum)
          have hg0 : g 0 = 0 := h012 0
          have hg2 : g 2 = 0 := h012 1
          have hg1 : g 1 = 0 := (mul_eq_zero.mp (h012 2)).resolve_right hb
          intro i; fin_cases i <;> assumption
        · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hcomm]
        · simpa using (dDim_gl2 hΔ A B).symm
    obtain ⟨M, N, hliMN, hMN, hnrkM, hd_eq⟩ := hred
    rw [hd_eq]
    have hM_nsc : ∀ c : K, M ≠ c • 1 := by
      intro c hc
      have h012 := Fintype.linearIndependent_iff.mp hliMN ![c, -1, 0] (by
        rw [Fin.sum_univ_three]
        change c • (1 : Mat3 K) + (-1 : K) • M + (0 : K) • N = 0
        rw [hc]; module)
      exact one_ne_zero (neg_eq_zero.mp (h012 1))
    obtain ⟨hZ1_eq, hZ1_dim⟩ := Z1_of_regular hM_nsc hnrkM
    have hN_mem : N ∈ Submodule.span K ({1, M, M * M} : Set (Mat3 K)) := hZ1_eq ▸ hMN
    have hN_comb : ∃ c0 c1 c2 : K, N = c0 • 1 + c1 • M + c2 • (M * M) := by
      have hset : ({1, M, M * M} : Set (Mat3 K)) = Set.range (![1, M, M * M] : Fin 3 → Mat3 K) := by
        ext X; constructor
        · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      rw [hset, Submodule.mem_span_range_iff_exists_fun] at hN_mem
      obtain ⟨c, hc⟩ := hN_mem
      have h2 : (![1, M, M * M] : Fin 3 → Mat3 K) 2 = M * M := rfl
      refine ⟨c 0, c 1, c 2, ?_⟩
      simpa [Fin.sum_univ_three, h2] using hc.symm
    obtain ⟨c0, c1, c2, hNeq⟩ := hN_comb
    have hc2 : c2 ≠ 0 := by
      intro hc20
      rw [hc20, zero_smul, add_zero] at hNeq
      have h012 := Fintype.linearIndependent_iff.mp hliMN ![c0, c1, -1] (by
        rw [Fin.sum_univ_three]
        change c0 • (1 : Mat3 K) + c1 • M + (-1 : K) • N = 0
        rw [hNeq]; module)
      exact one_ne_zero (neg_eq_zero.mp (h012 2))
    have hΔ : (1 : K) * c2 - 0 * c1 ≠ 0 := by simpa using hc2
    have htr : dDim M N = dDim M (M * M) := by
      have h1 : N = (c1 • M + c2 • (M * M)) + c0 • 1 := by rw [hNeq]; module
      rw [h1, show M = M + (0 : K) • 1 by simp, dDim_add_smul_one]
      have := dDim_gl2 hΔ M (M * M)
      simpa using this
    rw [htr]
    -- `Wsub M (M * M) ≃ₗ Z1 M × Z1 M`!
    have heqW : Wsub M (M * M) ≃ₗ[K] (Z1 M × Z1 M) :=
      { toFun := fun Y => (⟨Y.1.1, Y.2.1⟩, ⟨Y.1.2, by
          have hC : M * Y.1.1 = Y.1.1 * M := Y.2.1
          have hC2 : Y.1.1 * (M * M) = (M * M) * Y.1.1 := by
            calc Y.1.1 * (M * M) = (Y.1.1 * M) * M := by rw [mul_assoc]
              _ = (M * Y.1.1) * M := by rw [← hC]
              _ = M * (Y.1.1 * M) := by rw [mul_assoc]
              _ = M * (M * Y.1.1) := by rw [← hC]
              _ = (M * M) * Y.1.1 := by rw [mul_assoc]
          have h3 := Y.2.2.2
          rw [hC2, sub_self] at h3
          exact sub_eq_zero.mp h3⟩)
        invFun := fun P => ⟨(P.1.1, P.2.1), P.1.2, by
          have hD : M * P.2.1 = P.2.1 * M := P.2.2
          calc (M * M) * P.2.1 = M * (M * P.2.1) := by rw [mul_assoc]
            _ = M * (P.2.1 * M) := by rw [hD]
            _ = (M * P.2.1) * M := by rw [← mul_assoc]
            _ = (P.2.1 * M) * M := by rw [hD]
            _ = P.2.1 * (M * M) := by rw [mul_assoc], by
          have hC : M * P.1.1 = P.1.1 * M := P.1.2
          have hD : M * P.2.1 = P.2.1 * M := P.2.2
          have hC2 : P.1.1 * (M * M) = (M * M) * P.1.1 := by
            calc P.1.1 * (M * M) = (P.1.1 * M) * M := by rw [mul_assoc]
              _ = (M * P.1.1) * M := by rw [← hC]
              _ = M * (P.1.1 * M) := by rw [mul_assoc]
              _ = M * (M * P.1.1) := by rw [← hC]
              _ = (M * M) * P.1.1 := by rw [mul_assoc]
          rw [hD, hC2, sub_self, sub_self]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [dDim, heqW.finrank_eq, Module.finrank_prod, hZ1_dim]
  · -- Case 2: every nonzero combination `a • A + b • B` is rank-1-mod-scalar!
    push Not at hreg
    obtain ⟨l1, u1, v1, hu1, hv1, hA1⟩ := hreg 1 0 (Or.inl one_ne_zero) |> fun h => by simpa using h
    obtain ⟨l2, u2, v2, hu2, hv2, hB1⟩ := hreg 0 1 (Or.inr one_ne_zero) |> fun h => by simpa using h
    have hA : A = outer3 u1 v1 + l1 • 1 := eq_add_of_sub_eq hA1
    have hB : B = outer3 u2 v2 + l2 • 1 := eq_add_of_sub_eq hB1
    have hli_u : LinearIndependent K (![u1, u2] : Fin 2 → Vec3 K) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hg1 : g 1 = 0 := by
        by_contra h1
        have hu2_eq : u2 = (-(g 0 / g 1)) • u1 := by
          have : g 1 • u2 = (-g 0) • u1 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
          calc u2 = (g 1)⁻¹ • (g 1 • u2) := (inv_smul_smul₀ h1 u2).symm
            _ = (g 1)⁻¹ • ((-g 0) • u1) := by rw [this]
            _ = _ := by rw [smul_smul]; congr 1; ring
        have hB2 : B - l2 • 1 = outer3 u1 ((-(g 0 / g 1)) • v2) := by
          rw [hB1, hu2_eq]; ext i j; simp [outer3]; ring
        have hli_v : LinearIndependent K (![v1, (-(g 0 / g 1)) • v2] : Fin 2 → Vec3 K) := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
          have hdep : c 0 • (A - l1 • 1) + c 1 • (B - l2 • 1) = 0 := by
            rw [hA1, hB2]; ext i j
            have hj := congrFun hc j
            simp only [Matrix.add_apply, Matrix.smul_apply, outer3, Matrix.of_apply, smul_eq_mul,
              Matrix.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hj ⊢
            linear_combination u1 i * hj
          have h012 := Fintype.linearIndependent_iff.mp hind ![-(c 0 * l1 + c 1 * l2), c 0, c 1] (by
            rw [Fin.sum_univ_three]
            change -(c 0 * l1 + c 1 * l2) • (1 : Mat3 K) + c 0 • A + c 1 • B = 0
            rw [← hdep]; module)
          intro i; fin_cases i
          · exact h012 1
          · exact h012 2
        exact hnstar (Or.inl ⟨u1, v1, (-(g 0 / g 1)) • v2, hu1, hli_v, ⟨l1, hA1⟩, ⟨l2, hB2⟩⟩)
      have hg0 : g 0 = 0 := by
        simp only [hg1, zero_smul, add_zero] at hg
        exact (smul_eq_zero.mp hg).resolve_right hu1
      intro i; fin_cases i <;> assumption
    have hli_v : LinearIndependent K (![v1, v2] : Fin 2 → Vec3 K) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hg1 : g 1 = 0 := by
        by_contra h1
        have hv2_eq : v2 = (-(g 0 / g 1)) • v1 := by
          have : g 1 • v2 = (-g 0) • v1 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
          calc v2 = (g 1)⁻¹ • (g 1 • v2) := (inv_smul_smul₀ h1 v2).symm
            _ = (g 1)⁻¹ • ((-g 0) • v1) := by rw [this]
            _ = _ := by rw [smul_smul]; congr 1; ring
        have hAT : Aᵀ - l1 • 1 = outer3 v1 u1 := by
          rw [← Matrix.transpose_one, ← Matrix.transpose_smul, ← Matrix.transpose_sub, hA1]
          ext i j; simp [outer3, mul_comm]
        have hBT : Bᵀ - l2 • 1 = outer3 v1 ((-(g 0 / g 1)) • u2) := by
          rw [← Matrix.transpose_one, ← Matrix.transpose_smul, ← Matrix.transpose_sub, hB1, hv2_eq]
          ext i j; simp [outer3]; ring
        have hli_u' : LinearIndependent K (![u1, (-(g 0 / g 1)) • u2] : Fin 2 → Vec3 K) := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
          have hdep : c 0 • (A - l1 • 1) + c 1 • (B - l2 • 1) = 0 := by
            rw [hA1, hB1, hv2_eq]; ext i j
            have hi := congrFun hc i
            simp only [Matrix.add_apply, Matrix.smul_apply, outer3, Matrix.of_apply, smul_eq_mul,
              Matrix.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hi ⊢
            linear_combination v1 j * hi
          have h012 := Fintype.linearIndependent_iff.mp hind ![-(c 0 * l1 + c 1 * l2), c 0, c 1] (by
            rw [Fin.sum_univ_three]
            change -(c 0 * l1 + c 1 * l2) • (1 : Mat3 K) + c 0 • A + c 1 • B = 0
            rw [← hdep]; module)
          intro i; fin_cases i
          · exact h012 1
          · exact h012 2
        exact hnstar (Or.inr ⟨v1, u1, (-(g 0 / g 1)) • u2, hv1, hli_u', ⟨l1, hAT⟩, ⟨l2, hBT⟩⟩)
      have hg0 : g 0 = 0 := by
        simp only [hg1, zero_smul, add_zero] at hg
        exact (smul_eq_zero.mp hg).resolve_right hv1
      intro i; fin_cases i <;> assumption
    -- Commutation `[outer3 u1 v1, outer3 u2 v2] = 0` forces `v1·u2 = 0` and `v2·u1 = 0`!
    have hcomm_out : outer3 u1 v1 * outer3 u2 v2 = outer3 u2 v2 * outer3 u1 v1 := by
      have hsub : (outer3 u1 v1 + l1 • 1) * (outer3 u2 v2 + l2 • 1) -
          (outer3 u2 v2 + l2 • 1) * (outer3 u1 v1 + l1 • 1) = 0 :=
        sub_eq_zero.mpr (by rw [← hA, ← hB, hcomm])
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at hsub
      apply sub_eq_zero.mp
      rw [← hsub]
      module
    rw [outer3_mul_outer3, outer3_mul_outer3] at hcomm_out
    obtain ⟨w0, w1, w2, hw0_ne, hv1w0, hv2w0, hv1w1, hv2w1, hv1w2, hv2w2⟩ := dual_pair_of_linIndep hli_v
    have hv1u2 : dotProduct v1 u2 = 0 := by
      have hmul := congrArg (fun M : Mat3 K => M.mulVec w2) hcomm_out
      simp only [Matrix.smul_mulVec, outer3_mul_vec, hv2w2, hv1w2, one_smul, zero_smul, smul_zero] at hmul
      exact (smul_eq_zero.mp hmul).resolve_right hu1
    have hv2u1 : dotProduct v2 u1 = 0 := by
      have hmul := congrArg (fun M : Mat3 K => M.mulVec w1) hcomm_out
      simp only [Matrix.smul_mulVec, outer3_mul_vec, hv1w1, hv2w1, one_smul, zero_smul, smul_zero] at hmul
      exact (smul_eq_zero.mp hmul.symm).resolve_right hu2
    let a := dotProduct v1 u1
    let b := dotProduct v2 u2
    by_cases hab : a ≠ 0 ∧ b ≠ 0
    · -- Conjugate `(a⁻¹ • outer3 u1 v1, b⁻¹ • outer3 u2 v2)` to `(E00, E11)` via basis `(u1, u2, w0)`!
      have hli3 : LinearIndependent K (![u1, u2, w0] : Fin 3 → Vec3 K) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have h2eq : (![u1, u2, w0] : Fin 3 → Vec3 K) 2 = w0 := rfl
        have hg0 : g 0 = 0 := by
          have hd := congrArg (dotProduct v1) hg
          simp only [Fin.sum_univ_three, dotProduct_add, dotProduct_smul, dotProduct_zero,
            Matrix.cons_val_zero, Matrix.cons_val_one, h2eq, hv1u2, hv1w0,
            smul_zero, mul_zero, add_zero, zero_add, smul_eq_mul] at hd
          exact (mul_eq_zero.mp hd).resolve_right hab.1
        have hg1 : g 1 = 0 := by
          have hd := congrArg (dotProduct v2) hg
          simp only [Fin.sum_univ_three, dotProduct_add, dotProduct_smul, dotProduct_zero,
            Matrix.cons_val_zero, Matrix.cons_val_one, h2eq, hv2u1, hv2w0,
            smul_zero, mul_zero, add_zero, zero_add, smul_eq_mul] at hd
          exact (mul_eq_zero.mp hd).resolve_right hab.2
        have hg2 : g 2 = 0 := by
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, h2eq,
            hg0, hg1, zero_smul, zero_add] at hg
          exact (smul_eq_zero.mp hg).resolve_right hw0_ne
        intro i; fin_cases i <;> assumption
      obtain ⟨Q, hQ⟩ := unit_of_cols_linIndep hli3
      rw [hA, hB, dDim_add_smul_one]
      have hΔ : a⁻¹ * b⁻¹ - (0 : K) * 0 ≠ 0 := by
        simp [inv_ne_zero hab.1, inv_ne_zero hab.2]
      rw [← dDim_gl2 hΔ]
      simp only [zero_smul, add_zero, zero_add]
      rw [← dDim_conj Q⁻¹]
      have hc0 : conjEquiv Q⁻¹ (a⁻¹ • outer3 u1 v1) = E3 0 0 := by
        change Q⁻¹.val * (a⁻¹ • outer3 u1 v1) * Q.val = E3 0 0
        have heq : (a⁻¹ • outer3 u1 v1) * Q.val = Q.val * E3 0 0 := by
          ext i j; fin_cases j
          · have hv : v1 0 * u1 0 + v1 1 * u1 1 + v1 2 * u1 2 = a := by simpa [a, dotProduct, Fin.sum_univ_three]
            simp [hQ, outer3, E3, Matrix.mul_apply, Fin.sum_univ_three]
            have : a⁻¹ * u1 i * (v1 0 * u1 0 + v1 1 * u1 1 + v1 2 * u1 2) = u1 i := by
              rw [hv]; field_simp [hab.1]
            linear_combination this
          · have hv : v1 0 * u2 0 + v1 1 * u2 1 + v1 2 * u2 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hv1u2
            simp [hQ, outer3, E3, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination (a⁻¹ * u1 i) * hv
          · have hv : v1 0 * w0 0 + v1 1 * w0 1 + v1 2 * w0 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hv1w0
            simp [hQ, outer3, E3, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination (a⁻¹ * u1 i) * hv
        calc Q⁻¹.val * (a⁻¹ • outer3 u1 v1) * Q.val = Q⁻¹.val * ((a⁻¹ • outer3 u1 v1) * Q.val) := by rw [mul_assoc]
          _ = Q⁻¹.val * (Q.val * E3 0 0) := by rw [heq]
          _ = E3 0 0 := by rw [← mul_assoc, Units.inv_mul, one_mul]
      have hc1 : conjEquiv Q⁻¹ (b⁻¹ • outer3 u2 v2) = E3 1 1 := by
        change Q⁻¹.val * (b⁻¹ • outer3 u2 v2) * Q.val = E3 1 1
        have heq : (b⁻¹ • outer3 u2 v2) * Q.val = Q.val * E3 1 1 := by
          ext i j; fin_cases j
          · have hv : v2 0 * u1 0 + v2 1 * u1 1 + v2 2 * u1 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hv2u1
            simp [hQ, outer3, E3, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination (b⁻¹ * u2 i) * hv
          · have hv : v2 0 * u2 0 + v2 1 * u2 1 + v2 2 * u2 2 = b := by simpa [b, dotProduct, Fin.sum_univ_three]
            simp [hQ, outer3, E3, Matrix.mul_apply, Fin.sum_univ_three]
            have : b⁻¹ * u2 i * (v2 0 * u2 0 + v2 1 * u2 1 + v2 2 * u2 2) = u2 i := by
              rw [hv]; field_simp [hab.2]
            linear_combination this
          · have hv : v2 0 * w0 0 + v2 1 * w0 1 + v2 2 * w0 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hv2w0
            simp [hQ, outer3, E3, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination (b⁻¹ * u2 i) * hv
        calc Q⁻¹.val * (b⁻¹ • outer3 u2 v2) * Q.val = Q⁻¹.val * ((b⁻¹ • outer3 u2 v2) * Q.val) := by rw [mul_assoc]
          _ = Q⁻¹.val * (Q.val * E3 1 1) := by rw [heq]
          _ = E3 1 1 := by rw [← mul_assoc, Units.inv_mul, one_mul]
      rw [hc0, hc1]
      exact dDim_E00_E11
    · -- At least one of `a, b` is `0`: then `M = outer3 u1 v1 + outer3 u2 v2` is NOT rank-1-mod-1!
      exfalso
      let M : Mat3 K := outer3 u1 v1 + outer3 u2 v2
      have hM_rk1 : IsRk1Mod M := by
        have hAB := hreg 1 1 (Or.inl one_ne_zero)
        have hMeq : (1 : K) • A + (1 : K) • B = M + (l1 + l2) • 1 := by
          rw [hA, hB]; dsimp only [M]; module
        rw [hMeq] at hAB
        by_contra hnm
        exact not_isRk1Mod_add_smul_one hnm (l1 + l2) hAB
      have hM_quad : ∃ α β : K, M * M = α • M + β • 1 := quad_dep_of_isRk1Mod hM_rk1
      obtain ⟨lam, u3, v3, hu3, hv3, hMeq⟩ := hM_rk1
      have hM_sq : M * M = a • outer3 u1 v1 + b • outer3 u2 v2 := by
        dsimp only [M]
        simp only [add_mul, mul_add, outer3_mul_outer3, hv1u2, hv2u1, zero_smul, add_zero, zero_add]
        rfl
      obtain ⟨α, β, hαβ⟩ := hM_quad
      -- Evaluate `M * M = α • M + β • 1` on `w0`, `w1`, `w2`!
      have hMw0 : M.mulVec w0 = 0 := by
        simp [M, Matrix.add_mulVec, outer3_mul_vec, hv1w0, hv2w0]
      have hβ0 : β = 0 := by
        have h0 := congrArg (fun X : Mat3 K => X.mulVec w0) hαβ
        rw [← Matrix.mulVec_mulVec, hMw0, Matrix.mulVec_zero, Matrix.add_mulVec, Matrix.smul_mulVec,
          hMw0, smul_zero, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
        exact (smul_eq_zero.mp h0.symm).resolve_right hw0_ne
      rw [hβ0, zero_smul, add_zero] at hαβ
      have h1_w1 := congrArg (fun X : Mat3 K => X.mulVec w1) (hM_sq.symm.trans hαβ)
      have h2_w2 := congrArg (fun X : Mat3 K => X.mulVec w2) (hM_sq.symm.trans hαβ)
      simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, outer3_mul_vec, hv1w1, hv2w1, hv1w2, hv2w2,
        one_smul, zero_smul, add_zero, zero_add, smul_zero] at h1_w1 h2_w2
      have ha_eq : a = α := by
        have : (a - α) • u1 = 0 := by rw [sub_smul, h1_w1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hu1)
      have hb_eq : b = α := by
        have : (b - α) • u2 = 0 := by rw [sub_smul, h2_w2, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hu2)
      -- So `a = b = 0` (since `¬ (a ≠ 0 ∧ b ≠ 0)`), hence `M * M = 0`!
      have ha0 : a = 0 := by
        by_contra ha_ne
        exact hab ⟨ha_ne, by rw [hb_eq, ← ha_eq]; exact ha_ne⟩
      have hb0 : b = 0 := by rw [hb_eq, ← ha_eq, ha0]
      -- From `M - lam • 1 = outer3 u3 v3` and `M * M = 0`:
      -- `0 = M * M = (outer3 u3 v3 + lam • 1)^2`, apply to `w0`: `0 = lam • w0`? No, apply `M - lam • 1` to `w0`, `w1`, `w2`:
      -- `M * w0 = 0`, `M * w1 = u1`, `M * w2 = u2`!
      -- If `lam = 0`: `M = outer3 u3 v3` has `u1 = M w1 ∈ K•u3` and `u2 = M w2 ∈ K•u3`, contradicting `hli_u`!
      -- If `lam ≠ 0`: `(outer3 u3 v3)^2 + 2 lam outer3 u3 v3 + lam^2 • 1 = 0`, so `1` is a multiple of `outer3 u3 v3`, contradicting `outer3_ne_smul_one`!
      by_cases hlam : lam = 0
      · rw [hlam, zero_smul, sub_zero] at hMeq
        have hu1_eq : u1 = (dotProduct v3 w1) • u3 := by
          have := congrArg (fun X : Mat3 K => X.mulVec w1) hMeq
          simpa [M, Matrix.add_mulVec, outer3_mul_vec, hv1w1, hv2w1] using this
        have hu2_eq : u2 = (dotProduct v3 w2) • u3 := by
          have := congrArg (fun X : Mat3 K => X.mulVec w2) hMeq
          simpa [M, Matrix.add_mulVec, outer3_mul_vec, hv1w2, hv2w2] using this
        have h01 := Fintype.linearIndependent_iff.mp hli_u ![dotProduct v3 w2, -(dotProduct v3 w1)] (by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hu1_eq, hu2_eq]
          module)
        have : dotProduct v3 w1 = 0 := neg_eq_zero.mp (h01 1)
        rw [this, zero_smul] at hu1_eq
        exact hu1 hu1_eq
      · have hM0 : M * M = 0 := by simp [hM_sq, ha0, hb0]
        have hM' : M = outer3 u3 v3 + lam • 1 := eq_add_of_sub_eq hMeq
        rw [hM'] at hM0
        have hsq : outer3 u3 v3 * outer3 u3 v3 = (dotProduct v3 u3) • outer3 u3 v3 := outer3_mul_outer3 u3 v3 u3 v3
        have h1eq : (dotProduct v3 u3 + 2 * lam) • outer3 u3 v3 = (-(lam * lam)) • (1 : Mat3 K) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hsq] at hM0
          have hsum : (dotProduct v3 u3 + 2 * lam) • outer3 u3 v3 + (lam * lam) • (1 : Mat3 K) = 0 := by
            rw [← hM0]; module
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hsum
        have hc_ne : dotProduct v3 u3 + 2 * lam ≠ 0 := by
          intro hc0
          rw [hc0, zero_smul] at h1eq
          have : (-(lam * lam)) = 0 := by
            have := congrFun (congrFun h1eq 0) 0; simpa using this.symm
          exact mul_ne_zero hlam hlam (neg_eq_zero.mp this)
        apply outer3_ne_smul_one hu3 hv3 (-(lam * lam) / (dotProduct v3 u3 + 2 * lam))
        calc outer3 u3 v3 = (dotProduct v3 u3 + 2 * lam)⁻¹ • ((dotProduct v3 u3 + 2 * lam) • outer3 u3 v3) :=
              (inv_smul_smul₀ hc_ne _).symm
          _ = (dotProduct v3 u3 + 2 * lam)⁻¹ • ((-(lam * lam)) • (1 : Mat3 K)) := by rw [h1eq]
          _ = (-(lam * lam) / (dotProduct v3 u3 + 2 * lam)) • (1 : Mat3 K) := by
              rw [smul_smul]; congr 1; ring

/-- Key 4-line lemma: if `P = span(A, B)` contains TWO linearly independent rank-1-mod-1 matrices,
then `2 ≤ zDim A B`. -/
private lemma two_le_zDim_of_two_rk1 {A B : Mat3 K}
    (hind : LinearIndependent K (![1, A, B] : Fin 3 → Mat3 K))
    (hA : IsRk1Mod A) (hB : IsRk1Mod B) : 2 ≤ zDim A B := by
  obtain ⟨l1, u1, v1, hu1, hv1, hA1⟩ := hA
  obtain ⟨l2, u2, v2, hu2, hv2, hB1⟩ := hB
  rw [eq_add_of_sub_eq hA1, eq_add_of_sub_eq hB1, zDim_add_smul_one]
  -- Find nonzero `w ∈ ker v1 ∩ ker v2` and nonzero `η ∈ span(u1, u2)^⊥`!
  let φv : Vec3 K →ₗ[K] (Fin 2 → K) :=
    { toFun := fun w => ![dotProduct v1 w, dotProduct v2 w]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [dotProduct_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [dotProduct_smul] }
  have hkerv_pos : 1 ≤ Module.finrank K (LinearMap.ker φv) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φv
    rw [Module.finrank_fin_fun] at hrn
    have hle : Module.finrank K (LinearMap.range φv) ≤ 2 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun K)
    omega
  have hne_v : LinearMap.ker φv ≠ ⊥ := fun h => by rw [h, finrank_bot] at hkerv_pos; omega
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_v
  let φu : Vec3 K →ₗ[K] (Fin 2 → K) :=
    { toFun := fun η => ![dotProduct η u1, dotProduct η u2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [add_dotProduct]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [smul_dotProduct] }
  have hkeru_pos : 1 ≤ Module.finrank K (LinearMap.ker φu) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φu
    rw [Module.finrank_fin_fun] at hrn
    have hle : Module.finrank K (LinearMap.range φu) ≤ 2 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun K)
    omega
  have hne_u : LinearMap.ker φu ≠ ⊥ := fun h => by rw [h, finrank_bot] at hkeru_pos; omega
  obtain ⟨η, hη_ker, hη_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_u
  let Y : Mat3 K := outer3 w η
  have hY_mem : Y ∈ Z2 (outer3 u1 v1) (outer3 u2 v2) := by
    have hv1w : dotProduct v1 w = 0 := congrFun hw_ker 0
    have hv2w : dotProduct v2 w = 0 := congrFun hw_ker 1
    have hηu1 : dotProduct η u1 = 0 := congrFun hη_ker 0
    have hηu2 : dotProduct η u2 = 0 := congrFun hη_ker 1
    refine ⟨?_, ?_⟩
    · change outer3 u1 v1 * outer3 w η = outer3 w η * outer3 u1 v1
      rw [outer3_mul_outer3, outer3_mul_outer3, hv1w, hηu1, zero_smul, zero_smul]
    · change outer3 u2 v2 * outer3 w η = outer3 w η * outer3 u2 v2
      rw [outer3_mul_outer3, outer3_mul_outer3, hv2w, hηu2, zero_smul, zero_smul]
  have h1_mem : (1 : Mat3 K) ∈ Z2 (outer3 u1 v1) (outer3 u2 v2) :=
    ⟨by change outer3 u1 v1 * 1 = 1 * outer3 u1 v1; simp,
     by change outer3 u2 v2 * 1 = 1 * outer3 u2 v2; simp⟩
  have hli1Y : LinearIndependent K (![(1 : Mat3 K), Y] : Fin 2 → Mat3 K) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      apply outer3_ne_smul_one hw_ne hη_ne (-(g 0 / g 1))
      have : g 1 • Y = (-g 0) • (1 : Mat3 K) := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
      calc Y = (g 1)⁻¹ • (g 1 • Y) := (inv_smul_smul₀ h1 Y).symm
        _ = (g 1)⁻¹ • ((-g 0) • (1 : Mat3 K)) := by rw [this]
        _ = _ := by rw [smul_smul]; congr 1; ring
    have hg0 : g 0 = 0 := by
      simp only [hg1, zero_smul, add_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right one_ne_zero
    intro i; fin_cases i <;> assumption
  have hsub : Submodule.span K (Set.range (![(1 : Mat3 K), Y] : Fin 2 → Mat3 K)) ≤
      Z2 (outer3 u1 v1) (outer3 u2 v2) := by
    rw [Submodule.span_le]
    rintro X ⟨i, rfl⟩
    fin_cases i
    · exact h1_mem
    · exact hY_mem
  have h2 : Module.finrank K (Submodule.span K (Set.range (![(1 : Mat3 K), Y] : Fin 2 → Mat3 K))) = 2 := by
    rw [finrank_span_eq_card hli1Y, Fintype.card_fin]
  exact h2 ▸ Submodule.finrank_mono hsub

/-- Theorem 3.4: `zDim A B = 1` with a rank-1-mod-1 line in `span(A, B)` gives `dDim A B = 4`. -/
private lemma dDim_of_zDim_one_has_rk1 {A B : Mat3 K}
    (hind : LinearIndependent K (![1, A, B] : Fin 3 → Mat3 K))
    (hz1 : zDim A B = 1)
    (hrk : ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ IsRk1Mod (a • A + b • B)) : dDim A B = 4 := by
  obtain ⟨a, b, hab, hArk⟩ := hrk
  -- Reduce by `GL_2(K)` so `A'` is rank-1-mod-1!
  have hred : ∃ M N : Mat3 K, LinearIndependent K (![1, M, N] : Fin 3 → Mat3 K) ∧
      zDim M N = 1 ∧ IsRk1Mod M ∧ dDim A B = dDim M N := by
    by_cases ha : a ≠ 0
    · have hΔ : a * 1 - b * 0 ≠ 0 := by simpa using ha
      refine ⟨a • A + b • B, B, ?_, ?_, hArk, ?_⟩
      · rw [Fintype.linearIndependent_iff] at hind ⊢
        intro g hg
        have h2 : (![1, a • A + b • B, B] : Fin 3 → Mat3 K) 2 = B := rfl
        have h2' : (![1, A, B] : Fin 3 → Mat3 K) 2 = B := rfl
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, h2] at hg
        have hsum : g 0 • (1 : Mat3 K) + (g 1 * a) • A + (g 1 * b + g 2) • B = 0 := by rw [← hg]; module
        have h012 := hind ![g 0, g 1 * a, g 1 * b + g 2] (by
          simpa [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, h2'] using hsum)
        have hg0 : g 0 = 0 := h012 0
        have hg1 : g 1 = 0 := (mul_eq_zero.mp (h012 1)).resolve_right ha
        have hg2 : g 2 = 0 := by have := h012 2; simp [hg1] at this; exact this
        intro i; fin_cases i <;> assumption
      · simpa [hz1] using zDim_gl2 hΔ A B
      · simpa using (dDim_gl2 hΔ A B).symm
    · push Not at ha
      have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
      have hΔ : a * 0 - b * 1 ≠ 0 := by simp [ha, hb]
      refine ⟨a • A + b • B, A, ?_, ?_, hArk, ?_⟩
      · rw [Fintype.linearIndependent_iff] at hind ⊢
        intro g hg
        have h2 : (![1, a • A + b • B, A] : Fin 3 → Mat3 K) 2 = A := rfl
        have h2' : (![1, A, B] : Fin 3 → Mat3 K) 2 = B := rfl
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, h2] at hg
        have hsum : g 0 • (1 : Mat3 K) + g 2 • A + (g 1 * b) • B = 0 := by
          rw [ha, zero_smul, zero_add] at hg; rw [← hg]; module
        have h012 := hind ![g 0, g 2, g 1 * b] (by
          simpa [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, h2'] using hsum)
        have hg0 : g 0 = 0 := h012 0
        have hg2 : g 2 = 0 := h012 1
        have hg1 : g 1 = 0 := (mul_eq_zero.mp (h012 2)).resolve_right hb
        intro i; fin_cases i <;> assumption
      · simpa [hz1] using zDim_gl2 hΔ A B
      · simpa using (dDim_gl2 hΔ A B).symm
  obtain ⟨M, N, hliMN, hzMN, hMrk, hd_eq⟩ := hred
  rw [hd_eq]
  obtain ⟨μ, ν, hMsq⟩ := quad_dep_of_isRk1Mod hMrk
  have hN_nsc : ∀ c : K, N ≠ c • 1 := by
    intro c hc
    have h012 := Fintype.linearIndependent_iff.mp hliMN ![c, 0, -1] (by
      rw [Fin.sum_univ_three]
      change c • (1 : Mat3 K) + (0 : K) • M + (-1 : K) • N = 0
      rw [hc]; module)
    exact one_ne_zero (neg_eq_zero.mp (h012 2))
  have hN_nrk : ¬ IsRk1Mod N := fun hNrk => by
    have := two_le_zDim_of_two_rk1 hliMN hMrk hNrk; omega
  obtain ⟨hZ1N_eq, -⟩ := Z1_of_regular hN_nsc hN_nrk
  have hZ2_eq : Z2 M N = Submodule.span K ({(1 : Mat3 K)} : Set (Mat3 K)) := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨by change M * 1 = 1 * M; simp, by change N * 1 = 1 * N; simp⟩
    · rw [finrank_span_singleton one_ne_zero]; exact hzMN.symm
  -- Construct the 4th basis vector `w4 := (M * N + N * M - μ • N, N * N) ∈ Wsub M N`!
  let w4 : Mat3 K × Mat3 K := (M * N + N * M - μ • N, N * N)
  have hw4_mem : w4 ∈ Wsub M N := by
    refine ⟨?_, ?_, ?_⟩
    · change M * (M * N + N * M - μ • N) = (M * N + N * M - μ • N) * M
      have h1 : M * (M * N + N * M - μ • N) = (M * M) * N + M * N * M - μ • (M * N) := by
        simp only [mul_sub, mul_add, mul_smul_comm, mul_assoc]
      have h2 : (M * N + N * M - μ • N) * M = M * N * M + N * (M * M) - μ • (N * M) := by
        simp only [sub_mul, add_mul, smul_mul_assoc, mul_assoc]
      rw [h1, h2, hMsq]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    · change N * (N * N) = (N * N) * N; rw [mul_assoc]
    · change M * (N * N) - (N * N) * M = (M * N + N * M - μ • N) * N - N * (M * N + N * M - μ • N)
      simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
      module
  let v0 : Mat3 K × Mat3 K := (1, 0)
  let v1 : Mat3 K × Mat3 K := (0, 1)
  let v2 : Mat3 K × Mat3 K := (M, N)
  have hv0_mem : v0 ∈ Wsub M N := ⟨by change M * 1 = 1 * M; simp, by change N * 0 = 0 * N; simp,
    by change M * 0 - 0 * M = 1 * N - N * 1; simp⟩
  have hv1_mem : v1 ∈ Wsub M N := ⟨by change M * 0 = 0 * M; simp, by change N * 1 = 1 * N; simp,
    by change M * 1 - 1 * M = 0 * N - N * 0; simp⟩
  have hv2_mem : v2 ∈ Wsub M N := ⟨rfl, rfl, by change M * N - N * M = M * N - N * M; rfl⟩
  have hW_eq : Wsub M N = Submodule.span K (Set.range (![v0, v1, v2, w4] : Fin 4 → Mat3 K × Mat3 K)) := by
    apply le_antisymm
    · rintro ⟨C, D⟩ hCD
      have hD_mem : D ∈ Submodule.span K ({1, N, N * N} : Set (Mat3 K)) := hZ1N_eq ▸ hCD.2.1
      have hD_comb : ∃ α β γ : K, D = α • 1 + β • N + γ • (N * N) := by
        have hset : ({1, N, N * N} : Set (Mat3 K)) = Set.range (![1, N, N * N] : Fin 3 → Mat3 K) := by
          ext X; constructor
          · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        rw [hset, Submodule.mem_span_range_iff_exists_fun] at hD_mem
        obtain ⟨c, hc⟩ := hD_mem
        have h2 : (![1, N, N * N] : Fin 3 → Mat3 K) 2 = N * N := rfl
        refine ⟨c 0, c 1, c 2, ?_⟩
        simpa [Fin.sum_univ_three, h2] using hc.symm
      obtain ⟨α, β, γ, hDeq⟩ := hD_comb
      let C' : Mat3 K := C - (β • M + γ • (M * N + N * M - μ • N))
      have hC'0 : (C', (0 : Mat3 K)) ∈ Wsub M N := by
        have hsub := (Wsub M N).sub_mem hCD
          ((Wsub M N).add_mem ((Wsub M N).add_mem ((Wsub M N).smul_mem α hv1_mem)
            ((Wsub M N).smul_mem β hv2_mem)) ((Wsub M N).smul_mem γ hw4_mem))
        have heq : (C, D) - (α • v1 + β • v2 + γ • w4) = (C', 0) := by
          apply Prod.ext
          · change C - (α • 0 + β • M + γ • (M * N + N * M - μ • N)) = C'
            simp [C']
          · change D - (α • 1 + β • N + γ • (N * N)) = 0
            rw [hDeq, sub_self]
        rwa [heq] at hsub
      have hC'_Z2 : C' ∈ Z2 M N := by
        refine ⟨hC'0.1, ?_⟩
        have h3 := hC'0.2.2
        simp only [mul_zero, zero_mul, sub_self] at h3
        exact (sub_eq_zero.mp h3.symm).symm
      rw [hZ2_eq, Submodule.mem_span_singleton] at hC'_Z2
      obtain ⟨δ, hδ⟩ := hC'_Z2
      have hCD_eq : (C, D) = δ • v0 + α • v1 + β • v2 + γ • w4 := by
        apply Prod.ext
        · change C = δ • 1 + α • 0 + β • M + γ • (M * N + N * M - μ • N)
          simp only [smul_zero, add_zero]
          calc C = C' + (β • M + γ • (M * N + N * M - μ • N)) := by dsimp only [C']; abel
            _ = δ • 1 + (β • M + γ • (M * N + N * M - μ • N)) := by rw [← hδ]
            _ = _ := by abel
        · change D = δ • 0 + α • 1 + β • N + γ • (N * N)
          simp only [smul_zero, zero_add]
          exact hDeq
      rw [hCD_eq, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![δ, α, β, γ], ?_⟩
      simp [Fin.sum_univ_four]
    · rw [Submodule.span_le]
      rintro X ⟨i, rfl⟩
      fin_cases i
      · exact hv0_mem
      · exact hv1_mem
      · exact hv2_mem
      · exact hw4_mem
  have hli4 : LinearIndependent K (![v0, v1, v2, w4] : Fin 4 → Mat3 K × Mat3 K) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hfst : g 0 • (1 : Mat3 K) + g 2 • M + g 3 • (M * N + N * M - μ • N) = 0 := by
      have h := congrArg Prod.fst hg
      rw [Fin.sum_univ_four] at h
      simpa [v0, v1, v2, w4] using h
    have hsnd : g 1 • (1 : Mat3 K) + g 2 • N + g 3 • (N * N) = 0 := by
      have h := congrArg Prod.snd hg
      rw [Fin.sum_univ_four] at h
      simpa [v0, v1, v2, w4] using h
    have hg3 : g 3 = 0 := by
      by_contra h3
      apply hN_nrk
      apply isRk1Mod_of_quad_dep hN_nsc
      refine ⟨-(g 2 / g 3), -(g 1 / g 3), ?_⟩
      have : g 3 • (N * N) = -(g 1 • (1 : Mat3 K) + g 2 • N) := eq_neg_of_add_eq_zero_right hsnd
      calc N * N = (g 3)⁻¹ • (g 3 • (N * N)) := (inv_smul_smul₀ h3 _).symm
        _ = (g 3)⁻¹ • (-(g 1 • (1 : Mat3 K) + g 2 • N)) := by rw [this]
        _ = (-(g 2 / g 3)) • N + (-(g 1 / g 3)) • (1 : Mat3 K) := by
            rw [smul_neg, smul_add, neg_add, smul_smul, smul_smul, neg_smul, neg_smul, add_comm]
            congr 2 <;> ring
    simp only [hg3, zero_smul, add_zero] at hfst hsnd
    have hg12 := Fintype.linearIndependent_iff.mp hliMN ![g 1, 0, g 2] (by
      have h2 : (![1, M, N] : Fin 3 → Mat3 K) 2 = N := rfl
      have hc2 : (![g 1, 0, g 2] : Fin 3 → K) 2 = g 2 := rfl
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, h2, hc2, zero_smul, add_zero]
      exact hsnd)
    have hg1 : g 1 = 0 := hg12 0
    have hg2 : g 2 = 0 := hg12 2
    have hg0 : g 0 = 0 := by
      simp only [hg2, zero_smul, add_zero] at hfst
      exact (smul_eq_zero.mp hfst).resolve_right one_ne_zero
    intro i; fin_cases i <;> assumption
  rw [dDim, hW_eq, finrank_span_eq_card hli4, Fintype.card_fin]

/-- Theorem 3.5: `zDim A B = 1` with NO rank-1-mod-1 line in `span(A, B)` gives `dDim A B = 3`. -/
private lemma dDim_of_zDim_one_no_rk1 {A B : Mat3 K}
    (hind : LinearIndependent K (![1, A, B] : Fin 3 → Mat3 K))
    (hz1 : zDim A B = 1)
    (hnrk : ∀ a b : K, (a ≠ 0 ∨ b ≠ 0) → ¬ IsRk1Mod (a • A + b • B)) : dDim A B = 3 := by
  have hA_nsc : ∀ c : K, A ≠ c • 1 := by
    intro c hc
    have h012 := Fintype.linearIndependent_iff.mp hind ![c, -1, 0] (by
      rw [Fin.sum_univ_three]
      change c • (1 : Mat3 K) + (-1 : K) • A + (0 : K) • B = 0
      rw [hc]; module)
    exact one_ne_zero (neg_eq_zero.mp (h012 1))
  have hB_nsc : ∀ c : K, B ≠ c • 1 := by
    intro c hc
    have h012 := Fintype.linearIndependent_iff.mp hind ![c, 0, -1] (by
      rw [Fin.sum_univ_three]
      change c • (1 : Mat3 K) + (0 : K) • A + (-1 : K) • B = 0
      rw [hc]; module)
    exact one_ne_zero (neg_eq_zero.mp (h012 2))
  have hA_nrk : ¬ IsRk1Mod A := by simpa using hnrk 1 0 (Or.inl one_ne_zero)
  have hB_nrk : ¬ IsRk1Mod B := by simpa using hnrk 0 1 (Or.inr one_ne_zero)
  obtain ⟨hZ1A_eq, -⟩ := Z1_of_regular hA_nsc hA_nrk
  obtain ⟨hZ1B_eq, -⟩ := Z1_of_regular hB_nsc hB_nrk
  have hZ2_eq : Z2 A B = Submodule.span K ({(1 : Mat3 K)} : Set (Mat3 K)) := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨by change A * 1 = 1 * A; simp, by change B * 1 = 1 * B; simp⟩
    · rw [finrank_span_singleton one_ne_zero]; exact hz1.symm
  have hAB_ne : A * B - B * A ≠ 0 := by
    intro h0
    have hA_mem : A ∈ Z2 A B := ⟨rfl, (sub_eq_zero.mp h0).symm⟩
    rw [hZ2_eq, Submodule.mem_span_singleton] at hA_mem
    obtain ⟨c, hc⟩ := hA_mem
    exact hA_nsc c hc.symm
  let v0 : Mat3 K × Mat3 K := (1, 0)
  let v1 : Mat3 K × Mat3 K := (0, 1)
  let v2 : Mat3 K × Mat3 K := (A, B)
  have hW_eq : Wsub A B = Submodule.span K (Set.range (![v0, v1, v2] : Fin 3 → Mat3 K × Mat3 K)) := by
    apply le_antisymm
    · rintro ⟨C, D⟩ ⟨hAC, hBD, hmix⟩
      have hC_comb : ∃ a0 a1 a2 : K, C = a0 • 1 + a1 • A + a2 • (A * A) := by
        have hC_mem : C ∈ Submodule.span K ({1, A, A * A} : Set (Mat3 K)) := hZ1A_eq ▸ hAC
        have hset : ({1, A, A * A} : Set (Mat3 K)) = Set.range (![1, A, A * A] : Fin 3 → Mat3 K) := by
          ext X; constructor
          · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        rw [hset, Submodule.mem_span_range_iff_exists_fun] at hC_mem
        obtain ⟨c, hc⟩ := hC_mem
        have h2 : (![1, A, A * A] : Fin 3 → Mat3 K) 2 = A * A := rfl
        exact ⟨c 0, c 1, c 2, by simpa [Fin.sum_univ_three, h2] using hc.symm⟩
      have hD_comb : ∃ b0 b1 b2 : K, D = b0 • 1 + b1 • B + b2 • (B * B) := by
        have hD_mem : D ∈ Submodule.span K ({1, B, B * B} : Set (Mat3 K)) := hZ1B_eq ▸ hBD
        have hset : ({1, B, B * B} : Set (Mat3 K)) = Set.range (![1, B, B * B] : Fin 3 → Mat3 K) := by
          ext X; constructor
          · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        rw [hset, Submodule.mem_span_range_iff_exists_fun] at hD_mem
        obtain ⟨c, hc⟩ := hD_mem
        have h2 : (![1, B, B * B] : Fin 3 → Mat3 K) 2 = B * B := rfl
        exact ⟨c 0, c 1, c 2, by simpa [Fin.sum_univ_three, h2] using hc.symm⟩
      obtain ⟨a0, a1, a2, hCeq⟩ := hC_comb
      obtain ⟨b0, b1, b2, hDeq⟩ := hD_comb
      -- Key 5-line identity: `X = b2 • B - a2 • A`, `lam = b1 - a1` satisfies `X [A,B] + [A,B] X + lam [A,B] = 0`!
      let X : Mat3 K := (-a2) • A + b2 • B
      let lam : K := b1 - a1
      have hXid : X * (A * B - B * A) + (A * B - B * A) * X + lam • (A * B - B * A) = 0 := by
        have hmix0 : (A * D - D * A) + (B * C - C * B) = 0 := by rw [hmix]; abel
        rw [hCeq, hDeq] at hmix0
        dsimp only [X, lam]
        have heq : ((-a2) • A + b2 • B) * (A * B - B * A) + (A * B - B * A) * ((-a2) • A + b2 • B) +
            (b1 - a1) • (A * B - B * A) =
            (A * (b0 • 1 + b1 • B + b2 • (B * B)) - (b0 • 1 + b1 • B + b2 • (B * B)) * A) +
            (B * (a0 • 1 + a1 • A + a2 • (A * A)) - (a0 • 1 + a1 • A + a2 • (A * A)) * B) := by
          simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
            one_mul, mul_one, mul_assoc]
          module
        rw [heq, hmix0]
      have ha2b2 : a2 = 0 ∧ b2 = 0 := by
        by_contra hnz
        have hne : -a2 ≠ 0 ∨ b2 ≠ 0 := by
          by_cases ha2 : a2 = 0
          · right; intro hb2; exact hnz ⟨ha2, hb2⟩
          · left; exact neg_ne_zero.mpr ha2
        -- Pick `Y` so `(X, Y)` is a `GL_2`-transform of `(A, B)`, hence `Z2 X Y = Z2 A B = K•1`!
        have hX_Z2 : X * X + lam • X ∈ Z2 A B := by
          by_cases ha2 : a2 = 0
          · have hb2 : b2 ≠ 0 := by intro hb2; exact hnz ⟨ha2, hb2⟩
            have hXeq : X = b2 • B := by simp [X, ha2]
            have hcommB : B * (X * X + lam • X) = (X * X + lam • X) * B := by
              rw [hXeq]; simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
            have hcommA : A * (X * X + lam • X) = (X * X + lam • X) * A := by
              apply sub_eq_zero.mp
              have h1 : A * (X * X + lam • X) - (X * X + lam • X) * A =
                  b2 • (X * (A * B - B * A) + (A * B - B * A) * X + lam • (A * B - B * A)) := by
                rw [hXeq]
                simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
                  smul_add, smul_sub, smul_smul, mul_assoc]
                module
              rw [h1, hXid, smul_zero]
            exact ⟨hcommA, hcommB⟩
          · have hΔ : (-a2) * 1 - b2 * 0 ≠ 0 := by simpa using neg_ne_zero.mpr ha2
            rw [← Z2_gl2 hΔ A B]
            have hYeq : (0 : K) • A + (1 : K) • B = B := by simp
            rw [hYeq]
            refine ⟨?_, ?_⟩
            · change X * (X * X + lam • X) = (X * X + lam • X) * X
              simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
            · change B * (X * X + lam • X) = (X * X + lam • X) * B
              apply sub_eq_zero.mp
              have h1 : B * (X * X + lam • X) - (X * X + lam • X) * B =
                  a2 • (X * (A * B - B * A) + (A * B - B * A) * X + lam • (A * B - B * A)) := by
                dsimp only [X]
                simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
                  smul_add, smul_sub, smul_smul, mul_assoc]
                module
              rw [h1, hXid, smul_zero]
        rw [hZ2_eq, Submodule.mem_span_singleton] at hX_Z2
        obtain ⟨c, hc⟩ := hX_Z2
        have hX_nsc : ∀ s : K, X ≠ s • 1 := by
          intro s hs
          have h012 := Fintype.linearIndependent_iff.mp hind ![s, a2, -b2] (by
            rw [Fin.sum_univ_three]
            change s • (1 : Mat3 K) + a2 • A + (-b2) • B = 0
            have : s • (1 : Mat3 K) = (-a2) • A + b2 • B := hs.symm
            rw [this]; module)
          rcases hne with h1 | h2
          · exact h1 (neg_eq_zero.mpr (h012 1))
          · exact h2 (neg_eq_zero.mp (h012 2))
        have hX_dep : ∃ α β : K, X * X = α • X + β • 1 :=
          ⟨-lam, c, by rw [neg_smul]; calc X * X = (X * X + lam • X) - lam • X := by abel
            _ = c • 1 - lam • X := by rw [← hc]
            _ = -(lam • X) + c • 1 := by abel⟩
        exact hnrk (-a2) b2 hne (isRk1Mod_of_quad_dep hX_nsc hX_dep)
      have ha1b1 : a1 = b1 := by
        have hX0 : X = 0 := by simp [X, ha2b2.1, ha2b2.2]
        rw [hX0, zero_mul, mul_zero, add_zero, zero_add] at hXid
        exact (sub_eq_zero.mp ((smul_eq_zero.mp hXid).resolve_right hAB_ne)).symm
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![a0, b0, a1], ?_⟩
      apply Prod.ext
      · simp [Fin.sum_univ_three, v0, v1, v2, hCeq, ha2b2.1]
      · simp [Fin.sum_univ_three, v0, v1, v2, hDeq, ha2b2.2, ha1b1]
    · rw [Submodule.span_le]
      rintro X ⟨i, rfl⟩
      fin_cases i
      · exact ⟨by change A * 1 = 1 * A; simp, by change B * 0 = 0 * B; simp,
          by change A * 0 - 0 * A = 1 * B - B * 1; simp⟩
      · exact ⟨by change A * 0 = 0 * A; simp, by change B * 1 = 1 * B; simp,
          by change A * 1 - 1 * A = 0 * B - B * 0; simp⟩
      · exact ⟨rfl, rfl, by change A * B - B * A = A * B - B * A; rfl⟩
  have hli3 : LinearIndependent K (![v0, v1, v2] : Fin 3 → Mat3 K × Mat3 K) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hfst : g 0 • (1 : Mat3 K) + g 2 • A = 0 := by
      have h := congrArg Prod.fst hg
      rw [Fin.sum_univ_three] at h
      simpa [v0, v1, v2] using h
    have hsnd : g 1 • (1 : Mat3 K) + g 2 • B = 0 := by
      have h := congrArg Prod.snd hg
      rw [Fin.sum_univ_three] at h
      simpa [v0, v1, v2] using h
    have hg02 := Fintype.linearIndependent_iff.mp hind ![g 0, g 2, 0] (by
      have h2' : (![1, A, B] : Fin 3 → Mat3 K) 2 = B := rfl
      have hc2 : (![g 0, g 2, (0 : K)] : Fin 3 → K) 2 = 0 := rfl
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, h2', hc2, zero_smul, add_zero]
      exact hfst)
    have hg0 : g 0 = 0 := hg02 0
    have hg2 : g 2 = 0 := hg02 1
    have hg1 : g 1 = 0 := by
      simp only [hg2, zero_smul, add_zero] at hsnd
      exact (smul_eq_zero.mp hsnd).resolve_right one_ne_zero
    intro i; fin_cases i <;> assumption
  rw [dDim, hW_eq, finrank_span_eq_card hli3, Fintype.card_fin]

/-- Transpose version of `vec2_annihil_zero`: if `M1, M2` satisfy `hker` and `him`, then so do
`M1ᵀ, M2ᵀ`. -/
private lemma vec2_annihil_zero_transpose {M1 M2 : Matrix (Fin 2) (Fin 2) K}
    (hker : ∀ w : Fin 2 → K, M1.mulVec w = 0 → M2.mulVec w = 0 → w = 0)
    (him : ∀ u : Fin 2 → K, u ≠ 0 →
      ¬ ((∀ x, ∃ c : K, M1.mulVec x = c • u) ∧ (∀ x, ∃ c : K, M2.mulVec x = c • u)))
    {v1 v2 : Fin 2 → K}
    (h1 : M1ᵀ.mulVec v1 = 0) (h2 : M2ᵀ.mulVec v2 = 0)
    (h3 : M1ᵀ.mulVec v2 + M2ᵀ.mulVec v1 = 0) : v1 = 0 ∧ v2 = 0 := by
  apply vec2_annihil_zero (M1 := M1ᵀ) (M2 := M2ᵀ) _ _ h1 h2 h3
  · intro w hw1 hw2
    by_contra hw_ne
    let u : Fin 2 → K := ![w 1, -w 0]
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hw_ne
      ext i; fin_cases i
      · exact neg_eq_zero.mp (congrFun hu0 1)
      · exact congrFun hu0 0
    have hmul : ∀ M : Matrix (Fin 2) (Fin 2) K, Mᵀ.mulVec w = 0 →
        ∀ x : Fin 2 → K, ∃ c : K, M.mulVec x = c • u := by
      intro M hM x
      have h0 := congrFun hM 0
      have h1 := congrFun hM 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, Pi.zero_apply] at h0 h1
      have hdot : w 0 * M.mulVec x 0 + w 1 * M.mulVec x 1 = 0 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination x 0 * h0 + x 1 * h1
      by_cases hw1_ne : w 1 ≠ 0
      · refine ⟨M.mulVec x 0 / w 1, ?_⟩
        ext i; fin_cases i
        · simp [u, div_mul_cancel₀ _ hw1_ne]
        · simp only [Pi.smul_apply, smul_eq_mul, u, Matrix.cons_val_one, Matrix.head_cons]
          have : w 1 * (M.mulVec x 1) = w 1 * (M.mulVec x 0 / w 1 * -w 0) := by
            have hdiv : w 1 * (M.mulVec x 0 / w 1) = M.mulVec x 0 := mul_div_cancel₀ _ hw1_ne
            linear_combination hdot + w 0 * hdiv
          exact mul_left_cancel₀ hw1_ne this
      · push Not at hw1_ne
        have hw0_ne : w 0 ≠ 0 := fun hw0 => hw_ne (by ext i; fin_cases i <;> assumption)
        have hx0 : M.mulVec x 0 = 0 := by
          simp only [hw1_ne, zero_mul, add_zero] at hdot
          exact (mul_eq_zero.mp hdot).resolve_left hw0_ne
        refine ⟨-(M.mulVec x 1 / w 0), ?_⟩
        ext i; fin_cases i
        · simp [u, hw1_ne, hx0]
        · simp [u]; field_simp [hw0_ne]
    exact him u hu_ne ⟨hmul M1 hw1, hmul M2 hw2⟩
  · intro u hu_ne ⟨hM1, hM2⟩
    let w : Fin 2 → K := ![u 1, -u 0]
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hu_ne
      ext i; fin_cases i
      · exact neg_eq_zero.mp (congrFun hw0 1)
      · exact congrFun hw0 0
    have hkill : ∀ M : Matrix (Fin 2) (Fin 2) K, (∀ x, ∃ c : K, Mᵀ.mulVec x = c • u) →
        M.mulVec w = 0 := by
      intro M hM
      ext i
      obtain ⟨c, hc⟩ := hM (Pi.single i 1)
      have hc0 := congrFun hc 0
      have hc1 := congrFun hc 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hc0 hc1 ⊢
      fin_cases i <;>
        (simp [w] at hc0 hc1 ⊢; linear_combination u 1 * hc0 - u 0 * hc1)
    exact hw_ne (hker w (hkill M1 hM1) (hkill M2 hM2))

/-- In `M_2(K)`, the centralizer of any non-scalar matrix `A` is `span(1, A)`. -/
private lemma mat2_comm_eq_span {A C : Matrix (Fin 2) (Fin 2) K}
    (hnsc : ∀ c : K, A ≠ c • 1) (hcomm : A * C = C * A) :
    ∃ α β : K, C = α • 1 + β • A := by
  have h00 := congrFun (congrFun hcomm 0) 0
  have h01 := congrFun (congrFun hcomm 0) 1
  have h10 := congrFun (congrFun hcomm 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
  by_cases h01A : A 0 1 ≠ 0
  · refine ⟨C 0 0 - A 0 0 * (C 0 1 / A 0 1), C 0 1 / A 0 1, ?_⟩
    ext i j; fin_cases i <;> fin_cases j
    · simp; ring
    · simp; field_simp [h01A]
    · simp
      have : A 0 1 * C 1 0 = C 0 1 * A 1 0 := by linear_combination h00
      field_simp [h01A]; linear_combination this
    · simp
      have : A 0 1 * C 1 1 = A 0 1 * C 0 0 - (A 0 0 - A 1 1) * C 0 1 := by linear_combination h01
      field_simp [h01A]; linear_combination this
  · push Not at h01A
    by_cases h10A : A 1 0 ≠ 0
    · refine ⟨C 0 0 - A 0 0 * (C 1 0 / A 1 0), C 1 0 / A 1 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j
      · simp; ring
      · simp [h01A]
        have : C 0 1 * A 1 0 = 0 := by linear_combination -h00 + C 1 0 * h01A
        exact (mul_eq_zero.mp this).resolve_right h10A
      · simp; field_simp [h10A]
      · simp
        have : A 1 0 * C 1 1 = A 1 0 * C 0 0 - (A 0 0 - A 1 1) * C 1 0 := by linear_combination -h10
        field_simp [h10A]; linear_combination this
    · push Not at h10A
      have hdiag : A 0 0 - A 1 1 ≠ 0 := by
        intro h0
        apply hnsc (A 0 0)
        ext i j; fin_cases i <;> fin_cases j <;> simp [h01A, h10A]
        exact (sub_eq_zero.mp h0).symm
      have hc01 : C 0 1 = 0 := by
        have : (A 0 0 - A 1 1) * C 0 1 = 0 := by linear_combination h01 + (C 0 0 - C 1 1) * h01A
        exact (mul_eq_zero.mp this).resolve_left hdiag
      have hc10 : C 1 0 = 0 := by
        have : (A 0 0 - A 1 1) * C 1 0 = 0 := by linear_combination -h10 + (C 0 0 - C 1 1) * h10A
        exact (mul_eq_zero.mp this).resolve_left hdiag
      refine ⟨(A 0 0 * C 1 1 - A 1 1 * C 0 0) / (A 0 0 - A 1 1),
              (C 0 0 - C 1 1) / (A 0 0 - A 1 1), ?_⟩
      ext i j; fin_cases i <;> fin_cases j
      · simp; field_simp [hdiag]; ring
      · simp [h01A, hc01]
      · simp [h10A, hc10]
      · simp; field_simp [hdiag]; ring

/-- Helper: if `Wsub A B ≃ₗ (Fin 5 → K)` via coordinates where `D = 0` forces coordinates `2, 3, 4`
to vanish and `(v0 • 1 + v1 • X, 0)` lies in `Wsub A B` with `X` non-scalar, then `zDim A B = 2`. -/
private lemma zDim_eq_two_of_Z2_equiv {A B : Mat3 K}
    (e : Z2 A B ≃ₗ[K] (Fin 2 → K)) : zDim A B = 2 := by
  rw [zDim, e.finrank_eq, Module.finrank_fin_fun]

/-- Helper for `E00` normal form: block structure of any `(C, D) ∈ Wsub A' B'`. -/
private lemma E00_W_struct {A' B' : Mat3 K}
    (hA'00 : A' 0 0 = 0) (hA'01 : A' 0 1 = 0) (hA'02 : A' 0 2 = 0) (hA'10 : A' 1 0 = 0) (hA'20 : A' 2 0 = 0)
    (hB'00 : B' 0 0 = 0) (hB'01 : B' 0 1 = 0) (hB'02 : B' 0 2 = 0) (hB'10 : B' 1 0 = 0) (hB'20 : B' 2 0 = 0)
    (hind' : LinearIndependent K (![1, A', B'] : Fin 3 → Mat3 K))
    (hnc' : A' * B' ≠ B' * A') (hnstar' : ¬ IsStar A' B')
    {C D : Mat3 K} (hCD : (C, D) ∈ Wsub A' B') :
    C 0 1 = 0 ∧ C 0 2 = 0 ∧ C 1 0 = 0 ∧ C 2 0 = 0 ∧
    D 0 1 = 0 ∧ D 0 2 = 0 ∧ D 1 0 = 0 ∧ D 2 0 = 0 ∧
    ∃ α1 α2 β : K,
      Matrix.of ![![C 1 1, C 1 2], ![C 2 1, C 2 2]] =
        α1 • (1 : Matrix (Fin 2) (Fin 2) K) + β • Matrix.of ![![A' 1 1, A' 1 2], ![A' 2 1, A' 2 2]] ∧
      Matrix.of ![![D 1 1, D 1 2], ![D 2 1, D 2 2]] =
        α2 • (1 : Matrix (Fin 2) (Fin 2) K) + β • Matrix.of ![![B' 1 1, B' 1 2], ![B' 2 1, B' 2 2]] := by
  let A₀ : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![A' 1 1, A' 1 2], ![A' 2 1, A' 2 2]]
  let B₀ : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![B' 1 1, B' 1 2], ![B' 2 1, B' 2 2]]
  have hnc0 : A₀ * B₀ ≠ B₀ * A₀ := by
    intro heq
    apply hnc'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hA'00, hA'01, hA'02, hA'10, hA'20,
        hB'00, hB'01, hB'02, hB'10, hB'20]
    · have h := congrFun (congrFun heq 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h; simpa [A₀, B₀] using h
    · have h := congrFun (congrFun heq 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h; simpa [A₀, B₀] using h
    · have h := congrFun (congrFun heq 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h; simpa [A₀, B₀] using h
    · have h := congrFun (congrFun heq 1) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h; simpa [A₀, B₀] using h
  have hA₀_nsc : ∀ c : K, A₀ ≠ c • 1 := by
    intro c hc; apply hnc0; rw [hc]; simp [smul_mul_assoc, mul_smul_comm]
  have hB₀_nsc : ∀ c : K, B₀ ≠ c • 1 := by
    intro c hc; apply hnc0; rw [hc]; simp [smul_mul_assoc, mul_smul_comm]
  have hker0 : ∀ w : Fin 2 → K, A₀.mulVec w = 0 → B₀.mulVec w = 0 → w = 0 := by
    intro w hwA hwB
    by_contra hw_ne
    let v3 : Vec3 K := ![0, w 1, -w 0]
    have hv3_ne : v3 ≠ 0 := by
      intro hv0; apply hw_ne; ext i; fin_cases i
      · exact neg_eq_zero.mp (congrFun hv0 2)
      · exact congrFun hv0 1
    have hrow : ∀ M : Mat3 K, M 0 0 = 0 → M 0 1 = 0 → M 0 2 = 0 → M 1 0 = 0 → M 2 0 = 0 →
        (Matrix.of ![![M 1 1, M 1 2], ![M 2 1, M 2 2]]).mulVec w = 0 →
        ∃ u : Vec3 K, M = outer3 u v3 := by
      intro M h00 h01 h02 h10 h20 hMw
      have hr0 := congrFun hMw 0
      have hr1 := congrFun hMw 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.zero_apply] at hr0 hr1
      by_cases hw1 : w 1 ≠ 0
      · refine ⟨![0, M 1 1 / w 1, M 2 1 / w 1], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [outer3, v3, h00, h01, h02, h10, h20]
        · field_simp [hw1]
        · field_simp [hw1]; linear_combination hr0
        · field_simp [hw1]
        · field_simp [hw1]; linear_combination hr1
      · push Not at hw1
        have hw0 : w 0 ≠ 0 := fun h0 => hw_ne (by ext i; fin_cases i <;> assumption)
        have hm11 : M 1 1 = 0 := by simp [hw1] at hr0; exact hr0.resolve_right hw0
        have hm21 : M 2 1 = 0 := by simp [hw1] at hr1; exact hr1.resolve_right hw0
        refine ⟨![0, -(M 1 2 / w 0), -(M 2 2 / w 0)], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [outer3, v3, hw1, h00, h01, h02, h10, h20, hm11, hm21]
        · field_simp [hw0]
        · field_simp [hw0]
    obtain ⟨u1, hu1⟩ := hrow A' hA'00 hA'01 hA'02 hA'10 hA'20 hwA
    obtain ⟨u2, hu2⟩ := hrow B' hB'00 hB'01 hB'02 hB'10 hB'20 hwB
    have hli_u : LinearIndependent K (![u1, u2] : Fin 2 → Vec3 K) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have h012 := Fintype.linearIndependent_iff.mp hind' ![0, g 0, g 1] (by
        rw [Fin.sum_univ_three]
        change (0 : K) • (1 : Mat3 K) + g 0 • A' + g 1 • B' = 0
        rw [zero_smul, zero_add, hu1, hu2]
        ext i j
        have hi := congrFun hg i
        simp only [Matrix.add_apply, Matrix.smul_apply, outer3, Matrix.of_apply, smul_eq_mul,
          Matrix.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hi ⊢
        linear_combination v3 j * hi)
      intro i; fin_cases i
      · exact h012 1
      · exact h012 2
    exact hnstar' (Or.inr ⟨v3, u1, u2, hv3_ne, hli_u,
      ⟨0, by simp [hu1]; ext i j; simp [outer3, mul_comm]⟩,
      ⟨0, by simp [hu2]; ext i j; simp [outer3, mul_comm]⟩⟩)
  have him0 : ∀ u : Fin 2 → K, u ≠ 0 →
      ¬ ((∀ x, ∃ c : K, A₀.mulVec x = c • u) ∧ (∀ x, ∃ c : K, B₀.mulVec x = c • u)) := by
    intro u hu_ne ⟨hA_im, hB_im⟩
    let u3 : Vec3 K := ![0, u 0, u 1]
    have hu3_ne : u3 ≠ 0 := by
      intro hu0; apply hu_ne; ext i; fin_cases i
      · exact congrFun hu0 1
      · exact congrFun hu0 2
    have hcol : ∀ M : Mat3 K, M 0 0 = 0 → M 0 1 = 0 → M 0 2 = 0 → M 1 0 = 0 → M 2 0 = 0 →
        (∀ x, ∃ c : K, (Matrix.of ![![M 1 1, M 1 2], ![M 2 1, M 2 2]]).mulVec x = c • u) →
        ∃ v : Vec3 K, M = outer3 u3 v := by
      intro M h00 h01 h02 h10 h20 hMim
      obtain ⟨c0, hc0⟩ := hMim ![1, 0]
      obtain ⟨c1, hc1⟩ := hMim ![0, 1]
      refine ⟨![0, c0, c1], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [outer3, u3, h00, h01, h02, h10, h20]
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hc0 0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hc1 0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hc0 1
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hc1 1
    obtain ⟨v1, hv1⟩ := hcol A' hA'00 hA'01 hA'02 hA'10 hA'20 hA_im
    obtain ⟨v2, hv2⟩ := hcol B' hB'00 hB'01 hB'02 hB'10 hB'20 hB_im
    have hli_v : LinearIndependent K (![v1, v2] : Fin 2 → Vec3 K) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have h012 := Fintype.linearIndependent_iff.mp hind' ![0, g 0, g 1] (by
        rw [Fin.sum_univ_three]
        change (0 : K) • (1 : Mat3 K) + g 0 • A' + g 1 • B' = 0
        rw [zero_smul, zero_add, hv1, hv2]
        ext i j
        have hj := congrFun hg j
        simp only [Matrix.add_apply, Matrix.smul_apply, outer3, Matrix.of_apply, smul_eq_mul,
          Matrix.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hj ⊢
        linear_combination u3 i * hj)
      intro i; fin_cases i
      · exact h012 1
      · exact h012 2
    exact hnstar' (Or.inl ⟨u3, v1, v2, hu3_ne, hli_v, ⟨0, by simp [hv1]⟩, ⟨0, by simp [hv2]⟩⟩)
  rcases hCD with ⟨h1, h2, h3⟩
  have hcol : (![C 1 0, C 2 0] : Fin 2 → K) = 0 ∧ (![D 1 0, D 2 0] : Fin 2 → K) = 0 := by
    apply vec2_annihil_zero hker0 him0
    · ext i; fin_cases i
      · simpa [A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_three,
          hA'00, hA'01, hA'02, hA'10, hA'20] using congrFun (congrFun h1 1) 0
      · simpa [A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_three,
          hA'00, hA'01, hA'02, hA'10, hA'20] using congrFun (congrFun h1 2) 0
    · ext i; fin_cases i
      · simpa [B₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_three,
          hB'00, hB'01, hB'02, hB'10, hB'20] using congrFun (congrFun h2 1) 0
      · simpa [B₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_three,
          hB'00, hB'01, hB'02, hB'10, hB'20] using congrFun (congrFun h2 2) 0
    · ext i; fin_cases i
      · have := congrFun (congrFun h3 1) 0
        simp [Matrix.mul_apply, Fin.sum_univ_three, hA'00, hA'01, hA'02,
          hA'10, hA'20, hB'00, hB'01, hB'02, hB'10, hB'20] at this
        simp [A₀, B₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination this
      · have := congrFun (congrFun h3 2) 0
        simp [Matrix.mul_apply, Fin.sum_univ_three, hA'00, hA'01, hA'02,
          hA'10, hA'20, hB'00, hB'01, hB'02, hB'10, hB'20] at this
        simp [A₀, B₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination this
  have hrow : (![C 0 1, C 0 2] : Fin 2 → K) = 0 ∧ (![D 0 1, D 0 2] : Fin 2 → K) = 0 := by
    apply vec2_annihil_zero_transpose hker0 him0
    · ext i; fin_cases i
      · have := (congrFun (congrFun h1 0) 1).symm
        simp [Matrix.mul_apply, Fin.sum_univ_three, hA'00, hA'01, hA'02, hA'10, hA'20] at this
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, Pi.zero_apply]
        simp [A₀]; linear_combination this
      · have := (congrFun (congrFun h1 0) 2).symm
        simp [Matrix.mul_apply, Fin.sum_univ_three, hA'00, hA'01, hA'02, hA'10, hA'20] at this
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, Pi.zero_apply]
        simp [A₀]; linear_combination this
    · ext i; fin_cases i
      · have := (congrFun (congrFun h2 0) 1).symm
        simp [Matrix.mul_apply, Fin.sum_univ_three, hB'00, hB'01, hB'02, hB'10, hB'20] at this
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, Pi.zero_apply]
        simp [B₀]; linear_combination this
      · have := (congrFun (congrFun h2 0) 2).symm
        simp [Matrix.mul_apply, Fin.sum_univ_three, hB'00, hB'01, hB'02, hB'10, hB'20] at this
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, Pi.zero_apply]
        simp [B₀]; linear_combination this
    · ext i; fin_cases i
      · have := congrFun (congrFun h3 0) 1
        simp [Matrix.mul_apply, Fin.sum_univ_three, hA'00, hA'01, hA'02,
          hA'10, hA'20, hB'00, hB'01, hB'02, hB'10, hB'20] at this
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, Pi.zero_apply]
        simp [A₀, B₀]; linear_combination -this
      · have := congrFun (congrFun h3 0) 2
        simp [Matrix.mul_apply, Fin.sum_univ_three, hA'00, hA'01, hA'02,
          hA'10, hA'20, hB'00, hB'01, hB'02, hB'10, hB'20] at this
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, Pi.zero_apply]
        simp [A₀, B₀]; linear_combination -this
  have hc10 : C 1 0 = 0 := congrFun hcol.1 0
  have hc20 : C 2 0 = 0 := congrFun hcol.1 1
  have hd10 : D 1 0 = 0 := congrFun hcol.2 0
  have hd20 : D 2 0 = 0 := congrFun hcol.2 1
  have hc01 : C 0 1 = 0 := congrFun hrow.1 0
  have hc02 : C 0 2 = 0 := congrFun hrow.1 1
  have hd01 : D 0 1 = 0 := congrFun hrow.2 0
  have hd02 : D 0 2 = 0 := congrFun hrow.2 1
  let C₀ : Matrix (Fin 2) (Fin 2) K := ![![C 1 1, C 1 2], ![C 2 1, C 2 2]]
  let D₀ : Matrix (Fin 2) (Fin 2) K := ![![D 1 1, D 1 2], ![D 2 1, D 2 2]]
  have hAC0 : A₀ * C₀ = C₀ * A₀ := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have h := congrFun (congrFun h1 i.succ) j.succ
    fin_cases i <;> fin_cases j <;>
      simpa [A₀, C₀, Matrix.mul_apply, Fin.sum_univ_three,
        hA'00, hA'01, hA'02, hA'10, hA'20, hc01, hc02, hc10, hc20] using h
  have hBD0 : B₀ * D₀ = D₀ * B₀ := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have h := congrFun (congrFun h2 i.succ) j.succ
    fin_cases i <;> fin_cases j <;>
      simpa [B₀, D₀, Matrix.mul_apply, Fin.sum_univ_three,
        hB'00, hB'01, hB'02, hB'10, hB'20, hd01, hd02, hd10, hd20] using h
  have hmix0 : A₀ * D₀ - D₀ * A₀ = C₀ * B₀ - B₀ * C₀ := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
    have h := congrFun (congrFun h3 i.succ) j.succ
    fin_cases i <;> fin_cases j <;>
      simpa [A₀, B₀, C₀, D₀, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three,
        hA'00, hA'01, hA'02, hA'10, hA'20, hB'00, hB'01, hB'02, hB'10, hB'20,
        hc01, hc02, hc10, hc20, hd01, hd02, hd10, hd20] using h
  obtain ⟨α1, β1, hC₀⟩ := mat2_comm_eq_span hA₀_nsc hAC0
  obtain ⟨α2, β2, hD₀⟩ := mat2_comm_eq_span hB₀_nsc hBD0
  have hβ : β1 = β2 := by
    rw [hC₀, hD₀] at hmix0
    have hcomm0 : (β2 - β1) • (A₀ * B₀ - B₀ * A₀) = 0 := by
      have h1' : A₀ * (α2 • 1 + β2 • B₀) - (α2 • 1 + β2 • B₀) * A₀ =
          β2 • (A₀ * B₀ - B₀ * A₀) := by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_sub]
        module
      have h2' : (α1 • 1 + β1 • A₀) * B₀ - B₀ * (α1 • 1 + β1 • A₀) =
          β1 • (A₀ * B₀ - B₀ * A₀) := by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_sub]
        module
      rw [h1', h2'] at hmix0
      rw [sub_smul, hmix0, sub_self]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hcomm0).resolve_right (sub_ne_zero.mpr hnc0))).symm
  exact ⟨hc01, hc02, hc10, hc20, hd01, hd02, hd10, hd20, α1, α2, β1, hC₀, hβ ▸ hD₀⟩

/-- Normal form 1 for Theorem 3.3: `A, B ∈ Z1 (E3 0 0)` non-commuting, non-star. -/
private lemma zDim_and_dDim_in_Z1_E00 {A B : Mat3 K}
    (hind : LinearIndependent K (![1, A, B] : Fin 3 → Mat3 K))
    (hnc : A * B ≠ B * A) (hnstar : ¬ IsStar A B)
    (hA0 : A ∈ Z1 (E3 (K := K) 0 0)) (hB0 : B ∈ Z1 (E3 (K := K) 0 0)) :
    zDim A B = 2 ∧ dDim A B = 5 := by
  let A' : Mat3 K := A + (-A 0 0) • 1
  let B' : Mat3 K := B + (-B 0 0) • 1
  have hz_eq : zDim A B = zDim A' B' := (zDim_add_smul_one A B (-A 0 0) (-B 0 0)).symm
  have hd_eq : dDim A B = dDim A' B' := (dDim_add_smul_one A B (-A 0 0) (-B 0 0)).symm
  rw [hz_eq, hd_eq]
  have hA'00 : A' 0 0 = 0 := by simp [A']
  have hB'00 : B' 0 0 = 0 := by simp [B']
  have hA'_Z : E3 (K := K) 0 0 * A' = A' * E3 (K := K) 0 0 := by
    have h1 : E3 (K := K) 0 0 * A = A * E3 (K := K) 0 0 := hA0
    simp only [A', mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h1]
  have hB'_Z : E3 (K := K) 0 0 * B' = B' * E3 (K := K) 0 0 := by
    have h1 : E3 (K := K) 0 0 * B = B * E3 (K := K) 0 0 := hB0
    simp only [B', mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h1]
  have hA'01 : A' 0 1 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hA'_Z 0) 1
  have hA'02 : A' 0 2 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hA'_Z 0) 2
  have hA'10 : A' 1 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun hA'_Z 1) 0).symm
  have hA'20 : A' 2 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun hA'_Z 2) 0).symm
  have hB'01 : B' 0 1 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hB'_Z 0) 1
  have hB'02 : B' 0 2 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hB'_Z 0) 2
  have hB'10 : B' 1 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun hB'_Z 1) 0).symm
  have hB'20 : B' 2 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun hB'_Z 2) 0).symm
  have hind' : LinearIndependent K (![1, A', B'] : Fin 3 → Mat3 K) := by
    rw [Fintype.linearIndependent_iff] at hind ⊢
    intro g hg
    rw [Fin.sum_univ_three] at hg
    change g 0 • (1 : Mat3 K) + g 1 • A' + g 2 • B' = 0 at hg
    have hsum : (g 0 - g 1 * A 0 0 - g 2 * B 0 0) • (1 : Mat3 K) + g 1 • A + g 2 • B = 0 := by
      dsimp only [A', B'] at hg; rw [← hg]; module
    have h012 := hind ![g 0 - g 1 * A 0 0 - g 2 * B 0 0, g 1, g 2] (by
      rw [Fin.sum_univ_three]; exact hsum)
    have hg1 : g 1 = 0 := h012 1
    have hg2 : g 2 = 0 := h012 2
    have hg0 : g 0 = 0 := by have := h012 0; simp [hg1, hg2] at this; exact this
    intro i; fin_cases i <;> assumption
  have hnc' : A' * B' ≠ B' * A' := by
    intro heq
    apply hnc
    have hsub : A' * B' - B' * A' = 0 := sub_eq_zero.mpr heq
    dsimp only [A', B'] at hsub
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at hsub
    apply sub_eq_zero.mp; rw [← hsub]; module
  have hnstar' : ¬ IsStar A' B' := fun h =>
    hnstar (by
      have h1 := isStar_add_smul_one h (A 0 0) (B 0 0)
      have hAeq : A' + A 0 0 • 1 = A := by dsimp only [A']; module
      have hBeq : B' + B 0 0 • 1 = B := by dsimp only [B']; module
      rwa [hAeq, hBeq] at h1)
  let A₀ : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![A' 1 1, A' 1 2], ![A' 2 1, A' 2 2]]
  let B₀ : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![B' 1 1, B' 1 2], ![B' 2 1, B' 2 2]]
  have hnc0 : A₀ * B₀ ≠ B₀ * A₀ := by
    intro heq; apply hnc'; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hA'00, hA'01, hA'02, hA'10, hA'20,
        hB'00, hB'01, hB'02, hB'10, hB'20]
    · have h := congrFun (congrFun heq 0) 0; simp only [Matrix.mul_apply, Fin.sum_univ_two] at h; simpa [A₀, B₀] using h
    · have h := congrFun (congrFun heq 0) 1; simp only [Matrix.mul_apply, Fin.sum_univ_two] at h; simpa [A₀, B₀] using h
    · have h := congrFun (congrFun heq 1) 0; simp only [Matrix.mul_apply, Fin.sum_univ_two] at h; simpa [A₀, B₀] using h
    · have h := congrFun (congrFun heq 1) 1; simp only [Matrix.mul_apply, Fin.sum_univ_two] at h; simpa [A₀, B₀] using h
  have hA₀_nsc : ∀ c : K, A₀ ≠ c • 1 := fun c hc => hnc0 (by rw [hc]; simp [smul_mul_assoc, mul_smul_comm])
  have hB₀_nsc : ∀ c : K, B₀ ≠ c • 1 := fun c hc => hnc0 (by rw [hc]; simp [smul_mul_assoc, mul_smul_comm])
  have hW_struct : ∀ C D : Mat3 K, (C, D) ∈ Wsub A' B' →
      C 0 1 = 0 ∧ C 0 2 = 0 ∧ C 1 0 = 0 ∧ C 2 0 = 0 ∧
      D 0 1 = 0 ∧ D 0 2 = 0 ∧ D 1 0 = 0 ∧ D 2 0 = 0 ∧
      ∃ α1 α2 β : K,
        Matrix.of ![![C 1 1, C 1 2], ![C 2 1, C 2 2]] = α1 • 1 + β • A₀ ∧
        Matrix.of ![![D 1 1, D 1 2], ![D 2 1, D 2 2]] = α2 • 1 + β • B₀ :=
    fun _ _ hCD =>
      E00_W_struct hA'00 hA'01 hA'02 hA'10 hA'20 hB'00 hB'01 hB'02 hB'10 hB'20 hind' hnc' hnstar' hCD
  -- Part 1: `zDim A' B' = 2` (since `Z2 A' B' = span(E00, E11 + E22)`!).
  let I2 : Mat3 K := 1 - E3 0 0
  have hI2A : A' * I2 = I2 * A' := by
    dsimp only [I2]; simp only [mul_sub, sub_mul, mul_one, one_mul, hA'_Z.symm]
  have hI2B : B' * I2 = I2 * B' := by
    dsimp only [I2]; simp only [mul_sub, sub_mul, mul_one, one_mul, hB'_Z.symm]
  have hz2 : zDim A' B' = 2 := by
    have hE00_mem : E3 (K := K) 0 0 ∈ Z2 A' B' := ⟨hA'_Z.symm, hB'_Z.symm⟩
    have hI2_mem : I2 ∈ Z2 A' B' := ⟨hI2A, hI2B⟩
    let e : Z2 A' B' ≃ₗ[K] (Fin 2 → K) :=
      { toFun := fun C => ![C.1 0 0, C.1 1 1]
        invFun := fun v => ⟨v 0 • E3 0 0 + v 1 • I2,
          (Z2 A' B').add_mem ((Z2 A' B').smul_mem _ hE00_mem) ((Z2 A' B').smul_mem _ hI2_mem)⟩
        map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
        left_inv := by
          rintro ⟨C, hCA, hCB⟩
          have hCD : (C, (0 : Mat3 K)) ∈ Wsub A' B' :=
            ⟨hCA, by change B' * 0 = 0 * B'; simp,
             by change A' * 0 - 0 * A' = C * B' - B' * C; rw [mul_zero, zero_mul, sub_self, hCB, sub_self]⟩
          obtain ⟨hc01, hc02, hc10, hc20, -, -, -, -, α1, α2, β, hC₀, hD₀⟩ := hW_struct C 0 hCD
          have hβ0 : β = 0 := by
            by_contra hβne
            apply hB₀_nsc (-(α2 / β))
            have h0 : α2 • (1 : Matrix (Fin 2) (Fin 2) K) + β • B₀ = 0 := by
              rw [← hD₀]; ext i j; fin_cases i <;> fin_cases j <;> rfl
            have : β • B₀ = (-α2) • (1 : Matrix (Fin 2) (Fin 2) K) := by
              rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0
            calc B₀ = β⁻¹ • (β • B₀) := (inv_smul_smul₀ hβne _).symm
              _ = β⁻¹ • ((-α2) • (1 : Matrix (Fin 2) (Fin 2) K)) := by rw [this]
              _ = _ := by rw [smul_smul]; congr 1; ring
          rw [hβ0, zero_smul, add_zero] at hC₀
          have hc11 : C 1 1 = α1 := by simpa using congrFun (congrFun hC₀ 0) 0
          have hc12 : C 1 2 = 0 := by simpa using congrFun (congrFun hC₀ 0) 1
          have hc21 : C 2 1 = 0 := by simpa using congrFun (congrFun hC₀ 1) 0
          have hc22 : C 2 2 = α1 := by simpa using congrFun (congrFun hC₀ 1) 1
          apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
            simp [I2, E3, hc01, hc02, hc10, hc20, hc11, hc12, hc21, hc22]
        right_inv := fun v => by ext i; fin_cases i <;> simp [I2, E3] }
    exact zDim_eq_two_of_Z2_equiv e
  -- Part 2: `dDim A' B' = 5` (via explicit basis `(E00, 0), (I2, 0), (0, E00), (0, I2), (A', B')`!).
  have hd5 : dDim A' B' = 5 := by
    let b0 : Mat3 K × Mat3 K := (E3 0 0, 0)
    let b1 : Mat3 K × Mat3 K := (I2, 0)
    let b2 : Mat3 K × Mat3 K := (0, E3 0 0)
    let b3 : Mat3 K × Mat3 K := (0, I2)
    let b4 : Mat3 K × Mat3 K := (A', B')
    have hb0 : b0 ∈ Wsub A' B' := ⟨hA'_Z.symm, by change B' * 0 = 0 * B'; simp,
      by change A' * 0 - 0 * A' = E3 0 0 * B' - B' * E3 0 0; rw [mul_zero, zero_mul, sub_self, hB'_Z, sub_self]⟩
    have hb1 : b1 ∈ Wsub A' B' := ⟨hI2A, by change B' * 0 = 0 * B'; simp,
      by change A' * 0 - 0 * A' = I2 * B' - B' * I2; rw [mul_zero, zero_mul, sub_self, hI2B, sub_self]⟩
    have hb2 : b2 ∈ Wsub A' B' := ⟨by change A' * 0 = 0 * A'; simp, hB'_Z.symm,
      by change A' * E3 0 0 - E3 0 0 * A' = 0 * B' - B' * 0; rw [mul_zero, zero_mul, sub_self, hA'_Z, sub_self]⟩
    have hb3 : b3 ∈ Wsub A' B' := ⟨by change A' * 0 = 0 * A'; simp, hI2B,
      by change A' * I2 - I2 * A' = 0 * B' - B' * 0; rw [mul_zero, zero_mul, sub_self, hI2A, sub_self]⟩
    have hb4 : b4 ∈ Wsub A' B' := ⟨rfl, rfl, by change A' * B' - B' * A' = A' * B' - B' * A'; rfl⟩
    have hW_eq : Wsub A' B' = Submodule.span K (Set.range (![b0, b1, b2, b3, b4] : Fin 5 → Mat3 K × Mat3 K)) := by
      apply le_antisymm
      · rintro ⟨C, D⟩ hCD
        obtain ⟨hc01, hc02, hc10, hc20, hd01, hd02, hd10, hd20, α1, α2, β, hC₀, hD₀⟩ := hW_struct C D hCD
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨![C 0 0, α1, D 0 0, α2, β], ?_⟩
        have hsum_eq : ∑ i : Fin 5, (![C 0 0, α1, D 0 0, α2, β] : Fin 5 → K) i •
            (![b0, b1, b2, b3, b4] : Fin 5 → Mat3 K × Mat3 K) i =
            (C 0 0 • E3 0 0 + α1 • I2 + β • A', D 0 0 • E3 0 0 + α2 • I2 + β • B') := by
          rw [Fin.sum_univ_five]
          apply Prod.ext <;>
            simp [b0, b1, b2, b3, b4]
        rw [hsum_eq]
        apply Prod.ext
        · ext i j; fin_cases i <;> fin_cases j <;> simp [I2, E3, hA'00, hA'01, hA'02, hA'10, hA'20,
            hc01, hc02, hc10, hc20]
          · simpa [A₀, Matrix.smul_apply] using (congrFun (congrFun hC₀ 0) 0).symm
          · simpa [A₀, Matrix.smul_apply] using (congrFun (congrFun hC₀ 0) 1).symm
          · simpa [A₀, Matrix.smul_apply] using (congrFun (congrFun hC₀ 1) 0).symm
          · simpa [A₀, Matrix.smul_apply] using (congrFun (congrFun hC₀ 1) 1).symm
        · ext i j; fin_cases i <;> fin_cases j <;> simp [I2, E3, hB'00, hB'01, hB'02, hB'10, hB'20,
            hd01, hd02, hd10, hd20]
          · simpa [B₀, Matrix.smul_apply] using (congrFun (congrFun hD₀ 0) 0).symm
          · simpa [B₀, Matrix.smul_apply] using (congrFun (congrFun hD₀ 0) 1).symm
          · simpa [B₀, Matrix.smul_apply] using (congrFun (congrFun hD₀ 1) 0).symm
          · simpa [B₀, Matrix.smul_apply] using (congrFun (congrFun hD₀ 1) 1).symm
      · rw [Submodule.span_le]
        rintro X ⟨i, rfl⟩
        fin_cases i
        · exact hb0
        · exact hb1
        · exact hb2
        · exact hb3
        · exact hb4
    have hli5 : LinearIndependent K (![b0, b1, b2, b3, b4] : Fin 5 → Mat3 K × Mat3 K) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hfst : g 0 • E3 (K := K) 0 0 + g 1 • I2 + g 4 • A' = 0 := by
        have h := congrArg Prod.fst hg
        rw [Fin.sum_univ_five] at h
        simpa [b0, b1, b2, b3, b4] using h
      have hsnd : g 2 • E3 (K := K) 0 0 + g 3 • I2 + g 4 • B' = 0 := by
        have h := congrArg Prod.snd hg
        rw [Fin.sum_univ_five] at h
        simpa [b0, b1, b2, b3, b4] using h
      have hg0 : g 0 = 0 := by simpa [E3, I2, hA'00] using congrFun (congrFun hfst 0) 0
      have hg2 : g 2 = 0 := by simpa [E3, I2, hB'00] using congrFun (congrFun hsnd 0) 0
      have hg4 : g 4 = 0 := by
        by_contra h4
        apply hA₀_nsc (-(g 1 / g 4))
        have hblock : g 1 • (1 : Matrix (Fin 2) (Fin 2) K) + g 4 • A₀ = 0 := by
          ext i j
          have h := congrFun (congrFun hfst i.succ) j.succ
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul]
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h
          fin_cases i <;> fin_cases j <;>
            (simp [A₀, E3, I2] at h ⊢; exact h)
        have : g 4 • A₀ = (-g 1) • (1 : Matrix (Fin 2) (Fin 2) K) := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hblock
        calc A₀ = (g 4)⁻¹ • (g 4 • A₀) := (inv_smul_smul₀ h4 _).symm
          _ = (g 4)⁻¹ • ((-g 1) • (1 : Matrix (Fin 2) (Fin 2) K)) := by rw [this]
          _ = _ := by rw [smul_smul]; congr 1; ring
      have hg1 : g 1 = 0 := by simpa [E3, I2, hg0, hg4] using congrFun (congrFun hfst 1) 1
      have hg3 : g 3 = 0 := by simpa [E3, I2, hg2, hg4] using congrFun (congrFun hsnd 1) 1
      intro i; fin_cases i <;> assumption
    rw [dDim, hW_eq, finrank_span_eq_card hli5, Fintype.card_fin]
  exact ⟨hz2, hd5⟩

/-- Helper for `E01` normal form: any `(C, D) ∈ Wsub P Q` has `C 1 0 = C 2 0 = C 1 2 = 0` and
`D 1 0 = D 2 0 = D 1 2 = 0`. -/
private lemma E01_zero_entries {P Q : Mat3 K}
    (hP00 : P 0 0 = 0) (hP10 : P 1 0 = 0) (hP11 : P 1 1 = 0) (hP12 : P 1 2 = 0) (hP20 : P 2 0 = 0)
    (hQ00 : Q 0 0 = 0) (hQ10 : Q 1 0 = 0) (hQ11 : Q 1 1 = 0) (hQ12 : Q 1 2 = 0) (hQ20 : Q 2 0 = 0)
    (hliPQ : LinearIndependent K (![1, P, Q] : Fin 3 → Mat3 K)) (hnsPQ : ¬ IsStar P Q)
    {C D : Mat3 K} (hCD : (C, D) ∈ Wsub P Q) :
    C 1 0 = 0 ∧ C 2 0 = 0 ∧ C 1 2 = 0 ∧ D 1 0 = 0 ∧ D 2 0 = 0 ∧ D 1 2 = 0 := by
  let M1 : Matrix (Fin 2) (Fin 2) K := ![![P 0 1, P 0 2], ![P 2 1, P 2 2]]
  let M2 : Matrix (Fin 2) (Fin 2) K := ![![Q 0 1, Q 0 2], ![Q 2 1, Q 2 2]]
  have hker : ∀ w : Fin 2 → K, M1.mulVec w = 0 → M2.mulVec w = 0 → w = 0 := by
    intro w hw1 hw2
    by_contra hw_ne
    let v3 : Vec3 K := ![0, w 1, -w 0]
    have hv3_ne : v3 ≠ 0 := by
      intro hv0; apply hw_ne; ext i; fin_cases i
      · exact neg_eq_zero.mp (congrFun hv0 2)
      · exact congrFun hv0 1
    have hrow : ∀ M : Mat3 K, M 0 0 = 0 → M 1 0 = 0 → M 1 1 = 0 → M 1 2 = 0 → M 2 0 = 0 →
        (Matrix.of ![![M 0 1, M 0 2], ![M 2 1, M 2 2]]).mulVec w = 0 →
        ∃ u : Vec3 K, M = outer3 u v3 := by
      intro M h00 h10 h11 h12 h20 hMw
      have hr0 := congrFun hMw 0
      have hr1 := congrFun hMw 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hr0 hr1
      by_cases hw1_ne : w 1 ≠ 0
      · refine ⟨![M 0 1 / w 1, 0, M 2 1 / w 1], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [outer3, v3, h00, h10, h11, h12, h20]
        · field_simp [hw1_ne]
        · have : w 1 * M 0 2 = -(w 0 * M 0 1) := by linear_combination hr0
          field_simp [hw1_ne]; linear_combination this
        · field_simp [hw1_ne]
        · have : w 1 * M 2 2 = -(w 0 * M 2 1) := by linear_combination hr1
          field_simp [hw1_ne]; linear_combination this
      · push Not at hw1_ne
        have hw0 : w 0 ≠ 0 := fun h0 => hw_ne (by ext i; fin_cases i <;> assumption)
        have hm01 : M 0 1 = 0 := by simp [hw1_ne] at hr0; exact hr0.resolve_right hw0
        have hm21 : M 2 1 = 0 := by simp [hw1_ne] at hr1; exact hr1.resolve_right hw0
        refine ⟨![-(M 0 2 / w 0), 0, -(M 2 2 / w 0)], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [outer3, v3, hw1_ne, h00, h10, h11, h12, h20, hm01, hm21]
        · field_simp [hw0]
        · field_simp [hw0]
    obtain ⟨u1, hu1⟩ := hrow P hP00 hP10 hP11 hP12 hP20 hw1
    obtain ⟨u2, hu2⟩ := hrow Q hQ00 hQ10 hQ11 hQ12 hQ20 hw2
    have hli_u : LinearIndependent K (![u1, u2] : Fin 2 → Vec3 K) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have h012 := Fintype.linearIndependent_iff.mp hliPQ ![0, g 0, g 1] (by
        rw [Fin.sum_univ_three]
        change (0 : K) • (1 : Mat3 K) + g 0 • P + g 1 • Q = 0
        rw [zero_smul, zero_add, hu1, hu2]
        ext i j
        have hi := congrFun hg i
        simp only [Matrix.add_apply, Matrix.smul_apply, outer3, Matrix.of_apply, smul_eq_mul,
          Matrix.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hi ⊢
        linear_combination v3 j * hi)
      intro i; fin_cases i
      · exact h012 1
      · exact h012 2
    exact hnsPQ (Or.inr ⟨v3, u1, u2, hv3_ne, hli_u,
      ⟨0, by simp [hu1]; ext i j; simp [outer3, mul_comm]⟩,
      ⟨0, by simp [hu2]; ext i j; simp [outer3, mul_comm]⟩⟩)
  have him : ∀ u : Fin 2 → K, u ≠ 0 →
      ¬ ((∀ x, ∃ c : K, M1.mulVec x = c • u) ∧ (∀ x, ∃ c : K, M2.mulVec x = c • u)) := by
    intro u hu_ne ⟨h1im, h2im⟩
    let u3 : Vec3 K := ![u 0, 0, u 1]
    have hu3_ne : u3 ≠ 0 := by
      intro hu0; apply hu_ne; ext i; fin_cases i
      · exact congrFun hu0 0
      · exact congrFun hu0 2
    have hcol : ∀ M : Mat3 K, M 0 0 = 0 → M 1 0 = 0 → M 1 1 = 0 → M 1 2 = 0 → M 2 0 = 0 →
        (∀ x, ∃ c : K, (Matrix.of ![![M 0 1, M 0 2], ![M 2 1, M 2 2]]).mulVec x = c • u) →
        ∃ v : Vec3 K, M = outer3 u3 v := by
      intro M h00 h10 h11 h12 h20 hMim
      obtain ⟨c0, hc0⟩ := hMim ![1, 0]
      obtain ⟨c1, hc1⟩ := hMim ![0, 1]
      refine ⟨![0, c0, c1], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [outer3, u3, h00, h10, h11, h12, h20]
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hc0 0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hc1 0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hc0 1
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hc1 1
    obtain ⟨v1, hv1⟩ := hcol P hP00 hP10 hP11 hP12 hP20 h1im
    obtain ⟨v2, hv2⟩ := hcol Q hQ00 hQ10 hQ11 hQ12 hQ20 h2im
    have hli_v : LinearIndependent K (![v1, v2] : Fin 2 → Vec3 K) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have h012 := Fintype.linearIndependent_iff.mp hliPQ ![0, g 0, g 1] (by
        rw [Fin.sum_univ_three]
        change (0 : K) • (1 : Mat3 K) + g 0 • P + g 1 • Q = 0
        rw [zero_smul, zero_add, hv1, hv2]
        ext i j
        have hj := congrFun hg j
        simp only [Matrix.add_apply, Matrix.smul_apply, outer3, Matrix.of_apply, smul_eq_mul,
          Matrix.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hj ⊢
        linear_combination u3 i * hj)
      intro i; fin_cases i
      · exact h012 1
      · exact h012 2
    exact hnsPQ (Or.inl ⟨u3, v1, v2, hu3_ne, hli_v, ⟨0, by simp [hv1]⟩, ⟨0, by simp [hv2]⟩⟩)
  rcases hCD with ⟨h1, h2, h3⟩
  have hcol : (![C 1 0, C 2 0] : Fin 2 → K) = 0 ∧ (![D 1 0, D 2 0] : Fin 2 → K) = 0 := by
    apply vec2_annihil_zero hker him
    · ext i; fin_cases i
      · simpa [M1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_three,
          hP00, hP10, hP11, hP12, hP20] using congrFun (congrFun h1 0) 0
      · simpa [M1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_three,
          hP00, hP10, hP11, hP12, hP20] using congrFun (congrFun h1 2) 0
    · ext i; fin_cases i
      · simpa [M2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_three,
          hQ00, hQ10, hQ11, hQ12, hQ20] using congrFun (congrFun h2 0) 0
      · simpa [M2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_three,
          hQ00, hQ10, hQ11, hQ12, hQ20] using congrFun (congrFun h2 2) 0
    · ext i; fin_cases i
      · have := congrFun (congrFun h3 0) 0
        simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12,
          hP20, hQ00, hQ10, hQ11, hQ12, hQ20] at this
        simp [M1, M2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination this
      · have := congrFun (congrFun h3 2) 0
        simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12,
          hP20, hQ00, hQ10, hQ11, hQ12, hQ20] at this
        simp [M1, M2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination this
  have hrow : (![C 1 0, C 1 2] : Fin 2 → K) = 0 ∧ (![D 1 0, D 1 2] : Fin 2 → K) = 0 := by
    apply vec2_annihil_zero_transpose hker him
    · ext i; fin_cases i
      · have := (congrFun (congrFun h1 1) 1).symm
        simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12, hP20] at this
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, Pi.zero_apply]
        simp [M1]; linear_combination this
      · have := (congrFun (congrFun h1 1) 2).symm
        simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12, hP20] at this
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, Pi.zero_apply]
        simp [M1]; linear_combination this
    · ext i; fin_cases i
      · have := (congrFun (congrFun h2 1) 1).symm
        simp [Matrix.mul_apply, Fin.sum_univ_three, hQ00, hQ10, hQ11, hQ12, hQ20] at this
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, Pi.zero_apply]
        simp [M2]; linear_combination this
      · have := (congrFun (congrFun h2 1) 2).symm
        simp [Matrix.mul_apply, Fin.sum_univ_three, hQ00, hQ10, hQ11, hQ12, hQ20] at this
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, Pi.zero_apply]
        simp [M2]; linear_combination this
    · ext i; fin_cases i
      · have := congrFun (congrFun h3 1) 1
        simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12,
          hP20, hQ00, hQ10, hQ11, hQ12, hQ20] at this
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, Pi.zero_apply]
        simp [M1, M2]; linear_combination -this
      · have := congrFun (congrFun h3 1) 2
        simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12,
          hP20, hQ00, hQ10, hQ11, hQ12, hQ20] at this
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, Pi.zero_apply]
        simp [M1, M2]; linear_combination -this
  exact ⟨congrFun hcol.1 0, congrFun hcol.1 1, congrFun hrow.1 1,
         congrFun hcol.2 0, congrFun hcol.2 1, congrFun hrow.2 1⟩

/-- Key characterization for `E01` RREF Form I. -/
private lemma E01_form1_key {P Q : Mat3 K}
    (hP00 : P 0 0 = 0) (hP10 : P 1 0 = 0) (hP11 : P 1 1 = 0) (hP12 : P 1 2 = 0) (hP20 : P 2 0 = 0)
    (hQ00 : Q 0 0 = 0) (hQ10 : Q 1 0 = 0) (hQ11 : Q 1 1 = 0) (hQ12 : Q 1 2 = 0) (hQ20 : Q 2 0 = 0)
    (hPc : P 0 2 = 1) (hPd : P 2 1 = 0) (hQc : Q 0 2 = 0) (hQd : Q 2 1 = 1)
    (hliPQ : LinearIndependent K (![1, P, Q] : Fin 3 → Mat3 K)) (hnsPQ : ¬ IsStar P Q)
    (C D : Mat3 K) (hCD : (C, D) ∈ Wsub P Q) :
    C 1 0 = 0 ∧ C 2 0 = 0 ∧ C 1 2 = 0 ∧ D 1 0 = 0 ∧ D 2 0 = 0 ∧ D 1 2 = 0 ∧
    C 1 1 = C 0 0 ∧ D 1 1 = D 0 0 ∧ C 2 1 = 0 ∧ D 0 2 = 0 ∧
    C 0 2 = D 2 1 ∧ C 2 2 = C 0 0 + P 2 2 * D 2 1 ∧ D 2 2 = D 0 0 + Q 2 2 * D 2 1 := by
  let b1 := P 0 1; let e1 := P 2 2; let b2 := Q 0 1; let e2 := Q 2 2
  obtain ⟨hc10, hc20, hc12, hd10, hd20, hd12⟩ :=
    E01_zero_entries hP00 hP10 hP11 hP12 hP20 hQ00 hQ10 hQ11 hQ12 hQ20 hliPQ hnsPQ hCD
  rcases hCD with ⟨h1, h2, h3⟩
  have he1C : b1 * (C 1 1 - C 0 0) + C 2 1 = 0 := by
    have := congrFun (congrFun h1 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12, hP20, hPc, hPd,
      hc10, hc20, hc12] at this
    dsimp only [b1]; linear_combination this
  have he2C : C 2 2 - C 0 0 - e1 * C 0 2 = 0 := by
    have := congrFun (congrFun h1 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12, hP20, hPc, hPd,
      hc10, hc20, hc12] at this
    dsimp only [e1]; linear_combination this
  have he3C : e1 * C 2 1 = 0 := by
    have := congrFun (congrFun h1 2) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12, hP20, hPc, hPd,
      hc10, hc20, hc12, zero_mul, mul_zero, zero_add, add_zero] at this
    exact this
  have he1D : b2 * (D 1 1 - D 0 0) - D 0 2 = 0 := by
    have := congrFun (congrFun h2 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd,
      hd10, hd20, hd12] at this
    dsimp only [b2]; linear_combination this
  have he2D : e2 * D 0 2 = 0 := by
    have := congrFun (congrFun h2 0) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd,
      hd10, hd20, hd12, zero_mul, mul_zero, zero_add, add_zero] at this
    dsimp only [e2]; linear_combination -this
  have he3D : (D 1 1 - D 0 0) - (D 2 2 - D 0 0) + e2 * D 2 1 = 0 := by
    have := congrFun (congrFun h2 2) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd,
      hd10, hd20, hd12] at this
    dsimp only [e2]; linear_combination this
  have he1M : b1 * (D 1 1 - D 0 0) + D 2 1 + b2 * (C 1 1 - C 0 0) - C 0 2 = 0 := by
    have := congrFun (congrFun h3 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12,
      hP20, hPc, hPd, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd, hc10, hc20, hc12, hd10, hd20, hd12] at this
    dsimp only [b1, b2]; linear_combination this
  have he2M : (D 2 2 - D 0 0) - e1 * D 0 2 - e2 * C 0 2 = 0 := by
    have := congrFun (congrFun h3 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12,
      hP20, hPc, hPd, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd, hc10, hc20, hc12, hd10, hd20, hd12] at this
    dsimp only [e1, e2]; linear_combination this
  have he3M : e1 * D 2 1 + (C 1 1 - C 0 0) - (C 2 2 - C 0 0) + e2 * C 2 1 = 0 := by
    have := congrFun (congrFun h3 2) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12,
      hP20, hPc, hPd, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd, hc10, hc20, hc12, hd10, hd20, hd12] at this
    dsimp only [e1, e2]; linear_combination this
  let Dc := C 1 1 - C 0 0; let Dd := D 1 1 - D 0 0; let S := 1 - e1 * b2 - e2 * b1
  have h_i : e1 * b1 * Dc = 0 := by dsimp only [Dc]; linear_combination e1 * he1C - he3C
  have h_ii : e2 * b2 * Dd = 0 := by dsimp only [Dd]; linear_combination e2 * he1D + he2D
  have h_iii : S * Dd - e2 * b2 * Dc = 0 := by
    dsimp only [S, Dc, Dd]; linear_combination he3D + he2M - e1 * he1D - e2 * he1M
  have h_iv : S * Dc - e1 * b1 * Dd = 0 := by
    dsimp only [S, Dc, Dd]; linear_combination he3M + he2C - e1 * he1M - e2 * he1C
  have hDcDd : Dc = 0 ∧ Dd = 0 := by
    by_cases hS : S ≠ 0
    · have h1' : e1 * b1 * Dd = 0 := by
        have : S * (e1 * b1 * Dd) = 0 := by linear_combination e1 * b1 * h_iii + e2 * b2 * h_i
        exact (mul_eq_zero.mp this).resolve_left hS
      have h2' : e2 * b2 * Dc = 0 := by
        have : S * (e2 * b2 * Dc) = 0 := by linear_combination e2 * b2 * h_iv + e1 * b1 * h_ii
        exact (mul_eq_zero.mp this).resolve_left hS
      exact ⟨(mul_eq_zero.mp (by linear_combination h_iv + h1')).resolve_left hS,
             (mul_eq_zero.mp (by linear_combination h_iii + h2')).resolve_left hS⟩
    · push Not at hS
      by_contra hne
      have hor : Dc ≠ 0 ∨ Dd ≠ 0 := by
        by_cases hc : Dc = 0
        · right; intro hd; exact hne ⟨hc, hd⟩
        · left; exact hc
      have h10 : e1 * b1 = 0 := by
        rcases hor with hc | hd
        · exact (mul_eq_zero.mp h_i).resolve_right hc
        · have : e1 * b1 * Dd = 0 := by linear_combination -h_iv + Dc * hS
          exact (mul_eq_zero.mp this).resolve_right hd
      have h20 : e2 * b2 = 0 := by
        rcases hor with hc | hd
        · have : e2 * b2 * Dc = 0 := by linear_combination -h_iii + Dd * hS
          exact (mul_eq_zero.mp this).resolve_right hc
        · exact (mul_eq_zero.mp h_ii).resolve_right hd
      by_cases he1_ne : e1 ≠ 0
      · have hb10 : b1 = 0 := (mul_eq_zero.mp h10).resolve_left he1_ne
        have he1b2 : e1 * b2 = 1 := by linear_combination -hS - e2 * hb10
        have hb2_ne : b2 ≠ 0 := fun h0 => one_ne_zero (by rw [← he1b2, h0, mul_zero])
        have he20 : e2 = 0 := (mul_eq_zero.mp h20).resolve_right hb2_ne
        have hP_out : P = outer3 ![1, 0, e1] ![0, 0, 1] := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [outer3, hP00, hP10, hP11, hP12, hP20, hPc, hPd, show P 0 1 = 0 from hb10,
              show P 2 2 = e1 from rfl]
        have hQ_out : Q = outer3 ![1, 0, e1] ![0, b2, 0] := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [outer3, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd, show Q 0 1 = b2 from rfl,
              show Q 2 2 = 0 from he20, he1b2]
        have hu_ne : (![1, 0, e1] : Vec3 K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
        have hv_li : LinearIndependent K (![(![0, 0, 1] : Vec3 K), ![0, b2, 0]] : Fin 2 → Vec3 K) := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          have h1 := congrFun hg 1; have h2 := congrFun hg 2
          simp [Fin.sum_univ_two] at h1 h2
          intro i; fin_cases i
          · exact h2
          · exact h1.resolve_right hb2_ne
        exact hnsPQ (Or.inl ⟨![1, 0, e1], ![0, 0, 1], ![0, b2, 0], hu_ne, hv_li,
          ⟨0, by simp [hP_out]⟩, ⟨0, by simp [hQ_out]⟩⟩)
      · push Not at he1_ne
        have he2b1 : e2 * b1 = 1 := by linear_combination -hS - b2 * he1_ne
        have he2_ne : e2 ≠ 0 := fun h0 => one_ne_zero (by rw [← he2b1, h0, zero_mul])
        have hb20 : b2 = 0 := (mul_eq_zero.mp h20).resolve_left he2_ne
        have hPT_out : Pᵀ = outer3 ![0, b1, 1] ![1, 0, 0] := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [outer3, hP00, hP10, hP11, hP12, hP20, hPc, hPd, show P 0 1 = b1 from rfl,
              show P 2 2 = 0 from he1_ne]
        have hQT_out : Qᵀ = outer3 ![0, b1, 1] ![0, 0, e2] := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [outer3, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd, show Q 0 1 = 0 from hb20,
              show Q 2 2 = e2 from rfl, mul_comm b1 e2, he2b1]
        have hv_ne : (![0, b1, 1] : Vec3 K) ≠ 0 := fun h => one_ne_zero (congrFun h 2)
        have hu_li : LinearIndependent K (![(![1, 0, 0] : Vec3 K), ![0, 0, e2]] : Fin 2 → Vec3 K) := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          have h0 := congrFun hg 0; have h2 := congrFun hg 2
          simp [Fin.sum_univ_two] at h0 h2
          intro i; fin_cases i
          · exact h0
          · exact h2.resolve_right he2_ne
        exact hnsPQ (Or.inr ⟨![0, b1, 1], ![1, 0, 0], ![0, 0, e2], hv_ne, hu_li,
          ⟨0, by simp [hPT_out]⟩, ⟨0, by simp [hQT_out]⟩⟩)
  have hc11 : C 1 1 = C 0 0 := sub_eq_zero.mp hDcDd.1
  have hd11 : D 1 1 = D 0 0 := sub_eq_zero.mp hDcDd.2
  have hc21 : C 2 1 = 0 := by linear_combination he1C - b1 * hDcDd.1
  have hd02 : D 0 2 = 0 := by linear_combination -he1D + b2 * hDcDd.2
  have hc02 : C 0 2 = D 2 1 := by linear_combination -he1M + b1 * hDcDd.2 + b2 * hDcDd.1
  have hc22 : C 2 2 = C 0 0 + e1 * D 2 1 := by linear_combination he2C + e1 * hc02
  have hd22 : D 2 2 = D 0 0 + e2 * D 2 1 := by linear_combination -he3D + hDcDd.2
  exact ⟨hc10, hc20, hc12, hd10, hd20, hd12, hc11, hd11, hc21, hd02, hc02, hc22, hd22⟩

/-- `E01` RREF Form I (`zDim = 2`). -/
private lemma zDim_E01_form1 {P Q : Mat3 K}
    (hP00 : P 0 0 = 0) (hP10 : P 1 0 = 0) (hP11 : P 1 1 = 0) (hP12 : P 1 2 = 0) (hP20 : P 2 0 = 0)
    (hQ00 : Q 0 0 = 0) (hQ10 : Q 1 0 = 0) (hQ11 : Q 1 1 = 0) (hQ12 : Q 1 2 = 0) (hQ20 : Q 2 0 = 0)
    (hPc : P 0 2 = 1) (hPd : P 2 1 = 0) (hQc : Q 0 2 = 0) (hQd : Q 2 1 = 1)
    (hliPQ : LinearIndependent K (![1, P, Q] : Fin 3 → Mat3 K)) (hnsPQ : ¬ IsStar P Q) :
    zDim P Q = 2 := by
  have hkey := E01_form1_key hP00 hP10 hP11 hP12 hP20 hQ00 hQ10 hQ11 hQ12 hQ20 hPc hPd hQc hQd hliPQ hnsPQ
  let e : Z2 P Q ≃ₗ[K] (Fin 2 → K) :=
    { toFun := fun C => ![C.1 0 0, C.1 0 1]
      invFun := fun v => ⟨Matrix.of ![![v 0, v 1, 0], ![0, v 0, 0], ![0, 0, v 0]],
        ⟨by ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
            fin_cases i <;> fin_cases j <;>
              simp [hP00, hP10, hP11, hP12, hP20, hPc, hPd] <;> ring,
         by ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
            fin_cases i <;> fin_cases j <;>
              simp [hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd] <;> ring⟩⟩
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
      left_inv := by
        rintro ⟨C, hCP, hCQ⟩
        have hCD : (C, (0 : Mat3 K)) ∈ Wsub P Q :=
          ⟨hCP, by change Q * 0 = 0 * Q; simp,
           by change P * 0 - 0 * P = C * Q - Q * C; rw [mul_zero, zero_mul, sub_self, hCQ, sub_self]⟩
        obtain ⟨hc10, hc20, hc12, -, -, -, hc11, -, hc21, -, hc02, hc22, -⟩ := hkey C 0 hCD
        simp only [Matrix.zero_apply, mul_zero, add_zero] at hc02 hc22
        apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
          simp [hc10, hc20, hc12, hc11, hc21, hc02, hc22]
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  exact zDim_eq_two_of_Z2_equiv e

/-- `E01` RREF Form I: `(c1, d1) = (1, 0)`, `(c2, d2) = (0, 1)`. -/
private lemma zDim_and_dDim_E01_form1 {P Q : Mat3 K}
    (hP00 : P 0 0 = 0) (hP10 : P 1 0 = 0) (hP11 : P 1 1 = 0) (hP12 : P 1 2 = 0) (hP20 : P 2 0 = 0)
    (hQ00 : Q 0 0 = 0) (hQ10 : Q 1 0 = 0) (hQ11 : Q 1 1 = 0) (hQ12 : Q 1 2 = 0) (hQ20 : Q 2 0 = 0)
    (hPc : P 0 2 = 1) (hPd : P 2 1 = 0) (hQc : Q 0 2 = 0) (hQd : Q 2 1 = 1)
    (hliPQ : LinearIndependent K (![1, P, Q] : Fin 3 → Mat3 K)) (hnsPQ : ¬ IsStar P Q) :
    zDim P Q = 2 ∧ dDim P Q = 5 := by
  refine ⟨zDim_E01_form1 hP00 hP10 hP11 hP12 hP20 hQ00 hQ10 hQ11 hQ12 hQ20 hPc hPd hQc hQd hliPQ hnsPQ, ?_⟩
  let e1 := P 2 2; let e2 := Q 2 2
  have hkey := E01_form1_key hP00 hP10 hP11 hP12 hP20 hQ00 hQ10 hQ11 hQ12 hQ20 hPc hPd hQc hQd hliPQ hnsPQ
  let e : Wsub P Q ≃ₗ[K] (K × K × K × K × K) :=
    { toFun := fun Y => (Y.1.1 0 0, Y.1.1 0 1, Y.1.2 0 0, Y.1.2 0 1, Y.1.2 2 1)
      invFun := fun v =>
        ⟨(Matrix.of ![![v.1, v.2.1, v.2.2.2.2], ![0, v.1, 0], ![0, 0, v.1 + e1 * v.2.2.2.2]],
          Matrix.of ![![v.2.2.1, v.2.2.2.1, 0], ![0, v.2.2.1, 0], ![0, v.2.2.2.2, v.2.2.1 + e2 * v.2.2.2.2]]), by
          refine ⟨?_, ?_, ?_⟩ <;> ext i j <;>
            (simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three];
             fin_cases i <;> fin_cases j <;>
             simp [hP00, hP10, hP11, hP12, hP20, hPc, hPd,
               hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd, e1, e2] <;> ring)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := by
        rintro ⟨⟨C, D⟩, hCD⟩
        obtain ⟨hc10, hc20, hc12, hd10, hd20, hd12, hc11, hd11, hc21, hd02, hc02, hc22, hd22⟩ :=
          hkey C D hCD
        apply Subtype.ext; apply Prod.ext
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [e1, hc10, hc20, hc12, hc11, hc21, hc02, hc22]
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [e2, hd10, hd20, hd12, hd11, hd02, hd22]
      right_inv := fun _ => rfl }
  rw [dDim, e.finrank_eq]
  simp [Module.finrank_prod, Module.finrank_self]

/-- Key characterization for `E01` RREF Form II. -/
private lemma E01_form2_key {P Q : Mat3 K}
    (hP00 : P 0 0 = 0) (hP10 : P 1 0 = 0) (hP11 : P 1 1 = 0) (hP12 : P 1 2 = 0) (hP20 : P 2 0 = 0)
    (hQ00 : Q 0 0 = 0) (hQ10 : Q 1 0 = 0) (hQ11 : Q 1 1 = 0) (hQ12 : Q 1 2 = 0) (hQ20 : Q 2 0 = 0)
    (hPc : P 0 2 = 1) (hPe : P 2 2 = 0) (hQc : Q 0 2 = 0) (hQd : Q 2 1 = 0) (hQe : Q 2 2 = 1)
    (hliPQ : LinearIndependent K (![1, P, Q] : Fin 3 → Mat3 K)) (hnsPQ : ¬ IsStar P Q)
    (C D : Mat3 K) (hCD : (C, D) ∈ Wsub P Q) :
    C 1 0 = 0 ∧ C 2 0 = 0 ∧ C 1 2 = 0 ∧ D 1 0 = 0 ∧ D 2 0 = 0 ∧ D 1 2 = 0 ∧
    C 1 1 = C 0 0 ∧ D 1 1 = D 0 0 ∧ C 2 2 = C 0 0 ∧ D 0 2 = 0 ∧ D 2 1 = 0 ∧
    C 0 2 = D 2 2 - D 0 0 ∧ C 2 1 = P 2 1 * (D 2 2 - D 0 0) := by
  let b1 := P 0 1; let d1 := P 2 1; let b2 := Q 0 1
  obtain ⟨hc10, hc20, hc12, hd10, hd20, hd12⟩ :=
    E01_zero_entries hP00 hP10 hP11 hP12 hP20 hQ00 hQ10 hQ11 hQ12 hQ20 hliPQ hnsPQ hCD
  rcases hCD with ⟨h1, h2, h3⟩
  have he1C : b1 * (C 1 1 - C 0 0) + C 2 1 - d1 * C 0 2 = 0 := by
    have := congrFun (congrFun h1 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12, hP20, hPc, hPe,
      hc10, hc20, hc12] at this
    dsimp only [b1, d1]; linear_combination this
  have he2C : C 2 2 - C 0 0 = 0 := by
    have := congrFun (congrFun h1 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12, hP20, hPc, hPe,
      hc10, hc20, hc12] at this
    linear_combination this
  have he3C : d1 * (C 1 1 - C 2 2) = 0 := by
    have := congrFun (congrFun h1 2) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12, hP20, hPc, hPe,
      hc10, hc20, hc12] at this
    dsimp only [d1]; linear_combination this
  have he1D : b2 * (D 1 1 - D 0 0) = 0 := by
    have := congrFun (congrFun h2 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd,
      hQe, hd10, hd20, hd12] at this
    dsimp only [b2]; linear_combination this
  have he2D : D 0 2 = 0 := by
    have := congrFun (congrFun h2 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd,
      hQe, hd10, hd20, hd12] at this
    linear_combination -this
  have he3D : D 2 1 = 0 := by
    have := congrFun (congrFun h2 2) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd,
      hQe, hd10, hd20, hd12] at this
    linear_combination this
  have he1M : b1 * (D 1 1 - D 0 0) + b2 * (C 1 1 - C 0 0) = 0 := by
    have := congrFun (congrFun h3 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12,
      hP20, hPc, hPe, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd, hQe, hc10, hc20, hc12, hd10,
      hd20, hd12, he2D, he3D] at this
    dsimp only [b1, b2]; linear_combination this
  have he2M : (D 2 2 - D 0 0) - C 0 2 = 0 := by
    have := congrFun (congrFun h3 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12,
      hP20, hPc, hPe, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd, hQe, hc10, hc20, hc12, hd10,
      hd20, hd12, he2D, he3D] at this
    linear_combination this
  have he3M : d1 * (D 1 1 - D 2 2) + C 2 1 = 0 := by
    have := congrFun (congrFun h3 2) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12,
      hP20, hPc, hPe, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd, hQe, hc10, hc20, hc12, hd10,
      hd20, hd12, he2D, he3D] at this
    dsimp only [d1]; linear_combination this
  let Dc := C 1 1 - C 0 0; let Dd := D 1 1 - D 0 0
  have h_i : d1 * Dc = 0 := by dsimp only [Dc]; linear_combination he3C + d1 * he2C
  have h_iv : d1 * Dd - b1 * Dc = 0 := by
    dsimp only [Dc, Dd]; linear_combination he3M - he1C + d1 * he2M
  have hnotall0 : ¬ (b1 = 0 ∧ d1 = 0 ∧ b2 = 0) := by
    rintro ⟨hb10, hd10', hb20⟩
    have hPT : Pᵀ = outer3 ![0, 0, 1] ![1, 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [outer3, hP00, hP10, hP11, hP12, hP20, hPc, hPe, show P 0 1 = 0 from hb10,
          show P 2 1 = 0 from hd10']
    have hQT : Qᵀ = outer3 ![0, 0, 1] ![0, 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [outer3, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd, hQe, show Q 0 1 = 0 from hb20]
    have hv_ne : (![0, 0, 1] : Vec3 K) ≠ 0 := fun h => one_ne_zero (congrFun h 2)
    have hu_li : LinearIndependent K (![(![1, 0, 0] : Vec3 K), ![0, 0, 1]] : Fin 2 → Vec3 K) := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have h0 := congrFun hg 0; have h2 := congrFun hg 2
      simp [Fin.sum_univ_two] at h0 h2
      intro i; fin_cases i <;> assumption
    exact hnsPQ (Or.inr ⟨![0, 0, 1], ![1, 0, 0], ![0, 0, 1], hv_ne, hu_li,
      ⟨0, by simp [hPT]⟩, ⟨0, by simp [hQT]⟩⟩)
  have hDcDd : Dc = 0 ∧ Dd = 0 := by
    by_cases hDc : Dc = 0
    · refine ⟨hDc, ?_⟩
      by_contra hDd
      have hb20 : b2 = 0 := (mul_eq_zero.mp he1D).resolve_right hDd
      have hb10 : b1 = 0 := by
        have : b1 * Dd = 0 := by linear_combination he1M - b2 * hDc
        exact (mul_eq_zero.mp this).resolve_right hDd
      have hd10' : d1 = 0 := by
        have : d1 * Dd = 0 := by linear_combination h_iv + b1 * hDc
        exact (mul_eq_zero.mp this).resolve_right hDd
      exact hnotall0 ⟨hb10, hd10', hb20⟩
    · exfalso
      have hd10' : d1 = 0 := (mul_eq_zero.mp h_i).resolve_right hDc
      have hb10 : b1 = 0 := by
        have : b1 * Dc = 0 := by linear_combination -h_iv + Dd * hd10'
        exact (mul_eq_zero.mp this).resolve_right hDc
      have hb20 : b2 = 0 := by
        have : b2 * Dc = 0 := by linear_combination he1M - Dd * hb10
        exact (mul_eq_zero.mp this).resolve_right hDc
      exact hnotall0 ⟨hb10, hd10', hb20⟩
  have hc11 : C 1 1 = C 0 0 := sub_eq_zero.mp hDcDd.1
  have hd11 : D 1 1 = D 0 0 := sub_eq_zero.mp hDcDd.2
  have hc22 : C 2 2 = C 0 0 := sub_eq_zero.mp he2C
  have hc02 : C 0 2 = D 2 2 - D 0 0 := by linear_combination -he2M
  have hc21 : C 2 1 = d1 * (D 2 2 - D 0 0) := by linear_combination he1C - b1 * hDcDd.1 + d1 * hc02
  exact ⟨hc10, hc20, hc12, hd10, hd20, hd12, hc11, hd11, hc22, he2D, he3D, hc02, hc21⟩

/-- `E01` RREF Form II (`zDim = 2`). -/
private lemma zDim_E01_form2 {P Q : Mat3 K}
    (hP00 : P 0 0 = 0) (hP10 : P 1 0 = 0) (hP11 : P 1 1 = 0) (hP12 : P 1 2 = 0) (hP20 : P 2 0 = 0)
    (hQ00 : Q 0 0 = 0) (hQ10 : Q 1 0 = 0) (hQ11 : Q 1 1 = 0) (hQ12 : Q 1 2 = 0) (hQ20 : Q 2 0 = 0)
    (hPc : P 0 2 = 1) (hPe : P 2 2 = 0) (hQc : Q 0 2 = 0) (hQd : Q 2 1 = 0) (hQe : Q 2 2 = 1)
    (hliPQ : LinearIndependent K (![1, P, Q] : Fin 3 → Mat3 K)) (hnsPQ : ¬ IsStar P Q) :
    zDim P Q = 2 := by
  have hkey := E01_form2_key hP00 hP10 hP11 hP12 hP20 hQ00 hQ10 hQ11 hQ12 hQ20 hPc hPe hQc hQd hQe hliPQ hnsPQ
  let e : Z2 P Q ≃ₗ[K] (Fin 2 → K) :=
    { toFun := fun C => ![C.1 0 0, C.1 0 1]
      invFun := fun v => ⟨Matrix.of ![![v 0, v 1, 0], ![0, v 0, 0], ![0, 0, v 0]],
        ⟨by ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
            fin_cases i <;> fin_cases j <;>
              simp [hP00, hP10, hP11, hP12, hP20, hPc, hPe] <;> ring,
         by ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
            fin_cases i <;> fin_cases j <;>
              simp [hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd, hQe] <;> ring⟩⟩
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
      left_inv := by
        rintro ⟨C, hCP, hCQ⟩
        have hCD : (C, (0 : Mat3 K)) ∈ Wsub P Q :=
          ⟨hCP, by change Q * 0 = 0 * Q; simp,
           by change P * 0 - 0 * P = C * Q - Q * C; rw [mul_zero, zero_mul, sub_self, hCQ, sub_self]⟩
        obtain ⟨hc10, hc20, hc12, -, -, -, hc11, -, hc22, -, -, hc02, hc21⟩ := hkey C 0 hCD
        simp only [Matrix.zero_apply, sub_zero, mul_zero] at hc02 hc21
        apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
          simp [hc10, hc20, hc12, hc11, hc22, hc02, hc21]
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  exact zDim_eq_two_of_Z2_equiv e

/-- `E01` RREF Form II: `(c1, e1) = (1, 0)`, `(c2, d2, e2) = (0, 0, 1)`. -/
private lemma zDim_and_dDim_E01_form2 {P Q : Mat3 K}
    (hP00 : P 0 0 = 0) (hP10 : P 1 0 = 0) (hP11 : P 1 1 = 0) (hP12 : P 1 2 = 0) (hP20 : P 2 0 = 0)
    (hQ00 : Q 0 0 = 0) (hQ10 : Q 1 0 = 0) (hQ11 : Q 1 1 = 0) (hQ12 : Q 1 2 = 0) (hQ20 : Q 2 0 = 0)
    (hPc : P 0 2 = 1) (hPe : P 2 2 = 0) (hQc : Q 0 2 = 0) (hQd : Q 2 1 = 0) (hQe : Q 2 2 = 1)
    (hliPQ : LinearIndependent K (![1, P, Q] : Fin 3 → Mat3 K)) (hnsPQ : ¬ IsStar P Q) :
    zDim P Q = 2 ∧ dDim P Q = 5 := by
  refine ⟨zDim_E01_form2 hP00 hP10 hP11 hP12 hP20 hQ00 hQ10 hQ11 hQ12 hQ20 hPc hPe hQc hQd hQe hliPQ hnsPQ, ?_⟩
  let d1 := P 2 1
  have hkey := E01_form2_key hP00 hP10 hP11 hP12 hP20 hQ00 hQ10 hQ11 hQ12 hQ20 hPc hPe hQc hQd hQe hliPQ hnsPQ
  let e : Wsub P Q ≃ₗ[K] (K × K × K × K × K) :=
    { toFun := fun Y => (Y.1.1 0 0, Y.1.1 0 1, Y.1.2 0 0, Y.1.2 0 1, Y.1.2 2 2 - Y.1.2 0 0)
      invFun := fun v =>
        ⟨(Matrix.of ![![v.1, v.2.1, v.2.2.2.2], ![0, v.1, 0], ![0, d1 * v.2.2.2.2, v.1]],
          Matrix.of ![![v.2.2.1, v.2.2.2.1, 0], ![0, v.2.2.1, 0], ![0, 0, v.2.2.1 + v.2.2.2.2]]), by
          refine ⟨?_, ?_, ?_⟩ <;> ext i j <;>
            (simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three];
             fin_cases i <;> fin_cases j <;>
             simp [hP00, hP10, hP11, hP12, hP20, hPc, hPe,
               hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd, hQe, d1] <;> ring)⟩
      map_add' := fun _ _ => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (by simp; ring))))
      map_smul' := fun _ _ => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (by simp; ring))))
      left_inv := by
        rintro ⟨⟨C, D⟩, hCD⟩
        obtain ⟨hc10, hc20, hc12, hd10, hd20, hd12, hc11, hd11, hc22, hd02, hd21, hc02, hc21⟩ :=
          hkey C D hCD
        apply Subtype.ext; apply Prod.ext
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [d1, hc10, hc20, hc12, hc11, hc22, hc02, hc21]
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [hd10, hd20, hd12, hd11, hd02, hd21]
      right_inv := fun v => by simp }
  rw [dDim, e.finrank_eq]
  simp [Module.finrank_prod, Module.finrank_self]

/-- Key characterization for `E01` RREF Form III. -/
private lemma E01_form3_key {P Q : Mat3 K}
    (hP00 : P 0 0 = 0) (hP10 : P 1 0 = 0) (hP11 : P 1 1 = 0) (hP12 : P 1 2 = 0) (hP20 : P 2 0 = 0)
    (hQ00 : Q 0 0 = 0) (hQ10 : Q 1 0 = 0) (hQ11 : Q 1 1 = 0) (hQ12 : Q 1 2 = 0) (hQ20 : Q 2 0 = 0)
    (hPc : P 0 2 = 0) (hPd : P 2 1 = 1) (hPe : P 2 2 = 0)
    (hQc : Q 0 2 = 0) (hQd : Q 2 1 = 0) (hQe : Q 2 2 = 1)
    (hliPQ : LinearIndependent K (![1, P, Q] : Fin 3 → Mat3 K)) (hnsPQ : ¬ IsStar P Q)
    (C D : Mat3 K) (hCD : (C, D) ∈ Wsub P Q) :
    C 1 0 = 0 ∧ C 2 0 = 0 ∧ C 1 2 = 0 ∧ D 1 0 = 0 ∧ D 2 0 = 0 ∧ D 1 2 = 0 ∧
    C 1 1 = C 0 0 ∧ D 1 1 = D 0 0 ∧ C 0 2 = 0 ∧ C 2 2 = C 0 0 ∧ D 0 2 = 0 ∧ D 2 1 = 0 ∧
    C 2 1 = D 2 2 - D 0 0 := by
  let b1 := P 0 1; let b2 := Q 0 1
  obtain ⟨hc10, hc20, hc12, hd10, hd20, hd12⟩ :=
    E01_zero_entries hP00 hP10 hP11 hP12 hP20 hQ00 hQ10 hQ11 hQ12 hQ20 hliPQ hnsPQ hCD
  rcases hCD with ⟨h1, h2, h3⟩
  have he1C : b1 * (C 1 1 - C 0 0) - C 0 2 = 0 := by
    have := congrFun (congrFun h1 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12, hP20, hPc, hPd,
      hPe, hc10, hc20, hc12] at this
    dsimp only [b1]; linear_combination this
  have he3C : C 1 1 - C 2 2 = 0 := by
    have := congrFun (congrFun h1 2) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12, hP20, hPc, hPd,
      hPe, hc10, hc20, hc12] at this
    linear_combination this
  have he1D : b2 * (D 1 1 - D 0 0) = 0 := by
    have := congrFun (congrFun h2 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd,
      hQe, hd10, hd20, hd12] at this
    dsimp only [b2]; linear_combination this
  have he2D : D 0 2 = 0 := by
    have := congrFun (congrFun h2 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd,
      hQe, hd10, hd20, hd12] at this
    linear_combination -this
  have he3D : D 2 1 = 0 := by
    have := congrFun (congrFun h2 2) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd,
      hQe, hd10, hd20, hd12] at this
    linear_combination this
  have he1M : b1 * (D 1 1 - D 0 0) + b2 * (C 1 1 - C 0 0) = 0 := by
    have := congrFun (congrFun h3 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12,
      hP20, hPc, hPd, hPe, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd, hQe, hc10, hc20, hc12, hd10,
      hd20, hd12, he2D, he3D] at this
    dsimp only [b1, b2]; linear_combination this
  have he2M : C 0 2 = 0 := by
    have := congrFun (congrFun h3 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12,
      hP20, hPc, hPd, hPe, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd, hQe, hc10, hc20, hc12, hd10,
      hd20, hd12, he2D, he3D] at this
    linear_combination -this
  have he3M : (D 1 1 - D 2 2) + C 2 1 = 0 := by
    have := congrFun (congrFun h3 2) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, hP00, hP10, hP11, hP12,
      hP20, hPc, hPd, hPe, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd, hQe, hc10, hc20, hc12, hd10,
      hd20, hd12, he2D, he3D] at this
    linear_combination this
  let Dc := C 1 1 - C 0 0; let Dd := D 1 1 - D 0 0
  have hb1Dc : b1 * Dc = 0 := by dsimp only [Dc]; linear_combination he1C + he2M
  have hnotboth0 : ¬ (b1 = 0 ∧ b2 = 0) := by
    rintro ⟨hb10, hb20⟩
    have hP_out : P = outer3 ![0, 0, 1] ![0, 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [outer3, hP00, hP10, hP11, hP12, hP20, hPc, hPd, hPe, show P 0 1 = 0 from hb10]
    have hQ_out : Q = outer3 ![0, 0, 1] ![0, 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [outer3, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd, hQe, show Q 0 1 = 0 from hb20]
    have hu_ne : (![0, 0, 1] : Vec3 K) ≠ 0 := fun h => one_ne_zero (congrFun h 2)
    have hv_li : LinearIndependent K (![(![0, 1, 0] : Vec3 K), ![0, 0, 1]] : Fin 2 → Vec3 K) := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have h1 := congrFun hg 1; have h2 := congrFun hg 2
      simp [Fin.sum_univ_two] at h1 h2
      intro i; fin_cases i <;> assumption
    exact hnsPQ (Or.inl ⟨![0, 0, 1], ![0, 1, 0], ![0, 0, 1], hu_ne, hv_li,
      ⟨0, by simp [hP_out]⟩, ⟨0, by simp [hQ_out]⟩⟩)
  have hDcDd : Dc = 0 ∧ Dd = 0 := by
    by_cases hb1_ne : b1 ≠ 0
    · have hDc0 : Dc = 0 := (mul_eq_zero.mp hb1Dc).resolve_left hb1_ne
      have hDd0 : Dd = 0 := by
        have : b1 * Dd = 0 := by linear_combination he1M - b2 * hDc0
        exact (mul_eq_zero.mp this).resolve_left hb1_ne
      exact ⟨hDc0, hDd0⟩
    · push Not at hb1_ne
      have hb2_ne : b2 ≠ 0 := fun h2 => hnotboth0 ⟨hb1_ne, h2⟩
      have hDd0 : Dd = 0 := (mul_eq_zero.mp he1D).resolve_left hb2_ne
      have hDc0 : Dc = 0 := by
        have : b2 * Dc = 0 := by linear_combination he1M - Dd * hb1_ne
        exact (mul_eq_zero.mp this).resolve_left hb2_ne
      exact ⟨hDc0, hDd0⟩
  have hc11 : C 1 1 = C 0 0 := sub_eq_zero.mp hDcDd.1
  have hd11 : D 1 1 = D 0 0 := sub_eq_zero.mp hDcDd.2
  have hc22 : C 2 2 = C 0 0 := by linear_combination -he3C + hDcDd.1
  have hc21 : C 2 1 = D 2 2 - D 0 0 := by linear_combination he3M - hDcDd.2
  exact ⟨hc10, hc20, hc12, hd10, hd20, hd12, hc11, hd11, he2M, hc22, he2D, he3D, hc21⟩

/-- `E01` RREF Form III (`zDim = 2`). -/
private lemma zDim_E01_form3 {P Q : Mat3 K}
    (hP00 : P 0 0 = 0) (hP10 : P 1 0 = 0) (hP11 : P 1 1 = 0) (hP12 : P 1 2 = 0) (hP20 : P 2 0 = 0)
    (hQ00 : Q 0 0 = 0) (hQ10 : Q 1 0 = 0) (hQ11 : Q 1 1 = 0) (hQ12 : Q 1 2 = 0) (hQ20 : Q 2 0 = 0)
    (hPc : P 0 2 = 0) (hPd : P 2 1 = 1) (hPe : P 2 2 = 0)
    (hQc : Q 0 2 = 0) (hQd : Q 2 1 = 0) (hQe : Q 2 2 = 1)
    (hliPQ : LinearIndependent K (![1, P, Q] : Fin 3 → Mat3 K)) (hnsPQ : ¬ IsStar P Q) :
    zDim P Q = 2 := by
  have hkey := E01_form3_key hP00 hP10 hP11 hP12 hP20 hQ00 hQ10 hQ11 hQ12 hQ20 hPc hPd hPe hQc hQd hQe hliPQ hnsPQ
  let e : Z2 P Q ≃ₗ[K] (Fin 2 → K) :=
    { toFun := fun C => ![C.1 0 0, C.1 0 1]
      invFun := fun v => ⟨Matrix.of ![![v 0, v 1, 0], ![0, v 0, 0], ![0, 0, v 0]],
        ⟨by ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
            fin_cases i <;> fin_cases j <;>
              simp [hP00, hP10, hP11, hP12, hP20, hPc, hPd, hPe] <;> ring,
         by ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
            fin_cases i <;> fin_cases j <;>
              simp [hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd, hQe] <;> ring⟩⟩
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
      left_inv := by
        rintro ⟨C, hCP, hCQ⟩
        have hCD : (C, (0 : Mat3 K)) ∈ Wsub P Q :=
          ⟨hCP, by change Q * 0 = 0 * Q; simp,
           by change P * 0 - 0 * P = C * Q - Q * C; rw [mul_zero, zero_mul, sub_self, hCQ, sub_self]⟩
        obtain ⟨hc10, hc20, hc12, -, -, -, hc11, -, hc02, hc22, -, -, hc21⟩ := hkey C 0 hCD
        simp only [Matrix.zero_apply, sub_zero] at hc21
        apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
          simp [hc10, hc20, hc12, hc11, hc02, hc22, hc21]
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  exact zDim_eq_two_of_Z2_equiv e

/-- `E01` RREF Form III: `(c1, d1, e1) = (0, 1, 0)`, `(c2, d2, e2) = (0, 0, 1)`. -/
private lemma zDim_and_dDim_E01_form3 {P Q : Mat3 K}
    (hP00 : P 0 0 = 0) (hP10 : P 1 0 = 0) (hP11 : P 1 1 = 0) (hP12 : P 1 2 = 0) (hP20 : P 2 0 = 0)
    (hQ00 : Q 0 0 = 0) (hQ10 : Q 1 0 = 0) (hQ11 : Q 1 1 = 0) (hQ12 : Q 1 2 = 0) (hQ20 : Q 2 0 = 0)
    (hPc : P 0 2 = 0) (hPd : P 2 1 = 1) (hPe : P 2 2 = 0)
    (hQc : Q 0 2 = 0) (hQd : Q 2 1 = 0) (hQe : Q 2 2 = 1)
    (hliPQ : LinearIndependent K (![1, P, Q] : Fin 3 → Mat3 K)) (hnsPQ : ¬ IsStar P Q) :
    zDim P Q = 2 ∧ dDim P Q = 5 := by
  refine ⟨zDim_E01_form3 hP00 hP10 hP11 hP12 hP20 hQ00 hQ10 hQ11 hQ12 hQ20 hPc hPd hPe hQc hQd hQe hliPQ hnsPQ, ?_⟩
  have hkey := E01_form3_key hP00 hP10 hP11 hP12 hP20 hQ00 hQ10 hQ11 hQ12 hQ20 hPc hPd hPe hQc hQd hQe hliPQ hnsPQ
  let e : Wsub P Q ≃ₗ[K] (K × K × K × K × K) :=
    { toFun := fun Y => (Y.1.1 0 0, Y.1.1 0 1, Y.1.2 0 0, Y.1.2 0 1, Y.1.2 2 2 - Y.1.2 0 0)
      invFun := fun v =>
        ⟨(Matrix.of ![![v.1, v.2.1, 0], ![0, v.1, 0], ![0, v.2.2.2.2, v.1]],
          Matrix.of ![![v.2.2.1, v.2.2.2.1, 0], ![0, v.2.2.1, 0], ![0, 0, v.2.2.1 + v.2.2.2.2]]), by
          refine ⟨?_, ?_, ?_⟩ <;> ext i j <;>
            (simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three];
             fin_cases i <;> fin_cases j <;>
             simp [hP00, hP10, hP11, hP12, hP20, hPc, hPd,
               hPe, hQ00, hQ10, hQ11, hQ12, hQ20, hQc, hQd, hQe] <;> ring)⟩
      map_add' := fun _ _ => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (by simp; ring))))
      map_smul' := fun _ _ => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (by simp; ring))))
      left_inv := by
        rintro ⟨⟨C, D⟩, hCD⟩
        obtain ⟨hc10, hc20, hc12, hd10, hd20, hd12, hc11, hd11, hc02, hc22, hd02, hd21, hc21⟩ :=
          hkey C D hCD
        apply Subtype.ext; apply Prod.ext
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [hc10, hc20, hc12, hc11, hc02, hc22, hc21]
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [hd10, hd20, hd12, hd11, hd02, hd21]
      right_inv := fun v => by simp }
  rw [dDim, e.finrank_eq]
  simp [Module.finrank_prod, Module.finrank_self]

/-- Normal form 2 for Theorem 3.3: `A, B ∈ Z1 (E3 0 1)` non-commuting, non-star. -/
private lemma zDim_and_dDim_in_Z1_E01 {A B : Mat3 K}
    (hind : LinearIndependent K (![1, A, B] : Fin 3 → Mat3 K))
    (hnc : A * B ≠ B * A) (hnstar : ¬ IsStar A B)
    (hA0 : A ∈ Z1 (E3 (K := K) 0 1)) (hB0 : B ∈ Z1 (E3 (K := K) 0 1)) :
    zDim A B = 2 ∧ dDim A B = 5 := by
  let A' : Mat3 K := A + (-A 0 0) • 1
  let B' : Mat3 K := B + (-B 0 0) • 1
  rw [← zDim_add_smul_one A B (-A 0 0) (-B 0 0), ← dDim_add_smul_one A B (-A 0 0) (-B 0 0)]
  have hA'_Z : E3 (K := K) 0 1 * A' = A' * E3 (K := K) 0 1 := by
    have h1 : E3 (K := K) 0 1 * A = A * E3 (K := K) 0 1 := hA0
    simp only [A', mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h1]
  have hB'_Z : E3 (K := K) 0 1 * B' = B' * E3 (K := K) 0 1 := by
    have h1 : E3 (K := K) 0 1 * B = B * E3 (K := K) 0 1 := hB0
    simp only [B', mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h1]
  have hA'00 : A' 0 0 = 0 := by simp [A']
  have hB'00 : B' 0 0 = 0 := by simp [B']
  have hA'10 : A' 1 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hA'_Z 0) 0
  have hA'11 : A' 1 1 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three, hA'00] using congrFun (congrFun hA'_Z 0) 1
  have hA'12 : A' 1 2 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hA'_Z 0) 2
  have hA'20 : A' 2 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun hA'_Z 2) 1).symm
  have hB'10 : B' 1 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hB'_Z 0) 0
  have hB'11 : B' 1 1 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three, hB'00] using congrFun (congrFun hB'_Z 0) 1
  have hB'12 : B' 1 2 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hB'_Z 0) 2
  have hB'20 : B' 2 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun hB'_Z 2) 1).symm
  have hind' : LinearIndependent K (![1, A', B'] : Fin 3 → Mat3 K) := by
    rw [Fintype.linearIndependent_iff] at hind ⊢
    intro g hg
    rw [Fin.sum_univ_three] at hg
    change g 0 • (1 : Mat3 K) + g 1 • A' + g 2 • B' = 0 at hg
    have hsum : (g 0 - g 1 * A 0 0 - g 2 * B 0 0) • (1 : Mat3 K) + g 1 • A + g 2 • B = 0 := by
      dsimp only [A', B'] at hg; rw [← hg]; module
    have h012 := hind ![g 0 - g 1 * A 0 0 - g 2 * B 0 0, g 1, g 2] (by
      rw [Fin.sum_univ_three]; exact hsum)
    have hg1 : g 1 = 0 := h012 1
    have hg2 : g 2 = 0 := h012 2
    have hg0 : g 0 = 0 := by have := h012 0; simp [hg1, hg2] at this; exact this
    intro i; fin_cases i <;> assumption
  have hnc' : A' * B' ≠ B' * A' := by
    intro heq; apply hnc
    have hsub : A' * B' - B' * A' = 0 := sub_eq_zero.mpr heq
    dsimp only [A', B'] at hsub
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at hsub
    apply sub_eq_zero.mp; rw [← hsub]; module
  have hnstar' : ¬ IsStar A' B' := fun h =>
    hnstar (by
      have h1 := isStar_add_smul_one h (A 0 0) (B 0 0)
      have hAeq : A' + A 0 0 • 1 = A := by dsimp only [A']; module
      have hBeq : B' + B 0 0 • 1 = B := by dsimp only [B']; module
      rwa [hAeq, hBeq] at h1)
  have hgl2_pres : ∀ {a b c d : K}, a * d - b * c ≠ 0 →
      let P := a • A' + b • B'
      let Q := c • A' + d • B'
      P 0 0 = 0 ∧ P 1 0 = 0 ∧ P 1 1 = 0 ∧ P 1 2 = 0 ∧ P 2 0 = 0 ∧
      Q 0 0 = 0 ∧ Q 1 0 = 0 ∧ Q 1 1 = 0 ∧ Q 1 2 = 0 ∧ Q 2 0 = 0 ∧
      LinearIndependent K (![1, P, Q] : Fin 3 → Mat3 K) ∧ ¬ IsStar P Q ∧
      zDim A' B' = zDim P Q ∧ dDim A' B' = dDim P Q := by
    intro a b c d hΔ
    refine ⟨by simp [hA'00, hB'00], by simp [hA'10, hB'10], by simp [hA'11, hB'11],
      by simp [hA'12, hB'12], by simp [hA'20, hB'20],
      by simp [hA'00, hB'00], by simp [hA'10, hB'10], by simp [hA'11, hB'11],
      by simp [hA'12, hB'12], by simp [hA'20, hB'20], ?_, ?_,
      (zDim_gl2 hΔ A' B').symm, (dDim_gl2 hΔ A' B').symm⟩
    · rw [Fintype.linearIndependent_iff] at hind' ⊢
      intro g hg
      rw [Fin.sum_univ_three] at hg
      change g 0 • (1 : Mat3 K) + g 1 • (a • A' + b • B') + g 2 • (c • A' + d • B') = 0 at hg
      have hsum : g 0 • (1 : Mat3 K) + (g 1 * a + g 2 * c) • A' + (g 1 * b + g 2 * d) • B' = 0 := by
        rw [← hg]; module
      have h012 := hind' ![g 0, g 1 * a + g 2 * c, g 1 * b + g 2 * d] (by
        rw [Fin.sum_univ_three]; exact hsum)
      have hg0 : g 0 = 0 := h012 0
      have h1 : g 1 * a + g 2 * c = 0 := h012 1
      have h2 : g 1 * b + g 2 * d = 0 := h012 2
      have hg1 : g 1 = 0 := by
        have : (a * d - b * c) * g 1 = 0 := by linear_combination d * h1 - c * h2
        exact (mul_eq_zero.mp this).resolve_left hΔ
      have hg2 : g 2 = 0 := by
        have : (a * d - b * c) * g 2 = 0 := by linear_combination a * h2 - b * h1
        exact (mul_eq_zero.mp this).resolve_left hΔ
      intro i; fin_cases i <;> assumption
    · intro hst
      let Δ := a * d - b * c
      have hΔinv : (d / Δ) * (a / Δ) - (-b / Δ) * (-c / Δ) ≠ 0 := by
        have : (d / Δ) * (a / Δ) - (-b / Δ) * (-c / Δ) = Δ⁻¹ := by
          calc (d / Δ) * (a / Δ) - (-b / Δ) * (-c / Δ) = (a * d - b * c) / (Δ * Δ) := by ring
            _ = Δ / (Δ * Δ) := rfl
            _ = Δ⁻¹ := by rw [div_mul_eq_div_div, div_self hΔ, one_div]
        rw [this]; exact inv_ne_zero hΔ
      have hback := isStar_gl2 hΔinv hst
      have hAback : (d / Δ) • (a • A' + b • B') + (-b / Δ) • (c • A' + d • B') = A' := by
        have hc1 : (d / Δ) * a + (-b / Δ) * c = 1 := by
          calc (d / Δ) * a + (-b / Δ) * c = Δ / Δ := by dsimp only [Δ]; ring
            _ = 1 := div_self hΔ
        have hc2 : (d / Δ) * b + (-b / Δ) * d = 0 := by ring
        calc (d / Δ) • (a • A' + b • B') + (-b / Δ) • (c • A' + d • B')
            = ((d / Δ) * a + (-b / Δ) * c) • A' + ((d / Δ) * b + (-b / Δ) * d) • B' := by module
          _ = A' := by rw [hc1, hc2, one_smul, zero_smul, add_zero]
      have hBback : (-c / Δ) • (a • A' + b • B') + (a / Δ) • (c • A' + d • B') = B' := by
        have hc1 : (-c / Δ) * a + (a / Δ) * c = 0 := by ring
        have hc2 : (-c / Δ) * b + (a / Δ) * d = 1 := by
          calc (-c / Δ) * b + (a / Δ) * d = Δ / Δ := by dsimp only [Δ]; ring
            _ = 1 := div_self hΔ
        calc (-c / Δ) • (a • A' + b • B') + (a / Δ) • (c • A' + d • B')
            = ((-c / Δ) * a + (a / Δ) * c) • A' + ((-c / Δ) * b + (a / Δ) * d) • B' := by module
          _ = B' := by rw [hc1, hc2, zero_smul, one_smul, zero_add]
      rw [hAback, hBback] at hback
      exact hnstar' hback
  have hminor : (A' 0 2 * B' 2 1 - B' 0 2 * A' 2 1 ≠ 0) ∨
      (A' 0 2 * B' 2 2 - B' 0 2 * A' 2 2 ≠ 0) ∨
      (A' 2 1 * B' 2 2 - B' 2 1 * A' 2 2 ≠ 0) := by
    by_contra hall
    push Not at hall
    apply hnc'
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hA'00, hA'10, hA'11, hA'12, hA'20,
        hB'00, hB'10, hB'11, hB'12, hB'20]
    · linear_combination hall.1
    · linear_combination hall.2.1
    · linear_combination -hall.2.2
    · ring
  by_cases hΔ1 : A' 0 2 * B' 2 1 - B' 0 2 * A' 2 1 ≠ 0
  · let Δ := A' 0 2 * B' 2 1 - B' 0 2 * A' 2 1
    let a := B' 2 1 / Δ; let b := -A' 2 1 / Δ
    let c := -B' 0 2 / Δ; let d := A' 0 2 / Δ
    have hΔ : a * d - b * c ≠ 0 := by
      have h1 : a * d - b * c = (A' 0 2 * B' 2 1 - B' 0 2 * A' 2 1) / (Δ * Δ) := by
        dsimp only [a, b, c, d]; ring
      change a * d - b * c ≠ 0
      rw [h1, show A' 0 2 * B' 2 1 - B' 0 2 * A' 2 1 = Δ from rfl, div_mul_eq_div_div, div_self hΔ1, one_div]
      exact inv_ne_zero hΔ1
    obtain ⟨hP00, hP10, hP11, hP12, hP20, hQ00, hQ10, hQ11, hQ12, hQ20, hliPQ, hnsPQ, hz_eq, hd_eq⟩ :=
      hgl2_pres hΔ
    let P := a • A' + b • B'; let Q := c • A' + d • B'
    rw [hz_eq, hd_eq]
    exact zDim_and_dDim_E01_form1 hP00 hP10 hP11 hP12 hP20 hQ00 hQ10 hQ11 hQ12 hQ20
      (by trans (Δ / Δ)
          · dsimp only [P, a, b, Δ]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
          · exact div_self hΔ1)
      (by dsimp only [P, a, b]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring)
      (by dsimp only [Q, c, d]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring)
      (by trans (Δ / Δ)
          · dsimp only [Q, c, d, Δ]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
          · exact div_self hΔ1)
      hliPQ hnsPQ
  · push Not at hΔ1
    by_cases hΔ2 : A' 0 2 * B' 2 2 - B' 0 2 * A' 2 2 ≠ 0
    · let Δ := A' 0 2 * B' 2 2 - B' 0 2 * A' 2 2
      let a := B' 2 2 / Δ; let b := -A' 2 2 / Δ
      let c := -B' 0 2 / Δ; let d := A' 0 2 / Δ
      have hΔ : a * d - b * c ≠ 0 := by
        have h1 : a * d - b * c = (A' 0 2 * B' 2 2 - B' 0 2 * A' 2 2) / (Δ * Δ) := by
          dsimp only [a, b, c, d]; ring
        rw [h1, show A' 0 2 * B' 2 2 - B' 0 2 * A' 2 2 = Δ from rfl, div_mul_eq_div_div, div_self hΔ2, one_div]
        exact inv_ne_zero hΔ2
      obtain ⟨hP00, hP10, hP11, hP12, hP20, hQ00, hQ10, hQ11, hQ12, hQ20, hliPQ, hnsPQ, hz_eq, hd_eq⟩ :=
        hgl2_pres hΔ
      let P := a • A' + b • B'; let Q := c • A' + d • B'
      rw [hz_eq, hd_eq]
      exact zDim_and_dDim_E01_form2 hP00 hP10 hP11 hP12 hP20 hQ00 hQ10 hQ11 hQ12 hQ20
        (by trans (Δ / Δ)
            · dsimp only [P, a, b, Δ]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
            · exact div_self hΔ2)
        (by dsimp only [P, a, b]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring)
        (by dsimp only [Q, c, d]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring)
        (by trans ((A' 0 2 * B' 2 1 - B' 0 2 * A' 2 1) / Δ)
            · dsimp only [Q, c, d]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
            · rw [hΔ1, zero_div])
        (by trans (Δ / Δ)
            · dsimp only [Q, c, d, Δ]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
            · exact div_self hΔ2)
        hliPQ hnsPQ
    · push Not at hΔ2
      have hΔ3 : A' 2 1 * B' 2 2 - B' 2 1 * A' 2 2 ≠ 0 := by
        rcases hminor with h1 | h2 | h3
        · exact absurd hΔ1 h1
        · exact absurd hΔ2 h2
        · exact h3
      let Δ := A' 2 1 * B' 2 2 - B' 2 1 * A' 2 2
      let a := B' 2 2 / Δ; let b := -A' 2 2 / Δ
      let c := -B' 2 1 / Δ; let d := A' 2 1 / Δ
      have hΔ : a * d - b * c ≠ 0 := by
        have h1 : a * d - b * c = (A' 2 1 * B' 2 2 - B' 2 1 * A' 2 2) / (Δ * Δ) := by
          dsimp only [a, b, c, d]; ring
        rw [h1, show A' 2 1 * B' 2 2 - B' 2 1 * A' 2 2 = Δ from rfl, div_mul_eq_div_div, div_self hΔ3, one_div]
        exact inv_ne_zero hΔ3
      obtain ⟨hP00, hP10, hP11, hP12, hP20, hQ00, hQ10, hQ11, hQ12, hQ20, hliPQ, hnsPQ, hz_eq, hd_eq⟩ :=
        hgl2_pres hΔ
      let P := a • A' + b • B'; let Q := c • A' + d • B'
      rw [hz_eq, hd_eq]
      exact zDim_and_dDim_E01_form3 hP00 hP10 hP11 hP12 hP20 hQ00 hQ10 hQ11 hQ12 hQ20
        (by trans ((A' 0 2 * B' 2 2 - B' 0 2 * A' 2 2) / Δ)
            · dsimp only [P, a, b]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
            · rw [hΔ2, zero_div])
        (by trans (Δ / Δ)
            · dsimp only [P, a, b, Δ]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
            · exact div_self hΔ3)
        (by dsimp only [P, a, b]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring)
        (by trans (-(A' 0 2 * B' 2 1 - B' 0 2 * A' 2 1) / Δ)
            · dsimp only [Q, c, d]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
            · rw [hΔ1, neg_zero, zero_div])
        (by dsimp only [Q, c, d]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring)
        (by trans (Δ / Δ)
            · dsimp only [Q, c, d, Δ]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
            · exact div_self hΔ3)
        hliPQ hnsPQ

/-- Theorem 3.3: Every non-commuting, non-star 2-plane with `2 ≤ zDim A B` satisfies
`zDim A B = 2 ∧ dDim A B = 5`, AND every non-scalar `X ∈ Z2 A B` is rank-1-mod-scalar. -/
private lemma zDim_and_dDim_of_zDim_ge_two_noncomm {A B : Mat3 K}
    (hind : LinearIndependent K (![1, A, B] : Fin 3 → Mat3 K))
    (hnc : A * B ≠ B * A) (hnstar : ¬ IsStar A B) (hz2 : 2 ≤ zDim A B) :
    zDim A B = 2 ∧ dDim A B = 5 := by
  -- Find a non-scalar `X ∈ Z2 A B`.
  have h1_mem : (1 : Mat3 K) ∈ Z2 A B :=
    ⟨by change A * 1 = 1 * A; simp, by change B * 1 = 1 * B; simp⟩
  have hlt : Submodule.span K ({(1 : Mat3 K)} : Set (Mat3 K)) < Z2 A B := by
    apply lt_of_le_of_ne
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact h1_mem
    · intro heq
      have hdim : zDim A B = 1 := by
        rw [zDim, ← heq, finrank_span_singleton one_ne_zero]
      omega
  obtain ⟨X, hX_Z2, hX_nmem⟩ := SetLike.exists_of_lt hlt
  have hX_nsc : ∀ c : K, X ≠ c • 1 := fun c hc =>
    hX_nmem (Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩)
  -- `X` MUST satisfy `IsRk1Mod X`, else `A, B ∈ Z1 X = span(1, X, X²)` commute!
  have hX_rk1 : IsRk1Mod X := by
    by_contra hnrk
    obtain ⟨hZ1_eq, -⟩ := Z1_of_regular hX_nsc hnrk
    have hmem : ∀ M : Mat3 K, M ∈ Submodule.span K ({1, X, X * X} : Set (Mat3 K)) →
        ∃ a0 a1 a2 : K, M = a0 • 1 + a1 • X + a2 • (X * X) := by
      intro M hM
      have hset : ({1, X, X * X} : Set (Mat3 K)) = Set.range (![1, X, X * X] : Fin 3 → Mat3 K) := by
        ext Y; constructor
        · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      rw [hset, Submodule.mem_span_range_iff_exists_fun] at hM
      obtain ⟨c, hc⟩ := hM
      have h2 : (![1, X, X * X] : Fin 3 → Mat3 K) 2 = X * X := rfl
      exact ⟨c 0, c 1, c 2, by simpa [Fin.sum_univ_three, h2] using hc.symm⟩
    obtain ⟨a0, a1, a2, hAeq⟩ := hmem A (hZ1_eq ▸ hX_Z2.1.symm)
    obtain ⟨b0, b1, b2, hBeq⟩ := hmem B (hZ1_eq ▸ hX_Z2.2.symm)
    apply hnc
    rw [hAeq, hBeq]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
    module
  obtain ⟨lam, u, v, hu, hv, hXeq⟩ := hX_rk1
  have hA_out : outer3 u v * A = A * outer3 u v := by
    rw [← hXeq]; have h1 : A * X = X * A := hX_Z2.1
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h1]
  have hB_out : outer3 u v * B = B * outer3 u v := by
    rw [← hXeq]; have h1 : B * X = X * B := hX_Z2.2
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h1]
  rcases outer3_conj_normal hu hv with ⟨hvu, Q, hQ⟩ | ⟨-, Q, hQ⟩
  · rw [← zDim_conj Q, ← dDim_conj Q]
    have hliQ : LinearIndependent K (![1, conjEquiv Q A, conjEquiv Q B] : Fin 3 → Mat3 K) := by
      rw [Fintype.linearIndependent_iff] at hind ⊢
      intro g hg
      apply hind g
      apply (conjEquiv Q).injective
      rw [map_zero, map_sum, Fin.sum_univ_three]
      rw [Fin.sum_univ_three] at hg
      have h1 : conjEquiv Q (1 : Mat3 K) = 1 := by simp [conjEquiv]
      simpa [h1] using hg
    have hncQ : conjEquiv Q A * conjEquiv Q B ≠ conjEquiv Q B * conjEquiv Q A := by
      intro heq; apply hnc; apply (conjEquiv Q).injective
      rw [conjEquiv_mul, conjEquiv_mul]; exact heq
    have hnsQ : ¬ IsStar (conjEquiv Q A) (conjEquiv Q B) := fun h =>
      hnstar (by
        have hback := isStar_conj (P := Q⁻¹) h
        have hA' : conjEquiv Q⁻¹ (conjEquiv Q A) = A := by
          simp [conjEquiv, ← mul_assoc]
        have hB' : conjEquiv Q⁻¹ (conjEquiv Q B) = B := by
          simp [conjEquiv, ← mul_assoc]
        rwa [hA', hB'] at hback)
    have hAQ : conjEquiv Q A ∈ Z1 (E3 (K := K) 0 0) := by
      change E3 0 0 * conjEquiv Q A = conjEquiv Q A * E3 0 0
      have hc : (dotProduct v u • E3 0 0) * conjEquiv Q A = conjEquiv Q A * (dotProduct v u • E3 0 0) := by
        rw [← hQ, ← conjEquiv_mul, ← conjEquiv_mul, hA_out]
      simp only [smul_mul_assoc, mul_smul_comm] at hc
      exact smul_right_injective (Mat3 K) hvu hc
    have hBQ : conjEquiv Q B ∈ Z1 (E3 (K := K) 0 0) := by
      change E3 0 0 * conjEquiv Q B = conjEquiv Q B * E3 0 0
      have hc : (dotProduct v u • E3 0 0) * conjEquiv Q B = conjEquiv Q B * (dotProduct v u • E3 0 0) := by
        rw [← hQ, ← conjEquiv_mul, ← conjEquiv_mul, hB_out]
      simp only [smul_mul_assoc, mul_smul_comm] at hc
      exact smul_right_injective (Mat3 K) hvu hc
    exact zDim_and_dDim_in_Z1_E00 hliQ hncQ hnsQ hAQ hBQ
  · rw [← zDim_conj Q, ← dDim_conj Q]
    have hliQ : LinearIndependent K (![1, conjEquiv Q A, conjEquiv Q B] : Fin 3 → Mat3 K) := by
      rw [Fintype.linearIndependent_iff] at hind ⊢
      intro g hg
      apply hind g
      apply (conjEquiv Q).injective
      rw [map_zero, map_sum, Fin.sum_univ_three]
      rw [Fin.sum_univ_three] at hg
      have h1 : conjEquiv Q (1 : Mat3 K) = 1 := by simp [conjEquiv]
      simpa [h1] using hg
    have hncQ : conjEquiv Q A * conjEquiv Q B ≠ conjEquiv Q B * conjEquiv Q A := by
      intro heq; apply hnc; apply (conjEquiv Q).injective
      rw [conjEquiv_mul, conjEquiv_mul]; exact heq
    have hnsQ : ¬ IsStar (conjEquiv Q A) (conjEquiv Q B) := fun h =>
      hnstar (by
        have hback := isStar_conj (P := Q⁻¹) h
        have hA' : conjEquiv Q⁻¹ (conjEquiv Q A) = A := by
          simp [conjEquiv, ← mul_assoc]
        have hB' : conjEquiv Q⁻¹ (conjEquiv Q B) = B := by
          simp [conjEquiv, ← mul_assoc]
        rwa [hA', hB'] at hback)
    have hAQ : conjEquiv Q A ∈ Z1 (E3 (K := K) 0 1) := by
      change E3 0 1 * conjEquiv Q A = conjEquiv Q A * E3 0 1
      rw [← hQ, ← conjEquiv_mul, ← conjEquiv_mul, hA_out]
    have hBQ : conjEquiv Q B ∈ Z1 (E3 (K := K) 0 1) := by
      change E3 0 1 * conjEquiv Q B = conjEquiv Q B * E3 0 1
      rw [← hQ, ← conjEquiv_mul, ← conjEquiv_mul, hB_out]
    exact zDim_and_dDim_in_Z1_E01 hliQ hncQ hnsQ hAQ hBQ

/-- Dependent cases: `dDim (a • 1) (b • 1) = 18`, and `dDim M 0 = 2 * finrank (Z1 M)`. -/
private lemma dDim_zero_zero : dDim (0 : Mat3 K) (0 : Mat3 K) = 18 := by
  have htop : Wsub (0 : Mat3 K) (0 : Mat3 K) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨C, D⟩ _; exact ⟨by simp, by simp, by simp⟩
  rw [dDim, htop, finrank_top, Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self]

private lemma dDim_right_zero (M : Mat3 K) : dDim M 0 = 2 * Module.finrank K (Z1 M) := by
  let e : Wsub M 0 ≃ₗ[K] (Z1 M × Z1 M) :=
    { toFun := fun Y => (⟨Y.1.1, Y.2.1⟩, ⟨Y.1.2, by
        have h3 := Y.2.2.2
        simp only [mul_zero, zero_mul, sub_self] at h3
        exact sub_eq_zero.mp h3⟩)
      invFun := fun P => ⟨(P.1.1, P.2.1), P.1.2, by change 0 * P.2.1 = P.2.1 * 0; simp,
        by change M * P.2.1 - P.2.1 * M = P.1.1 * 0 - 0 * P.1.1
           have hM : M * P.2.1 = P.2.1 * M := P.2.2
           rw [hM, sub_self, mul_zero, zero_mul, sub_self]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [dDim, e.finrank_eq, Module.finrank_prod, two_mul]

open Classical in
/-- Dependent nonzero pair `(A₀, B₀) ∈ V0 × V0`: `dDim = 10` if rank-1-mod-1, else `dDim = 6`. -/
private lemma dDim_of_dep_nonzero {A B : Mat3 K}
    (hA0 : A 2 2 = 0) (hB0 : B 2 2 = 0)
    (hne : A ≠ 0 ∨ B ≠ 0) (hdep : ¬ LinearIndependent K (![1, A, B] : Fin 3 → Mat3 K)) :
    (IsRk1Mod (if A ≠ 0 then A else B) ∧ dDim A B = 10) ∨
    (¬ IsRk1Mod (if A ≠ 0 then A else B) ∧ dDim A B = 6) := by
  -- Any dependence `c0 • 1 + c1 • A + c2 • B = 0` evaluated at `(2, 2)` gives `c0 = 0`!
  have hlin_dep : ∃ c1 c2 : K, (c1 ≠ 0 ∨ c2 ≠ 0) ∧ c1 • A + c2 • B = 0 := by
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨g, hg, i, hi⟩ := hdep
    rw [Fin.sum_univ_three] at hg
    change g 0 • (1 : Mat3 K) + g 1 • A + g 2 • B = 0 at hg
    have hg0 : g 0 = 0 := by
      have := congrFun (congrFun hg 2) 2
      simpa [hA0, hB0] using this
    rw [hg0, zero_smul, zero_add] at hg
    refine ⟨g 1, g 2, ?_, hg⟩
    by_contra hall; push Not at hall
    fin_cases i
    · exact hi hg0
    · exact hi hall.1
    · exact hi hall.2
  have hM_red : dDim A B = dDim (if A ≠ 0 then A else B) 0 := by
    obtain ⟨c1, c2, hc, hsum⟩ := hlin_dep
    by_cases hA : A ≠ 0
    · simp only [if_pos hA]
      have hc2 : c2 ≠ 0 := by
        intro hc20; rw [hc20, zero_smul, add_zero] at hsum
        exact (hc.resolve_right (not_not.mpr hc20)) ((smul_eq_zero.mp hsum).resolve_right hA)
      have hΔ : (1 : K) * c2 - 0 * c1 ≠ 0 := by simpa using hc2
      have hgl := dDim_gl2 hΔ A B
      simp only [one_smul, zero_smul, add_zero, hsum] at hgl
      exact hgl.symm
    · push Not at hA
      have hif : (if A ≠ 0 then A else B) = B := if_neg (not_not.mpr hA)
      rw [hif, hA]
      have hΔ : (0 : K) * 0 - 1 * 1 ≠ 0 := by norm_num
      have hgl := dDim_gl2 hΔ 0 B
      simp only [zero_smul, one_smul, zero_add, add_zero] at hgl
      exact hgl.symm
  let M := if A ≠ 0 then A else B
  have hM_ne : M ≠ 0 := by
    dsimp only [M]
    by_cases hA : A ≠ 0
    · rw [if_pos hA]; exact hA
    · rw [if_neg hA]; exact hne.resolve_left hA
  have hM22 : M 2 2 = 0 := by
    dsimp only [M]
    by_cases hA : A ≠ 0
    · rw [if_pos hA]; exact hA0
    · rw [if_neg hA]; exact hB0
  have hM_nsc : ∀ c : K, M ≠ c • 1 := by
    intro c hc
    have hc0 : c = 0 := by have := congrFun (congrFun hc 2) 2; simpa [hM22] using this.symm
    rw [hc0, zero_smul] at hc; exact hM_ne hc
  rw [hM_red, dDim_right_zero]
  by_cases hrk : IsRk1Mod M
  · left; exact ⟨hrk, by rw [finrank_Z1_of_isRk1Mod hrk]⟩
  · right; exact ⟨hrk, by rw [(Z1_of_regular hM_nsc hrk).2]⟩

/-- Every pair `(A, B) ∈ Mat3 K × Mat3 K` has `dDim A B ∈ {3, 4, 5, 6, 8, 10, 18}`! -/
private lemma dDim_mem_strata (A B : Mat3 K) :
    dDim A B ∈ ({3, 4, 5, 6, 8, 10, 18} : Finset ℕ) := by
  let A0 : Mat3 K := A + (-A 2 2) • 1
  let B0 : Mat3 K := B + (-B 2 2) • 1
  rw [← dDim_add_smul_one A B (-A 2 2) (-B 2 2)]
  change dDim A0 B0 ∈ ({3, 4, 5, 6, 8, 10, 18} : Finset ℕ)
  have hA0 : A0 2 2 = 0 := by simp [A0]
  have hB0 : B0 2 2 = 0 := by simp [B0]
  by_cases h00 : A0 = 0 ∧ B0 = 0
  · rw [h00.1, h00.2, dDim_zero_zero]; simp
  by_cases hind : LinearIndependent K (![1, A0, B0] : Fin 3 → Mat3 K)
  · by_cases hstar : IsStar A0 B0
    · rw [dDim_of_isStar hstar]; simp
    by_cases hcomm : A0 * B0 = B0 * A0
    · rw [dDim_of_comm_not_star hind hcomm hstar]; simp
    have hz1_le : 1 ≤ zDim A0 B0 := by
      have h1 : (1 : Mat3 K) ∈ Z2 A0 B0 :=
        ⟨by change A0 * 1 = 1 * A0; simp, by change B0 * 1 = 1 * B0; simp⟩
      have hsub : Submodule.span K ({(1 : Mat3 K)} : Set (Mat3 K)) ≤ Z2 A0 B0 := by
        rw [Submodule.span_le, Set.singleton_subset_iff]; exact h1
      have := Submodule.finrank_mono hsub
      rw [finrank_span_singleton one_ne_zero] at this
      exact this
    by_cases hz2 : 2 ≤ zDim A0 B0
    · rw [(zDim_and_dDim_of_zDim_ge_two_noncomm hind hcomm hstar hz2).2]; simp
    · have hz1 : zDim A0 B0 = 1 := by omega
      by_cases hrk : ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ IsRk1Mod (a • A0 + b • B0)
      · rw [dDim_of_zDim_one_has_rk1 hind hz1 hrk]; simp
      · push Not at hrk
        rw [dDim_of_zDim_one_no_rk1 hind hz1 hrk]; simp
  · have hne : A0 ≠ 0 ∨ B0 ≠ 0 := by
      by_cases hA : A0 = 0
      · right; intro hB; exact h00 ⟨hA, hB⟩
      · left; exact hA
    rcases dDim_of_dep_nonzero hA0 hB0 hne hind with ⟨-, h10⟩ | ⟨-, h6⟩
    · rw [h10]; simp
    · rw [h6]; simp

end TwoPlaneDimensions

section StratumCounting

open Classical

variable {K : Type} [Field K] [Fintype K]

/-- Constant-fiber counting helper on `Finset`s. -/
private lemma card_eq_card_mul_of_fiber {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (m : ℕ)
    (hmaps : ∀ a ∈ s, f a ∈ t)
    (hfiber : ∀ b ∈ t, (s.filter (fun a => f a = b)).card = m) :
    s.card = t.card * m := by
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

/-- Double-counting helper: if `R : α → β → Prop` has left degree `dL` on `s` and right degree
`dR` on `t`, then `s.card * dL = t.card * dR`. -/
private lemma double_count_const {α β : Type*}
    (s : Finset α) (t : Finset β) (R : α → β → Prop) [DecidableRel R] (dL dR : ℕ)
    (hL : ∀ a ∈ s, (t.filter (fun b => R a b)).card = dL)
    (hR : ∀ b ∈ t, (s.filter (fun a => R a b)).card = dR) :
    s.card * dL = t.card * dR := by
  have h1 : ∑ a ∈ s, (t.filter (fun b => R a b)).card = s.card * dL := by
    rw [Finset.sum_congr rfl hL, Finset.sum_const, smul_eq_mul]
  have h2 : ∑ b ∈ t, (s.filter (fun a => R a b)).card = t.card * dR := by
    rw [Finset.sum_congr rfl hR, Finset.sum_const, smul_eq_mul]
  rw [← h1, ← h2]
  simp only [Finset.card_filter]
  exact Finset.sum_comm

private lemma two_le_card_field : 2 ≤ Fintype.card K :=
  Fintype.one_lt_card

private lemma card_sub_one_ne_zero : ((Fintype.card K : ℚ) - 1) ≠ 0 := by
  have h2 : (2 : ℚ) ≤ (Fintype.card K : ℚ) := by exact_mod_cast two_le_card_field (K := K)
  linarith

private lemma card_ne_zero_rat : (Fintype.card K : ℚ) ≠ 0 := by
  have h2 : (2 : ℚ) ≤ (Fintype.card K : ℚ) := by exact_mod_cast two_le_card_field (K := K)
  linarith

/-- Equivalence `Mat3 K ≃ K × V0 K` splitting off the `(2, 2)` scalar coordinate. -/
private def mat3EquivV0 : Mat3 K ≃ K × V0 K where
  toFun M := (M 2 2, proj0 M)
  invFun p := p.2.1 + p.1 • 1
  left_inv M := (eq_proj0_add_smul M).symm
  right_inv p := by
    apply Prod.ext
    · simp [p.2.2]
    · apply Subtype.ext; simp [proj0, p.2.2]

private lemma card_mat3 : Fintype.card (Mat3 K) = Fintype.card K ^ 9 := by
  rw [show Fintype.card (Mat3 K) = Fintype.card (Fin 3 → Fin 3 → K) from rfl]
  simp [Fintype.card_fun, ← pow_mul]

private lemma card_V0 : Fintype.card (V0 K) = Fintype.card K ^ 8 := by
  have h := Fintype.card_congr (mat3EquivV0 (K := K))
  rw [card_mat3, Fintype.card_prod] at h
  have hpos : 0 < Fintype.card K := by have := two_le_card_field (K := K); omega
  have hpow : Fintype.card K ^ 9 = Fintype.card K * Fintype.card K ^ 8 := by ring
  rw [hpow] at h
  exact Nat.eq_of_mul_eq_mul_left hpos h.symm

/-- Equivalence `(Mat3 K × Mat3 K) ≃ (K × K) × (V0 K × V0 K)` preserving `dDim`. -/
private def mat3ProdEquivV0 : (Mat3 K × Mat3 K) ≃ (K × K) × (V0 K × V0 K) where
  toFun X := ((X.1 2 2, X.2 2 2), (proj0 X.1, proj0 X.2))
  invFun p := (p.2.1.1 + p.1.1 • 1, p.2.2.1 + p.1.2 • 1)
  left_inv X := Prod.ext (eq_proj0_add_smul X.1).symm (eq_proj0_add_smul X.2).symm
  right_inv p := by
    refine Prod.ext (Prod.ext (by simp [p.2.1.2]) (by simp [p.2.2.2]))
      (Prod.ext (Subtype.ext (by simp [proj0, p.2.1.2])) (Subtype.ext (by simp [proj0, p.2.2.2])))

/-- Every stratum count in `Mat3 K × Mat3 K` equals `q ^ 2` times its count in `V0 K × V0 K`. -/
private lemma card_stratum_eq_q2_mul (k : ℕ) :
    (Finset.univ.filter fun X : Mat3 K × Mat3 K => dDim X.1 X.2 = k).card =
      Fintype.card K ^ 2 *
        (Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = k).card := by
  have heq : (Finset.univ.filter fun X : Mat3 K × Mat3 K => dDim X.1 X.2 = k).card =
      (Finset.univ.filter fun p : (K × K) × (V0 K × V0 K) => dDim p.2.1.1 p.2.2.1 = k).card := by
    apply Finset.card_bij (fun X _ => mat3ProdEquivV0 X)
    · intro X hX
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
      change dDim (proj0 X.1).1 (proj0 X.2).1 = k
      rw [← dDim_proj0]; exact hX
    · intro X1 _ X2 _ h; exact mat3ProdEquivV0.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨mat3ProdEquivV0.symm p, ?_, mat3ProdEquivV0.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change dDim (p.2.1.1 + p.1.1 • 1) (p.2.2.1 + p.1.2 • 1) = k
      rw [dDim_add_smul_one]; exact hp
  rw [heq]
  have hprod : (Finset.univ.filter fun p : (K × K) × (V0 K × V0 K) => dDim p.2.1.1 p.2.2.1 = k) =
      (Finset.univ : Finset (K × K)) ×ˢ
        (Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = k) := by
    ext ⟨a, b⟩; simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_prod, sq]

/-- On `V0 K × V0 K`, `LinearIndependent ![1, A, B]` is equivalent to `LinearIndependent ![A, B]`. -/
private lemma linIndep3_iff_linIndep2_V0 (A B : V0 K) :
    LinearIndependent K (![1, A.1, B.1] : Fin 3 → Mat3 K) ↔
      LinearIndependent K (![A.1, B.1] : Fin 2 → Mat3 K) := by
  constructor
  · intro h
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have h012 := h ![0, g 0, g 1] (by
      rw [Fin.sum_univ_three]
      change (0 : K) • (1 : Mat3 K) + g 0 • A.1 + g 1 • B.1 = 0
      simpa using hg)
    intro i; fin_cases i
    · exact h012 1
    · exact h012 2
  · intro h
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro g hg
    rw [Fin.sum_univ_three] at hg
    change g 0 • (1 : Mat3 K) + g 1 • A.1 + g 2 • B.1 = 0 at hg
    have hg0 : g 0 = 0 := by
      have := congrFun (congrFun hg 2) 2
      simpa [A.2, B.2] using this
    rw [hg0, zero_smul, zero_add] at hg
    have h12 := h ![g 1, g 2] (by simpa [Fin.sum_univ_two] using hg)
    intro i; fin_cases i
    · exact hg0
    · exact h12 0
    · exact h12 1

/-- Key rank-2 uniqueness lemma: if `outer3 u1 v1 - outer3 u2 v2 = c • 1`, then `c = 0`. -/
private lemma outer3_sub_outer3_eq_smul_one_zero {u1 v1 u2 v2 : Vec3 K} {c : K}
    (h : outer3 u1 v1 - outer3 u2 v2 = c • 1) : c = 0 := by
  by_contra hc
  -- Pick nonzero `w ∈ ker(v1) ∩ ker(v2)`!
  let φ : Vec3 K →ₗ[K] (Fin 2 → K) :=
    { toFun := fun w => ![dotProduct v1 w, dotProduct v2 w]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [dotProduct_add]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [dotProduct_smul] }
  have hker : 1 ≤ Module.finrank K (LinearMap.ker φ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [Module.finrank_fin_fun] at hrn
    have hle : Module.finrank K (LinearMap.range φ) ≤ 2 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun K)
    omega
  have hne : LinearMap.ker φ ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hker; omega
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hv1w : dotProduct v1 w = 0 := congrFun hw_ker 0
  have hv2w : dotProduct v2 w = 0 := congrFun hw_ker 1
  have hmul := congrArg (fun M : Mat3 K => M.mulVec w) h
  simp only [Matrix.sub_mulVec, outer3_mul_vec, hv1w, hv2w, zero_smul, sub_self,
    Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
  exact hw_ne ((smul_eq_zero.mp hmul.symm).resolve_left hc)

/-- Uniqueness of rank-1 factorization: `outer3 u1 v1 = outer3 u2 v2` (`u1, v1 ≠ 0`) iff
`∃ t ≠ 0, u2 = t • u1 ∧ v2 = t⁻¹ • v1`. -/
private lemma outer3_eq_outer3_iff {u1 v1 u2 v2 : Vec3 K} (hu1 : u1 ≠ 0) (hv1 : v1 ≠ 0) :
    outer3 u1 v1 = outer3 u2 v2 ↔ ∃ t : K, t ≠ 0 ∧ u2 = t • u1 ∧ v2 = t⁻¹ • v1 := by
  constructor
  · intro h
    obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hu1
    obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hv1
    have hij : u1 i0 * v1 j0 = u2 i0 * v2 j0 := congrFun (congrFun h i0) j0
    have hu2i0 : u2 i0 ≠ 0 := fun h0 => mul_ne_zero hi0 hj0 (by rw [hij, h0, zero_mul])
    let t := u2 i0 / u1 i0
    have ht : t ≠ 0 := div_ne_zero hu2i0 hi0
    refine ⟨t, ht, ?_, ?_⟩
    · ext i
      have h1 : u1 i * v1 j0 = u2 i * v2 j0 := congrFun (congrFun h i) j0
      have hv2j0 : v2 j0 ≠ 0 := fun h0 => mul_ne_zero hi0 hj0 (by rw [hij, h0, mul_zero])
      have hmul : u2 i * (u1 i0 * v2 j0) = (t • u1) i * (u1 i0 * v2 j0) := by
        simp only [Pi.smul_apply, smul_eq_mul, t]
        have hcancel : u2 i0 / u1 i0 * u1 i * (u1 i0 * v2 j0) = u2 i0 * u1 i * v2 j0 := by
          have : u2 i0 / u1 i0 * u1 i * (u1 i0 * v2 j0) = (u2 i0 / u1 i0 * u1 i0) * (u1 i * v2 j0) := by ring
          rw [this, div_mul_cancel₀ _ hi0]; ring
        rw [hcancel]; linear_combination -u1 i0 * h1 + u1 i * hij
      exact mul_right_cancel₀ (mul_ne_zero hi0 hv2j0) hmul
    · ext j
      have h1 : u1 i0 * v1 j = u2 i0 * v2 j := congrFun (congrFun h i0) j
      have hmul : u2 i0 * v2 j = u2 i0 * (t⁻¹ • v1) j := by
        simp only [Pi.smul_apply, smul_eq_mul, t, inv_div]
        have hcancel : u2 i0 * (u1 i0 / u2 i0 * v1 j) = u1 i0 * v1 j := by
          have : u2 i0 * (u1 i0 / u2 i0 * v1 j) = (u2 i0 * (u1 i0 / u2 i0)) * v1 j := by ring
          rw [this, mul_div_cancel₀ _ hu2i0]
        rw [hcancel]; exact h1.symm
      exact mul_left_cancel₀ hu2i0 hmul
  · rintro ⟨t, ht, rfl, rfl⟩
    ext i j; simp [outer3]; field_simp [ht]

/-- `proj0 (outer3 u1 v1) = proj0 (outer3 u2 v2)` implies `outer3 u1 v1 = outer3 u2 v2`! -/
private lemma outer3_eq_of_proj0_eq {u1 v1 u2 v2 : Vec3 K}
    (h : proj0 (outer3 u1 v1) = proj0 (outer3 u2 v2)) : outer3 u1 v1 = outer3 u2 v2 := by
  have hv : (proj0 (outer3 u1 v1)).1 = (proj0 (outer3 u2 v2)).1 := congrArg Subtype.val h
  simp only [proj0] at hv
  have hsub : outer3 u1 v1 - outer3 u2 v2 = (outer3 u1 v1 2 2 - outer3 u2 v2 2 2) • 1 := by
    have : (outer3 u1 v1 - outer3 u1 v1 2 2 • 1) - (outer3 u2 v2 - outer3 u2 v2 2 2 • 1) = 0 :=
      sub_eq_zero.mpr hv
    have h1 : outer3 u1 v1 - outer3 u2 v2 - (outer3 u1 v1 2 2 - outer3 u2 v2 2 2) • (1 : Mat3 K) = 0 := by
      rw [← this]; module
    exact sub_eq_zero.mp h1
  have hc0 := outer3_sub_outer3_eq_smul_one_zero hsub
  rw [hc0, zero_smul] at hsub
  exact sub_eq_zero.mp hsub

/-- Nonzero vectors in `K^3` have cardinality `q^3 - 1`. -/
private lemma card_vec3_ne_zero :
    (Finset.univ.filter fun u : Vec3 K => u ≠ 0).card = Fintype.card K ^ 3 - 1 := by
  have h : (Finset.univ.filter fun u : Vec3 K => u ≠ 0) = Finset.univ.erase (0 : Vec3 K) := by
    ext u; simp [ne_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- For fixed `u ≠ 0` in `K^3`, `{v : Vec3 K | dotProduct v u = 0}` has cardinality `q^2`. -/
private lemma card_dotProduct_zero {u : Vec3 K} (hu : u ≠ 0) :
    (Finset.univ.filter fun v : Vec3 K => dotProduct v u = 0).card = Fintype.card K ^ 2 := by
  let φ : Vec3 K →ₗ[K] K :=
    { toFun := fun v => dotProduct v u
      map_add' := fun x y => add_dotProduct x y u
      map_smul' := fun r x => by simp [smul_dotProduct] }
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
    refine ⟨(c / u j) • Pi.single j 1, ?_⟩
    fin_cases j <;> simp [φ, dotProduct, Fin.sum_univ_three, Pi.single_apply] <;>
      exact div_mul_cancel₀ c (by simpa using hj)
  have hker : Module.finrank K (LinearMap.ker φ) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
    omega
  have hcard : Nat.card (LinearMap.ker φ) = Fintype.card K ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card, hker]
  rw [Nat.card_eq_fintype_card] at hcard
  have heq : (Finset.univ.filter fun v : Vec3 K => dotProduct v u = 0).card =
      Fintype.card (LinearMap.ker φ) := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    exact
      { toFun := fun ⟨v, hv⟩ => ⟨v, by simpa [φ] using hv⟩
        invFun := fun ⟨v, hv⟩ => ⟨v, by simpa [φ] using hv⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq, hcard]

/-- Cardinality of rank-1 matrices in `V0 K`, split into semisimple (`v·u ≠ 0`) and nilpotent (`v·u = 0`). -/
private noncomputable def Rk1V0 (K : Type) [Field K] [Fintype K] : Finset (V0 K) :=
  Finset.univ.filter fun A : V0 K => IsRk1Mod A.1

private noncomputable def Rk1SSV0 (K : Type) [Field K] [Fintype K] : Finset (V0 K) :=
  Finset.univ.filter fun A : V0 K =>
    ∃ u v : Vec3 K, u ≠ 0 ∧ v ≠ 0 ∧ dotProduct v u ≠ 0 ∧ A = proj0 (outer3 u v)

private noncomputable def Rk1NilV0 (K : Type) [Field K] [Fintype K] : Finset (V0 K) :=
  Finset.univ.filter fun A : V0 K =>
    ∃ u v : Vec3 K, u ≠ 0 ∧ v ≠ 0 ∧ dotProduct v u = 0 ∧ A = proj0 (outer3 u v)

private lemma mem_Rk1V0_iff (A : V0 K) :
    A ∈ Rk1V0 K ↔ ∃ u v : Vec3 K, u ≠ 0 ∧ v ≠ 0 ∧ A = proj0 (outer3 u v) := by
  rw [Rk1V0, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, IsRk1Mod]
  constructor
  · rintro ⟨lam, u, v, hu, hv, h⟩
    refine ⟨u, v, hu, hv, ?_⟩
    apply Subtype.ext
    have hlam : -lam = outer3 u v 2 2 := by
      have := congrFun (congrFun h 2) 2
      simpa [A.2] using this
    calc A.1 = outer3 u v + lam • 1 := eq_add_of_sub_eq h
      _ = outer3 u v - outer3 u v 2 2 • 1 := by rw [← hlam, neg_smul, sub_neg_eq_add]
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact ⟨-(outer3 u v 2 2), u, v, hu, hv, by simp [proj0]⟩

private lemma Rk1V0_eq_disjUnion :
    Rk1V0 K = Rk1SSV0 K ∪ Rk1NilV0 K ∧ Disjoint (Rk1SSV0 K) (Rk1NilV0 K) := by
  constructor
  · ext A
    simp only [mem_Rk1V0_iff, Finset.mem_union, Rk1SSV0, Rk1NilV0, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, v, hu, hv, hA⟩
      by_cases hvu : dotProduct v u = 0
      · exact Or.inr ⟨u, v, hu, hv, hvu, hA⟩
      · exact Or.inl ⟨u, v, hu, hv, hvu, hA⟩
    · rintro (⟨u, v, hu, hv, -, hA⟩ | ⟨u, v, hu, hv, -, hA⟩) <;> exact ⟨u, v, hu, hv, hA⟩
  · rw [Finset.disjoint_left]
    intro A hSS hNil
    simp only [Rk1SSV0, Rk1NilV0, Finset.mem_filter, Finset.mem_univ, true_and] at hSS hNil
    obtain ⟨u1, v1, hu1, hv1, hne, h1⟩ := hSS
    obtain ⟨u2, v2, -, -, heq0, h2⟩ := hNil
    have hout := outer3_eq_of_proj0_eq (h1.symm.trans h2)
    obtain ⟨t, ht, rfl, rfl⟩ := (outer3_eq_outer3_iff hu1 hv1).mp hout
    apply hne
    have hdot : dotProduct (t⁻¹ • v1) (t • u1) = dotProduct v1 u1 := by
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
      field_simp
    rwa [hdot] at heq0

private lemma card_Rk1V0_rat :
    ((Rk1V0 K).card : ℚ) = ((Fintype.card K : ℚ) - 1) * ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) ^ 2 := by
  let S : Finset (Vec3 K × Vec3 K) :=
    (Finset.univ.filter fun u : Vec3 K => u ≠ 0) ×ˢ (Finset.univ.filter fun v : Vec3 K => v ≠ 0)
  have hS : S.card = (Fintype.card K ^ 3 - 1) ^ 2 := by
    rw [Finset.card_product, card_vec3_ne_zero, sq]
  have hfib := card_eq_card_mul_of_fiber S (Rk1V0 K) (fun p => proj0 (outer3 p.1 p.2))
    (Fintype.card K - 1)
    (fun p hp => by
      simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact (mem_Rk1V0_iff _).mpr ⟨p.1, p.2, hp.1, hp.2, rfl⟩)
    (fun A hA => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (mem_Rk1V0_iff A).mp hA
      have heq : (S.filter fun p => proj0 (outer3 p.1 p.2) = proj0 (outer3 u v)).card =
          (Finset.univ.filter fun t : K => t ≠ 0).card := by
        apply Finset.card_bij (fun p _ =>
          let i0 := Classical.choose (Function.ne_iff.mp hu)
          p.1 i0 / u i0)
        · intro p hp
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
          have hout := outer3_eq_of_proj0_eq hp.2
          obtain ⟨t, ht, hp1, -⟩ := (outer3_eq_outer3_iff hu hv).mp hout.symm
          have hi0 : u (Classical.choose (Function.ne_iff.mp hu)) ≠ 0 :=
            Classical.choose_spec (Function.ne_iff.mp hu)
          rw [hp1]; simp [mul_div_cancel_right₀ _ hi0, ht]
        · intro p1 hp1 p2 hp2 heq
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp1 hp2
          obtain ⟨t1, ht1, h1u, h1v⟩ := (outer3_eq_outer3_iff hu hv).mp (outer3_eq_of_proj0_eq hp1.2).symm
          obtain ⟨t2, ht2, h2u, h2v⟩ := (outer3_eq_outer3_iff hu hv).mp (outer3_eq_of_proj0_eq hp2.2).symm
          have hi0 : u (Classical.choose (Function.ne_iff.mp hu)) ≠ 0 :=
            Classical.choose_spec (Function.ne_iff.mp hu)
          have ht : t1 = t2 := by
            have := heq
            rw [h1u, h2u] at this
            simpa [mul_div_cancel_right₀ _ hi0] using this
          exact Prod.ext (by rw [h1u, h2u, ht]) (by rw [h1v, h2v, ht])
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          refine ⟨(t • u, t⁻¹ • v), ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            refine ⟨⟨smul_ne_zero ht hu, smul_ne_zero (inv_ne_zero ht) hv⟩, ?_⟩
            congr 1; exact ((outer3_eq_outer3_iff hu hv).mpr ⟨t, ht, rfl, rfl⟩).symm
          · have hi0 : u (Classical.choose (Function.ne_iff.mp hu)) ≠ 0 :=
              Classical.choose_spec (Function.ne_iff.mp hu)
            simp [mul_div_cancel_right₀ _ hi0]
      rw [heq]
      have hnz : (Finset.univ.filter fun t : K => t ≠ 0) = Finset.univ.erase (0 : K) := by
        ext t; simp [ne_comm]
      rw [hnz, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ])
  rw [hS] at hfib
  have h1 : 1 ≤ Fintype.card K := by have := two_le_card_field (K := K); omega
  have h3 : 1 ≤ Fintype.card K ^ 3 := Nat.one_le_pow 3 _ h1
  have hrat : (((Fintype.card K : ℚ) ^ 3 - 1) ^ 2) =
      ((Rk1V0 K).card : ℚ) * ((Fintype.card K : ℚ) - 1) := by
    have := congrArg (fun n : ℕ => (n : ℚ)) hfib
    push_cast [Nat.cast_sub h1, Nat.cast_sub h3] at this
    exact this
  apply mul_right_cancel₀ (card_sub_one_ne_zero (K := K))
  linear_combination -hrat

private lemma card_Rk1NilV0_rat :
    ((Rk1NilV0 K).card : ℚ) =
      ((Fintype.card K : ℚ) - 1) * ((Fintype.card K : ℚ) + 1) *
        ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) := by
  let S : Finset (Vec3 K × Vec3 K) :=
    Finset.univ.filter fun p : Vec3 K × Vec3 K => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ dotProduct p.2 p.1 = 0
  have hS : S.card = (Fintype.card K ^ 3 - 1) * (Fintype.card K ^ 2 - 1) := by
    have hfib1 := card_eq_card_mul_of_fiber S (Finset.univ.filter fun u : Vec3 K => u ≠ 0)
      Prod.fst (Fintype.card K ^ 2 - 1)
      (fun p hp => by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.1)
      (fun u hu => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have heq : (S.filter fun p => p.1 = u).card =
            ((Finset.univ.filter fun v : Vec3 K => dotProduct v u = 0).erase 0).card := by
          apply Finset.card_bij (fun p _ => p.2)
          · intro p hp
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hp ⊢
            exact ⟨hp.1.2.1, hp.2 ▸ hp.1.2.2⟩
          · intro p1 hp1 p2 hp2 h2
            simp only [Finset.mem_filter] at hp1 hp2
            exact Prod.ext (hp1.2.trans hp2.2.symm) h2
          · intro v hv
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact ⟨(u, v), by simp [S, hu, hv.1, hv.2], rfl⟩
        rw [heq, Finset.card_erase_of_mem (by simp [zero_dotProduct]), card_dotProduct_zero hu])
    rw [hfib1, card_vec3_ne_zero]
  have hfib := card_eq_card_mul_of_fiber S (Rk1NilV0 K) (fun p => proj0 (outer3 p.1 p.2))
    (Fintype.card K - 1)
    (fun p hp => by
      simp only [S, Rk1NilV0, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨p.1, p.2, hp.1, hp.2.1, hp.2.2, rfl⟩)
    (fun A hA => by
      simp only [Rk1NilV0, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      obtain ⟨u, v, hu, hv, hvu, rfl⟩ := hA
      have heq : (S.filter fun p => proj0 (outer3 p.1 p.2) = proj0 (outer3 u v)).card =
          (Finset.univ.filter fun t : K => t ≠ 0).card := by
        apply Finset.card_bij (fun p _ => p.1 (Classical.choose (Function.ne_iff.mp hu)) /
            u (Classical.choose (Function.ne_iff.mp hu)))
        · intro p hp
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          obtain ⟨t, ht, hp1, -⟩ := (outer3_eq_outer3_iff hu hv).mp (outer3_eq_of_proj0_eq hp.2).symm
          have hi0 := Classical.choose_spec (Function.ne_iff.mp hu)
          rw [hp1]; simp [mul_div_cancel_right₀ _ hi0, ht]
        · intro p1 hp1 p2 hp2 heq
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          obtain ⟨t1, ht1, h1u, h1v⟩ := (outer3_eq_outer3_iff hu hv).mp (outer3_eq_of_proj0_eq hp1.2).symm
          obtain ⟨t2, ht2, h2u, h2v⟩ := (outer3_eq_outer3_iff hu hv).mp (outer3_eq_of_proj0_eq hp2.2).symm
          have hi0 := Classical.choose_spec (Function.ne_iff.mp hu)
          have ht : t1 = t2 := by rw [h1u, h2u] at heq; simpa [mul_div_cancel_right₀ _ hi0] using heq
          exact Prod.ext (by rw [h1u, h2u, ht]) (by rw [h1v, h2v, ht])
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          have hi0 := Classical.choose_spec (Function.ne_iff.mp hu)
          refine ⟨(t • u, t⁻¹ • v), ?_, by simp [mul_div_cancel_right₀ _ hi0]⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨smul_ne_zero ht hu, smul_ne_zero (inv_ne_zero ht) hv, ?_⟩, ?_⟩
          · simp [smul_dotProduct, dotProduct_smul, ← mul_assoc, inv_mul_cancel₀ ht, hvu]
          · congr 1; exact ((outer3_eq_outer3_iff hu hv).mpr ⟨t, ht, rfl, rfl⟩).symm
      rw [heq]
      have hnz : (Finset.univ.filter fun t : K => t ≠ 0) = Finset.univ.erase (0 : K) := by
        ext t; simp [ne_comm]
      rw [hnz, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ])
  rw [hS] at hfib
  have h1 : 1 ≤ Fintype.card K := by have := two_le_card_field (K := K); omega
  have h2 : 1 ≤ Fintype.card K ^ 2 := Nat.one_le_pow 2 _ h1
  have h3 : 1 ≤ Fintype.card K ^ 3 := Nat.one_le_pow 3 _ h1
  have hrat : ((Fintype.card K : ℚ) ^ 3 - 1) * ((Fintype.card K : ℚ) ^ 2 - 1) =
      ((Rk1NilV0 K).card : ℚ) * ((Fintype.card K : ℚ) - 1) := by
    have := congrArg (fun n : ℕ => (n : ℚ)) hfib
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3] at this
    exact this
  apply mul_right_cancel₀ (card_sub_one_ne_zero (K := K))
  linear_combination -hrat

private lemma card_Rk1SSV0_rat :
    ((Rk1SSV0 K).card : ℚ) =
      ((Fintype.card K : ℚ) - 1) * (Fintype.card K : ℚ) ^ 2 *
        ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) := by
  obtain ⟨hu, hd⟩ := Rk1V0_eq_disjUnion (K := K)
  have hsum : (Rk1V0 K).card = (Rk1SSV0 K).card + (Rk1NilV0 K).card := by
    rw [hu, Finset.card_union_of_disjoint hd]
  have hsumQ : ((Rk1V0 K).card : ℚ) = ((Rk1SSV0 K).card : ℚ) + ((Rk1NilV0 K).card : ℚ) := by
    exact_mod_cast hsum
  linear_combination -hsumQ + card_Rk1V0_rat (K := K) - card_Rk1NilV0_rat (K := K)

private lemma isRk1Mod_smul {M : Mat3 K} {t : K} (ht : t ≠ 0) (h : IsRk1Mod M) :
    IsRk1Mod (t • M) := by
  obtain ⟨lam, u, v, hu, hv, hM⟩ := h
  refine ⟨t * lam, t • u, v, smul_ne_zero ht hu, hv, ?_⟩
  have : t • M - (t * lam) • (1 : Mat3 K) = t • (M - lam • 1) := by module
  rw [this, hM]; ext i j; simp [outer3, mul_assoc]

private lemma one_le_zDim (A B : Mat3 K) : 1 ≤ zDim A B := by
  have h1 : (1 : Mat3 K) ∈ Z2 A B :=
    ⟨by change A * 1 = 1 * A; simp, by change B * 1 = 1 * B; simp⟩
  have hsub : Submodule.span K ({(1 : Mat3 K)} : Set (Mat3 K)) ≤ Z2 A B := by
    rw [Submodule.span_le, Set.singleton_subset_iff]; exact h1
  have := Submodule.finrank_mono hsub
  rwa [finrank_span_singleton one_ne_zero] at this

/-- Master 7-way classification on `V0 K × V0 K` (every stratum's exact value of `dDim`). -/
private lemma classify_V0 (A B : V0 K) :
    (A.1 = 0 ∧ B.1 = 0 ∧ dDim A.1 B.1 = 18) ∨
    (¬ LinearIndependent K (![A.1, B.1] : Fin 2 → Mat3 K) ∧ (A.1 ≠ 0 ∨ B.1 ≠ 0) ∧
      IsRk1Mod (if A.1 ≠ 0 then A.1 else B.1) ∧ dDim A.1 B.1 = 10) ∨
    (¬ LinearIndependent K (![A.1, B.1] : Fin 2 → Mat3 K) ∧ (A.1 ≠ 0 ∨ B.1 ≠ 0) ∧
      ¬ IsRk1Mod (if A.1 ≠ 0 then A.1 else B.1) ∧ dDim A.1 B.1 = 6) ∨
    (LinearIndependent K (![A.1, B.1] : Fin 2 → Mat3 K) ∧ IsStar A.1 B.1 ∧ dDim A.1 B.1 = 8) ∨
    (LinearIndependent K (![A.1, B.1] : Fin 2 → Mat3 K) ∧ ¬ IsStar A.1 B.1 ∧
      A.1 * B.1 = B.1 * A.1 ∧ dDim A.1 B.1 = 6) ∨
    (LinearIndependent K (![A.1, B.1] : Fin 2 → Mat3 K) ∧ ¬ IsStar A.1 B.1 ∧
      A.1 * B.1 ≠ B.1 * A.1 ∧ 2 ≤ zDim A.1 B.1 ∧ zDim A.1 B.1 = 2 ∧ dDim A.1 B.1 = 5) ∨
    (LinearIndependent K (![A.1, B.1] : Fin 2 → Mat3 K) ∧ zDim A.1 B.1 = 1 ∧
      (∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ IsRk1Mod (a • A.1 + b • B.1)) ∧ dDim A.1 B.1 = 4) ∨
    (LinearIndependent K (![A.1, B.1] : Fin 2 → Mat3 K) ∧ zDim A.1 B.1 = 1 ∧
      (∀ a b : K, (a ≠ 0 ∨ b ≠ 0) → ¬ IsRk1Mod (a • A.1 + b • B.1)) ∧ dDim A.1 B.1 = 3) := by
  by_cases h00 : A.1 = 0 ∧ B.1 = 0
  · exact Or.inl ⟨h00.1, h00.2, by rw [h00.1, h00.2]; exact dDim_zero_zero⟩
  by_cases hli2 : LinearIndependent K (![A.1, B.1] : Fin 2 → Mat3 K)
  · have hind := (linIndep3_iff_linIndep2_V0 A B).mpr hli2
    by_cases hstar : IsStar A.1 B.1
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hli2, hstar, dDim_of_isStar hstar⟩)))
    by_cases hcomm : A.1 * B.1 = B.1 * A.1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hli2, hstar, hcomm, dDim_of_comm_not_star hind hcomm hstar⟩))))
    have hz1_le := one_le_zDim A.1 B.1
    by_cases hz2 : 2 ≤ zDim A.1 B.1
    · obtain ⟨hzeq, hd5⟩ := zDim_and_dDim_of_zDim_ge_two_noncomm hind hcomm hstar hz2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hli2, hstar, hcomm, hz2, hzeq, hd5⟩)))))
    · have hz1 : zDim A.1 B.1 = 1 := by omega
      by_cases hrk : ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ IsRk1Mod (a • A.1 + b • B.1)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hli2, hz1, hrk, dDim_of_zDim_one_has_rk1 hind hz1 hrk⟩))))))
      · push Not at hrk
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hli2, hz1, hrk, dDim_of_zDim_one_no_rk1 hind hz1 hrk⟩))))))
  · have hne : A.1 ≠ 0 ∨ B.1 ≠ 0 := by
      by_cases hA : A.1 = 0
      · right; intro hB; exact h00 ⟨hA, hB⟩
      · left; exact hA
    have hdep : ¬ LinearIndependent K (![1, A.1, B.1] : Fin 3 → Mat3 K) :=
      fun h => hli2 ((linIndep3_iff_linIndep2_V0 A B).mp h)
    rcases dDim_of_dep_nonzero A.2 B.2 hne hdep with ⟨hrk, h10⟩ | ⟨hnrk, h6⟩
    · exact Or.inr (Or.inl ⟨hli2, hne, hrk, h10⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hli2, hne, hnrk, h6⟩))

private lemma stratum18_V0_iff (A B : V0 K) :
    dDim A.1 B.1 = 18 ↔ A.1 = 0 ∧ B.1 = 0 := by
  constructor
  · intro h18
    rcases classify_V0 A B with ⟨hA, hB, -⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, h⟩ |
      ⟨-, -, -, h⟩ | ⟨-, -, -, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
    · exact ⟨hA, hB⟩
    all_goals omega
  · rintro ⟨hA, hB⟩; rw [hA, hB]; exact dDim_zero_zero

private lemma card_stratum18_V0 :
    (Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 18).card = 1 := by
  have h : (Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 18) =
      {(⟨0, rfl⟩, ⟨0, rfl⟩)} := by
    ext ⟨A, B⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      stratum18_V0_iff, Prod.mk.injEq, Subtype.ext_iff]
  rw [h, Finset.card_singleton]

private lemma stratum10_V0_iff (A B : V0 K) :
    dDim A.1 B.1 = 10 ↔
      ¬ LinearIndependent K (![A.1, B.1] : Fin 2 → Mat3 K) ∧
      (A.1 ≠ 0 ∨ B.1 ≠ 0) ∧ IsRk1Mod (if A.1 ≠ 0 then A.1 else B.1) := by
  constructor
  · intro h10
    rcases classify_V0 A B with ⟨-, -, h⟩ | ⟨h1, h2, h3, -⟩ | ⟨-, -, -, h⟩ | ⟨-, -, h⟩ |
      ⟨-, -, -, h⟩ | ⟨-, -, -, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
    · omega
    · exact ⟨h1, h2, h3⟩
    all_goals omega
  · rintro ⟨hdep, hne, hrk⟩
    have hdep3 : ¬ LinearIndependent K (![1, A.1, B.1] : Fin 3 → Mat3 K) :=
      fun h => hdep ((linIndep3_iff_linIndep2_V0 A B).mp h)
    rcases dDim_of_dep_nonzero A.2 B.2 hne hdep3 with ⟨-, h10⟩ | ⟨hnrk, -⟩
    · exact h10
    · exact absurd hrk hnrk

private lemma card_stratum10_V0_rat :
    (((Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 10).card : ℕ) : ℚ) =
      ((Fintype.card K : ℚ) ^ 2 - 1) *
        ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) ^ 2 := by
  let S10 := Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 10
  let R : V0 K → (V0 K × V0 K) → Prop := fun X P =>
    ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ P.1.1 = a • X.1 ∧ P.2.1 = b • X.1
  have hX_ne : ∀ X ∈ Rk1V0 K, X.1 ≠ 0 := by
    intro X hX h0
    obtain ⟨u, v, hu, hv, hXeq⟩ := (mem_Rk1V0_iff X).mp hX
    have : outer3 u v = (outer3 u v 2 2) • 1 := by
      have := congrArg Subtype.val hXeq
      simp only [h0, proj0] at this; exact sub_eq_zero.mp this.symm
    exact outer3_ne_smul_one hu hv _ this
  have hdc := double_count_const (Rk1V0 K) S10 R (Fintype.card K ^ 2 - 1) (Fintype.card K - 1)
    (fun X hX => by
      have hXne := hX_ne X hX
      have hXrk : IsRk1Mod X.1 := by simpa [Rk1V0] using hX
      symm
      have hcard_dom : ((Finset.univ : Finset (K × K)).erase (0, 0)).card = Fintype.card K ^ 2 - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod, sq]
      rw [← hcard_dom]
      apply Finset.card_bij (fun p _ => (⟨p.1 • X.1, by simp [X.2]⟩, ⟨p.2 • X.1, by simp [X.2]⟩))
      · rintro ⟨a, b⟩ hp
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Prod.mk.injEq, not_and_or] at hp
        simp only [S10, R, Finset.mem_filter, Finset.mem_univ, true_and, stratum10_V0_iff]
        refine ⟨⟨?_, ?_, ?_⟩, a, b, hp, rfl, rfl⟩
        · intro hli
          have h01 := Fintype.linearIndependent_iff.mp hli ![b, -a] (by
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; module)
          rcases hp with h1 | h2
          · exact h1 (neg_eq_zero.mp (h01 1))
          · exact h2 (h01 0)
        · rcases hp with h1 | h2
          · exact Or.inl (smul_ne_zero h1 hXne)
          · exact Or.inr (smul_ne_zero h2 hXne)
        · by_cases h1 : a = 0
          · have h2 : b ≠ 0 := hp.resolve_left (not_not.mpr h1)
            simp [h1, isRk1Mod_smul h2 hXrk]
          · simp [smul_ne_zero h1 hXne, isRk1Mod_smul h1 hXrk]
      · intro p1 _ p2 _ heq
        have h1 : p1.1 • X.1 = p2.1 • X.1 := congrArg (fun q : V0 K × V0 K => q.1.1) heq
        have h2 : p1.2 • X.1 = p2.2 • X.1 := congrArg (fun q : V0 K × V0 K => q.2.1) heq
        have hp1 : p1.1 = p2.1 := sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h1, sub_self])).resolve_right hXne)
        have hp2 : p1.2 = p2.2 := sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h2, sub_self])).resolve_right hXne)
        exact Prod.ext hp1 hp2
      · rintro ⟨A, B⟩ hP
        simp only [S10, R, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        obtain ⟨a, b, hab, hA, hB⟩ := hP.2
        refine ⟨(a, b), by simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Prod.mk.injEq, not_and_or]; exact hab,
          Prod.ext (Subtype.ext hA.symm) (Subtype.ext hB.symm)⟩)
    (fun P hP => by
      simp only [S10, Finset.mem_filter, Finset.mem_univ, true_and, stratum10_V0_iff] at hP
      obtain ⟨hdep, hne, hrkM⟩ := hP
      let M : Mat3 K := if P.1.1 ≠ 0 then P.1.1 else P.2.1
      have hM_ne : M ≠ 0 := by
        by_cases h1 : P.1.1 ≠ 0
        · simpa [M, h1] using h1
        · push Not at h1
          have h2 : P.2.1 ≠ 0 := hne.resolve_left (not_not.mpr h1)
          simpa [M, h1] using h2
      have hM22 : M 2 2 = 0 := by
        dsimp only [M]
        by_cases h1 : P.1.1 ≠ 0
        · rw [if_pos h1]; exact P.1.2
        · rw [if_neg h1]; exact P.2.2
      have hP_on_M : ∃ a0 b0 : K, (a0 ≠ 0 ∨ b0 ≠ 0) ∧ P.1.1 = a0 • M ∧ P.2.1 = b0 • M := by
        rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
        obtain ⟨g, hg, i, hi⟩ := hdep
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
        by_cases h1 : P.1.1 ≠ 0
        · have hg1 : g 1 ≠ 0 := by
            intro hg10; rw [hg10, zero_smul, add_zero] at hg
            have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right h1
            fin_cases i <;> exact hi (by assumption)
          refine ⟨1, -(g 0 / g 1), Or.inl one_ne_zero, by simp [M, h1], ?_⟩
          have : g 1 • P.2.1 = (-g 0) • P.1.1 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
          calc P.2.1 = (g 1)⁻¹ • (g 1 • P.2.1) := (inv_smul_smul₀ hg1 _).symm
            _ = (g 1)⁻¹ • ((-g 0) • P.1.1) := by rw [this]
            _ = (-(g 0 / g 1)) • M := by simp only [M, if_pos h1, smul_smul]; congr 1; ring
        · push Not at h1
          exact ⟨0, 1, Or.inr one_ne_zero, by simp [h1], by simp [M, h1]⟩
      symm
      have hcard_dom : ((Finset.univ : Finset K).erase 0).card = Fintype.card K - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      rw [← hcard_dom]
      apply Finset.card_bij (fun t _ => (⟨t • M, by simp [hM22]⟩ : V0 K))
      · intro t ht
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
        obtain ⟨a0, b0, hab0, hP1, hP2⟩ := hP_on_M
        simp only [Rk1V0, R, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨isRk1Mod_smul ht hrkM, a0 / t, b0 / t, ?_, ?_, ?_⟩
        · rcases hab0 with ha | hb
          · exact Or.inl (div_ne_zero ha ht)
          · exact Or.inr (div_ne_zero hb ht)
        · rw [hP1, smul_smul, div_mul_cancel₀ _ ht]
        · rw [hP2, smul_smul, div_mul_cancel₀ _ ht]
      · intro t1 _ t2 _ heq
        have h : t1 • M = t2 • M := congrArg Subtype.val heq
        exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right hM_ne)
      · intro X hX
        simp only [Rk1V0, R, Finset.mem_filter, Finset.mem_univ, true_and] at hX
        obtain ⟨a, b, hab, hP1, hP2⟩ := hX.2
        by_cases h1 : P.1.1 ≠ 0
        · have ha : a ≠ 0 := fun ha0 => h1 (by simp [hP1, ha0])
          refine ⟨a⁻¹, by simp [inv_ne_zero ha], Subtype.ext ?_⟩
          simp only [M, if_pos h1, hP1, inv_smul_smul₀ ha]
        · push Not at h1
          have h2 : P.2.1 ≠ 0 := hne.resolve_left (not_not.mpr h1)
          have hb : b ≠ 0 := fun hb0 => h2 (by simp [hP2, hb0])
          refine ⟨b⁻¹, by simp [inv_ne_zero hb], Subtype.ext ?_⟩
          simp only [M, if_neg (not_not.mpr h1), hP2, inv_smul_smul₀ hb])
  have h1 : 1 ≤ Fintype.card K := by have := two_le_card_field (K := K); omega
  have h2 : 1 ≤ Fintype.card K ^ 2 := Nat.one_le_pow 2 _ h1
  have hrat : ((Rk1V0 K).card : ℚ) * ((Fintype.card K : ℚ) ^ 2 - 1) =
      (S10.card : ℚ) * ((Fintype.card K : ℚ) - 1) := by
    have := congrArg (fun n : ℕ => (n : ℚ)) hdc
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2] at this
    exact this
  apply mul_right_cancel₀ (card_sub_one_ne_zero (K := K))
  linear_combination -hrat + ((Fintype.card K : ℚ) ^ 2 - 1) * card_Rk1V0_rat (K := K)

/-- Helper: ordered pairs of linearly independent vectors in `K^3` have cardinality `(q^3 - 1)(q^3 - q)`. -/
private lemma card_linIndep2_vec3 :
    (Finset.univ.filter fun p : Vec3 K × Vec3 K =>
      LinearIndependent K (![p.1, p.2] : Fin 2 → Vec3 K)).card =
      (Fintype.card K ^ 3 - 1) * (Fintype.card K ^ 3 - Fintype.card K) := by
  let S := Finset.univ.filter fun p : Vec3 K × Vec3 K =>
    LinearIndependent K (![p.1, p.2] : Fin 2 → Vec3 K)
  have hfib := card_eq_card_mul_of_fiber S (Finset.univ.filter fun v : Vec3 K => v ≠ 0)
    Prod.fst (Fintype.card K ^ 3 - Fintype.card K)
    (fun p hp => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      intro h0
      have h01 := Fintype.linearIndependent_iff.mp hp ![1, 0] (by simp [Fin.sum_univ_two, h0])
      exact one_ne_zero (h01 0))
    (fun v1 hv1 => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1
      let L : Finset (Vec3 K) := Finset.univ.image (fun c : K => c • v1)
      have hL : L.card = Fintype.card K := by
        rw [Finset.card_image_of_injective _ (fun c1 c2 h =>
          sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right hv1)),
          Finset.card_univ]
      have heq : (S.filter fun p => p.1 = v1).card = (Finset.univ \ L).card := by
        apply Finset.card_bij (fun p _ => p.2)
        · intro p hp
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, L,
            Finset.mem_image] at hp ⊢
          rintro ⟨c, hc⟩
          have h01 := Fintype.linearIndependent_iff.mp hp.1 ![c, -1] (by
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hp.2, hc]; module)
          exact one_ne_zero (neg_eq_zero.mp (h01 1))
        · intro p1 hp1 p2 hp2 h2
          simp only [Finset.mem_filter] at hp1 hp2
          exact Prod.ext (hp1.2.trans hp2.2.symm) h2
        · intro v2 hv2
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, L, Finset.mem_image, not_exists] at hv2
          refine ⟨(v1, v2), ?_, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, trivial⟩
          rw [Fintype.linearIndependent_iff]; intro g hg
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
          have hg1 : g 1 = 0 := by
            by_contra h1
            apply hv2 (-(g 0 / g 1))
            have : g 1 • v2 = (-g 0) • v1 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
            symm
            calc v2 = (g 1)⁻¹ • (g 1 • v2) := (inv_smul_smul₀ h1 _).symm
              _ = (g 1)⁻¹ • ((-g 0) • v1) := by rw [this]
              _ = _ := by rw [smul_smul]; congr 1; ring
          have hg0 : g 0 = 0 := by
            simp only [hg1, zero_smul, add_zero] at hg
            exact (smul_eq_zero.mp hg).resolve_right hv1
          intro i; fin_cases i <;> assumption
      rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ L), Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, hL])
  rw [hfib, card_vec3_ne_zero]

/-- Stratum `k = 8` (stars): disjoint union of col-stars and row-stars, exact count in `ℚ`. -/
private lemma colStar_disjoint_rowStar (A B : V0 K) :
    ¬ (IsColStar A.1 B.1 ∧ IsRowStar A.1 B.1) := by
  rintro ⟨⟨u, v1, v2, hu, hliv, ⟨l1, h1⟩, ⟨l2, h2⟩⟩, ⟨w, u1, u2, hw, -, ⟨m1, k1⟩, ⟨m2, k2⟩⟩⟩
  have hT1 : A.1 - m1 • 1 = outer3 u1 w := by
    have := congrArg Matrix.transpose k1
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_transpose] at this
    rw [this]; ext i j; simp [outer3, mul_comm]
  have hT2 : B.1 - m2 • 1 = outer3 u2 w := by
    have := congrArg Matrix.transpose k2
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_transpose] at this
    rw [this]; ext i j; simp [outer3, mul_comm]
  have heq1 : outer3 u v1 = outer3 u1 w := by
    have hsub : outer3 u v1 - outer3 u1 w = (m1 - l1) • 1 := by
      rw [← h1, ← hT1]; module
    have hc := outer3_sub_outer3_eq_smul_one_zero hsub
    rw [hc, zero_smul] at hsub; exact sub_eq_zero.mp hsub
  have heq2 : outer3 u v2 = outer3 u2 w := by
    have hsub : outer3 u v2 - outer3 u2 w = (m2 - l2) • 1 := by
      rw [← h2, ← hT2]; module
    have hc := outer3_sub_outer3_eq_smul_one_zero hsub
    rw [hc, zero_smul] at hsub; exact sub_eq_zero.mp hsub
  have hv1_ne : v1 ≠ 0 := fun h0 => by
    have := Fintype.linearIndependent_iff.mp hliv ![1, 0] (by simp [Fin.sum_univ_two, h0])
    exact one_ne_zero (this 0)
  have hv2_ne : v2 ≠ 0 := fun h0 => by
    have := Fintype.linearIndependent_iff.mp hliv ![0, 1] (by simp [Fin.sum_univ_two, h0])
    exact one_ne_zero (this 1)
  obtain ⟨t1, ht1, -, hw1⟩ := (outer3_eq_outer3_iff hu hv1_ne).mp heq1
  obtain ⟨t2, ht2, -, hw2⟩ := (outer3_eq_outer3_iff hu hv2_ne).mp heq2
  have h01 := Fintype.linearIndependent_iff.mp hliv ![t1⁻¹, -(t2⁻¹)] (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, ← hw1, ← hw2,
      add_neg_cancel])
  exact inv_ne_zero ht1 (h01 0)

private lemma isColStar_implies_linIndep2 (A B : V0 K) (h : IsColStar A.1 B.1) :
    LinearIndependent K (![A.1, B.1] : Fin 2 → Mat3 K) := by
  obtain ⟨u, v1, v2, hu, hli, ⟨l1, h1⟩, ⟨l2, h2⟩⟩ := h
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hA : A.1 = outer3 u v1 + l1 • 1 := eq_add_of_sub_eq h1
  have hB : B.1 = outer3 u v2 + l2 • 1 := eq_add_of_sub_eq h2
  have hsub : outer3 u (g 0 • v1 + g 1 • v2) = (-(g 0 * l1 + g 1 * l2)) • 1 := by
    have hlin : outer3 u (g 0 • v1 + g 1 • v2) = g 0 • outer3 u v1 + g 1 • outer3 u v2 := by
      ext i j; simp [outer3]; ring
    rw [hlin, ← h1, ← h2]
    have : g 0 • (A.1 - l1 • 1) + g 1 • (B.1 - l2 • 1) + (g 0 * l1 + g 1 * l2) • (1 : Mat3 K) = 0 := by
      rw [← hg]; module
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left this
  have hgv : g 0 • v1 + g 1 • v2 = 0 := by
    by_contra hnz
    exact outer3_ne_smul_one hu hnz _ hsub
  exact Fintype.linearIndependent_iff.mp hli g (by simpa [Fin.sum_univ_two] using hgv)

private lemma isStar_implies_linIndep2 (A B : V0 K) (h : IsStar A.1 B.1) :
    LinearIndependent K (![A.1, B.1] : Fin 2 → Mat3 K) := by
  rcases h with hc | hr
  · exact isColStar_implies_linIndep2 A B hc
  · have hT := isColStar_implies_linIndep2 ⟨A.1ᵀ, by simp [A.2]⟩ ⟨B.1ᵀ, by simp [B.2]⟩ hr
    rw [Fintype.linearIndependent_iff] at hT ⊢
    intro g hg
    apply hT g
    have := congrArg Matrix.transpose hg
    simpa [Fin.sum_univ_two, Matrix.transpose_add, Matrix.transpose_smul] using this

private lemma stratum8_V0_iff (A B : V0 K) :
    dDim A.1 B.1 = 8 ↔ IsStar A.1 B.1 := by
  constructor
  · intro h8
    rcases classify_V0 A B with ⟨-, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, hst, -⟩ |
      ⟨-, -, -, h⟩ | ⟨-, -, -, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
    · omega
    · omega
    · omega
    · exact hst
    all_goals omega
  · exact dDim_of_isStar

private lemma card_colStar_V0_rat :
    (((Finset.univ.filter fun X : V0 K × V0 K => IsColStar X.1.1 X.2.1).card : ℕ) : ℚ) =
      ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) *
      ((Fintype.card K : ℚ) ^ 3 - 1) * ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ)) := by
  let T := Finset.univ.filter fun X : V0 K × V0 K => IsColStar X.1.1 X.2.1
  let S : Finset (Vec3 K × (Vec3 K × Vec3 K)) :=
    (Finset.univ.filter fun u : Vec3 K => u ≠ 0) ×ˢ
    (Finset.univ.filter fun p : Vec3 K × Vec3 K => LinearIndependent K (![p.1, p.2] : Fin 2 → Vec3 K))
  have hS : S.card = (Fintype.card K ^ 3 - 1) *
      ((Fintype.card K ^ 3 - 1) * (Fintype.card K ^ 3 - Fintype.card K)) := by
    rw [Finset.card_product, card_vec3_ne_zero, card_linIndep2_vec3]
  have hfib := card_eq_card_mul_of_fiber S T
    (fun q => (proj0 (outer3 q.1 q.2.1), proj0 (outer3 q.1 q.2.2))) (Fintype.card K - 1)
    (fun q hq => by
      simp only [S, T, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact ⟨q.1, q.2.1, q.2.2, hq.1, hq.2,
        ⟨-(outer3 q.1 q.2.1 2 2), by simp [proj0]⟩,
        ⟨-(outer3 q.1 q.2.2 2 2), by simp [proj0]⟩⟩)
    (fun X hX => by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hX
      obtain ⟨u, v1, v2, hu, hli, ⟨l1, h1⟩, ⟨l2, h2⟩⟩ := hX
      have hX1 : X.1 = proj0 (outer3 u v1) := by
        apply Subtype.ext
        have hl1 : -l1 = outer3 u v1 2 2 := by
          have := congrFun (congrFun h1 2) 2; simpa [X.1.2] using this
        calc X.1.1 = outer3 u v1 + l1 • 1 := eq_add_of_sub_eq h1
          _ = outer3 u v1 - outer3 u v1 2 2 • 1 := by rw [← hl1, neg_smul, sub_neg_eq_add]
      have hX2 : X.2 = proj0 (outer3 u v2) := by
        apply Subtype.ext
        have hl2 : -l2 = outer3 u v2 2 2 := by
          have := congrFun (congrFun h2 2) 2; simpa [X.2.2] using this
        calc X.2.1 = outer3 u v2 + l2 • 1 := eq_add_of_sub_eq h2
          _ = outer3 u v2 - outer3 u v2 2 2 • 1 := by rw [← hl2, neg_smul, sub_neg_eq_add]
      have hv1_ne : v1 ≠ 0 := fun h0 => one_ne_zero
        ((Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [Fin.sum_univ_two, h0])) 0)
      have hv2_ne : v2 ≠ 0 := fun h0 => one_ne_zero
        ((Fintype.linearIndependent_iff.mp hli ![0, 1] (by simp [Fin.sum_univ_two, h0])) 1)
      symm
      have hdom : ((Finset.univ : Finset K).erase 0).card = Fintype.card K - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      rw [← hdom]
      apply Finset.card_bij (fun t _ => (t • u, (t⁻¹ • v1, t⁻¹ • v2)))
      · intro t ht
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        refine ⟨⟨smul_ne_zero ht hu, ?_⟩, Prod.ext ?_ ?_⟩
        · rw [Fintype.linearIndependent_iff] at hli ⊢
          intro g hg
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
          have h01 := hli ![g 0 * t⁻¹, g 1 * t⁻¹] (by
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [← hg]; module)
          intro i; fin_cases i
          · exact (mul_eq_zero.mp (h01 0)).resolve_right (inv_ne_zero ht)
          · exact (mul_eq_zero.mp (h01 1)).resolve_right (inv_ne_zero ht)
        · change proj0 (outer3 (t • u) (t⁻¹ • v1)) = X.1
          rw [hX1]; congr 1; exact ((outer3_eq_outer3_iff hu hv1_ne).mpr ⟨t, ht, rfl, rfl⟩).symm
        · change proj0 (outer3 (t • u) (t⁻¹ • v2)) = X.2
          rw [hX2]; congr 1; exact ((outer3_eq_outer3_iff hu hv2_ne).mpr ⟨t, ht, rfl, rfl⟩).symm
      · intro t1 _ t2 _ heq
        have h : t1 • u = t2 • u := congrArg Prod.fst heq
        exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right hu)
      · rintro ⟨u', v1', v2'⟩ hq
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
        have hq1 : proj0 (outer3 u' v1') = X.1 := congrArg Prod.fst hq.2
        have hq2 : proj0 (outer3 u' v2') = X.2 := congrArg Prod.snd hq.2
        have ho1 := outer3_eq_of_proj0_eq (hq1.trans hX1)
        have ho2 := outer3_eq_of_proj0_eq (hq2.trans hX2)
        obtain ⟨t1, ht1, hu1, hv1'⟩ := (outer3_eq_outer3_iff hu hv1_ne).mp ho1.symm
        obtain ⟨t2, ht2, hu2, hv2'⟩ := (outer3_eq_outer3_iff hu hv2_ne).mp ho2.symm
        have ht12 : t1 = t2 := sub_eq_zero.mp
          ((smul_eq_zero.mp (by rw [sub_smul, ← hu1, ← hu2, sub_self])).resolve_right hu)
        refine ⟨t1, by simp [ht1], Prod.ext hu1.symm (Prod.ext hv1'.symm (by rw [ht12, hv2']))⟩)
  rw [hS] at hfib
  have h1 : 1 ≤ Fintype.card K := by have := two_le_card_field (K := K); omega
  have h3 : 1 ≤ Fintype.card K ^ 3 := Nat.one_le_pow 3 _ h1
  have h3q : Fintype.card K ≤ Fintype.card K ^ 3 :=
    le_trans (by simp) (Nat.pow_le_pow_right h1 (show 1 ≤ 3 by omega))
  have hrat : ((Fintype.card K : ℚ) ^ 3 - 1) *
      (((Fintype.card K : ℚ) ^ 3 - 1) * ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ))) =
      (T.card : ℚ) * ((Fintype.card K : ℚ) - 1) := by
    have := congrArg (fun n : ℕ => (n : ℚ)) hfib
    push_cast [Nat.cast_sub h1, Nat.cast_sub h3, Nat.cast_sub h3q] at this
    exact this
  apply mul_right_cancel₀ (card_sub_one_ne_zero (K := K))
  linear_combination -hrat

private lemma card_stratum8_V0_rat :
    (((Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 8).card : ℕ) : ℚ) =
      2 * ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) *
      ((Fintype.card K : ℚ) ^ 3 - 1) * ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ)) := by
  let C := Finset.univ.filter fun X : V0 K × V0 K => IsColStar X.1.1 X.2.1
  let R := Finset.univ.filter fun X : V0 K × V0 K => IsRowStar X.1.1 X.2.1
  have hunion : (Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 8) = C ∪ R := by
    ext ⟨A, B⟩
    simp only [C, R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      stratum8_V0_iff, IsStar]
  have hdisj : Disjoint C R := by
    rw [Finset.disjoint_left]; rintro ⟨A, B⟩ hC hR
    simp only [C, R, Finset.mem_filter, Finset.mem_univ, true_and] at hC hR
    exact colStar_disjoint_rowStar A B ⟨hC, hR⟩
  have hCR : R.card = C.card := by
    apply Finset.card_bij (fun X _ => (⟨X.1.1ᵀ, by simp [X.1.2]⟩, ⟨X.2.1ᵀ, by simp [X.2.2]⟩))
    · intro X hX
      simp only [C, R, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
      exact hX
    · intro X1 _ X2 _ heq
      have h1 : X1.1.1ᵀ = X2.1.1ᵀ := congrArg (fun p : V0 K × V0 K => p.1.1) heq
      have h2 : X1.2.1ᵀ = X2.2.1ᵀ := congrArg (fun p : V0 K × V0 K => p.2.1) heq
      exact Prod.ext (Subtype.ext (Matrix.transpose_injective h1)) (Subtype.ext (Matrix.transpose_injective h2))
    · intro Y hY
      refine ⟨(⟨Y.1.1ᵀ, by simp [Y.1.2]⟩, ⟨Y.2.1ᵀ, by simp [Y.2.2]⟩), ?_, ?_⟩
      · simp only [C, R, Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
        change IsColStar (Y.1.1ᵀ)ᵀ (Y.2.1ᵀ)ᵀ
        simpa using hY
      · exact Prod.ext (Subtype.ext (Matrix.transpose_transpose _)) (Subtype.ext (Matrix.transpose_transpose _))
  rw [hunion, Finset.card_union_of_disjoint hdisj, hCR, ← two_mul, Nat.cast_mul, Nat.cast_ofNat]
  linear_combination 2 * card_colStar_V0_rat (K := K)

/-- Helper: cardinality of `Z1 A.1 ∩ V0` is `q ^ (finrank (Z1 A.1) - 1)`. -/
private lemma card_Z1_V0 (A : V0 K) :
    (Finset.univ.filter fun B : V0 K => A.1 * B.1 = B.1 * A.1).card =
      Fintype.card K ^ (Module.finrank K (Z1 A.1) - 1) := by
  have hcardZ : Fintype.card (Z1 A.1) = Fintype.card K ^ Module.finrank K (Z1 A.1) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card]
  have heq : Fintype.card (Z1 A.1) =
      Fintype.card K * (Finset.univ.filter fun B : V0 K => A.1 * B.1 = B.1 * A.1).card := by
    rw [← Fintype.card_coe, ← Fintype.card_prod]
    apply Fintype.card_congr
    exact
      { toFun := fun M => (M.1 2 2, ⟨proj0 M.1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hM : A.1 * M.1 = M.1 * A.1 := M.2
          simp only [proj0, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hM]⟩)
        invFun := fun p => ⟨p.2.1.1 + p.1 • 1, by
          have hB : A.1 * p.2.1.1 = p.2.1.1 * A.1 := (Finset.mem_filter.mp p.2.2).2
          change A.1 * (p.2.1.1 + p.1 • 1) = (p.2.1.1 + p.1 • 1) * A.1
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hB]⟩
        left_inv := fun M => Subtype.ext (eq_proj0_add_smul M.1).symm
        right_inv := fun ⟨c, ⟨B, hB⟩⟩ => Prod.ext (by simp [B.2]) (Subtype.ext (Subtype.ext (by simp [proj0, B.2]))) }
  have h1le : 1 ≤ Module.finrank K (Z1 A.1) := by
    have h1 : (1 : Mat3 K) ∈ Z1 A.1 := by change A.1 * 1 = 1 * A.1; simp
    have hsub : Submodule.span K ({(1 : Mat3 K)} : Set (Mat3 K)) ≤ Z1 A.1 := by
      rw [Submodule.span_le, Set.singleton_subset_iff]; exact h1
    have := Submodule.finrank_mono hsub
    rwa [finrank_span_singleton one_ne_zero] at this
  have hpow : Fintype.card K ^ Module.finrank K (Z1 A.1) =
      Fintype.card K * Fintype.card K ^ (Module.finrank K (Z1 A.1) - 1) := by
    conv_lhs => rw [show Module.finrank K (Z1 A.1) = (Module.finrank K (Z1 A.1) - 1) + 1 by omega, pow_succ, mul_comm]
  have hpos : 0 < Fintype.card K := by have := two_le_card_field (K := K); omega
  rw [hcardZ, hpow] at heq
  exact (Nat.eq_of_mul_eq_mul_left hpos heq).symm

/-- Count of commuting col-stars in `V0 K × V0 K`: `(q^2 + q + 1)(q^2 - 1)(q^2 - q)`. -/
private lemma card_commColStar_V0_rat :
    (((Finset.univ.filter fun X : V0 K × V0 K =>
        IsColStar X.1.1 X.2.1 ∧ X.1.1 * X.2.1 = X.2.1 * X.1.1).card : ℕ) : ℚ) =
      ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) *
      ((Fintype.card K : ℚ) ^ 2 - 1) * ((Fintype.card K : ℚ) ^ 2 - (Fintype.card K : ℚ)) := by
  let T := Finset.univ.filter fun X : V0 K × V0 K =>
    IsColStar X.1.1 X.2.1 ∧ X.1.1 * X.2.1 = X.2.1 * X.1.1
  let S : Finset (Vec3 K × (Vec3 K × Vec3 K)) :=
    Finset.univ.filter fun q : Vec3 K × (Vec3 K × Vec3 K) =>
      q.1 ≠ 0 ∧ LinearIndependent K (![q.2.1, q.2.2] : Fin 2 → Vec3 K) ∧
      dotProduct q.2.1 q.1 = 0 ∧ dotProduct q.2.2 q.1 = 0
  have hS : S.card = (Fintype.card K ^ 3 - 1) *
      ((Fintype.card K ^ 2 - 1) * (Fintype.card K ^ 2 - Fintype.card K)) := by
    have hfib1 := card_eq_card_mul_of_fiber S (Finset.univ.filter fun u : Vec3 K => u ≠ 0)
      Prod.fst ((Fintype.card K ^ 2 - 1) * (Fintype.card K ^ 2 - Fintype.card K))
      (fun q hq => by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq.1)
      (fun u hu => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        let K0 := Finset.univ.filter fun v : Vec3 K => dotProduct v u = 0
        have hK0 : K0.card = Fintype.card K ^ 2 := card_dotProduct_zero hu
        let P0 := Finset.univ.filter fun p : Vec3 K × Vec3 K =>
          p.1 ∈ K0 ∧ p.2 ∈ K0 ∧ LinearIndependent K (![p.1, p.2] : Fin 2 → Vec3 K)
        have hS_eq : (S.filter fun q => q.1 = u).card = P0.card := by
          apply Finset.card_bij (fun q _ => q.2)
          · intro q hq
            simp only [S, P0, K0, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            exact ⟨hq.2 ▸ hq.1.2.2.1, hq.2 ▸ hq.1.2.2.2, hq.1.2.1⟩
          · intro q1 hq1 q2 hq2 h2
            simp only [Finset.mem_filter] at hq1 hq2
            exact Prod.ext (hq1.2.trans hq2.2.symm) h2
          · intro p hp
            simp only [P0, K0, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact ⟨(u, p), by simp [S, hu, hp.1, hp.2.1, hp.2.2], rfl⟩
        rw [hS_eq]
        have hfib2 := card_eq_card_mul_of_fiber P0 (K0.erase 0) Prod.fst
          (Fintype.card K ^ 2 - Fintype.card K)
          (fun p hp => by
            simp only [P0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hp ⊢
            refine ⟨?_, hp.1⟩
            intro h0
            exact one_ne_zero ((Fintype.linearIndependent_iff.mp hp.2.2 ![1, 0] (by simp [Fin.sum_univ_two, h0])) 0))
          (fun v1 hv1 => by
            simp only [Finset.mem_erase] at hv1
            let L : Finset (Vec3 K) := Finset.univ.image (fun c : K => c • v1)
            have hLsub : L ⊆ K0 := by
              intro x hx
              simp only [L, Finset.mem_image, Finset.mem_univ, true_and] at hx
              obtain ⟨c, rfl⟩ := hx
              simp only [K0, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 ⊢
              simp [smul_dotProduct, hv1.2]
            have hL : L.card = Fintype.card K := by
              rw [Finset.card_image_of_injective _ (fun c1 c2 h =>
                sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right hv1.1)),
                Finset.card_univ]
            have heq : (P0.filter fun p => p.1 = v1).card = (K0 \ L).card := by
              apply Finset.card_bij (fun p _ => p.2)
              · intro p hp
                simp only [P0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, L,
                  Finset.mem_image] at hp ⊢
                refine ⟨hp.1.2.1, ?_⟩
                rintro ⟨c, hc⟩
                have h01 := Fintype.linearIndependent_iff.mp hp.1.2.2 ![c, -1] (by
                  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hp.2, hc]; module)
                exact one_ne_zero (neg_eq_zero.mp (h01 1))
              · intro p1 hp1 p2 hp2 h2
                simp only [Finset.mem_filter] at hp1 hp2
                exact Prod.ext (hp1.2.trans hp2.2.symm) h2
              · intro v2 hv2
                simp only [Finset.mem_sdiff, L, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hv2
                refine ⟨(v1, v2), ?_, rfl⟩
                simp only [P0, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨⟨hv1.2, hv2.1, ?_⟩, trivial⟩
                rw [Fintype.linearIndependent_iff]; intro g hg
                simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
                have hg1 : g 1 = 0 := by
                  by_contra h1
                  apply hv2.2 (-(g 0 / g 1))
                  have : g 1 • v2 = (-g 0) • v1 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
                  symm
                  calc v2 = (g 1)⁻¹ • (g 1 • v2) := (inv_smul_smul₀ h1 _).symm
                    _ = (g 1)⁻¹ • ((-g 0) • v1) := by rw [this]
                    _ = _ := by rw [smul_smul]; congr 1; ring
                have hg0 : g 0 = 0 := by
                  simp only [hg1, zero_smul, add_zero] at hg
                  exact (smul_eq_zero.mp hg).resolve_right hv1.1
                intro i; fin_cases i <;> assumption
            rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hLsub, hK0, hL])
        rw [hfib2, Finset.card_erase_of_mem (by simp [K0, zero_dotProduct]), hK0])
    rw [hfib1, card_vec3_ne_zero]
  have hfib := card_eq_card_mul_of_fiber S T
    (fun q => (proj0 (outer3 q.1 q.2.1), proj0 (outer3 q.1 q.2.2))) (Fintype.card K - 1)
    (fun q hq => by
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨⟨q.1, q.2.1, q.2.2, hq.1, hq.2.1,
        ⟨-(outer3 q.1 q.2.1 2 2), by simp [proj0]⟩,
        ⟨-(outer3 q.1 q.2.2 2 2), by simp [proj0]⟩⟩, ?_⟩
      have hc : outer3 q.1 q.2.1 * outer3 q.1 q.2.2 = outer3 q.1 q.2.2 * outer3 q.1 q.2.1 := by
        rw [outer3_mul_outer3, outer3_mul_outer3, hq.2.2.1, hq.2.2.2, zero_smul, zero_smul]
      simp only [proj0, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hc]
      module)
    (fun X hX => by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hX
      obtain ⟨⟨u, v1, v2, hu, hli, ⟨l1, h1⟩, ⟨l2, h2⟩⟩, hcomm⟩ := hX
      have hX1 : X.1 = proj0 (outer3 u v1) := by
        apply Subtype.ext
        have hl1 : -l1 = outer3 u v1 2 2 := by
          have := congrFun (congrFun h1 2) 2; simpa [X.1.2] using this
        calc X.1.1 = outer3 u v1 + l1 • 1 := eq_add_of_sub_eq h1
          _ = outer3 u v1 - outer3 u v1 2 2 • 1 := by rw [← hl1, neg_smul, sub_neg_eq_add]
      have hX2 : X.2 = proj0 (outer3 u v2) := by
        apply Subtype.ext
        have hl2 : -l2 = outer3 u v2 2 2 := by
          have := congrFun (congrFun h2 2) 2; simpa [X.2.2] using this
        calc X.2.1 = outer3 u v2 + l2 • 1 := eq_add_of_sub_eq h2
          _ = outer3 u v2 - outer3 u v2 2 2 • 1 := by rw [← hl2, neg_smul, sub_neg_eq_add]
      have hcomm_out : outer3 u v1 * outer3 u v2 = outer3 u v2 * outer3 u v1 := by
        rw [← h1, ← h2]
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hcomm]
        module
      rw [outer3_mul_outer3, outer3_mul_outer3] at hcomm_out
      have hdot0 : dotProduct v1 u = 0 ∧ dotProduct v2 u = 0 := by
        obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hu
        have hrow : dotProduct v1 u • v2 - dotProduct v2 u • v1 = 0 := by
          ext j
          have hij := congrFun (congrFun hcomm_out i0) j
          simp only [Matrix.smul_apply, outer3, Matrix.of_apply, smul_eq_mul] at hij
          have : u i0 * (dotProduct v1 u * v2 j - dotProduct v2 u * v1 j) = 0 := by linear_combination hij
          have h0 := (mul_eq_zero.mp this).resolve_left hi0
          simpa using h0
        have h01 := Fintype.linearIndependent_iff.mp hli ![-(dotProduct v2 u), dotProduct v1 u] (by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [← hrow]; module)
        exact ⟨h01 1, neg_eq_zero.mp (h01 0)⟩
      have hv1_ne : v1 ≠ 0 := fun h0 => one_ne_zero
        ((Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [Fin.sum_univ_two, h0])) 0)
      have hv2_ne : v2 ≠ 0 := fun h0 => one_ne_zero
        ((Fintype.linearIndependent_iff.mp hli ![0, 1] (by simp [Fin.sum_univ_two, h0])) 1)
      symm
      have hdom : ((Finset.univ : Finset K).erase 0).card = Fintype.card K - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      rw [← hdom]
      apply Finset.card_bij (fun t _ => (t • u, (t⁻¹ • v1, t⁻¹ • v2)))
      · intro t ht
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨smul_ne_zero ht hu, ?_, ?_, ?_⟩, Prod.ext ?_ ?_⟩
        · rw [Fintype.linearIndependent_iff] at hli ⊢
          intro g hg
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
          have h01 := hli ![g 0 * t⁻¹, g 1 * t⁻¹] (by
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [← hg]; module)
          intro i; fin_cases i
          · exact (mul_eq_zero.mp (h01 0)).resolve_right (inv_ne_zero ht)
          · exact (mul_eq_zero.mp (h01 1)).resolve_right (inv_ne_zero ht)
        · simp [smul_dotProduct, dotProduct_smul, ← mul_assoc, inv_mul_cancel₀ ht, hdot0.1]
        · simp [smul_dotProduct, dotProduct_smul, ← mul_assoc, inv_mul_cancel₀ ht, hdot0.2]
        · change proj0 (outer3 (t • u) (t⁻¹ • v1)) = X.1
          rw [hX1]; congr 1; exact ((outer3_eq_outer3_iff hu hv1_ne).mpr ⟨t, ht, rfl, rfl⟩).symm
        · change proj0 (outer3 (t • u) (t⁻¹ • v2)) = X.2
          rw [hX2]; congr 1; exact ((outer3_eq_outer3_iff hu hv2_ne).mpr ⟨t, ht, rfl, rfl⟩).symm
      · intro t1 _ t2 _ heq
        have h : t1 • u = t2 • u := congrArg Prod.fst heq
        exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right hu)
      · rintro ⟨u', v1', v2'⟩ hq
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hq1 : proj0 (outer3 u' v1') = X.1 := congrArg Prod.fst hq.2
        have hq2 : proj0 (outer3 u' v2') = X.2 := congrArg Prod.snd hq.2
        have ho1 := outer3_eq_of_proj0_eq (hq1.trans hX1)
        have ho2 := outer3_eq_of_proj0_eq (hq2.trans hX2)
        obtain ⟨t1, ht1, hu1, hv1'⟩ := (outer3_eq_outer3_iff hu hv1_ne).mp ho1.symm
        obtain ⟨t2, ht2, hu2, hv2'⟩ := (outer3_eq_outer3_iff hu hv2_ne).mp ho2.symm
        have ht12 : t1 = t2 := sub_eq_zero.mp
          ((smul_eq_zero.mp (by rw [sub_smul, ← hu1, ← hu2, sub_self])).resolve_right hu)
        refine ⟨t1, by simp [ht1], Prod.ext hu1.symm (Prod.ext hv1'.symm (by rw [ht12, hv2']))⟩)
  rw [hS] at hfib
  have h1 : 1 ≤ Fintype.card K := by have := two_le_card_field (K := K); omega
  have h2 : 1 ≤ Fintype.card K ^ 2 := Nat.one_le_pow 2 _ h1
  have h3 : 1 ≤ Fintype.card K ^ 3 := Nat.one_le_pow 3 _ h1
  have h2q : Fintype.card K ≤ Fintype.card K ^ 2 :=
    le_trans (by simp) (Nat.pow_le_pow_right h1 (show 1 ≤ 2 by omega))
  have hrat : ((Fintype.card K : ℚ) ^ 3 - 1) *
      (((Fintype.card K : ℚ) ^ 2 - 1) * ((Fintype.card K : ℚ) ^ 2 - (Fintype.card K : ℚ))) =
      (T.card : ℚ) * ((Fintype.card K : ℚ) - 1) := by
    have := congrArg (fun n : ℕ => (n : ℚ)) hfib
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_sub h2q] at this
    exact this
  apply mul_right_cancel₀ (card_sub_one_ne_zero (K := K))
  linear_combination -hrat

/-- Stratum `k = 6`: dependent regular + commuting non-star, exact count in `ℚ`. -/
private lemma card_stratum6_V0_rat :
    (((Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 6).card : ℕ) : ℚ) =
      (Fintype.card K : ℚ) ^ 10 + (Fintype.card K : ℚ) ^ 9 + 2 * (Fintype.card K : ℚ) ^ 8 -
      5 * (Fintype.card K : ℚ) ^ 6 - 4 * (Fintype.card K : ℚ) ^ 5 +
      3 * (Fintype.card K : ℚ) ^ 3 + 2 * (Fintype.card K : ℚ) ^ 2 := by
  let S6 := Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 6
  let DepReg := Finset.univ.filter fun X : V0 K × V0 K =>
    ¬ LinearIndependent K (![X.1.1, X.2.1] : Fin 2 → Mat3 K) ∧
    (X.1.1 ≠ 0 ∨ X.2.1 ≠ 0) ∧ ¬ IsRk1Mod (if X.1.1 ≠ 0 then X.1.1 else X.2.1)
  let CommNS := Finset.univ.filter fun X : V0 K × V0 K =>
    LinearIndependent K (![X.1.1, X.2.1] : Fin 2 → Mat3 K) ∧
    X.1.1 * X.2.1 = X.2.1 * X.1.1 ∧ ¬ IsStar X.1.1 X.2.1
  have hS6_eq : S6 = DepReg ∪ CommNS := by
    ext ⟨A, B⟩
    simp only [S6, DepReg, CommNS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h6
      rcases classify_V0 A B with ⟨-, -, h⟩ | ⟨-, -, -, h⟩ | ⟨h1, h2, h3, -⟩ | ⟨-, -, h⟩ |
        ⟨h1, h2, h3, -⟩ | ⟨-, -, -, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
      · omega
      · omega
      · exact Or.inl ⟨h1, h2, h3⟩
      · omega
      · exact Or.inr ⟨h1, h3, h2⟩
      all_goals omega
    · rintro (⟨hdep, hne, hnrk⟩ | ⟨hli, hcomm, hns⟩)
      · have hdep3 : ¬ LinearIndependent K (![1, A.1, B.1] : Fin 3 → Mat3 K) :=
          fun h => hdep ((linIndep3_iff_linIndep2_V0 A B).mp h)
        rcases dDim_of_dep_nonzero A.2 B.2 hne hdep3 with ⟨hrk, -⟩ | ⟨-, h6⟩
        · exact absurd hrk hnrk
        · exact h6
      · exact dDim_of_comm_not_star ((linIndep3_iff_linIndep2_V0 A B).mpr hli) hcomm hns
  have hS6_disj : Disjoint DepReg CommNS := by
    rw [Finset.disjoint_left]; intro X h1 h2
    simp only [DepReg, CommNS, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.1 h2.1
  -- Part A: `DepReg.card`: total dependent pairs = `q^8 + q * (q^8 - 1) = 1 + S10 + DepReg`!
  have hDepReg : (DepReg.card : ℚ) =
      ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) ^ 8 - 1) -
      ((Fintype.card K : ℚ) ^ 2 - 1) *
        ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) ^ 2 := by
    let Dep := Finset.univ.filter fun X : V0 K × V0 K =>
      ¬ LinearIndependent K (![X.1.1, X.2.1] : Fin 2 → Mat3 K)
    let S18 := Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 18
    let S10 := Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 10
    have hDep_eq : Dep = S18 ∪ (S10 ∪ DepReg) := by
      ext ⟨A, B⟩
      simp only [Dep, S18, S10, DepReg, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, stratum18_V0_iff, stratum10_V0_iff]
      constructor
      · intro hdep
        by_cases h00 : A.1 = 0 ∧ B.1 = 0
        · exact Or.inl h00
        · have hne : A.1 ≠ 0 ∨ B.1 ≠ 0 := by
            by_cases hA : A.1 = 0
            · right; intro hB; exact h00 ⟨hA, hB⟩
            · left; exact hA
          by_cases hrk : IsRk1Mod (if A.1 ≠ 0 then A.1 else B.1)
          · exact Or.inr (Or.inl ⟨hdep, hne, hrk⟩)
          · exact Or.inr (Or.inr ⟨hdep, hne, hrk⟩)
      · rintro (⟨hA, hB⟩ | ⟨hdep, -, -⟩ | ⟨hdep, -, -⟩)
        · intro hli
          exact one_ne_zero ((Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [Fin.sum_univ_two, hA])) 0)
        · exact hdep
        · exact hdep
    have hDep_card : Dep.card = Fintype.card K ^ 8 + (Fintype.card K ^ 8 - 1) * Fintype.card K := by
      let D0 := Dep.filter fun X => X.1.1 = 0
      let D1 := Dep.filter fun X => X.1.1 ≠ 0
      have hDu : Dep = D0 ∪ D1 := by ext X; by_cases h : X.1.1 = 0 <;> simp [D0, D1, h]
      have hDd : Disjoint D0 D1 := by
        rw [Finset.disjoint_left]; intro X h0 h1
        simp only [D0, D1, Finset.mem_filter] at h0 h1; exact h1.2 h0.2
      have hD0 : D0.card = Fintype.card K ^ 8 := by
        have heq : D0.card = (Finset.univ : Finset (V0 K)).card := by
          apply Finset.card_bij (fun X _ => X.2)
          · intro _ _; exact Finset.mem_univ _
          · intro X1 h1 X2 h2 heq
            simp only [D0, Finset.mem_filter] at h1 h2
            exact Prod.ext (Subtype.ext (h1.2.trans h2.2.symm)) heq
          · intro B _
            refine ⟨(⟨0, rfl⟩, B), ?_, rfl⟩
            simp only [D0, Dep, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun hli => one_ne_zero
              ((Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [Fin.sum_univ_two])) 0), trivial⟩
        rw [heq, Finset.card_univ, card_V0]
      have hD1 : D1.card = (Fintype.card K ^ 8 - 1) * Fintype.card K := by
        have hfib := card_eq_card_mul_of_fiber D1 (Finset.univ.filter fun A : V0 K => A.1 ≠ 0)
          Prod.fst (Fintype.card K)
          (fun X hX => by simp only [D1, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢; exact hX.2)
          (fun A hA => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
            symm
            rw [← Finset.card_univ (α := K)]
            apply Finset.card_bij (fun c _ => (A, ⟨c • A.1, by simp [A.2]⟩))
            · intro c _
              simp only [D1, Dep, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨⟨fun hli => one_ne_zero (neg_eq_zero.mp
                ((Fintype.linearIndependent_iff.mp hli ![c, -1] (by
                  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; module)) 1)), hA⟩, trivial⟩
            · intro c1 _ c2 _ heq
              have h : c1 • A.1 = c2 • A.1 := congrArg (fun X : V0 K × V0 K => X.2.1) heq
              exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right hA)
            · rintro ⟨A', B⟩ hX
              simp only [D1, Dep, Finset.mem_filter, Finset.mem_univ, true_and] at hX
              obtain ⟨⟨hdep, -⟩, rfl⟩ := hX
              rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
              obtain ⟨g, hg, i, hi⟩ := hdep
              simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
              have hg1 : g 1 ≠ 0 := by
                intro hg10; rw [hg10, zero_smul, add_zero] at hg
                have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hA
                fin_cases i <;> exact hi (by assumption)
              refine ⟨-(g 0 / g 1), Finset.mem_univ _, Prod.ext rfl (Subtype.ext ?_)⟩
              have : g 1 • B.1 = (-g 0) • A'.1 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
              change (-(g 0 / g 1)) • A'.1 = B.1
              symm
              calc B.1 = (g 1)⁻¹ • (g 1 • B.1) := (inv_smul_smul₀ hg1 _).symm
                _ = (g 1)⁻¹ • ((-g 0) • A'.1) := by rw [this]
                _ = _ := by rw [smul_smul]; congr 1; ring)
        have hnz : (Finset.univ.filter fun A : V0 K => A.1 ≠ 0).card = Fintype.card K ^ 8 - 1 := by
          have : (Finset.univ.filter fun A : V0 K => A.1 ≠ 0) = Finset.univ.erase ⟨0, rfl⟩ := by
            ext A; simp [Subtype.ext_iff, ne_comm]
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_V0]
        rw [hfib, hnz]
      rw [hDu, Finset.card_union_of_disjoint hDd, hD0, hD1]
    have hd1 : Disjoint S18 (S10 ∪ DepReg) := by
      rw [Finset.disjoint_left]; intro X h1 h2
      simp only [S18, S10, DepReg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        stratum18_V0_iff, stratum10_V0_iff] at h1 h2
      rcases h2 with ⟨-, hne, -⟩ | ⟨-, hne, -⟩
      · exact hne.elim (fun h => h h1.1) (fun h => h h1.2)
      · exact hne.elim (fun h => h h1.1) (fun h => h h1.2)
    have hd2 : Disjoint S10 DepReg := by
      rw [Finset.disjoint_left]; intro X h1 h2
      simp only [S10, DepReg, Finset.mem_filter, Finset.mem_univ, true_and, stratum10_V0_iff] at h1 h2
      exact h2.2.2 h1.2.2
    have hsum : Dep.card = S18.card + S10.card + DepReg.card := by
      rw [hDep_eq, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, add_assoc]
    have h1 : 1 ≤ Fintype.card K := by have := two_le_card_field (K := K); omega
    have h8 : 1 ≤ Fintype.card K ^ 8 := Nat.one_le_pow 8 _ h1
    have hsumQ : (Fintype.card K : ℚ) ^ 8 + ((Fintype.card K : ℚ) ^ 8 - 1) * (Fintype.card K : ℚ) =
        1 + (S10.card : ℚ) + (DepReg.card : ℚ) := by
      have h := hDep_card.symm.trans hsum
      rw [card_stratum18_V0] at h
      have hq := congrArg (fun n : ℕ => (n : ℚ)) h
      push_cast [Nat.cast_sub h8] at hq
      exact hq
    linear_combination -hsumQ - card_stratum10_V0_rat (K := K)
  -- Part B: `CommNS.card = CommIndep.card - CommStar.card`!
  have hCommNS : (CommNS.card : ℚ) =
      ((Rk1V0 K).card : ℚ) * ((Fintype.card K : ℚ) ^ 4 - (Fintype.card K : ℚ)) +
      (((Fintype.card K : ℚ) ^ 8 - 1) - ((Rk1V0 K).card : ℚ)) *
        ((Fintype.card K : ℚ) ^ 2 - (Fintype.card K : ℚ)) -
      2 * ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) *
        ((Fintype.card K : ℚ) ^ 2 - 1) * ((Fintype.card K : ℚ) ^ 2 - (Fintype.card K : ℚ)) := by
    let CommIndep := Finset.univ.filter fun X : V0 K × V0 K =>
      LinearIndependent K (![X.1.1, X.2.1] : Fin 2 → Mat3 K) ∧ X.1.1 * X.2.1 = X.2.1 * X.1.1
    let CommStar := Finset.univ.filter fun X : V0 K × V0 K =>
      IsStar X.1.1 X.2.1 ∧ X.1.1 * X.2.1 = X.2.1 * X.1.1
    have hCI_eq : CommIndep = CommNS ∪ CommStar := by
      ext ⟨A, B⟩
      simp only [CommIndep, CommNS, CommStar, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨hli, hcomm⟩
        by_cases hst : IsStar A.1 B.1
        · exact Or.inr ⟨hst, hcomm⟩
        · exact Or.inl ⟨hli, hcomm, hst⟩
      · rintro (⟨hli, hcomm, -⟩ | ⟨hst, hcomm⟩)
        · exact ⟨hli, hcomm⟩
        · exact ⟨isStar_implies_linIndep2 A B hst, hcomm⟩
    have hCI_disj : Disjoint CommNS CommStar := by
      rw [Finset.disjoint_left]; intro X h1 h2
      simp only [CommNS, CommStar, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1.2.2 h2.1
    -- Count `CommStar = CommColStar ⊔ CommRowStar`.
    have hCommStar : (CommStar.card : ℚ) =
        2 * ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) *
          ((Fintype.card K : ℚ) ^ 2 - 1) * ((Fintype.card K : ℚ) ^ 2 - (Fintype.card K : ℚ)) := by
      let CC := Finset.univ.filter fun X : V0 K × V0 K =>
        IsColStar X.1.1 X.2.1 ∧ X.1.1 * X.2.1 = X.2.1 * X.1.1
      let CR := Finset.univ.filter fun X : V0 K × V0 K =>
        IsRowStar X.1.1 X.2.1 ∧ X.1.1 * X.2.1 = X.2.1 * X.1.1
      have hu : CommStar = CC ∪ CR := by
        ext ⟨A, B⟩; simp only [CommStar, CC, CR, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, IsStar, or_and_right]
      have hd : Disjoint CC CR := by
        rw [Finset.disjoint_left]; rintro ⟨A, B⟩ h1 h2
        simp only [CC, CR, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact colStar_disjoint_rowStar A B ⟨h1.1, h2.1⟩
      have hCR_eq : CR.card = CC.card := by
        apply Finset.card_bij (fun X _ => (⟨X.1.1ᵀ, by simp [X.1.2]⟩, ⟨X.2.1ᵀ, by simp [X.2.2]⟩))
        · intro X hX
          simp only [CC, CR, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
          refine ⟨hX.1, ?_⟩
          rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hX.2]
        · intro X1 _ X2 _ heq
          exact Prod.ext (Subtype.ext (Matrix.transpose_injective (congrArg (fun p : V0 K × V0 K => p.1.1) heq)))
            (Subtype.ext (Matrix.transpose_injective (congrArg (fun p : V0 K × V0 K => p.2.1) heq)))
        · intro Y hY
          refine ⟨(⟨Y.1.1ᵀ, by simp [Y.1.2]⟩, ⟨Y.2.1ᵀ, by simp [Y.2.2]⟩), ?_, ?_⟩
          · simp only [CC, CR, Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
            refine ⟨by change IsColStar (Y.1.1ᵀ)ᵀ (Y.2.1ᵀ)ᵀ; simpa using hY.1, ?_⟩
            have hT := congrArg Matrix.transpose hY.2
            simp only [Matrix.transpose_mul] at hT
            exact hT.symm
          · exact Prod.ext (Subtype.ext (Matrix.transpose_transpose _)) (Subtype.ext (Matrix.transpose_transpose _))
      rw [hu, Finset.card_union_of_disjoint hd, hCR_eq, ← two_mul, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination 2 * card_commColStar_V0_rat (K := K)
    -- Count `CommIndep` by summing over `A ∈ V0 \ {0}` (`Rk1V0` vs `RegV0`)!
    have hCommIndep : (CommIndep.card : ℚ) =
        ((Rk1V0 K).card : ℚ) * ((Fintype.card K : ℚ) ^ 4 - (Fintype.card K : ℚ)) +
        (((Fintype.card K : ℚ) ^ 8 - 1) - ((Rk1V0 K).card : ℚ)) *
          ((Fintype.card K : ℚ) ^ 2 - (Fintype.card K : ℚ)) := by
      let NZ := Finset.univ.filter fun A : V0 K => A.1 ≠ 0
      let Reg := NZ \ Rk1V0 K
      have hRkSub : Rk1V0 K ⊆ NZ := by
        intro A hA
        simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨u, v, hu, hv, hAeq⟩ := (mem_Rk1V0_iff A).mp hA
        intro h0
        have : outer3 u v = (outer3 u v 2 2) • 1 := by
          have := congrArg Subtype.val hAeq
          simp only [h0, proj0] at this; exact sub_eq_zero.mp this.symm
        exact outer3_ne_smul_one hu hv _ this
      have hNZ_card : NZ.card = Fintype.card K ^ 8 - 1 := by
        have : NZ = Finset.univ.erase ⟨0, rfl⟩ := by ext A; simp [NZ, Subtype.ext_iff, ne_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_V0]
      have hfib_A : ∀ A ∈ NZ, (CommIndep.filter fun X => X.1 = A).card =
          Fintype.card K ^ (Module.finrank K (Z1 A.1) - 1) - Fintype.card K := by
        intro A hA
        simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and] at hA
        let ZV := Finset.univ.filter fun B : V0 K => A.1 * B.1 = B.1 * A.1
        let L : Finset (V0 K) := Finset.univ.image (fun c : K => ⟨c • A.1, by simp [A.2]⟩)
        have hLsub : L ⊆ ZV := by
          intro B hB
          simp only [L, Finset.mem_image, Finset.mem_univ, true_and] at hB
          obtain ⟨c, rfl⟩ := hB
          simp only [ZV, Finset.mem_filter, Finset.mem_univ, true_and, mul_smul_comm, smul_mul_assoc]
        have hL : L.card = Fintype.card K := by
          rw [Finset.card_image_of_injective _ (fun c1 c2 h => by
            have h' : c1 • A.1 = c2 • A.1 := congrArg Subtype.val h
            exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h', sub_self])).resolve_right hA)),
            Finset.card_univ]
        have heq : (CommIndep.filter fun X => X.1 = A).card = (ZV \ L).card := by
          apply Finset.card_bij (fun X _ => X.2)
          · intro X hX
            simp only [CommIndep, ZV, L, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_sdiff, Finset.mem_image] at hX ⊢
            refine ⟨hX.2 ▸ hX.1.2, ?_⟩
            rintro ⟨c, hc⟩
            have h01 := Fintype.linearIndependent_iff.mp hX.1.1 ![c, -1] (by
              simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hX.2,
                congrArg Subtype.val hc.symm]; module)
            exact one_ne_zero (neg_eq_zero.mp (h01 1))
          · intro X1 h1 X2 h2 h2eq
            simp only [Finset.mem_filter] at h1 h2
            exact Prod.ext (h1.2.trans h2.2.symm) h2eq
          · intro B hB
            simp only [Finset.mem_sdiff, ZV, L, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_image, not_exists] at hB
            refine ⟨(A, B), ?_, rfl⟩
            simp only [CommIndep, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨?_, hB.1⟩, trivial⟩
            rw [Fintype.linearIndependent_iff]; intro g hg
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
            have hg1 : g 1 = 0 := by
              by_contra h1
              apply hB.2 (-(g 0 / g 1))
              apply Subtype.ext
              have : g 1 • B.1 = (-g 0) • A.1 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
              symm
              calc B.1 = (g 1)⁻¹ • (g 1 • B.1) := (inv_smul_smul₀ h1 _).symm
                _ = (g 1)⁻¹ • ((-g 0) • A.1) := by rw [this]
                _ = _ := by rw [smul_smul]; congr 1; ring
            have hg0 : g 0 = 0 := by
              simp only [hg1, zero_smul, add_zero] at hg
              exact (smul_eq_zero.mp hg).resolve_right hA
            intro i; fin_cases i <;> assumption
        rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hLsub, card_Z1_V0 A, hL]
      have hmaps : ∀ X ∈ CommIndep, X.1 ∈ NZ := by
        intro X hX
        simp only [CommIndep, NZ, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
        intro h0
        exact one_ne_zero ((Fintype.linearIndependent_iff.mp hX.1 ![1, 0] (by simp [Fin.sum_univ_two, h0])) 0)
      have hsum_CI : CommIndep.card =
          (Rk1V0 K).card * (Fintype.card K ^ 4 - Fintype.card K) +
          Reg.card * (Fintype.card K ^ 2 - Fintype.card K) := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        have hNZ_u : NZ = Rk1V0 K ∪ Reg := (Finset.union_sdiff_of_subset hRkSub).symm
        have hNZ_d : Disjoint (Rk1V0 K) Reg := Finset.disjoint_sdiff
        rw [hNZ_u, Finset.sum_union hNZ_d]
        congr 1
        · rw [Finset.sum_congr rfl (fun A hA => by
            rw [hfib_A A (hRkSub hA), finrank_Z1_of_isRk1Mod (by simpa [Rk1V0] using hA)]),
            Finset.sum_const, smul_eq_mul]
        · rw [Finset.sum_congr rfl (fun A hA => by
            simp only [Reg, Finset.mem_sdiff, Rk1V0, Finset.mem_filter, Finset.mem_univ, true_and] at hA
            have hA_nsc : ∀ c : K, A.1 ≠ c • 1 := fun c hc => by
              have hc0 : c = 0 := by have := congrFun (congrFun hc 2) 2; simpa [A.2] using this.symm
              rw [hc0, zero_smul] at hc
              exact (by simpa [NZ] using hA.1 : A.1 ≠ 0) hc
            rw [hfib_A A hA.1, (Z1_of_regular hA_nsc hA.2).2]),
            Finset.sum_const, smul_eq_mul]
      have hReg_card : Reg.card + (Rk1V0 K).card = Fintype.card K ^ 8 - 1 := by
        rw [Finset.card_sdiff_add_card_eq_card hRkSub, hNZ_card]
      have h1 : 1 ≤ Fintype.card K := by have := two_le_card_field (K := K); omega
      have h8 : 1 ≤ Fintype.card K ^ 8 := Nat.one_le_pow 8 _ h1
      have h2q : Fintype.card K ≤ Fintype.card K ^ 2 :=
        le_trans (by simp) (Nat.pow_le_pow_right h1 (show 1 ≤ 2 by omega))
      have h4q : Fintype.card K ≤ Fintype.card K ^ 4 :=
        le_trans (by simp) (Nat.pow_le_pow_right h1 (show 1 ≤ 4 by omega))
      have hRegQ : (Reg.card : ℚ) = ((Fintype.card K : ℚ) ^ 8 - 1) - ((Rk1V0 K).card : ℚ) := by
        have h := congrArg (fun n : ℕ => (n : ℚ)) hReg_card
        push_cast [Nat.cast_sub h8] at h
        linarith
      have hCIQ := congrArg (fun n : ℕ => (n : ℚ)) hsum_CI
      push_cast [Nat.cast_sub h2q, Nat.cast_sub h4q] at hCIQ
      rw [hCIQ, hRegQ]
    have hsum : (CommIndep.card : ℚ) = (CommNS.card : ℚ) + (CommStar.card : ℚ) := by
      have : CommIndep.card = CommNS.card + CommStar.card := by
        rw [hCI_eq, Finset.card_union_of_disjoint hCI_disj]
      exact_mod_cast this
    linear_combination -hsum + hCommIndep - hCommStar
  have hS6_sum : (S6.card : ℚ) = (DepReg.card : ℚ) + (CommNS.card : ℚ) := by
    have : S6.card = DepReg.card + CommNS.card := by rw [hS6_eq, Finset.card_union_of_disjoint hS6_disj]
    exact_mod_cast this
  rw [hS6_sum, hDepReg, hCommNS, card_Rk1V0_rat]
  ring

/-- `GL_3(K)`-conjugation equivalence on `V0 K`: `A ↦ proj0 (conjEquiv Q A)`. -/
private def conjV0 (Q : (Mat3 K)ˣ) : V0 K ≃ V0 K where
  toFun A := proj0 (conjEquiv Q A.1)
  invFun A := proj0 (conjEquiv Q⁻¹ A.1)
  left_inv A := by
    apply Subtype.ext
    have h1 : conjEquiv Q⁻¹ (proj0 (conjEquiv Q A.1)).1 =
        A.1 - (conjEquiv Q A.1 2 2) • 1 := by
      simp only [proj0, map_sub, map_smul]
      have hA : conjEquiv Q⁻¹ (conjEquiv Q A.1) = A.1 := by simp [conjEquiv, ← mul_assoc]
      have hI : conjEquiv Q⁻¹ (1 : Mat3 K) = 1 := by simp [conjEquiv]
      rw [hA, hI]
    change (proj0 (conjEquiv Q⁻¹ (proj0 (conjEquiv Q A.1)).1)).1 = A.1
    rw [h1]
    simp only [proj0, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, A.2, zero_sub]
    module
  right_inv A := by
    apply Subtype.ext
    have h1 : conjEquiv Q (proj0 (conjEquiv Q⁻¹ A.1)).1 =
        A.1 - (conjEquiv Q⁻¹ A.1 2 2) • 1 := by
      simp only [proj0, map_sub, map_smul]
      have hA : conjEquiv Q (conjEquiv Q⁻¹ A.1) = A.1 := by simp [conjEquiv, ← mul_assoc]
      have hI : conjEquiv Q (1 : Mat3 K) = 1 := by simp [conjEquiv]
      rw [hA, hI]
    change (proj0 (conjEquiv Q (proj0 (conjEquiv Q⁻¹ A.1)).1)).1 = A.1
    rw [h1]
    simp only [proj0, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, A.2, zero_sub]
    module

private lemma conjV0_comm_iff (Q : (Mat3 K)ˣ) (A B : V0 K) :
    (conjV0 Q A).1 * (conjV0 Q B).1 = (conjV0 Q B).1 * (conjV0 Q A).1 ↔
      A.1 * B.1 = B.1 * A.1 := by
  have hsub : ∀ X Y : Mat3 K, ∀ c d : K, (X - c • 1) * (Y - d • 1) = (Y - d • 1) * (X - c • 1) ↔
      X * Y = Y * X := by
    intro X Y c d
    constructor <;> intro h
    · apply sub_eq_zero.mp
      have h0 : (X - c • 1) * (Y - d • 1) - (Y - d • 1) * (X - c • 1) = 0 := sub_eq_zero.mpr h
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at h0
      rw [← h0]; module
    · simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
      module
  change (conjEquiv Q A.1 - _ • 1) * (conjEquiv Q B.1 - _ • 1) =
      (conjEquiv Q B.1 - _ • 1) * (conjEquiv Q A.1 - _ • 1) ↔ _
  rw [hsub, ← conjEquiv_mul, ← conjEquiv_mul, (conjEquiv Q).injective.eq_iff]

private lemma conjV0_isStar_iff (Q : (Mat3 K)ˣ) (A B : V0 K) :
    IsStar (conjV0 Q A).1 (conjV0 Q B).1 ↔ IsStar A.1 B.1 := by
  constructor
  · intro h
    have h1 := isStar_add_smul_one h (conjEquiv Q A.1 2 2) (conjEquiv Q B.1 2 2)
    have hA : (conjV0 Q A).1 + (conjEquiv Q A.1 2 2) • 1 = conjEquiv Q A.1 := by
      simp [conjV0, proj0]
    have hB : (conjV0 Q B).1 + (conjEquiv Q B.1 2 2) • 1 = conjEquiv Q B.1 := by
      simp [conjV0, proj0]
    rw [hA, hB] at h1
    have h2 := isStar_conj (P := Q⁻¹) h1
    have hA' : conjEquiv Q⁻¹ (conjEquiv Q A.1) = A.1 := by simp [conjEquiv, ← mul_assoc]
    have hB' : conjEquiv Q⁻¹ (conjEquiv Q B.1) = B.1 := by simp [conjEquiv, ← mul_assoc]
    rwa [hA', hB'] at h2
  · intro h
    have h1 := isStar_conj (P := Q) h
    have h2 := isStar_add_smul_one h1 (-(conjEquiv Q A.1 2 2)) (-(conjEquiv Q B.1 2 2))
    have hA : conjEquiv Q A.1 + (-(conjEquiv Q A.1 2 2)) • 1 = (conjV0 Q A).1 := by
      simp [conjV0, proj0, sub_eq_add_neg]
    have hB : conjEquiv Q B.1 + (-(conjEquiv Q B.1 2 2)) • 1 = (conjV0 Q B).1 := by
      simp [conjV0, proj0, sub_eq_add_neg]
    rwa [hA, hB] at h2

/-- Helpers for `2×2` matrices used in `Good5 E00` and `Good5 E01`. -/
private def outer2 (u v : Fin 2 → K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => u i * v j

private lemma card_vec2_ne_zero :
    (Finset.univ.filter fun u : Fin 2 → K => u ≠ 0).card = Fintype.card K ^ 2 - 1 := by
  have h : (Finset.univ.filter fun u : Fin 2 → K => u ≠ 0) = Finset.univ.erase (0 : Fin 2 → K) := by
    ext u; simp [ne_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

private lemma card_linIndep2_vec2 :
    (Finset.univ.filter fun p : (Fin 2 → K) × (Fin 2 → K) =>
      LinearIndependent K (![p.1, p.2] : Fin 2 → (Fin 2 → K))).card =
      (Fintype.card K ^ 2 - 1) * (Fintype.card K ^ 2 - Fintype.card K) := by
  let S := Finset.univ.filter fun p : (Fin 2 → K) × (Fin 2 → K) =>
    LinearIndependent K (![p.1, p.2] : Fin 2 → (Fin 2 → K))
  have hfib := card_eq_card_mul_of_fiber S (Finset.univ.filter fun v : Fin 2 → K => v ≠ 0)
    Prod.fst (Fintype.card K ^ 2 - Fintype.card K)
    (fun p hp => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      intro h0
      exact one_ne_zero ((Fintype.linearIndependent_iff.mp hp ![1, 0] (by simp [Fin.sum_univ_two, h0])) 0))
    (fun v1 hv1 => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1
      let L : Finset (Fin 2 → K) := Finset.univ.image (fun c : K => c • v1)
      have hL : L.card = Fintype.card K := by
        rw [Finset.card_image_of_injective _ (fun c1 c2 h =>
          sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right hv1)),
          Finset.card_univ]
      have heq : (S.filter fun p => p.1 = v1).card = (Finset.univ \ L).card := by
        apply Finset.card_bij (fun p _ => p.2)
        · intro p hp
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, L,
            Finset.mem_image] at hp ⊢
          rintro ⟨c, hc⟩
          have h01 := Fintype.linearIndependent_iff.mp hp.1 ![c, -1] (by
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hp.2, hc]; module)
          exact one_ne_zero (neg_eq_zero.mp (h01 1))
        · intro p1 hp1 p2 hp2 h2
          simp only [Finset.mem_filter] at hp1 hp2
          exact Prod.ext (hp1.2.trans hp2.2.symm) h2
        · intro v2 hv2
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, L, Finset.mem_image, not_exists] at hv2
          refine ⟨(v1, v2), ?_, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, trivial⟩
          rw [Fintype.linearIndependent_iff]; intro g hg
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
          have hg1 : g 1 = 0 := by
            by_contra h1
            apply hv2 (-(g 0 / g 1))
            have : g 1 • v2 = (-g 0) • v1 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
            symm
            calc v2 = (g 1)⁻¹ • (g 1 • v2) := (inv_smul_smul₀ h1 _).symm
              _ = (g 1)⁻¹ • ((-g 0) • v1) := by rw [this]
              _ = _ := by rw [smul_smul]; congr 1; ring
          have hg0 : g 0 = 0 := by
            simp only [hg1, zero_smul, add_zero] at hg
            exact (smul_eq_zero.mp hg).resolve_right hv1
          intro i; fin_cases i <;> assumption
      rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ L), Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, hL])
  rw [hfib, card_vec2_ne_zero]

private lemma outer2_eq_outer2_iff {u1 v1 u2 v2 : Fin 2 → K} (hu1 : u1 ≠ 0) (hv1 : v1 ≠ 0) :
    outer2 u1 v1 = outer2 u2 v2 ↔ ∃ t : K, t ≠ 0 ∧ u2 = t • u1 ∧ v2 = t⁻¹ • v1 := by
  constructor
  · intro h
    obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hu1
    obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hv1
    have hij : u1 i0 * v1 j0 = u2 i0 * v2 j0 := congrFun (congrFun h i0) j0
    have hu2i0 : u2 i0 ≠ 0 := fun h0 => mul_ne_zero hi0 hj0 (by rw [hij, h0, zero_mul])
    let t := u2 i0 / u1 i0
    have ht : t ≠ 0 := div_ne_zero hu2i0 hi0
    refine ⟨t, ht, ?_, ?_⟩
    · ext i
      have h1 : u1 i * v1 j0 = u2 i * v2 j0 := congrFun (congrFun h i) j0
      have hv2j0 : v2 j0 ≠ 0 := fun h0 => mul_ne_zero hi0 hj0 (by rw [hij, h0, mul_zero])
      have hmul : u2 i * (u1 i0 * v2 j0) = (t • u1) i * (u1 i0 * v2 j0) := by
        simp only [Pi.smul_apply, smul_eq_mul, t]
        have hcancel : u2 i0 / u1 i0 * u1 i * (u1 i0 * v2 j0) = u2 i0 * u1 i * v2 j0 := by
          have : u2 i0 / u1 i0 * u1 i * (u1 i0 * v2 j0) = (u2 i0 / u1 i0 * u1 i0) * (u1 i * v2 j0) := by ring
          rw [this, div_mul_cancel₀ _ hi0]; ring
        rw [hcancel]; linear_combination -u1 i0 * h1 + u1 i * hij
      exact mul_right_cancel₀ (mul_ne_zero hi0 hv2j0) hmul
    · ext j
      have h1 : u1 i0 * v1 j = u2 i0 * v2 j := congrFun (congrFun h i0) j
      have hmul : u2 i0 * v2 j = u2 i0 * (t⁻¹ • v1) j := by
        simp only [Pi.smul_apply, smul_eq_mul, t, inv_div]
        have hcancel : u2 i0 * (u1 i0 / u2 i0 * v1 j) = u1 i0 * v1 j := by
          have : u2 i0 * (u1 i0 / u2 i0 * v1 j) = (u2 i0 * (u1 i0 / u2 i0)) * v1 j := by ring
          rw [this, mul_div_cancel₀ _ hu2i0]
        rw [hcancel]; exact h1.symm
      exact mul_left_cancel₀ hu2i0 hmul
  · rintro ⟨t, ht, rfl, rfl⟩
    ext i j; simp [outer2]; field_simp [ht]

/-- `Good5 X` = non-commuting, non-star pairs `(A, B) ∈ V0 × V0` centralized by `X`. -/
private noncomputable def Good5 (X : Mat3 K) : Finset (V0 K × V0 K) :=
  Finset.univ.filter fun P : V0 K × V0 K =>
    P.1.1 * P.2.1 ≠ P.2.1 * P.1.1 ∧ ¬ IsStar P.1.1 P.2.1 ∧
    X * P.1.1 = P.1.1 * X ∧ X * P.2.1 = P.2.1 * X

private lemma card_good5_conj (Q : (Mat3 K)ˣ) (X : Mat3 K) :
    (Good5 (conjEquiv Q X)).card = (Good5 X).card := by
  symm
  apply Finset.card_bij (fun P _ => (conjV0 Q P.1, conjV0 Q P.2))
  · intro P hP
    rw [Good5, Finset.mem_filter] at hP ⊢
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [ne_eq, conjV0_comm_iff]; exact hP.2.1
    · dsimp only; rw [conjV0_isStar_iff]; exact hP.2.2.1
    · have h : conjEquiv Q X * conjEquiv Q P.1.1 = conjEquiv Q P.1.1 * conjEquiv Q X := by
        rw [← conjEquiv_mul, ← conjEquiv_mul, hP.2.2.2.1]
      change conjEquiv Q X * (conjEquiv Q P.1.1 - _ • 1) = (conjEquiv Q P.1.1 - _ • 1) * conjEquiv Q X
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h]
    · have h : conjEquiv Q X * conjEquiv Q P.2.1 = conjEquiv Q P.2.1 * conjEquiv Q X := by
        rw [← conjEquiv_mul, ← conjEquiv_mul, hP.2.2.2.2]
      change conjEquiv Q X * (conjEquiv Q P.2.1 - _ • 1) = (conjEquiv Q P.2.1 - _ • 1) * conjEquiv Q X
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h]
  · intro P1 _ P2 _ heq
    exact Prod.ext ((conjV0 Q).injective (congrArg Prod.fst heq))
      ((conjV0 Q).injective (congrArg Prod.snd heq))
  · intro Y hY
    rw [Good5, Finset.mem_filter] at hY
    refine ⟨((conjV0 Q).symm Y.1, (conjV0 Q).symm Y.2), ?_,
      Prod.ext ((conjV0 Q).apply_symm_apply Y.1) ((conjV0 Q).apply_symm_apply Y.2)⟩
    rw [Good5, Finset.mem_filter]
    have hY1 : conjV0 Q ((conjV0 Q).symm Y.1) = Y.1 := (conjV0 Q).apply_symm_apply Y.1
    have hY2 : conjV0 Q ((conjV0 Q).symm Y.2) = Y.2 := (conjV0 Q).apply_symm_apply Y.2
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [ne_eq, ← conjV0_comm_iff Q, hY1, hY2]; exact hY.2.1
    · dsimp only; rw [← conjV0_isStar_iff Q, hY1, hY2]; exact hY.2.2.1
    · apply (conjEquiv Q).injective
      rw [conjEquiv_mul, conjEquiv_mul]
      have hcomm := hY.2.2.2.1
      rw [← hY1] at hcomm
      change conjEquiv Q X * (conjEquiv Q ((conjV0 Q).symm Y.1).1 - _ • 1) =
        (conjEquiv Q ((conjV0 Q).symm Y.1).1 - _ • 1) * conjEquiv Q X at hcomm
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at hcomm
      apply sub_eq_zero.mp
      have h0 := sub_eq_zero.mpr hcomm
      rw [← h0]; module
    · apply (conjEquiv Q).injective
      rw [conjEquiv_mul, conjEquiv_mul]
      have hcomm := hY.2.2.2.2
      rw [← hY2] at hcomm
      change conjEquiv Q X * (conjEquiv Q ((conjV0 Q).symm Y.2).1 - _ • 1) =
        (conjEquiv Q ((conjV0 Q).symm Y.2).1 - _ • 1) * conjEquiv Q X at hcomm
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at hcomm
      apply sub_eq_zero.mp
      have h0 := sub_eq_zero.mpr hcomm
      rw [← h0]; module

/-- Equivalence between `{ A : V0 K // E3 0 0 * A = A * E3 0 0 }` and `M_2(K)`. -/
private def eE00 : { A : V0 K // E3 0 0 * A.1 = A.1 * E3 0 0 } ≃ Matrix (Fin 2) (Fin 2) K where
  toFun A := Matrix.of ![![A.1.1 1 1 - A.1.1 0 0, A.1.1 1 2], ![A.1.1 2 1, -A.1.1 0 0]]
  invFun M := ⟨⟨Matrix.of ![![-M 1 1, 0, 0], ![0, M 0 0 - M 1 1, M 0 1], ![0, M 1 0, 0]], rfl⟩,
    by ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
       fin_cases i <;> fin_cases j <;> simp [E3]⟩
  left_inv := fun ⟨⟨A, hA22⟩, hZ⟩ => by
    have h01 : A 0 1 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hZ 0) 1
    have h02 : A 0 2 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hZ 0) 2
    have h10 : A 1 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun hZ 1) 0).symm
    have h20 : A 2 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun hZ 2) 0).symm
    apply Subtype.ext; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [hA22, h01, h02, h10, h20]
  right_inv := fun M => by ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma eE00_symm_val (M : Matrix (Fin 2) (Fin 2) K) :
    (eE00.symm M).1.1 = Matrix.of ![![-M 1 1, 0, 0], ![0, M 0 0 - M 1 1, M 0 1], ![0, M 1 0, 0]] := rfl

/-- Count of `Good5 (E3 0 0)`: `(q^8 - (q^6 + q^5 - q^3)) - 2*(q + 1)*(q^2 - 1)*(q^2 - q)`. -/
private lemma card_good5_E00_rat :
    ((Good5 (E3 (K := K) 0 0)).card : ℚ) =
      ((Fintype.card K : ℚ) ^ 8 - ((Fintype.card K : ℚ) ^ 6 + (Fintype.card K : ℚ) ^ 5 -
        (Fintype.card K : ℚ) ^ 3)) -
      2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) ^ 2 - 1) *
        ((Fintype.card K : ℚ) ^ 2 - (Fintype.card K : ℚ)) := by
  let e := eE00 (K := K)
  -- Helper: `A - A 0 0 • 1` has bottom-right block `e A` and zeros in row 0 / col 0.
  have hblk : ∀ (M : Matrix (Fin 2) (Fin 2) K),
      (e.symm M).1.1 + (M 1 1) • (1 : Mat3 K) =
        Matrix.of ![![0, 0, 0], ![0, M 0 0, M 0 1], ![0, M 1 0, M 1 1]] := by
    intro M; rw [show (e.symm M).1.1 = _ from eE00_symm_val M]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hcomm_iff : ∀ M1 M2 : Matrix (Fin 2) (Fin 2) K,
      (e.symm M1).1.1 * (e.symm M2).1.1 = (e.symm M2).1.1 * (e.symm M1).1.1 ↔ M1 * M2 = M2 * M1 := by
    intro M1 M2
    have hshift : ∀ X Y : Mat3 K, ∀ c d : K, (X + c • 1) * (Y + d • 1) = (Y + d • 1) * (X + c • 1) ↔
        X * Y = Y * X := fun X Y c d => by
      constructor <;> intro h
      · apply sub_eq_zero.mp
        have h0 := sub_eq_zero.mpr h
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at h0
        rw [← h0]; module
      · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]; module
    rw [← hshift _ _ (M1 1 1) (M2 1 1), hblk M1, hblk M2]
    constructor
    · intro h; ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
      have h' := congrFun (congrFun h i.succ) j.succ
      simp only [Matrix.mul_apply, Fin.sum_univ_three] at h'
      fin_cases i <;> fin_cases j <;> simpa using h'
    · intro h; ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 0
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 1
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 1) 0
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 1) 1
  let IsColStar2 (M1 M2 : Matrix (Fin 2) (Fin 2) K) : Prop :=
    ∃ u v1 v2 : Fin 2 → K, u ≠ 0 ∧ LinearIndependent K (![v1, v2] : Fin 2 → (Fin 2 → K)) ∧
      M1 = outer2 u v1 ∧ M2 = outer2 u v2
  let IsRowStar2 (M1 M2 : Matrix (Fin 2) (Fin 2) K) : Prop := IsColStar2 M1ᵀ M2ᵀ
  have hcol_iff : ∀ M1 M2 : Matrix (Fin 2) (Fin 2) K, M1 * M2 ≠ M2 * M1 →
      (IsColStar (e.symm M1).1.1 (e.symm M2).1.1 ↔ IsColStar2 M1 M2) := by
    intro M1 M2 hnc
    constructor
    · rintro ⟨u, v1, v2, hu, hli, ⟨l1, h1⟩, ⟨l2, h2⟩⟩
      have hl1 : l1 = -M1 1 1 := by
        by_contra hne
        have h1' : Matrix.of ![![-M1 1 1, 0, 0], ![0, M1 0 0 - M1 1 1, M1 0 1], ![0, M1 1 0, 0]] - l1 • 1 =
            outer3 u v1 := by rwa [← eE00_symm_val M1]
        have h00 : outer3 u v1 0 0 ≠ 0 := by
          have := congrFun (congrFun h1' 0) 0
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
            Matrix.of_apply, Matrix.cons_val_zero] at this
          intro h0; rw [h0] at this; exact hne (by linear_combination -this)
        have hu0 : u 0 ≠ 0 := fun h0 => h00 (by simp [outer3, h0])
        have hv10 : v1 0 ≠ 0 := fun h0 => h00 (by simp [outer3, h0])
        have hu1 : u 1 = 0 := by
          have := congrFun (congrFun h1' 1) 0
          simp [outer3] at this; exact this.resolve_right hv10
        have hu2 : u 2 = 0 := by
          have := congrFun (congrFun h1' 2) 0
          simp [outer3] at this; exact this.resolve_right hv10
        have hl10 : l1 = 0 := by have := congrFun (congrFun h1' 2) 2; simp [outer3, hu2] at this; exact this
        have hM1_sc : M1 = M1 1 1 • 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
          · have := congrFun (congrFun h1' 1) 1; simp [outer3, hu1, hl10] at this; linear_combination this
          · have := congrFun (congrFun h1' 1) 2; simp [outer3, hu1] at this; exact this
          · have := congrFun (congrFun h1' 2) 1; simp [outer3, hu2] at this; exact this
        exact hnc (by rw [hM1_sc]; simp [smul_mul_assoc, mul_smul_comm])
      have hl2 : l2 = -M2 1 1 := by
        by_contra hne
        have h2' : Matrix.of ![![-M2 1 1, 0, 0], ![0, M2 0 0 - M2 1 1, M2 0 1], ![0, M2 1 0, 0]] - l2 • 1 =
            outer3 u v2 := by rwa [← eE00_symm_val M2]
        have h00 : outer3 u v2 0 0 ≠ 0 := by
          have := congrFun (congrFun h2' 0) 0
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
            Matrix.of_apply, Matrix.cons_val_zero] at this
          intro h0; rw [h0] at this; exact hne (by linear_combination -this)
        have hu0 : u 0 ≠ 0 := fun h0 => h00 (by simp [outer3, h0])
        have hv20 : v2 0 ≠ 0 := fun h0 => h00 (by simp [outer3, h0])
        have hu1 : u 1 = 0 := by
          have := congrFun (congrFun h2' 1) 0; simp [outer3] at this; exact this.resolve_right hv20
        have hu2 : u 2 = 0 := by
          have := congrFun (congrFun h2' 2) 0; simp [outer3] at this; exact this.resolve_right hv20
        have hl20 : l2 = 0 := by have := congrFun (congrFun h2' 2) 2; simp [outer3, hu2] at this; exact this
        have hM2_sc : M2 = M2 1 1 • 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
          · have := congrFun (congrFun h2' 1) 1; simp [outer3, hu1, hl20] at this; linear_combination this
          · have := congrFun (congrFun h2' 1) 2; simp [outer3, hu1] at this; exact this
          · have := congrFun (congrFun h2' 2) 1; simp [outer3, hu2] at this; exact this
        exact hnc (by rw [hM2_sc]; simp [smul_mul_assoc, mul_smul_comm])
      rw [hl1, neg_smul, sub_neg_eq_add, hblk M1] at h1
      rw [hl2, neg_smul, sub_neg_eq_add, hblk M2] at h2
      let u' : Fin 2 → K := ![u 1, u 2]
      let v1' : Fin 2 → K := ![v1 1, v1 2]
      let v2' : Fin 2 → K := ![v2 1, v2 2]
      have hM1 : M1 = outer2 u' v1' := by
        ext i j; have hij := congrFun (congrFun h1 i.succ) j.succ
        fin_cases i <;> fin_cases j <;> simpa [outer2, outer3, u', v1'] using hij
      have hM2 : M2 = outer2 u' v2' := by
        ext i j; have hij := congrFun (congrFun h2 i.succ) j.succ
        fin_cases i <;> fin_cases j <;> simpa [outer2, outer3, u', v2'] using hij
      have hu' : u' ≠ 0 := fun h0 => hnc (by
        have hM10 : M1 = 0 := by rw [hM1, h0]; ext i j; simp [outer2]
        rw [hM10]; simp)
      have hli' : LinearIndependent K (![v1', v2'] : Fin 2 → (Fin 2 → K)) := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
        have hMcomb : g 0 • M1 + g 1 • M2 = 0 := by
          rw [hM1, hM2]; ext i j
          have hj := congrFun hg j
          simp only [Matrix.add_apply, Matrix.smul_apply, outer2, Matrix.of_apply, smul_eq_mul,
            Matrix.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hj ⊢
          linear_combination u' i * hj
        by_contra hnz; push Not at hnz
        obtain ⟨k, hk⟩ := hnz
        fin_cases k
        · have hM1_eq : M1 = (-(g 1 / g 0)) • M2 := by
            have : g 0 • M1 = (-g 1) • M2 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hMcomb
            calc M1 = (g 0)⁻¹ • (g 0 • M1) := (inv_smul_smul₀ hk _).symm
              _ = (g 0)⁻¹ • ((-g 1) • M2) := by rw [this]
              _ = _ := by rw [smul_smul]; congr 1; ring
          exact hnc (by rw [hM1_eq]; simp [smul_mul_assoc, mul_smul_comm])
        · have hM2_eq : M2 = (-(g 0 / g 1)) • M1 := by
            have : g 1 • M2 = (-g 0) • M1 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hMcomb
            calc M2 = (g 1)⁻¹ • (g 1 • M2) := (inv_smul_smul₀ hk _).symm
              _ = (g 1)⁻¹ • ((-g 0) • M1) := by rw [this]
              _ = _ := by rw [smul_smul]; congr 1; ring
          exact hnc (by rw [hM2_eq]; simp [smul_mul_assoc, mul_smul_comm])
      exact ⟨u', v1', v2', hu', hli', hM1, hM2⟩
    · rintro ⟨u, v1, v2, hu, hli, rfl, rfl⟩
      refine ⟨![0, u 0, u 1], ![0, v1 0, v1 1], ![0, v2 0, v2 1], ?_, ?_,
        ⟨-outer2 u v1 1 1, ?_⟩, ⟨-outer2 u v2 1 1, ?_⟩⟩
      · intro h0; apply hu; ext i; fin_cases i
        · exact congrFun h0 1
        · exact congrFun h0 2
      · rw [Fintype.linearIndependent_iff] at hli ⊢; intro g hg
        apply hli g; ext j; fin_cases j
        · simpa [Fin.sum_univ_two] using congrFun hg 1
        · simpa [Fin.sum_univ_two] using congrFun hg 2
      · rw [neg_smul, sub_neg_eq_add, hblk]; ext i j; fin_cases i <;> fin_cases j <;> simp [outer2, outer3]
      · rw [neg_smul, sub_neg_eq_add, hblk]; ext i j; fin_cases i <;> fin_cases j <;> simp [outer2, outer3]
  have hrow_iff : ∀ M1 M2 : Matrix (Fin 2) (Fin 2) K, M1 * M2 ≠ M2 * M1 →
      (IsRowStar (e.symm M1).1.1 (e.symm M2).1.1 ↔ IsRowStar2 M1 M2) := by
    intro M1 M2 hnc
    have hncT : M1ᵀ * M2ᵀ ≠ M2ᵀ * M1ᵀ := fun h => hnc (by
      have := congrArg Matrix.transpose h; simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at this
      exact this.symm)
    have hT : ∀ M : Matrix (Fin 2) (Fin 2) K, (e.symm M).1.1ᵀ = (e.symm Mᵀ).1.1 := by
      intro M; rw [show (e.symm M).1.1 = _ from eE00_symm_val M, show (e.symm Mᵀ).1.1 = _ from eE00_symm_val Mᵀ]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [IsRowStar, hT M1, hT M2]
    exact hcol_iff M1ᵀ M2ᵀ hncT
  -- Transfer `Good5 (E3 0 0)` to `M_2(K) × M_2(K)` via `e`!
  let G2 := Finset.univ.filter fun P : Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K =>
    P.1 * P.2 ≠ P.2 * P.1 ∧ ¬ IsColStar2 P.1 P.2 ∧ ¬ IsRowStar2 P.1 P.2
  have hG_eq : (Good5 (E3 (K := K) 0 0)).card = G2.card := by
    symm
    apply Finset.card_bij (fun P _ => ((e.symm P.1).1, (e.symm P.2).1))
    · intro P hP
      simp only [G2, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      rw [Good5, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_, (e.symm P.1).2, (e.symm P.2).2⟩
      · dsimp only; rw [ne_eq, hcomm_iff]; exact hP.1
      · rintro (hc | hr)
        · exact hP.2.1 ((hcol_iff P.1 P.2 hP.1).mp hc)
        · exact hP.2.2 ((hrow_iff P.1 P.2 hP.1).mp hr)
    · intro P1 _ P2 _ heq
      exact Prod.ext (e.symm.injective (Subtype.ext (congrArg Prod.fst heq)))
        (e.symm.injective (Subtype.ext (congrArg Prod.snd heq)))
    · intro X hX
      rw [Good5, Finset.mem_filter] at hX
      let M1 := e ⟨X.1, hX.2.2.2.1⟩; let M2 := e ⟨X.2, hX.2.2.2.2⟩
      have he1 : (e.symm M1).1 = X.1 := congrArg Subtype.val (e.symm_apply_apply ⟨X.1, hX.2.2.2.1⟩)
      have he2 : (e.symm M2).1 = X.2 := congrArg Subtype.val (e.symm_apply_apply ⟨X.2, hX.2.2.2.2⟩)
      have hnc : M1 * M2 ≠ M2 * M1 := by rw [ne_eq, ← hcomm_iff, he1, he2]; exact hX.2.1
      refine ⟨(M1, M2), ?_, Prod.ext he1 he2⟩
      simp only [G2, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hnc,
        fun hc => hX.2.2.1 (Or.inl (by rw [← he1, ← he2]; exact (hcol_iff M1 M2 hnc).mpr hc)),
        fun hr => hX.2.2.1 (Or.inr (by rw [← he1, ← he2]; exact (hrow_iff M1 M2 hnc).mpr hr))⟩
  -- Count `Comm2`, `ColStar2`, `RowStar2` in `M_2(K) × M_2(K)`!
  let Comm2 := Finset.univ.filter fun P : Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K =>
    P.1 * P.2 = P.2 * P.1
  let CS2 := Finset.univ.filter fun P : Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K =>
    IsColStar2 P.1 P.2
  let RS2 := Finset.univ.filter fun P : Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K =>
    IsRowStar2 P.1 P.2
  -- Every `ColStar2` pair in `M_2(K)` is NON-commuting (since `v1, v2` lin indep in `K²` can't both be `⊥ u`)!
  have hCS2_nc : ∀ P ∈ CS2, P.1 * P.2 ≠ P.2 * P.1 := by
    rintro ⟨A, B⟩ hP hcomm
    simp only [CS2, Finset.mem_filter, Finset.mem_univ, true_and] at hP
    obtain ⟨u, v1, v2, hu, hli, rfl, rfl⟩ := hP
    have hmul : ∀ a b c d : Fin 2 → K, outer2 a b * outer2 c d = (dotProduct b c) • outer2 a d := by
      intro a b c d; ext i j; simp [outer2, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]; ring
    rw [hmul, hmul] at hcomm
    obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hu
    have hrow : dotProduct v1 u • v2 - dotProduct v2 u • v1 = 0 := by
      ext j
      have hij := congrFun (congrFun hcomm i0) j
      simp only [Matrix.smul_apply, outer2, Matrix.of_apply, smul_eq_mul] at hij
      have : u i0 * (dotProduct v1 u * v2 j - dotProduct v2 u * v1 j) = 0 := by linear_combination hij
      simpa using (mul_eq_zero.mp this).resolve_left hi0
    have h01 := Fintype.linearIndependent_iff.mp hli ![-(dotProduct v2 u), dotProduct v1 u] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [← hrow]; module)
    have hd1 : dotProduct v1 u = 0 := h01 1
    have hd2 : dotProduct v2 u = 0 := neg_eq_zero.mp (h01 0)
    -- `v1, v2 ∈ u^⊥` in `K²` are linearly dependent (`![v2 0, -v1 0]` or `![v2 1, -v1 1]`):
    have hdet : v1 0 * v2 1 - v1 1 * v2 0 = 0 := by
      simp only [dotProduct, Fin.sum_univ_two] at hd1 hd2
      by_cases hu0 : u 0 ≠ 0
      · have : u 0 * (v1 0 * v2 1 - v1 1 * v2 0) = 0 := by linear_combination v2 1 * hd1 - v1 1 * hd2
        exact (mul_eq_zero.mp this).resolve_left hu0
      · push Not at hu0
        have hu1 : u 1 ≠ 0 := fun h1 => hu (by ext i; fin_cases i <;> assumption)
        have : u 1 * (v1 0 * v2 1 - v1 1 * v2 0) = 0 := by linear_combination v1 0 * hd2 - v2 0 * hd1
        exact (mul_eq_zero.mp this).resolve_left hu1
    have hdep2 : ∀ a b : K, a • v1 + b • v2 = 0 → a = 0 ∧ b = 0 := fun a b h => by
      have h01' := Fintype.linearIndependent_iff.mp hli ![a, b] (by simpa [Fin.sum_univ_two] using h)
      exact ⟨h01' 0, h01' 1⟩
    by_cases hv10 : v1 0 ≠ 0
    · have h0 := (hdep2 (v2 0) (-v1 0) (by
        ext j; fin_cases j <;> simp
        · ring
        · linear_combination -hdet)).2
      exact hv10 (neg_eq_zero.mp h0)
    · push Not at hv10
      have hv11 : v1 1 ≠ 0 := fun h1 => one_ne_zero
        ((Fintype.linearIndependent_iff.mp hli ![1, 0] (by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, zero_smul, add_zero]
          ext j; fin_cases j <;> assumption)) 0)
      have h0 := (hdep2 (v2 1) (-v1 1) (by
        ext j; fin_cases j
        · simp [hv10] at hdet ⊢; exact hdet
        · simp; ring)).2
      exact hv11 (neg_eq_zero.mp h0)
  have hRS2_nc : ∀ P ∈ RS2, P.1 * P.2 ≠ P.2 * P.1 := by
    intro P hP hcomm
    have hT : (P.1ᵀ, P.2ᵀ) ∈ CS2 := by simpa [CS2, RS2, IsRowStar2] using hP
    exact hCS2_nc _ hT (by rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hcomm])
  have hCS2_disj_RS2 : Disjoint CS2 RS2 := by
    rw [Finset.disjoint_left]; rintro ⟨M1, M2⟩ hC hR
    simp only [CS2, RS2, IsRowStar2, Finset.mem_filter, Finset.mem_univ, true_and] at hC hR
    obtain ⟨u, v1, v2, hu, hliv, rfl, rfl⟩ := hC
    obtain ⟨w, u1, u2, hw, -, hT1, hT2⟩ := hR
    have h1 : outer2 u v1 = outer2 u1 w := by
      have := congrArg Matrix.transpose hT1; rw [Matrix.transpose_transpose] at this
      rw [this]; ext i j; simp [outer2, mul_comm]
    have h2 : outer2 u v2 = outer2 u2 w := by
      have := congrArg Matrix.transpose hT2; rw [Matrix.transpose_transpose] at this
      rw [this]; ext i j; simp [outer2, mul_comm]
    have hv1 : v1 ≠ 0 := fun h0 => one_ne_zero
      ((Fintype.linearIndependent_iff.mp hliv ![1, 0] (by simp [Fin.sum_univ_two, h0])) 0)
    have hv2 : v2 ≠ 0 := fun h0 => one_ne_zero
      ((Fintype.linearIndependent_iff.mp hliv ![0, 1] (by simp [Fin.sum_univ_two, h0])) 1)
    obtain ⟨t1, ht1, -, hw1⟩ := (outer2_eq_outer2_iff hu hv1).mp h1
    obtain ⟨t2, ht2, -, hw2⟩ := (outer2_eq_outer2_iff hu hv2).mp h2
    have h01 := Fintype.linearIndependent_iff.mp hliv ![t1⁻¹, -(t2⁻¹)] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul,
        ← hw1, ← hw2, add_neg_cancel])
    exact inv_ne_zero ht1 (h01 0)
  have hpart : (Finset.univ : Finset (Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K)).card =
      G2.card + Comm2.card + CS2.card + RS2.card := by
    have hunion : (Finset.univ : Finset (Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K)) =
        G2 ∪ (Comm2 ∪ (CS2 ∪ RS2)) := by
      ext P
      simp only [G2, Comm2, CS2, RS2, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      by_cases hc : P.1 * P.2 = P.2 * P.1
      · exact Or.inr (Or.inl hc)
      by_cases hcs : IsColStar2 P.1 P.2
      · exact Or.inr (Or.inr (Or.inl hcs))
      by_cases hrs : IsRowStar2 P.1 P.2
      · exact Or.inr (Or.inr (Or.inr hrs))
      exact Or.inl ⟨hc, hcs, hrs⟩
    have hd1 : Disjoint G2 (Comm2 ∪ (CS2 ∪ RS2)) := by
      rw [Finset.disjoint_left]; intro P hG hO
      simp only [G2, Comm2, CS2, RS2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hG hO
      rcases hO with h1 | h2 | h3
      · exact hG.1 h1
      · exact hG.2.1 h2
      · exact hG.2.2 h3
    have hd2 : Disjoint Comm2 (CS2 ∪ RS2) := by
      rw [Finset.disjoint_left]; intro P hC hS
      simp only [Comm2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hC hS
      rcases hS with h1 | h2
      · exact hCS2_nc P h1 hC
      · exact hRS2_nc P h2 hC
    rw [hunion, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hCS2_disj_RS2]
    ring
  -- Count `Comm2.card = q^6 + q^5 - q^3` via `mat2_comm_eq_span`!
  have hComm2 : (Comm2.card : ℚ) =
      (Fintype.card K : ℚ) ^ 6 + (Fintype.card K : ℚ) ^ 5 - (Fintype.card K : ℚ) ^ 3 := by
    let Sc : Finset (Matrix (Fin 2) (Fin 2) K) := Finset.univ.image (fun c : K => c • (1 : Matrix (Fin 2) (Fin 2) K))
    have hSc : Sc.card = Fintype.card K := by
      rw [Finset.card_image_of_injective _ (fun c1 c2 h => by
        have := congrFun (congrFun h 0) 0; simpa using this), Finset.card_univ]
    have hmat2_card : Fintype.card (Matrix (Fin 2) (Fin 2) K) = Fintype.card K ^ 4 := by
      rw [show Fintype.card (Matrix (Fin 2) (Fin 2) K) = Fintype.card (Fin 2 → Fin 2 → K) from rfl]
      simp [Fintype.card_fun, ← pow_mul]
    have hsum : Comm2.card = Sc.card * Fintype.card K ^ 4 + (Finset.univ \ Sc).card * Fintype.card K ^ 2 := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      have hu : (Finset.univ : Finset (Matrix (Fin 2) (Fin 2) K)) = Sc ∪ (Finset.univ \ Sc) :=
        (Finset.union_sdiff_of_subset (Finset.subset_univ Sc)).symm
      conv_lhs => rw [hu]
      rw [Finset.sum_union Finset.disjoint_sdiff]
      congr 1
      · rw [Finset.sum_congr rfl (g := fun _ => Fintype.card K ^ 4) (fun M hM => by
          simp only [Sc, Finset.mem_image, Finset.mem_univ, true_and] at hM
          obtain ⟨c, rfl⟩ := hM
          have heq : (Comm2.filter fun P => P.1 = c • 1).card = (Finset.univ : Finset (Matrix (Fin 2) (Fin 2) K)).card := by
            apply Finset.card_bij (fun P _ => P.2)
            · intro _ _; exact Finset.mem_univ _
            · intro P1 h1 P2 h2 h2eq; simp only [Finset.mem_filter] at h1 h2; exact Prod.ext (h1.2.trans h2.2.symm) h2eq
            · intro N _; exact ⟨(c • 1, N), by simp [Comm2, smul_mul_assoc, mul_smul_comm], rfl⟩
          rw [heq, Finset.card_univ, hmat2_card]), Finset.sum_const, smul_eq_mul]
      · rw [Finset.sum_congr rfl (fun M hM => by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Sc, Finset.mem_image, not_exists] at hM
          have hnsc : ∀ c : K, M ≠ c • 1 := fun c hc => hM c hc.symm
          have heq : (Comm2.filter fun P => P.1 = M).card = (Finset.univ : Finset (K × K)).card := by
            symm
            apply Finset.card_bij (fun ab _ => (M, ab.1 • 1 + ab.2 • M))
            · intro ab _
              simp only [Comm2, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul], trivial⟩
            · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
              have h2 : a1 • (1 : Matrix (Fin 2) (Fin 2) K) + b1 • M = a2 • 1 + b2 • M :=
                congrArg Prod.snd h
              have hb : b1 = b2 := by
                by_contra hne
                apply hnsc ((a2 - a1) / (b1 - b2))
                have hdiff : (b1 - b2) • M = (a2 - a1) • (1 : Matrix (Fin 2) (Fin 2) K) := by
                  have hsub := sub_eq_zero.mpr h2
                  have h0 : (b1 - b2) • M - (a2 - a1) • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
                    rw [← hsub]; module
                  exact sub_eq_zero.mp h0
                calc M = (b1 - b2)⁻¹ • ((b1 - b2) • M) := (inv_smul_smul₀ (sub_ne_zero.mpr hne) _).symm
                  _ = (b1 - b2)⁻¹ • ((a2 - a1) • (1 : Matrix (Fin 2) (Fin 2) K)) := by rw [hdiff]
                  _ = _ := by rw [smul_smul]; congr 1; ring
              have ha : a1 = a2 := by
                rw [hb] at h2
                have := congrFun (congrFun h2 0) 0; simp at this; linear_combination this
              exact Prod.ext ha hb
            · rintro ⟨M', N⟩ hP
              simp only [Comm2, Finset.mem_filter, Finset.mem_univ, true_and] at hP
              obtain ⟨hcomm, rfl⟩ := hP
              obtain ⟨α, β, rfl⟩ := mat2_comm_eq_span hnsc hcomm
              exact ⟨(α, β), Finset.mem_univ _, rfl⟩
          rw [heq, Finset.card_univ, Fintype.card_prod, ← sq]), Finset.sum_const, smul_eq_mul]
    have hdiff : (Finset.univ \ Sc).card = Fintype.card K ^ 4 - Fintype.card K := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ Sc), Finset.card_univ, hmat2_card, hSc]
    rw [hSc, hdiff] at hsum
    have h1 : 1 ≤ Fintype.card K := by have := two_le_card_field (K := K); omega
    have h4q : Fintype.card K ≤ Fintype.card K ^ 4 :=
      le_trans (by simp) (Nat.pow_le_pow_right h1 (show 1 ≤ 4 by omega))
    have hq := congrArg (fun n : ℕ => (n : ℚ)) hsum
    push_cast [Nat.cast_sub h4q] at hq
    linear_combination hq
  -- Count `CS2.card = (q + 1)(q^2 - 1)(q^2 - q)` and `RS2.card = CS2.card`!
  have hCS2 : (CS2.card : ℚ) =
      ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) ^ 2 - 1) *
        ((Fintype.card K : ℚ) ^ 2 - (Fintype.card K : ℚ)) := by
    let S : Finset ((Fin 2 → K) × ((Fin 2 → K) × (Fin 2 → K))) :=
      (Finset.univ.filter fun u : Fin 2 → K => u ≠ 0) ×ˢ
      (Finset.univ.filter fun p : (Fin 2 → K) × (Fin 2 → K) =>
        LinearIndependent K (![p.1, p.2] : Fin 2 → (Fin 2 → K)))
    have hS : S.card = (Fintype.card K ^ 2 - 1) *
        ((Fintype.card K ^ 2 - 1) * (Fintype.card K ^ 2 - Fintype.card K)) := by
      rw [Finset.card_product, card_vec2_ne_zero, card_linIndep2_vec2]
    have hfib := card_eq_card_mul_of_fiber S CS2
      (fun q => (outer2 q.1 q.2.1, outer2 q.1 q.2.2)) (Fintype.card K - 1)
      (fun q hq => by
        simp only [S, CS2, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨q.1, q.2.1, q.2.2, hq.1, hq.2, rfl, rfl⟩)
      (fun P hP => by
        simp only [CS2, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        obtain ⟨u, v1, v2, hu, hli, hP1, hP2⟩ := hP
        have hv1 : v1 ≠ 0 := fun h0 => one_ne_zero
          ((Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [Fin.sum_univ_two, h0])) 0)
        have hv2 : v2 ≠ 0 := fun h0 => one_ne_zero
          ((Fintype.linearIndependent_iff.mp hli ![0, 1] (by simp [Fin.sum_univ_two, h0])) 1)
        symm
        have hdom : ((Finset.univ : Finset K).erase 0).card = Fintype.card K - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        rw [← hdom]
        apply Finset.card_bij (fun t _ => (t • u, (t⁻¹ • v1, t⁻¹ • v2)))
        · intro t ht
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          refine ⟨⟨smul_ne_zero ht hu, ?_⟩, Prod.ext ?_ ?_⟩
          · rw [Fintype.linearIndependent_iff] at hli ⊢; intro g hg
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
            have h01 := hli ![g 0 * t⁻¹, g 1 * t⁻¹] (by
              simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [← hg]; module)
            intro i; fin_cases i
            · exact (mul_eq_zero.mp (h01 0)).resolve_right (inv_ne_zero ht)
            · exact (mul_eq_zero.mp (h01 1)).resolve_right (inv_ne_zero ht)
          · change outer2 (t • u) (t⁻¹ • v1) = P.1
            rw [hP1]; exact ((outer2_eq_outer2_iff hu hv1).mpr ⟨t, ht, rfl, rfl⟩).symm
          · change outer2 (t • u) (t⁻¹ • v2) = P.2
            rw [hP2]; exact ((outer2_eq_outer2_iff hu hv2).mpr ⟨t, ht, rfl, rfl⟩).symm
        · intro t1 _ t2 _ heq
          have h : t1 • u = t2 • u := congrArg Prod.fst heq
          exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right hu)
        · rintro ⟨u', v1', v2'⟩ hq
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
          have h1 : outer2 u' v1' = outer2 u v1 := (congrArg Prod.fst hq.2).trans hP1
          have h2 : outer2 u' v2' = outer2 u v2 := (congrArg Prod.snd hq.2).trans hP2
          obtain ⟨t1, ht1, hu1, hv1'⟩ := (outer2_eq_outer2_iff hu hv1).mp h1.symm
          obtain ⟨t2, ht2, hu2, hv2'⟩ := (outer2_eq_outer2_iff hu hv2).mp h2.symm
          have ht12 : t1 = t2 := sub_eq_zero.mp
            ((smul_eq_zero.mp (by rw [sub_smul, ← hu1, ← hu2, sub_self])).resolve_right hu)
          refine ⟨t1, by simp [ht1], Prod.ext hu1.symm (Prod.ext hv1'.symm (by rw [ht12, hv2']))⟩)
    rw [hS] at hfib
    have h1 : 1 ≤ Fintype.card K := by have := two_le_card_field (K := K); omega
    have h2 : 1 ≤ Fintype.card K ^ 2 := Nat.one_le_pow 2 _ h1
    have h2q : Fintype.card K ≤ Fintype.card K ^ 2 :=
      le_trans (by simp) (Nat.pow_le_pow_right h1 (show 1 ≤ 2 by omega))
    have hrat : ((Fintype.card K : ℚ) ^ 2 - 1) *
        (((Fintype.card K : ℚ) ^ 2 - 1) * ((Fintype.card K : ℚ) ^ 2 - (Fintype.card K : ℚ))) =
        (CS2.card : ℚ) * ((Fintype.card K : ℚ) - 1) := by
      have := congrArg (fun n : ℕ => (n : ℚ)) hfib
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h2q] at this
      exact this
    apply mul_right_cancel₀ (card_sub_one_ne_zero (K := K))
    linear_combination -hrat
  have hRS2 : RS2.card = CS2.card := by
    apply Finset.card_bij (fun P _ => (P.1ᵀ, P.2ᵀ))
    · intro P hP; simp only [CS2, RS2, IsRowStar2, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢; exact hP
    · intro P1 _ P2 _ heq
      exact Prod.ext (Matrix.transpose_injective (congrArg Prod.fst heq))
        (Matrix.transpose_injective (congrArg Prod.snd heq))
    · intro Y hY
      refine ⟨(Y.1ᵀ, Y.2ᵀ), ?_, Prod.ext (Matrix.transpose_transpose _) (Matrix.transpose_transpose _)⟩
      simp only [CS2, RS2, IsRowStar2, Finset.mem_filter, Finset.mem_univ, true_and,
        Matrix.transpose_transpose] at hY ⊢
      exact hY
  have huniv : (Finset.univ : Finset (Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K)).card =
      Fintype.card K ^ 8 := by
    rw [Finset.card_univ, Fintype.card_prod,
      show Fintype.card (Matrix (Fin 2) (Fin 2) K) = Fintype.card (Fin 2 → Fin 2 → K) from rfl]
    simp [Fintype.card_fun]; ring
  rw [huniv, hRS2] at hpart
  have hpartQ : (Fintype.card K : ℚ) ^ 8 = (G2.card : ℚ) + (Comm2.card : ℚ) + (CS2.card : ℚ) + (CS2.card : ℚ) := by
    exact_mod_cast hpart
  rw [hG_eq]
  linear_combination -hpartQ - hComm2 - 2 * hCS2

/-- Equivalence between `{ A : V0 K // E3 0 1 * A = A * E3 0 1 }` and `M_2(K)`. -/
private def eE01 : { A : V0 K // E3 0 1 * A.1 = A.1 * E3 0 1 } ≃ Matrix (Fin 2) (Fin 2) K where
  toFun A := Matrix.of ![![A.1.1 0 1, A.1.1 0 2], ![A.1.1 2 1, -A.1.1 0 0]]
  invFun M := ⟨⟨Matrix.of ![![-M 1 1, M 0 0, M 0 1], ![0, -M 1 1, 0], ![0, M 1 0, 0]], rfl⟩,
    by ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
       fin_cases i <;> fin_cases j <;> simp [E3]⟩
  left_inv := fun ⟨⟨A, hA22⟩, hZ⟩ => by
    have h10 : A 1 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hZ 0) 0
    have h11 : A 1 1 = A 0 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hZ 0) 1
    have h12 : A 1 2 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hZ 0) 2
    have h20 : A 2 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun hZ 2) 1).symm
    apply Subtype.ext; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [hA22, h10, h11, h12, h20]
  right_inv := fun M => by ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma eE01_symm_val (M : Matrix (Fin 2) (Fin 2) K) :
    (eE01.symm M).1.1 = Matrix.of ![![-M 1 1, M 0 0, M 0 1], ![0, -M 1 1, 0], ![0, M 1 0, 0]] := rfl

/-- Count of `Good5 (E3 0 1)`: `(q^8 - (q^6 + q^5 - q^3)) - 2*q*(q^2 - 1)*(q^2 - q)`. -/
private lemma card_good5_E01_rat :
    ((Good5 (E3 (K := K) 0 1)).card : ℚ) =
      ((Fintype.card K : ℚ) ^ 8 - ((Fintype.card K : ℚ) ^ 6 + (Fintype.card K : ℚ) ^ 5 -
        (Fintype.card K : ℚ) ^ 3)) -
      2 * (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) ^ 2 - 1) *
        ((Fintype.card K : ℚ) ^ 2 - (Fintype.card K : ℚ)) := by
  let e := eE01 (K := K)
  have hblk : ∀ (M : Matrix (Fin 2) (Fin 2) K),
      (e.symm M).1.1 + (M 1 1) • (1 : Mat3 K) =
        Matrix.of ![![0, M 0 0, M 0 1], ![0, 0, 0], ![0, M 1 0, M 1 1]] := by
    intro M; rw [show (e.symm M).1.1 = _ from eE01_symm_val M]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  -- Commutation in `Z1(E01)` ↔ `vec3(M1 0 1, M1 1 0, M1 1 1)` and `vec3(M2 0 1, M2 1 0, M2 1 1)` are linearly dependent!
  let tail3 (M : Matrix (Fin 2) (Fin 2) K) : Vec3 K := ![M 0 1, M 1 0, M 1 1]
  have hcomm_iff : ∀ M1 M2 : Matrix (Fin 2) (Fin 2) K,
      (e.symm M1).1.1 * (e.symm M2).1.1 = (e.symm M2).1.1 * (e.symm M1).1.1 ↔
        ¬ LinearIndependent K (![tail3 M1, tail3 M2] : Fin 2 → Vec3 K) := by
    intro M1 M2
    have hshift : ∀ X Y : Mat3 K, ∀ c d : K, (X + c • 1) * (Y + d • 1) = (Y + d • 1) * (X + c • 1) ↔
        X * Y = Y * X := fun X Y c d => by
      constructor <;> intro h
      · apply sub_eq_zero.mp
        have h0 := sub_eq_zero.mpr h
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at h0
        rw [← h0]; module
      · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]; module
    rw [← hshift _ _ (M1 1 1) (M2 1 1), hblk M1, hblk M2]
    have hminors : (Matrix.of ![![0, M1 0 0, M1 0 1], ![0, 0, 0], ![0, M1 1 0, M1 1 1]] *
        Matrix.of ![![0, M2 0 0, M2 0 1], ![0, 0, 0], ![0, M2 1 0, M2 1 1]] =
        Matrix.of ![![0, M2 0 0, M2 0 1], ![0, 0, 0], ![0, M2 1 0, M2 1 1]] *
        Matrix.of ![![0, M1 0 0, M1 0 1], ![0, 0, 0], ![0, M1 1 0, M1 1 1]]) ↔
        (M1 0 1 * M2 1 0 = M2 0 1 * M1 1 0 ∧
         M1 0 1 * M2 1 1 = M2 0 1 * M1 1 1 ∧
         M1 1 0 * M2 1 1 = M2 1 0 * M1 1 1) := by
      constructor
      · intro h
        refine ⟨?_, ?_, ?_⟩
        · have := congrFun (congrFun h 0) 1; simp [Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
        · have := congrFun (congrFun h 0) 2; simp [Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
        · have := congrFun (congrFun h 2) 1; simp [Matrix.mul_apply, Fin.sum_univ_three] at this; linear_combination -this
      · rintro ⟨h1, h2, h3⟩
        ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> simp
        · exact h1
        · exact h2
        · linear_combination -h3
        · ring
    rw [hminors]
    constructor
    · rintro ⟨h1, h2, h3⟩ hli
      by_cases hz : tail3 M1 = 0
      · exact one_ne_zero ((Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [Fin.sum_univ_two, hz])) 0)
      · obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hz
        have hdep : tail3 M2 i0 • tail3 M1 + (-(tail3 M1 i0)) • tail3 M2 = 0 := by
          ext j; fin_cases i0 <;> fin_cases j <;> simp [tail3]
          · ring
          · linear_combination -h1
          · linear_combination -h2
          · linear_combination h1
          · ring
          · linear_combination -h3
          · linear_combination h2
          · linear_combination h3
          · ring
        have h01 := Fintype.linearIndependent_iff.mp hli ![tail3 M2 i0, -(tail3 M1 i0)] (by
          simpa [Fin.sum_univ_two] using hdep)
        exact hi0 (neg_eq_zero.mp (h01 1))
    · intro hdep
      rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
      obtain ⟨g, hg, i, hi⟩ := hdep
      have he0 := congrFun hg 0; have he1 := congrFun hg 1; have he2 := congrFun hg 2
      simp [Fin.sum_univ_two, tail3] at he0 he1 he2
      by_cases hg0 : g 0 ≠ 0
      · refine ⟨?_, ?_, ?_⟩
        · have : g 0 * (M1 0 1 * M2 1 0 - M2 0 1 * M1 1 0) = 0 := by linear_combination M2 1 0 * he0 - M2 0 1 * he1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hg0)
        · have : g 0 * (M1 0 1 * M2 1 1 - M2 0 1 * M1 1 1) = 0 := by linear_combination M2 1 1 * he0 - M2 0 1 * he2
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hg0)
        · have : g 0 * (M1 1 0 * M2 1 1 - M2 1 0 * M1 1 1) = 0 := by linear_combination M2 1 1 * he1 - M2 1 0 * he2
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hg0)
      · push Not at hg0
        have hg1 : g 1 ≠ 0 := by fin_cases i; exact absurd hg0 hi; exact hi
        refine ⟨?_, ?_, ?_⟩
        · have : g 1 * (M1 0 1 * M2 1 0 - M2 0 1 * M1 1 0) = 0 := by linear_combination M1 0 1 * he1 - M1 1 0 * he0
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hg1)
        · have : g 1 * (M1 0 1 * M2 1 1 - M2 0 1 * M1 1 1) = 0 := by linear_combination M1 0 1 * he2 - M1 1 1 * he0
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hg1)
        · have : g 1 * (M1 1 0 * M2 1 1 - M2 1 0 * M1 1 1) = 0 := by linear_combination M1 1 0 * he2 - M1 1 1 * he1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hg1)
  -- Non-commuting col-stars / row-stars in `Z1(E01)`!
  let CSN (M1 M2 : Matrix (Fin 2) (Fin 2) K) : Prop :=
    ∃ (u0 : K) (v1 v2 : Fin 2 → K), LinearIndependent K (![v1, v2] : Fin 2 → (Fin 2 → K)) ∧
      M1 = outer2 ![u0, 1] v1 ∧ M2 = outer2 ![u0, 1] v2
  let RSN (M1 M2 : Matrix (Fin 2) (Fin 2) K) : Prop :=
    ∃ (v0 : K) (w1 w2 : Fin 2 → K), LinearIndependent K (![w1, w2] : Fin 2 → (Fin 2 → K)) ∧
      M1 = outer2 w1 ![v0, 1] ∧ M2 = outer2 w2 ![v0, 1]
  have hcol_iff : ∀ M1 M2 : Matrix (Fin 2) (Fin 2) K,
      LinearIndependent K (![tail3 M1, tail3 M2] : Fin 2 → Vec3 K) →
      (IsColStar (e.symm M1).1.1 (e.symm M2).1.1 ↔ CSN M1 M2) := by
    intro M1 M2 hliT
    constructor
    · rintro ⟨u, v1, v2, hu, hli, ⟨l1, h1⟩, ⟨l2, h2⟩⟩
      have hl0 : ∀ (M : Matrix (Fin 2) (Fin 2) K) (l : K) (v : Vec3 K),
          (e.symm M).1.1 - l • 1 = outer3 u v → l = -M 1 1 := by
        intro M l v hM
        rw [show (e.symm M).1.1 = _ from eE01_symm_val M] at hM
        by_contra hne
        have hd : -M 1 1 - l ≠ 0 := fun h0 => hne (by linear_combination -h0)
        have h00 : u 0 * v 0 = -M 1 1 - l := by
          have := congrFun (congrFun hM 0) 0; simp [outer3] at this; exact this.symm
        have h10 : u 1 * v 0 = 0 := by
          have := congrFun (congrFun hM 1) 0; simp [outer3] at this; exact mul_eq_zero.mpr this
        have h11 : u 1 * v 1 = -M 1 1 - l := by
          have := congrFun (congrFun hM 1) 1; simp [outer3] at this; exact this.symm
        have hv0 : v 0 ≠ 0 := fun h0 => hd (by rw [← h00, h0, mul_zero])
        have hu1 : u 1 = 0 := (mul_eq_zero.mp h10).resolve_right hv0
        exact hd (by rw [← h11, hu1, zero_mul])
      have hl1 := hl0 M1 l1 v1 h1
      have hl2 := hl0 M2 l2 v2 h2
      rw [hl1, neg_smul, sub_neg_eq_add, hblk M1] at h1
      rw [hl2, neg_smul, sub_neg_eq_add, hblk M2] at h2
      have hu2 : u 2 ≠ 0 := by
        intro hu20
        have hd1 : M1 1 0 = 0 := by have := congrFun (congrFun h1 2) 1; simpa [outer3, hu20] using this
        have he1 : M1 1 1 = 0 := by have := congrFun (congrFun h1 2) 2; simpa [outer3, hu20] using this
        have hd2 : M2 1 0 = 0 := by have := congrFun (congrFun h2 2) 1; simpa [outer3, hu20] using this
        have he2 : M2 1 1 = 0 := by have := congrFun (congrFun h2 2) 2; simpa [outer3, hu20] using this
        have h01 := Fintype.linearIndependent_iff.mp hliT ![M2 0 1, -(M1 0 1)] (by
          ext j; fin_cases j <;> simp [Fin.sum_univ_two, tail3, hd1, he1, hd2, he2]; ring)
        have hM1c : M1 0 1 = 0 := neg_eq_zero.mp (h01 1)
        exact one_ne_zero ((Fintype.linearIndependent_iff.mp hliT ![1, 0] (by
          ext j; fin_cases j <;> simp [Fin.sum_univ_two, tail3, hM1c, hd1, he1])) 0)
      let u0 := u 0 / u 2
      let v1' : Fin 2 → K := ![u 2 * v1 1, u 2 * v1 2]
      let v2' : Fin 2 → K := ![u 2 * v2 1, u 2 * v2 2]
      have hM1 : M1 = outer2 ![u0, 1] v1' := by
        ext i j; fin_cases i <;> fin_cases j
        · have := congrFun (congrFun h1 0) 1; simp [outer3] at this; simp [outer2, u0, v1', this]; field_simp [hu2]
        · have := congrFun (congrFun h1 0) 2; simp [outer3] at this; simp [outer2, u0, v1', this]; field_simp [hu2]
        · have := congrFun (congrFun h1 2) 1; simp [outer3] at this; simp [outer2, v1', this]
        · have := congrFun (congrFun h1 2) 2; simp [outer3] at this; simp [outer2, v1', this]
      have hM2 : M2 = outer2 ![u0, 1] v2' := by
        ext i j; fin_cases i <;> fin_cases j
        · have := congrFun (congrFun h2 0) 1; simp [outer3] at this; simp [outer2, u0, v2', this]; field_simp [hu2]
        · have := congrFun (congrFun h2 0) 2; simp [outer3] at this; simp [outer2, u0, v2', this]; field_simp [hu2]
        · have := congrFun (congrFun h2 2) 1; simp [outer3] at this; simp [outer2, v2', this]
        · have := congrFun (congrFun h2 2) 2; simp [outer3] at this; simp [outer2, v2', this]
      have hli' : LinearIndependent K (![v1', v2'] : Fin 2 → (Fin 2 → K)) := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        apply Fintype.linearIndependent_iff.mp hliT g
        ext j; fin_cases j
        · have hj := congrFun hg 1; simp [Fin.sum_univ_two, tail3, hM1, hM2, outer2] at hj ⊢
          linear_combination u0 * hj
        · have hj := congrFun hg 0; simp [Fin.sum_univ_two, tail3, hM1, hM2, outer2] at hj ⊢; exact hj
        · have hj := congrFun hg 1; simp [Fin.sum_univ_two, tail3, hM1, hM2, outer2] at hj ⊢; exact hj
      exact ⟨u0, v1', v2', hli', hM1, hM2⟩
    · rintro ⟨u0, v1, v2, hli, rfl, rfl⟩
      refine ⟨![u0, 0, 1], ![0, v1 0, v1 1], ![0, v2 0, v2 1], fun h => one_ne_zero (congrFun h 2), ?_,
        ⟨-outer2 ![u0, 1] v1 1 1, ?_⟩, ⟨-outer2 ![u0, 1] v2 1 1, ?_⟩⟩
      · rw [Fintype.linearIndependent_iff] at hli ⊢; intro g hg
        apply hli g; ext j; fin_cases j
        · simpa [Fin.sum_univ_two] using congrFun hg 1
        · simpa [Fin.sum_univ_two] using congrFun hg 2
      · rw [neg_smul, sub_neg_eq_add, hblk]; ext i j; fin_cases i <;> fin_cases j <;> simp [outer2, outer3]
      · rw [neg_smul, sub_neg_eq_add, hblk]; ext i j; fin_cases i <;> fin_cases j <;> simp [outer2, outer3]
  have hrow_iff : ∀ M1 M2 : Matrix (Fin 2) (Fin 2) K,
      LinearIndependent K (![tail3 M1, tail3 M2] : Fin 2 → Vec3 K) →
      (IsRowStar (e.symm M1).1.1 (e.symm M2).1.1 ↔ RSN M1 M2) := by
    intro M1 M2 hliT
    -- Conjugating by the swap `Q01` (`0 ↔ 1`? No, transpose reverses `E01ᵀ = E10`, so prove directly by exact same 25 lines!)
    constructor
    · rintro ⟨v, u1, u2, hv, hli, ⟨l1, h1⟩, ⟨l2, h2⟩⟩
      have hl0 : ∀ (M : Matrix (Fin 2) (Fin 2) K) (l : K) (u : Vec3 K),
          (e.symm M).1.1ᵀ - l • 1 = outer3 v u → l = -M 1 1 := by
        intro M l u hM
        rw [show (e.symm M).1.1 = _ from eE01_symm_val M] at hM
        by_contra hne
        have hd : -M 1 1 - l ≠ 0 := fun h0 => hne (by linear_combination -h0)
        have h00 : v 0 * u 0 = -M 1 1 - l := by
          have := congrFun (congrFun hM 0) 0; simp [outer3] at this; exact this.symm
        have h01 : v 0 * u 1 = 0 := by
          have := congrFun (congrFun hM 0) 1; simp [outer3] at this; exact mul_eq_zero.mpr this
        have h11 : v 1 * u 1 = -M 1 1 - l := by
          have := congrFun (congrFun hM 1) 1; simp [outer3] at this; exact this.symm
        have hv0 : v 0 ≠ 0 := fun h0 => hd (by rw [← h00, h0, zero_mul])
        have hu1 : u 1 = 0 := (mul_eq_zero.mp h01).resolve_left hv0
        exact hd (by rw [← h11, hu1, mul_zero])
      have hl1 := hl0 M1 l1 u1 h1
      have hl2 := hl0 M2 l2 u2 h2
      have h1T : (e.symm M1).1.1 + M1 1 1 • 1 = outer3 u1 v := by
        rw [hl1, neg_smul, sub_neg_eq_add] at h1
        have := congrArg Matrix.transpose h1
        simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
          Matrix.transpose_transpose] at this
        rw [this]; ext i j; simp [outer3, mul_comm]
      have h2T : (e.symm M2).1.1 + M2 1 1 • 1 = outer3 u2 v := by
        rw [hl2, neg_smul, sub_neg_eq_add] at h2
        have := congrArg Matrix.transpose h2
        simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
          Matrix.transpose_transpose] at this
        rw [this]; ext i j; simp [outer3, mul_comm]
      rw [hblk M1] at h1T; rw [hblk M2] at h2T
      have hv2 : v 2 ≠ 0 := by
        intro hv20
        have hc1 : M1 0 1 = 0 := by have := congrFun (congrFun h1T 0) 2; simpa [outer3, hv20] using this
        have he1 : M1 1 1 = 0 := by have := congrFun (congrFun h1T 2) 2; simpa [outer3, hv20] using this
        have hc2 : M2 0 1 = 0 := by have := congrFun (congrFun h2T 0) 2; simpa [outer3, hv20] using this
        have he2 : M2 1 1 = 0 := by have := congrFun (congrFun h2T 2) 2; simpa [outer3, hv20] using this
        have h01 := Fintype.linearIndependent_iff.mp hliT ![M2 1 0, -(M1 1 0)] (by
          ext j; fin_cases j <;> simp [Fin.sum_univ_two, tail3, hc1, he1, hc2, he2]; ring)
        have hM1d : M1 1 0 = 0 := neg_eq_zero.mp (h01 1)
        exact one_ne_zero ((Fintype.linearIndependent_iff.mp hliT ![1, 0] (by
          ext j; fin_cases j <;> simp [Fin.sum_univ_two, tail3, hc1, hM1d, he1])) 0)
      let v0 := v 1 / v 2
      let w1' : Fin 2 → K := ![v 2 * u1 0, v 2 * u1 2]
      let w2' : Fin 2 → K := ![v 2 * u2 0, v 2 * u2 2]
      have hM1 : M1 = outer2 w1' ![v0, 1] := by
        ext i j; fin_cases i <;> fin_cases j
        · have := congrFun (congrFun h1T 0) 1; simp [outer3] at this; simp [outer2, v0, w1', this]; field_simp [hv2]
        · have := congrFun (congrFun h1T 0) 2; simp [outer3] at this; simp [outer2, w1', this, mul_comm]
        · have := congrFun (congrFun h1T 2) 1; simp [outer3] at this; simp [outer2, v0, w1', this]; field_simp [hv2]
        · have := congrFun (congrFun h1T 2) 2; simp [outer3] at this; simp [outer2, w1', this, mul_comm]
      have hM2 : M2 = outer2 w2' ![v0, 1] := by
        ext i j; fin_cases i <;> fin_cases j
        · have := congrFun (congrFun h2T 0) 1; simp [outer3] at this; simp [outer2, v0, w2', this]; field_simp [hv2]
        · have := congrFun (congrFun h2T 0) 2; simp [outer3] at this; simp [outer2, w2', this, mul_comm]
        · have := congrFun (congrFun h2T 2) 1; simp [outer3] at this; simp [outer2, v0, w2', this]; field_simp [hv2]
        · have := congrFun (congrFun h2T 2) 2; simp [outer3] at this; simp [outer2, w2', this, mul_comm]
      have hli' : LinearIndependent K (![w1', w2'] : Fin 2 → (Fin 2 → K)) := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        apply Fintype.linearIndependent_iff.mp hliT g
        ext j; fin_cases j
        · have hj := congrFun hg 0; simp [Fin.sum_univ_two, tail3, hM1, hM2, outer2] at hj ⊢; exact hj
        · have hj := congrFun hg 1; simp [Fin.sum_univ_two, tail3, hM1, hM2, outer2] at hj ⊢
          linear_combination v0 * hj
        · have hj := congrFun hg 1; simp [Fin.sum_univ_two, tail3, hM1, hM2, outer2] at hj ⊢; exact hj
      exact ⟨v0, w1', w2', hli', hM1, hM2⟩
    · rintro ⟨v0, w1, w2, hli, rfl, rfl⟩
      refine ⟨![0, v0, 1], ![w1 0, 0, w1 1], ![w2 0, 0, w2 1], fun h => one_ne_zero (congrFun h 2), ?_,
        ⟨-outer2 w1 ![v0, 1] 1 1, ?_⟩, ⟨-outer2 w2 ![v0, 1] 1 1, ?_⟩⟩
      · rw [Fintype.linearIndependent_iff] at hli ⊢; intro g hg
        apply hli g; ext j; fin_cases j
        · simpa [Fin.sum_univ_two] using congrFun hg 0
        · simpa [Fin.sum_univ_two] using congrFun hg 2
      · have h1 := hblk (outer2 w1 ![v0, 1])
        have hT := congrArg Matrix.transpose h1
        simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one] at hT
        rw [neg_smul, sub_neg_eq_add, hT]; ext i j; fin_cases i <;> fin_cases j <;> simp [outer2, outer3, mul_comm]
      · have h2 := hblk (outer2 w2 ![v0, 1])
        have hT := congrArg Matrix.transpose h2
        simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one] at hT
        rw [neg_smul, sub_neg_eq_add, hT]; ext i j; fin_cases i <;> fin_cases j <;> simp [outer2, outer3, mul_comm]
  -- Transfer `Good5 (E3 0 1)` to `M_2(K) × M_2(K)` via `e`!
  let G2 := Finset.univ.filter fun P : Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K =>
    LinearIndependent K (![tail3 P.1, tail3 P.2] : Fin 2 → Vec3 K) ∧ ¬ CSN P.1 P.2 ∧ ¬ RSN P.1 P.2
  have hG_eq : (Good5 (E3 (K := K) 0 1)).card = G2.card := by
    symm
    apply Finset.card_bij (fun P _ => ((e.symm P.1).1, (e.symm P.2).1))
    · intro P hP
      simp only [G2, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      rw [Good5, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_, (e.symm P.1).2, (e.symm P.2).2⟩
      · rw [ne_eq, hcomm_iff]; exact not_not.mpr hP.1
      · rintro (hc | hr)
        · exact hP.2.1 ((hcol_iff P.1 P.2 hP.1).mp hc)
        · exact hP.2.2 ((hrow_iff P.1 P.2 hP.1).mp hr)
    · intro P1 _ P2 _ heq
      exact Prod.ext (e.symm.injective (Subtype.ext (congrArg Prod.fst heq)))
        (e.symm.injective (Subtype.ext (congrArg Prod.snd heq)))
    · intro X hX
      rw [Good5, Finset.mem_filter] at hX
      let M1 := e ⟨X.1, hX.2.2.2.1⟩; let M2 := e ⟨X.2, hX.2.2.2.2⟩
      have he1 : (e.symm M1).1 = X.1 := congrArg Subtype.val (e.symm_apply_apply ⟨X.1, hX.2.2.2.1⟩)
      have he2 : (e.symm M2).1 = X.2 := congrArg Subtype.val (e.symm_apply_apply ⟨X.2, hX.2.2.2.2⟩)
      have hliT : LinearIndependent K (![tail3 M1, tail3 M2] : Fin 2 → Vec3 K) := by
        by_contra hdep; exact hX.2.1 (by rw [← he1, ← he2]; exact (hcomm_iff M1 M2).mpr hdep)
      refine ⟨(M1, M2), ?_, Prod.ext he1 he2⟩
      simp only [G2, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hliT,
        fun hc => hX.2.2.1 (Or.inl (by rw [← he1, ← he2]; exact (hcol_iff M1 M2 hliT).mpr hc)),
        fun hr => hX.2.2.1 (Or.inr (by rw [← he1, ← he2]; exact (hrow_iff M1 M2 hliT).mpr hr))⟩
  let IndepT := Finset.univ.filter fun P : Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K =>
    LinearIndependent K (![tail3 P.1, tail3 P.2] : Fin 2 → Vec3 K)
  let CS := Finset.univ.filter fun P : Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K => CSN P.1 P.2
  let RS := Finset.univ.filter fun P : Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K => RSN P.1 P.2
  have hCS_sub : CS ⊆ IndepT := by
    intro P hP
    simp only [CS, IndepT, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    obtain ⟨u0, v1, v2, hli, h1, h2⟩ := hP
    rw [Fintype.linearIndependent_iff] at hli ⊢; intro g hg
    apply hli g; ext j; fin_cases j
    · simpa [Fin.sum_univ_two, tail3, h1, h2, outer2] using congrFun hg 1
    · simpa [Fin.sum_univ_two, tail3, h1, h2, outer2] using congrFun hg 2
  have hRS_sub : RS ⊆ IndepT := by
    intro P hP
    simp only [RS, IndepT, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    obtain ⟨v0, w1, w2, hli, h1, h2⟩ := hP
    rw [Fintype.linearIndependent_iff] at hli ⊢; intro g hg
    apply hli g; ext j; fin_cases j
    · simpa [Fin.sum_univ_two, tail3, h1, h2, outer2] using congrFun hg 0
    · simpa [Fin.sum_univ_two, tail3, h1, h2, outer2] using congrFun hg 2
  have hCS_disj_RS : Disjoint CS RS := by
    rw [Finset.disjoint_left]; rintro ⟨M1, M2⟩ hC hR
    simp only [CS, RS, Finset.mem_filter, Finset.mem_univ, true_and] at hC hR
    obtain ⟨u0, v1, v2, hli, rfl, rfl⟩ := hC
    obtain ⟨v0, w1, w2, -, h1, h2⟩ := hR
    have hv1 : v1 ≠ 0 := fun h0 => one_ne_zero
      ((Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [Fin.sum_univ_two, h0])) 0)
    have hv2 : v2 ≠ 0 := fun h0 => one_ne_zero
      ((Fintype.linearIndependent_iff.mp hli ![0, 1] (by simp [Fin.sum_univ_two, h0])) 1)
    have hu : (![u0, 1] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
    obtain ⟨t1, ht1, -, hw1⟩ := (outer2_eq_outer2_iff hu hv1).mp h1
    obtain ⟨t2, ht2, -, hw2⟩ := (outer2_eq_outer2_iff hu hv2).mp h2
    have h01 := Fintype.linearIndependent_iff.mp hli ![t1⁻¹, -(t2⁻¹)] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul,
        ← hw1, ← hw2, add_neg_cancel])
    exact inv_ne_zero ht1 (h01 0)
  have hIndep_card : IndepT.card = Fintype.card K ^ 2 *
      ((Fintype.card K ^ 3 - 1) * (Fintype.card K ^ 3 - Fintype.card K)) := by
    have heq : IndepT.card = ((Finset.univ : Finset (K × K)) ×ˢ
        (Finset.univ.filter fun p : Vec3 K × Vec3 K =>
          LinearIndependent K (![p.1, p.2] : Fin 2 → Vec3 K))).card := by
      apply Finset.card_bij (fun P _ => ((P.1 0 0, P.2 0 0), (tail3 P.1, tail3 P.2)))
      · intro P hP
        simp only [IndepT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hP ⊢
        exact hP
      · intro P1 _ P2 _ heq
        have hb1 : P1.1 0 0 = P2.1 0 0 := congrArg (fun x => x.1.1) heq
        have hb2 : P1.2 0 0 = P2.2 0 0 := congrArg (fun x => x.1.2) heq
        have ht1 : tail3 P1.1 = tail3 P2.1 := congrArg (fun x => x.2.1) heq
        have ht2 : tail3 P1.2 = tail3 P2.2 := congrArg (fun x => x.2.2) heq
        apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j
        · exact hb1
        · exact congrFun ht1 0
        · exact congrFun ht1 1
        · exact congrFun ht1 2
        · exact hb2
        · exact congrFun ht2 0
        · exact congrFun ht2 1
        · exact congrFun ht2 2
      · rintro ⟨⟨b1, b2⟩, ⟨t1, t2⟩⟩ h
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at h
        refine ⟨(![![b1, t1 0], ![t1 1, t1 2]], ![![b2, t2 0], ![t2 1, t2 2]]), ?_, ?_⟩
        · simp only [IndepT, Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 : tail3 ![![b1, t1 0], ![t1 1, t1 2]] = t1 := by ext i; fin_cases i <;> rfl
          have h2 : tail3 ![![b2, t2 0], ![t2 1, t2 2]] = t2 := by ext i; fin_cases i <;> rfl
          rwa [h1, h2]
        · apply Prod.ext
          · rfl
          · apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
    rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_prod, sq, card_linIndep2_vec3]
  have hCS_card : CS.card = Fintype.card K *
      ((Fintype.card K ^ 2 - 1) * (Fintype.card K ^ 2 - Fintype.card K)) := by
    symm
    rw [← card_linIndep2_vec2 (K := K), ← Finset.card_univ (α := K), ← Finset.card_product]
    apply Finset.card_bij (fun q _ => (outer2 ![q.1, 1] q.2.1, outer2 ![q.1, 1] q.2.2))
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter, CS] at hq ⊢
      exact ⟨q.1, q.2.1, q.2.2, hq, rfl, rfl⟩
    · rintro ⟨u1, v11, v12⟩ h1 ⟨u2, v21, v22⟩ h2 heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at h1 h2
      have hm1 : outer2 ![u1, 1] v11 = outer2 ![u2, 1] v21 := congrArg Prod.fst heq
      have hm2 : outer2 ![u1, 1] v12 = outer2 ![u2, 1] v22 := congrArg Prod.snd heq
      have hv1 : v11 = v21 := by ext j; simpa [outer2] using congrFun (congrFun hm1 1) j
      have hv2 : v12 = v22 := by ext j; simpa [outer2] using congrFun (congrFun hm2 1) j
      have hv1_ne : v11 ≠ 0 := fun h0 => one_ne_zero
        ((Fintype.linearIndependent_iff.mp h1 ![1, 0] (by simp [Fin.sum_univ_two, h0])) 0)
      obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hv1_ne
      have hu : u1 = u2 := by
        have := congrFun (congrFun hm1 0) j0
        simp only [outer2, Matrix.of_apply, Matrix.cons_val_zero, hv1] at this
        exact mul_right_cancel₀ (hv1 ▸ hj0) this
      exact Prod.ext hu (Prod.ext hv1 hv2)
    · intro P hP
      simp only [CS, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      obtain ⟨u0, v1, v2, hli, h1, h2⟩ := hP
      exact ⟨(u0, (v1, v2)), by simp [hli], Prod.ext h1.symm h2.symm⟩
  have hRS_card : RS.card = Fintype.card K *
      ((Fintype.card K ^ 2 - 1) * (Fintype.card K ^ 2 - Fintype.card K)) := by
    symm
    rw [← card_linIndep2_vec2 (K := K), ← Finset.card_univ (α := K), ← Finset.card_product]
    apply Finset.card_bij (fun q _ => (outer2 q.2.1 ![q.1, 1], outer2 q.2.2 ![q.1, 1]))
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter, RS] at hq ⊢
      exact ⟨q.1, q.2.1, q.2.2, hq, rfl, rfl⟩
    · rintro ⟨v1, w11, w12⟩ h1 ⟨v2, w21, w22⟩ h2 heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at h1 h2
      have hm1 : outer2 w11 ![v1, 1] = outer2 w21 ![v2, 1] := congrArg Prod.fst heq
      have hm2 : outer2 w12 ![v1, 1] = outer2 w22 ![v2, 1] := congrArg Prod.snd heq
      have hw1 : w11 = w21 := by ext i; simpa [outer2] using congrFun (congrFun hm1 i) 1
      have hw2 : w12 = w22 := by ext i; simpa [outer2] using congrFun (congrFun hm2 i) 1
      have hw1_ne : w11 ≠ 0 := fun h0 => one_ne_zero
        ((Fintype.linearIndependent_iff.mp h1 ![1, 0] (by simp [Fin.sum_univ_two, h0])) 0)
      obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hw1_ne
      have hv : v1 = v2 := by
        have := congrFun (congrFun hm1 i0) 0
        simp only [outer2, Matrix.of_apply, Matrix.cons_val_zero, hw1] at this
        exact mul_left_cancel₀ (hw1 ▸ hi0) this
      exact Prod.ext hv (Prod.ext hw1 hw2)
    · intro P hP
      simp only [RS, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      obtain ⟨v0, w1, w2, hli, h1, h2⟩ := hP
      exact ⟨(v0, (w1, w2)), by simp [hli], Prod.ext h1.symm h2.symm⟩
  have hpart : IndepT.card = G2.card + CS.card + RS.card := by
    have hu : IndepT = G2 ∪ (CS ∪ RS) := by
      ext P
      simp only [IndepT, G2, CS, RS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hli
        by_cases hcs : CSN P.1 P.2
        · exact Or.inr (Or.inl hcs)
        by_cases hrs : RSN P.1 P.2
        · exact Or.inr (Or.inr hrs)
        exact Or.inl ⟨hli, hcs, hrs⟩
      · rintro (⟨hli, -, -⟩ | hcs | hrs)
        · exact hli
        · exact (Finset.mem_filter.mp (hCS_sub (by simp [CS, hcs]))).2
        · exact (Finset.mem_filter.mp (hRS_sub (by simp [RS, hrs]))).2
    have hd : Disjoint G2 (CS ∪ RS) := by
      rw [Finset.disjoint_left]; intro P hG hS
      simp only [G2, CS, RS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hG hS
      rcases hS with h1 | h2
      · exact hG.2.1 h1
      · exact hG.2.2 h2
    rw [hu, Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hCS_disj_RS, add_assoc]
  have h1 : 1 ≤ Fintype.card K := by have := two_le_card_field (K := K); omega
  have h2 : 1 ≤ Fintype.card K ^ 2 := Nat.one_le_pow 2 _ h1
  have h3 : 1 ≤ Fintype.card K ^ 3 := Nat.one_le_pow 3 _ h1
  have h2q : Fintype.card K ≤ Fintype.card K ^ 2 :=
    le_trans (by simp) (Nat.pow_le_pow_right h1 (show 1 ≤ 2 by omega))
  have h3q : Fintype.card K ≤ Fintype.card K ^ 3 :=
    le_trans (by simp) (Nat.pow_le_pow_right h1 (show 1 ≤ 3 by omega))
  rw [hIndep_card, hCS_card, hRS_card] at hpart
  have hpartQ := congrArg (fun n : ℕ => (n : ℚ)) hpart
  push_cast [Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_sub h2q, Nat.cast_sub h3q] at hpartQ
  rw [hG_eq]
  linear_combination -hpartQ

/-- Stratum `k = 5` exact polynomial count in `V0 K × V0 K`! -/
private lemma card_stratum5_V0_rat :
    (((Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 5).card : ℕ) : ℚ) =
      (Fintype.card K : ℚ) ^ 12 + 2 * (Fintype.card K : ℚ) ^ 11 + 2 * (Fintype.card K : ℚ) ^ 10 -
      3 * (Fintype.card K : ℚ) ^ 9 - 8 * (Fintype.card K : ℚ) ^ 8 - 4 * (Fintype.card K : ℚ) ^ 7 +
      5 * (Fintype.card K : ℚ) ^ 6 + 8 * (Fintype.card K : ℚ) ^ 5 + 2 * (Fintype.card K : ℚ) ^ 4 -
      3 * (Fintype.card K : ℚ) ^ 3 - 2 * (Fintype.card K : ℚ) ^ 2 := by
  let S5 := Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 5
  have hS5_iff : ∀ A B : V0 K, (A, B) ∈ S5 ↔
      A.1 * B.1 ≠ B.1 * A.1 ∧ ¬ IsStar A.1 B.1 ∧ 2 ≤ zDim A.1 B.1 := by
    intro A B
    simp only [S5, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h5
      rcases classify_V0 A B with ⟨-, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, h⟩ |
        ⟨-, -, -, h⟩ | ⟨-, hns, hnc, hz2, -, -⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact ⟨hnc, hns, hz2⟩
      all_goals omega
    · rintro ⟨hnc, hns, hz2⟩
      have hli : LinearIndependent K (![A.1, B.1] : Fin 2 → Mat3 K) := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
        by_contra hnz; push Not at hnz; obtain ⟨i, hi⟩ := hnz
        fin_cases i
        · have hA : A.1 = (-(g 1 / g 0)) • B.1 := by
            have : g 0 • A.1 = (-g 1) • B.1 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hg
            calc A.1 = (g 0)⁻¹ • (g 0 • A.1) := (inv_smul_smul₀ hi _).symm
              _ = (g 0)⁻¹ • ((-g 1) • B.1) := by rw [this]
              _ = _ := by rw [smul_smul]; congr 1; ring
          exact hnc (by rw [hA]; simp [smul_mul_assoc, mul_smul_comm])
        · have hB : B.1 = (-(g 0 / g 1)) • A.1 := by
            have : g 1 • B.1 = (-g 0) • A.1 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
            calc B.1 = (g 1)⁻¹ • (g 1 • B.1) := (inv_smul_smul₀ hi _).symm
              _ = (g 1)⁻¹ • ((-g 0) • A.1) := by rw [this]
              _ = _ := by rw [smul_smul]; congr 1; ring
          exact hnc (by rw [hB]; simp [smul_mul_assoc, mul_smul_comm])
      exact (zDim_and_dDim_of_zDim_ge_two_noncomm ((linIndep3_iff_linIndep2_V0 A B).mpr hli) hnc hns hz2).2
  -- Double count `R X P := X.1 * P.1.1 = P.1.1 * X.1 ∧ X.1 * P.2.1 = P.2.1 * X.1` on `Rk1V0 × S5`!
  let R : V0 K → (V0 K × V0 K) → Prop := fun X P =>
    X.1 * P.1.1 = P.1.1 * X.1 ∧ X.1 * P.2.1 = P.2.1 * X.1
  have hL : ∀ X ∈ Rk1V0 K, (S5.filter fun P => R X P) = Good5 X.1 := by
    intro X hX
    have hXne : X.1 ≠ 0 := by
      obtain ⟨u, v, hu, hv, hXeq⟩ := (mem_Rk1V0_iff X).mp hX
      intro h0
      have : outer3 u v = (outer3 u v 2 2) • 1 := by
        have := congrArg Subtype.val hXeq; simp only [h0, proj0] at this; exact sub_eq_zero.mp this.symm
      exact outer3_ne_smul_one hu hv _ this
    ext ⟨A, B⟩
    rw [Finset.mem_filter, hS5_iff, Good5, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, R]
    constructor
    · rintro ⟨⟨hnc, hns, -⟩, hXA, hXB⟩; exact ⟨hnc, hns, hXA, hXB⟩
    · rintro ⟨hnc, hns, hXA, hXB⟩
      refine ⟨⟨hnc, hns, ?_⟩, hXA, hXB⟩
      -- `1, X.1 ∈ Z2 A.1 B.1` are linearly independent since `X.1 ∈ V0 \ {0}`!
      have hli1X : LinearIndependent K (![(1 : Mat3 K), X.1] : Fin 2 → Mat3 K) := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
        have hg0 : g 0 = 0 := by have := congrFun (congrFun hg 2) 2; simpa [X.2] using this
        have hg1 : g 1 = 0 := by
          simp only [hg0, zero_smul, zero_add] at hg
          exact (smul_eq_zero.mp hg).resolve_right hXne
        intro i; fin_cases i <;> assumption
      have hsub : Submodule.span K (Set.range (![(1 : Mat3 K), X.1] : Fin 2 → Mat3 K)) ≤ Z2 A.1 B.1 := by
        rw [Submodule.span_le]; rintro M ⟨i, rfl⟩; fin_cases i
        · exact ⟨by change A.1 * 1 = 1 * A.1; simp, by change B.1 * 1 = 1 * B.1; simp⟩
        · exact ⟨hXA.symm, hXB.symm⟩
      have h2 := Submodule.finrank_mono hsub
      rwa [finrank_span_eq_card hli1X, Fintype.card_fin] at h2
  have hR : ∀ P ∈ S5, ((Rk1V0 K).filter fun X => R X P).card = Fintype.card K - 1 := by
    rintro ⟨A, B⟩ hP
    have hP' := (hS5_iff A B).mp hP
    have hli : LinearIndependent K (![A.1, B.1] : Fin 2 → Mat3 K) := by
      have hd5 : dDim A.1 B.1 = 5 := (Finset.mem_filter.mp hP).2
      rcases classify_V0 A B with ⟨-, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨hli, -, -⟩ |
        ⟨hli, -, -, -⟩ | ⟨hli, -, -, -, -, -⟩ | ⟨hli, -, -, -⟩ | ⟨hli, -, -, -⟩
      · omega
      · omega
      · omega
      · exact hli
      · exact hli
      · exact hli
      · exact hli
      · exact hli
    have hz2 : zDim A.1 B.1 = 2 :=
      (zDim_and_dDim_of_zDim_ge_two_noncomm ((linIndep3_iff_linIndep2_V0 A B).mpr hli) hP'.1 hP'.2.1 hP'.2.2).1
    -- Every nonzero `X ∈ Z2 A.1 B.1 ∩ V0` lies in `Rk1V0 K`, and `Z2 A.1 B.1 ∩ V0` has cardinality `q`!
    let ZV := Finset.univ.filter fun X : V0 K => R X (A, B)
    have hZV_card : ZV.card = Fintype.card K := by
      have hcardZ : Fintype.card (Z2 A.1 B.1) = Fintype.card K ^ 2 := by
        rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K),
          Nat.card_eq_fintype_card, show Module.finrank K (Z2 A.1 B.1) = 2 from hz2]
      have heq : Fintype.card (Z2 A.1 B.1) = Fintype.card K * ZV.card := by
        rw [← Fintype.card_coe, ← Fintype.card_prod]
        apply Fintype.card_congr
        exact
          { toFun := fun M => (M.1 2 2, ⟨proj0 M.1, by
              simp only [ZV, R, Finset.mem_filter, Finset.mem_univ, true_and]
              have hA : A.1 * M.1 = M.1 * A.1 := M.2.1
              have hB : B.1 * M.1 = M.1 * B.1 := M.2.2
              exact ⟨by simp only [proj0, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hA],
                     by simp only [proj0, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hB]⟩⟩)
            invFun := fun p => ⟨p.2.1.1 + p.1 • 1, by
              have hR := (Finset.mem_filter.mp p.2.2).2
              exact ⟨by change A.1 * (p.2.1.1 + p.1 • 1) = (p.2.1.1 + p.1 • 1) * A.1
                        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hR.1],
                     by change B.1 * (p.2.1.1 + p.1 • 1) = (p.2.1.1 + p.1 • 1) * B.1
                        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hR.2]⟩⟩
            left_inv := fun M => Subtype.ext (eq_proj0_add_smul M.1).symm
            right_inv := fun ⟨c, ⟨X, hX⟩⟩ => Prod.ext (by simp [X.2]) (Subtype.ext (Subtype.ext (by simp [proj0, X.2]))) }
      have hpos : 0 < Fintype.card K := by have := two_le_card_field (K := K); omega
      rw [hcardZ, sq] at heq
      exact (Nat.eq_of_mul_eq_mul_left hpos heq).symm
    have hfilt : ((Rk1V0 K).filter fun X => R X (A, B)) = ZV.erase ⟨0, rfl⟩ := by
      ext X
      simp only [Finset.mem_filter, ZV, Finset.mem_erase, Finset.mem_univ, true_and, Subtype.ext_iff]
      constructor
      · rintro ⟨hRk, hRX⟩
        refine ⟨?_, hRX⟩
        obtain ⟨u, v, hu, hv, hXeq⟩ := (mem_Rk1V0_iff X).mp hRk
        intro h0
        have : outer3 u v = (outer3 u v 2 2) • 1 := by
          have := congrArg Subtype.val hXeq; simp only [h0, proj0] at this; exact sub_eq_zero.mp this.symm
        exact outer3_ne_smul_one hu hv _ this
      · rintro ⟨hXne, hRX⟩
        refine ⟨?_, hRX⟩
        rw [Rk1V0, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hnrk
        have hX_nsc : ∀ c : K, X.1 ≠ c • 1 := fun c hc => by
          have hc0 : c = 0 := by have := congrFun (congrFun hc 2) 2; simpa [X.2] using this.symm
          rw [hc0, zero_smul] at hc; exact hXne (Subtype.ext hc)
        obtain ⟨hZ1_eq, -⟩ := Z1_of_regular hX_nsc hnrk
        have hmem : ∀ M : Mat3 K, M ∈ Submodule.span K ({1, X.1, X.1 * X.1} : Set (Mat3 K)) →
            ∃ a0 a1 a2 : K, M = a0 • 1 + a1 • X.1 + a2 • (X.1 * X.1) := by
          intro M hM
          have hset : ({1, X.1, X.1 * X.1} : Set (Mat3 K)) = Set.range (![1, X.1, X.1 * X.1] : Fin 3 → Mat3 K) := by
            ext Y; constructor
            · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
            · rintro ⟨i, rfl⟩; fin_cases i <;> simp
          rw [hset, Submodule.mem_span_range_iff_exists_fun] at hM
          obtain ⟨c, hc⟩ := hM
          have h2 : (![1, X.1, X.1 * X.1] : Fin 3 → Mat3 K) 2 = X.1 * X.1 := rfl
          exact ⟨c 0, c 1, c 2, by simpa [Fin.sum_univ_three, h2] using hc.symm⟩
        obtain ⟨a0, a1, a2, hAeq⟩ := hmem A.1 (hZ1_eq ▸ hRX.1)
        obtain ⟨b0, b1, b2, hBeq⟩ := hmem B.1 (hZ1_eq ▸ hRX.2)
        apply hP'.1
        rw [hAeq, hBeq]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
        module
    rw [hfilt, Finset.card_erase_of_mem (by simp [ZV, R]), hZV_card]
  -- Now double-count: `∑ X ∈ Rk1V0, (Good5 X.1).card = S5.card * (q - 1)`!
  have hsum_dc : ∑ X ∈ Rk1V0 K, (Good5 X.1).card = S5.card * (Fintype.card K - 1) := by
    have h1 : ∑ X ∈ Rk1V0 K, (Good5 X.1).card = ∑ X ∈ Rk1V0 K, (S5.filter fun P => R X P).card :=
      Finset.sum_congr rfl (fun X hX => (congrArg Finset.card (hL X hX)).symm)
    have h2 : ∑ P ∈ S5, ((Rk1V0 K).filter fun X => R X P).card = S5.card * (Fintype.card K - 1) := by
      rw [Finset.sum_congr rfl hR, Finset.sum_const, smul_eq_mul]
    rw [h1, ← h2]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  -- Split `Rk1V0 K = Rk1SSV0 K ⊔ Rk1NilV0 K` and apply conjugation invariance!
  have hSS_val : ∀ X ∈ Rk1SSV0 K, (Good5 X.1).card = (Good5 (E3 (K := K) 0 0)).card := by
    intro X hX
    rw [Rk1SSV0, Finset.mem_filter] at hX
    obtain ⟨u, v, hu, hv, hvu, rfl⟩ := hX.2
    rcases outer3_conj_normal hu hv with ⟨-, Q, hQ⟩ | ⟨h0, -, -⟩
    · have h1 : Good5 (proj0 (outer3 u v)).1 = Good5 (outer3 u v) := by
        ext ⟨A, B⟩; rw [Good5, Good5, Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, proj0]
        constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, h2, ?_, ?_⟩
        · apply sub_eq_zero.mp; have h0 := sub_eq_zero.mpr h3
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at h0; rw [← h0]; module
        · apply sub_eq_zero.mp; have h0 := sub_eq_zero.mpr h4
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at h0; rw [← h0]; module
        · simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h3]
        · simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h4]
      have h2 : Good5 ((dotProduct v u) • E3 (K := K) 0 0) = Good5 (E3 (K := K) 0 0) := by
        ext ⟨A, B⟩; simp only [Good5, Finset.mem_filter, Finset.mem_univ, true_and, smul_mul_assoc, mul_smul_comm]
        constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, h2, ?_, ?_⟩
        · exact smul_right_injective (Mat3 K) hvu h3
        · exact smul_right_injective (Mat3 K) hvu h4
        · rw [h3]
        · rw [h4]
      rw [h1, ← card_good5_conj Q, hQ, h2]
    · exact absurd h0 hvu
  have hNil_val : ∀ X ∈ Rk1NilV0 K, (Good5 X.1).card = (Good5 (E3 (K := K) 0 1)).card := by
    intro X hX
    rw [Rk1NilV0, Finset.mem_filter] at hX
    obtain ⟨u, v, hu, hv, hvu, rfl⟩ := hX.2
    rcases outer3_conj_normal hu hv with ⟨hne, -, -⟩ | ⟨-, Q, hQ⟩
    · exact absurd hvu hne
    · have h1 : Good5 (proj0 (outer3 u v)).1 = Good5 (outer3 u v) := by
        ext ⟨A, B⟩; rw [Good5, Good5, Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, proj0]
        constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, h2, ?_, ?_⟩
        · apply sub_eq_zero.mp; have h0 := sub_eq_zero.mpr h3
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at h0; rw [← h0]; module
        · apply sub_eq_zero.mp; have h0 := sub_eq_zero.mpr h4
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at h0; rw [← h0]; module
        · simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h3]
        · simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h4]
      rw [h1, ← card_good5_conj Q, hQ]
  obtain ⟨hu, hd⟩ := Rk1V0_eq_disjUnion (K := K)
  rw [hu, Finset.sum_union hd, Finset.sum_congr rfl hSS_val, Finset.sum_congr rfl hNil_val,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum_dc
  have h1 : 1 ≤ Fintype.card K := by have := two_le_card_field (K := K); omega
  have hrat := congrArg (fun n : ℕ => (n : ℚ)) hsum_dc
  push_cast [Nat.cast_sub h1] at hrat
  rw [card_Rk1SSV0_rat, card_Rk1NilV0_rat, card_good5_E00_rat, card_good5_E01_rat] at hrat
  apply mul_right_cancel₀ (card_sub_one_ne_zero (K := K))
  linear_combination -hrat

/-- Good and bad completions of a fixed `X ∈ V0 K` for stratum `k = 4`. -/
private noncomputable def GoodPair4 (X : V0 K) : Finset (V0 K) :=
  Finset.univ.filter fun B : V0 K =>
    LinearIndependent K (![X.1, B.1] : Fin 2 → Mat3 K) ∧ zDim X.1 B.1 = 1

private noncomputable def BadPair4 (X : V0 K) : Finset (V0 K) :=
  Finset.univ.filter fun B : V0 K =>
    LinearIndependent K (![X.1, B.1] : Fin 2 → Mat3 K) ∧ 2 ≤ zDim X.1 B.1

private lemma card_goodPair4_add_badPair4 {X : V0 K} (hX : X.1 ≠ 0) :
    (GoodPair4 X).card + (BadPair4 X).card = Fintype.card K ^ 8 - Fintype.card K := by
  let IndX := Finset.univ.filter fun B : V0 K => LinearIndependent K (![X.1, B.1] : Fin 2 → Mat3 K)
  have hu : GoodPair4 X ∪ BadPair4 X = IndX := by
    ext B
    simp only [GoodPair4, BadPair4, IndX, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hli, -⟩ | ⟨hli, -⟩); exact hli; exact hli
    · intro hli
      have h1 := one_le_zDim X.1 B.1
      by_cases h2 : 2 ≤ zDim X.1 B.1
      · exact Or.inr ⟨hli, h2⟩
      · exact Or.inl ⟨hli, by omega⟩
  have hd : Disjoint (GoodPair4 X) (BadPair4 X) := by
    rw [Finset.disjoint_left]; intro B h1 h2
    simp only [GoodPair4, BadPair4, Finset.mem_filter] at h1 h2; omega
  let LineX : Finset (V0 K) := Finset.univ.image fun c : K => ⟨c • X.1, by simp [X.2]⟩
  have hInd_eq : IndX = Finset.univ \ LineX := by
    ext B
    simp only [IndX, LineX, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image,
      true_and, not_exists]
    constructor
    · intro hli c hc
      have hB : B.1 = c • X.1 := (congrArg Subtype.val hc).symm
      exact one_ne_zero (neg_eq_zero.mp ((Fintype.linearIndependent_iff.mp hli ![c, -1] (by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hB]; module)) 1))
    · intro hnot
      rw [Fintype.linearIndependent_iff]; intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hg1 : g 1 = 0 := by
        by_contra h1
        apply hnot (-(g 0 / g 1))
        apply Subtype.ext
        have : g 1 • B.1 = (-g 0) • X.1 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
        symm
        calc B.1 = (g 1)⁻¹ • (g 1 • B.1) := (inv_smul_smul₀ h1 _).symm
          _ = (g 1)⁻¹ • ((-g 0) • X.1) := by rw [this]
          _ = _ := by rw [smul_smul]; congr 1; ring
      have hg0 : g 0 = 0 := by
        rw [hg1, zero_smul, add_zero] at hg
        exact (smul_eq_zero.mp hg).resolve_right hX
      intro i; fin_cases i <;> assumption
  have hLine : LineX.card = Fintype.card K := by
    rw [Finset.card_image_of_injective _ (fun c1 c2 h => by
      have h1 : c1 • X.1 = c2 • X.1 := congrArg Subtype.val h
      exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h1, sub_self])).resolve_right hX)),
      Finset.card_univ]
  rw [← Finset.card_union_of_disjoint hd, hu, hInd_eq, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, card_V0, hLine]

private lemma conjV0_zDim (Q : (Mat3 K)ˣ) (A B : V0 K) :
    zDim (conjV0 Q A).1 (conjV0 Q B).1 = zDim A.1 B.1 := by
  have h1 : zDim (conjV0 Q A).1 (conjV0 Q B).1 = zDim (conjEquiv Q A.1) (conjEquiv Q B.1) := by
    have := zDim_add_smul_one (conjEquiv Q A.1) (conjEquiv Q B.1) (-(conjEquiv Q A.1 2 2)) (-(conjEquiv Q B.1 2 2))
    simpa [conjV0, proj0, sub_eq_add_neg] using this
  rw [h1, zDim_conj]

private lemma conjV0_linIndep2_iff (Q : (Mat3 K)ˣ) (A B : V0 K) :
    LinearIndependent K (![(conjV0 Q A).1, (conjV0 Q B).1] : Fin 2 → Mat3 K) ↔
      LinearIndependent K (![A.1, B.1] : Fin 2 → Mat3 K) := by
  rw [← linIndep3_iff_linIndep2_V0, ← linIndep3_iff_linIndep2_V0]
  have hstep : ∀ (P : (Mat3 K)ˣ) (X Y : V0 K),
      LinearIndependent K (![(1 : Mat3 K), X.1, Y.1] : Fin 3 → Mat3 K) →
      LinearIndependent K (![(1 : Mat3 K), (conjV0 P X).1, (conjV0 P Y).1] : Fin 3 → Mat3 K) := by
    intro P X Y hli
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg
    rw [Fin.sum_univ_three] at hg
    change g 0 • (1 : Mat3 K) + g 1 • (conjEquiv P X.1 - conjEquiv P X.1 2 2 • 1) +
      g 2 • (conjEquiv P Y.1 - conjEquiv P Y.1 2 2 • 1) = 0 at hg
    have hconj0 : conjEquiv P ((g 0 - g 1 * conjEquiv P X.1 2 2 - g 2 * conjEquiv P Y.1 2 2) • (1 : Mat3 K) +
        g 1 • X.1 + g 2 • Y.1) = 0 := by
      simp only [map_add, map_smul]
      have hI : conjEquiv P (1 : Mat3 K) = 1 := by simp [conjEquiv]
      rw [hI, ← hg]; module
    have h0 : (g 0 - g 1 * conjEquiv P X.1 2 2 - g 2 * conjEquiv P Y.1 2 2) • (1 : Mat3 K) +
        g 1 • X.1 + g 2 • Y.1 = 0 :=
      (conjEquiv P).injective (by rw [map_zero]; exact hconj0)
    have hall := hli ![g 0 - g 1 * conjEquiv P X.1 2 2 - g 2 * conjEquiv P Y.1 2 2, g 1, g 2] (by
      rw [Fin.sum_univ_three]; exact h0)
    have hg1 : g 1 = 0 := hall 1
    have hg2 : g 2 = 0 := hall 2
    have hg0 : g 0 = 0 := by have := hall 0; simp only [Matrix.cons_val_zero, hg1, hg2] at this; linear_combination this
    intro i; fin_cases i <;> assumption
  constructor
  · intro h
    have h' := hstep Q⁻¹ (conjV0 Q A) (conjV0 Q B) h
    have hA : conjV0 Q⁻¹ (conjV0 Q A) = A := (conjV0 Q).left_inv A
    have hB : conjV0 Q⁻¹ (conjV0 Q B) = B := (conjV0 Q).left_inv B
    rwa [hA, hB] at h'
  · exact hstep Q A B

private lemma card_goodPair4_conj (Q : (Mat3 K)ˣ) (X : V0 K) :
    (GoodPair4 (conjV0 Q X)).card = (GoodPair4 X).card := by
  symm
  apply Finset.card_bij (fun B _ => conjV0 Q B)
  · intro B hB
    rw [GoodPair4, Finset.mem_filter] at hB ⊢
    exact ⟨Finset.mem_univ _, (conjV0_linIndep2_iff Q X B).mpr hB.2.1, by rw [conjV0_zDim]; exact hB.2.2⟩
  · intro B1 _ B2 _ h; exact (conjV0 Q).injective h
  · intro Y hY
    rw [GoodPair4, Finset.mem_filter] at hY
    refine ⟨(conjV0 Q).symm Y, ?_, (conjV0 Q).apply_symm_apply Y⟩
    rw [GoodPair4, Finset.mem_filter]
    have hY' := (conjV0 Q).apply_symm_apply Y
    refine ⟨Finset.mem_univ _, (conjV0_linIndep2_iff Q X ((conjV0 Q).symm Y)).mp (by rw [hY']; exact hY.2.1), ?_⟩
    rw [← conjV0_zDim Q, hY']; exact hY.2.2

private lemma card_goodPair4_smul {t : K} (ht : t ≠ 0) (X : V0 K) :
    (GoodPair4 ⟨t • X.1, by simp [X.2]⟩).card = (GoodPair4 X).card := by
  congr 1; ext B
  simp only [GoodPair4, Finset.mem_filter, Finset.mem_univ, true_and]
  have hz : zDim (t • X.1) B.1 = zDim X.1 B.1 := by
    have hΔ : t * 1 - 0 * 0 ≠ 0 := by simpa using ht
    have h := zDim_gl2 hΔ X.1 B.1
    simpa using h
  have hli : LinearIndependent K (![t • X.1, B.1] : Fin 2 → Mat3 K) ↔
      LinearIndependent K (![X.1, B.1] : Fin 2 → Mat3 K) := by
    simp only [Fintype.linearIndependent_iff, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro h g hg i
      have h' := h ![t⁻¹ * g 0, g 1] (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul]
        rw [show t⁻¹ * g 0 * t = g 0 by field_simp [ht]]; exact hg)
      fin_cases i
      · exact (mul_eq_zero.mp (h' 0)).resolve_left (inv_ne_zero ht)
      · exact h' 1
    · intro h g hg i
      have h' := h ![g 0 * t, g 1] (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_smul]; exact hg)
      fin_cases i
      · exact (mul_eq_zero.mp (h' 0)).resolve_right ht
      · exact h' 1
  rw [hz, hli]

/-- Block decomposition of `V0 K` adapted to `E3 0 0`. -/
private def mkB00 (r c : Fin 2 → K) (D : Matrix (Fin 2) (Fin 2) K) : Mat3 K :=
  Matrix.of ![![0, r 0, r 1], ![c 0, D 0 0, D 0 1], ![c 1, D 1 0, D 1 1]]

private def eB00 : V0 K ≃ ((Fin 2 → K) × (Fin 2 → K) × Matrix (Fin 2) (Fin 2) K) where
  toFun B := (![B.1 0 1, B.1 0 2], ![B.1 1 0, B.1 2 0],
    Matrix.of ![![B.1 1 1 - B.1 0 0, B.1 1 2], ![B.1 2 1, -B.1 0 0]])
  invFun p := ⟨mkB00 p.1 p.2.1 p.2.2 - (p.2.2 1 1) • 1, by simp [mkB00]⟩
  left_inv B := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [mkB00, B.2]
  right_inv := fun ⟨r, c, D⟩ => by
    refine Prod.ext (by ext i; fin_cases i <;> simp [mkB00])
      (Prod.ext (by ext i; fin_cases i <;> simp [mkB00])
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [mkB00]))

private lemma eB00_symm_add (r c : Fin 2 → K) (D : Matrix (Fin 2) (Fin 2) K) :
    (eB00.symm (r, c, D)).1 + (D 1 1) • (1 : Mat3 K) = mkB00 r c D := by
  change (mkB00 r c D - (D 1 1) • 1) + (D 1 1) • 1 = mkB00 r c D
  exact sub_add_cancel _ _

private lemma badPair4_E00_iff (r c : Fin 2 → K) (D : Matrix (Fin 2) (Fin 2) K) :
    eB00.symm (r, c, D) ∈ BadPair4 ⟨E3 (K := K) 0 0, rfl⟩ ↔
      (¬ (r = 0 ∧ c = 0 ∧ ∃ a : K, D = a • 1)) ∧
      (∃ C₀ : Matrix (Fin 2) (Fin 2) K, C₀ ≠ 0 ∧ C₀.mulVec c = 0 ∧ C₀ᵀ.mulVec r = 0 ∧ C₀ * D = D * C₀) := by
  rw [BadPair4, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  have hli_iff : LinearIndependent K (![E3 (K := K) 0 0, (eB00.symm (r, c, D)).1] : Fin 2 → Mat3 K) ↔
      ¬ (r = 0 ∧ c = 0 ∧ ∃ a : K, D = a • 1) := by
    rw [← linIndep3_iff_linIndep2_V0 ⟨E3 0 0, rfl⟩ (eB00.symm (r, c, D))]
    constructor
    · rintro hli ⟨hr, hc, a, hD⟩
      have hB : (eB00.symm (r, c, D)).1 = -(a • E3 (K := K) 0 0) := by
        have hadd := eB00_symm_add r c D
        have hmk : mkB00 r c D = a • (1 : Mat3 K) - a • E3 (K := K) 0 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [mkB00, hr, hc, hD, E3]
        have hD11 : D 1 1 = a := by simp [hD]
        rw [hmk, hD11] at hadd
        have := eq_sub_of_add_eq hadd
        rw [this]; module
      exact one_ne_zero ((Fintype.linearIndependent_iff.mp hli ![0, a, 1] (by
        rw [Fin.sum_univ_three]
        change (0 : K) • (1 : Mat3 K) + a • E3 0 0 + (1 : K) • (eB00.symm (r, c, D)).1 = 0
        rw [hB]; module)) 2)
    · intro hnot
      rw [Fintype.linearIndependent_iff]; intro g hg
      rw [Fin.sum_univ_three] at hg
      change g 0 • (1 : Mat3 K) + g 1 • E3 0 0 + g 2 • (eB00.symm (r, c, D)).1 = 0 at hg
      have hg2 : g 2 = 0 := by
        by_contra h2
        have hmk_eq : mkB00 r c D = (D 1 1 - g 0 / g 2) • (1 : Mat3 K) + (-(g 1 / g 2)) • E3 (K := K) 0 0 := by
          have hsub : g 2 • (eB00.symm (r, c, D)).1 = (-g 0) • (1 : Mat3 K) + (-g 1) • E3 0 0 := by
            apply sub_eq_zero.mp; rw [← hg]; module
          have hB : (eB00.symm (r, c, D)).1 = (-(g 0 / g 2)) • (1 : Mat3 K) + (-(g 1 / g 2)) • E3 0 0 := by
            calc (eB00.symm (r, c, D)).1 = (g 2)⁻¹ • (g 2 • (eB00.symm (r, c, D)).1) := (inv_smul_smul₀ h2 _).symm
              _ = (g 2)⁻¹ • ((-g 0) • 1 + (-g 1) • E3 0 0) := by rw [hsub]
              _ = _ := by rw [smul_add, smul_smul, smul_smul]; congr 1 <;> congr 1 <;> ring
          rw [← eB00_symm_add r c D, hB]; module
        apply hnot
        refine ⟨by ext j; have := congrFun (congrFun hmk_eq 0) j.succ; fin_cases j <;> (simp [mkB00, E3] at this; exact this),
          by ext i; have := congrFun (congrFun hmk_eq i.succ) 0; fin_cases i <;> (simp [mkB00, E3] at this; exact this),
          D 1 1 - g 0 / g 2, ?_⟩
        ext i j; fin_cases i <;> fin_cases j
        · have := congrFun (congrFun hmk_eq 1) 1; simpa [mkB00, E3] using this
        · have := congrFun (congrFun hmk_eq 1) 2; simpa [mkB00, E3] using this
        · have := congrFun (congrFun hmk_eq 2) 1; simpa [mkB00, E3] using this
        · have := congrFun (congrFun hmk_eq 2) 2; simpa [mkB00, E3] using this
      rw [hg2, zero_smul, add_zero] at hg
      have hg0 : g 0 = 0 := by have := congrFun (congrFun hg 1) 1; simpa [E3] using this
      have hg1 : g 1 = 0 := by have := congrFun (congrFun hg 0) 0; simpa [E3, hg0] using this
      intro i; fin_cases i <;> assumption
  have hz_iff : 2 ≤ zDim (E3 (K := K) 0 0) (eB00.symm (r, c, D)).1 ↔
      ∃ C₀ : Matrix (Fin 2) (Fin 2) K, C₀ ≠ 0 ∧ C₀.mulVec c = 0 ∧ C₀ᵀ.mulVec r = 0 ∧ C₀ * D = D * C₀ := by
    have hshift : zDim (E3 (K := K) 0 0) (eB00.symm (r, c, D)).1 = zDim (E3 (K := K) 0 0) (mkB00 r c D) := by
      have := zDim_add_smul_one (E3 (K := K) 0 0) (eB00.symm (r, c, D)).1 0 (D 1 1)
      simpa [eB00_symm_add] using this.symm
    rw [hshift]
    constructor
    · intro h2
      have h1_lt : Module.finrank K (Submodule.span K ({(1 : Mat3 K)} : Set (Mat3 K))) <
          Module.finrank K (Z2 (E3 (K := K) 0 0) (mkB00 r c D)) := by
        rw [finrank_span_singleton one_ne_zero]; exact h2
      have hne_sub : Submodule.span K ({(1 : Mat3 K)} : Set (Mat3 K)) ≠ Z2 (E3 (K := K) 0 0) (mkB00 r c D) :=
        fun heq => by rw [heq] at h1_lt; exact lt_irrefl _ h1_lt
      have hle : Submodule.span K ({(1 : Mat3 K)} : Set (Mat3 K)) ≤ Z2 (E3 (K := K) 0 0) (mkB00 r c D) := by
        rw [Submodule.span_le]; rintro _ rfl
        exact ⟨by change E3 0 0 * 1 = 1 * E3 0 0; simp, by change mkB00 r c D * 1 = 1 * mkB00 r c D; simp⟩
      have hex : ∃ M : Mat3 K, M ∈ Z2 (E3 (K := K) 0 0) (mkB00 r c D) ∧
          M ∉ Submodule.span K ({(1 : Mat3 K)} : Set (Mat3 K)) := by
        by_contra hall; push Not at hall
        exact hne_sub (le_antisymm hle hall)
      obtain ⟨M, ⟨hME, hMB⟩, hM_not⟩ := hex
      let C : Mat3 K := M - (M 0 0) • 1
      have hC_ne : C ≠ 0 := fun h0 => hM_not (by
        have hM : M = (M 0 0) • 1 := sub_eq_zero.mp h0
        rw [hM]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      have hCE : E3 (K := K) 0 0 * C = C * E3 (K := K) 0 0 := by
        dsimp only [C]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; rw [hME]
      have hCB : mkB00 r c D * C = C * mkB00 r c D := by
        dsimp only [C]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; rw [hMB]
      have hc00 : C 0 0 = 0 := by simp [C]
      have hc01 : C 0 1 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hCE 0) 1
      have hc02 : C 0 2 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hCE 0) 2
      have hc10 : C 1 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun hCE 1) 0).symm
      have hc20 : C 2 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun hCE 2) 0).symm
      let C₀ : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![C 1 1, C 1 2], ![C 2 1, C 2 2]]
      refine ⟨C₀, ?_, ?_, ?_, ?_⟩
      · intro h0; apply hC_ne; ext i j; fin_cases i <;> fin_cases j <;>
          simp [hc00, hc01, hc02, hc10, hc20]
        · simpa [C₀] using congrFun (congrFun h0 0) 0
        · simpa [C₀] using congrFun (congrFun h0 0) 1
        · simpa [C₀] using congrFun (congrFun h0 1) 0
        · simpa [C₀] using congrFun (congrFun h0 1) 1
      · ext i; fin_cases i
        · have := congrFun (congrFun hCB 1) 0; simp [Matrix.mul_apply, Fin.sum_univ_three, mkB00, hc00, hc10, hc20] at this
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, C₀] using this.symm
        · have := congrFun (congrFun hCB 2) 0; simp [Matrix.mul_apply, Fin.sum_univ_three, mkB00, hc00, hc10, hc20] at this
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, C₀] using this.symm
      · ext j; fin_cases j
        · have := congrFun (congrFun hCB 0) 1; simp [Matrix.mul_apply, Fin.sum_univ_three, mkB00, hc00, hc01, hc02] at this
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, C₀, mul_comm] using this
        · have := congrFun (congrFun hCB 0) 2; simp [Matrix.mul_apply, Fin.sum_univ_three, mkB00, hc00, hc01, hc02] at this
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, C₀, mul_comm] using this
      · ext i j
        have hij := congrFun (congrFun hCB i.succ) j.succ
        simp only [Matrix.mul_apply, Fin.sum_univ_three] at hij
        fin_cases i <;> fin_cases j <;>
          (simp [mkB00, hc01, hc02, hc10, hc20] at hij;
           simp [C₀, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination -hij)
    · rintro ⟨C₀, hC0ne, hC0c, hC0r, hC0D⟩
      let C : Mat3 K := mkB00 0 0 C₀
      have hCE : E3 (K := K) 0 0 * C = C * E3 (K := K) 0 0 := by
        ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> simp [C, mkB00, E3]
      have hCB : mkB00 r c D * C = C * mkB00 r c D := by
        ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> simp [C, mkB00]
        · have := congrFun hC0r 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this; linear_combination this
        · have := congrFun hC0r 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this; linear_combination this
        · have := congrFun hC0c 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this; linear_combination -this
        · have := congrFun (congrFun hC0D 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination -this
        · have := congrFun (congrFun hC0D 0) 1; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination -this
        · have := congrFun hC0c 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this; linear_combination -this
        · have := congrFun (congrFun hC0D 1) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination -this
        · have := congrFun (congrFun hC0D 1) 1; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination -this
      have hCne : C ≠ 0 := fun h0 => hC0ne (by
        ext i j; have hij := congrFun (congrFun h0 i.succ) j.succ
        fin_cases i <;> fin_cases j <;> simpa [C, mkB00] using hij)
      have hli1C : LinearIndependent K (![(1 : Mat3 K), C] : Fin 2 → Mat3 K) := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
        have hg0 : g 0 = 0 := by have := congrFun (congrFun hg 0) 0; simpa [C, mkB00] using this
        have hg1 : g 1 = 0 := by rw [hg0, zero_smul, zero_add] at hg; exact (smul_eq_zero.mp hg).resolve_right hCne
        intro i; fin_cases i <;> assumption
      have hsub : Submodule.span K (Set.range (![(1 : Mat3 K), C] : Fin 2 → Mat3 K)) ≤ Z2 (E3 (K := K) 0 0) (mkB00 r c D) := by
        rw [Submodule.span_le]; rintro X ⟨i, rfl⟩; fin_cases i
        · exact ⟨by change E3 0 0 * 1 = 1 * E3 0 0; simp, by change mkB00 r c D * 1 = 1 * mkB00 r c D; simp⟩
        · exact ⟨hCE, hCB⟩
      have h2 := Submodule.finrank_mono hsub
      rwa [finrank_span_eq_card hli1C, Fintype.card_fin] at h2
  exact and_congr hli_iff hz_iff

/-- Case 2 helper for `BadPair4 E00`: existence of nonzero `C₀` annihilating `c` and commuting with `D`. -/
private lemma exists_C0_annihil_comm {c : Fin 2 → K} (hc : c ≠ 0) (D : Matrix (Fin 2) (Fin 2) K) :
    (∃ C₀ : Matrix (Fin 2) (Fin 2) K, C₀ ≠ 0 ∧ C₀.mulVec c = 0 ∧ C₀ * D = D * C₀) ↔
      ∃ lam : K, D.mulVec c = lam • c := by
  constructor
  · rintro ⟨C₀, hC0ne, hC0c, hC0D⟩
    have hDc : C₀.mulVec (D.mulVec c) = 0 := by
      rw [Matrix.mulVec_mulVec, hC0D, ← Matrix.mulVec_mulVec, hC0c, Matrix.mulVec_zero]
    -- `C₀` has a nonzero row `w ≠ 0`, and both `c` and `D *ᵥ c` are orthogonal to `w`:
    have hw_ex : ∃ w : Fin 2 → K, w ≠ 0 ∧ dotProduct w c = 0 ∧ dotProduct w (D.mulVec c) = 0 := by
      by_cases hr0 : (fun j => C₀ 0 j) ≠ 0
      · exact ⟨fun j => C₀ 0 j, hr0, congrFun hC0c 0, congrFun hDc 0⟩
      · push Not at hr0
        have hr1 : (fun j => C₀ 1 j) ≠ 0 := fun h1 => hC0ne (by
          ext i j; fin_cases i
          · exact congrFun hr0 j
          · exact congrFun h1 j)
        exact ⟨fun j => C₀ 1 j, hr1, congrFun hC0c 1, congrFun hDc 1⟩
    obtain ⟨w, hwne, hwc, hwDc⟩ := hw_ex
    simp only [dotProduct, Fin.sum_univ_two] at hwc hwDc
    have hdet : c 0 * D.mulVec c 1 - c 1 * D.mulVec c 0 = 0 := by
      by_cases hw0 : w 0 ≠ 0
      · have : w 0 * (c 0 * D.mulVec c 1 - c 1 * D.mulVec c 0) = 0 := by linear_combination D.mulVec c 1 * hwc - c 1 * hwDc
        exact (mul_eq_zero.mp this).resolve_left hw0
      · push Not at hw0
        have hw1 : w 1 ≠ 0 := fun h1 => hwne (by ext i; fin_cases i <;> assumption)
        have : w 1 * (c 0 * D.mulVec c 1 - c 1 * D.mulVec c 0) = 0 := by linear_combination c 0 * hwDc - D.mulVec c 0 * hwc
        exact (mul_eq_zero.mp this).resolve_left hw1
    by_cases hc0 : c 0 ≠ 0
    · refine ⟨D.mulVec c 0 / c 0, by
        ext i; fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_zero, Fin.mk_one]
        · field_simp [hc0]
        · field_simp [hc0]; linear_combination hdet⟩
    · push Not at hc0
      have hc1 : c 1 ≠ 0 := fun h1 => hc (by ext i; fin_cases i <;> assumption)
      have hDc0 : D.mulVec c 0 = 0 := by
        simp only [hc0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hdet
        exact hdet.resolve_left hc1
      refine ⟨D.mulVec c 1 / c 1, by
        ext i; fin_cases i
        · simp only [Fin.mk_zero, Pi.smul_apply, smul_eq_mul, hc0, hDc0, mul_zero]
        · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]; field_simp [hc1]⟩
  · rintro ⟨lam, hDc⟩
    have h0 := congrFun hDc 0
    have h1 := congrFun hDc 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    let cP : Fin 2 → K := ![c 1, -c 0]
    have hcP : cP ≠ 0 := fun h => hc (by ext i; fin_cases i; exact neg_eq_zero.mp (congrFun h 1); exact congrFun h 0)
    let mu : K := D 0 0 + D 1 1 - lam
    have hDTcP : Dᵀ.mulVec cP = mu • cP := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, cP, mu]
      · linear_combination -h1
      · linear_combination h0
    let M : Matrix (Fin 2) (Fin 2) K := D - mu • 1
    have hMdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
      have hM0 : cP 0 * M 0 0 + cP 1 * M 1 0 = 0 := by
        have := congrFun hDTcP 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M] at this ⊢; linear_combination this
      have hM1 : cP 0 * M 0 1 + cP 1 * M 1 1 = 0 := by
        have := congrFun hDTcP 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M] at this ⊢; linear_combination this
      by_cases h0ne : cP 0 ≠ 0
      · have : cP 0 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 0 := by linear_combination M 1 1 * hM0 - M 1 0 * hM1
        exact (mul_eq_zero.mp this).resolve_left h0ne
      · push Not at h0ne
        have h1ne : cP 1 ≠ 0 := fun h => hcP (by ext i; fin_cases i <;> assumption)
        have : cP 1 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 0 := by linear_combination M 0 0 * hM1 - M 0 1 * hM0
        exact (mul_eq_zero.mp this).resolve_left h1ne
    have hu_ex : ∃ u : Fin 2 → K, u ≠ 0 ∧ D.mulVec u = mu • u := by
      have hMu : ∀ u : Fin 2 → K, M.mulVec u = 0 → D.mulVec u = mu • u := fun u h => by
        ext i; have hi := congrFun h i
        fin_cases i <;> (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M] at hi ⊢; linear_combination hi)
      by_cases hrow0 : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0
      · refine ⟨![M 0 1, -M 0 0], fun h => ?_, hMu _ (by
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          · ring
          · linear_combination -hMdet)⟩
        rcases hrow0 with ha | hb
        · exact ha (neg_eq_zero.mp (congrFun h 1))
        · exact hb (congrFun h 0)
      · push Not at hrow0
        by_cases hrow1 : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0
        · refine ⟨![M 1 1, -M 1 0], fun h => ?_, hMu _ (by
            ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow0.1, hrow0.2]; ring)⟩
          rcases hrow1 with ha | hb
          · exact ha (neg_eq_zero.mp (congrFun h 1))
          · exact hb (congrFun h 0)
        · push Not at hrow1
          refine ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), hMu _ (by
            ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow0.1, hrow0.2, hrow1.1, hrow1.2])⟩
    obtain ⟨u, hu, hDu⟩ := hu_ex
    refine ⟨outer2 u cP, ?_, ?_, ?_⟩
    · intro h0
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hcP
      have hij := congrFun (congrFun h0 i) j
      simp [outer2] at hij
      exact hij.elim hi hj
    · ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, outer2, cP]; ring
    · ext i j
      have hui := congrFun hDu i
      have hcj := congrFun hDTcP j
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hui hcj
      simp [Matrix.mul_apply, Fin.sum_univ_two, outer2]
      calc u i * cP 0 * D 0 j + u i * cP 1 * D 1 j
          = u i * (D 0 j * cP 0 + D 1 j * cP 1) := by ring
        _ = u i * (mu * cP j) := by rw [hcj]
        _ = (mu * u i) * cP j := by ring
        _ = (D i 0 * u 0 + D i 1 * u 1) * cP j := by rw [← hui]
        _ = D i 0 * (u 0 * cP j) + D i 1 * (u 1 * cP j) := by ring

/-- Count of `BadPair4 ⟨E3 0 0, rfl⟩`. -/
private lemma card_badPair4_E00_rat :
    ((BadPair4 ⟨E3 (K := K) 0 0, rfl⟩).card : ℚ) =
      ((Fintype.card K : ℚ) ^ 4 - (Fintype.card K : ℚ)) +
      2 * ((Fintype.card K : ℚ) ^ 2 - 1) * (Fintype.card K : ℚ) ^ 3 +
      ((Fintype.card K : ℚ) ^ 2 - 1) ^ 2 * (Fintype.card K : ℚ) ^ 2 := by
  let S := Finset.univ.filter fun p : (Fin 2 → K) × (Fin 2 → K) × Matrix (Fin 2) (Fin 2) K =>
    (¬ (p.1 = 0 ∧ p.2.1 = 0 ∧ ∃ a : K, p.2.2 = a • 1)) ∧
    (∃ C₀ : Matrix (Fin 2) (Fin 2) K, C₀ ≠ 0 ∧ C₀.mulVec p.2.1 = 0 ∧ C₀ᵀ.mulVec p.1 = 0 ∧ C₀ * p.2.2 = p.2.2 * C₀)
  have hS_eq : (BadPair4 ⟨E3 (K := K) 0 0, rfl⟩).card = S.card := by
    symm
    apply Finset.card_bij (fun p _ => eB00.symm p)
    · intro p hp; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact (badPair4_E00_iff p.1 p.2.1 p.2.2).mpr hp
    · intro p1 _ p2 _ h; exact eB00.symm.injective h
    · intro B hB; refine ⟨eB00 B, ?_, eB00.symm_apply_apply B⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hB' : eB00.symm (eB00 B) ∈ BadPair4 ⟨E3 (K := K) 0 0, rfl⟩ := by rwa [eB00.symm_apply_apply]
      exact (badPair4_E00_iff _ _ _).mp hB'
  let S1 := S.filter fun p => p.1 = 0 ∧ p.2.1 = 0
  let S2 := S.filter fun p => p.1 = 0 ∧ p.2.1 ≠ 0
  let S3 := S.filter fun p => p.1 ≠ 0 ∧ p.2.1 = 0
  let S4 := S.filter fun p => p.1 ≠ 0 ∧ p.2.1 ≠ 0
  have hpart : S.card = S1.card + S2.card + S3.card + S4.card := by
    have hu : S = S1 ∪ S2 ∪ S3 ∪ S4 := by
      ext p; simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : p.1 = 0 <;> by_cases h2 : p.2.1 = 0 <;> tauto
    have hd12 : Disjoint S1 S2 := by rw [Finset.disjoint_left]; intro p h1 h2; simp [S1, S2] at h1 h2; exact h2.2.2 h1.2.2
    have hd12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_union_left.mpr
      ⟨by rw [Finset.disjoint_left]; intro p h1 h2; simp [S1, S3] at h1 h2; exact h2.2.1 h1.2.1,
       by rw [Finset.disjoint_left]; intro p h1 h2; simp [S2, S3] at h1 h2; exact h2.2.1 h1.2.1⟩
    have hd123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨by rw [Finset.disjoint_left]; intro p h1 h2; simp [S1, S4] at h1 h2; exact h2.2.1 h1.2.1,
         by rw [Finset.disjoint_left]; intro p h1 h2; simp [S2, S4] at h1 h2; exact h2.2.1 h1.2.1⟩,
       by rw [Finset.disjoint_left]; intro p h1 h2; simp [S3, S4] at h1 h2; exact h2.2.2 h1.2.2⟩
    rw [hu, Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]
  have hS1 : (S1.card : ℚ) = (Fintype.card K : ℚ) ^ 4 - (Fintype.card K : ℚ) := by
    let Sc : Finset (Matrix (Fin 2) (Fin 2) K) := Finset.univ.image fun c : K => c • (1 : Matrix (Fin 2) (Fin 2) K)
    have hcard : S1.card = (Finset.univ \ Sc).card := by
      apply Finset.card_bij (fun p _ => p.2.2)
      · intro p hp; dsimp only [S1, S] at hp; simp only [Sc, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
          Finset.mem_image, true_and, not_exists] at hp ⊢
        intro a ha; exact hp.1.1 ⟨hp.2.1, hp.2.2, a, ha.symm⟩
      · intro p1 h1 p2 h2 heq; simp only [S1, Finset.mem_filter] at h1 h2
        exact Prod.ext (h1.2.1.trans h2.2.1.symm) (Prod.ext (h1.2.2.trans h2.2.2.symm) heq)
      · intro D hD; simp only [Sc, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists] at hD
        refine ⟨(0, 0, D), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, fun ⟨_, _, a, ha⟩ => hD a ha.symm, ⟨1, one_ne_zero, by simp, by simp, by simp⟩⟩, rfl, rfl⟩
    have hmat2 : Fintype.card (Matrix (Fin 2) (Fin 2) K) = Fintype.card K ^ 4 := by
      rw [show Fintype.card (Matrix (Fin 2) (Fin 2) K) = Fintype.card (Fin 2 → Fin 2 → K) from rfl]
      simp [Fintype.card_fun, ← pow_mul]
    have hSc : Sc.card = Fintype.card K := by
      rw [Finset.card_image_of_injective _ (fun c1 c2 h => by have := congrFun (congrFun h 0) 0; simpa using this), Finset.card_univ]
    have h1 : 1 ≤ Fintype.card K := by have := two_le_card_field (K := K); omega
    have hle : Fintype.card K ≤ Fintype.card K ^ 4 := le_trans (by simp) (Nat.pow_le_pow_right h1 (show 1 ≤ 4 by omega))
    rw [hcard, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, hmat2, hSc, Nat.cast_sub hle]
    push_cast; ring
  have hS2 : S2.card = (Fintype.card K ^ 2 - 1) * Fintype.card K ^ 3 := by
    have hfib := card_eq_card_mul_of_fiber S2 (Finset.univ.filter fun c : Fin 2 → K => c ≠ 0)
      (fun p => p.2.1) (Fintype.card K ^ 3)
      (fun p hp => by simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.2.2)
      (fun c hc => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        have hfib_eq : (S2.filter fun p => p.2.1 = c).card =
            (Finset.univ.filter fun D : Matrix (Fin 2) (Fin 2) K => ∃ lam : K, D.mulVec c = lam • c).card := by
          apply Finset.card_bij (fun p _ => p.2.2)
          · intro p hp; dsimp only [S2, S] at hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            obtain ⟨⟨⟨-, ⟨C₀, hC0ne, hC0c, -, hC0D⟩⟩, -, -⟩, rfl⟩ := hp
            exact (exists_C0_annihil_comm hc p.2.2).mp ⟨C₀, hC0ne, hC0c, hC0D⟩
          · intro p1 h1 p2 h2 heq; simp only [S2, Finset.mem_filter] at h1 h2
            exact Prod.ext (h1.1.2.1.trans h2.1.2.1.symm) (Prod.ext (h1.2.trans h2.2.symm) heq)
          · intro D hD; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
            obtain ⟨C₀, hC0ne, hC0c, hC0D⟩ := (exists_C0_annihil_comm hc D).mpr hD
            refine ⟨(0, c, D), ?_, rfl⟩
            rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
            exact ⟨⟨⟨Finset.mem_univ _, fun h => hc h.2.1, ⟨C₀, hC0ne, hC0c, by simp, hC0D⟩⟩, rfl, hc⟩, rfl⟩
        rw [hfib_eq]
        -- Bijection with `K × K × K` (choose eigenvalue `lam` and the non-pivot column of `D`):
        have hK3 : (Finset.univ : Finset (K × K × K)).card = Fintype.card K ^ 3 := by
          simp [Fintype.card_prod]; ring
        rw [← hK3]
        symm
        by_cases hc0 : c 0 ≠ 0
        · apply Finset.card_bij (fun t _ => Matrix.of ![![(t.1 * c 0 - t.2.1 * c 1) / c 0, t.2.1],
              ![(t.1 * c 1 - t.2.2 * c 1) / c 0, t.2.2]])
          · rintro ⟨lam, d01, d11⟩ _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨lam, by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp [hc0] <;> ring⟩
          · rintro ⟨l1, a1, b1⟩ _ ⟨l2, a2, b2⟩ _ heq
            have ha : a1 = a2 := by simpa using congrFun (congrFun heq 0) 1
            have hb : b1 = b2 := by simpa using congrFun (congrFun heq 1) 1
            have h00 := congrFun (congrFun heq 0) 0; simp [ha] at h00
            have hl : l1 = l2 := by
              have : (l1 - l2) * c 0 = 0 := by field_simp [hc0] at h00; linear_combination h00
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hc0)
            exact Prod.ext hl (Prod.ext ha hb)
          · intro D hD; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
            obtain ⟨lam, hDc⟩ := hD
            have h0 := congrFun hDc 0; have h1 := congrFun hDc 1
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
            refine ⟨(lam, D 0 1, D 1 1), Finset.mem_univ _, ?_⟩
            ext i j; fin_cases i <;> fin_cases j <;> simp
            · field_simp [hc0]; linear_combination -h0
            · field_simp [hc0]; linear_combination -h1
        · push Not at hc0
          have hc1 : c 1 ≠ 0 := fun h1 => hc (by ext i; fin_cases i <;> assumption)
          apply Finset.card_bij (fun t _ => Matrix.of ![![t.2.1, 0], ![t.2.2, t.1]])
          · rintro ⟨lam, d00, d10⟩ _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨lam, by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc0]⟩
          · rintro ⟨l1, a1, b1⟩ _ ⟨l2, a2, b2⟩ _ heq
            exact Prod.ext (by simpa using congrFun (congrFun heq 1) 1)
              (Prod.ext (by simpa using congrFun (congrFun heq 0) 0) (by simpa using congrFun (congrFun heq 1) 0))
          · intro D hD; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
            obtain ⟨lam, hDc⟩ := hD
            have h0 := congrFun hDc 0; have h1 := congrFun hDc 1
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc0] at h0 h1
            have hd01 : D 0 1 = 0 := h0.resolve_right hc1
            have hd11 : D 1 1 = lam := h1.resolve_right hc1
            refine ⟨(lam, D 0 0, D 1 0), Finset.mem_univ _, ?_⟩
            ext i j; fin_cases i <;> fin_cases j <;> simp [hd01, hd11])
    rw [hfib, card_vec2_ne_zero]
  have hS3 : S3.card = S2.card := by
    apply Finset.card_bij (fun p _ => (0, p.1, p.2.2ᵀ))
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      rw [Finset.mem_filter, Finset.mem_filter]
      obtain ⟨⟨-, -, ⟨C₀, hC0ne, -, hC0r, hC0D⟩⟩, hrne, -⟩ := hp
      exact ⟨⟨Finset.mem_univ _, fun h => hrne h.2.1, ⟨C₀ᵀ, fun h => hC0ne (by rw [← Matrix.transpose_transpose C₀, h]; rfl),
        hC0r, by simp, by rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hC0D]⟩⟩, rfl, hrne⟩
    · intro p1 h1 p2 h2 heq; simp only [S3, Finset.mem_filter] at h1 h2
      have hr : p1.1 = p2.1 := congrArg (fun q => q.2.1) heq
      have hD : p1.2.2 = p2.2.2 := by
        have hT : p1.2.2ᵀ = p2.2.2ᵀ := congrArg (fun q => q.2.2) heq
        rw [← Matrix.transpose_transpose p1.2.2, hT, Matrix.transpose_transpose]
      exact Prod.ext hr (Prod.ext (h1.2.2.trans h2.2.2.symm) hD)
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_filter] at hq
      obtain ⟨⟨-, -, ⟨C₀, hC0ne, hC0c, -, hC0D⟩⟩, hq1, hq2⟩ := hq
      refine ⟨(q.2.1, 0, q.2.2ᵀ), ?_, Prod.ext hq1.symm (Prod.ext rfl (Matrix.transpose_transpose q.2.2))⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, fun h => hq2 h.1, ⟨C₀ᵀ, fun h => hC0ne (by rw [← Matrix.transpose_transpose C₀, h]; rfl),
        by simp, by simpa using hC0c, by rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hC0D]⟩⟩, hq2, rfl⟩
  have hS4 : S4.card = (Fintype.card K ^ 2 - 1) ^ 2 * Fintype.card K ^ 2 := by
    let Base := (Finset.univ.filter fun r : Fin 2 → K => r ≠ 0) ×ˢ (Finset.univ.filter fun c : Fin 2 → K => c ≠ 0)
    have hfib := card_eq_card_mul_of_fiber S4 Base (fun p => (p.1, p.2.1)) (Fintype.card K ^ 2)
      (fun p hp => by simp only [S4, Base, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢; exact hp.2)
      (fun rc hrc => by
        simp only [Base, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hrc
        obtain ⟨hr, hc⟩ := hrc
        let rP : Fin 2 → K := ![rc.1 1, -rc.1 0]
        let cP : Fin 2 → K := ![rc.2 1, -rc.2 0]
        have hrP : rP ≠ 0 := fun h => hr (by ext i; fin_cases i; exact neg_eq_zero.mp (congrFun h 1); exact congrFun h 0)
        have hcP : cP ≠ 0 := fun h => hc (by ext i; fin_cases i; exact neg_eq_zero.mp (congrFun h 1); exact congrFun h 0)
        let P : Matrix (Fin 2) (Fin 2) K := outer2 rP cP
        have hP_ne : P ≠ 0 := fun h0 => by
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hrP; obtain ⟨j, hj⟩ := Function.ne_iff.mp hcP
          have hij := congrFun (congrFun h0 i) j; simp [P, outer2] at hij; exact hij.elim hi hj
        have hP_nsc : ∀ a : K, P ≠ a • 1 := fun a ha => by
          have hdet0 : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 0 := by simp [P, outer2]; ring
          have ha2 : a * a = 0 := by
            have h00 : P 0 0 = a := by simp [ha]
            have h11 : P 1 1 = a := by simp [ha]
            have h01 : P 0 1 = 0 := by simp [ha]
            have h10 : P 1 0 = 0 := by simp [ha]
            rw [h00, h11, h01, h10] at hdet0; linear_combination hdet0
          have ha0 : a = 0 := mul_self_eq_zero.mp ha2
          rw [ha0, zero_smul] at ha; exact hP_ne ha
        have hfib_iff : ∀ D : Matrix (Fin 2) (Fin 2) K,
            (∃ C₀ : Matrix (Fin 2) (Fin 2) K, C₀ ≠ 0 ∧ C₀.mulVec rc.2 = 0 ∧ C₀ᵀ.mulVec rc.1 = 0 ∧ C₀ * D = D * C₀) ↔
              P * D = D * P := by
          intro D; constructor
          · rintro ⟨C₀, hC0ne, hC0c, hC0r, hC0D⟩
            -- `C₀ *ᵥ c = 0` and `C₀ᵀ *ᵥ r = 0` forces `C₀ = t • P` for some `t ≠ 0`!
            have hC0_eq : ∃ t : K, C₀ = t • P := by
              have hc0 := congrFun hC0c 0; have hc1 := congrFun hC0c 1
              have hr0 := congrFun hC0r 0; have hr1 := congrFun hC0r 1
              simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hc0 hc1 hr0 hr1
              obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hrP
              obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hcP
              have hj0' : cP j0 ≠ 0 := hj0
              let u : Fin 2 → K := fun i => C₀ i j0 / cP j0
              have hrow : ∀ i j : Fin 2, C₀ i j = u i * cP j := fun i j => by
                dsimp only [u]; rw [div_mul_eq_mul_div, eq_div_iff hj0']
                fin_cases i <;> fin_cases j0 <;> fin_cases j <;> simp [cP]
                · linear_combination hc0
                · linear_combination -hc0
                · linear_combination hc1
                · linear_combination -hc1
              have hur : rc.1 0 * u 0 + rc.1 1 * u 1 = 0 := by
                have h0 : rc.1 0 * C₀ 0 j0 + rc.1 1 * C₀ 1 j0 = 0 := by
                  fin_cases j0 <;> simp only [Fin.mk_zero, Fin.mk_one]
                  · linear_combination hr0
                  · linear_combination hr1
                calc rc.1 0 * u 0 + rc.1 1 * u 1
                    = (rc.1 0 * C₀ 0 j0 + rc.1 1 * C₀ 1 j0) / cP j0 := by dsimp only [u]; ring
                  _ = 0 := by rw [h0, zero_div]
              refine ⟨u i0 / rP i0, ?_⟩
              ext i j
              simp only [Matrix.smul_apply, P, outer2, Matrix.of_apply, smul_eq_mul, hrow i j]
              have hi0' : rP i0 ≠ 0 := hi0
              have hu : u i = (u i0 / rP i0) * rP i := by
                rw [div_mul_eq_mul_div, eq_div_iff hi0']
                fin_cases i0 <;> fin_cases i <;> simp [rP]
                · linear_combination hur
                · linear_combination -hur
              rw [hu]; ring
            obtain ⟨t, rfl⟩ := hC0_eq
            have ht : t ≠ 0 := fun h0 => hC0ne (by simp [h0])
            simp only [smul_mul_assoc, mul_smul_comm] at hC0D
            exact smul_right_injective (Matrix (Fin 2) (Fin 2) K) ht hC0D
          · intro hPD
            exact ⟨P, hP_ne, by ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, P, outer2, cP]; ring,
              by ext j; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, P, outer2, rP]; ring, hPD⟩
        have hK2 : (Finset.univ : Finset (K × K)).card = Fintype.card K ^ 2 := by
          simp [Fintype.card_prod, sq]
        rw [← hK2]; symm
        apply Finset.card_bij (fun ab _ => (rc.1, rc.2, ab.1 • 1 + ab.2 • P))
        · rintro ⟨a, b⟩ _
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨⟨Finset.mem_univ _, fun h => hr h.1, (hfib_iff _).mpr (by simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul])⟩, hr, hc⟩, rfl⟩
        · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
          have hD : a1 • (1 : Matrix (Fin 2) (Fin 2) K) + b1 • P = a2 • 1 + b2 • P := congrArg (fun p => p.2.2) heq
          have hb : b1 = b2 := by
            by_contra hne
            apply hP_nsc ((a2 - a1) / (b1 - b2))
            have hdiff : (b1 - b2) • P = (a2 - a1) • (1 : Matrix (Fin 2) (Fin 2) K) := by
              have h0 := sub_eq_zero.mpr hD
              exact sub_eq_zero.mp (show (b1 - b2) • P - (a2 - a1) • 1 = 0 by rw [← h0]; module)
            calc P = (b1 - b2)⁻¹ • ((b1 - b2) • P) := (inv_smul_smul₀ (sub_ne_zero.mpr hne) _).symm
              _ = (b1 - b2)⁻¹ • ((a2 - a1) • (1 : Matrix (Fin 2) (Fin 2) K)) := by rw [hdiff]
              _ = _ := by rw [smul_smul]; congr 1; ring
          have ha : a1 = a2 := by rw [hb] at hD; have := congrFun (congrFun hD 0) 0; simp at this; linear_combination this
          exact Prod.ext ha hb
        · rintro ⟨r', c', D⟩ hp
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hp
          obtain ⟨⟨⟨-, -, hC0⟩, -, -⟩, heq⟩ := hp
          have hr' : r' = rc.1 := congrArg Prod.fst heq
          have hc' : c' = rc.2 := congrArg Prod.snd heq
          subst hr'; subst hc'
          obtain ⟨α, β, rfl⟩ := mat2_comm_eq_span hP_nsc ((hfib_iff D).mp hC0)
          exact ⟨(α, β), Finset.mem_univ _, rfl⟩)
    rw [hfib, Finset.card_product, card_vec2_ne_zero, ← sq]
  have h1 : 1 ≤ Fintype.card K ^ 2 := by have := two_le_card_field (K := K); nlinarith
  have hrat : (S.card : ℚ) = (S1.card : ℚ) + (S2.card : ℚ) + (S3.card : ℚ) + (S4.card : ℚ) := by exact_mod_cast hpart
  rw [hS_eq, hrat, hS1, hS3, hS2, hS4]
  push_cast [Nat.cast_sub h1]
  ring

/-- Coordinates on `V0 K` adapted to `E3 0 1`. -/
private def mkB01 (b01 x0 x1 x2 x3 x4 x5 x6 : K) : Mat3 K :=
  Matrix.of ![![0, b01, x0], ![x1, x2, x3], ![x4, x5, x6]]

private def eB01 : V0 K ≃ (K × K × K × K × K × K × K × K) where
  toFun B := (B.1 0 1, B.1 0 2, B.1 1 0, B.1 1 1 - B.1 0 0, B.1 1 2, B.1 2 0, B.1 2 1, -B.1 0 0)
  invFun p := ⟨mkB01 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 -
      p.2.2.2.2.2.2.2 • 1, by simp [mkB01]⟩
  left_inv B := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [mkB01, B.2]
  right_inv := fun ⟨b01, x0, x1, x2, x3, x4, x5, x6⟩ => by
    simp [mkB01]

private lemma eB01_symm_add (b01 x0 x1 x2 x3 x4 x5 x6 : K) :
    (eB01.symm (b01, x0, x1, x2, x3, x4, x5, x6)).1 + x6 • (1 : Mat3 K) = mkB01 b01 x0 x1 x2 x3 x4 x5 x6 := by
  change (mkB01 b01 x0 x1 x2 x3 x4 x5 x6 - x6 • 1) + x6 • 1 = mkB01 b01 x0 x1 x2 x3 x4 x5 x6
  exact sub_add_cancel _ _

/-- Commutation condition for `BadPair4 ⟨E3 0 1, rfl⟩` in coordinates `(x0, x1, x2, x3, x4, x5, x6)`. -/
private def CondE01 (x0 x1 x2 x3 x4 x5 x6 : K) : Prop :=
  ∃ p q r s : K, (p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0 ∨ s ≠ 0) ∧
    p * x1 + q * x4 = 0 ∧
    p * x2 + q * x5 = x0 * r ∧
    p * x3 + q * x6 = x0 * s ∧
    x1 * p + x3 * r = 0 ∧
    x1 * q + x3 * s = 0 ∧
    r * x1 + s * x4 = 0 ∧
    r * x2 + s * x5 = x4 * p + x6 * r ∧
    r * x3 = x4 * q

private lemma badPair4_E01_iff (b01 x0 x1 x2 x3 x4 x5 x6 : K) :
    eB01.symm (b01, x0, x1, x2, x3, x4, x5, x6) ∈ BadPair4 ⟨E3 (K := K) 0 1, rfl⟩ ↔
      (x0 ≠ 0 ∨ x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0 ∨ x4 ≠ 0 ∨ x5 ≠ 0 ∨ x6 ≠ 0) ∧
      CondE01 x0 x1 x2 x3 x4 x5 x6 := by
  rw [BadPair4, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  have hli_iff : LinearIndependent K (![E3 (K := K) 0 1, (eB01.symm (b01, x0, x1, x2, x3, x4, x5, x6)).1] : Fin 2 → Mat3 K) ↔
      (x0 ≠ 0 ∨ x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0 ∨ x4 ≠ 0 ∨ x5 ≠ 0 ∨ x6 ≠ 0) := by
    rw [← linIndep3_iff_linIndep2_V0 ⟨E3 0 1, rfl⟩ (eB01.symm (b01, x0, x1, x2, x3, x4, x5, x6))]
    constructor
    · intro hli
      by_contra hall; push Not at hall
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hall
      have hB : (eB01.symm (b01, 0, 0, 0, 0, 0, 0, 0)).1 = b01 • E3 (K := K) 0 1 := by
        have h := eB01_symm_add b01 (0 : K) 0 0 0 0 0 0
        simp only [zero_smul, add_zero] at h
        rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [mkB01, E3]
      exact one_ne_zero ((Fintype.linearIndependent_iff.mp hli ![0, -b01, 1] (by
        rw [Fin.sum_univ_three]
        change (0 : K) • (1 : Mat3 K) + (-b01) • E3 0 1 + (1 : K) • (eB01.symm (b01, 0, 0, 0, 0, 0, 0, 0)).1 = 0
        rw [hB]; module)) 2)
    · intro hne
      rw [Fintype.linearIndependent_iff]; intro g hg
      rw [Fin.sum_univ_three] at hg
      change g 0 • (1 : Mat3 K) + g 1 • E3 0 1 + g 2 • (eB01.symm (b01, x0, x1, x2, x3, x4, x5, x6)).1 = 0 at hg
      have hg2 : g 2 = 0 := by
        by_contra h2
        have hmk : mkB01 b01 x0 x1 x2 x3 x4 x5 x6 = (x6 - g 0 / g 2) • (1 : Mat3 K) + (-(g 1 / g 2)) • E3 (K := K) 0 1 := by
          have hsub : g 2 • (eB01.symm (b01, x0, x1, x2, x3, x4, x5, x6)).1 = (-g 0) • (1 : Mat3 K) + (-g 1) • E3 0 1 := by
            apply sub_eq_zero.mp; rw [← hg]; module
          have hB : (eB01.symm (b01, x0, x1, x2, x3, x4, x5, x6)).1 = (-(g 0 / g 2)) • (1 : Mat3 K) + (-(g 1 / g 2)) • E3 0 1 := by
            calc _ = (g 2)⁻¹ • (g 2 • (eB01.symm (b01, x0, x1, x2, x3, x4, x5, x6)).1) := (inv_smul_smul₀ h2 _).symm
              _ = (g 2)⁻¹ • ((-g 0) • 1 + (-g 1) • E3 0 1) := by rw [hsub]
              _ = _ := by rw [smul_add, smul_smul, smul_smul]; congr 1 <;> congr 1 <;> ring
          rw [← eB01_symm_add, hB]; module
        have hc0 : x6 - g 0 / g 2 = 0 := by have := congrFun (congrFun hmk 0) 0; simpa [mkB01, E3] using this.symm
        rw [hc0, zero_smul, zero_add] at hmk
        rcases hne with h | h | h | h | h | h | h
        · exact h (by simpa [mkB01, E3] using congrFun (congrFun hmk 0) 2)
        · exact h (by simpa [mkB01, E3] using congrFun (congrFun hmk 1) 0)
        · exact h (by simpa [mkB01, E3] using congrFun (congrFun hmk 1) 1)
        · exact h (by simpa [mkB01, E3] using congrFun (congrFun hmk 1) 2)
        · exact h (by simpa [mkB01, E3] using congrFun (congrFun hmk 2) 0)
        · exact h (by simpa [mkB01, E3] using congrFun (congrFun hmk 2) 1)
        · exact h (by simpa [mkB01, E3] using congrFun (congrFun hmk 2) 2)
      rw [hg2, zero_smul, add_zero] at hg
      have hg0 : g 0 = 0 := by have := congrFun (congrFun hg 0) 0; simpa [E3] using this
      have hg1 : g 1 = 0 := by have := congrFun (congrFun hg 0) 1; simpa [E3, hg0] using this
      intro i; fin_cases i <;> assumption
  have hz_iff : 2 ≤ zDim (E3 (K := K) 0 1) (eB01.symm (b01, x0, x1, x2, x3, x4, x5, x6)).1 ↔
      CondE01 x0 x1 x2 x3 x4 x5 x6 := by
    have hshift : zDim (E3 (K := K) 0 1) (eB01.symm (b01, x0, x1, x2, x3, x4, x5, x6)).1 =
        zDim (E3 (K := K) 0 1) (mkB01 b01 x0 x1 x2 x3 x4 x5 x6) := by
      have := zDim_add_smul_one (E3 (K := K) 0 1) (eB01.symm (b01, x0, x1, x2, x3, x4, x5, x6)).1 0 x6
      simpa [eB01_symm_add] using this.symm
    rw [hshift]
    constructor
    · intro h2
      have h1_lt : Module.finrank K (Submodule.span K ({(1 : Mat3 K)} : Set (Mat3 K))) <
          Module.finrank K (Z2 (E3 (K := K) 0 1) (mkB01 b01 x0 x1 x2 x3 x4 x5 x6)) := by
        rw [finrank_span_singleton one_ne_zero]; exact h2
      have hle : Submodule.span K ({(1 : Mat3 K)} : Set (Mat3 K)) ≤
          Z2 (E3 (K := K) 0 1) (mkB01 b01 x0 x1 x2 x3 x4 x5 x6) := by
        rw [Submodule.span_le]; rintro _ rfl
        exact ⟨by change E3 0 1 * 1 = 1 * E3 0 1; simp, by change mkB01 _ _ _ _ _ _ _ _ * 1 = 1 * mkB01 _ _ _ _ _ _ _ _; simp⟩
      have hex : ∃ M : Mat3 K, M ∈ Z2 (E3 (K := K) 0 1) (mkB01 b01 x0 x1 x2 x3 x4 x5 x6) ∧
          M ∉ Submodule.span K ({(1 : Mat3 K)} : Set (Mat3 K)) := by
        by_contra hall; push Not at hall
        have heq := le_antisymm hle hall
        rw [heq] at h1_lt; exact lt_irrefl _ h1_lt
      obtain ⟨M, ⟨hME, hMB⟩, hM_not⟩ := hex
      let C : Mat3 K := M - (M 0 0) • 1
      have hC_ne : C ≠ 0 := fun h0 => hM_not (by
        have hM : M = (M 0 0) • 1 := sub_eq_zero.mp h0
        rw [hM]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      have hCE : E3 (K := K) 0 1 * C = C * E3 (K := K) 0 1 := by
        dsimp only [C]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; rw [hME]
      have hCB : mkB01 b01 x0 x1 x2 x3 x4 x5 x6 * C = C * mkB01 b01 x0 x1 x2 x3 x4 x5 x6 := by
        dsimp only [C]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; rw [hMB]
      have hc00 : C 0 0 = 0 := by simp [C]
      have hc10 : C 1 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hCE 0) 0
      have hc11 : C 1 1 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three, hc00] using (congrFun (congrFun hCE 0) 1)
      have hc12 : C 1 2 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hCE 0) 2
      have hc20 : C 2 0 = 0 := by simpa [E3, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun hCE 2) 1).symm
      refine ⟨C 0 1, C 0 2, C 2 1, C 2 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · by_contra hall; push Not at hall
        apply hC_ne; ext i j; fin_cases i <;> fin_cases j <;>
          simp [hc00, hc10, hc11, hc12, hc20, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2]
      · have := congrFun (congrFun hCB 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_three, mkB01, hc00, hc10, hc20] at this; linear_combination -this
      · have := congrFun (congrFun hCB 0) 1; simp [Matrix.mul_apply, Fin.sum_univ_three, mkB01, hc00, hc11, hc10, hc20] at this; linear_combination -this
      · have := congrFun (congrFun hCB 0) 2; simp [Matrix.mul_apply, Fin.sum_univ_three, mkB01, hc00, hc12, hc10, hc20] at this; linear_combination -this
      · have := congrFun (congrFun hCB 1) 1; simp [Matrix.mul_apply, Fin.sum_univ_three, mkB01, hc10, hc11, hc12] at this; linear_combination this
      · have := congrFun (congrFun hCB 1) 2; simp [Matrix.mul_apply, Fin.sum_univ_three, mkB01, hc10, hc11, hc12] at this; linear_combination this
      · have := congrFun (congrFun hCB 2) 0; simp [Matrix.mul_apply, Fin.sum_univ_three, mkB01, hc00, hc10, hc20] at this; linear_combination -this
      · have := congrFun (congrFun hCB 2) 1; simp [Matrix.mul_apply, Fin.sum_univ_three, mkB01, hc11, hc20] at this; linear_combination -this
      · have := congrFun (congrFun hCB 2) 2; simp [Matrix.mul_apply, Fin.sum_univ_three, mkB01, hc12, hc20] at this; linear_combination -this
    · rintro ⟨p, q, r, s, hne, e1, e2, e3, e4, e5, e6, e7, e8⟩
      let C : Mat3 K := Matrix.of ![![0, p, q], ![0, 0, 0], ![0, r, s]]
      have hCE : E3 (K := K) 0 1 * C = C * E3 (K := K) 0 1 := by
        ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> simp [C, E3]
      have hCB : mkB01 b01 x0 x1 x2 x3 x4 x5 x6 * C = C * mkB01 b01 x0 x1 x2 x3 x4 x5 x6 := by
        ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> simp [C, mkB01]
        · linear_combination -e1
        · linear_combination -e2
        · linear_combination -e3
        · linear_combination e4
        · linear_combination e5
        · linear_combination -e6
        · linear_combination -e7
        · linear_combination -e8
      have hCne : C ≠ 0 := fun h0 => by
        rcases hne with h | h | h | h
        · exact h (by simpa [C] using congrFun (congrFun h0 0) 1)
        · exact h (by simpa [C] using congrFun (congrFun h0 0) 2)
        · exact h (by simpa [C] using congrFun (congrFun h0 2) 1)
        · exact h (by simpa [C] using congrFun (congrFun h0 2) 2)
      have hli1C : LinearIndependent K (![(1 : Mat3 K), C] : Fin 2 → Mat3 K) := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
        have hg0 : g 0 = 0 := by have := congrFun (congrFun hg 0) 0; simpa [C] using this
        have hg1 : g 1 = 0 := by rw [hg0, zero_smul, zero_add] at hg; exact (smul_eq_zero.mp hg).resolve_right hCne
        intro i; fin_cases i <;> assumption
      have hsub : Submodule.span K (Set.range (![(1 : Mat3 K), C] : Fin 2 → Mat3 K)) ≤
          Z2 (E3 (K := K) 0 1) (mkB01 b01 x0 x1 x2 x3 x4 x5 x6) := by
        rw [Submodule.span_le]; rintro X ⟨i, rfl⟩; fin_cases i
        · exact ⟨by change E3 0 1 * 1 = 1 * E3 0 1; simp, by change mkB01 _ _ _ _ _ _ _ _ * 1 = 1 * mkB01 _ _ _ _ _ _ _ _; simp⟩
        · exact ⟨hCE, hCB⟩
      have h2 := Submodule.finrank_mono hsub
      rwa [finrank_span_eq_card hli1C, Fintype.card_fin] at h2
  exact and_congr hli_iff hz_iff

/-- Count of `BadPair4 ⟨E3 0 1, rfl⟩`. -/
private lemma card_badPair4_E01_rat :
    ((BadPair4 ⟨E3 (K := K) 0 1, rfl⟩).card : ℚ) =
      (Fintype.card K : ℚ) * (((Fintype.card K : ℚ) ^ 4 - 1) +
        ((Fintype.card K : ℚ) - 1) * (Fintype.card K : ℚ) ^ 4 +
        2 * ((Fintype.card K : ℚ) - 1) * (Fintype.card K : ℚ) ^ 3) := by
  let T := Finset.univ.filter fun x : K × K × K × K × K × K × K =>
    (x.1 ≠ 0 ∨ x.2.1 ≠ 0 ∨ x.2.2.1 ≠ 0 ∨ x.2.2.2.1 ≠ 0 ∨ x.2.2.2.2.1 ≠ 0 ∨ x.2.2.2.2.2.1 ≠ 0 ∨ x.2.2.2.2.2.2 ≠ 0) ∧
    CondE01 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2
  have hB_eq : (BadPair4 ⟨E3 (K := K) 0 1, rfl⟩).card = Fintype.card K * T.card := by
    rw [← Finset.card_univ (α := K), ← Finset.card_product]
    symm
    apply Finset.card_bij (fun p _ => eB01.symm (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2))
    · intro p hp; simp only [T, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact (badPair4_E01_iff _ _ _ _ _ _ _ _).mpr hp
    · intro p1 _ p2 _ h
      have heq := eB01.symm.injective h
      rcases p1 with ⟨a1, b1, c1, d1, e1, f1, g1, h1⟩
      rcases p2 with ⟨a2, b2, c2, d2, e2, f2, g2, h2⟩
      simp only [Prod.mk.injEq] at heq ⊢; tauto
    · intro B hB
      let q := eB01 B
      have hB' : eB01.symm q ∈ BadPair4 ⟨E3 (K := K) 0 1, rfl⟩ := by rwa [eB01.symm_apply_apply]
      have hcond := (badPair4_E01_iff q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2).mp hB'
      exact ⟨(q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2),
        by simp only [T, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]; exact hcond,
        eB01.symm_apply_apply B⟩
  let T1 := T.filter fun x => x.2.1 = 0 ∧ x.2.2.2.1 = 0 ∧ x.2.2.2.2.1 = 0
  let T2 := T.filter fun x => x.2.1 ≠ 0
  let T3 := T.filter fun x => x.2.1 = 0 ∧ x.2.2.2.1 ≠ 0 ∧ x.2.2.2.2.1 = 0
  let T4 := T.filter fun x => x.2.1 = 0 ∧ x.2.2.2.1 = 0 ∧ x.2.2.2.2.1 ≠ 0
  have hno5 : ∀ x ∈ T, ¬ (x.2.1 = 0 ∧ x.2.2.2.1 ≠ 0 ∧ x.2.2.2.2.1 ≠ 0) := by
    rintro ⟨x0, x1, x2, x3, x4, x5, x6⟩ hx ⟨h1, h3, h4⟩
    dsimp only at h1 h3 h4
    rw [Finset.mem_filter] at hx
    obtain ⟨-, -, p, q, r, s, hne, e1, -, -, e4, e5, e6, e7, -⟩ := hx
    simp only [h1, mul_zero, zero_mul, zero_add] at e1 e4 e5 e6
    have hq0 : q = 0 := (mul_eq_zero.mp e1).resolve_right h4
    have hr0 : r = 0 := (mul_eq_zero.mp e4).resolve_left h3
    have hs0 : s = 0 := (mul_eq_zero.mp e5).resolve_left h3
    rw [hr0, hs0] at e7; simp only [zero_mul, mul_zero, add_zero] at e7
    have hp0 : p = 0 := (mul_eq_zero.mp e7.symm).resolve_left h4
    rcases hne with h | h | h | h <;> contradiction
  have hpart : T.card = T1.card + T2.card + T3.card + T4.card := by
    have hu : T = T1 ∪ T2 ∪ T3 ∪ T4 := by
      ext x; simp only [T1, T2, T3, T4, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        by_cases h1 : x.2.1 = 0
        · by_cases h3 : x.2.2.2.1 = 0
          · by_cases h4 : x.2.2.2.2.1 = 0
            · exact Or.inl (Or.inl (Or.inl ⟨hx, h1, h3, h4⟩))
            · exact Or.inr ⟨hx, h1, h3, h4⟩
          · by_cases h4 : x.2.2.2.2.1 = 0
            · exact Or.inl (Or.inr ⟨hx, h1, h3, h4⟩)
            · exact absurd ⟨h1, h3, h4⟩ (hno5 x hx)
        · exact Or.inl (Or.inl (Or.inr ⟨hx, h1⟩))
      · rintro (((h | h) | h) | h) <;> exact h.1
    have hd12 : Disjoint T1 T2 := by rw [Finset.disjoint_left]; intro x h1 h2; simp [T1, T2] at h1 h2; exact h2.2 h1.2.1
    have hd12_3 : Disjoint (T1 ∪ T2) T3 := Finset.disjoint_union_left.mpr
      ⟨by rw [Finset.disjoint_left]; intro x h1 h2; simp [T1, T3] at h1 h2; exact h2.2.2.1 h1.2.2.1,
       by rw [Finset.disjoint_left]; intro x h1 h2; simp [T2, T3] at h1 h2; exact h1.2 h2.2.1⟩
    have hd123_4 : Disjoint (T1 ∪ T2 ∪ T3) T4 := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨by rw [Finset.disjoint_left]; intro x h1 h2; simp [T1, T4] at h1 h2; exact h2.2.2.2 h1.2.2.2,
         by rw [Finset.disjoint_left]; intro x h1 h2; simp [T2, T4] at h1 h2; exact h1.2 h2.2.1⟩,
       by rw [Finset.disjoint_left]; intro x h1 h2; simp [T3, T4] at h1 h2; exact h2.2.2.2 h1.2.2.2⟩
    rw [hu, Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]
  have hT1 : T1.card = Fintype.card K ^ 4 - 1 := by
    let U4 := (Finset.univ : Finset (K × K × K × K)).erase (0, 0, 0, 0)
    have hU4 : U4.card = Fintype.card K ^ 4 - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      simp only [Fintype.card_prod]; congr 1; ring
    rw [← hU4]; symm
    apply Finset.card_bij (fun u _ => (u.1, 0, u.2.1, 0, 0, u.2.2.1, u.2.2.2))
    · rintro ⟨x0, x2, x5, x6⟩ hu
      simp only [U4, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Prod.mk.injEq, not_and_or] at hu
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, by rcases hu with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))), ?_⟩, rfl, rfl, rfl⟩
      -- Kernel of linear map `K^4 → K^3` is nontrivial!
      let L : (Fin 4 → K) →ₗ[K] (Fin 3 → K) :=
        { toFun := fun v => ![v 0 * x2 + v 1 * x5 - x0 * v 2, v 1 * x6 - x0 * v 3, v 2 * x2 + v 3 * x5 - x6 * v 2]
          map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun c u => by ext i; fin_cases i <;> simp <;> ring }
      have hker : 0 < Module.finrank K (LinearMap.ker L) := by
        have hrk := LinearMap.finrank_range_add_finrank_ker L
        have hle : Module.finrank K (LinearMap.range L) ≤ 3 := by
          have := Submodule.finrank_le (LinearMap.range L)
          simpa [Module.finrank_fin_fun] using this
        rw [Module.finrank_fin_fun] at hrk; omega
      have hne_bot : LinearMap.ker L ≠ ⊥ := fun h => by rw [h, finrank_bot] at hker; omega
      obtain ⟨v, hvker, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      rw [LinearMap.mem_ker] at hvker
      have h0 := congrFun hvker 0; have h1 := congrFun hvker 1; have h2 := congrFun hvker 2
      simp [L] at h0 h1 h2
      refine ⟨v 0, v 1, v 2, v 3, ?_, by ring, by linear_combination h0, by linear_combination h1,
        by ring, by ring, by ring, by linear_combination h2, by ring⟩
      by_contra hall; push Not at hall
      apply hvne; ext i; fin_cases i; exact hall.1; exact hall.2.1; exact hall.2.2.1; exact hall.2.2.2
    · rintro ⟨a1, b1, c1, d1⟩ _ ⟨a2, b2, c2, d2⟩ _ heq
      simp only [Prod.mk.injEq] at heq ⊢; tauto
    · rintro ⟨x0, x1, x2, x3, x4, x5, x6⟩ hx
      dsimp only [T1, T] at hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨⟨hne, -⟩, rfl, rfl, rfl⟩ := hx
      refine ⟨(x0, x2, x5, x6), ?_, rfl⟩
      simp only [U4, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Prod.mk.injEq, not_and_or]
      rcases hne with h | h | h | h | h | h | h
      · exact Or.inl h
      · exact absurd rfl h
      · exact Or.inr (Or.inl h)
      · exact absurd rfl h
      · exact absurd rfl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  have hT2 : T2.card = (Fintype.card K - 1) * Fintype.card K ^ 4 := by
    let U := (Finset.univ.erase (0 : K)) ×ˢ (Finset.univ : Finset (K × K × K × K))
    have hU : U.card = (Fintype.card K - 1) * Fintype.card K ^ 4 := by
      rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ]
      simp only [Fintype.card_prod]; ring
    rw [← hU]; symm
    apply Finset.card_bij (fun u _ =>
      let x1 := u.1; let x2 := u.2.1; let x3 := u.2.2.1; let x4 := u.2.2.2.1; let x6 := u.2.2.2.2
      ((x3 ^ 2 * x4 - x1 * x3 * x6) / x1 ^ 2, x1, x2, x3, x4,
        (x3 * x4 ^ 2 + x1 * x4 * (x2 - x6)) / x1 ^ 2, x6))
    · rintro ⟨x1, x2, x3, x4, x6⟩ hu
      simp only [U, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hu
      have hx1 : x1 ≠ 0 := hu
      dsimp only [T2, T]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨Or.inr (Or.inl hx1), ?_⟩, hx1⟩
      refine ⟨x3 * x4, -(x1 * x3), -(x1 * x4), x1 ^ 2, Or.inr (Or.inr (Or.inr (pow_ne_zero 2 hx1))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ring
      · field_simp [hx1]; ring
      · field_simp [hx1]; ring
      · ring
      · ring
      · ring
      · field_simp [hx1]; ring
      · ring
    · rintro ⟨a1, b1, c1, d1, e1⟩ _ ⟨a2, b2, c2, d2, e2⟩ _ heq
      simp only [Prod.mk.injEq] at heq ⊢; tauto
    · rintro ⟨x0, x1, x2, x3, x4, x5, x6⟩ hx
      dsimp only [T2, T] at hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨⟨-, p, q, r, s, hne, e1, -, e3, -, e5, e6, e7, -⟩, hx1⟩ := hx
      have hq : x1 * q = -(x3 * s) := by linear_combination e5
      have hr : x1 * r = -(x4 * s) := by linear_combination e6
      have hp : x1 ^ 2 * p = x3 * x4 * s := by linear_combination x1 * e1 - x4 * hq
      have hs : s ≠ 0 := by
        intro hs0
        simp only [hs0, mul_zero, neg_zero] at hq hr hp
        have hq0 : q = 0 := (mul_eq_zero.mp hq).resolve_left hx1
        have hr0 : r = 0 := (mul_eq_zero.mp hr).resolve_left hx1
        have hp0 : p = 0 := (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 2 hx1)
        rcases hne with h | h | h | h <;> contradiction
      have hx0 : x0 = (x3 ^ 2 * x4 - x1 * x3 * x6) / x1 ^ 2 := by
        have hmul : s * (x1 ^ 2 * x0 - (x3 ^ 2 * x4 - x1 * x3 * x6)) = 0 := by
          linear_combination -x1 ^ 2 * e3 + x3 * hp + x1 * x6 * hq
        have h0 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hs)
        field_simp [hx1]; linear_combination h0
      have hx5 : x5 = (x3 * x4 ^ 2 + x1 * x4 * (x2 - x6)) / x1 ^ 2 := by
        have hmul : s * (x1 ^ 2 * x5 - (x3 * x4 ^ 2 + x1 * x4 * (x2 - x6))) = 0 := by
          linear_combination x1 ^ 2 * e7 - x1 * (x2 - x6) * hr + x4 * hp
        have h0 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hs)
        field_simp [hx1]; linear_combination h0
      refine ⟨(x1, x2, x3, x4, x6), by simp only [U, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true]; exact hx1, ?_⟩
      simp [hx0, hx5]
  have hT3 : T3.card = (Fintype.card K - 1) * Fintype.card K ^ 3 := by
    let U := (Finset.univ.erase (0 : K)) ×ˢ (Finset.univ : Finset (K × K × K))
    have hU : U.card = (Fintype.card K - 1) * Fintype.card K ^ 3 := by
      rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ]
      simp only [Fintype.card_prod]; ring
    rw [← hU]; symm
    apply Finset.card_bij (fun u _ => (u.2.1, 0, u.2.2.1, u.1, 0, u.2.2.1 * u.2.2.2 / u.1, u.2.2.2))
    · rintro ⟨x3, x0, x2, x6⟩ hu
      simp only [U, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hu
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr (Or.inl hu))), ?_⟩, rfl, hu, rfl⟩
      exact ⟨-x6, x3, 0, 0, Or.inr (Or.inl hu), by ring, by field_simp [hu]; ring, by ring,
        by ring, by ring, by ring, by ring, by ring⟩
    · rintro ⟨a1, b1, c1, d1⟩ _ ⟨a2, b2, c2, d2⟩ _ heq
      simp only [Prod.mk.injEq] at heq ⊢; tauto
    · rintro ⟨x0, x1, x2, x3, x4, x5, x6⟩ hx
      rw [Finset.mem_filter, Finset.mem_filter] at hx
      obtain ⟨⟨-, -, p, q, r, s, hne, -, e2, e3, e4, e5, -, -, -⟩, rfl, hx3, rfl⟩ := hx
      simp only [zero_mul, zero_add] at e4 e5
      have hr0 : r = 0 := (mul_eq_zero.mp e4).resolve_left hx3
      have hs0 : s = 0 := (mul_eq_zero.mp e5).resolve_left hx3
      rw [hr0, mul_zero] at e2; rw [hs0, mul_zero] at e3
      have hq : q ≠ 0 := by
        intro hq0; rw [hq0, zero_mul, add_zero] at e3
        have hp0 : p = 0 := (mul_eq_zero.mp e3).resolve_right hx3
        rcases hne with h | h | h | h <;> contradiction
      have hx5 : x5 = x2 * x6 / x3 := by
        have hmul : q * (x3 * x5 - x2 * x6) = 0 := by linear_combination x3 * e2 - x2 * e3
        have h0 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hq)
        field_simp [hx3]; linear_combination h0
      refine ⟨(x3, x0, x2, x6), by simp only [U, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true]; exact hx3, ?_⟩
      simp [hx5]
  have hT4 : T4.card = (Fintype.card K - 1) * Fintype.card K ^ 3 := by
    let U := (Finset.univ.erase (0 : K)) ×ˢ (Finset.univ : Finset (K × K × K))
    have hU : U.card = (Fintype.card K - 1) * Fintype.card K ^ 3 := by
      rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ]
      simp only [Fintype.card_prod]; ring
    rw [← hU]; symm
    apply Finset.card_bij (fun u _ => (u.2.1 * (u.2.1 - u.2.2.2) / u.1, 0, u.2.1, 0, u.1, u.2.2.1, u.2.2.2))
    · rintro ⟨x4, x2, x5, x6⟩ hu
      simp only [U, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hu
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu)))), ?_⟩, rfl, rfl, hu⟩
      exact ⟨x2 - x6, 0, x4, 0, Or.inr (Or.inr (Or.inl hu)), by ring, by field_simp [hu]; ring, by ring,
        by ring, by ring, by ring, by ring, by ring⟩
    · rintro ⟨a1, b1, c1, d1⟩ _ ⟨a2, b2, c2, d2⟩ _ heq
      simp only [Prod.mk.injEq] at heq ⊢; tauto
    · rintro ⟨x0, x1, x2, x3, x4, x5, x6⟩ hx
      rw [Finset.mem_filter, Finset.mem_filter] at hx
      obtain ⟨⟨-, -, p, q, r, s, hne, e1, e2, -, -, -, e6, e7, -⟩, rfl, rfl, hx4⟩ := hx
      simp only [mul_zero, zero_add] at e1 e6
      have hq0 : q = 0 := (mul_eq_zero.mp e1).resolve_right hx4
      have hs0 : s = 0 := (mul_eq_zero.mp e6).resolve_right hx4
      rw [hq0, zero_mul, add_zero] at e2; rw [hs0, zero_mul, add_zero] at e7
      have hr : r ≠ 0 := by
        intro hr0; rw [hr0, zero_mul, mul_zero, add_zero] at e7
        have hp0 : p = 0 := (mul_eq_zero.mp e7.symm).resolve_left hx4
        rcases hne with h | h | h | h <;> contradiction
      have hx0 : x0 = x2 * (x2 - x6) / x4 := by
        have hmul : r * (x4 * x0 - x2 * (x2 - x6)) = 0 := by linear_combination -x4 * e2 - x2 * e7
        have h0 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hr)
        field_simp [hx4]; linear_combination h0
      refine ⟨(x4, x2, x5, x6), by simp only [U, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true]; exact hx4, ?_⟩
      simp [hx0]
  have h1 : 1 ≤ Fintype.card K := by have := two_le_card_field (K := K); omega
  have h1_4 : 1 ≤ Fintype.card K ^ 4 := le_trans h1 (le_trans (by simp) (Nat.pow_le_pow_right h1 (show 1 ≤ 4 by omega)))
  have hrat : ((BadPair4 ⟨E3 (K := K) 0 1, rfl⟩).card : ℚ) =
      (Fintype.card K : ℚ) * ((T1.card : ℚ) + (T2.card : ℚ) + (T3.card : ℚ) + (T4.card : ℚ)) := by
    rw [hB_eq, hpart]; push_cast; ring
  rw [hrat, hT1, hT2, hT3, hT4]
  push_cast [Nat.cast_sub h1, Nat.cast_sub h1_4]
  ring

/-- Stratum `k = 4` count on `V0 K × V0 K` via double counting against `Rk1V0 K`. -/
private lemma card_stratum4_V0_rat :
    ((Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 4).card : ℚ) =
      (Fintype.card K : ℚ) ^ 14 + 2 * (Fintype.card K : ℚ) ^ 13 + (Fintype.card K : ℚ) ^ 12 -
      4 * (Fintype.card K : ℚ) ^ 11 - 7 * (Fintype.card K : ℚ) ^ 10 - (Fintype.card K : ℚ) ^ 9 +
      6 * (Fintype.card K : ℚ) ^ 8 + 6 * (Fintype.card K : ℚ) ^ 7 -
      3 * (Fintype.card K : ℚ) ^ 5 - (Fintype.card K : ℚ) ^ 4 := by
  let S4 := Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 4
  have hS4_iff : ∀ A B : V0 K, (A, B) ∈ S4 ↔
      LinearIndependent K (![A.1, B.1] : Fin 2 → Mat3 K) ∧ zDim A.1 B.1 = 1 ∧
      ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ IsRk1Mod (a • A.1 + b • B.1) := by
    intro A B; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
    constructor
    · intro h4
      rcases classify_V0 A B with ⟨-, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, h⟩ |
        ⟨-, -, -, h⟩ | ⟨-, -, -, -, -, h⟩ | ⟨hli, hz1, hrk, -⟩ | ⟨-, -, -, h⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact ⟨hli, hz1, hrk⟩
      · omega
    · rintro ⟨hli, hz1, hrk⟩
      exact dDim_of_zDim_one_has_rk1 ((linIndep3_iff_linIndep2_V0 A B).mpr hli) hz1 hrk
  let R : V0 K → (V0 K × V0 K) → Prop := fun X P => ∃ a b : K, a • P.1.1 + b • P.2.1 = X.1
  -- Right degree on every `P ∈ S4` is `q - 1` (unique rank-1 line by `two_le_zDim_of_two_rk1`).
  have hR : ∀ P ∈ S4, ((Rk1V0 K).filter fun X => R X P).card = Fintype.card K - 1 := by
    rintro ⟨A, B⟩ hP
    obtain ⟨hli, hz1, a0, b0, hab0, hrk0⟩ := (hS4_iff A B).mp hP
    let X0 : V0 K := ⟨a0 • A.1 + b0 • B.1, by simp [A.2, B.2]⟩
    have hX0ne : X0.1 ≠ 0 := fun h0 => by
      have hall := Fintype.linearIndependent_iff.mp hli ![a0, b0] (by simpa [Fin.sum_univ_two] using h0)
      exact hab0.elim (fun h => h (hall 0)) (fun h => h (hall 1))
    have hfilt : ((Rk1V0 K).filter fun X => R X (A, B)) =
        (Finset.univ.erase (0 : K)).image fun t : K => ⟨t • X0.1, by simp [X0.2]⟩ := by
      ext X
      simp only [Finset.mem_filter, Rk1V0, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase, and_true, R]
      constructor
      · rintro ⟨hrkX, a, b, hXeq⟩
        have hXne : X.1 ≠ 0 := by
          obtain ⟨lam, u, v, hu, hv, h⟩ := hrkX
          intro h0; rw [h0, zero_sub] at h
          exact outer3_ne_smul_one hu hv (-lam) (by rw [neg_smul]; exact h.symm)
        have hdet : a0 * b - b0 * a = 0 := by
          by_contra hΔ
          have hz_eq := zDim_gl2 hΔ A.1 B.1
          rw [hXeq] at hz_eq
          change zDim X0.1 X.1 = zDim A.1 B.1 at hz_eq
          have hli3 : LinearIndependent K (![(1 : Mat3 K), X0.1, X.1] : Fin 3 → Mat3 K) := by
            rw [linIndep3_iff_linIndep2_V0, Fintype.linearIndependent_iff]; intro g hg
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
            have hg' : (g 0 * a0 + g 1 * a) • A.1 + (g 0 * b0 + g 1 * b) • B.1 = 0 := by
              rw [← hg]; dsimp only [X0]; rw [← hXeq]; module
            have hall := Fintype.linearIndependent_iff.mp hli ![g 0 * a0 + g 1 * a, g 0 * b0 + g 1 * b] (by
              simpa [Fin.sum_univ_two] using hg')
            have e0 : g 0 * a0 + g 1 * a = 0 := hall 0
            have e1 : g 0 * b0 + g 1 * b = 0 := hall 1
            have hg0 : g 0 = 0 := (mul_eq_zero.mp (show (a0 * b - b0 * a) * g 0 = 0 by linear_combination b * e0 - a * e1)).resolve_left hΔ
            have hg1 : g 1 = 0 := (mul_eq_zero.mp (show (a0 * b - b0 * a) * g 1 = 0 by linear_combination a0 * e1 - b0 * e0)).resolve_left hΔ
            intro i; fin_cases i <;> assumption
          have h2 := two_le_zDim_of_two_rk1 hli3 hrk0 hrkX
          omega
        by_cases ha0 : a0 ≠ 0
        · have ht : a / a0 ≠ 0 := fun h0 => hXne (by
            have ha : a = 0 := by have := div_eq_zero_iff.mp h0; exact this.resolve_right ha0
            have hb : b = 0 := by simp [ha] at hdet; exact hdet.resolve_left ha0
            rw [← hXeq, ha, hb]; simp)
          refine ⟨a / a0, ht, Subtype.ext ?_⟩
          have hb : b = (a / a0) * b0 := by field_simp [ha0]; linear_combination hdet
          rw [← hXeq, hb]; dsimp only [X0]; rw [smul_add, smul_smul, smul_smul]; congr 1
          congr 1; field_simp [ha0]
        · push Not at ha0
          have hb0 : b0 ≠ 0 := hab0.resolve_left (not_not.mpr ha0)
          have ha : a = 0 := by simp [ha0] at hdet; exact hdet.resolve_left hb0
          have hb : b ≠ 0 := fun hb0' => hXne (by rw [← hXeq, ha, hb0']; simp)
          refine ⟨b / b0, div_ne_zero hb hb0, Subtype.ext ?_⟩
          rw [← hXeq, ha]; dsimp only [X0]; rw [ha0, zero_smul, zero_add, zero_add, smul_smul]
          congr 1; field_simp [hb0]
      · rintro ⟨t, ht, rfl⟩
        exact ⟨isRk1Mod_smul ht hrk0, t * a0, t * b0, by dsimp only [X0]; module⟩
    rw [hfilt, Finset.card_image_of_injective _ (fun t1 t2 h => by
      have h1 : t1 • X0.1 = t2 • X0.1 := congrArg Subtype.val h
      exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h1, sub_self])).resolve_right hX0ne)),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  -- Left degree on every `X ∈ Rk1V0 K` is `(q^2 - 1) * (GoodPair4 X).card` via `GL_2(K)`!
  have hL : ∀ X ∈ Rk1V0 K, (((S4.filter fun P => R X P).card : ℕ) : ℚ) =
      ((Fintype.card K : ℚ) ^ 2 - 1) * ((GoodPair4 X).card : ℚ) := by
    intro X hX
    have hrkX : IsRk1Mod X.1 := (Finset.mem_filter.mp hX).2
    have hXne : X.1 ≠ 0 := by
      obtain ⟨lam, u, v, hu, hv, h⟩ := hrkX
      intro h0; rw [h0, zero_sub] at h
      exact outer3_ne_smul_one hu hv (-lam) (by rw [neg_smul]; exact h.symm)
    let GL2 := Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) K => M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0
    have hGL2 : GL2.card = (Fintype.card K ^ 2 - 1) * (Fintype.card K ^ 2 - Fintype.card K) := by
      rw [← card_linIndep2_vec2]
      apply Finset.card_bij (fun M _ => (![M 0 0, M 0 1], ![M 1 0, M 1 1]))
      · intro M hM; simp only [GL2, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
        rw [Fintype.linearIndependent_iff]; intro g hg
        have e0 := congrFun hg 0; have e1 := congrFun hg 1
        simp [Fin.sum_univ_two] at e0 e1
        have hg0 : g 0 = 0 := (mul_eq_zero.mp (show (M 0 0 * M 1 1 - M 0 1 * M 1 0) * g 0 = 0 by linear_combination M 1 1 * e0 - M 1 0 * e1)).resolve_left hM
        have hg1 : g 1 = 0 := (mul_eq_zero.mp (show (M 0 0 * M 1 1 - M 0 1 * M 1 0) * g 1 = 0 by linear_combination M 0 0 * e1 - M 0 1 * e0)).resolve_left hM
        intro i; fin_cases i <;> assumption
      · intro M1 _ M2 _ h
        ext i j; fin_cases i <;> fin_cases j
        · exact congrFun (congrArg Prod.fst h) 0
        · exact congrFun (congrArg Prod.fst h) 1
        · exact congrFun (congrArg Prod.snd h) 0
        · exact congrFun (congrArg Prod.snd h) 1
      · rintro ⟨v1, v2⟩ hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨Matrix.of ![![v1 0, v1 1], ![v2 0, v2 1]], ?_, Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)⟩
        simp only [GL2, Finset.mem_filter, Finset.mem_univ, true_and, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        intro hdet
        by_cases h0 : v1 0 ≠ 0
        · have h01 := Fintype.linearIndependent_iff.mp hv ![v2 0, -v1 0] (by
            ext j; fin_cases j <;> simp [Fin.sum_univ_two]; ring; linear_combination -hdet)
          exact h0 (neg_eq_zero.mp (h01 1))
        · push Not at h0
          have h1 : v1 1 ≠ 0 := fun h10 => one_ne_zero ((Fintype.linearIndependent_iff.mp hv ![1, 0] (by
            ext j; fin_cases j <;> simp [Fin.sum_univ_two, h0, h10])) 0)
          have h01 := Fintype.linearIndependent_iff.mp hv ![v2 1, -v1 1] (by
            ext j; fin_cases j
            · simp [Fin.sum_univ_two, h0] at hdet ⊢; exact hdet
            · simp [Fin.sum_univ_two]; ring)
          exact h1 (neg_eq_zero.mp (h01 1))
    let f : (V0 K × Matrix (Fin 2) (Fin 2) K) → (V0 K × V0 K) := fun p =>
      (⟨p.2 0 0 • X.1 + p.2 0 1 • p.1.1, by simp [X.2, p.1.2]⟩,
       ⟨p.2 1 0 • X.1 + p.2 1 1 • p.1.1, by simp [X.2, p.1.2]⟩)
    have hfib := card_eq_card_mul_of_fiber ((GoodPair4 X) ×ˢ GL2) (S4.filter fun P => R X P)
      f (Fintype.card K * (Fintype.card K - 1))
      (fun p hp => by
        simp only [Finset.mem_product, GoodPair4, GL2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        obtain ⟨⟨hli, hz1⟩, hΔ⟩ := hp
        rw [Finset.mem_filter, hS4_iff]
        have hz_eq : zDim (f p).1.1 (f p).2.1 = 1 := by rw [← hz1]; exact zDim_gl2 hΔ X.1 p.1.1
        have hli_f : LinearIndependent K (![(f p).1.1, (f p).2.1] : Fin 2 → Mat3 K) := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, f] at hg
          have hg' : (g 0 * p.2 0 0 + g 1 * p.2 1 0) • X.1 + (g 0 * p.2 0 1 + g 1 * p.2 1 1) • p.1.1 = 0 := by
            rw [← hg]; module
          have hall := Fintype.linearIndependent_iff.mp hli ![g 0 * p.2 0 0 + g 1 * p.2 1 0, g 0 * p.2 0 1 + g 1 * p.2 1 1] (by
            simpa [Fin.sum_univ_two] using hg')
          have e0 : g 0 * p.2 0 0 + g 1 * p.2 1 0 = 0 := hall 0
          have e1 : g 0 * p.2 0 1 + g 1 * p.2 1 1 = 0 := hall 1
          have hg0 : g 0 = 0 := (mul_eq_zero.mp (show (p.2 0 0 * p.2 1 1 - p.2 0 1 * p.2 1 0) * g 0 = 0 by linear_combination p.2 1 1 * e0 - p.2 1 0 * e1)).resolve_left hΔ
          have hg1 : g 1 = 0 := (mul_eq_zero.mp (show (p.2 0 0 * p.2 1 1 - p.2 0 1 * p.2 1 0) * g 1 = 0 by linear_combination p.2 0 0 * e1 - p.2 0 1 * e0)).resolve_left hΔ
          intro i; fin_cases i <;> assumption
        have hR_f : R X (f p) := ⟨p.2 1 1 / (p.2 0 0 * p.2 1 1 - p.2 0 1 * p.2 1 0),
          -(p.2 0 1 / (p.2 0 0 * p.2 1 1 - p.2 0 1 * p.2 1 0)), by
          dsimp only [f]
          have h1 : p.2 1 1 / (p.2 0 0 * p.2 1 1 - p.2 0 1 * p.2 1 0) * p.2 0 0 +
              -(p.2 0 1 / (p.2 0 0 * p.2 1 1 - p.2 0 1 * p.2 1 0)) * p.2 1 0 = 1 := by
            rw [neg_mul, ← sub_eq_add_neg, div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff hΔ]; ring
          have h2 : p.2 1 1 / (p.2 0 0 * p.2 1 1 - p.2 0 1 * p.2 1 0) * p.2 0 1 +
              -(p.2 0 1 / (p.2 0 0 * p.2 1 1 - p.2 0 1 * p.2 1 0)) * p.2 1 1 = 0 := by ring
          calc _ = (p.2 1 1 / (p.2 0 0 * p.2 1 1 - p.2 0 1 * p.2 1 0) * p.2 0 0 +
                -(p.2 0 1 / (p.2 0 0 * p.2 1 1 - p.2 0 1 * p.2 1 0)) * p.2 1 0) • X.1 +
              (p.2 1 1 / (p.2 0 0 * p.2 1 1 - p.2 0 1 * p.2 1 0) * p.2 0 1 +
                -(p.2 0 1 / (p.2 0 0 * p.2 1 1 - p.2 0 1 * p.2 1 0)) * p.2 1 1) • p.1.1 := by module
            _ = X.1 := by rw [h1, h2, one_smul, zero_smul, add_zero]⟩
        obtain ⟨a, b, hab⟩ := hR_f
        have hne : a ≠ 0 ∨ b ≠ 0 := by
          by_contra hall; push Not at hall; rw [hall.1, hall.2, zero_smul, zero_smul, add_zero] at hab; exact hXne hab.symm
        exact ⟨⟨hli_f, hz_eq, a, b, hne, by rwa [hab]⟩, a, b, hab⟩)
      (fun P hP => by
        rw [Finset.mem_filter, hS4_iff] at hP
        obtain ⟨⟨hliP, hzP, -⟩, a, b, hXeq⟩ := hP
        -- Pick a complement `Y0` to `X` in `span(P.1, P.2)` via a `2×2` invertible matrix `T` with `T * ![P.1, P.2] = ![X, Y0]`:
        have hab : a ≠ 0 ∨ b ≠ 0 := by
          by_contra hall; push Not at hall; rw [hall.1, hall.2, zero_smul, zero_smul, add_zero] at hXeq; exact hXne hXeq.symm
        obtain ⟨c, d, hΔ0⟩ : ∃ c d : K, a * d - b * c ≠ 0 := by
          by_cases ha : a ≠ 0
          · exact ⟨0, 1, by simpa using ha⟩
          · push Not at ha; exact ⟨1, 0, by simp [hab.resolve_left (not_not.mpr ha)]⟩
        let Y0 : V0 K := ⟨c • P.1.1 + d • P.2.1, by simp [P.1.2, P.2.2]⟩
        let U := (Finset.univ : Finset K) ×ˢ (Finset.univ.erase (0 : K))
        have hU : U.card = Fintype.card K * (Fintype.card K - 1) := by
          rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        rw [← hU]; symm
        have hlin_div : ∀ x y a1 b1 z d : K, d ≠ 0 → x * a1 + y * b1 = z * d →
            (x / d) * a1 + (y / d) * b1 = z := fun x y a1 b1 z d hd h => by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]; exact h
        -- Each `(u, v) ∈ K × Kˣ` gives `B' = u • X + v • Y0` and unique `M` expressing `(P.1, P.2)` in `(X, B')`!
        let toPair : K × K → V0 K × Matrix (Fin 2) (Fin 2) K := fun uv =>
          let B' : V0 K := ⟨uv.1 • X.1 + uv.2 • Y0.1, by simp [X.2, Y0.2]⟩
          let det0 := a * d - b * c
          let M : Matrix (Fin 2) (Fin 2) K := Matrix.of
            ![![(d * uv.2 + b * uv.1) / (det0 * uv.2), -b / (det0 * uv.2)],
              ![(-c * uv.2 - a * uv.1) / (det0 * uv.2), a / (det0 * uv.2)]]
          (B', M)
        have hf_toPair : ∀ u v : K, v ≠ 0 → f (toPair (u, v)) = P := fun u v hv => by
          have hΔv : (a * d - b * c) * v ≠ 0 := mul_ne_zero hΔ0 hv
          have hP : ∀ α β : K, α • (a • P.1.1 + b • P.2.1) + β • (u • (a • P.1.1 + b • P.2.1) + v • (c • P.1.1 + d • P.2.1)) =
              (α * a + β * (u * a + v * c)) • P.1.1 + (α * b + β * (u * b + v * d)) • P.2.1 := fun α β => by module
          apply Prod.ext
          · apply Subtype.ext
            dsimp only [f, toPair, Y0]
            simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [← hXeq, hP]
            rw [hlin_div (d * v + b * u) (-b) a (u * a + v * c) 1 ((a * d - b * c) * v) hΔv (by ring),
              hlin_div (d * v + b * u) (-b) b (u * b + v * d) 0 ((a * d - b * c) * v) hΔv (by ring),
              one_smul, zero_smul, add_zero]
          · apply Subtype.ext
            dsimp only [f, toPair, Y0]
            simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [← hXeq, hP]
            rw [hlin_div (-c * v - a * u) a a (u * a + v * c) 0 ((a * d - b * c) * v) hΔv (by ring),
              hlin_div (-c * v - a * u) a b (u * b + v * d) 1 ((a * d - b * c) * v) hΔv (by ring),
              zero_smul, one_smul, zero_add]
        apply Finset.card_bij (fun uv _ => toPair uv)
        · rintro ⟨u, v⟩ huv
          simp only [U, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, true_and, and_true] at huv
          have hv : v ≠ 0 := huv
          have hΔv : (a * d - b * c) * v ≠ 0 := mul_ne_zero hΔ0 hv
          simp only [Finset.mem_filter, Finset.mem_product, GoodPair4, GL2, Finset.mem_univ, true_and]
          have hdet_B' : a * (u * b + v * d) - b * (u * a + v * c) = v * (a * d - b * c) := by ring
          have hΔB' : a * (u * b + v * d) - b * (u * a + v * c) ≠ 0 := by rw [hdet_B']; exact mul_ne_zero hv hΔ0
          have hB'eq : (toPair (u, v)).1.1 = (u * a + v * c) • P.1.1 + (u * b + v * d) • P.2.1 := by
            dsimp only [toPair, Y0]; rw [← hXeq]; module
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hf_toPair u v hv⟩
          · rw [Fintype.linearIndependent_iff]; intro g hg
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
            have hg' : (g 0 * a + g 1 * (u * a + v * c)) • P.1.1 + (g 0 * b + g 1 * (u * b + v * d)) • P.2.1 = 0 := by
              rw [← hg, ← hXeq, hB'eq]; module
            have hall := Fintype.linearIndependent_iff.mp hliP ![g 0 * a + g 1 * (u * a + v * c), g 0 * b + g 1 * (u * b + v * d)] (by
              simpa [Fin.sum_univ_two] using hg')
            have e0 := hall 0; have e1 := hall 1
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
            have hg0 : g 0 = 0 := (mul_eq_zero.mp (show (a * (u * b + v * d) - b * (u * a + v * c)) * g 0 = 0 by
              linear_combination (u * b + v * d) * e0 - (u * a + v * c) * e1)).resolve_left hΔB'
            have hg1 : g 1 = 0 := (mul_eq_zero.mp (show (a * (u * b + v * d) - b * (u * a + v * c)) * g 1 = 0 by
              linear_combination a * e1 - b * e0)).resolve_left hΔB'
            intro i; fin_cases i <;> assumption
          · have hz := zDim_gl2 hΔB' P.1.1 P.2.1
            rw [hXeq, ← hB'eq] at hz; rw [hz, hzP]
          · dsimp only [toPair]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
            have hdetM : (d * v + b * u) / ((a * d - b * c) * v) * (a / ((a * d - b * c) * v)) -
                -b / ((a * d - b * c) * v) * ((-c * v - a * u) / ((a * d - b * c) * v)) =
                1 / ((a * d - b * c) * v) := by
              rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, div_eq_div_iff (mul_ne_zero hΔv hΔv) hΔv]; ring
            rw [hdetM]; exact one_div_ne_zero hΔv
        · rintro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ heq
          have hB : u1 • X.1 + v1 • Y0.1 = u2 • X.1 + v2 • Y0.1 := congrArg (fun p => p.1.1) heq
          have h0 : ((u1 - u2) * a + (v1 - v2) * c) • P.1.1 + ((u1 - u2) * b + (v1 - v2) * d) • P.2.1 = 0 := by
            have := sub_eq_zero.mpr hB; rw [← this, ← hXeq]; dsimp only [Y0]; module
          have hall := Fintype.linearIndependent_iff.mp hliP ![(u1 - u2) * a + (v1 - v2) * c, (u1 - u2) * b + (v1 - v2) * d] (by
            simpa [Fin.sum_univ_two] using h0)
          have e0 := hall 0; have e1 := hall 1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
          have hu : u1 = u2 := sub_eq_zero.mp ((mul_eq_zero.mp (show (a * d - b * c) * (u1 - u2) = 0 by linear_combination d * e0 - c * e1)).resolve_left hΔ0)
          have hv : v1 = v2 := sub_eq_zero.mp ((mul_eq_zero.mp (show (a * d - b * c) * (v1 - v2) = 0 by linear_combination a * e1 - b * e0)).resolve_left hΔ0)
          exact Prod.ext hu hv
        · rintro ⟨B', M⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, GoodPair4, GL2, Finset.mem_univ, true_and] at hp
          obtain ⟨⟨⟨hliB', -⟩, hΔM⟩, hfp⟩ := hp
          have hP1 : M 0 0 • X.1 + M 0 1 • B'.1 = P.1.1 := congrArg (fun q => q.1.1) hfp
          have hP2 : M 1 0 • X.1 + M 1 1 • B'.1 = P.2.1 := congrArg (fun q => q.2.1) hfp
          let ΔM := M 0 0 * M 1 1 - M 0 1 * M 1 0
          have hB'_P : B'.1 = (-M 1 0 / ΔM) • P.1.1 + (M 0 0 / ΔM) • P.2.1 := by
            have hcomb : (-M 1 0 / ΔM) • (M 0 0 • X.1 + M 0 1 • B'.1) + (M 0 0 / ΔM) • (M 1 0 • X.1 + M 1 1 • B'.1) = B'.1 := by
              have h1 : (-M 1 0 / ΔM) * M 0 0 + (M 0 0 / ΔM) * M 1 0 = 0 := by ring
              have h2 : (-M 1 0 / ΔM) * M 0 1 + (M 0 0 / ΔM) * M 1 1 = 1 := hlin_div _ _ _ _ 1 _ hΔM (by dsimp only [ΔM]; ring)
              calc _ = ((-M 1 0 / ΔM) * M 0 0 + (M 0 0 / ΔM) * M 1 0) • X.1 +
                  ((-M 1 0 / ΔM) * M 0 1 + (M 0 0 / ΔM) * M 1 1) • B'.1 := by module
                _ = B'.1 := by rw [h1, h2, zero_smul, one_smul, zero_add]
            rw [hP1, hP2] at hcomb; exact hcomb.symm
          let u := (d * (-M 1 0 / ΔM) - c * (M 0 0 / ΔM)) / (a * d - b * c)
          let v := (-b * (-M 1 0 / ΔM) + a * (M 0 0 / ΔM)) / (a * d - b * c)
          have hB'_XY : B'.1 = u • X.1 + v • Y0.1 := by
            rw [hB'_P, ← hXeq]; dsimp only [Y0, u, v]
            have h1 : (d * (-M 1 0 / ΔM) - c * (M 0 0 / ΔM)) / (a * d - b * c) * a +
                (-b * (-M 1 0 / ΔM) + a * (M 0 0 / ΔM)) / (a * d - b * c) * c = -M 1 0 / ΔM :=
              hlin_div _ _ _ _ _ _ hΔ0 (by ring)
            have h2 : (d * (-M 1 0 / ΔM) - c * (M 0 0 / ΔM)) / (a * d - b * c) * b +
                (-b * (-M 1 0 / ΔM) + a * (M 0 0 / ΔM)) / (a * d - b * c) * d = M 0 0 / ΔM :=
              hlin_div _ _ _ _ _ _ hΔ0 (by ring)
            calc (-M 1 0 / ΔM) • P.1.1 + (M 0 0 / ΔM) • P.2.1
                = ((d * (-M 1 0 / ΔM) - c * (M 0 0 / ΔM)) / (a * d - b * c) * a +
                    (-b * (-M 1 0 / ΔM) + a * (M 0 0 / ΔM)) / (a * d - b * c) * c) • P.1.1 +
                  ((d * (-M 1 0 / ΔM) - c * (M 0 0 / ΔM)) / (a * d - b * c) * b +
                    (-b * (-M 1 0 / ΔM) + a * (M 0 0 / ΔM)) / (a * d - b * c) * d) • P.2.1 := by rw [h1, h2]
              _ = _ := by module
          have hv : v ≠ 0 := fun hv0 => by
            rw [hv0, zero_smul, add_zero] at hB'_XY
            exact one_ne_zero (neg_eq_zero.mp ((Fintype.linearIndependent_iff.mp hliB' ![u, -1] (by
              simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hB'_XY]; module)) 1))
          have hB'_eq : (toPair (u, v)).1 = B' := Subtype.ext hB'_XY.symm
          have hM_eq : (toPair (u, v)).2 = M := by
            have h1 := congrArg (fun q => q.1.1) (hf_toPair u v hv)
            have h2 := congrArg (fun q => q.2.1) (hf_toPair u v hv)
            dsimp only [f] at h1 h2; rw [hB'_eq] at h1 h2
            have heq1 := Fintype.linearIndependent_iff.mp hliB' ![(toPair (u, v)).2 0 0 - M 0 0, (toPair (u, v)).2 0 1 - M 0 1] (by
              simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul]
              have := sub_eq_zero.mpr (h1.trans hP1.symm); rw [← this]; module)
            have heq2 := Fintype.linearIndependent_iff.mp hliB' ![(toPair (u, v)).2 1 0 - M 1 0, (toPair (u, v)).2 1 1 - M 1 1] (by
              simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul]
              have := sub_eq_zero.mpr (h2.trans hP2.symm); rw [← this]; module)
            ext i j; fin_cases i <;> fin_cases j
            · exact sub_eq_zero.mp (heq1 0)
            · exact sub_eq_zero.mp (heq1 1)
            · exact sub_eq_zero.mp (heq2 0)
            · exact sub_eq_zero.mp (heq2 1)
          exact ⟨(u, v), by simp only [U, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, true_and, and_true]; exact hv, Prod.ext hB'_eq hM_eq⟩)
    rw [Finset.card_product, hGL2] at hfib
    have h1 : 1 ≤ Fintype.card K := by have := two_le_card_field (K := K); omega
    have h1_2 : 1 ≤ Fintype.card K ^ 2 := by have := two_le_card_field (K := K); nlinarith
    have hq_2 : Fintype.card K ≤ Fintype.card K ^ 2 := by have := two_le_card_field (K := K); nlinarith
    have hrat := congrArg (fun n : ℕ => (n : ℚ)) hfib
    push_cast [Nat.cast_sub h1, Nat.cast_sub h1_2, Nat.cast_sub hq_2] at hrat
    have hqne : (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) ≠ 0 := by
      have hq0 : (Fintype.card K : ℚ) ≠ 0 := by
        have := two_le_card_field (K := K); exact_mod_cast (show Fintype.card K ≠ 0 by omega)
      exact mul_ne_zero hq0 (card_sub_one_ne_zero (K := K))
    apply mul_right_cancel₀ hqne
    linear_combination -hrat
  -- Double count on `Rk1V0 K × S4`!
  have hsum_dc : ∑ X ∈ Rk1V0 K, (S4.filter fun P => R X P).card = S4.card * (Fintype.card K - 1) := by
    have h2 : ∑ P ∈ S4, ((Rk1V0 K).filter fun X => R X P).card = S4.card * (Fintype.card K - 1) := by
      rw [Finset.sum_congr rfl hR, Finset.sum_const, smul_eq_mul]
    rw [← h2]; simp only [Finset.card_filter]; exact Finset.sum_comm
  have hSS_val : ∀ X ∈ Rk1SSV0 K, (GoodPair4 X).card = (GoodPair4 ⟨E3 (K := K) 0 0, rfl⟩).card := by
    intro X hX
    rw [Rk1SSV0, Finset.mem_filter] at hX
    obtain ⟨u, v, hu, hv, hvu, rfl⟩ := hX.2
    rcases outer3_conj_normal hu hv with ⟨-, Q, hQ⟩ | ⟨h0, -, -⟩
    · have hconj : conjV0 Q (proj0 (outer3 u v)) = ⟨(dotProduct v u) • E3 (K := K) 0 0, by simp [E3]⟩ := by
        apply Subtype.ext
        have h1 : conjEquiv Q (proj0 (outer3 u v)).1 = (dotProduct v u) • E3 (K := K) 0 0 - (outer3 u v 2 2) • 1 := by
          simp only [proj0, map_sub, map_smul, hQ]
          have hI : conjEquiv Q (1 : Mat3 K) = 1 := by simp [conjEquiv]
          rw [hI]
        change (proj0 (conjEquiv Q (proj0 (outer3 u v)).1)).1 = _
        rw [h1]
        have hE : E3 (K := K) 0 0 2 2 = 0 := rfl
        simp only [proj0, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one, hE, mul_zero, zero_sub]; module
      rw [← card_goodPair4_conj Q, hconj, card_goodPair4_smul hvu (X := ⟨E3 0 0, rfl⟩)]
    · exact absurd h0 hvu
  have hNil_val : ∀ X ∈ Rk1NilV0 K, (GoodPair4 X).card = (GoodPair4 ⟨E3 (K := K) 0 1, rfl⟩).card := by
    intro X hX
    rw [Rk1NilV0, Finset.mem_filter] at hX
    obtain ⟨u, v, hu, hv, hvu, rfl⟩ := hX.2
    rcases outer3_conj_normal hu hv with ⟨hne, -, -⟩ | ⟨-, Q, hQ⟩
    · exact absurd hvu hne
    · have hconj : conjV0 Q (proj0 (outer3 u v)) = ⟨E3 (K := K) 0 1, rfl⟩ := by
        apply Subtype.ext
        have h1 : conjEquiv Q (proj0 (outer3 u v)).1 = E3 (K := K) 0 1 - (outer3 u v 2 2) • 1 := by
          simp only [proj0, map_sub, map_smul, hQ]
          have hI : conjEquiv Q (1 : Mat3 K) = 1 := by simp [conjEquiv]
          rw [hI]
        change (proj0 (conjEquiv Q (proj0 (outer3 u v)).1)).1 = _
        rw [h1]
        have hE : E3 (K := K) 0 1 2 2 = 0 := rfl
        simp only [proj0, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one, hE, zero_sub]; module
      rw [← card_goodPair4_conj Q, hconj]
  have h1 : 1 ≤ Fintype.card K := by have := two_le_card_field (K := K); omega
  have hq8 : Fintype.card K ≤ Fintype.card K ^ 8 := le_trans (by simp) (Nat.pow_le_pow_right h1 (show 1 ≤ 8 by omega))
  have hGP_E00 : ((GoodPair4 ⟨E3 (K := K) 0 0, rfl⟩).card : ℚ) =
      ((Fintype.card K : ℚ) ^ 8 - (Fintype.card K : ℚ)) - ((BadPair4 ⟨E3 (K := K) 0 0, rfl⟩).card : ℚ) := by
    have h := card_goodPair4_add_badPair4 (X := ⟨E3 (K := K) 0 0, rfl⟩) (fun h0 => by
      have := congrFun (congrFun h0 0) 0; simp [E3] at this)
    have hq := congrArg (fun n : ℕ => (n : ℚ)) h
    push_cast [Nat.cast_sub hq8] at hq
    linear_combination hq
  have hGP_E01 : ((GoodPair4 ⟨E3 (K := K) 0 1, rfl⟩).card : ℚ) =
      ((Fintype.card K : ℚ) ^ 8 - (Fintype.card K : ℚ)) - ((BadPair4 ⟨E3 (K := K) 0 1, rfl⟩).card : ℚ) := by
    have h := card_goodPair4_add_badPair4 (X := ⟨E3 (K := K) 0 1, rfl⟩) (fun h0 => by
      have := congrFun (congrFun h0 0) 1; simp [E3] at this)
    have hq := congrArg (fun n : ℕ => (n : ℚ)) h
    push_cast [Nat.cast_sub hq8] at hq
    linear_combination hq
  have hrat := congrArg (fun n : ℕ => (n : ℚ)) hsum_dc
  push_cast [Nat.cast_sub h1] at hrat
  rw [Finset.sum_congr rfl hL, ← Finset.mul_sum] at hrat
  obtain ⟨hu, hd⟩ := Rk1V0_eq_disjUnion (K := K)
  rw [hu, Finset.sum_union hd, Finset.sum_congr rfl (fun X hX => congrArg (fun n : ℕ => (n : ℚ)) (hSS_val X hX)),
    Finset.sum_congr rfl (fun X hX => congrArg (fun n : ℕ => (n : ℚ)) (hNil_val X hX)),
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hrat
  rw [card_Rk1SSV0_rat, card_Rk1NilV0_rat, hGP_E00, hGP_E01, card_badPair4_E00_rat, card_badPair4_E01_rat] at hrat
  apply mul_right_cancel₀ (card_sub_one_ne_zero (K := K))
  linear_combination -hrat

/-- Stratum `k = 3` count on `Mat3 K × Mat3 K` by subtracting the other six strata from `q^18`. -/
private lemma card_stratum3_rat :
    ((Finset.univ.filter fun X : Mat3 K × Mat3 K => dDim X.1 X.2 = 3).card : ℚ) =
      (Fintype.card K : ℚ) ^ 18 - (Fintype.card K : ℚ) ^ 16 - 2 * (Fintype.card K : ℚ) ^ 15 -
      2 * (Fintype.card K : ℚ) ^ 14 + 2 * (Fintype.card K : ℚ) ^ 13 + 4 * (Fintype.card K : ℚ) ^ 12 +
      3 * (Fintype.card K : ℚ) ^ 11 - 2 * (Fintype.card K : ℚ) ^ 10 - 4 * (Fintype.card K : ℚ) ^ 9 -
      (Fintype.card K : ℚ) ^ 8 + (Fintype.card K : ℚ) ^ 7 + (Fintype.card K : ℚ) ^ 6 := by
  let S (k : ℕ) := Finset.univ.filter fun X : Mat3 K × Mat3 K => dDim X.1 X.2 = k
  have hpart : (Finset.univ : Finset (Mat3 K × Mat3 K)).card =
      (S 3).card + (S 4).card + (S 5).card + (S 6).card + (S 8).card + (S 10).card + (S 18).card := by
    have hdisj : ∀ a b : ℕ, a ≠ b → Disjoint (S a) (S b) := fun a b hab => by
      rw [Finset.disjoint_left]; intro X ha hb
      simp only [S, Finset.mem_filter] at ha hb; exact hab (ha.2.symm.trans hb.2)
    have hunion : (Finset.univ : Finset (Mat3 K × Mat3 K)) =
        S 3 ∪ S 4 ∪ S 5 ∪ S 6 ∪ S 8 ∪ S 10 ∪ S 18 := by
      ext X; simp only [S, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      have h := dDim_mem_strata X.1 X.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h; tauto
    have hd1 : Disjoint (S 3) (S 4) := hdisj 3 4 (by omega)
    have hd2 : Disjoint (S 3 ∪ S 4) (S 5) := Finset.disjoint_union_left.mpr ⟨hdisj 3 5 (by omega), hdisj 4 5 (by omega)⟩
    have hd3 : Disjoint (S 3 ∪ S 4 ∪ S 5) (S 6) := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj 3 6 (by omega), hdisj 4 6 (by omega)⟩, hdisj 5 6 (by omega)⟩
    have hd4 : Disjoint (S 3 ∪ S 4 ∪ S 5 ∪ S 6) (S 8) := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj 3 8 (by omega), hdisj 4 8 (by omega)⟩, hdisj 5 8 (by omega)⟩, hdisj 6 8 (by omega)⟩
    have hd5 : Disjoint (S 3 ∪ S 4 ∪ S 5 ∪ S 6 ∪ S 8) (S 10) := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj 3 10 (by omega), hdisj 4 10 (by omega)⟩, hdisj 5 10 (by omega)⟩, hdisj 6 10 (by omega)⟩, hdisj 8 10 (by omega)⟩
    have hd6 : Disjoint (S 3 ∪ S 4 ∪ S 5 ∪ S 6 ∪ S 8 ∪ S 10) (S 18) := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj 3 18 (by omega), hdisj 4 18 (by omega)⟩, hdisj 5 18 (by omega)⟩, hdisj 6 18 (by omega)⟩, hdisj 8 18 (by omega)⟩, hdisj 10 18 (by omega)⟩
    rw [hunion, Finset.card_union_of_disjoint hd6, Finset.card_union_of_disjoint hd5,
      Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have huniv : (Finset.univ : Finset (Mat3 K × Mat3 K)).card = Fintype.card K ^ 18 := by
    rw [Finset.card_univ, Fintype.card_prod]
    have hm : Fintype.card (Mat3 K) = Fintype.card K ^ 9 := by
      rw [show Fintype.card (Mat3 K) = Fintype.card (Fin 3 → Fin 3 → K) from rfl]
      simp [Fintype.card_fun, ← pow_mul]
    rw [hm, ← pow_add]
  have hrat : (Fintype.card K : ℚ) ^ 18 =
      ((S 3).card : ℚ) + ((S 4).card : ℚ) + ((S 5).card : ℚ) + ((S 6).card : ℚ) +
      ((S 8).card : ℚ) + ((S 10).card : ℚ) + ((S 18).card : ℚ) := by
    rw [huniv] at hpart; exact_mod_cast hpart
  have h4 : ((S 4).card : ℚ) = (Fintype.card K : ℚ) ^ 2 * ((Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 4).card : ℚ) := by
    exact_mod_cast card_stratum_eq_q2_mul 4
  have h5 : ((S 5).card : ℚ) = (Fintype.card K : ℚ) ^ 2 * ((Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 5).card : ℚ) := by
    exact_mod_cast card_stratum_eq_q2_mul 5
  have h6 : ((S 6).card : ℚ) = (Fintype.card K : ℚ) ^ 2 * ((Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 6).card : ℚ) := by
    exact_mod_cast card_stratum_eq_q2_mul 6
  have h8 : ((S 8).card : ℚ) = (Fintype.card K : ℚ) ^ 2 * ((Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 8).card : ℚ) := by
    exact_mod_cast card_stratum_eq_q2_mul 8
  have h10 : ((S 10).card : ℚ) = (Fintype.card K : ℚ) ^ 2 * ((Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 10).card : ℚ) := by
    exact_mod_cast card_stratum_eq_q2_mul 10
  have h18 : ((S 18).card : ℚ) = (Fintype.card K : ℚ) ^ 2 * ((Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 18).card : ℚ) := by
    exact_mod_cast card_stratum_eq_q2_mul 18
  rw [h4, h5, h6, h8, h10, h18, card_stratum4_V0_rat, card_stratum5_V0_rat, card_stratum6_V0_rat,
    card_stratum8_V0_rat, card_stratum10_V0_rat, card_stratum18_V0] at hrat
  push_cast at hrat
  linear_combination -hrat

/-- Full theorem `H1` inside `OMA_MO468145_H1`. -/
lemma main_H1 : OMA.R_mo_468145_R2.H1 := by
  intro K _ _
  have hd_eq : ∀ X : Matrix (Fin 3) (Fin 3) K × Matrix (Fin 3) (Fin 3) K,
      Module.finrank K (Submodule.span K {Y : Matrix (Fin 3) (Fin 3) K × Matrix (Fin 3) (Fin 3) K |
        X.1 * Y.1 = Y.1 * X.1 ∧ X.2 * Y.2 = Y.2 * X.2 ∧ X.1 * Y.2 - Y.2 * X.1 = Y.1 * X.2 - X.2 * Y.1}) =
      dDim X.1 X.2 := fun X => span_Wsub_finrank X.1 X.2
  refine ⟨fun X => by dsimp only; rw [hd_eq X]; exact dDim_mem_strata X.1 X.2, ?_⟩
  intro k hk
  dsimp only
  have hfilt : (Finset.univ.filter fun X : Matrix (Fin 3) (Fin 3) K × Matrix (Fin 3) (Fin 3) K =>
      Module.finrank K (Submodule.span K {Y : Matrix (Fin 3) (Fin 3) K × Matrix (Fin 3) (Fin 3) K |
        X.1 * Y.1 = Y.1 * X.1 ∧ X.2 * Y.2 = Y.2 * X.2 ∧ X.1 * Y.2 - Y.2 * X.1 = Y.1 * X.2 - X.2 * Y.1}) = k) =
      (Finset.univ.filter fun X : Mat3 K × Mat3 K => dDim X.1 X.2 = k) := by
    ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd_eq X]
  rw [hfilt]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact card_stratum3_rat
  · have h : (((Finset.univ.filter fun X : Mat3 K × Mat3 K => dDim X.1 X.2 = 4).card : ℕ) : ℚ) =
        (Fintype.card K : ℚ) ^ 2 * ((Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 4).card : ℚ) := by
      exact_mod_cast card_stratum_eq_q2_mul 4
    change _ = (Fintype.card K : ℚ)^16 + 2*(Fintype.card K : ℚ)^15 + (Fintype.card K : ℚ)^14 -
      4*(Fintype.card K : ℚ)^13 - 7*(Fintype.card K : ℚ)^12 - (Fintype.card K : ℚ)^11 +
      6*(Fintype.card K : ℚ)^10 + 6*(Fintype.card K : ℚ)^9 - 3*(Fintype.card K : ℚ)^7 - (Fintype.card K : ℚ)^6
    rw [h, card_stratum4_V0_rat]; ring
  · have h : (((Finset.univ.filter fun X : Mat3 K × Mat3 K => dDim X.1 X.2 = 5).card : ℕ) : ℚ) =
        (Fintype.card K : ℚ) ^ 2 * ((Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 5).card : ℚ) := by
      exact_mod_cast card_stratum_eq_q2_mul 5
    change _ = (Fintype.card K : ℚ)^14 + 2*(Fintype.card K : ℚ)^13 + 2*(Fintype.card K : ℚ)^12 -
      3*(Fintype.card K : ℚ)^11 - 8*(Fintype.card K : ℚ)^10 - 4*(Fintype.card K : ℚ)^9 +
      5*(Fintype.card K : ℚ)^8 + 8*(Fintype.card K : ℚ)^7 + 2*(Fintype.card K : ℚ)^6 -
      3*(Fintype.card K : ℚ)^5 - 2*(Fintype.card K : ℚ)^4
    rw [h, card_stratum5_V0_rat]; ring
  · have h : (((Finset.univ.filter fun X : Mat3 K × Mat3 K => dDim X.1 X.2 = 6).card : ℕ) : ℚ) =
        (Fintype.card K : ℚ) ^ 2 * ((Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 6).card : ℚ) := by
      exact_mod_cast card_stratum_eq_q2_mul 6
    change _ = (Fintype.card K : ℚ)^12 + (Fintype.card K : ℚ)^11 + 2*(Fintype.card K : ℚ)^10 -
      5*(Fintype.card K : ℚ)^8 - 4*(Fintype.card K : ℚ)^7 + 3*(Fintype.card K : ℚ)^5 + 2*(Fintype.card K : ℚ)^4
    rw [h, card_stratum6_V0_rat]; ring
  · have h : (((Finset.univ.filter fun X : Mat3 K × Mat3 K => dDim X.1 X.2 = 8).card : ℕ) : ℚ) =
        (Fintype.card K : ℚ) ^ 2 * ((Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 8).card : ℚ) := by
      exact_mod_cast card_stratum_eq_q2_mul 8
    change _ = 2*(Fintype.card K : ℚ)^10 + 2*(Fintype.card K : ℚ)^9 - 4*(Fintype.card K : ℚ)^7 -
      4*(Fintype.card K : ℚ)^6 + 2*(Fintype.card K : ℚ)^4 + 2*(Fintype.card K : ℚ)^3
    rw [h, card_stratum8_V0_rat]; ring
  · have h : (((Finset.univ.filter fun X : Mat3 K × Mat3 K => dDim X.1 X.2 = 10).card : ℕ) : ℚ) =
        (Fintype.card K : ℚ) ^ 2 * ((Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 10).card : ℚ) := by
      exact_mod_cast card_stratum_eq_q2_mul 10
    change _ = (Fintype.card K : ℚ)^8 + 2*(Fintype.card K : ℚ)^7 + 2*(Fintype.card K : ℚ)^6 -
      2*(Fintype.card K : ℚ)^4 - 2*(Fintype.card K : ℚ)^3 - (Fintype.card K : ℚ)^2
    rw [h, card_stratum10_V0_rat]; ring
  · have h : (((Finset.univ.filter fun X : Mat3 K × Mat3 K => dDim X.1 X.2 = 18).card : ℕ) : ℚ) =
        (Fintype.card K : ℚ) ^ 2 * ((Finset.univ.filter fun X : V0 K × V0 K => dDim X.1.1 X.2.1 = 18).card : ℚ) := by
      exact_mod_cast card_stratum_eq_q2_mul 18
    change _ = (Fintype.card K : ℚ)^2
    rw [h, card_stratum18_V0]; push_cast; ring

end StratumCounting

end OMA_MO468145_H1

theorem OMA.solution : OMA.R_mo_468145_R2.H1 := OMA_MO468145_H1.main_H1


