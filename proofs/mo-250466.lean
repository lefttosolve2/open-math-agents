import OMAStatements.S_mo_250466
import Mathlib

open scoped Matrix Quaternion
open OMA.S_mo_250466

namespace OMA_Helpers

private theorem imag_re (q : sp1Lie) : q.1.re = 0 := q.2

private theorem imag_expand (q : sp1Lie) :
    q = q.1.imI • quatI + q.1.imJ • quatJ + q.1.imK • quatK := by
  apply Subtype.ext
  change q.1 = q.1.imI • quatI.1 + q.1.imJ • quatJ.1 + q.1.imK • quatK.1
  apply Quaternion.ext <;>
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul,
      Quaternion.imJ_smul, Quaternion.imK_smul] <;>
    simp [quatI, quatJ, quatK, imag_re]

private theorem ij_bracket : ⁅quatI, quatJ⁆ = (2 : ℝ) • quatK := by
  apply Subtype.ext
  change quatI.1 * quatJ.1 - quatJ.1 * quatI.1 = (2 : ℝ) • quatK.1
  apply Quaternion.ext <;>
    simp only [Quaternion.re_sub, Quaternion.imI_sub,
      Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
      Quaternion.imJ_smul, Quaternion.imK_smul] <;>
    norm_num [quatI, quatJ, quatK]

private theorem quaternion_ops {A : Type*} [Ring A] [Algebra ℝ A]
    (I J K : A) (hi : I ^ 2 = -1) (hj : J ^ 2 = -1)
    (hs : (I + J) ^ 2 = -(2 : ℝ) • (1 : A))
    (hb : I * J - J * I = (2 : ℝ) • K) :
    I * J = K ∧ J * I = -K := by
  simp only [pow_two] at hi hj hs
  have ha : I * J + J * I = 0 := by
    have hh : I * I + J * J + (I * J + J * I) = -(2 : ℝ) • (1 : A) := by
      calc
        _ = (I + J) * (I + J) := by noncomm_ring
        _ = _ := hs
    rw [hi, hj, neg_smul, two_smul, neg_add] at hh
    exact add_left_cancel (hh.trans (add_zero _).symm)
  constructor
  · calc
      I * J = (2 : ℝ)⁻¹ • ((I * J + J * I) + (I * J - J * I)) := by module
      _ = K := by rw [ha, hb, zero_add, smul_smul]; norm_num
  · calc
      J * I = (2 : ℝ)⁻¹ • ((I * J + J * I) - (I * J - J * I)) := by module
      _ = -K := by rw [ha, hb, zero_sub, smul_neg, smul_smul]; norm_num

private theorem quaternion_cycles {A : Type*} [Ring A] (I J K : A)
    (hi : I ^ 2 = -1) (hj : J ^ 2 = -1) (hk : K ^ 2 = -1)
    (hij : I * J = K) (hji : J * I = -K) :
    J * K = I ∧ K * I = J ∧ I * J * K = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · calc
      J * K = -(J * (J * I)) := by rw [hji, mul_neg, neg_neg]
      _ = I := by rw [← mul_assoc, ← pow_two, hj, neg_mul, one_mul, neg_neg]
  · calc
      K * I = -((J * I) * I) := by rw [hji, neg_mul, neg_neg]
      _ = J := by rw [mul_assoc, ← pow_two, hi, mul_neg, mul_one, neg_neg]
  · rw [hij, ← pow_two, hk]

private theorem action_module {M : Type*} [AddCommGroup M] [Module ℝ M]
    (I J K : Module.End ℝ M) (hi : I ^ 2 = -1) (hj : J ^ 2 = -1)
    (hij : I * J = K) (hji : J * I = -K) :
    ∃ _ : Module ℍ[ℝ] M, ∀ (r : ℝ) (v : M), (algebraMap ℝ ℍ[ℝ] r) • v = r • v := by
  let B : QuaternionAlgebra.Basis (Module.End ℝ M) (-1 : ℝ) 0 (-1) :=
    ⟨I, J, K, by simpa [pow_two] using hi, by simpa [pow_two] using hj,
      hij, by simpa using hji⟩
  let F : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ M := QuaternionAlgebra.lift B
  refine ⟨Module.compHom M F.toRingHom, ?_⟩
  intro r v
  change F (algebraMap ℝ ℍ[ℝ] r) v = r • v
  rw [F.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]

section General
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
variable (θ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) (W : WolfPairData θ)

private theorem general :
    let J₁ : Module.End ℝ (pSub θ) := isotropyRep θ (W.sp1Hom quatI)
    let J₂ : Module.End ℝ (pSub θ) := isotropyRep θ (W.sp1Hom quatJ)
    let J₃ : Module.End ℝ (pSub θ) := isotropyRep θ (W.sp1Hom quatK)
    let Q : Submodule ℝ (Module.End ℝ (pSub θ)) := Submodule.span ℝ {J₁, J₂, J₃}
    J₁ ^ 2 = -1 ∧ J₂ ^ 2 = -1 ∧ J₃ ^ 2 = -1 ∧
    J₁ * J₂ = J₃ ∧ J₂ * J₃ = J₁ ∧ J₃ * J₁ = J₂ ∧ J₁ * J₂ * J₃ = -1 ∧
    (∃ _ : Module ℍ[ℝ] (pSub θ),
      ∀ (r : ℝ) (v : pSub θ), (algebraMap ℝ ℍ[ℝ] r) • v = r • v) ∧
    (∀ x : W.kSub,
      isotropyRep θ (x : hSub θ) * J₁ - J₁ * isotropyRep θ (x : hSub θ) = 0 ∧
      isotropyRep θ (x : hSub θ) * J₂ - J₂ * isotropyRep θ (x : hSub θ) = 0 ∧
      isotropyRep θ (x : hSub θ) * J₃ - J₃ * isotropyRep θ (x : hSub θ) = 0) ∧
    (∀ (x : hSub θ) (T : Module.End ℝ (pSub θ)),
      T ∈ Q → isotropyRep θ x * T - T * isotropyRep θ x ∈ Q) := by
  intro I J K Q
  let F := (isotropyRep θ).comp W.sp1Hom
  have hnormI : quatI.1.normSq = 1 :=
    by rw [Quaternion.normSq_def']; norm_num [quatI]
  have hnormJ : quatJ.1.normSq = 1 :=
    by rw [Quaternion.normSq_def']; norm_num [quatJ]
  have hnormK : quatK.1.normSq = 1 :=
    by rw [Quaternion.normSq_def']; norm_num [quatK]
  have hnormIJ : (quatI.1 + quatJ.1).normSq = 2 := by
    rw [Quaternion.normSq_def']
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]
    norm_num [quatI, quatJ]
  have square (q : sp1Lie) (hq : q.1.normSq = 1) : F q ^ 2 = -1 := by
    have h := W.quat_action q
    rw [hq] at h
    exact h.trans (neg_one_smul ℝ (1 : Module.End ℝ (pSub θ)))
  have hi : I ^ 2 = -1 := square quatI hnormI
  have hj : J ^ 2 = -1 := square quatJ hnormJ
  have hk : K ^ 2 = -1 := square quatK hnormK
  have hs : (I + J) ^ 2 = -(2 : ℝ) • (1 : Module.End ℝ (pSub θ)) := by
    have h := W.quat_action (quatI + quatJ)
    change (F (quatI + quatJ)) ^ 2 = -(quatI.1 + quatJ.1).normSq • _ at h
    rwa [map_add, hnormIJ] at h
  have hb : I * J - J * I = (2 : ℝ) • K := by
    change ⁅F quatI, F quatJ⁆ = (2 : ℝ) • F quatK
    rw [← F.map_lie, ij_bracket, map_smul]
  obtain ⟨hij, hji⟩ := quaternion_ops I J K hi hj hs hb
  obtain ⟨hjk, hki, hijk⟩ := quaternion_cycles I J K hi hj hk hij hji
  have hcomm (x : W.kSub) (q : sp1Lie) :
      ⁅isotropyRep θ (x : hSub θ), F q⁆ = 0 := by
    change ⁅isotropyRep θ (x : hSub θ), isotropyRep θ (W.sp1Hom q)⁆ = 0
    rw [← (isotropyRep θ).map_lie, W.comm_k_sp1, map_zero]
  have hF (q : sp1Lie) : F q ∈ Q := by
    have hI : I ∈ Q := Submodule.subset_span (by simp)
    have hJ : J ∈ Q := Submodule.subset_span (by simp)
    have hK : K ∈ Q := Submodule.subset_span (by simp)
    nth_rw 1 [imag_expand q]
    simp only [map_add, map_smul]
    exact Q.add_mem (Q.add_mem (Q.smul_mem _ hI) (Q.smul_mem _ hJ)) (Q.smul_mem _ hK)
  have hQ : Q ≤ F.toLinearMap.range := by
    apply Submodule.span_le.mpr
    intro T hT
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl
    · exact ⟨quatI, rfl⟩
    · exact ⟨quatJ, rfl⟩
    · exact ⟨quatK, rfl⟩
  refine ⟨hi, hj, hk, hij, hjk, hki, hijk, action_module I J K hi hj hij hji,
    fun x => ⟨hcomm x quatI, hcomm x quatJ, hcomm x quatK⟩, ?_⟩
  intro x T hT
  obtain ⟨q, rfl⟩ := LinearMap.mem_range.mp (hQ hT)
  have hx : x ∈ W.kSub.toSubmodule ⊔ W.sp1Hom.range.toSubmodule := by
    rw [W.span_h]
    trivial
  obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨r, rfl⟩ := (LieHom.mem_range W.sp1Hom y).mp hy
  change ⁅isotropyRep θ (u + W.sp1Hom r), F q⁆ ∈ Q
  rw [map_add, add_lie, hcomm ⟨u, hu⟩, zero_add]
  change ⁅F r, F q⁆ ∈ Q
  rw [← F.map_lie]
  exact hF _
end General

open Matrix

private def qLeft (q : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![q.re, -q.imI, -q.imJ, -q.imK;
    q.imI, q.re, -q.imK, q.imJ;
    q.imJ, q.imK, q.re, -q.imI;
    q.imK, -q.imJ, q.imI, q.re]

private def qRight (q : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![q.re, -q.imI, -q.imJ, -q.imK;
    q.imI, q.re, q.imK, -q.imJ;
    q.imJ, -q.imK, q.re, q.imI;
    q.imK, q.imJ, -q.imI, q.re]

private theorem left_add (q r : ℍ[ℝ]) : qLeft (q + r) = qLeft q + qLeft r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qLeft, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add] <;> ring

private theorem left_sub (q r : ℍ[ℝ]) : qLeft (q - r) = qLeft q - qLeft r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qLeft, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
      Quaternion.imK_sub] <;> ring

private theorem left_smul (c : ℝ) (q : ℍ[ℝ]) : qLeft (c • q) = c • qLeft q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qLeft, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
      Quaternion.imK_smul, smul_eq_mul]

private theorem left_mul (q r : ℍ[ℝ]) : qLeft (q * r) = qLeft q * qLeft r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qLeft, Matrix.mul_apply, Fin.sum_univ_four, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

private theorem left_right (q r : ℍ[ℝ]) : qLeft q * qRight r = qRight r * qLeft q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qLeft, qRight, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem left_skew (q : sp1Lie) : (qLeft q.1)ᵀ = -qLeft q.1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qLeft, imag_re]

private theorem left_square (q : sp1Lie) :
    qLeft q.1 * qLeft q.1 = -q.1.normSq • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [← left_mul]
  have h : q.1 * q.1 = ⟨-q.1.normSq, 0, 0, 0⟩ := by
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, Quaternion.normSq_def', imag_re] <;> ring
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qLeft, smul_eq_mul]

private theorem skew_split (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : Aᵀ = -A) :
    ∃ (q : sp1Lie) (r : ℍ[ℝ]), A = qLeft q.1 + qRight r := by
  let q : sp1Lie :=
    ⟨⟨0, (A 1 0 + A 3 2) / 2, (A 2 0 + A 1 3) / 2, (A 3 0 + A 2 1) / 2⟩, rfl⟩
  let r : ℍ[ℝ] :=
    ⟨0, (A 1 0 - A 3 2) / 2, (A 2 0 - A 1 3) / 2, (A 3 0 - A 2 1) / 2⟩
  have h (i j : Fin 4) : A j i = -A i j := congrArg (fun M => M i j) hA
  have hd (i : Fin 4) : A i i = 0 := by linarith only [h i i]
  refine ⟨q, r, ?_⟩
  ext i j
  have hij := h j i
  fin_cases i <;> fin_cases j <;> simp [q, r, qLeft, qRight, hd] <;>
    ring_nf <;> exact hij

private abbrev Idx (m : ℕ) := Fin 4 ⊕ Fin m
private abbrev Mat (m : ℕ) := Matrix (Idx m) (Idx m) ℝ
private abbrev Grass (m : ℕ) := grassmannInvolution m

private theorem skew_mem {m : ℕ} (A : Mat m) :
    A ∈ skewAdjointMatricesLieSubalgebra (1 : Mat m) ↔ Aᵀ = -A := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  simp [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]

private theorem so_skew {m : ℕ} (A : soLie m) : (A.1 : Mat m)ᵀ = -A.1 :=
  (skew_mem _).mp A.2

private theorem grass_matrix {m : ℕ} (A : soLie m) :
    (Grass m A).1 = blockSign m * A.1 * blockSign m := rfl

private theorem grass_entry {m : ℕ} (A : soLie m) (i j : Idx m) :
    (Grass m A).1 i j =
      (Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) i) * A.1 i j *
      (Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) j) := by
  rw [grass_matrix, blockSign, Matrix.mul_diagonal, Matrix.diagonal_mul]

private theorem grass_twice (m : ℕ) (A : soLie m) : Grass m (Grass m A) = A := by
  apply Subtype.ext
  ext i j
  rw [grass_entry, grass_entry]
  cases i <;> cases j <;> simp

private def diagBlock (A : Matrix (Fin 4) (Fin 4) ℝ) (D : Matrix (Fin m) (Fin m) ℝ) :
    Mat m := Matrix.fromBlocks A 0 0 D

private def offBlock (B : Matrix (Fin 4) (Fin m) ℝ) : Mat m :=
  Matrix.fromBlocks 0 B (-Bᵀ) 0

private theorem diag_mul (A C : Matrix (Fin 4) (Fin 4) ℝ)
    (D E : Matrix (Fin m) (Fin m) ℝ) :
    diagBlock A D * diagBlock C E = diagBlock (A * C) (D * E) := by
  simp [diagBlock, Matrix.fromBlocks_multiply]

private theorem diag_sub (A C : Matrix (Fin 4) (Fin 4) ℝ)
    (D E : Matrix (Fin m) (Fin m) ℝ) :
    diagBlock A D - diagBlock C E = diagBlock (A - C) (D - E) := by
  ext i j
  cases i <;> cases j <;> simp [diagBlock]

private def diagSo (A : Matrix (Fin 4) (Fin 4) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (hA : Aᵀ = -A) (hD : Dᵀ = -D) : hSub (Grass m) :=
  ⟨⟨diagBlock A D, (skew_mem _).mpr (by
      simp [diagBlock, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, hA, hD])⟩, by
    change Grass m _ = _
    apply Subtype.ext
    ext i j
    rw [grass_entry]
    cases i <;> cases j <;> simp [diagBlock]⟩

private def offSo (B : Matrix (Fin 4) (Fin m) ℝ) : pSub (Grass m) :=
  ⟨⟨offBlock B, (skew_mem _).mpr (by
      simp [offBlock, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg])⟩, by
    change Grass m _ = -_
    apply Subtype.ext
    ext i j
    rw [grass_entry]
    cases i <;> cases j <;> simp [offBlock]⟩

private theorem fixed_blocks {m : ℕ} (x : hSub (Grass m)) :
    x.1.1 = diagBlock x.1.1.toBlocks₁₁ x.1.1.toBlocks₂₂ := by
  have hx : Grass m x.1 = x.1 := x.2
  have h (i j : Idx m) : (Grass m x.1).1 i j = x.1.1 i j :=
    congrArg (fun A : soLie m => A.1 i j) hx
  ext i j
  have hh := h i j
  rw [grass_entry] at hh
  cases i <;> cases j <;> simp [diagBlock] at hh ⊢ <;> first | rfl | linarith

private theorem off_blocks {m : ℕ} (x : pSub (Grass m)) :
    x.1.1 = offBlock x.1.1.toBlocks₁₂ := by
  have hx : Grass m x.1 = -x.1 := x.2
  have h (i j : Idx m) : (Grass m x.1).1 i j = -x.1.1 i j :=
    congrArg (fun A : soLie m => A.1 i j) hx
  ext i j
  have hh := h i j
  have hs : x.1.1 i j = -x.1.1 j i :=
    congrArg (fun A : Mat m => A j i) (so_skew x.1)
  rw [grass_entry] at hh
  cases i <;> cases j <;> simp [offBlock] at hh ⊢ <;> first | rfl | exact hs | linarith

private def grassEquiv (m : ℕ) :
    pSub (Grass m) ≃ₗ[ℝ] Matrix (Fin 4) (Fin m) ℝ where
  toFun x := x.1.1.toBlocks₁₂
  invFun := offSo
  left_inv x := Subtype.ext (Subtype.ext (off_blocks x).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def grassHom (m : ℕ) : sp1Lie →ₗ⁅ℝ⁆ hSub (Grass m) where
  toFun q := diagSo (qLeft q.1) 0 (left_skew q) (by simp)
  map_add' q r := by
    apply Subtype.ext
    apply Subtype.ext
    change diagBlock (qLeft (q.1 + r.1)) (0 : Matrix (Fin m) (Fin m) ℝ) =
      diagBlock (qLeft q.1) 0 + diagBlock (qLeft r.1) 0
    simp [left_add, diagBlock, Matrix.fromBlocks_add]
  map_smul' c q := by
    apply Subtype.ext
    apply Subtype.ext
    change diagBlock (qLeft (c • q.1)) (0 : Matrix (Fin m) (Fin m) ℝ) =
      c • diagBlock (qLeft q.1) 0
    simp [left_smul, diagBlock, Matrix.fromBlocks_smul]
  map_lie' {q r} := by
    apply Subtype.ext
    apply Subtype.ext
    change diagBlock (qLeft (q.1 * r.1 - r.1 * q.1)) (0 : Matrix (Fin m) (Fin m) ℝ) =
      diagBlock (qLeft q.1) 0 * diagBlock (qLeft r.1) 0 -
        diagBlock (qLeft r.1) 0 * diagBlock (qLeft q.1) 0
    simp [left_sub, left_mul, diag_mul, diag_sub]

private theorem grassHom_matrix (m : ℕ) (q : sp1Lie) :
    (grassHom m q).1.1 = diagBlock (qLeft q.1) 0 := rfl

private def grassCentral (m : ℕ) : LieSubalgebra ℝ (hSub (Grass m)) where
  carrier := {x | ∀ q : sp1Lie, ⁅x, grassHom m q⁆ = 0}
  zero_mem' q := zero_lie _
  add_mem' hx hy q := by rw [add_lie, hx q, hy q, add_zero]
  smul_mem' c {_} hx q := by rw [smul_lie, hx q, smul_zero]
  lie_mem' hx hy q := by rw [lie_lie, hx q, hy q, lie_zero, lie_zero, sub_zero]

private theorem grass_span (m : ℕ) :
    (grassCentral m).toSubmodule ⊔ (grassHom m).range.toSubmodule = ⊤ := by
  apply top_unique
  intro x _
  let A := x.1.1.toBlocks₁₁
  let D := x.1.1.toBlocks₂₂
  have hA : Aᵀ = -A :=
    congrArg (fun M : Mat m => M.toBlocks₁₁) (so_skew x.1)
  obtain ⟨q, r, hq⟩ := skew_split A hA
  have hres : (x - grassHom m q).1.1 = diagBlock (qRight r) D := by
    change x.1.1 - (grassHom m q).1.1 = _
    rw [grassHom_matrix, fixed_blocks x, diag_sub, sub_zero]
    change diagBlock (A - qLeft q.1) D = _
    rw [hq]
    congr 1
    abel
  apply Submodule.mem_sup.mpr
  refine ⟨x - grassHom m q, ?_, grassHom m q, ⟨q, rfl⟩, sub_add_cancel _ _⟩
  intro s
  apply Subtype.ext
  apply Subtype.ext
  change (x - grassHom m q).1.1 * (grassHom m s).1.1 -
    (grassHom m s).1.1 * (x - grassHom m q).1.1 = 0
  rw [hres, grassHom_matrix, diag_mul, diag_mul, left_right]
  simp

private theorem grass_action (m : ℕ) (q : sp1Lie) (v : pSub (Grass m)) :
    grassEquiv m (isotropyRep (Grass m) (grassHom m q) v) =
      qLeft q.1 * grassEquiv m v := by
  let B := v.1.1.toBlocks₁₂
  change ((grassHom m q).1.1 * v.1.1 - v.1.1 * (grassHom m q).1.1).toBlocks₁₂ = qLeft q.1 * B
  rw [grassHom_matrix, off_blocks v]
  change ((diagBlock (qLeft q.1) 0 * offBlock B) -
    offBlock B * diagBlock (qLeft q.1) 0).toBlocks₁₂ = _
  rw [diagBlock, offBlock, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext i j
  simp [Matrix.toBlocks₁₂]

private theorem grass_wolf (m : ℕ) : Nonempty (WolfPairData (Grass m)) := by
  refine ⟨⟨grass_twice m, grassCentral m, grassHom m, fun x => x.2, grass_span m, ?_⟩⟩
  intro q
  apply LinearMap.ext
  intro v
  apply (grassEquiv m).injective
  change grassEquiv m (isotropyRep (Grass m) (grassHom m q)
      (isotropyRep (Grass m) (grassHom m q) v)) =
    grassEquiv m (-q.1.normSq • v)
  rw [map_smul, grass_action, grass_action, ← Matrix.mul_assoc, left_square]
  simp

private theorem grass_dim (m : ℕ) : Module.finrank ℝ (pSub (Grass m)) = 4 * m := by
  rw [(grassEquiv m).finrank_eq, Module.finrank_matrix]
  simp

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_250466.main := by
  refine ⟨general, fun m _ => ⟨grass_wolf m, grass_dim m⟩, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> decide
  · intro k
    fin_cases k <;> decide
  · decide
