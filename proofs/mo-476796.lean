import OMAStatements.S_mo_476796
import Mathlib

section Disproof

open scoped BigOperators TensorProduct
open OMA.S_mo_476796

namespace Mo476796

/-! ### 1. The Cartan datum of `sl_2` and generic parameter `q = 2` in `ℂˣ` -/

private def sl2Datum : CartanDatum 1 where
  A := Matrix.of fun _ _ => 2
  d := fun _ => 1
  d_pos := fun _ => Nat.one_pos
  diag := fun _ => rfl
  off_diag_nonpos := fun i j h => absurd (Subsingleton.elim i j) h
  symm := fun _ _ => rfl
  posDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun _ _ => by simp) fun v hv => ?_
    have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by rw [Subsingleton.elim i 0]; exact h0)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, star_trivial, Matrix.of_apply, Nat.cast_one, Int.cast_one, one_mul, Int.cast_ofNat]
    nlinarith [mul_self_pos.mpr hv0]

private noncomputable def q2 : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)

private lemma q2_not_isOfFinOrder : ¬ IsOfFinOrder q2 := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨m, hm, hpow⟩
  have h1 : ((2 : ℝ) : ℂ) ^ m = 1 := by simpa [q2, Units.ext_iff] using hpow
  have h2 : (2 : ℝ) ^ m = 1 := by exact_mod_cast h1
  have h3 : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) hm.ne'
  linarith

private lemma qStep_sl2 (i : Fin 1) : qStep sl2Datum q2 i = q2 := by
  simp [qStep, sl2Datum]

private lemma qDenom_q2 : qDenom q2 = (3 / 2 : ℂ) := by
  simp [qDenom, q2]; norm_num

private lemma corootPair_sl2 (μ : Fin 1 → ℤ) : corootPair sl2Datum 0 μ = 2 * μ 0 := by
  simp [corootPair, sl2Datum, mul_comm]

private lemma mem_peterWeyl_sl2 (μ : Fin 1 → ℤ) :
    μ ∈ peterWeylWeights sl2Datum ↔ 0 ≤ μ 0 := by
  change (∀ i : Fin 1, 0 ≤ corootPair sl2Datum i μ ∧ 2 ∣ corootPair sl2Datum i μ) ↔ 0 ≤ μ 0
  simp only [Fin.forall_fin_one, corootPair_sl2]
  exact ⟨fun h => by omega, fun h => ⟨by omega, dvd_mul_right 2 (μ 0)⟩⟩

/-! ### 2. Universal algebra presentation and Hopf algebra structure of `U_2(sl_2)` -/

private inductive Sl2Rel : FreeAlgebra ℂ (Fin 4) → FreeAlgebra ℂ (Fin 4) → Prop
  | k_ki : Sl2Rel (FreeAlgebra.ι ℂ 2 * FreeAlgebra.ι ℂ 3) 1
  | ki_k : Sl2Rel (FreeAlgebra.ι ℂ 3 * FreeAlgebra.ι ℂ 2) 1
  | k_e : Sl2Rel (FreeAlgebra.ι ℂ 2 * FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 3)
      ((4 : ℂ) • FreeAlgebra.ι ℂ 0)
  | k_f : Sl2Rel (FreeAlgebra.ι ℂ 2 * FreeAlgebra.ι ℂ 1 * FreeAlgebra.ι ℂ 3)
      ((1 / 4 : ℂ) • FreeAlgebra.ι ℂ 1)
  | e_f : Sl2Rel (FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 1 - FreeAlgebra.ι ℂ 1 * FreeAlgebra.ι ℂ 0)
      ((2 / 3 : ℂ) • (FreeAlgebra.ι ℂ 2 - FreeAlgebra.ι ℂ 3))

private abbrev Uq : Type := RingQuot Sl2Rel

private noncomputable def uE : Uq := RingQuot.mkAlgHom ℂ Sl2Rel (FreeAlgebra.ι ℂ 0)
private noncomputable def uF : Uq := RingQuot.mkAlgHom ℂ Sl2Rel (FreeAlgebra.ι ℂ 1)
private noncomputable def uK : Uq := RingQuot.mkAlgHom ℂ Sl2Rel (FreeAlgebra.ι ℂ 2)
private noncomputable def uKi : Uq := RingQuot.mkAlgHom ℂ Sl2Rel (FreeAlgebra.ι ℂ 3)

private lemma uK_mul_uKi : uK * uKi = 1 := by
  simpa [uK, uKi, map_mul] using RingQuot.mkAlgHom_rel ℂ Sl2Rel.k_ki

private lemma uKi_mul_uK : uKi * uK = 1 := by
  simpa [uK, uKi, map_mul] using RingQuot.mkAlgHom_rel ℂ Sl2Rel.ki_k

private lemma uK_conj_uE : uK * uE * uKi = (4 : ℂ) • uE := by
  simpa [uK, uKi, uE, map_mul, map_smul] using RingQuot.mkAlgHom_rel ℂ Sl2Rel.k_e

private lemma uK_conj_uF : uK * uF * uKi = (1 / 4 : ℂ) • uF := by
  simpa [uK, uKi, uF, map_mul, map_smul] using RingQuot.mkAlgHom_rel ℂ Sl2Rel.k_f

private lemma uE_mul_uF_sub : uE * uF - uF * uE = (2 / 3 : ℂ) • (uK - uKi) := by
  simpa [uE, uF, uK, uKi, map_mul, map_sub, map_smul] using RingQuot.mkAlgHom_rel ℂ Sl2Rel.e_f

private lemma uE_mul_uF : uE * uF = uF * uE + (2 / 3 : ℂ) • (uK - uKi) :=
  eq_add_of_sub_eq' uE_mul_uF_sub

private noncomputable def uKUnit : Uqˣ where
  val := uK
  inv := uKi
  val_inv := uK_mul_uKi
  inv_val := uKi_mul_uK

private noncomputable def kPow (b : ℤ) : Uq := ((uKUnit ^ b : Uqˣ) : Uq)

private lemma kPow_zero : kPow 0 = 1 := by simp [kPow]
private lemma kPow_one : kPow 1 = uK := by simp [kPow, uKUnit]
private lemma kPow_neg_one : kPow (-1) = uKi := by simp [kPow, uKUnit]
private lemma kPow_add (a b : ℤ) : kPow (a + b) = kPow a * kPow b := by
  simp [kPow, zpow_add]
private lemma kPow_natCast (m : ℕ) : kPow (m : ℤ) = uK ^ m := by simp [kPow, uKUnit]
private lemma kPow_neg_natCast (m : ℕ) : kPow (-(m : ℤ)) = uKi ^ m := by
  simp [kPow, zpow_neg, ← inv_pow, uKUnit]

private lemma uK_mul_uE : uK * uE = (4 : ℂ) • (uE * uK) := by
  calc uK * uE = (uK * uE * uKi) * uK := by rw [mul_assoc, uKi_mul_uK, mul_one]
    _ = (4 : ℂ) • (uE * uK) := by rw [uK_conj_uE, smul_mul_assoc]

private lemma uE_mul_uK : uE * uK = (1 / 4 : ℂ) • (uK * uE) := by
  rw [uK_mul_uE, smul_smul]; norm_num

private lemma uKi_mul_uE : uKi * uE = (1 / 4 : ℂ) • (uE * uKi) := by
  calc uKi * uE = uKi * (uE * uK) * uKi := by simp [mul_assoc, uK_mul_uKi]
    _ = (1 / 4 : ℂ) • (uE * uKi) := by
      rw [uE_mul_uK, mul_smul_comm, smul_mul_assoc, ← mul_assoc, uKi_mul_uK, one_mul]

private lemma uE_mul_uKi : uE * uKi = (4 : ℂ) • (uKi * uE) := by
  rw [uKi_mul_uE, smul_smul]; norm_num

private lemma uK_mul_uF : uK * uF = (1 / 4 : ℂ) • (uF * uK) := by
  calc uK * uF = (uK * uF * uKi) * uK := by rw [mul_assoc, uKi_mul_uK, mul_one]
    _ = (1 / 4 : ℂ) • (uF * uK) := by rw [uK_conj_uF, smul_mul_assoc]

private lemma uF_mul_uK : uF * uK = (4 : ℂ) • (uK * uF) := by
  rw [uK_mul_uF, smul_smul]; norm_num

private lemma uKi_mul_uF : uKi * uF = (4 : ℂ) • (uF * uKi) := by
  calc uKi * uF = uKi * (uF * uK) * uKi := by simp [mul_assoc, uK_mul_uKi]
    _ = (4 : ℂ) • (uF * uKi) := by
      rw [uF_mul_uK, mul_smul_comm, smul_mul_assoc, ← mul_assoc, uKi_mul_uK, one_mul]

private lemma uF_mul_uKi : uF * uKi = (1 / 4 : ℂ) • (uKi * uF) := by
  rw [uKi_mul_uF, smul_smul]; norm_num

private lemma kPow_mul_uE (b : ℤ) : kPow b * uE = ((4 : ℂ) ^ b) • (uE * kPow b) := by
  induction b using Int.induction_on with
  | zero => simp [kPow_zero]
  | succ m ih =>
      rw [kPow_add, kPow_one, mul_assoc, uK_mul_uE, mul_smul_comm, ← mul_assoc, ih,
        smul_mul_assoc, smul_smul, zpow_add_one₀ (by norm_num : (4 : ℂ) ≠ 0), mul_assoc, mul_comm]
  | pred m ih =>
      rw [sub_eq_add_neg, kPow_add, kPow_neg_one, mul_assoc, uKi_mul_uE, mul_smul_comm,
        ← mul_assoc, ih, smul_mul_assoc, smul_smul, zpow_add₀ (by norm_num : (4 : ℂ) ≠ 0),
        zpow_neg_one, mul_assoc]; congr 1; ring

private lemma uE_mul_kPow (b : ℤ) : uE * kPow b = ((4 : ℂ) ^ (-b)) • (kPow b * uE) := by
  rw [kPow_mul_uE, smul_smul, ← zpow_add₀ (by norm_num : (4 : ℂ) ≠ 0), neg_add_cancel, zpow_zero,
    one_smul]

private lemma kPow_mul_uF (b : ℤ) : kPow b * uF = ((4 : ℂ) ^ (-b)) • (uF * kPow b) := by
  induction b using Int.induction_on with
  | zero => simp [kPow_zero]
  | succ m ih =>
      rw [kPow_add, kPow_one, mul_assoc, uK_mul_uF, mul_smul_comm, ← mul_assoc, ih,
        smul_mul_assoc, smul_smul, neg_add, zpow_add₀ (by norm_num : (4 : ℂ) ≠ 0),
        zpow_neg_one, mul_assoc]; congr 1; ring
  | pred m ih =>
      rw [sub_eq_add_neg, kPow_add, kPow_neg_one, mul_assoc, uKi_mul_uF, mul_smul_comm,
        ← mul_assoc, ih, smul_mul_assoc, smul_smul,
        show -(-(m : ℤ) + -1) = -( -(m : ℤ)) + 1 by omega,
        zpow_add_one₀ (by norm_num : (4 : ℂ) ≠ 0), mul_assoc, mul_comm]

private lemma uF_mul_kPow (b : ℤ) : uF * kPow b = ((4 : ℂ) ^ b) • (kPow b * uF) := by
  rw [kPow_mul_uF, smul_smul, ← zpow_add₀ (by norm_num : (4 : ℂ) ≠ 0), add_neg_cancel, zpow_zero,
    one_smul]

private lemma kPow_mul_uE_pow (b : ℤ) (c : ℕ) :
    kPow b * uE ^ c = ((4 : ℂ) ^ (b * c)) • (uE ^ c * kPow b) := by
  induction c with
  | zero => simp
  | succ c ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, kPow_mul_uE, mul_smul_comm,
        ← mul_assoc, ← pow_succ, smul_smul, ← zpow_add₀ (by norm_num : (4 : ℂ) ≠ 0)]
      push_cast; ring_nf

private lemma kPow_mul_uF_pow (b : ℤ) (a : ℕ) :
    kPow b * uF ^ a = ((4 : ℂ) ^ (-(b * a))) • (uF ^ a * kPow b) := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, kPow_mul_uF, mul_smul_comm,
        ← mul_assoc, ← pow_succ, smul_smul, ← zpow_add₀ (by norm_num : (4 : ℂ) ≠ 0)]
      push_cast; ring_nf

private lemma uK_conj_pbw (a : ℕ) (b : ℤ) (c : ℕ) :
    uK * (uF ^ a * kPow b * uE ^ c) * uKi =
      ((4 : ℂ) ^ ((c : ℤ) - (a : ℤ))) • (uF ^ a * kPow b * uE ^ c) := by
  have h1 := kPow_mul_uF_pow 1 a
  have h2 := kPow_mul_uE_pow 1 c
  rw [kPow_one, one_mul] at h1 h2
  have hkcomm : uK * kPow b = kPow b * uK := by
    rw [← kPow_one, ← kPow_add, add_comm, kPow_add, kPow_one]
  calc uK * (uF ^ a * kPow b * uE ^ c) * uKi
      = (uK * uF ^ a) * kPow b * uE ^ c * uKi := by simp only [mul_assoc]
    _ = ((4 : ℂ) ^ (-(a : ℤ))) • (uF ^ a * (uK * kPow b) * uE ^ c * uKi) := by
        rw [h1]; simp only [smul_mul_assoc, mul_assoc]
    _ = ((4 : ℂ) ^ (-(a : ℤ))) • ((uF ^ a * kPow b) * (uK * uE ^ c) * uKi) := by
        rw [hkcomm]; simp only [mul_assoc]
    _ = ((4 : ℂ) ^ ((c : ℤ) - (a : ℤ))) • (uF ^ a * kPow b * uE ^ c) := by
        rw [h2, mul_smul_comm, smul_mul_assoc, smul_smul,
          ← zpow_add₀ (by norm_num : (4 : ℂ) ≠ 0), neg_add_eq_sub]
        simp only [mul_assoc, uK_mul_uKi, mul_one]

private noncomputable def uqLift {B : Type} [Ring B] [Algebra ℂ B] (e f k ki : B)
    (hk1 : k * ki = 1) (hk2 : ki * k = 1) (hke : k * e * ki = (4 : ℂ) • e)
    (hkf : k * f * ki = (1 / 4 : ℂ) • f)
    (hef : e * f - f * e = (2 / 3 : ℂ) • (k - ki)) : Uq →ₐ[ℂ] B :=
  RingQuot.liftAlgHom ℂ
    ⟨FreeAlgebra.lift ℂ ![e, f, k, ki], by
      intro x y h
      cases h <;> simp [map_mul, map_sub, map_smul, hk1, hk2, hke, hkf, hef]⟩

private lemma uqLift_uE {B : Type} [Ring B] [Algebra ℂ B] (e f k ki : B)
    (hk1 : k * ki = 1) (hk2 : ki * k = 1) (hke : k * e * ki = (4 : ℂ) • e)
    (hkf : k * f * ki = (1 / 4 : ℂ) • f) (hef : e * f - f * e = (2 / 3 : ℂ) • (k - ki)) :
    uqLift e f k ki hk1 hk2 hke hkf hef uE = e := by
  simp [uqLift, uE]

private lemma uqLift_uF {B : Type} [Ring B] [Algebra ℂ B] (e f k ki : B)
    (hk1 : k * ki = 1) (hk2 : ki * k = 1) (hke : k * e * ki = (4 : ℂ) • e)
    (hkf : k * f * ki = (1 / 4 : ℂ) • f) (hef : e * f - f * e = (2 / 3 : ℂ) • (k - ki)) :
    uqLift e f k ki hk1 hk2 hke hkf hef uF = f := by
  simp [uqLift, uF]

private lemma uqLift_uK {B : Type} [Ring B] [Algebra ℂ B] (e f k ki : B)
    (hk1 : k * ki = 1) (hk2 : ki * k = 1) (hke : k * e * ki = (4 : ℂ) • e)
    (hkf : k * f * ki = (1 / 4 : ℂ) • f) (hef : e * f - f * e = (2 / 3 : ℂ) • (k - ki)) :
    uqLift e f k ki hk1 hk2 hke hkf hef uK = k := by
  simp [uqLift, uK]

private lemma uqLift_uKi {B : Type} [Ring B] [Algebra ℂ B] (e f k ki : B)
    (hk1 : k * ki = 1) (hk2 : ki * k = 1) (hke : k * e * ki = (4 : ℂ) • e)
    (hkf : k * f * ki = (1 / 4 : ℂ) • f) (hef : e * f - f * e = (2 / 3 : ℂ) • (k - ki)) :
    uqLift e f k ki hk1 hk2 hke hkf hef uKi = ki := by
  simp [uqLift, uKi]

private lemma uq_algHom_ext {B : Type} [Semiring B] [Algebra ℂ B] {φ ψ : Uq →ₐ[ℂ] B}
    (hE : φ uE = ψ uE) (hF : φ uF = ψ uF) (hK : φ uK = ψ uK) (hKi : φ uKi = ψ uKi) :
    φ = ψ := by
  apply RingQuot.ringQuot_ext'
  exact FreeAlgebra.hom_ext (funext fun i => by
    fin_cases i
    · exact hE
    · exact hF
    · exact hK
    · exact hKi)

private lemma uq_induction {P : Uq → Prop} (hC : ∀ c : ℂ, P (algebraMap ℂ Uq c))
    (hE : P uE) (hF : P uF) (hK : P uK) (hKi : P uKi)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hmul : ∀ x y, P x → P y → P (x * y)) :
    ∀ x, P x := fun x => by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ Sl2Rel x
  induction w using FreeAlgebra.induction with
  | grade0 c => simpa using hC c
  | grade1 i => fin_cases i <;> assumption
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb

private lemma map_kPow {B : Type} [Semiring B] [Algebra ℂ B] (φ : Uq →ₐ[ℂ] B)
    (u : Bˣ) (hK : φ uK = u) (hKi : φ uKi = ((u⁻¹ : Bˣ) : B)) (b : ℤ) :
    φ (kPow b) = ((u ^ b : Bˣ) : B) := by
  induction b using Int.induction_on with
  | zero => simp [kPow_zero]
  | succ m ih =>
      rw [kPow_add, kPow_one, map_mul, ih, hK, zpow_add_one, Units.val_mul]
  | pred m ih =>
      rw [sub_eq_add_neg, kPow_add, kPow_neg_one, map_mul, ih, hKi, zpow_add, zpow_neg_one,
        Units.val_mul]

private noncomputable def uqComulAlg : Uq →ₐ[ℂ] Uq ⊗[ℂ] Uq :=
  uqLift (uE ⊗ₜ[ℂ] 1 + uK ⊗ₜ[ℂ] uE) (uF ⊗ₜ[ℂ] uKi + 1 ⊗ₜ[ℂ] uF) (uK ⊗ₜ[ℂ] uK) (uKi ⊗ₜ[ℂ] uKi)
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, uK_mul_uKi, Algebra.TensorProduct.one_def])
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, uKi_mul_uK, Algebra.TensorProduct.one_def])
    (by
      have h1 : (uK ⊗ₜ[ℂ] uK) * (uE ⊗ₜ[ℂ] 1 + uK ⊗ₜ[ℂ] uE) * (uKi ⊗ₜ[ℂ] uKi) =
          (uK * uE * uKi) ⊗ₜ[ℂ] (uK * 1 * uKi) + (uK * uK * uKi) ⊗ₜ[ℂ] (uK * uE * uKi) := by
        simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul]
      rw [h1, mul_one, uK_mul_uKi, show uK * uK * uKi = uK by rw [mul_assoc, uK_mul_uKi, mul_one],
        uK_conj_uE]; simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_add])
    (by
      have h1 : (uK ⊗ₜ[ℂ] uK) * (uF ⊗ₜ[ℂ] uKi + 1 ⊗ₜ[ℂ] uF) * (uKi ⊗ₜ[ℂ] uKi) =
          (uK * uF * uKi) ⊗ₜ[ℂ] (uK * uKi * uKi) + (uK * 1 * uKi) ⊗ₜ[ℂ] (uK * uF * uKi) := by
        simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul]
      rw [h1, uK_mul_uKi, one_mul, mul_one, uK_mul_uKi, uK_conj_uF]; simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_add])
    (by
      have h1 : (uE ⊗ₜ[ℂ] (1 : Uq) + uK ⊗ₜ[ℂ] uE) * (uF ⊗ₜ[ℂ] uKi + 1 ⊗ₜ[ℂ] uF) =
          (uE * uF) ⊗ₜ uKi + uE ⊗ₜ uF + (uK * uF) ⊗ₜ (uE * uKi) + uK ⊗ₜ (uE * uF) := by
        simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        abel
      have h2 : (uF ⊗ₜ[ℂ] uKi + (1 : Uq) ⊗ₜ[ℂ] uF) * (uE ⊗ₜ[ℂ] 1 + uK ⊗ₜ[ℂ] uE) =
          (uF * uE) ⊗ₜ uKi + (uF * uK) ⊗ₜ (uKi * uE) + uE ⊗ₜ uF + uK ⊗ₜ (uF * uE) := by
        simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        abel
      have hcross : (uK * uF) ⊗ₜ[ℂ] (uE * uKi) = (uF * uK) ⊗ₜ[ℂ] (uKi * uE) := by
        rw [uK_mul_uF, uE_mul_uKi, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul]; norm_num
      have hsub : (uE ⊗ₜ[ℂ] (1 : Uq) + uK ⊗ₜ[ℂ] uE) * (uF ⊗ₜ[ℂ] uKi + 1 ⊗ₜ[ℂ] uF) -
          (uF ⊗ₜ[ℂ] uKi + 1 ⊗ₜ[ℂ] uF) * (uE ⊗ₜ[ℂ] 1 + uK ⊗ₜ[ℂ] uE) =
          (uE * uF - uF * uE) ⊗ₜ uKi + uK ⊗ₜ (uE * uF - uF * uE) := by
        rw [h1, h2, hcross, TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel
      rw [hsub, uE_mul_uF_sub, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
        ← smul_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      congr 1; abel)

private noncomputable def uqCounitAlg : Uq →ₐ[ℂ] ℂ :=
  uqLift 0 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma uq_neg_mul (a b : Uq) : (-a) * b = -(a * b) :=
  eq_neg_of_add_eq_zero_left (by rw [← add_mul, neg_add_cancel, zero_mul])
private lemma uq_mul_neg (a b : Uq) : a * (-b) = -(a * b) :=
  eq_neg_of_add_eq_zero_left (by rw [← mul_add, neg_add_cancel, mul_zero])
private lemma uq_neg_mul_neg (a b : Uq) : (-a) * (-b) = a * b := by
  rw [uq_neg_mul, uq_mul_neg, neg_neg]
private lemma uq_smul_neg (c : ℂ) (a : Uq) : c • (-a) = -(c • a) :=
  (Algebra.smul_def c (-a)).trans ((uq_mul_neg _ _).trans (congr_arg Neg.neg (Algebra.smul_def c a).symm))

private noncomputable def uqAntipodeAlg : Uq →ₐ[ℂ] Uqᵐᵒᵖ :=
  uqLift (MulOpposite.op (-(uKi * uE))) (MulOpposite.op (-(uF * uK)))
    (MulOpposite.op uKi) (MulOpposite.op uK)
    (by rw [← MulOpposite.op_mul, uK_mul_uKi, MulOpposite.op_one])
    (by rw [← MulOpposite.op_mul, uKi_mul_uK, MulOpposite.op_one])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul]
      congr 1
      rw [uq_neg_mul, uq_mul_neg, uq_smul_neg, neg_inj, ← mul_assoc]
      calc uK * (uKi * uE) * uKi = (uK * uKi) * uE * uKi := by simp only [mul_assoc]
        _ = uE * uKi := by rw [uK_mul_uKi, one_mul]
        _ = (4 : ℂ) • (uKi * uE) := uE_mul_uKi)
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul]
      congr 1
      rw [uq_neg_mul, uq_mul_neg, uq_smul_neg, neg_inj, ← mul_assoc]
      calc uK * (uF * uK) * uKi = uK * uF * (uK * uKi) := by simp only [mul_assoc]
        _ = uK * uF := by rw [uK_mul_uKi, mul_one]
        _ = (1 / 4 : ℂ) • (uF * uK) := uK_mul_uF)
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_sub,
        ← MulOpposite.op_smul]
      congr 1
      rw [uq_neg_mul_neg, uq_neg_mul_neg]
      have h1 : uF * uK * (uKi * uE) = uF * uE := by
        calc uF * uK * (uKi * uE) = uF * (uK * uKi) * uE := by simp [mul_assoc]
          _ = uF * uE := by rw [uK_mul_uKi, mul_one]
      have h2 : uKi * uE * (uF * uK) = uE * uF := by
        calc uKi * uE * (uF * uK)
            = uKi * (uF * uE + (2 / 3 : ℂ) • (uK - uKi)) * uK := by
              rw [show uKi * uE * (uF * uK) = uKi * (uE * uF) * uK by simp [mul_assoc], uE_mul_uF]
          _ = uKi * (uF * uE) * uK + (2 / 3 : ℂ) • (uK - uKi) := by
              simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, uKi_mul_uK]
          _ = uE * uF := by
              have : uKi * (uF * uE) * uK = uF * uE := by
                calc uKi * (uF * uE) * uK = (uKi * uF) * (uE * uK) := by simp [mul_assoc]
                  _ = uF * uE := by
                    rw [uKi_mul_uF, uE_mul_uK, smul_mul_assoc, mul_smul_comm, smul_smul]
                    norm_num; rw [show uF * uKi * (uK * uE) = uF * (uKi * uK) * uE by simp only [mul_assoc], uKi_mul_uK, mul_one]
              rw [this, ← uE_mul_uF]
      rw [h1, h2, ← neg_sub, uE_mul_uF_sub, ← uq_smul_neg, neg_sub])

private lemma uqComul_uE : uqComulAlg uE = uE ⊗ₜ[ℂ] 1 + uK ⊗ₜ[ℂ] uE := uqLift_uE _ _ _ _ _ _ _ _ _
private lemma uqComul_uF : uqComulAlg uF = uF ⊗ₜ[ℂ] uKi + 1 ⊗ₜ[ℂ] uF := uqLift_uF _ _ _ _ _ _ _ _ _
private lemma uqComul_uK : uqComulAlg uK = uK ⊗ₜ[ℂ] uK := uqLift_uK _ _ _ _ _ _ _ _ _
private lemma uqComul_uKi : uqComulAlg uKi = uKi ⊗ₜ[ℂ] uKi := uqLift_uKi _ _ _ _ _ _ _ _ _

private lemma uqCounit_uE : uqCounitAlg uE = 0 := uqLift_uE _ _ _ _ _ _ _ _ _
private lemma uqCounit_uF : uqCounitAlg uF = 0 := uqLift_uF _ _ _ _ _ _ _ _ _
private lemma uqCounit_uK : uqCounitAlg uK = 1 := uqLift_uK _ _ _ _ _ _ _ _ _
private lemma uqCounit_uKi : uqCounitAlg uKi = 1 := uqLift_uKi _ _ _ _ _ _ _ _ _

private lemma uq_algHom_eq_of_gen {B : Type} [Ring B] [Algebra ℂ B] (φ ψ : Uq →ₐ[ℂ] B)
    (hE : φ uE = ψ uE) (hF : φ uF = ψ uF) (hK : φ uK = ψ uK) (hKi : φ uKi = ψ uKi) :
    ∀ x, φ x = ψ x := fun x => DFunLike.congr_fun (uq_algHom_ext hE hF hK hKi) x

private noncomputable instance instBialgebraUq : Bialgebra ℂ Uq :=
  Bialgebra.ofAlgHom uqComulAlg uqCounitAlg
    (by
      let L : Uq →ₐ[ℂ] Uq ⊗[ℂ] (Uq ⊗[ℂ] Uq) :=
        (Algebra.TensorProduct.assoc ℂ ℂ ℂ Uq Uq Uq).toAlgHom.comp
          ((Algebra.TensorProduct.map uqComulAlg (AlgHom.id ℂ Uq)).comp uqComulAlg)
      let R : Uq →ₐ[ℂ] Uq ⊗[ℂ] (Uq ⊗[ℂ] Uq) :=
        (Algebra.TensorProduct.map (AlgHom.id ℂ Uq) uqComulAlg).comp uqComulAlg
      exact uq_algHom_ext (φ := L) (ψ := R)
        (by simp only [L, R, AlgHom.comp_apply, uqComul_uE, map_add,
              Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, uqComul_uK,
              TensorProduct.add_tmul, TensorProduct.tmul_add]; abel)
        (by simp only [L, R, AlgHom.comp_apply, uqComul_uF, map_add,
              Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, uqComul_uKi,
              TensorProduct.add_tmul, TensorProduct.tmul_add]; abel)
        (by simp only [L, R, AlgHom.comp_apply, uqComul_uK, Algebra.TensorProduct.map_tmul,
              AlgHom.id_apply]; rfl)
        (by simp only [L, R, AlgHom.comp_apply, uqComul_uKi, Algebra.TensorProduct.map_tmul,
              AlgHom.id_apply]; rfl))
    (by
      let L : Uq →ₐ[ℂ] Uq :=
        (Algebra.TensorProduct.lid ℂ Uq).toAlgHom.comp
          ((Algebra.TensorProduct.map uqCounitAlg (AlgHom.id ℂ Uq)).comp uqComulAlg)
      have hL := uq_algHom_ext (φ := L) (ψ := AlgHom.id ℂ Uq)
        (by simp [L, uqComul_uE, uqCounit_uE, uqCounit_uK])
        (by simp [L, uqComul_uF, uqCounit_uF])
        (by simp [L, uqComul_uK, uqCounit_uK])
        (by simp [L, uqComul_uKi, uqCounit_uKi])
      exact AlgHom.ext fun x => (Algebra.TensorProduct.lid ℂ Uq).injective (by
        simpa only [L, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
          AlgHom.id_apply] using DFunLike.congr_fun hL x))
    (by
      let L : Uq →ₐ[ℂ] Uq :=
        (Algebra.TensorProduct.rid ℂ ℂ Uq).toAlgHom.comp
          ((Algebra.TensorProduct.map (AlgHom.id ℂ Uq) uqCounitAlg).comp uqComulAlg)
      have hL := uq_algHom_ext (φ := L) (ψ := AlgHom.id ℂ Uq)
        (by simp [L, uqComul_uE, uqCounit_uE])
        (by simp [L, uqComul_uF, uqCounit_uF, uqCounit_uKi])
        (by simp [L, uqComul_uK, uqCounit_uK])
        (by simp [L, uqComul_uKi, uqCounit_uKi])
      exact AlgHom.ext fun x => (Algebra.TensorProduct.rid ℂ ℂ Uq).injective (by
        simpa only [L, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
          AlgHom.id_apply] using DFunLike.congr_fun hL x))

private lemma comul_uE : Coalgebra.comul (R := ℂ) uE = uE ⊗ₜ 1 + uK ⊗ₜ uE := uqComul_uE
private lemma comul_uF : Coalgebra.comul (R := ℂ) uF = uF ⊗ₜ uKi + 1 ⊗ₜ uF := uqComul_uF
private lemma comul_uK : Coalgebra.comul (R := ℂ) uK = uK ⊗ₜ uK := uqComul_uK
private lemma comul_uKi : Coalgebra.comul (R := ℂ) uKi = uKi ⊗ₜ uKi := uqComul_uKi

private lemma comul_kPow (b : ℤ) : Coalgebra.comul (R := ℂ) (kPow b) = kPow b ⊗ₜ kPow b := by
  let u2 : (Uq ⊗[ℂ] Uq)ˣ :=
    ⟨uK ⊗ₜ uK, uKi ⊗ₜ uKi,
      by rw [Algebra.TensorProduct.tmul_mul_tmul, uK_mul_uKi, Algebra.TensorProduct.one_def],
      by rw [Algebra.TensorProduct.tmul_mul_tmul, uKi_mul_uK, Algebra.TensorProduct.one_def]⟩
  have hpow : ∀ m : ℤ, ((u2 ^ m : (Uq ⊗[ℂ] Uq)ˣ) : Uq ⊗[ℂ] Uq) = kPow m ⊗ₜ kPow m := fun m => by
    induction m using Int.induction_on with
    | zero => simp [kPow_zero, Algebra.TensorProduct.one_def]
    | succ r ih =>
        rw [zpow_add_one, Units.val_mul, ih, kPow_add, kPow_one]
        exact Algebra.TensorProduct.tmul_mul_tmul (kPow r) uK (kPow r) uK
    | pred r ih =>
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih, kPow_add, kPow_neg_one]
        exact Algebra.TensorProduct.tmul_mul_tmul (kPow (-(r : ℤ))) uKi (kPow (-(r : ℤ))) uKi
  exact (map_kPow uqComulAlg u2 uqComul_uK uqComul_uKi b).trans (hpow b)

private noncomputable def uqAntipodeLin : Uq →ₗ[ℂ] Uq :=
  (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap.comp uqAntipodeAlg.toLinearMap

private lemma antipode_mul_antimorph (x y : Uq) :
    uqAntipodeLin (x * y) = uqAntipodeLin y * uqAntipodeLin x := by
  change MulOpposite.unop (uqAntipodeAlg (x * y)) = _
  rw [map_mul, MulOpposite.unop_mul]; rfl

private lemma antipode_one_eq : uqAntipodeLin 1 = 1 := by
  change MulOpposite.unop (uqAntipodeAlg 1) = 1; rw [map_one]; rfl
private lemma antipode_uE : uqAntipodeLin uE = -(uKi * uE) :=
  congr_arg MulOpposite.unop (uqLift_uE _ _ _ _ _ _ _ _ _)
private lemma antipode_uF : uqAntipodeLin uF = -(uF * uK) :=
  congr_arg MulOpposite.unop (uqLift_uF _ _ _ _ _ _ _ _ _)
private lemma antipode_uK : uqAntipodeLin uK = uKi :=
  congr_arg MulOpposite.unop (uqLift_uK _ _ _ _ _ _ _ _ _)
private lemma antipode_uKi : uqAntipodeLin uKi = uK :=
  congr_arg MulOpposite.unop (uqLift_uKi _ _ _ _ _ _ _ _ _)

private lemma antipode_rTensor_comul_eq :
    (LinearMap.mul' ℂ Uq).comp ((uqAntipodeLin.rTensor Uq).comp (Coalgebra.comul (R := ℂ))) =
      (Algebra.linearMap ℂ Uq).comp (Coalgebra.counit (R := ℂ)) := by
    have hstep : ∀ u v : Uq ⊗[ℂ] Uq,
        LinearMap.mul' ℂ Uq (uqAntipodeLin.rTensor Uq (u * v)) =
          TensorProduct.lift (LinearMap.mk₂ ℂ
            (fun b1 b2 => uqAntipodeLin b1 *
              LinearMap.mul' ℂ Uq (uqAntipodeLin.rTensor Uq u) * b2)
            (fun _ _ _ => by simp [map_add, add_mul])
            (fun _ _ _ => by simp)
            (fun _ _ _ => by simp [mul_add])
            (fun _ _ _ => by simp)) v := fun u v =>
      TensorProduct.induction_on v (by simp) (fun b1 b2 =>
        TensorProduct.induction_on u (by simp)
          (fun a1 a2 => by
            rw [Algebra.TensorProduct.tmul_mul_tmul]
            simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, TensorProduct.lift.tmul,
              LinearMap.mk₂_apply, antipode_mul_antimorph, mul_assoc])
          (fun _ _ h1 h2 => by
            rw [add_mul, map_add, map_add, h1, h2]
            simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_add, mul_add, add_mul]))
        (fun _ _ h1 h2 => by rw [mul_add, map_add, map_add, h1, h2, map_add])
    have halg : ∀ (c : ℂ) (v : Uq ⊗[ℂ] Uq),
        TensorProduct.lift (LinearMap.mk₂ ℂ
          (fun b1 b2 => uqAntipodeLin b1 * Algebra.linearMap ℂ Uq c * b2)
          (fun _ _ _ => by simp [map_add, add_mul])
          (fun _ _ _ => by simp)
          (fun _ _ _ => by simp [mul_add])
          (fun _ _ _ => by simp)) v =
          c • LinearMap.mul' ℂ Uq (uqAntipodeLin.rTensor Uq v) := fun c v =>
      TensorProduct.induction_on v (by simp)
        (fun b1 b2 => by
          change uqAntipodeLin b1 * algebraMap ℂ Uq c * b2 = c • (uqAntipodeLin b1 * b2)
          simp [Algebra.algebraMap_eq_smul_one])
        (fun _ _ h1 h2 => by rw [map_add, map_add, map_add, smul_add, h1, h2])
    refine LinearMap.ext (uq_induction (P := fun z =>
      LinearMap.mul' ℂ Uq (uqAntipodeLin.rTensor Uq (Coalgebra.comul z)) =
        Algebra.linearMap ℂ Uq (Coalgebra.counit z))
      (fun c => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, map_smul,
          Bialgebra.comul_one, Bialgebra.counit_one, Algebra.TensorProduct.one_def]
        simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, antipode_one_eq, mul_one,
          Algebra.linearMap_apply, map_smul, map_one])
      (by change _ = Algebra.linearMap ℂ Uq (uqCounitAlg uE)
          rw [comul_uE, uqCounit_uE, map_add, map_add, map_zero]
          change uqAntipodeLin uE * 1 + uqAntipodeLin uK * uE = 0
          rw [antipode_uE, antipode_uK, mul_one, neg_add_cancel])
      (by change _ = Algebra.linearMap ℂ Uq (uqCounitAlg uF)
          rw [comul_uF, uqCounit_uF, map_add, map_add, map_zero]
          change uqAntipodeLin uF * uKi + uqAntipodeLin 1 * uF = 0
          rw [antipode_uF, antipode_one_eq, one_mul, uq_neg_mul, mul_assoc, uK_mul_uKi, mul_one,
            neg_add_cancel])
      (by change LinearMap.mul' ℂ Uq (uqAntipodeLin.rTensor Uq (Coalgebra.comul uK)) =
            algebraMap ℂ Uq (uqCounitAlg uK)
          rw [comul_uK, uqCounit_uK, map_one]
          simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, antipode_uK, uKi_mul_uK])
      (by change LinearMap.mul' ℂ Uq (uqAntipodeLin.rTensor Uq (Coalgebra.comul uKi)) =
            algebraMap ℂ Uq (uqCounitAlg uKi)
          rw [comul_uKi, uqCounit_uKi, map_one]
          simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, antipode_uKi, uK_mul_uKi])
      (fun a b ha hb => by simp only [map_add, ha, hb])
      (fun a b ha hb => by
        rw [Bialgebra.comul_mul, hstep, ha, Bialgebra.counit_mul, halg, hb,
          ← smul_eq_mul, map_smul]))
private lemma antipode_lTensor_comul_eq :
    (LinearMap.mul' ℂ Uq).comp ((uqAntipodeLin.lTensor Uq).comp (Coalgebra.comul (R := ℂ))) =
      (Algebra.linearMap ℂ Uq).comp (Coalgebra.counit (R := ℂ)) := by
    have hstep : ∀ u v : Uq ⊗[ℂ] Uq,
        LinearMap.mul' ℂ Uq (uqAntipodeLin.lTensor Uq (u * v)) =
          TensorProduct.lift (LinearMap.mk₂ ℂ
            (fun a1 a2 => a1 * LinearMap.mul' ℂ Uq (uqAntipodeLin.lTensor Uq v) *
              uqAntipodeLin a2)
            (fun _ _ _ => by simp [add_mul])
            (fun _ _ _ => by simp)
            (fun _ _ _ => by simp [map_add, mul_add])
            (fun _ _ _ => by simp)) u := fun u v =>
      TensorProduct.induction_on u (by simp) (fun a1 a2 =>
        TensorProduct.induction_on v (by simp)
          (fun b1 b2 => by
            rw [Algebra.TensorProduct.tmul_mul_tmul]
            simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply, TensorProduct.lift.tmul,
              LinearMap.mk₂_apply, antipode_mul_antimorph, mul_assoc])
          (fun _ _ h1 h2 => by
            rw [mul_add, map_add, map_add, h1, h2]
            simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_add, mul_add, add_mul]))
        (fun _ _ h1 h2 => by rw [add_mul, map_add, map_add, h1, h2, map_add])
    have halg : ∀ (c : ℂ) (u : Uq ⊗[ℂ] Uq),
        TensorProduct.lift (LinearMap.mk₂ ℂ
          (fun a1 a2 => a1 * Algebra.linearMap ℂ Uq c * uqAntipodeLin a2)
          (fun _ _ _ => by simp [add_mul])
          (fun _ _ _ => by simp)
          (fun _ _ _ => by simp [map_add, mul_add])
          (fun _ _ _ => by simp)) u =
          c • LinearMap.mul' ℂ Uq (uqAntipodeLin.lTensor Uq u) := fun c u =>
      TensorProduct.induction_on u (by simp)
        (fun a1 a2 => by
          change a1 * algebraMap ℂ Uq c * uqAntipodeLin a2 = c • (a1 * uqAntipodeLin a2)
          simp [Algebra.algebraMap_eq_smul_one])
        (fun _ _ h1 h2 => by rw [map_add, map_add, map_add, smul_add, h1, h2])
    refine LinearMap.ext (uq_induction (P := fun z =>
      LinearMap.mul' ℂ Uq (uqAntipodeLin.lTensor Uq (Coalgebra.comul z)) =
        Algebra.linearMap ℂ Uq (Coalgebra.counit z))
      (fun c => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, map_smul,
          Bialgebra.comul_one, Bialgebra.counit_one, Algebra.TensorProduct.one_def]
        simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply, antipode_one_eq, mul_one,
          Algebra.linearMap_apply, map_smul, map_one])
      (by change _ = Algebra.linearMap ℂ Uq (uqCounitAlg uE)
          rw [comul_uE, uqCounit_uE, map_add, map_add, map_zero]
          change uE * uqAntipodeLin 1 + uK * uqAntipodeLin uE = 0
          rw [antipode_one_eq, antipode_uE, mul_one, uq_mul_neg, ← mul_assoc, uK_mul_uKi,
            one_mul, add_neg_cancel])
      (by change _ = Algebra.linearMap ℂ Uq (uqCounitAlg uF)
          rw [comul_uF, uqCounit_uF, map_add, map_add, map_zero]
          change uF * uqAntipodeLin uKi + 1 * uqAntipodeLin uF = 0
          rw [antipode_uKi, antipode_uF, one_mul, add_neg_cancel])
      (by change LinearMap.mul' ℂ Uq (uqAntipodeLin.lTensor Uq (Coalgebra.comul uK)) =
            algebraMap ℂ Uq (uqCounitAlg uK)
          rw [comul_uK, uqCounit_uK, map_one]
          simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply, antipode_uK, uK_mul_uKi])
      (by change LinearMap.mul' ℂ Uq (uqAntipodeLin.lTensor Uq (Coalgebra.comul uKi)) =
            algebraMap ℂ Uq (uqCounitAlg uKi)
          rw [comul_uKi, uqCounit_uKi, map_one]
          simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply, antipode_uKi, uKi_mul_uK])
      (fun a b ha hb => by simp only [map_add, ha, hb])
      (fun a b ha hb => by
        rw [Bialgebra.comul_mul, hstep, hb, Bialgebra.counit_mul, halg, ha,
          mul_comm (Coalgebra.counit a), ← smul_eq_mul, map_smul]))

private noncomputable def sl2Gen : DrinfeldJimboGenerators sl2Datum ℂ q2 Uq where
  E := fun _ => uE
  F := fun _ => uF
  K := fun μ => kPow (μ 0)

private lemma simpleRoot_zero_apply : (simpleRoot (0 : Fin 1)) 0 = 1 := by simp [simpleRoot]

private noncomputable instance instHopfAlgebraUq : HopfAlgebra ℂ Uq where
  antipode := uqAntipodeLin
  mul_antipode_rTensor_comul := antipode_rTensor_comul_eq
  mul_antipode_lTensor_comul := antipode_lTensor_comul_eq

private lemma sl2_isDJ : IsDrinfeldJimboQuantumGroup sl2Gen := by
  have hrel : SatisfiesDJRelations sl2Datum q2 sl2Gen.E sl2Gen.F sl2Gen.K := by
    refine ⟨kPow_zero, fun μ ν => kPow_add (μ 0) (ν 0), ?_, ?_, ?_, ?_, ?_⟩
    · intro i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      have h4 : (((qStep sl2Datum q2 0 ^ sl2Datum.A 0 0 : ℂˣ) : ℂ)) = 4 := by
        rw [qStep_sl2]; change (((q2 ^ (2 : ℤ) : ℂˣ) : ℂ)) = 4; simp [q2]; norm_num
      rw [h4]; simpa [sl2Gen, simpleRoot, kPow_one, kPow_neg_one] using uK_conj_uE
    · intro i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      have h4 : (((qStep sl2Datum q2 0 ^ (-sl2Datum.A 0 0) : ℂˣ) : ℂ)) = 1 / 4 := by
        rw [qStep_sl2]; change (((q2 ^ (-2 : ℤ) : ℂˣ) : ℂ)) = 1 / 4; simp [q2, zpow_neg]; norm_num
      rw [h4]; simpa [sl2Gen, simpleRoot, kPow_one, kPow_neg_one] using uK_conj_uF
    · intro i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp only [if_true, sl2Gen, simpleRoot, Pi.neg_apply, Pi.single_eq_same, kPow_one,
        kPow_neg_one, qStep_sl2, qDenom_q2]
      convert uE_mul_uF_sub using 2; norm_num
    · intro i j h; exact absurd (Subsingleton.elim i j) h
    · intro i j h; exact absurd (Subsingleton.elim i j) h
  refine ⟨hrel, ?_, fun μ => comul_kPow (μ 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B _ _ e f κ ⟨hκ0, hκadd, hκe, hκf, hef, _, _⟩
    let α0 : Fin 1 → ℤ := simpleRoot 0
    have hk1 : κ α0 * κ (-α0) = 1 := by rw [← hκadd, add_neg_cancel, hκ0]
    have hk2 : κ (-α0) * κ α0 = 1 := by rw [← hκadd, neg_add_cancel, hκ0]
    have hke : κ α0 * e 0 * κ (-α0) = (4 : ℂ) • e 0 := by
      have h4 : (((qStep sl2Datum q2 0 ^ sl2Datum.A 0 0 : ℂˣ) : ℂ)) = 4 := by
        rw [qStep_sl2]; change (((q2 ^ (2 : ℤ) : ℂˣ) : ℂ)) = 4; simp [q2]; norm_num
      simpa [α0, h4] using hκe 0 0
    have hkf : κ α0 * f 0 * κ (-α0) = (1 / 4 : ℂ) • f 0 := by
      have h4 : (((qStep sl2Datum q2 0 ^ (-sl2Datum.A 0 0) : ℂˣ) : ℂ)) = 1 / 4 := by
        rw [qStep_sl2]; change (((q2 ^ (-2 : ℤ) : ℂˣ) : ℂ)) = 1 / 4; simp [q2, zpow_neg]; norm_num
      have hf0 := hκf 0 0
      rwa [h4] at hf0
    have hef0 : e 0 * f 0 - f 0 * e 0 = (2 / 3 : ℂ) • (κ α0 - κ (-α0)) := by
      have h := hef 0 0
      simp only [if_true, qStep_sl2, qDenom_q2] at h
      convert h using 2; norm_num
    let uB : Bˣ := ⟨κ α0, κ (-α0), hk1, hk2⟩
    have hκ_eq : ∀ μ : Fin 1 → ℤ, κ μ = ((uB ^ (μ 0) : Bˣ) : B) := fun μ => by
      have hμ : μ = μ 0 • α0 := funext fun i => by
        rw [Subsingleton.elim i 0]; simp [α0, simpleRoot]
      rw [hμ]
      induction (μ 0) using Int.induction_on with
      | zero => simp [hκ0]
      | succ m ih =>
          have h2 : ((m : ℤ) • α0) 0 = (m : ℤ) := by simp [α0, simpleRoot]
          have h3 : (((m : ℤ) + 1) • α0) 0 = (m : ℤ) + 1 := by simp [α0, simpleRoot]
          rw [h3, add_smul, one_smul, hκadd, ih, h2, zpow_add_one, Units.val_mul]
      | pred m ih =>
          have h1 : (-(m : ℤ) - 1) • α0 = (-(m : ℤ)) • α0 + (-α0) := by
            ext i; rw [Subsingleton.elim i 0]; simp [α0, simpleRoot]; omega
          have h2 : ((-(m : ℤ)) • α0) 0 = -(m : ℤ) := by simp [α0, simpleRoot]
          have h3 : ((-(m : ℤ) - 1) • α0) 0 = -(m : ℤ) + -1 := by
            simp [α0, simpleRoot]; omega
          rw [h3, h1, hκadd, ih, h2, zpow_add, zpow_neg_one, Units.val_mul]; rfl
    let φ := uqLift (e 0) (f 0) (κ α0) (κ (-α0)) hk1 hk2 hke hkf hef0
    refine ⟨φ, ⟨fun i => by rw [Subsingleton.elim i 0]; exact uqLift_uE _ _ _ _ _ _ _ _ _,
      fun i => by rw [Subsingleton.elim i 0]; exact uqLift_uF _ _ _ _ _ _ _ _ _,
      fun μ => (map_kPow φ uB (uqLift_uK _ _ _ _ _ _ _ _ _)
        (uqLift_uKi _ _ _ _ _ _ _ _ _) (μ 0)).trans (hκ_eq μ).symm⟩, ?_⟩
    rintro ψ ⟨hψE, hψF, hψK⟩
    refine uq_algHom_ext ?_ ?_ ?_ ?_
    · exact (hψE 0).trans (uqLift_uE _ _ _ _ _ _ _ _ _).symm
    · exact (hψF 0).trans (uqLift_uF _ _ _ _ _ _ _ _ _).symm
    · exact (show ψ uK = κ α0 by simpa [sl2Gen, α0, simpleRoot, kPow_one] using hψK α0).trans
        (uqLift_uK _ _ _ _ _ _ _ _ _).symm
    · exact (show ψ uKi = κ (-α0) by simpa [sl2Gen, α0, simpleRoot, kPow_neg_one] using hψK (-α0)).trans
        (uqLift_uKi _ _ _ _ _ _ _ _ _).symm
  · intro i; rw [Subsingleton.elim i 0]; simpa [sl2Gen, simpleRoot, kPow_one] using comul_uE
  · intro i; rw [Subsingleton.elim i 0]; simpa [sl2Gen, simpleRoot, kPow_neg_one] using comul_uF
  · intro μ
    let u1 : ℂˣ := 1
    exact (map_kPow uqCounitAlg u1 uqCounit_uK uqCounit_uKi (μ 0)).trans (by simp [u1])
  · intro _; exact uqCounit_uE
  · intro _; exact uqCounit_uF
  · intro μ
    let um : Uqᵐᵒᵖˣ := ⟨MulOpposite.op uKi, MulOpposite.op uK,
      by rw [← MulOpposite.op_mul, uK_mul_uKi, MulOpposite.op_one],
      by rw [← MulOpposite.op_mul, uKi_mul_uK, MulOpposite.op_one]⟩
    have hm := congr_arg MulOpposite.unop (map_kPow uqAntipodeAlg um
      (uqLift_uK _ _ _ _ _ _ _ _ _) (uqLift_uKi _ _ _ _ _ _ _ _ _) (μ 0))
    have hunop : ∀ b : ℤ, MulOpposite.unop ((um ^ b : Uqᵐᵒᵖˣ) : Uqᵐᵒᵖ) = kPow (-b) := fun b => by
      induction b using Int.induction_on with
      | zero => simp [kPow_zero]
      | succ r ih =>
          rw [zpow_add_one, Units.val_mul, MulOpposite.unop_mul, ih]
          change uKi * kPow (-(r : ℤ)) = kPow (-((r : ℤ) + 1))
          rw [← kPow_neg_one, ← kPow_add]; congr 1; omega
      | pred r ih =>
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, MulOpposite.unop_mul, ih]
          have hneg : -( -(r : ℤ) + -1) = (r : ℤ) + 1 := by omega
          have hnn : - -(r : ℤ) = (r : ℤ) := neg_neg _
          rw [hnn, hneg]; change uK * kPow (r : ℤ) = kPow ((r : ℤ) + 1)
          rw [← kPow_one, ← kPow_add, add_comm]
    exact hm.trans (hunop (μ 0))
  · intro i; rw [Subsingleton.elim i 0]
    change uqAntipodeLin uE = -(kPow ((-simpleRoot (0 : Fin 1)) 0) * uE)
    simp only [simpleRoot, Pi.neg_apply, Pi.single_eq_same, kPow_neg_one]; exact antipode_uE
  · intro i; rw [Subsingleton.elim i 0]
    change uqAntipodeLin uF = -(uF * kPow ((simpleRoot (0 : Fin 1)) 0))
    simp only [simpleRoot, Pi.single_eq_same, kPow_one]; exact antipode_uF

/-! ### 3. Left adjoint action formulas and PBW basis of `U_2(sl_2)` -/

private noncomputable def ad (u x : Uq) : Uq := leftAdjointMap ℂ Uq x u

private lemma ad_one (x : Uq) : ad 1 x = x := by
  change mulAntipodeMap ℂ Uq x (Coalgebra.comul (1 : Uq)) = x
  rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  change (1 : Uq) * (x * uqAntipodeLin 1) = x
  rw [antipode_one_eq, mul_one, one_mul]

private lemma ad_add_left (u v x : Uq) : ad (u + v) x = ad u x + ad v x :=
  (leftAdjointMap ℂ Uq x).map_add u v

private lemma ad_smul_left (c : ℂ) (u x : Uq) : ad (c • u) x = c • ad u x :=
  (leftAdjointMap ℂ Uq x).map_smul c u

private lemma ad_add (u x y : Uq) : ad u (x + y) = ad u x + ad u y := by
  unfold ad leftAdjointMap
  simp only [LinearMap.comp_apply]
  induction Coalgebra.comul (R := ℂ) u using TensorProduct.induction_on with
  | zero => simp
  | add w1 w2 h1 h2 => simp [map_add, h1, h2]; abel
  | tmul a b => simp [mulAntipodeMap, mul_add, add_mul]

private lemma ad_zero (u : Uq) : ad u 0 = 0 := by
  simpa using (ad_add u 0 0).symm

private lemma ad_smul (u : Uq) (c : ℂ) (x : Uq) : ad u (c • x) = c • ad u x := by
  unfold ad leftAdjointMap
  simp only [LinearMap.comp_apply]
  induction Coalgebra.comul (R := ℂ) u using TensorProduct.induction_on with
  | zero => simp
  | add w1 w2 h1 h2 => simp [map_add, h1, h2, smul_add]
  | tmul a b => simp [mulAntipodeMap]

private noncomputable def adEnd (u : Uq) : Uq →ₗ[ℂ] Uq where
  toFun := ad u
  map_add' := ad_add u
  map_smul' := ad_smul u

private lemma ad_sub (u x y : Uq) : ad u (x - y) = ad u x - ad u y := (adEnd u).map_sub x y
private lemma ad_sum {ι : Type} (u : Uq) (s : Finset ι) (f : ι → Uq) :
    ad u (∑ i ∈ s, f i) = ∑ i ∈ s, ad u (f i) := map_sum (adEnd u) f s
private lemma ad_iter_zero (u : Uq) (r : ℕ) : (ad u)^[r] 0 = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, ad_zero]
private lemma ad_iter_smul (u : Uq) (r : ℕ) (c : ℂ) (x : Uq) :
    (ad u)^[r] (c • x) = c • (ad u)^[r] x := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ad_smul]
private lemma ad_iter_add (u : Uq) (r : ℕ) (x y : Uq) :
    (ad u)^[r] (x + y) = (ad u)^[r] x + (ad u)^[r] y := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_succ_apply', ih, ad_add]
private lemma ad_iter_sub (u : Uq) (r : ℕ) (x y : Uq) :
    (ad u)^[r] (x - y) = (ad u)^[r] x - (ad u)^[r] y := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_succ_apply', ih, ad_sub]
private lemma ad_iter_sum {ι : Type} (u : Uq) (r : ℕ) (s : Finset ι) (f : ι → Uq) :
    (ad u)^[r] (∑ i ∈ s, f i) = ∑ i ∈ s, (ad u)^[r] (f i) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', ih, ad_sum]
      exact Finset.sum_congr rfl fun _ _ => (Function.iterate_succ_apply' (ad u) r _).symm

private lemma ad_mul (u v x : Uq) : ad (u * v) x = ad u (ad v x) := by
  change mulAntipodeMap ℂ Uq x (Coalgebra.comul (u * v)) = _
  rw [Bialgebra.comul_mul]
  change mulAntipodeMap ℂ Uq x (Coalgebra.comul u * Coalgebra.comul v) =
    mulAntipodeMap ℂ Uq (mulAntipodeMap ℂ Uq x (Coalgebra.comul v)) (Coalgebra.comul u)
  induction Coalgebra.comul (R := ℂ) u using TensorProduct.induction_on with
  | zero => simp
  | add w1 w2 h1 h2 => simp [add_mul, map_add, h1, h2]
  | tmul a1 a2 =>
      induction Coalgebra.comul (R := ℂ) v using TensorProduct.induction_on with
      | zero =>
          rw [mul_zero, map_zero]
          change 0 = a1 * (0 * uqAntipodeLin a2); simp
      | add z1 z2 h1 h2 =>
          rw [mul_add, map_add, h1, h2, map_add]
          change a1 * (mulAntipodeMap ℂ Uq x z1 * uqAntipodeLin a2) +
            a1 * (mulAntipodeMap ℂ Uq x z2 * uqAntipodeLin a2) =
            a1 * ((mulAntipodeMap ℂ Uq x z1 + mulAntipodeMap ℂ Uq x z2) * uqAntipodeLin a2)
          simp [add_mul, mul_add]
      | tmul b1 b2 =>
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          change (a1 * b1) * (x * uqAntipodeLin (a2 * b2)) =
            a1 * (b1 * (x * uqAntipodeLin b2) * uqAntipodeLin a2)
          rw [antipode_mul_antimorph]; simp only [mul_assoc]

private lemma ad_uK (x : Uq) : ad uK x = uK * x * uKi := by
  change mulAntipodeMap ℂ Uq x (Coalgebra.comul uK) = _; rw [comul_uK]
  change uK * (x * uqAntipodeLin uK) = _; rw [antipode_uK, mul_assoc]

private lemma ad_uKi (x : Uq) : ad uKi x = uKi * x * uK := by
  change mulAntipodeMap ℂ Uq x (Coalgebra.comul uKi) = _; rw [comul_uKi]
  change uKi * (x * uqAntipodeLin uKi) = _; rw [antipode_uKi, mul_assoc]

private lemma ad_uE (x : Uq) : ad uE x = uE * x - uK * x * uKi * uE := by
  change mulAntipodeMap ℂ Uq x (Coalgebra.comul uE) = _; rw [comul_uE, map_add]
  change uE * (x * uqAntipodeLin 1) + uK * (x * uqAntipodeLin uE) = _
  rw [antipode_one_eq, antipode_uE, mul_one, uq_mul_neg, uq_mul_neg, ← sub_eq_add_neg]
  simp only [mul_assoc]

private lemma ad_uF (x : Uq) : ad uF x = (uF * x - x * uF) * uK := by
  change mulAntipodeMap ℂ Uq x (Coalgebra.comul uF) = _; rw [comul_uF, map_add]
  change uF * (x * uqAntipodeLin uKi) + 1 * (x * uqAntipodeLin uF) = _
  rw [antipode_uKi, antipode_uF, one_mul, uq_mul_neg, ← sub_eq_add_neg, sub_mul]
  simp only [mul_assoc]

private lemma self_mem_cyclic (x : Uq) : x ∈ cyclicAdModule ℂ Uq x := ⟨1, ad_one x⟩

private lemma ad_mem_cyclic {x y : Uq} (u : Uq) (hy : y ∈ cyclicAdModule ℂ Uq x) :
    ad u y ∈ cyclicAdModule ℂ Uq x := by
  rcases hy with ⟨v, rfl⟩; exact ⟨u * v, ad_mul u v x⟩

private lemma cyclic_le_of_closed {x : Uq} {W : Submodule ℂ Uq} (hx : x ∈ W)
    (hE : ∀ w ∈ W, ad uE w ∈ W) (hF : ∀ w ∈ W, ad uF w ∈ W)
    (hK : ∀ w ∈ W, ad uK w ∈ W) (hKi : ∀ w ∈ W, ad uKi w ∈ W) :
    cyclicAdModule ℂ Uq x ≤ W := by
  rintro _ ⟨u, rfl⟩
  refine uq_induction (P := fun z => ∀ w ∈ W, ad z w ∈ W)
    (fun c w hw => by rw [Algebra.algebraMap_eq_smul_one, ad_smul_left, ad_one]; exact W.smul_mem c hw)
    hE hF hK hKi
    (fun a b ha hb w hw => by rw [ad_add_left]; exact W.add_mem (ha w hw) (hb w hw))
    (fun a b ha hb w hw => by rw [ad_mul]; exact ha _ (hb w hw)) u x hx

private lemma ad_uE_mul (x y : Uq) : ad uE (x * y) = ad uE x * y + ad uK x * ad uE y := by
  simp only [ad_uE, ad_uK, sub_mul, mul_sub]
  have : uK * x * uKi * (uE * y) = uK * x * uKi * uE * y := by simp [mul_assoc]
  have h2 : uK * x * uKi * (uK * y * uKi * uE) = uK * (x * y) * uKi * uE := by
    simp [mul_assoc, ← mul_assoc uKi uK, uKi_mul_uK]
  rw [this, h2]; simp only [mul_assoc]; abel

private lemma ad_uF_mul (x y : Uq) : ad uF (x * y) = ad uF x * ad uKi y + x * ad uF y := by
  simp only [ad_uF, ad_uKi, sub_mul, mul_sub]
  have h1 : uF * x * uK * (uKi * y * uK) = uF * (x * y) * uK := by
    calc uF * x * uK * (uKi * y * uK) = uF * x * (uK * uKi) * y * uK := by simp [mul_assoc]
      _ = uF * (x * y) * uK := by simp [uK_mul_uKi, mul_assoc]
  have h2 : x * uF * uK * (uKi * y * uK) = x * (uF * y * uK) := by
    calc x * uF * uK * (uKi * y * uK) = x * uF * (uK * uKi) * y * uK := by simp [mul_assoc]
      _ = x * (uF * y * uK) := by simp [uK_mul_uKi, mul_assoc]
  rw [h1, h2, show x * (y * uF * uK) = x * y * uF * uK by simp [mul_assoc]]; abel

private lemma ad_uK_mul (x y : Uq) : ad uK (x * y) = ad uK x * ad uK y := by
  simp only [ad_uK]
  calc uK * (x * y) * uKi = uK * x * (uKi * uK) * y * uKi := by simp [uKi_mul_uK, mul_assoc]
    _ = (uK * x * uKi) * (uK * y * uKi) := by simp [mul_assoc]

private lemma ad_uKi_mul (x y : Uq) : ad uKi (x * y) = ad uKi x * ad uKi y := by
  simp only [ad_uKi]
  calc uKi * (x * y) * uK = uKi * x * (uK * uKi) * y * uK := by simp [uK_mul_uKi, mul_assoc]
    _ = (uKi * x * uK) * (uKi * y * uK) := by simp [mul_assoc]

private noncomputable def pbwMon (t : ℕ × ℤ × ℕ) : Uq :=
  uF ^ t.1 * kPow t.2.1 * uE ^ t.2.2

private lemma pbw_span : Submodule.span ℂ (Set.range pbwMon) = ⊤ := by
  let S := Submodule.span ℂ (Set.range pbwMon)
  have hmem : ∀ a b c, uF ^ a * kPow b * uE ^ c ∈ S := fun a b c =>
    Submodule.subset_span ⟨(a, b, c), rfl⟩
  have hF : ∀ x ∈ S, uF * x ∈ S := fun x hx =>
    Submodule.span_induction (fun _ ⟨⟨a, b, c⟩, h⟩ => h ▸ by
      simpa [pbwMon, pow_succ', mul_assoc] using hmem (a + 1) b c)
      (by simp) (fun _ _ _ _ h1 h2 => by rw [mul_add]; exact S.add_mem h1 h2)
      (fun r _ _ h1 => by rw [mul_smul_comm]; exact S.smul_mem r h1) hx
  have hK : ∀ (d : ℤ), ∀ x ∈ S, kPow d * x ∈ S := fun d x hx =>
    Submodule.span_induction (fun _ ⟨⟨a, b, c⟩, h⟩ => h ▸ by
      change kPow d * (uF ^ a * kPow b * uE ^ c) ∈ S
      rw [← mul_assoc, ← mul_assoc, kPow_mul_uF_pow, smul_mul_assoc, smul_mul_assoc,
        mul_assoc (uF ^ a), ← kPow_add]
      exact S.smul_mem _ (hmem a (d + b) c))
      (by simp) (fun _ _ _ _ h1 h2 => by rw [mul_add]; exact S.add_mem h1 h2)
      (fun r _ _ h1 => by rw [mul_smul_comm]; exact S.smul_mem r h1) hx
  have hEm : ∀ a b c, uE * (uF ^ a * kPow b * uE ^ c) ∈ S := fun a => by
    induction a with
    | zero =>
        intro b c
        rw [pow_zero, one_mul, ← mul_assoc, uE_mul_kPow, smul_mul_assoc, mul_assoc, ← pow_succ']
        simpa using S.smul_mem ((4 : ℂ) ^ (-b)) (hmem 0 b (c + 1))
    | succ a ih =>
        intro b c
        rw [pow_succ', show uE * (uF * uF ^ a * kPow b * uE ^ c) = (uE * uF) * (uF ^ a * kPow b * uE ^ c) by simp only [mul_assoc], uE_mul_uF]
        simp only [add_mul, smul_mul_assoc, sub_mul, mul_assoc]
        refine S.add_mem (hF _ (by simpa [mul_assoc] using ih b c))
          (S.smul_mem _ (S.sub_mem ?_ ?_))
        · rw [← kPow_one]; exact hK 1 _ (by simpa [mul_assoc] using hmem a b c)
        · rw [← kPow_neg_one]; exact hK (-1) _ (by simpa [mul_assoc] using hmem a b c)
  have hE : ∀ x ∈ S, uE * x ∈ S := fun x hx =>
    Submodule.span_induction (fun _ ⟨⟨a, b, c⟩, h⟩ => h ▸ hEm a b c)
      (by simp) (fun _ _ _ _ h1 h2 => by rw [mul_add]; exact S.add_mem h1 h2)
      (fun r _ _ h1 => by rw [mul_smul_comm]; exact S.smul_mem r h1) hx
  rw [eq_top_iff]
  rintro x -
  have hall : ∀ y : Uq, ∀ s ∈ S, y * s ∈ S :=
    uq_induction (fun r s hs => by rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; exact S.smul_mem r hs)
      hE hF (by simpa [kPow_one] using hK 1) (by simpa [kPow_neg_one] using hK (-1))
      (fun _ _ h1 h2 s hs => by rw [add_mul]; exact S.add_mem (h1 s hs) (h2 s hs))
      (fun _ _ h1 h2 s hs => by rw [mul_assoc]; exact h1 _ (h2 s hs))
  simpa using hall x 1 (by simpa [kPow_zero] using hmem 0 0 0)

private noncomputable def qNum (m : ℤ) : ℂ :=
  ((2 : ℂ) ^ m - (2 : ℂ) ^ (-m)) / (3 / 2 : ℂ)

private lemma qNum_ne_zero {m : ℤ} (hm : m ≠ 0) : qNum m ≠ 0 := by
  simp only [qNum, div_ne_zero_iff, sub_ne_zero]
  refine ⟨fun h => ?_, by norm_num⟩
  have h1 : (2 : ℂ) ^ (2 * m) = 1 := by
    calc (2 : ℂ) ^ (2 * m) = (2 : ℂ) ^ m * (2 : ℂ) ^ m := by
          rw [two_mul, zpow_add₀ (by norm_num)]
      _ = (2 : ℂ) ^ (-m) * (2 : ℂ) ^ m := by rw [h]
      _ = 1 := by rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
  have hr : (2 : ℝ) ^ (2 * m) = 1 := Complex.ofReal_injective (by simpa using h1)
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · have : (2 : ℝ) ^ (2 * m) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
    linarith
  · have : (1 : ℝ) < (2 : ℝ) ^ (2 * m) := one_lt_zpow₀ (by norm_num) (by omega)
    linarith

private abbrev VermaMod : Type := (ℕ × ℤ) →₀ ℂ

private noncomputable def vermaE : Module.End ℂ VermaMod :=
  Finsupp.linearCombination ℂ fun p =>
    match p.1 with
    | 0 => 0
    | j + 1 => (qNum ((j : ℤ) + 1) * qNum (p.2 - (j : ℤ))) • Finsupp.single (j, p.2) 1

private noncomputable def vermaF : Module.End ℂ VermaMod :=
  Finsupp.linearCombination ℂ fun p => Finsupp.single (p.1 + 1, p.2) 1

private noncomputable def vermaK : Module.End ℂ VermaMod :=
  Finsupp.linearCombination ℂ fun p =>
    ((2 : ℂ) ^ (p.2 - 2 * (p.1 : ℤ))) • Finsupp.single p 1

private noncomputable def vermaKi : Module.End ℂ VermaMod :=
  Finsupp.linearCombination ℂ fun p =>
    ((2 : ℂ) ^ (-(p.2 - 2 * (p.1 : ℤ)))) • Finsupp.single p 1

private noncomputable def vermaRep : Uq →ₐ[ℂ] Module.End ℂ VermaMod :=
  uqLift vermaE vermaF vermaK vermaKi
    (Finsupp.lhom_ext' fun p => LinearMap.ext_ring <| by
      simp [vermaK, vermaKi, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)])
    (Finsupp.lhom_ext' fun p => LinearMap.ext_ring <| by
      simp [vermaK, vermaKi, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)])
    (Finsupp.lhom_ext fun jn c => by
      rcases jn with ⟨j, n⟩
      have hsc : Finsupp.single (j, n) c = c • Finsupp.single (j, n) (1 : ℂ) := by simp
      rw [hsc, LinearMap.map_smul, LinearMap.map_smul]; congr 1
      cases j with
      | zero => simp [vermaK, vermaKi, vermaE]
      | succ j =>
          simp only [Module.End.mul_apply, LinearMap.smul_apply, vermaK, vermaKi, vermaE,
            Finsupp.linearCombination_single, map_smul, smul_smul]
          congr 1
          have h2 : (2 : ℂ) ≠ 0 := by norm_num
          push_cast
          simp only [one_mul]
          calc (2 : ℂ) ^ (-(n - 2 * ((j : ℤ) + 1))) *
                (qNum ((j : ℤ) + 1) * qNum (n - (j : ℤ)) * (2 : ℂ) ^ (n - 2 * (j : ℤ)))
              = ((2 : ℂ) ^ (n - 2 * (j : ℤ)) * (2 : ℂ) ^ (-(n - 2 * ((j : ℤ) + 1)))) *
                (qNum ((j : ℤ) + 1) * qNum (n - (j : ℤ))) := by ring
            _ = 4 * (qNum ((j : ℤ) + 1) * qNum (n - (j : ℤ))) := by
                rw [← zpow_add₀ h2, show n - 2 * (j : ℤ) + -(n - 2 * ((j : ℤ) + 1)) = 2 by ring]
                norm_num)
    (Finsupp.lhom_ext fun jn c => by
      rcases jn with ⟨j, n⟩
      have hsc : Finsupp.single (j, n) c = c • Finsupp.single (j, n) (1 : ℂ) := by simp
      rw [hsc, LinearMap.map_smul, LinearMap.map_smul]; congr 1
      simp only [Module.End.mul_apply, LinearMap.smul_apply, vermaK, vermaKi, vermaF,
        Finsupp.linearCombination_single, one_smul, map_smul, smul_smul]
      congr 1
      push_cast
      simp only [one_mul]
      rw [mul_comm, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0),
        show n - 2 * ((j : ℤ) + 1) + -(n - 2 * (j : ℤ)) = -2 by ring]
      norm_num)
    (Finsupp.lhom_ext fun jn c => by
      rcases jn with ⟨j, n⟩
      have hsc : Finsupp.single (j, n) c = c • Finsupp.single (j, n) (1 : ℂ) := by simp
      rw [hsc, LinearMap.map_smul, LinearMap.map_smul]; congr 1
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      have hzp : ∀ x y : ℤ, (2 : ℂ) ^ x * (2 : ℂ) ^ y = (2 : ℂ) ^ (x + y) :=
        fun x y => (zpow_add₀ h2 x y).symm
      cases j with
      | zero =>
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
            vermaE, vermaF, vermaK, vermaKi, Finsupp.linearCombination_single, one_smul,
            CharP.cast_eq_zero, mul_zero, sub_zero, map_zero, ← sub_smul, smul_smul]
          congr 1; simp [qNum]; ring
      | succ j =>
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
            vermaE, vermaF, vermaK, vermaKi, Finsupp.linearCombination_single, one_smul, map_smul,
            ← sub_smul, smul_smul]
          congr 1
          push_cast
          simp only [qNum]
          have hcalc : ((2 : ℂ) ^ ((j : ℤ) + 2) - (2 : ℂ) ^ (-((j : ℤ) + 2))) *
                ((2 : ℂ) ^ (n - ((j : ℤ) + 1)) - (2 : ℂ) ^ (-(n - ((j : ℤ) + 1)))) -
              ((2 : ℂ) ^ ((j : ℤ) + 1) - (2 : ℂ) ^ (-((j : ℤ) + 1))) *
                ((2 : ℂ) ^ (n - (j : ℤ)) - (2 : ℂ) ^ (-(n - (j : ℤ)))) =
              (3 / 2 : ℂ) * ((2 : ℂ) ^ (n - 2 * ((j : ℤ) + 1)) -
                (2 : ℂ) ^ (-(n - 2 * ((j : ℤ) + 1)))) := by
            simp only [mul_sub, sub_mul, hzp]
            have e1 : (j : ℤ) + 2 + (n - ((j : ℤ) + 1)) = n + 1 := by ring
            have e2 : (j : ℤ) + 1 + (n - (j : ℤ)) = n + 1 := by ring
            have e3 : -((j : ℤ) + 2) + -(n - ((j : ℤ) + 1)) = -(n + 1) := by ring
            have e4 : -((j : ℤ) + 1) + -(n - (j : ℤ)) = -(n + 1) := by ring
            have e5 : (j : ℤ) + 2 + -(n - ((j : ℤ) + 1)) = -(n - 2 * ((j : ℤ) + 1)) + 1 := by ring
            have e6 : -((j : ℤ) + 1) + (n - (j : ℤ)) = (n - 2 * ((j : ℤ) + 1)) + 1 := by ring
            have e7 : -((j : ℤ) + 2) + (n - ((j : ℤ) + 1)) = (n - 2 * ((j : ℤ) + 1)) + -1 := by ring
            have e8 : (j : ℤ) + 1 + -(n - (j : ℤ)) = -(n - 2 * ((j : ℤ) + 1)) + -1 := by ring
            rw [e1, e2, e3, e4, e5, e6, e7, e8]
            simp only [zpow_add₀ h2, zpow_one, zpow_neg_one]; ring
          have : ((2 : ℂ) ^ ((j : ℤ) + 1 + 1) - (2 : ℂ) ^ (-((j : ℤ) + 1 + 1))) / (3 / 2) *
                (((2 : ℂ) ^ (n - ((j : ℤ) + 1)) - (2 : ℂ) ^ (-(n - ((j : ℤ) + 1)))) / (3 / 2)) -
              ((2 : ℂ) ^ ((j : ℤ) + 1) - (2 : ℂ) ^ (-((j : ℤ) + 1))) / (3 / 2) *
                (((2 : ℂ) ^ (n - (j : ℤ)) - (2 : ℂ) ^ (-(n - (j : ℤ)))) / (3 / 2)) =
              (((2 : ℂ) ^ ((j : ℤ) + 2) - (2 : ℂ) ^ (-((j : ℤ) + 2))) *
                ((2 : ℂ) ^ (n - ((j : ℤ) + 1)) - (2 : ℂ) ^ (-(n - ((j : ℤ) + 1)))) -
              ((2 : ℂ) ^ ((j : ℤ) + 1) - (2 : ℂ) ^ (-((j : ℤ) + 1))) *
                ((2 : ℂ) ^ (n - (j : ℤ)) - (2 : ℂ) ^ (-(n - (j : ℤ))))) / ((3 / 2) * (3 / 2)) := by
            rw [show (j : ℤ) + 1 + 1 = (j : ℤ) + 2 by ring]; ring
          clear this
          simp only [one_mul, show (j : ℤ) + 1 + 1 = (j : ℤ) + 2 by ring]
          rw [div_mul_div_comm, div_mul_div_comm ((2 : ℂ) ^ ((j : ℤ) + 1) - _), ← sub_div, hcalc]
          ring)

private lemma vermaE_pow_apply (c j : ℕ) (n : ℤ) :
    (vermaE ^ c) (Finsupp.single (j, n) 1) =
      if c ≤ j then
        (∏ i ∈ Finset.range c, qNum ((j - i : ℕ) : ℤ) * qNum (n - ((j - 1 - i : ℕ) : ℤ))) •
          Finsupp.single (j - c, n) 1
      else 0 := by
  induction c with
  | zero => simp
  | succ c ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      split_ifs with h1 h2
      · obtain ⟨k, hk⟩ : ∃ k, j - c = k + 1 := ⟨j - c - 1, by omega⟩
        rw [map_smul, hk, show vermaE (Finsupp.single (k + 1, n) 1) =
          (qNum ((k : ℤ) + 1) * qNum (n - (k : ℤ))) • Finsupp.single (k, n) 1 by simp [vermaE],
          smul_smul, Finset.prod_range_succ, show j - (c + 1) = k by omega,
          show ((j - c : ℕ) : ℤ) = (k : ℤ) + 1 by exact_mod_cast hk,
          show j - 1 - c = k by omega, mul_comm]
      · have h0 : j - c = 0 := by omega
        rw [map_smul, h0]; simp [vermaE]
      · omega
      · simp

private lemma vermaF_pow_apply (a j : ℕ) (n : ℤ) :
    (vermaF ^ a) (Finsupp.single (j, n) 1) = Finsupp.single (j + a, n) 1 := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', Module.End.mul_apply, ih]; simp [vermaF, add_assoc]

private lemma vermaRep_kPow_zero (b n : ℤ) :
    vermaRep (kPow b) (Finsupp.single (0, n) 1) = ((2 : ℂ) ^ (b * n)) • Finsupp.single (0, n) 1 := by
  induction b using Int.induction_on with
  | zero => simp [kPow_zero]
  | succ m ih =>
      rw [kPow_add, kPow_one, map_mul, Module.End.mul_apply,
        show vermaRep uK = vermaK from uqLift_uK _ _ _ _ _ _ _ _ _]
      simp only [vermaK, Finsupp.linearCombination_single, CharP.cast_eq_zero, mul_zero,
        sub_zero, map_smul, ih, smul_smul]
      rw [one_mul, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]; congr 2; ring
  | pred m ih =>
      rw [sub_eq_add_neg, kPow_add, kPow_neg_one, map_mul, Module.End.mul_apply,
        show vermaRep uKi = vermaKi from uqLift_uKi _ _ _ _ _ _ _ _ _]
      simp only [vermaKi, Finsupp.linearCombination_single, CharP.cast_eq_zero, mul_zero,
        sub_zero, map_smul, ih, smul_smul]
      rw [one_mul, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]; congr 2; ring

private lemma exp_poly_zero {S : Finset ℤ} {f : ℤ → ℂ} (N : ℤ)
    (h : ∀ n : ℤ, N ≤ n → ∑ b ∈ S, f b * (2 : ℂ) ^ (b * n) = 0) :
    ∀ b ∈ S, f b = 0 := by
  classical
  by_contra hne
  push Not at hne
  let T := S.filter fun b => f b ≠ 0
  have hTne : T.Nonempty := by rcases hne with ⟨b, hb, hfb⟩; exact ⟨b, Finset.mem_filter.mpr ⟨hb, hfb⟩⟩
  let b0 := T.max' hTne
  have hb0 : b0 ∈ T := Finset.max'_mem T hTne
  have hfb0 : f b0 ≠ 0 := (Finset.mem_filter.mp hb0).2
  have hsum : ∀ n : ℤ, N ≤ n → f b0 = -∑ b ∈ T.erase b0, f b * (2 : ℂ) ^ ((b - b0) * n) := by
    intro n hn
    have h1 : ∑ b ∈ T, f b * (2 : ℂ) ^ (b * n) = 0 := by
      rw [← h n hn]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun b hb hbt => by
        have : f b = 0 := by by_contra hne; exact hbt (Finset.mem_filter.mpr ⟨hb, hne⟩)
        rw [this, zero_mul]
    rw [← Finset.add_sum_erase _ _ hb0] at h1
    have hmul : (f b0 * (2 : ℂ) ^ (b0 * n) + ∑ b ∈ T.erase b0, f b * (2 : ℂ) ^ (b * n)) *
        (2 : ℂ) ^ (-(b0 * n)) = 0 := by rw [h1, zero_mul]
    rw [add_mul, mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one,
      Finset.sum_mul] at hmul
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← hmul]; congr 1; refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]; congr 2; ring
  let B : ℝ := ∑ b ∈ T.erase b0, ‖f b‖
  obtain ⟨m : ℕ, hm⟩ := exists_nat_gt (B / ‖f b0‖)
  let n : ℤ := max N ((m : ℤ) + 1)
  have hnpos : 0 < n := by positivity
  have hnorm : ‖f b0‖ ≤ B * (1 / 2 : ℝ) ^ n := by
    rw [hsum n (le_max_left _ _), norm_neg]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b hb => ?_
    rw [norm_mul, Complex.norm_zpow, Complex.norm_ofNat]
    have hlt : b < b0 := lt_of_le_of_ne (Finset.le_max' T b (Finset.mem_of_mem_erase hb))
      (Finset.ne_of_mem_erase hb)
    have hle : (b - b0) * n ≤ -n := by nlinarith
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc (2 : ℝ) ^ ((b - b0) * n) ≤ (2 : ℝ) ^ (-n) :=
          zpow_le_zpow_right₀ (by norm_num) hle
      _ = (1 / 2 : ℝ) ^ n := by rw [one_div, inv_zpow, zpow_neg]
  have hpow_lt : ((1 / 2 : ℝ) ^ n) * (m : ℝ) < 1 := by
    have hn_nat : n = n.toNat := (Int.toNat_of_nonneg hnpos.le).symm
    have hmn : (m : ℝ) < (2 : ℝ) ^ n.toNat := by
      calc (m : ℝ) < (n.toNat : ℝ) := by
            have : (m : ℤ) < n.toNat := by omega
            exact_mod_cast this
        _ ≤ (2 : ℝ) ^ n.toNat := by exact_mod_cast Nat.lt_two_pow_self.le
    rw [hn_nat, zpow_natCast, one_div, inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one]
    exact hmn
  have hpos : 0 < ‖f b0‖ := norm_pos_iff.mpr hfb0
  have hBnonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hB0 : B = 0
  · rw [hB0, zero_mul] at hnorm; linarith
  · have hBpos : 0 < B := lt_of_le_of_ne hBnonneg (Ne.symm hB0)
    have : B < (m : ℝ) * ‖f b0‖ := (div_lt_iff₀ hpos).mp hm
    have : ‖f b0‖ < ‖f b0‖ := by
      calc ‖f b0‖ ≤ B * (1 / 2 : ℝ) ^ n := hnorm
        _ ≤ ((m : ℝ) * ‖f b0‖) * (1 / 2 : ℝ) ^ n := by
            exact mul_le_mul_of_nonneg_right this.le (by positivity)
        _ = ‖f b0‖ * ((1 / 2 : ℝ) ^ n * (m : ℝ)) := by ring
        _ < ‖f b0‖ * 1 := mul_lt_mul_of_pos_left hpow_lt hpos
        _ = ‖f b0‖ := mul_one _
    linarith

private lemma pbw_linearIndependent : LinearIndependent ℂ pbwMon := by
  rw [linearIndependent_iff']
  intro s g hsum t ht
  by_contra hgt
  let S := s.filter fun p => g p ≠ 0
  have htS : t ∈ S := Finset.mem_filter.mpr ⟨ht, hgt⟩
  let c0 := (S.image fun p => p.2.2).min' ⟨t.2.2, Finset.mem_image_of_mem _ htS⟩
  obtain ⟨p0, hp0, hc0⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image fun p => p.2.2) _)
  let a0 := p0.1
  let Bset : Finset ℤ := (S.filter fun p => p.1 = a0 ∧ p.2.2 = c0).image fun p => p.2.1
  have hp0B : p0.2.1 ∈ Bset :=
    Finset.mem_image.mpr ⟨p0, Finset.mem_filter.mpr ⟨hp0, rfl, hc0⟩, rfl⟩
  have hexp : ∀ n : ℤ, (c0 : ℤ) + 1 ≤ n → ∑ b ∈ Bset, g (a0, b, c0) * (2 : ℂ) ^ (b * n) = 0 := by
    intro n hn
    have h0 : (vermaRep (∑ p ∈ S, g p • pbwMon p) (Finsupp.single (c0, n) 1)) (a0, n) = 0 := by
      have heq : ∑ p ∈ S, g p • pbwMon p = ∑ p ∈ s, g p • pbwMon p :=
        Finset.sum_subset (Finset.filter_subset _ _) fun p hp hps => by
          have : g p = 0 := by by_contra hne; exact hps (Finset.mem_filter.mpr ⟨hp, hne⟩)
          rw [this, zero_smul]
      rw [heq, hsum]; simp
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.coe_finsetSum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    let μ : ℂ := ∏ i ∈ Finset.range c0,
      qNum ((c0 - i : ℕ) : ℤ) * qNum (n - ((c0 - 1 - i : ℕ) : ℤ))
    have hμ : μ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => by
      have hi' := Finset.mem_range.mp hi
      exact mul_ne_zero (qNum_ne_zero (by omega)) (qNum_ne_zero (by omega))
    have hterm : ∀ p ∈ S,
        (vermaRep (pbwMon p) (Finsupp.single (c0, n) 1)) (a0, n) =
          if p.1 = a0 ∧ p.2.2 = c0 then μ * (2 : ℂ) ^ (p.2.1 * n) else 0 := by
      rintro ⟨a, b, c⟩ hpS
      have hmin : c0 ≤ c := Finset.min'_le _ c (Finset.mem_image_of_mem _ hpS)
      simp only [pbwMon, map_mul, map_pow, Module.End.mul_apply]
      rw [show vermaRep uE = vermaE from uqLift_uE _ _ _ _ _ _ _ _ _,
        show vermaRep uF = vermaF from uqLift_uF _ _ _ _ _ _ _ _ _, vermaE_pow_apply]
      by_cases hcc : c = c0
      · subst hcc
        rw [if_pos le_rfl, Nat.sub_self, map_smul, map_smul, vermaRep_kPow_zero, map_smul,
          vermaF_pow_apply, zero_add]
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
          Prod.mk.injEq, and_true]
        by_cases ha : a = a0
        · subst ha; simp only [if_true, mul_one]; rfl
        · simp only [ha, if_false, mul_zero]
      · have hnc : ¬ c ≤ c0 := by omega
        rw [if_neg hnc, map_zero, map_zero]
        simp only [Finsupp.coe_zero, Pi.zero_apply, hcc, and_false, if_false]
    have h1 : ∑ p ∈ S, g p * (if p.1 = a0 ∧ p.2.2 = c0 then μ * (2 : ℂ) ^ (p.2.1 * n) else 0) =
        0 := by
      exact (Finset.sum_congr rfl fun p hp => by rw [hterm p hp]).symm.trans h0
    simp only [mul_ite, mul_zero, ← Finset.sum_filter] at h1
    have h2 : ∑ b ∈ Bset, g (a0, b, c0) * (μ * (2 : ℂ) ^ (b * n)) = 0 := by
      rw [← h1, Finset.sum_image]
      · refine Finset.sum_congr rfl fun ⟨a, b, c⟩ hp => ?_
        rcases (Finset.mem_filter.mp hp).2 with ⟨rfl, rfl⟩; rfl
      · rintro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 (hb : b1 = b2)
        rcases (Finset.mem_filter.mp h1).2 with ⟨rfl, rfl⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨rfl, rfl⟩
        simp [hb]
    have h3 : μ * ∑ b ∈ Bset, g (a0, b, c0) * (2 : ℂ) ^ (b * n) = 0 := by
      rw [Finset.mul_sum]; convert h2 using 2 with b _; ring
    exact (mul_eq_zero.mp h3).resolve_left hμ
  have hzero := exp_poly_zero ((c0 : ℤ) + 1) hexp p0.2.1 hp0B
  have hp0_eq : (a0, p0.2.1, c0) = p0 := Prod.ext rfl (Prod.ext rfl hc0.symm)
  rw [hp0_eq] at hzero
  exact (Finset.mem_filter.mp hp0).2 hzero

private noncomputable def pbwBasis : Module.Basis (ℕ × ℤ × ℕ) ℂ Uq :=
  Module.Basis.mk pbw_linearIndependent pbw_span.ge

/-! ### 4. Quantum Casimir element, weight decomposition, and quantum Peter–Weyl theorem -/

private noncomputable def cas : Uq := uF * uE + (8 / 9 : ℂ) • uK + (2 / 9 : ℂ) • uKi

private lemma cas_comm (x : Uq) : cas * x = x * cas := by
  refine uq_induction (P := fun z => cas * z = z * cas)
    (fun c => Algebra.commutes c cas |>.symm) ?_ ?_ ?_ ?_
    (fun a b ha hb => by rw [mul_add, add_mul, ha, hb])
    (fun a b ha hb => by rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]) x
  · have hfe : uE * (uF * uE) = uF * uE * uE + (2 / 3 : ℂ) • (uK * uE - uKi * uE) := by
      rw [← mul_assoc, uE_mul_uF]; simp [add_mul, sub_mul]
    simp only [cas, add_mul, mul_add, hfe, smul_mul_assoc, mul_smul_comm, uE_mul_uK, uE_mul_uKi,
      smul_smul, smul_sub]
    module
  · have hfe : uF * uE * uF = uF * (uF * uE) + (2 / 3 : ℂ) • (uF * uK - uF * uKi) := by
      rw [mul_assoc, uE_mul_uF]; simp [mul_add, mul_sub]
    simp only [cas, add_mul, mul_add, hfe, smul_mul_assoc, mul_smul_comm, uK_mul_uF, uKi_mul_uF,
      smul_smul, smul_sub]
    module
  · have hfe : uK * (uF * uE) = uF * uE * uK := by
      rw [← mul_assoc, uK_mul_uF, smul_mul_assoc, mul_assoc, uK_mul_uE, mul_smul_comm, smul_smul]
      norm_num; simp [mul_assoc]
    simp only [cas, add_mul, mul_add, hfe, mul_smul_comm, smul_mul_assoc, uKi_mul_uK, uK_mul_uKi]
  · have hfe : uKi * (uF * uE) = uF * uE * uKi := by
      rw [← mul_assoc, uKi_mul_uF, smul_mul_assoc, mul_assoc, uKi_mul_uE, mul_smul_comm, smul_smul]
      norm_num; simp [mul_assoc]
    simp only [cas, add_mul, mul_add, hfe, mul_smul_comm, smul_mul_assoc, uKi_mul_uK, uK_mul_uKi]

private lemma ad_uK_cas : ad uK cas = cas := by
  rw [ad_uK, ← cas_comm, mul_assoc, uK_mul_uKi, mul_one]
private lemma ad_uKi_cas : ad uKi cas = cas := by
  rw [ad_uKi, ← cas_comm, mul_assoc, uKi_mul_uK, mul_one]
private lemma ad_uE_cas : ad uE cas = 0 := by
  rw [ad_uE, ← ad_uK, ad_uK_cas, cas_comm, sub_self]
private lemma ad_uF_cas : ad uF cas = 0 := by
  rw [ad_uF, cas_comm, sub_self, zero_mul]

private lemma ad_uE_cas_mul (x : Uq) : ad uE (cas * x) = cas * ad uE x := by
  rw [ad_uE_mul, ad_uE_cas, zero_mul, zero_add, ad_uK_cas]
private lemma ad_uF_cas_mul (x : Uq) : ad uF (cas * x) = cas * ad uF x := by
  rw [ad_uF_mul, ad_uF_cas, zero_mul, zero_add]
private lemma ad_uK_cas_mul (x : Uq) : ad uK (cas * x) = cas * ad uK x := by
  rw [ad_uK_mul, ad_uK_cas]

private lemma ad_uE_cas_pow_mul (r : ℕ) (x : Uq) : ad uE (cas ^ r * x) = cas ^ r * ad uE x := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', mul_assoc, ad_uE_cas_mul, ih, ← mul_assoc]

private lemma ad_uF_cas_pow_mul (r : ℕ) (x : Uq) : ad uF (cas ^ r * x) = cas ^ r * ad uF x := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', mul_assoc, ad_uF_cas_mul, ih, ← mul_assoc]

private lemma ad_uK_cas_pow_mul (r : ℕ) (x : Uq) : ad uK (cas ^ r * x) = cas ^ r * ad uK x := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', mul_assoc, ad_uK_cas_mul, ih, ← mul_assoc]

private lemma ad_uK_wt_uE {x : Uq} {w : ℤ} (hx : ad uK x = ((4 : ℂ) ^ w) • x) :
    ad uK (ad uE x) = ((4 : ℂ) ^ (w + 1)) • ad uE x := by
  have he : ad uK uE = (4 : ℂ) • uE := (ad_uK uE).trans uK_conj_uE
  have hw1 : (4 : ℂ) * (4 : ℂ) ^ w = (4 : ℂ) ^ (w + 1) := by
    rw [zpow_add_one₀ (by norm_num : (4 : ℂ) ≠ 0), mul_comm]
  rw [ad_uE, ← ad_uK, hx, smul_mul_assoc, ad_sub, ad_smul, ad_uK_mul, ad_uK_mul, he, hx,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_comm ((4 : ℂ) ^ w) ((4 : ℂ) ^ w), smul_smul ((4 : ℂ) ^ w) 4,
    mul_comm ((4 : ℂ) ^ w) 4, hw1, smul_sub, smul_comm ((4 : ℂ) ^ (w + 1))]

private lemma ad_uK_wt_uF {x : Uq} {w : ℤ} (hx : ad uK x = ((4 : ℂ) ^ w) • x) :
    ad uK (ad uF x) = ((4 : ℂ) ^ (w - 1)) • ad uF x := by
  have hf : ad uK uF = (1 / 4 : ℂ) • uF := (ad_uK uF).trans uK_conj_uF
  have hk : ad uK uK = uK := by rw [ad_uK, mul_assoc, uK_mul_uKi, mul_one]
  have hw1 : (1 / 4 : ℂ) * (4 : ℂ) ^ w = (4 : ℂ) ^ (w - 1) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one]; ring
  have hss : ((4 : ℂ) ^ (w - 1)) • (uF * x) - ((4 : ℂ) ^ (w - 1)) • (x * uF) =
      ((4 : ℂ) ^ (w - 1)) • (uF * x - x * uF) := by module
  rw [ad_uF, ad_uK_mul, hk, ad_sub, ad_uK_mul, ad_uK_mul, hf, hx, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, mul_comm ((4 : ℂ) ^ w), hw1,
    hss, smul_mul_assoc]

private lemma ad_uKi_of_ad_uK {x : Uq} {w : ℤ} (hx : ad uK x = ((4 : ℂ) ^ w) • x) :
    ad uKi x = ((4 : ℂ) ^ (-w)) • x := by
  calc ad uKi x = ((4 : ℂ) ^ (-w)) • ad uKi (((4 : ℂ) ^ w) • x) := by
        rw [ad_smul, smul_smul, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, one_smul]
    _ = ((4 : ℂ) ^ (-w)) • x := by rw [← hx, ← ad_mul, uKi_mul_uK, ad_one]

private lemma ad_comm_EF {x : Uq} {w : ℤ} (hx : ad uK x = ((4 : ℂ) ^ w) • x) :
    ad uE (ad uF x) - ad uF (ad uE x) = qNum (2 * w) • x := by
  have h : ad (uE * uF - uF * uE) x = (2 / 3 : ℂ) • (ad uK x - ad uKi x) := by
    rw [uE_mul_uF_sub, ad_smul_left]
    exact congr_arg ((2 / 3 : ℂ) • ·) ((leftAdjointMap ℂ Uq x).map_sub uK uKi)
  have hl : ad (uE * uF - uF * uE) x = ad uE (ad uF x) - ad uF (ad uE x) := by
    rw [← ad_mul, ← ad_mul]; exact (leftAdjointMap ℂ Uq x).map_sub _ _
  have hss : ((4 : ℂ) ^ w) • x - ((4 : ℂ) ^ (-w)) • x = ((4 : ℂ) ^ w - (4 : ℂ) ^ (-w)) • x := by
    module
  rw [← hl, h, hx, ad_uKi_of_ad_uK hx, hss, smul_smul]
  congr 1
  have h4 : ∀ m : ℤ, (4 : ℂ) ^ m = (2 : ℂ) ^ (2 * m) := fun m => by
    rw [zpow_mul]; norm_num
  rw [h4 w, h4 (-w), mul_neg, qNum]; ring

private lemma ad_uE_ad_uF_iter {x : Uq} {w : ℤ} (hx : ad uK x = ((4 : ℂ) ^ w) • x) :
    ∀ r : ℕ, ad uE ((ad uF)^[r] x) =
      (ad uF)^[r] (ad uE x) +
        (qNum (r : ℤ) * qNum (2 * w - (r : ℤ) + 1)) • (ad uF)^[r - 1] x
  | 0 => by simp [qNum]
  | r + 1 => by
      have hwt : ∀ t : ℕ, ad uK ((ad uF)^[t] x) = ((4 : ℂ) ^ (w - (t : ℤ))) • (ad uF)^[t] x := by
        intro t; induction t with
        | zero => simpa using hx
        | succ t iht =>
            rw [Function.iterate_succ_apply', ad_uK_wt_uF iht]; push_cast; ring_nf
      rw [Function.iterate_succ_apply',
        eq_add_of_sub_eq' (ad_comm_EF (hwt r)), ad_uE_ad_uF_iter hx r, ad_add]
      change (ad uF ((ad uF)^[r] (ad uE x)) +
          ad uF ((qNum r * qNum (2 * w - r + 1)) • (ad uF)^[r - 1] x)) +
        qNum (2 * (w - r)) • (ad uF)^[r] x = _
      rw [← Function.iterate_succ_apply' (ad uF) r, ad_smul]
      have hcoef : ∀ t : ℤ, qNum t * qNum (2 * w - t + 1) + qNum (2 * (w - t)) =
          qNum (t + 1) * qNum (2 * w - (t + 1) + 1) := fun t => by
        have h2 : (2 : ℂ) ≠ 0 := by norm_num
        have hzp : ∀ a b : ℤ, (2 : ℂ) ^ a * (2 : ℂ) ^ b = (2 : ℂ) ^ (a + b) :=
          fun a b => (zpow_add₀ h2 a b).symm
        simp only [qNum]
        have hnum : ((2 : ℂ) ^ (t + 1) - (2 : ℂ) ^ (-(t + 1))) *
              ((2 : ℂ) ^ (2 * w - (t + 1) + 1) - (2 : ℂ) ^ (-(2 * w - (t + 1) + 1))) -
            ((2 : ℂ) ^ t - (2 : ℂ) ^ (-t)) *
              ((2 : ℂ) ^ (2 * w - t + 1) - (2 : ℂ) ^ (-(2 * w - t + 1))) =
            (3 / 2 : ℂ) * ((2 : ℂ) ^ (2 * (w - t)) - (2 : ℂ) ^ (-(2 * (w - t)))) := by
          simp only [mul_sub, sub_mul, hzp]
          have e1 : t + 1 + (2 * w - (t + 1) + 1) = 2 * w + 1 := by ring
          have e2 : t + (2 * w - t + 1) = 2 * w + 1 := by ring
          have e3 : -(t + 1) + -(2 * w - (t + 1) + 1) = -(2 * w + 1) := by ring
          have e4 : -t + -(2 * w - t + 1) = -(2 * w + 1) := by ring
          have e5 : t + 1 + -(2 * w - (t + 1) + 1) = -(2 * (w - t)) + 1 := by ring
          have e6 : -t + (2 * w - t + 1) = 2 * (w - t) + 1 := by ring
          have e7 : -(t + 1) + (2 * w - (t + 1) + 1) = 2 * (w - t) + -1 := by ring
          have e8 : t + -(2 * w - t + 1) = -(2 * (w - t)) + -1 := by ring
          rw [e1, e2, e3, e4, e5, e6, e7, e8]
          simp only [zpow_add₀ h2, zpow_one, zpow_neg_one]; ring
        have hlin : ∀ A B C : ℂ, B - A = (3 / 2 : ℂ) * C →
            A / ((3 / 2) * (3 / 2)) + C / (3 / 2) = B / ((3 / 2) * (3 / 2)) := fun A B C h => by
          have hB : B = A + (3 / 2 : ℂ) * C := by linear_combination h
          rw [hB]; ring
        simpa [div_mul_div_comm] using hlin _ _ _ hnum
      cases r with
      | zero =>
          have hq1 : qNum 1 = 1 := by simp only [qNum, zpow_one, zpow_neg_one]; norm_num
          have hq0 : qNum 0 = 0 := by simp [qNum]
          rw [zero_add, Nat.sub_self, Function.iterate_zero_apply, Nat.cast_zero, Nat.cast_one,
            hq0, hq1, zero_mul, one_mul, zero_smul, add_zero, sub_zero, sub_add_cancel]
      | succ r =>
          have hc' := hcoef ((r : ℤ) + 1)
          simp only [Nat.add_sub_cancel]
          rw [show ad uF ((ad uF)^[r] x) = (ad uF)^[r + 1] x from
            (Function.iterate_succ_apply' (ad uF) r x).symm,
            add_assoc, ← add_smul]
          push_cast; rw [hc']

private lemma ad_uE_kPow_mul_uE_pow (b : ℤ) (n : ℕ) :
    ad uE (kPow b * uE ^ n) = ((4 : ℂ) ^ (-b) - (4 : ℂ) ^ (n : ℤ)) • (kPow b * uE ^ (n + 1)) := by
  have hwt : ad uK (kPow b * uE ^ n) = ((4 : ℂ) ^ (n : ℤ)) • (kPow b * uE ^ n) := by
    simpa [ad_uK] using uK_conj_pbw 0 b n
  rw [ad_uE, ← ad_uK, hwt, smul_mul_assoc, ← mul_assoc uE, uE_mul_kPow, smul_mul_assoc,
    mul_assoc, mul_assoc, ← pow_succ', ← pow_succ]
  exact (sub_smul ((4 : ℂ) ^ (-b)) ((4 : ℂ) ^ (n : ℤ)) _).symm

private lemma ad_uE_iter_kPow_mul_uE_pow (b : ℤ) (n s : ℕ) :
    (ad uE)^[s] (kPow b * uE ^ n) =
      (∏ j ∈ Finset.range s, ((4 : ℂ) ^ (-b) - (4 : ℂ) ^ ((n + j : ℕ) : ℤ))) •
        (kPow b * uE ^ (n + s)) := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Function.iterate_succ_apply', ih, ad_smul, ad_uE_kPow_mul_uE_pow, smul_smul,
        Finset.prod_range_succ, mul_comm, add_assoc]

private lemma ad_uF_uF_pow_mul_kPow (m : ℕ) (b : ℤ) :
    ad uF (uF ^ m * kPow b) = (1 - (4 : ℂ) ^ (-b)) • (uF ^ (m + 1) * kPow (b + 1)) := by
  rw [ad_uF, ← mul_assoc, ← pow_succ', mul_assoc (uF ^ m), kPow_mul_uF, mul_smul_comm, ← mul_assoc,
    ← pow_succ, sub_mul, smul_mul_assoc, mul_assoc (uF ^ (m + 1)), ← kPow_one, ← kPow_add]
  module

private lemma ad_uF_iter_uF_pow_mul_kPow (m : ℕ) (b : ℤ) (s : ℕ) :
    (ad uF)^[s] (uF ^ m * kPow b) =
      (∏ j ∈ Finset.range s, (1 - (4 : ℂ) ^ (-(b + (j : ℤ))))) •
        (uF ^ (m + s) * kPow (b + (s : ℤ))) := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Function.iterate_succ_apply', ih, ad_smul, ad_uF_uF_pow_mul_kPow, smul_smul,
        Finset.prod_range_succ, mul_comm, add_assoc, add_assoc]; push_cast; rfl

private lemma pow4_inj {a b : ℤ} (h : (4 : ℂ) ^ a = (4 : ℂ) ^ b) : a = b := by
  have hr : (4 : ℝ) ^ a = (4 : ℝ) ^ b := Complex.ofReal_injective (by simpa using h)
  exact zpow_right_injective₀ (by norm_num) (by norm_num) hr

private lemma eigenvectors_linIndep {f : ℕ → Uq} {w : ℕ → ℤ} (hw : Function.Injective w)
    (heig : ∀ i, ad uK (f i) = ((4 : ℂ) ^ w i) • f i) (hne : ∀ i, f i ≠ 0) :
    LinearIndependent ℂ f := by
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i0 s hi0 ih =>
      intro g hsum j hj
      have hK := congr_arg (ad uK) hsum
      rw [ad_zero, ad_sum] at hK
      have hK' : ∑ i ∈ insert i0 s, (((4 : ℂ) ^ w i) * g i) • f i = 0 := by
        rw [← hK]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [ad_smul, heig, smul_smul, mul_comm]
      have hsub : ∑ i ∈ s, ((((4 : ℂ) ^ w i - (4 : ℂ) ^ w i0) * g i)) • f i = 0 := by
        have h1 : ∑ i ∈ insert i0 s, (((4 : ℂ) ^ w i - (4 : ℂ) ^ w i0) * g i) • f i = 0 := by
          have hlhs : ∑ i ∈ insert i0 s, (((4 : ℂ) ^ w i - (4 : ℂ) ^ w i0) * g i) • f i =
              (∑ i ∈ insert i0 s, (((4 : ℂ) ^ w i) * g i) • f i) -
                ((4 : ℂ) ^ w i0) • ∑ i ∈ insert i0 s, g i • f i := by
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by
              rw [sub_mul, smul_smul]; exact sub_smul ((4 : ℂ) ^ w i * g i) ((4 : ℂ) ^ w i0 * g i) (f i)
          rw [hlhs, hK', hsum, smul_zero, sub_zero]
        rw [Finset.sum_insert hi0, sub_self, zero_mul, zero_smul, zero_add] at h1
        exact h1
      have hgs : ∀ i ∈ s, g i = 0 := fun i hi => by
        have h0 := ih _ hsub i hi
        refine (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr fun heq => ?_)
        exact hi0 (hw (pow4_inj heq) ▸ hi)
      rw [Finset.sum_insert hi0, Finset.sum_eq_zero fun i hi => by simp [hgs i hi], add_zero]
        at hsum
      have hg0 : g i0 = 0 := (smul_eq_zero.mp hsum).resolve_right (hne i0)
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact hg0
      · exact hgs j hjs

private lemma exists_adE_nilp {x : Uq} {w : ℤ} (hfin : x ∈ locallyFinitePart ℂ Uq)
    (hx : ad uK x = ((4 : ℂ) ^ w) • x) : ∃ s : ℕ, (ad uE)^[s] x = 0 := by
  by_contra hall
  push Not at hall
  have hwt : ∀ s : ℕ, ad uK ((ad uE)^[s] x) = ((4 : ℂ) ^ (w + s)) • (ad uE)^[s] x := fun s => by
    induction s with
    | zero => simpa using hx
    | succ s ih => rw [Function.iterate_succ_apply', ad_uK_wt_uE ih]; push_cast; ring_nf
  have hmem : ∀ s : ℕ, (ad uE)^[s] x ∈ cyclicAdModule ℂ Uq x := fun s => by
    induction s with
    | zero => exact self_mem_cyclic x
    | succ s ih => rw [Function.iterate_succ_apply']; exact ad_mem_cyclic uE ih
  have hinj_w : Function.Injective (fun s : ℕ => w + (s : ℤ)) := fun a b h => by
    dsimp only at h; omega
  have hli : LinearIndependent ℂ (fun s : ℕ => (⟨(ad uE)^[s] x, hmem s⟩ : cyclicAdModule ℂ Uq x)) :=
    LinearIndependent.of_comp (cyclicAdModule ℂ Uq x).subtype
      (eigenvectors_linIndep hinj_w hwt hall)
  have : Module.Finite ℂ (cyclicAdModule ℂ Uq x) := hfin
  exact Infinite.not_finite hli.finite

private lemma exists_adF_nilp {x : Uq} {w : ℤ} (hfin : x ∈ locallyFinitePart ℂ Uq)
    (hx : ad uK x = ((4 : ℂ) ^ w) • x) : ∃ s : ℕ, (ad uF)^[s] x = 0 := by
  by_contra hall
  push Not at hall
  have hwt : ∀ s : ℕ, ad uK ((ad uF)^[s] x) = ((4 : ℂ) ^ (w - s)) • (ad uF)^[s] x := fun s => by
    induction s with
    | zero => simpa using hx
    | succ s ih => rw [Function.iterate_succ_apply', ad_uK_wt_uF ih]; push_cast; ring_nf
  have hmem : ∀ s : ℕ, (ad uF)^[s] x ∈ cyclicAdModule ℂ Uq x := fun s => by
    induction s with
    | zero => exact self_mem_cyclic x
    | succ s ih => rw [Function.iterate_succ_apply']; exact ad_mem_cyclic uF ih
  have hinj_w : Function.Injective (fun s : ℕ => w - (s : ℤ)) := fun a b h => by
    dsimp only at h; omega
  have hli : LinearIndependent ℂ (fun s : ℕ => (⟨(ad uF)^[s] x, hmem s⟩ : cyclicAdModule ℂ Uq x)) :=
    LinearIndependent.of_comp (cyclicAdModule ℂ Uq x).subtype
      (eigenvectors_linIndep hinj_w hwt hall)
  have : Module.Finite ℂ (cyclicAdModule ℂ Uq x) := hfin
  exact Infinite.not_finite hli.finite

private lemma eq_zero_of_neg_hwv {z : Uq} {w : ℤ} (hw : w < 0)
    (hfin : z ∈ locallyFinitePart ℂ Uq) (hwt : ad uK z = ((4 : ℂ) ^ w) • z)
    (hE : ad uE z = 0) : z = 0 := by
  classical
  have hex := exists_adF_nilp hfin hwt
  let s := Nat.find hex
  have hs : (ad uF)^[s] z = 0 := Nat.find_spec hex
  cases hsc : s with
  | zero => simpa [hsc] using hs
  | succ t =>
      rw [hsc] at hs
      have h0 := congr_arg (ad uE) hs
      rw [ad_zero, ad_uE_ad_uF_iter hwt (t + 1), hE,
        ad_iter_zero uF (t + 1),
        zero_add, Nat.add_sub_cancel] at h0
      have hc : qNum (((t + 1 : ℕ) : ℤ)) * qNum (2 * w - ((t + 1 : ℕ) : ℤ) + 1) ≠ 0 :=
        mul_ne_zero (qNum_ne_zero (by positivity)) (qNum_ne_zero (by omega))
      have hft : (ad uF)^[t] z = 0 := (smul_eq_zero.mp h0).resolve_left hc
      exact absurd (Nat.find_min' hex hft) (by omega)

private lemma submodule_finite_of_le {A : Type} [AddCommGroup A] [Module ℂ A]
    {V W : Submodule ℂ A} (hW : Module.Finite ℂ W) (hle : V ≤ W) : Module.Finite ℂ V := by
  have : Module.Finite ℂ W := hW
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private lemma localFinite_of_le {x : Uq} {W : Submodule ℂ Uq} (hW : Module.Finite ℂ W)
    (hle : cyclicAdModule ℂ Uq x ≤ W) : x ∈ locallyFinitePart ℂ Uq :=
  submodule_finite_of_le hW hle

private lemma kPow_neg_localFinite (m : ℕ) : kPow (-(m : ℤ)) ∈ locallyFinitePart ℂ Uq := by
  let L : Submodule ℂ Uq := Submodule.span ℂ ({uKi, uKi * uE, uF, cas} : Set Uq)
  have hLfin : Module.Finite ℂ L := Module.Finite.span_of_finite ℂ (Set.toFinite _)
  have hmem1 : uKi ∈ L := Submodule.subset_span (by simp)
  have hmem2 : uKi * uE ∈ L := Submodule.subset_span (by simp)
  have hmem3 : uF ∈ L := Submodule.subset_span (by simp)
  have hmem4 : cas ∈ L := Submodule.subset_span (by simp)
  have hadF_kie : ad uF (uKi * uE) = (-3 / 4 : ℂ) • cas + (5 / 6 : ℂ) • uKi := by
    rw [ad_uF, sub_mul, ← mul_assoc uF, uF_mul_uKi, smul_mul_assoc, smul_mul_assoc,
      show uKi * uF * uE * uK = uF * uE by
        rw [show uKi * uF * uE * uK = uKi * (uF * uE) * uK by simp only [mul_assoc]]
        calc uKi * (uF * uE) * uK = (uKi * uF) * (uE * uK) := by simp [mul_assoc]
          _ = uF * uE := by
            rw [uKi_mul_uF, uE_mul_uK, smul_mul_assoc, mul_smul_comm, smul_smul]
            norm_num; rw [show uF * uKi * (uK * uE) = uF * (uKi * uK) * uE by simp only [mul_assoc], uKi_mul_uK, mul_one],
      show uKi * uE * uF * uK = uF * uE + (2 / 3 : ℂ) • (uK - uKi) by
        rw [show uKi * uE * uF * uK = uKi * (uE * uF) * uK by simp [mul_assoc], uE_mul_uF]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
          mul_assoc, uKi_mul_uK]
        rw [show uKi * (uF * (uE * uK)) = (uKi * uF) * (uE * uK) by simp [mul_assoc],
          uKi_mul_uF, uE_mul_uK, smul_mul_assoc, mul_smul_comm, smul_smul]
        norm_num; rw [show uF * uKi * (uK * uE) = uF * (uKi * uK) * uE by simp only [mul_assoc], uKi_mul_uK, mul_one]]
    simp only [cas]; module
  have hLE : ∀ w ∈ L, ad uE w ∈ L := fun w hw =>
    Submodule.span_induction (fun y hy => by
      rcases hy with rfl | rfl | rfl | rfl
      · have : ad uE uKi = (3 : ℂ) • (uKi * uE) := by
          have h := ad_uE_kPow_mul_uE_pow (-1) 0; norm_num at h; simpa [kPow_neg_one] using h
        rw [this]; exact L.smul_mem _ hmem2
      · have : ad uE (uKi * uE) = 0 := by
          have := ad_uE_kPow_mul_uE_pow (-1) 1; norm_num at this; simpa [kPow_neg_one] using this
        rw [this]; exact L.zero_mem
      · have : ad uE uF = (3 / 4 : ℂ) • cas + (-5 / 6 : ℂ) • uKi := by
          rw [ad_uE, uK_conj_uF, smul_mul_assoc, uE_mul_uF, cas]; module
        rw [this]; exact L.add_mem (L.smul_mem _ hmem4) (L.smul_mem _ hmem1)
      · rw [ad_uE_cas]; exact L.zero_mem)
      (by simp [ad_zero]) (fun _ _ _ _ h1 h2 => by rw [ad_add]; exact L.add_mem h1 h2)
      (fun c _ _ h1 => by rw [ad_smul]; exact L.smul_mem c h1) hw
  have hLF : ∀ w ∈ L, ad uF w ∈ L := fun w hw =>
    Submodule.span_induction (fun y hy => by
      rcases hy with rfl | rfl | rfl | rfl
      · have : ad uF uKi = (-3 : ℂ) • uF := by
          have := ad_uF_uF_pow_mul_kPow 0 (-1); norm_num at this
          simpa [kPow_neg_one, kPow_zero] using this
        rw [this]; exact L.smul_mem _ hmem3
      · rw [hadF_kie]; exact L.add_mem (L.smul_mem _ hmem4) (L.smul_mem _ hmem1)
      · rw [ad_uF, sub_self, zero_mul]; exact L.zero_mem
      · rw [ad_uF_cas]; exact L.zero_mem)
      (by simp [ad_zero]) (fun _ _ _ _ h1 h2 => by rw [ad_add]; exact L.add_mem h1 h2)
      (fun c _ _ h1 => by rw [ad_smul]; exact L.smul_mem c h1) hw
  have hLK : ∀ w ∈ L, ad uK w ∈ L := fun w hw =>
    Submodule.span_induction (fun y hy => by
      rcases hy with rfl | rfl | rfl | rfl
      · rw [ad_uK, uK_mul_uKi, one_mul]; exact hmem1
      · have h : uK * (uKi * uE) * uKi = (4 : ℂ) • (uKi * uE) := by
          simpa [kPow_neg_one] using uK_conj_pbw 0 (-1) 1
        rw [ad_uK, h]; exact L.smul_mem 4 hmem2
      · rw [ad_uK, uK_conj_uF]; exact L.smul_mem _ hmem3
      · rw [ad_uK_cas]; exact hmem4)
      (by simp [ad_zero]) (fun _ _ _ _ h1 h2 => by rw [ad_add]; exact L.add_mem h1 h2)
      (fun c _ _ h1 => by rw [ad_smul]; exact L.smul_mem c h1) hw
  have hLKi : ∀ w ∈ L, ad uKi w ∈ L := fun w hw =>
    Submodule.span_induction (fun y hy => by
      rcases hy with rfl | rfl | rfl | rfl
      · rw [ad_uKi, mul_assoc, uKi_mul_uK, mul_one]; exact hmem1
      · have : ad uK (uKi * uE) = ((4 : ℂ) ^ (1 : ℤ)) • (uKi * uE) := by
          simpa [ad_uK, kPow_neg_one] using uK_conj_pbw 0 (-1) 1
        rw [ad_uKi_of_ad_uK this]; exact L.smul_mem _ hmem2
      · have : ad uK uF = ((4 : ℂ) ^ (-1 : ℤ)) • uF := by rw [ad_uK]; norm_num; exact uK_conj_uF
        rw [ad_uKi_of_ad_uK this]; exact L.smul_mem _ hmem3
      · rw [ad_uKi_cas]; exact hmem4)
      (by simp [ad_zero]) (fun _ _ _ _ h1 h2 => by rw [ad_add]; exact L.add_mem h1 h2)
      (fun c _ _ h1 => by rw [ad_smul]; exact L.smul_mem c h1) hw
  let stepSub : Submodule ℂ Uq → Submodule ℂ Uq := fun W =>
    Submodule.span ℂ {z | ∃ a ∈ L, ∃ b ∈ W, z = a * b}
  let powSub : ℕ → Submodule ℂ Uq := fun k => stepSub^[k] (Submodule.span ℂ ({1} : Set Uq))
  have hpow_succ : ∀ k, powSub (k + 1) = stepSub (powSub k) :=
    fun k => Function.iterate_succ_apply' stepSub k _
  have hclosed : ∀ k, Module.Finite ℂ (powSub k) ∧ uKi ^ k ∈ powSub k ∧
      (∀ w ∈ powSub k, ad uE w ∈ powSub k) ∧ (∀ w ∈ powSub k, ad uF w ∈ powSub k) ∧
      (∀ w ∈ powSub k, ad uK w ∈ powSub k) ∧ (∀ w ∈ powSub k, ad uKi w ∈ powSub k) := by
    intro k; induction k with
    | zero =>
        have h1mem : (1 : Uq) ∈ powSub 0 := Submodule.subset_span rfl
        refine ⟨Module.Finite.span_of_finite ℂ (Set.toFinite _), by simpa using h1mem, ?_, ?_, ?_, ?_⟩
        all_goals
          intro w hw
          refine Submodule.span_induction (fun _ h => ?_) (by simp [ad_zero])
            (fun _ _ _ _ h1 h2 => by rw [ad_add]; exact Submodule.add_mem _ h1 h2)
            (fun c _ _ h1 => by rw [ad_smul]; exact Submodule.smul_mem _ c h1) hw
          subst h
        · simp [ad_uE, uK_mul_uKi]
        · simp [ad_uF]
        · simpa [ad_uK, uK_mul_uKi] using h1mem
        · simpa [ad_uKi, uKi_mul_uK] using h1mem
    | succ k ih =>
        rcases ih with ⟨hfinW, hkiW, hEW, hFW, hKW, hKiW⟩
        rw [hpow_succ k]
        have hmul : ∀ a ∈ L, ∀ b ∈ powSub k, a * b ∈ stepSub (powSub k) := fun a ha b hb =>
          Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
        have hfin' : Module.Finite ℂ (stepSub (powSub k)) := by
          obtain ⟨sL, hsL⟩ := (Module.finite_def.mp hLfin)
          obtain ⟨sW, hsW⟩ := (Module.finite_def.mp hfinW)
          classical
          let S : Finset Uq := sL.biUnion fun a : L => sW.image fun b : powSub k => (a : Uq) * (b : Uq)
          have hle : stepSub (powSub k) ≤ Submodule.span ℂ (S : Set Uq) := by
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨a, ha, b, hb, rfl⟩
            have ha' : (⟨a, ha⟩ : L) ∈ Submodule.span ℂ (sL : Set L) := hsL ▸ Submodule.mem_top
            have hb' : (⟨b, hb⟩ : powSub k) ∈ Submodule.span ℂ (sW : Set (powSub k)) :=
              hsW ▸ Submodule.mem_top
            refine Submodule.span_induction
              (p := fun (u : L) _ => (u : Uq) * b ∈ Submodule.span ℂ (S : Set Uq))
              (fun (u : L) (hu : u ∈ (sL : Set L)) => Submodule.span_induction
                (p := fun (v : powSub k) _ => (u : Uq) * (v : Uq) ∈ Submodule.span ℂ (S : Set Uq))
                (fun (v : powSub k) (hv : v ∈ (sW : Set (powSub k))) =>
                  Submodule.subset_span (Finset.mem_coe.mpr
                    (Finset.mem_biUnion.mpr ⟨u, Finset.mem_coe.mp hu,
                      Finset.mem_image_of_mem _ (Finset.mem_coe.mp hv)⟩)))
                (by simp) (fun v1 v2 _ _ h1 h2 => by
                  rw [Submodule.coe_add, mul_add]; exact Submodule.add_mem _ h1 h2)
                (fun (c : ℂ) v _ h1 => by
                  rw [SetLike.val_smul, mul_smul_comm]; exact Submodule.smul_mem _ c h1)
                hb')
              (by simp) (fun u1 u2 _ _ h1 h2 => by
                rw [Submodule.coe_add, add_mul]; exact Submodule.add_mem _ h1 h2)
              (fun (c : ℂ) u _ h1 => by
                rw [SetLike.val_smul, smul_mul_assoc]; exact Submodule.smul_mem _ c h1) ha'
          exact submodule_finite_of_le (Module.Finite.span_of_finite ℂ S.finite_toSet) hle
        refine ⟨hfin', by rw [pow_succ']; exact hmul _ hmem1 _ hkiW, ?_, ?_, ?_, ?_⟩
        · intro w hw; refine Submodule.span_induction ?_ (by simp [ad_zero])
            (fun _ _ _ _ h1 h2 => by rw [ad_add]; exact Submodule.add_mem _ h1 h2)
            (fun c _ _ h1 => by rw [ad_smul]; exact Submodule.smul_mem _ c h1) hw
          rintro _ ⟨a, ha, b, hb, rfl⟩
          rw [ad_uE_mul]; exact Submodule.add_mem _ (hmul _ (hLE a ha) _ hb) (hmul _ (hLK a ha) _ (hEW b hb))
        · intro w hw; refine Submodule.span_induction ?_ (by simp [ad_zero])
            (fun _ _ _ _ h1 h2 => by rw [ad_add]; exact Submodule.add_mem _ h1 h2)
            (fun c _ _ h1 => by rw [ad_smul]; exact Submodule.smul_mem _ c h1) hw
          rintro _ ⟨a, ha, b, hb, rfl⟩
          rw [ad_uF_mul]; exact Submodule.add_mem _ (hmul _ (hLF a ha) _ (hKiW b hb)) (hmul _ ha _ (hFW b hb))
        · intro w hw; refine Submodule.span_induction ?_ (by simp [ad_zero])
            (fun _ _ _ _ h1 h2 => by rw [ad_add]; exact Submodule.add_mem _ h1 h2)
            (fun c _ _ h1 => by rw [ad_smul]; exact Submodule.smul_mem _ c h1) hw
          rintro _ ⟨a, ha, b, hb, rfl⟩
          rw [ad_uK_mul]; exact hmul _ (hLK a ha) _ (hKW b hb)
        · intro w hw; refine Submodule.span_induction ?_ (by simp [ad_zero])
            (fun _ _ _ _ h1 h2 => by rw [ad_add]; exact Submodule.add_mem _ h1 h2)
            (fun c _ _ h1 => by rw [ad_smul]; exact Submodule.smul_mem _ c h1) hw
          rintro _ ⟨a, ha, b, hb, rfl⟩
          rw [ad_uKi_mul]; exact hmul _ (hLKi a ha) _ (hKiW b hb)
  rcases hclosed m with ⟨hfin, hki, hE, hF, hK, hKi⟩
  rw [kPow_neg_natCast]
  exact localFinite_of_le hfin (cyclic_le_of_closed hki hE hF hK hKi)

private noncomputable abbrev cycMod (m : ℕ) : Submodule ℂ Uq :=
  cyclicAdModule ℂ Uq (kPow (-(m : ℤ)))

private lemma kPow_neg_mul_uE_mem (m a : ℕ) (ha : a ≤ m) :
    kPow (-(m : ℤ)) * uE ^ a ∈ cycMod m := by
  have h := ad_uE_iter_kPow_mul_uE_pow (-(m : ℤ)) 0 a
  simp only [pow_zero, mul_one, zero_add, neg_neg] at h
  have hc : ∏ j ∈ Finset.range a, ((4 : ℂ) ^ (m : ℤ) - (4 : ℂ) ^ (j : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun heq => by
      have := pow4_inj heq; have := Finset.mem_range.mp hj; omega
  have hmem : (ad uE)^[a] (kPow (-(m : ℤ))) ∈ cycMod m := by
    clear h hc ha; induction a with
    | zero => exact self_mem_cyclic _
    | succ a ih => rw [Function.iterate_succ_apply']; exact ad_mem_cyclic uE ih
  rw [h] at hmem
  have hm := (cycMod m).smul_mem (∏ j ∈ Finset.range a, ((4 : ℂ) ^ (m : ℤ) - (4 : ℂ) ^ (j : ℤ)))⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hm

private lemma uF_pow_mul_kPow_neg_mem (a j : ℕ) :
    uF ^ a * kPow (-(j : ℤ)) ∈ cycMod (a + j) := by
  have h := ad_uF_iter_uF_pow_mul_kPow 0 (-((a + j : ℕ) : ℤ)) a
  simp only [pow_zero, one_mul, zero_add] at h
  have he : -((a + j : ℕ) : ℤ) + (a : ℤ) = -(j : ℤ) := by push_cast; ring
  rw [he] at h
  have hc : ∏ i ∈ Finset.range a, (1 - (4 : ℂ) ^ (-(-((a + j : ℕ) : ℤ) + (i : ℤ)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr fun heq => by
      have := pow4_inj (heq.symm.trans (zpow_zero (4 : ℂ)).symm)
      have := Finset.mem_range.mp hi; omega
  have hmem : (ad uF)^[a] (kPow (-((a + j : ℕ) : ℤ))) ∈ cycMod (a + j) := by
    have : ∀ r : ℕ, (ad uF)^[r] (kPow (-((a + j : ℕ) : ℤ))) ∈ cycMod (a + j) := fun r => by
      induction r with
      | zero => exact self_mem_cyclic _
      | succ r ihr => rw [Function.iterate_succ_apply']; exact ad_mem_cyclic uF ihr
    exact this a
  rw [h] at hmem
  have hm := (cycMod (a + j)).smul_mem
    (∏ i ∈ Finset.range a, (1 - (4 : ℂ) ^ (-(-((a + j : ℕ) : ℤ) + (i : ℤ)))))⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hm

private lemma finrank_cycMod_le (m : ℕ) : Module.finrank ℂ (cycMod m) ≤ (m + 1) ^ 2 := by
  classical
  let idx : Finset (ℕ × ℕ) := (Finset.range (m + 1)).biUnion fun a =>
    (Finset.range (2 * a + 1)).image fun b => (a, b)
  have hcard : idx.card = (m + 1) ^ 2 := by
    rw [Finset.card_biUnion (fun a1 _ a2 _ hne => Finset.disjoint_left.mpr fun p h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, he⟩
      exact hne (Prod.mk.inj he).1.symm)]
    have h1 : ∀ a ∈ Finset.range (m + 1),
        ((Finset.range (2 * a + 1)).image fun b => (a, b)).card = 2 * a + 1 := fun a _ => by
      have hinj' : Function.Injective (fun b : ℕ => (a, b)) := fun _ _ h => (Prod.mk.inj h).2
      rw [Finset.card_image_of_injective _ hinj', Finset.card_range]
    rw [Finset.sum_congr rfl h1]
    clear idx h1
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  let vec : ℕ × ℕ → Uq := fun p => (ad uF)^[p.2] (kPow (-(m : ℤ)) * uE ^ p.1)
  let V : Submodule ℂ Uq := Submodule.span ℂ (vec '' (idx : Set (ℕ × ℕ)))
  have hv_mem : ∀ a b, a ≤ m → b ≤ 2 * a → vec (a, b) ∈ V := fun a b ha hb =>
    Submodule.subset_span ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨a, Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr (by omega), rfl⟩⟩), rfl⟩
  have hwt_v : ∀ a b : ℕ, ad uK (vec (a, b)) = ((4 : ℂ) ^ ((a : ℤ) - (b : ℤ))) • vec (a, b) := by
    intro a b; induction b with
    | zero => simpa [vec, ad_uK] using uK_conj_pbw 0 (-(m : ℤ)) a
    | succ b ih =>
        dsimp only [vec]
        rw [Function.iterate_succ_apply', ad_uK_wt_uF ih]
        congr 2; push_cast; ring
  have hall_b : ∀ d : ℕ, ∀ a ≤ m, m - a = d → ∀ b : ℕ, vec (a, b) ∈ V := by
    intro d; induction d using Nat.strong_induction_on with
    | h d ih =>
      cases d with
      | zero =>
        intro a ha hd b
        have ham : a = m := by omega
        subst ham
        by_cases hb : b ≤ 2 * a
        · exact hv_mem a b le_rfl hb
        · have h2a1 : vec (a, 2 * a + 1) = 0 := by
            have hfin_v : vec (a, 2 * a + 1) ∈ locallyFinitePart ℂ Uq := by
              have hcm : vec (a, 2 * a + 1) ∈ cycMod a := by
                have h0 := kPow_neg_mul_uE_mem a a le_rfl
                dsimp only [vec]; generalize 2 * a + 1 = r
                induction r with
                | zero => exact h0
                | succ r ihr => rw [Function.iterate_succ_apply']; exact ad_mem_cyclic uF ihr
              exact localFinite_of_le (kPow_neg_localFinite a)
                (cyclic_le_of_closed hcm (fun _ => ad_mem_cyclic uE) (fun _ => ad_mem_cyclic uF)
                  (fun _ => ad_mem_cyclic uK) (fun _ => ad_mem_cyclic uKi))
            refine eq_zero_of_neg_hwv (w := (a : ℤ) - ((2 * a + 1 : ℕ) : ℤ)) (by omega)
              hfin_v (hwt_v a (2 * a + 1)) ?_
            have hwa0 : ad uK (kPow (-(a : ℤ)) * uE ^ a) = ((4 : ℂ) ^ (a : ℤ)) • (kPow (-(a : ℤ)) * uE ^ a) := by
              simpa [vec] using hwt_v a 0
            rw [ad_uE_ad_uF_iter hwa0 (2 * a + 1),
              ad_uE_kPow_mul_uE_pow, neg_neg, sub_self, zero_smul]
            have hq0 : qNum (2 * (a : ℤ) - ((2 * a + 1 : ℕ) : ℤ) + 1) = 0 := by
              have : 2 * (a : ℤ) - ((2 * a + 1 : ℕ) : ℤ) + 1 = 0 := by omega
              rw [this]; simp [qNum]
            rw [hq0, mul_zero, zero_smul, add_zero]
            exact ad_iter_zero uF (2 * a + 1)
          obtain ⟨t, rfl⟩ : ∃ t, b = t + (2 * a + 1) := ⟨b - (2 * a + 1), by omega⟩
          change (ad uF)^[t + (2 * a + 1)] _ ∈ V
          rw [Function.iterate_add_apply, show (ad uF)^[2 * a + 1] _ = 0 from h2a1]
          have : (ad uF)^[t] (0 : Uq) = 0 := ad_iter_zero uF t
          rw [this]; exact V.zero_mem
      | succ d =>
        intro a ha hd
        have h2a1 : vec (a, 2 * a + 1) ∈
            Submodule.span ℂ {u | ∃ k ∈ Finset.Icc 1 (m - a), u = vec (a + k, 2 * a + 1 + k)} := by
          let γ : ℕ → ℂ := fun k =>
            (-1 : ℂ) ^ k *
              (∏ j ∈ Finset.range k, ((4 : ℂ) ^ (m : ℤ) - (4 : ℂ) ^ ((a + j : ℕ) : ℤ))) /
              (∏ j ∈ Finset.range k,
                qNum ((2 * a + 2 + j : ℕ) : ℤ) * qNum ((j + 1 : ℕ) : ℤ))
          let z : Uq := ∑ k ∈ Finset.range (m - a + 1), γ k • vec (a + k, 2 * a + 1 + k)
          have hγ_succ : ∀ k : ℕ,
              γ (k + 1) * (qNum ((2 * a + 1 + (k + 1) : ℕ) : ℤ) * qNum ((k + 1 : ℕ) : ℤ)) =
                -(γ k * ((4 : ℂ) ^ (m : ℤ) - (4 : ℂ) ^ ((a + k : ℕ) : ℤ))) := fun k => by
            have hd1 : qNum ((2 * a + 2 + k : ℕ) : ℤ) * qNum ((k + 1 : ℕ) : ℤ) ≠ 0 :=
              mul_ne_zero (qNum_ne_zero (by positivity)) (qNum_ne_zero (by positivity))
            simp only [γ, pow_succ, Finset.prod_range_succ,
              show 2 * a + 1 + (k + 1) = 2 * a + 2 + k by omega]
            set P1 : ℂ := ∏ j ∈ Finset.range k, ((4 : ℂ) ^ (m : ℤ) - (4 : ℂ) ^ ((a + j : ℕ) : ℤ))
            set P2 : ℂ := ∏ j ∈ Finset.range k, qNum ((2 * a + 2 + j : ℕ) : ℤ) * qNum ((j + 1 : ℕ) : ℤ)
            set Q : ℂ := qNum ((2 * a + 2 + k : ℕ) : ℤ) * qNum ((k + 1 : ℕ) : ℤ)
            rw [div_mul_eq_mul_div, mul_div_mul_right _ P2 hd1]; ring
          have hzE : ad uE z = 0 := by
            have htel : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1),
                ad uE (γ k • vec (a + k, 2 * a + 1 + k)) =
                (γ N * ((4 : ℂ) ^ (m : ℤ) - (4 : ℂ) ^ ((a + N : ℕ) : ℤ))) •
                  vec (a + (N + 1), 2 * a + 1 + N) := fun N => by
              induction N with
              | zero =>
                  rw [Finset.sum_range_one, ad_smul]
                  dsimp only [vec]
                  have hwa0 : ad uK (kPow (-(m : ℤ)) * uE ^ a) = ((4 : ℂ) ^ (a : ℤ)) • (kPow (-(m : ℤ)) * uE ^ a) := by
                    simpa [vec] using hwt_v a 0
                  simp only [add_zero]
                  rw [ad_uE_ad_uF_iter hwa0, ad_uE_kPow_mul_uE_pow,
                    neg_neg, ad_iter_smul, show 2 * (a : ℤ) - ((2 * a + 1 : ℕ) : ℤ) + 1 = 0 by omega,
                    show qNum 0 = 0 by simp [qNum], mul_zero, zero_smul, add_zero, smul_smul]
              | succ N ihN =>
                  rw [Finset.sum_range_succ, ihN, ad_smul]
                  dsimp only [vec]
                  have hwaN : ad uK (kPow (-(m : ℤ)) * uE ^ (a + (N + 1))) =
                      ((4 : ℂ) ^ ((a + (N + 1) : ℕ) : ℤ)) • (kPow (-(m : ℤ)) * uE ^ (a + (N + 1))) := by
                    simpa [vec] using hwt_v (a + (N + 1)) 0
                  have he1 : 2 * ((a + (N + 1) : ℕ) : ℤ) - ((2 * a + 1 + (N + 1) : ℕ) : ℤ) + 1 =
                      ((N + 1 : ℕ) : ℤ) := by omega
                  rw [ad_uE_ad_uF_iter hwaN, ad_uE_kPow_mul_uE_pow, neg_neg, ad_iter_smul,
                    smul_add, smul_smul, smul_smul, he1, hγ_succ N,
                    show 2 * a + 1 + (N + 1) - 1 = 2 * a + 1 + N by omega,
                    show a + (N + 1) + 1 = a + (N + 1 + 1) by omega, neg_smul]
                  abel
            rw [ad_sum, htel (m - a), show a + (m - a) = m by omega, sub_self, mul_zero, zero_smul]
          have hzwt : ad uK z = ((4 : ℂ) ^ (-((a + 1 : ℕ) : ℤ))) • z := by
            simp only [z, ad_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => by
              rw [ad_smul, hwt_v, smul_comm]; congr 2; omega
          have hzcm : z ∈ cycMod m := Submodule.sum_mem _ fun k hk => by
            refine (cycMod m).smul_mem _ ?_
            have h0 := kPow_neg_mul_uE_mem m (a + k) (by have := Finset.mem_range.mp hk; omega)
            dsimp only [vec]
            generalize 2 * a + 1 + k = r
            induction r with
            | zero => exact h0
            | succ r ihr => rw [Function.iterate_succ_apply']; exact ad_mem_cyclic uF ihr
          have hzfin : z ∈ locallyFinitePart ℂ Uq :=
            localFinite_of_le (kPow_neg_localFinite m)
              (cyclic_le_of_closed hzcm (fun _ => ad_mem_cyclic uE) (fun _ => ad_mem_cyclic uF)
                (fun _ => ad_mem_cyclic uK) (fun _ => ad_mem_cyclic uKi))
          have hz0 : z = 0 := eq_zero_of_neg_hwv (by omega) hzfin hzwt hzE
          have hγ0 : γ 0 = 1 := by simp [γ]
          have hsplit : vec (a, 2 * a + 1) =
              -∑ k ∈ Finset.Icc 1 (m - a), γ k • vec (a + k, 2 * a + 1 + k) := by
            have : z = vec (a, 2 * a + 1) +
                ∑ k ∈ Finset.Icc 1 (m - a), γ k • vec (a + k, 2 * a + 1 + k) := by
              dsimp only [z]
              rw [show Finset.range (m - a + 1) = insert 0 (Finset.Icc 1 (m - a)) by
                ext x; simp; omega, Finset.sum_insert (by simp), hγ0, one_smul, add_zero, add_zero]
            exact eq_neg_of_add_eq_zero_left (this.symm.trans hz0)
          rw [hsplit]
          exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩))
        intro b
        by_cases hb : b ≤ 2 * a
        · exact hv_mem a b ha hb
        · obtain ⟨t, rfl⟩ : ∃ t, b = t + (2 * a + 1) := ⟨b - (2 * a + 1), by omega⟩
          change (ad uF)^[t + (2 * a + 1)] _ ∈ V
          rw [Function.iterate_add_apply]
          change (ad uF)^[t] (vec (a, 2 * a + 1)) ∈ V
          have hlin : ∀ u ∈ Submodule.span ℂ
              {u | ∃ k ∈ Finset.Icc 1 (m - a), u = vec (a + k, 2 * a + 1 + k)},
              (ad uF)^[t] u ∈ V := fun u hu =>
            Submodule.span_induction (fun _ ⟨k, hk, hku⟩ => by
              subst hku
              have hk' := Finset.mem_Icc.mp hk
              change (ad uF)^[t] ((ad uF)^[2 * a + 1 + k] _) ∈ V
              rw [← Function.iterate_add_apply]
              exact ih (m - (a + k)) (by omega) (a + k) (by omega) rfl _)
              (by rw [ad_iter_zero]; exact V.zero_mem)
              (fun _ _ _ _ h1 h2 => by rw [ad_iter_add]; exact V.add_mem h1 h2)
              (fun c _ _ h1 => by rw [ad_iter_smul]; exact V.smul_mem c h1) hu
          exact hlin _ h2a1
  have hle : cycMod m ≤ V := by

    refine cyclic_le_of_closed (by simpa [vec] using hv_mem 0 0 (Nat.zero_le m) le_rfl)
      ?_ ?_ ?_ ?_
    · intro w hw; refine Submodule.span_induction ?_ (by simp [ad_zero])
        (fun _ _ _ _ h1 h2 => by rw [ad_add]; exact V.add_mem h1 h2)
        (fun c _ _ h1 => by rw [ad_smul]; exact V.smul_mem c h1) hw
      rintro _ ⟨⟨a, b⟩, hab, rfl⟩
      have ham : a ≤ m := by
        rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hab) with ⟨a', ha', hab'⟩
        rcases Finset.mem_image.mp hab' with ⟨b', _, heq⟩
        have := (Prod.mk.inj heq).1; have := Finset.mem_range.mp ha'; omega
      dsimp only [vec]
      have hwa0 : ad uK (kPow (-(m : ℤ)) * uE ^ a) = ((4 : ℂ) ^ (a : ℤ)) • (kPow (-(m : ℤ)) * uE ^ a) := by
        simpa [vec] using hwt_v a 0
      rw [ad_uE_ad_uF_iter hwa0, ad_uE_kPow_mul_uE_pow, neg_neg,
        ad_iter_smul]
      refine V.add_mem ?_ (V.smul_mem _ (hall_b (m - a) a ham rfl (b - 1)))
      by_cases ha_eq : a = m
      · subst ha_eq; simp
      · exact V.smul_mem _ (hall_b (m - (a + 1)) (a + 1) (by omega) rfl b)
    · intro w hw; refine Submodule.span_induction ?_ (by simp [ad_zero])
        (fun _ _ _ _ h1 h2 => by rw [ad_add]; exact V.add_mem h1 h2)
        (fun c _ _ h1 => by rw [ad_smul]; exact V.smul_mem c h1) hw
      rintro _ ⟨⟨a, b⟩, hab, rfl⟩
      have ham : a ≤ m := by
        rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hab) with ⟨a', ha', hab'⟩
        rcases Finset.mem_image.mp hab' with ⟨b', _, heq⟩
        have := (Prod.mk.inj heq).1; have := Finset.mem_range.mp ha'; omega
      simpa [vec, Function.iterate_succ_apply'] using hall_b (m - a) a ham rfl (b + 1)
    · intro w hw; refine Submodule.span_induction ?_ (by simp [ad_zero])
        (fun _ _ _ _ h1 h2 => by rw [ad_add]; exact V.add_mem h1 h2)
        (fun c _ _ h1 => by rw [ad_smul]; exact V.smul_mem c h1) hw
      rintro _ ⟨⟨a, b⟩, hab, rfl⟩
      rw [hwt_v]; exact V.smul_mem _ (Submodule.subset_span ⟨(a, b), hab, rfl⟩)
    · intro w hw; refine Submodule.span_induction ?_ (by simp [ad_zero])
        (fun _ _ _ _ h1 h2 => by rw [ad_add]; exact V.add_mem h1 h2)
        (fun c _ _ h1 => by rw [ad_smul]; exact V.smul_mem c h1) hw
      rintro _ ⟨⟨a, b⟩, hab, rfl⟩
      rw [ad_uKi_of_ad_uK (hwt_v a b)]; exact V.smul_mem _ (Submodule.subset_span ⟨(a, b), hab, rfl⟩)
  classical
  have : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ (idx.finite_toSet.image vec)
  let sV : Finset Uq := idx.image vec
  have hVs : V = Submodule.span ℂ (sV : Set Uq) := by rw [Finset.coe_image]
  calc Module.finrank ℂ (cycMod m) ≤ Module.finrank ℂ V := Submodule.finrank_mono hle
    _ ≤ (sV : Set Uq).toFinset.card := by rw [hVs]; exact finrank_span_le_card (sV : Set Uq)
    _ = sV.card := by simp
    _ ≤ idx.card := Finset.card_image_le
    _ = (m + 1) ^ 2 := hcard

/-! ### 5. Shifted Casimir-PBW basis and completion of `HasPeterWeylDecomposition` -/

private noncomputable def casBasisVec (t : ℤ × ℕ × ℤ) : Uq :=
  if 0 ≤ t.1 then cas ^ t.2.1 * (kPow t.2.2 * uE ^ t.1.toNat)
  else cas ^ t.2.1 * (uF ^ (-t.1).toNat * kPow t.2.2)

private lemma cas_pow_in_low (r : ℕ) (w : ℤ) (b : ℤ) :
    if 0 ≤ w then
      casBasisVec (w, r, b) - ((4 : ℂ) ^ (-(r : ℤ) * b)) • pbwMon (r, b, w.toNat + r) ∈
        Submodule.span ℂ {u | ∃ a < r, ∃ b' : ℤ, u = pbwMon (a, b', w.toNat + a)}
    else
      casBasisVec (w, r, b) - ((4 : ℂ) ^ (-(r : ℤ) * b)) • pbwMon ((-w).toNat + r, b, r) ∈
        Submodule.span ℂ {u | ∃ c < r, ∃ b' : ℤ, u = pbwMon ((-w).toNat + c, b', c)} := by
  have hmul_cas : ∀ (m0 n0 a : ℕ) (d : ℤ),
      cas * pbwMon (m0 + a, d, n0 + a) -
        ((4 : ℂ) ^ (-d)) • pbwMon (m0 + (a + 1), d, n0 + (a + 1)) ∈
        Submodule.span ℂ {u | ∃ a' < a + 1, ∃ b' : ℤ, u = pbwMon (m0 + a', b', n0 + a')} := by
    intro m0 n0 a d
    have h1 : (uF * uE) * (uF ^ (m0 + a) * kPow d * uE ^ (n0 + a)) =
        ((4 : ℂ) ^ (-d)) • pbwMon (m0 + (a + 1), d, n0 + (a + 1)) +
          uF * ((uE * uF ^ (m0 + a) - uF ^ (m0 + a) * uE) * kPow d * uE ^ (n0 + a)) := by
      have hcomm : uF * (uF ^ (m0 + a) * uE * kPow d * uE ^ (n0 + a)) =
          ((4 : ℂ) ^ (-d)) • pbwMon (m0 + (a + 1), d, n0 + (a + 1)) := by
        rw [show uF ^ (m0 + a) * uE * kPow d = uF ^ (m0 + a) * (uE * kPow d) by simp [mul_assoc],
          uE_mul_kPow, mul_smul_comm, smul_mul_assoc, mul_smul_comm]
        congr 1; simp only [pbwMon, ← Nat.add_assoc, pow_succ', mul_assoc]
      rw [← hcomm]; simp [mul_sub, sub_mul, mul_assoc]
    have hdiff_gen : ∀ k : ℕ, uE * uF ^ k - uF ^ k * uE ∈
        Submodule.span ℂ {u | ∃ d' : ℤ, k ≥ 1 ∧ u = uF ^ (k - 1) * kPow d'} := by
      intro k; induction k with
      | zero => simp
      | succ k ihk =>
          have hsplit : uE * uF ^ (k + 1) - uF ^ (k + 1) * uE =
              uF * (uE * uF ^ k - uF ^ k * uE) + (2 / 3 : ℂ) • ((uK - uKi) * uF ^ k) := by
            simp only [pow_succ', ← mul_assoc uE uF, uE_mul_uF, add_mul, mul_sub, sub_mul,
              smul_mul_assoc, mul_assoc]; abel
          rw [hsplit, sub_mul]
          refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ (2 / 3 : ℂ) (Submodule.sub_mem _ ?_ ?_))
          · refine Submodule.span_induction (fun _ ⟨d', hk1, hu⟩ => by
              subst hu
              refine Submodule.subset_span ⟨d', by omega, ?_⟩
              rw [← mul_assoc, ← pow_succ', show k - 1 + 1 = k + 1 - 1 by omega])
              (by simp) (fun _ _ _ _ g1 g2 => by rw [mul_add]; exact Submodule.add_mem _ g1 g2)
              (fun c _ _ g1 => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c g1) ihk
          · rw [← kPow_one, kPow_mul_uF_pow]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by omega, by simp⟩)
          · rw [← kPow_neg_one, kPow_mul_uF_pow]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨-1, by omega, by simp⟩)
    have hdiff : uF * ((uE * uF ^ (m0 + a) - uF ^ (m0 + a) * uE) * kPow d * uE ^ (n0 + a)) ∈
        Submodule.span ℂ {u | ∃ a' < a + 1, ∃ b' : ℤ, u = pbwMon (m0 + a', b', n0 + a')} :=
      Submodule.span_induction (fun _ ⟨d', hk1, hu⟩ => by
        subst hu
        refine Submodule.subset_span ⟨a, by omega, d' + d, ?_⟩
        rw [show uF * (uF ^ (m0 + a - 1) * kPow d' * kPow d * uE ^ (n0 + a)) =
          (uF * uF ^ (m0 + a - 1)) * (kPow d' * kPow d) * uE ^ (n0 + a) by simp [mul_assoc],
          ← pow_succ', show m0 + a - 1 + 1 = m0 + a by omega, ← kPow_add]; rfl)
        (by simp) (fun _ _ _ _ g1 g2 => by simp only [add_mul, mul_add]; exact Submodule.add_mem _ g1 g2)
        (fun c _ _ g1 => by simp only [smul_mul_assoc, mul_smul_comm]; exact Submodule.smul_mem _ c g1)
        (hdiff_gen (m0 + a))
    have hk : ∀ s : ℤ, kPow s * pbwMon (m0 + a, d, n0 + a) ∈
        Submodule.span ℂ {u | ∃ a' < a + 1, ∃ b' : ℤ, u = pbwMon (m0 + a', b', n0 + a')} := fun s => by
      change kPow s * (uF ^ (m0 + a) * kPow d * uE ^ (n0 + a)) ∈ _
      rw [← mul_assoc, ← mul_assoc, kPow_mul_uF_pow, smul_mul_assoc, smul_mul_assoc,
        mul_assoc (uF ^ (m0 + a)), ← kPow_add]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, by omega, s + d, rfl⟩)
    have hexp : cas * pbwMon (m0 + a, d, n0 + a) -
        ((4 : ℂ) ^ (-d)) • pbwMon (m0 + (a + 1), d, n0 + (a + 1)) =
        uF * ((uE * uF ^ (m0 + a) - uF ^ (m0 + a) * uE) * kPow d * uE ^ (n0 + a)) +
          (8 / 9 : ℂ) • (kPow 1 * pbwMon (m0 + a, d, n0 + a)) +
          (2 / 9 : ℂ) • (kPow (-1) * pbwMon (m0 + a, d, n0 + a)) := by
      simp only [cas, add_mul, smul_mul_assoc, kPow_one, kPow_neg_one]
      change (uF * uE) * (uF ^ (m0 + a) * kPow d * uE ^ (n0 + a)) + _ + _ - _ = _
      rw [h1]; abel
    rw [hexp]
    exact Submodule.add_mem _ (Submodule.add_mem _ hdiff (Submodule.smul_mem _ _ (hk 1)))
      (Submodule.smul_mem _ _ (hk (-1)))
  have hgen : ∀ (m0 n0 k : ℕ),
      cas ^ k * pbwMon (m0, b, n0) - ((4 : ℂ) ^ (-(k : ℤ) * b)) • pbwMon (m0 + k, b, n0 + k) ∈
        Submodule.span ℂ {u | ∃ a < k, ∃ b' : ℤ, u = pbwMon (m0 + a, b', n0 + a)} := by
    intro m0 n0 k; induction k with
    | zero => simp
    | succ k ih =>
        have hstep : cas ^ (k + 1) * pbwMon (m0, b, n0) -
            ((4 : ℂ) ^ (-((k + 1 : ℕ) : ℤ) * b)) • pbwMon (m0 + (k + 1), b, n0 + (k + 1)) =
            cas * (cas ^ k * pbwMon (m0, b, n0) -
              ((4 : ℂ) ^ (-(k : ℤ) * b)) • pbwMon (m0 + k, b, n0 + k)) +
            ((4 : ℂ) ^ (-(k : ℤ) * b)) • (cas * pbwMon (m0 + k, b, n0 + k) -
              ((4 : ℂ) ^ (-b)) • pbwMon (m0 + (k + 1), b, n0 + (k + 1))) := by
          simp only [pow_succ', mul_assoc, mul_sub, mul_smul_comm, smul_sub, smul_smul,
            ← zpow_add₀ (by norm_num : (4 : ℂ) ≠ 0)]
          rw [show -(k : ℤ) * b + -b = -((k + 1 : ℕ) : ℤ) * b by push_cast; ring]; abel
        rw [hstep]
        refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hmul_cas m0 n0 k b))
        refine Submodule.span_induction (fun _ ⟨a, ha, d, hpb⟩ => by
          subst hpb
          have hsub_set : {u : Uq | ∃ a' < a + 1, ∃ b' : ℤ, u = pbwMon (m0 + a', b', n0 + a')} ⊆
              {u : Uq | ∃ a' < k + 1, ∃ b' : ℤ, u = pbwMon (m0 + a', b', n0 + a')} := by
            rintro u ⟨a', ha', b', hu⟩; exact ⟨a', by omega, b', hu⟩
          have hm := Submodule.span_mono hsub_set (hmul_cas m0 n0 a d)
          have htop : ((4 : ℂ) ^ (-d)) • pbwMon (m0 + (a + 1), d, n0 + (a + 1)) ∈
              Submodule.span ℂ {u | ∃ a' < k + 1, ∃ b' : ℤ, u = pbwMon (m0 + a', b', n0 + a')} :=
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨a + 1, by omega, d, rfl⟩)
          simpa using Submodule.add_mem _ hm htop)
          (by simp) (fun _ _ _ _ g1 g2 => by rw [mul_add]; exact Submodule.add_mem _ g1 g2)
          (fun c _ _ g1 => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c g1) ih
  split_ifs with hw
  · simpa [casBasisVec, hw, pbwMon] using hgen 0 w.toNat r
  · simpa [casBasisVec, hw, pbwMon] using hgen (-w).toNat 0 r

private lemma casBasis_span : Submodule.span ℂ (Set.range casBasisVec) = ⊤ := by
  let S := Submodule.span ℂ (Set.range casBasisVec)
  have hpbw : ∀ d : ℕ, ∀ (a : ℕ) (b : ℤ) (c : ℕ), min a c = d → pbwMon (a, b, c) ∈ S := by
    intro d; induction d using Nat.strong_induction_on with
    | h d ih =>
        intro a b c hmin
        by_cases hac : a ≤ c
        · have ha : a = d := by omega
          let w : ℤ := ((c - a : ℕ) : ℤ)
          have hw : 0 ≤ w := Int.natCast_nonneg _
          have hwt : w.toNat = c - a := Int.toNat_natCast _
          have hlow := cas_pow_in_low a w b
          simp only [if_pos hw, hwt, show c - a + a = c by omega] at hlow
          have hlowS : casBasisVec (w, a, b) - ((4 : ℂ) ^ (-(a : ℤ) * b)) • pbwMon (a, b, c) ∈ S :=
            Submodule.span_induction (fun _ ⟨a', ha', b', hu⟩ => by
              subst hu; exact ih a' (by omega) a' b' (c - a + a') (by omega))
              S.zero_mem (fun _ _ _ _ => S.add_mem) (fun r _ _ => S.smul_mem r) hlow
          have hsub : ((4 : ℂ) ^ (-(a : ℤ) * b)) • pbwMon (a, b, c) ∈ S := by
            simpa using S.sub_mem (Submodule.subset_span ⟨(w, a, b), rfl⟩) hlowS
          have hc0 : (4 : ℂ) ^ (-(a : ℤ) * b) ≠ 0 := zpow_ne_zero _ (by norm_num)
          have hm := S.smul_mem ((4 : ℂ) ^ (-(a : ℤ) * b))⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hm
        · have hc : c = d := by omega
          let w : ℤ := -((a - c : ℕ) : ℤ)
          have hw : ¬ 0 ≤ w := by omega
          have hwt : (-w).toNat = a - c := by simp [w]
          have hlow := cas_pow_in_low c w b
          simp only [if_neg hw, hwt, show a - c + c = a by omega] at hlow
          have hlowS : casBasisVec (w, c, b) - ((4 : ℂ) ^ (-(c : ℤ) * b)) • pbwMon (a, b, c) ∈ S :=
            Submodule.span_induction (fun _ ⟨c', hc', b', hu⟩ => by
              subst hu; exact ih c' (by omega) (a - c + c') b' c' (by omega))
              S.zero_mem (fun _ _ _ _ => S.add_mem) (fun r _ _ => S.smul_mem r) hlow
          have hsub : ((4 : ℂ) ^ (-(c : ℤ) * b)) • pbwMon (a, b, c) ∈ S := by
            simpa using S.sub_mem (Submodule.subset_span ⟨(w, c, b), rfl⟩) hlowS
          have hc0 : (4 : ℂ) ^ (-(c : ℤ) * b) ≠ 0 := zpow_ne_zero _ (by norm_num)
          have hm := S.smul_mem ((4 : ℂ) ^ (-(c : ℤ) * b))⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hm
  rw [eq_top_iff, ← pbw_span, Submodule.span_le]
  rintro _ ⟨⟨a, b, c⟩, rfl⟩
  exact hpbw (min a c) a b c rfl

private lemma casBasis_linearIndependent : LinearIndependent ℂ casBasisVec := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum t ht
  by_contra hgt
  let S := s.filter fun p => g p ≠ 0
  have htS : t ∈ S := Finset.mem_filter.mpr ⟨ht, hgt⟩
  let r0 := (S.image fun p => p.2.1).max' ⟨t.2.1, Finset.mem_image_of_mem _ htS⟩
  obtain ⟨p0, hp0, hr0⟩ := Finset.mem_image.mp (Finset.max'_mem (S.image fun p => p.2.1) _)
  rcases p0 with ⟨w0, r0', b0⟩
  simp only at hr0; subst hr0
  let idx0 : ℕ × ℤ × ℕ :=
    if 0 ≤ w0 then (r0, b0, w0.toNat + r0) else ((-w0).toNat + r0, b0, r0)
  have hsumS : ∑ p ∈ S, g p • casBasisVec p = 0 := by
    rw [← hsum]; exact Finset.sum_subset (Finset.filter_subset _ _) fun p hp hps => by
      have : g p = 0 := by by_contra hne; exact hps (Finset.mem_filter.mpr ⟨hp, hne⟩)
      rw [this, zero_smul]
  have h0 : pbwBasis.repr (∑ p ∈ S, g p • casBasisVec p) idx0 = 0 := by rw [hsumS]; simp
  rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at h0
  have hterm : ∀ p ∈ S, (pbwBasis.repr (g p • casBasisVec p)) idx0 =
      if p = (w0, r0, b0) then g p * (4 : ℂ) ^ (-(r0 : ℤ) * b0) else 0 := by
    rintro ⟨w, r, b⟩ hpS
    have hle : r ≤ r0 := Finset.le_max' _ r (Finset.mem_image_of_mem _ hpS)
    let topIdx : ℕ × ℤ × ℕ :=
      if 0 ≤ w then (r, b, w.toNat + r) else ((-w).toNat + r, b, r)
    have hcl : pbwBasis.repr (casBasisVec (w, r, b)) idx0 =
        (4 : ℂ) ^ (-(r : ℤ) * b) * (if idx0 = topIdx then 1 else 0) := by
      have hlow := cas_pow_in_low r w b
      have hl0 : pbwBasis.repr
          (casBasisVec (w, r, b) - ((4 : ℂ) ^ (-(r : ℤ) * b)) • pbwMon topIdx) idx0 = 0 := by
        dsimp only [topIdx]
        split_ifs at hlow ⊢ with hw
        · refine Submodule.span_induction (p := fun u _ => pbwBasis.repr u idx0 = 0)
            (by rintro _ ⟨a, ha, b', rfl⟩
                have hne : (a, b', w.toNat + a) ≠ idx0 := by
                  intro he; dsimp only [idx0] at he
                  split_ifs at he with hw0 <;> simp only [Prod.mk.injEq] at he <;> omega
                rw [show pbwMon (a, b', w.toNat + a) = pbwBasis (a, b', w.toNat + a) by
                  simp [pbwBasis], Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm])
            (by simp) (fun _ _ _ _ h1 h2 => by simp [h1, h2])
            (fun c _ _ h1 => by simp [h1]) hlow
        · refine Submodule.span_induction (p := fun u _ => pbwBasis.repr u idx0 = 0)
            (by rintro _ ⟨c, hc, b', rfl⟩
                have hne : ((-w).toNat + c, b', c) ≠ idx0 := by
                  intro he; dsimp only [idx0] at he
                  split_ifs at he with hw0 <;> simp only [Prod.mk.injEq] at he <;> omega
                rw [show pbwMon ((-w).toNat + c, b', c) = pbwBasis ((-w).toNat + c, b', c) by
                  simp [pbwBasis], Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm])
            (by simp) (fun _ _ _ _ h1 h2 => by simp [h1, h2])
            (fun c _ _ h1 => by simp [h1]) hlow
      rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, sub_eq_zero] at hl0
      rw [hl0, show pbwMon topIdx = pbwBasis topIdx by simp [pbwBasis], Module.Basis.repr_self,
        Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rfl
    have hiff : idx0 = topIdx ↔ (w, r, b) = (w0, r0, b0) := by
      refine ⟨fun he => ?_, fun he => by cases he; rfl⟩
      replace he := he.symm
      dsimp only [topIdx, idx0] at he
      split_ifs at he with hw hw0 hw0 <;> simp only [Prod.mk.injEq] at he
      · rcases he with ⟨rfl, rfl, h3⟩; exact Prod.ext (by omega) rfl
      · rcases he with ⟨h1, rfl, h3⟩; exact Prod.ext (by omega) (Prod.ext (by omega) rfl)
      · rcases he with ⟨h1, rfl, h3⟩; exact Prod.ext (by omega) (Prod.ext (by omega) rfl)
      · rcases he with ⟨h1, rfl, rfl⟩; exact Prod.ext (by omega) rfl
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hcl]
    by_cases hp : (w, r, b) = (w0, r0, b0)
    · rw [if_pos (hiff.mpr hp), if_pos hp]; cases hp; ring
    · rw [if_neg (mt hiff.mp hp), if_neg hp]; ring
  rw [Finset.sum_congr rfl hterm] at h0
  rw [Finset.sum_ite_eq' S (w0, r0, b0)] at h0
  split_ifs at h0 with h0'
  swap; · exact absurd hp0 h0'
  exact (Finset.mem_filter.mp hp0).2
    ((mul_eq_zero.mp h0).resolve_right (zpow_ne_zero _ (by norm_num)))

private noncomputable def casBasis : Module.Basis (ℤ × ℕ × ℤ) ℂ Uq :=
  Module.Basis.mk casBasis_linearIndependent casBasis_span.ge

private lemma ad_uK_casBasis (t : ℤ × ℕ × ℤ) :
    ad uK (casBasisVec t) = ((4 : ℂ) ^ t.1) • casBasisVec t := by
  rcases t with ⟨w, r, b⟩
  dsimp only [casBasisVec]
  split_ifs with hw
  · rw [ad_uK_cas_pow_mul, show ad uK (kPow b * uE ^ w.toNat) =
      ((4 : ℂ) ^ (w.toNat : ℤ)) • (kPow b * uE ^ w.toNat) by
        simpa [ad_uK] using uK_conj_pbw 0 b w.toNat,
      Int.toNat_of_nonneg hw, mul_smul_comm]
  · rw [ad_uK_cas_pow_mul, show ad uK (uF ^ (-w).toNat * kPow b) =
      ((4 : ℂ) ^ (-((-w).toNat : ℤ))) • (uF ^ (-w).toNat * kPow b) by
        simpa [ad_uK] using uK_conj_pbw (-w).toNat b 0,
      show -((-w).toNat : ℤ) = w by omega, mul_smul_comm]

private def isLFIdx (t : ℤ × ℕ × ℤ) : Prop :=
  if 0 ≤ t.1 then t.2.2 ≤ -t.1 else t.2.2 ≤ 0

private def idxDeg (t : ℤ × ℕ × ℤ) : ℕ :=
  t.2.1 + (-t.2.2).toNat + if 0 ≤ t.1 then 0 else (-t.1).toNat

private noncomputable def sumCycLe (M : ℕ) : Submodule ℂ Uq :=
  ⨆ m ∈ Finset.range (M + 1), cycMod m

private lemma cycMod_le_sumCycLe {m M : ℕ} (hm : m ≤ M) : cycMod m ≤ sumCycLe M :=
  le_biSup cycMod (Finset.mem_range.mpr (by omega))

private lemma sumCycLe_induction {M : ℕ} {p : Uq → Prop}
    (hmem : ∀ m ≤ M, ∀ y ∈ cycMod m, p y) (h0 : p 0)
    (hadd : ∀ a b, p a → p b → p (a + b)) {x : Uq} (hx : x ∈ sumCycLe M) : p x := by
  have hx' : x ∈ ⨆ m : Finset.range (M + 1), cycMod m.1 := by
    simpa [sumCycLe, iSup_subtype] using hx
  exact Submodule.iSup_induction (fun m : Finset.range (M + 1) => cycMod m.1) (motive := p) hx'
    (fun ⟨m, hm⟩ y hy => hmem m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) y hy) h0
    (fun a b ha hb => hadd a b ha hb)

private lemma cas_mul_cycMod_le (k : ℕ) :
    ∀ x ∈ cycMod k, cas * x ∈ sumCycLe (k + 1) := by
  have hcas_k : cas * kPow (-(k : ℤ)) ∈ sumCycLe (k + 1) := by
    have hadf : ad uF (kPow (-((k + 1 : ℕ) : ℤ)) * uE) =
        ((4 : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) - 1) • (uF * uE * kPow (-(k : ℤ))) +
          (-2 / 3 : ℂ) • kPow (-((k : ℤ) - 1)) +
          (2 / 3 : ℂ) • kPow (-((k + 1 : ℕ) : ℤ)) := by
      have hfe_comm : ∀ d : ℤ, kPow d * (uF * uE) = uF * uE * kPow d := fun d => by
        rw [← mul_assoc, kPow_mul_uF, smul_mul_assoc, mul_assoc, kPow_mul_uE, mul_smul_comm,
          smul_smul, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, one_smul, mul_assoc]
      have h1 : uF * (kPow (-((k + 1 : ℕ) : ℤ)) * uE) * uK =
          ((4 : ℂ) ^ (-((k + 1 : ℕ) : ℤ))) • (uF * uE * kPow (-(k : ℤ))) := by
        rw [← mul_assoc uF, uF_mul_kPow, smul_mul_assoc, smul_mul_assoc,
          show kPow (-((k + 1 : ℕ) : ℤ)) * uF * uE * uK =
            kPow (-((k + 1 : ℕ) : ℤ)) * (uF * uE) * kPow 1 by simp [kPow_one, mul_assoc],
          hfe_comm, mul_assoc (uF * uE), ← kPow_add,
          show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring]
      have h2 : kPow (-((k + 1 : ℕ) : ℤ)) * uE * uF * uK =
          uF * uE * kPow (-(k : ℤ)) + (2 / 3 : ℂ) • kPow (-((k : ℤ) - 1)) -
            (2 / 3 : ℂ) • kPow (-((k + 1 : ℕ) : ℤ)) := by
        rw [show kPow (-((k + 1 : ℕ) : ℤ)) * uE * uF * uK =
          kPow (-((k + 1 : ℕ) : ℤ)) * (uE * uF) * kPow 1 by simp [kPow_one, mul_assoc],
          uE_mul_uF, mul_add, add_mul, hfe_comm, mul_assoc (uF * uE), ← kPow_add,
          mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, ← kPow_one, ← kPow_neg_one,
          ← kPow_add, ← kPow_add, ← kPow_add, ← kPow_add, smul_sub]
        have e1 : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
        have e2 : -(k : ℤ) + 1 = -((k : ℤ) - 1) := by ring
        have e3 : -((k + 1 : ℕ) : ℤ) + -1 + 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [e1, e2, e3, ← add_sub_assoc]
      rw [ad_uF, sub_mul, h1, h2]; module
    have hadf_mem : ad uF (kPow (-((k + 1 : ℕ) : ℤ)) * uE) ∈ sumCycLe (k + 1) :=
      cycMod_le_sumCycLe (M := k + 1) le_rfl (ad_mem_cyclic uF (by
        simpa only [pow_one] using kPow_neg_mul_uE_mem (k + 1) 1 (by omega)))
    cases k with
    | zero =>
        simp only [CharP.cast_eq_zero, neg_zero, zero_add, Nat.cast_one, zero_sub, neg_neg]
          at hadf hadf_mem ⊢
        have hce : cas * kPow 0 = (-4 / 3 : ℂ) • ad uF (kPow (-1) * uE) + (10 / 9 : ℂ) • kPow (-1) := by
          rw [hadf, kPow_zero, mul_one, mul_one, cas, kPow_one, kPow_neg_one,
            show (4 : ℂ) ^ (-1 : ℤ) - 1 = (-3 / 4 : ℂ) by norm_num]; module
        rw [hce]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hadf_mem)
          (Submodule.smul_mem _ _ (cycMod_le_sumCycLe le_rfl (self_mem_cyclic _)))
    | succ k =>
        let α : ℂ := (4 : ℂ) ^ (-((k + 2 : ℕ) : ℤ)) - 1
        have hα : α ≠ 0 := sub_ne_zero.mpr fun h => by
          have := pow4_inj (h.trans (zpow_zero 4).symm); omega
        have hfe : uF * uE * kPow (-((k + 1 : ℕ) : ℤ)) =
            α⁻¹ • (ad uF (kPow (-((k + 2 : ℕ) : ℤ)) * uE) -
              (-2 / 3 : ℂ) • kPow (-(k : ℤ)) - (2 / 3 : ℂ) • kPow (-((k + 2 : ℕ) : ℤ))) := by
          have hadf' : ad uF (kPow (-((k + 2 : ℕ) : ℤ)) * uE) =
              α • (uF * uE * kPow (-((k + 1 : ℕ) : ℤ))) +
                (-2 / 3 : ℂ) • kPow (-(k : ℤ)) + (2 / 3 : ℂ) • kPow (-((k + 2 : ℕ) : ℤ)) := by
            convert hadf using 4; push_cast; ring
          rw [hadf']
          have hcan : α • (uF * uE * kPow (-((k + 1 : ℕ) : ℤ))) +
              (-2 / 3 : ℂ) • kPow (-(k : ℤ)) + (2 / 3 : ℂ) • kPow (-((k + 2 : ℕ) : ℤ)) -
              (-2 / 3 : ℂ) • kPow (-(k : ℤ)) - (2 / 3 : ℂ) • kPow (-((k + 2 : ℕ) : ℤ)) =
              α • (uF * uE * kPow (-((k + 1 : ℕ) : ℤ))) := by abel
          rw [hcan, smul_smul, inv_mul_cancel₀ hα, one_smul]
        have hcas_exp : cas * kPow (-((k + 1 : ℕ) : ℤ)) =
            uF * uE * kPow (-((k + 1 : ℕ) : ℤ)) + (8 / 9 : ℂ) • kPow (-(k : ℤ)) +
              (2 / 9 : ℂ) • kPow (-((k + 2 : ℕ) : ℤ)) := by
          simp only [cas, add_mul, smul_mul_assoc, ← kPow_one, ← kPow_neg_one, ← kPow_add]
          congr 3 <;> (push_cast; ring)
        have hm0 : kPow (-(k : ℤ)) ∈ sumCycLe (k + 2) :=
          cycMod_le_sumCycLe (m := k) (by omega) (self_mem_cyclic _)
        have hm2 : kPow (-((k + 2 : ℕ) : ℤ)) ∈ sumCycLe (k + 2) :=
          cycMod_le_sumCycLe le_rfl (self_mem_cyclic _)
        rw [hcas_exp, hfe]
        exact Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.sub_mem _
            (Submodule.sub_mem _ hadf_mem (Submodule.smul_mem _ _ hm0))
            (Submodule.smul_mem _ _ hm2)))
          (Submodule.smul_mem _ _ hm0)) (Submodule.smul_mem _ _ hm2)
  have had_closed : ∀ u : Uq, ∀ y ∈ sumCycLe (k + 1), ad u y ∈ sumCycLe (k + 1) := fun u y hy =>
    sumCycLe_induction (fun m hm z hz => cycMod_le_sumCycLe hm (ad_mem_cyclic u hz))
      (by simp [ad_zero]) (fun _ _ h1 h2 => by rw [ad_add]; exact Submodule.add_mem _ h1 h2) hy
  have hW : cycMod k ≤ (sumCycLe (k + 1)).comap (LinearMap.mulLeft ℂ cas) :=
    cyclic_le_of_closed hcas_k
      (fun w hw => show cas * ad uE w ∈ sumCycLe (k + 1) by
        rw [← ad_uE_cas_mul]; exact had_closed uE _ hw)
      (fun w hw => show cas * ad uF w ∈ sumCycLe (k + 1) by
        rw [← ad_uF_cas_mul]; exact had_closed uF _ hw)
      (fun w hw => show cas * ad uK w ∈ sumCycLe (k + 1) by
        rw [← ad_uK_cas_mul]; exact had_closed uK _ hw)
      (fun w hw => show cas * ad uKi w ∈ sumCycLe (k + 1) by
        rw [show cas * ad uKi w = ad uKi (cas * w) by rw [ad_uKi_mul, ad_uKi_cas]]
        exact had_closed uKi _ hw)
  exact fun x hx => hW hx

private lemma sumCycLe_mono {M1 M2 : ℕ} (h : M1 ≤ M2) : sumCycLe M1 ≤ sumCycLe M2 :=
  iSup₂_le fun m hm => cycMod_le_sumCycLe (by have := Finset.mem_range.mp hm; omega)

private lemma cas_mul_sumCycLe (M : ℕ) {x : Uq} (hx : x ∈ sumCycLe M) :
    cas * x ∈ sumCycLe (M + 1) :=
  sumCycLe_induction
    (fun m hm y hy => sumCycLe_mono (Nat.succ_le_succ hm) (cas_mul_cycMod_le m y hy))
    (by simp) (fun _ _ h1 h2 => by rw [mul_add]; exact Submodule.add_mem _ h1 h2) hx

private lemma casBasisVec_mem_sumCycLe {t : ℤ × ℕ × ℤ} (ht : isLFIdx t) :
    casBasisVec t ∈ sumCycLe (idxDeg t) := by
  rcases t with ⟨w, r, b⟩
  dsimp only [isLFIdx, idxDeg, casBasisVec] at ht ⊢
  induction r with
  | zero =>
      simp only [pow_zero, one_mul, zero_add]
      split_ifs at ht ⊢ with hw
      · set d := (-b).toNat
        have hb : b = -(d : ℤ) := by omega
        rw [hb, add_zero]
        exact cycMod_le_sumCycLe le_rfl (kPow_neg_mul_uE_mem d w.toNat (by omega))
      · set j := (-b).toNat
        have hb : b = -(j : ℤ) := by omega
        rw [hb, add_comm j]
        exact cycMod_le_sumCycLe le_rfl (uF_pow_mul_kPow_neg_mem (-w).toNat j)
  | succ r ih =>
      rw [show r + 1 + (-b).toNat + (if 0 ≤ w then 0 else (-w).toNat) =
        (r + (-b).toNat + (if 0 ≤ w then 0 else (-w).toNat)) + 1 by omega]
      have hc : (if 0 ≤ w then cas ^ (r + 1) * (kPow b * uE ^ w.toNat)
          else cas ^ (r + 1) * (uF ^ (-w).toNat * kPow b)) =
          cas * (if 0 ≤ w then cas ^ r * (kPow b * uE ^ w.toNat)
            else cas ^ r * (uF ^ (-w).toNat * kPow b)) := by
        split_ifs <;> rw [pow_succ', mul_assoc]
      rw [hc]; exact cas_mul_sumCycLe _ (ih ht)

private lemma weightProj_mem_cyclic (x : Uq) :
    ∀ w : ℤ, (∑ t ∈ (casBasis.repr x).support.filter (fun t => t.1 = w),
      (casBasis.repr x t) • casBasisVec t) ∈ cyclicAdModule ℂ Uq x := by
  classical
  let supp := (casBasis.repr x).support
  let W : Finset ℤ := supp.image fun t => t.1
  let comp : ℤ → Uq := fun w =>
    ∑ t ∈ supp.filter (fun t => t.1 = w), (casBasis.repr x t) • casBasisVec t
  have hwt : ∀ w : ℤ, ad uK (comp w) = ((4 : ℂ) ^ w) • comp w := fun w => by
    simp only [comp, ad_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t ht => by
      rw [ad_smul, ad_uK_casBasis, (Finset.mem_filter.mp ht).2, smul_comm]
  have hdecomp : ∑ w ∈ W, comp w = x := by
    have h1 : ∑ w ∈ W, comp w = ∑ t ∈ supp, (casBasis.repr x t) • casBasisVec t := by
      simp only [comp]; rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr (by ext t; simp only [Finset.mem_biUnion, Finset.mem_filter, W, Finset.mem_image]; exact ⟨fun ⟨_, _, h1, _⟩ => h1, fun h => ⟨t.1, ⟨t, h, rfl⟩, h, rfl⟩⟩) fun _ _ => rfl
      · intro w1 _ w2 _ hne
        exact Finset.disjoint_left.mpr fun t h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [h1]
    have hl := casBasis.linearCombination_repr x
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl
    exact (Finset.sum_congr rfl fun t _ => by simp [casBasis]).trans hl
  have hgen : ∀ (A : Finset ℤ) (y : Uq),
      (∑ w ∈ A, comp w) = y →
      (∀ k : ℕ, (ad uK)^[k] y ∈ cyclicAdModule ℂ Uq x) →
      ∀ w ∈ A, comp w ∈ cyclicAdModule ℂ Uq x := by
    intro A; induction A using Finset.induction_on with
    | empty => simp
    | insert w0 A hw0 ih =>
        intro y hy hiter
        have hkill : ∀ w ∈ A, ((∏ v ∈ A.erase w, ((4 : ℂ) ^ w - (4 : ℂ) ^ v)) *
            ((4 : ℂ) ^ w - (4 : ℂ) ^ w0)) • comp w ∈ cyclicAdModule ℂ Uq x := by
          have hprod : ∀ (B : Finset ℤ) (z : Uq),
              (∀ k : ℕ, (ad uK)^[k] z ∈ cyclicAdModule ℂ Uq x) →
              ∃ z' : Uq, (∀ k : ℕ, (ad uK)^[k] z' ∈ cyclicAdModule ℂ Uq x) ∧
                ∀ (C : Finset ℤ) (f : ℤ → Uq), (∀ v ∈ C, ad uK (f v) = ((4 : ℂ) ^ v) • f v) →
                  z = ∑ v ∈ C, f v →
                  z' = ∑ v ∈ C, (∏ b ∈ B, ((4 : ℂ) ^ v - (4 : ℂ) ^ b)) • f v := by
            intro B; induction B using Finset.induction_on with
            | empty => exact fun z hz => ⟨z, hz, fun _ _ _ hzf => by simp [hzf]⟩
            | insert b B hb ihB =>
                intro z hz
                obtain ⟨z1, hz1, h1⟩ := ihB z hz
                refine ⟨ad uK z1 - ((4 : ℂ) ^ b) • z1, fun k => ?_, fun C f hf hzf => ?_⟩
                · rw [ad_iter_sub, ad_iter_smul, ← Function.iterate_succ_apply (ad uK) k z1]
                  exact Submodule.sub_mem _ (hz1 (k + 1)) (Submodule.smul_mem _ _ (hz1 k))
                · rw [h1 C f hf hzf, ad_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun v hv => ?_
                  rw [ad_smul, hf v hv, Finset.prod_insert hb]; module
          intro w hwA
          obtain ⟨z', hz', hzf⟩ := hprod (insert w0 (A.erase w)) y hiter
          have hmem := hz' 0
          rw [Function.iterate_zero_apply, hzf (insert w0 A) comp (fun v _ => hwt v) hy.symm]
            at hmem
          have hsingle : ∑ v ∈ insert w0 A,
              (∏ b ∈ insert w0 (A.erase w), ((4 : ℂ) ^ v - (4 : ℂ) ^ b)) • comp v =
              (∏ b ∈ insert w0 (A.erase w), ((4 : ℂ) ^ w - (4 : ℂ) ^ b)) • comp w := by
            refine Finset.sum_eq_single w (fun v hv hvw => ?_)
              (fun hnw => absurd (Finset.mem_insert_of_mem hwA) hnw)
            have hvb : v ∈ insert w0 (A.erase w) := by
              rcases Finset.mem_insert.mp hv with rfl | hvA
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvw, hvA⟩)
            have hp0 : ∏ b ∈ insert w0 (A.erase w), ((4 : ℂ) ^ v - (4 : ℂ) ^ b) = 0 :=
              Finset.prod_eq_zero hvb (sub_self _)
            rw [hp0, zero_smul]
          rwa [hsingle, Finset.prod_insert (fun h => hw0 (Finset.mem_of_mem_erase h)),
            mul_comm] at hmem
        have hA : ∀ w ∈ A, comp w ∈ cyclicAdModule ℂ Uq x := fun w hwA => by
          have hm := hkill w hwA
          have hc1 : ∏ v ∈ A.erase w, ((4 : ℂ) ^ w - (4 : ℂ) ^ v) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun v hv => sub_ne_zero.mpr fun he =>
              (Finset.ne_of_mem_erase hv).symm (pow4_inj he)
          have hc2 : (4 : ℂ) ^ w - (4 : ℂ) ^ w0 ≠ 0 :=
            sub_ne_zero.mpr fun he => hw0 (pow4_inj he ▸ hwA)
          have hc := mul_ne_zero hc1 hc2
          have hm' := Submodule.smul_mem _ ((∏ v ∈ A.erase w, ((4 : ℂ) ^ w - (4 : ℂ) ^ v)) *
            ((4 : ℂ) ^ w - (4 : ℂ) ^ w0))⁻¹ hm
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hm'
        have hw0_mem : comp w0 ∈ cyclicAdModule ℂ Uq x := by
          have h1 : comp w0 = y - ∑ w ∈ A, comp w :=
            eq_sub_of_add_eq (by rwa [← Finset.sum_insert hw0])
          rw [h1]; exact Submodule.sub_mem _ (hiter 0) (Submodule.sum_mem _ hA)
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwA
        · exact hw0_mem
        · exact hA w hwA
  have hiter_x : ∀ k : ℕ, (ad uK)^[k] x ∈ cyclicAdModule ℂ Uq x := fun k => by
    induction k with
    | zero => exact self_mem_cyclic x
    | succ k ihk => rw [Function.iterate_succ_apply']; exact ad_mem_cyclic uK ihk
  intro w
  by_cases hw : w ∈ W
  · exact hgen W x hdecomp hiter_x w hw
  · have hemp : supp.filter (fun t => t.1 = w) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun t ht he => hw (he ▸ Finset.mem_image_of_mem _ ht)
    simp [supp, hemp]

private lemma localFinite_subset_sumCyc {x : Uq} (hx : x ∈ locallyFinitePart ℂ Uq) :
    x ∈ ⨆ m : ℕ, cycMod m := by
  classical
  have hsupp : ∀ t ∈ (casBasis.repr x).support, isLFIdx t := by
    intro t0 ht0
    let w := t0.1
    let S := (casBasis.repr x).support.filter fun t => t.1 = w
    have ht0S : t0 ∈ S := Finset.mem_filter.mpr ⟨ht0, rfl⟩
    let xw := ∑ t ∈ S, (casBasis.repr x t) • casBasisVec t
    have hxw_mem : xw ∈ cyclicAdModule ℂ Uq x := weightProj_mem_cyclic x w
    have hxw_fin : xw ∈ locallyFinitePart ℂ Uq :=
      localFinite_of_le hx (cyclic_le_of_closed hxw_mem
        (fun _ => ad_mem_cyclic uE) (fun _ => ad_mem_cyclic uF)
        (fun _ => ad_mem_cyclic uK) (fun _ => ad_mem_cyclic uKi))
    have hxw_wt : ad uK xw = ((4 : ℂ) ^ w) • xw := by
      simp only [xw, ad_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t ht => by
        rw [ad_smul, ad_uK_casBasis, (Finset.mem_filter.mp ht).2, smul_comm]
    rcases t0 with ⟨w0, r0, b0⟩
    have hw0 : w0 = w := rfl
    dsimp only [isLFIdx]
    split_ifs with hw
    · obtain ⟨s, hs⟩ := exists_adE_nilp hxw_fin hxw_wt
      have hlin : ∀ (k : ℕ), (ad uE)^[k] xw =
          ∑ t ∈ S, ((casBasis.repr x t) *
            ∏ j ∈ Finset.range k, ((4 : ℂ) ^ (-t.2.2) - (4 : ℂ) ^ ((w.toNat + j : ℕ) : ℤ))) •
            casBasisVec (w + (k : ℤ), t.2.1, t.2.2) := by
        intro k
        have hiter_single : ∀ (r : ℕ) (b : ℤ),
            (ad uE)^[k] (casBasisVec (w, r, b)) =
              (∏ j ∈ Finset.range k, ((4 : ℂ) ^ (-b) - (4 : ℂ) ^ ((w.toNat + j : ℕ) : ℤ))) •
                casBasisVec (w + (k : ℤ), r, b) := fun r b => by
          have hwk : 0 ≤ w + (k : ℤ) := by omega
          have hto : (w + (k : ℤ)).toNat = w.toNat + k := by omega
          have hcas : ∀ (m : ℕ) (u : Uq), (ad uE)^[m] (cas ^ r * u) = cas ^ r * (ad uE)^[m] u :=
            fun m u => by induction m with
              | zero => rfl
              | succ m ihm => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                  ihm, ad_uE_cas_pow_mul]
          dsimp only [casBasisVec]
          rw [if_pos hw, if_pos hwk, hto, hcas, ad_uE_iter_kPow_mul_uE_pow, mul_smul_comm]
        dsimp only [xw]; rw [ad_iter_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        rcases t with ⟨wt, rt, bt⟩
        have hwt_eq : wt = w := (Finset.mem_filter.mp ht).2
        subst hwt_eq; rw [ad_iter_smul, hiter_single, smul_smul]
      rw [hlin s] at hs
      have hcoord := congr_arg (fun u => casBasis.repr u (w + (s : ℤ), r0, b0)) hs
      simp only [map_zero, Finsupp.zero_apply, map_sum, map_smul, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
      have hsingle : ∑ t ∈ S, casBasis.repr x t *
          (∏ j ∈ Finset.range s, ((4 : ℂ) ^ (-t.2.2) - (4 : ℂ) ^ ((w.toNat + j : ℕ) : ℤ))) *
          (casBasis.repr (casBasisVec (w + (s : ℤ), t.2.1, t.2.2))) (w + (s : ℤ), r0, b0) =
          casBasis.repr x (w, r0, b0) *
            ∏ j ∈ Finset.range s, ((4 : ℂ) ^ (-b0) - (4 : ℂ) ^ ((w.toNat + j : ℕ) : ℤ)) := by
        refine (Finset.sum_eq_single (w, r0, b0) (fun t ht hne => ?_)
          (fun hns => absurd ht0S hns)).trans ?_
        · rcases t with ⟨wt, rt, bt⟩
          have hwt_eq : wt = w := (Finset.mem_filter.mp ht).2; subst hwt_eq
          have hne' : (w + (s : ℤ), rt, bt) ≠ (w + (s : ℤ), r0, b0) := fun he =>
            hne (Prod.ext rfl (Prod.ext (Prod.mk.inj (Prod.mk.inj he).2).1
              (Prod.mk.inj (Prod.mk.inj he).2).2))
          rw [show casBasisVec (w + (s : ℤ), rt, bt) = casBasis (w + (s : ℤ), rt, bt) by
            simp [casBasis], Module.Basis.repr_self, Finsupp.single_eq_of_ne hne'.symm, mul_zero]
        · rw [show casBasisVec (w + (s : ℤ), r0, b0) = casBasis (w + (s : ℤ), r0, b0) by
            simp [casBasis], Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
      rw [hsingle] at hcoord
      have hprod0 := (mul_eq_zero.mp hcoord).resolve_left (Finsupp.mem_support_iff.mp ht0)
      obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod0
      have := pow4_inj (sub_eq_zero.mp hj); omega
    · obtain ⟨s, hs⟩ := exists_adF_nilp hxw_fin hxw_wt
      have hlin : ∀ (k : ℕ), (ad uF)^[k] xw =
          ∑ t ∈ S, ((casBasis.repr x t) *
            ∏ j ∈ Finset.range k, (1 - (4 : ℂ) ^ (-(t.2.2 + (j : ℤ))))) •
            casBasisVec (w - (k : ℤ), t.2.1, t.2.2 + (k : ℤ)) := by
        intro k
        have hiter_single : ∀ (r : ℕ) (b : ℤ),
            (ad uF)^[k] (casBasisVec (w, r, b)) =
              (∏ j ∈ Finset.range k, (1 - (4 : ℂ) ^ (-(b + (j : ℤ))))) •
                casBasisVec (w - (k : ℤ), r, b + (k : ℤ)) := fun r b => by
          have hwk : ¬ 0 ≤ w - (k : ℤ) := by omega
          have hto : (-(w - (k : ℤ))).toNat = (-w).toNat + k := by omega
          have hcas : ∀ (m : ℕ) (u : Uq), (ad uF)^[m] (cas ^ r * u) = cas ^ r * (ad uF)^[m] u :=
            fun m u => by induction m with
              | zero => rfl
              | succ m ihm => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                  ihm, ad_uF_cas_pow_mul]
          dsimp only [casBasisVec]
          rw [if_neg hw, if_neg hwk, hto, hcas, ad_uF_iter_uF_pow_mul_kPow, mul_smul_comm]
        dsimp only [xw]; rw [ad_iter_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        rcases t with ⟨wt, rt, bt⟩
        have hwt_eq : wt = w := (Finset.mem_filter.mp ht).2
        subst hwt_eq; rw [ad_iter_smul, hiter_single, smul_smul]
      rw [hlin s] at hs
      have hcoord := congr_arg (fun u => casBasis.repr u (w - (s : ℤ), r0, b0 + (s : ℤ))) hs
      simp only [map_zero, Finsupp.zero_apply, map_sum, map_smul, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
      have hsingle : ∑ t ∈ S, casBasis.repr x t *
          (∏ j ∈ Finset.range s, (1 - (4 : ℂ) ^ (-(t.2.2 + (j : ℤ))))) *
          (casBasis.repr (casBasisVec (w - (s : ℤ), t.2.1, t.2.2 + (s : ℤ))))
            (w - (s : ℤ), r0, b0 + (s : ℤ)) =
          casBasis.repr x (w, r0, b0) *
            ∏ j ∈ Finset.range s, (1 - (4 : ℂ) ^ (-(b0 + (j : ℤ)))) := by
        refine (Finset.sum_eq_single (w, r0, b0) (fun t ht hne => ?_)
          (fun hns => absurd ht0S hns)).trans ?_
        · rcases t with ⟨wt, rt, bt⟩
          have hwt_eq : wt = w := (Finset.mem_filter.mp ht).2; subst hwt_eq
          have hne' : (w - (s : ℤ), rt, bt + (s : ℤ)) ≠ (w - (s : ℤ), r0, b0 + (s : ℤ)) :=
            fun he => hne (by
              have h1 : rt = r0 := (Prod.mk.inj (Prod.mk.inj he).2).1
              have h2 : bt + (s : ℤ) = b0 + (s : ℤ) := (Prod.mk.inj (Prod.mk.inj he).2).2
              have h3 : bt = b0 := by linarith
              exact Prod.ext rfl (Prod.ext h1 h3))
          rw [show casBasisVec (w - (s : ℤ), rt, bt + (s : ℤ)) =
            casBasis (w - (s : ℤ), rt, bt + (s : ℤ)) by simp [casBasis],
            Module.Basis.repr_self, Finsupp.single_eq_of_ne hne'.symm, mul_zero]
        · rw [show casBasisVec (w - (s : ℤ), r0, b0 + (s : ℤ)) =
            casBasis (w - (s : ℤ), r0, b0 + (s : ℤ)) by simp [casBasis],
            Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
      rw [hsingle] at hcoord
      have hprod0 := (mul_eq_zero.mp hcoord).resolve_left (Finsupp.mem_support_iff.mp ht0)
      obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod0
      have := pow4_inj ((zpow_zero (4 : ℂ)).trans (sub_eq_zero.mp hj)); omega
  have hrepr : x = ∑ t ∈ (casBasis.repr x).support, (casBasis.repr x t) • casBasisVec t := by
    have hl := (casBasis.linearCombination_repr x).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl
    exact hl.trans (Finset.sum_congr rfl fun t _ => by simp [casBasis])
  rw [hrepr]
  refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ ?_
  have hle : sumCycLe (idxDeg t) ≤ ⨆ m : ℕ, cycMod m :=
    iSup₂_le fun m _ => le_iSup cycMod m
  exact hle (casBasisVec_mem_sumCycLe (hsupp t ht))

private lemma card_lfIdx_le (M : ℕ) :
    ∃ F : Finset (ℤ × ℕ × ℤ),
      (∀ t ∈ F, isLFIdx t ∧ idxDeg t ≤ M) ∧
      F.card = ∑ m ∈ Finset.range (M + 1), (m + 1) ^ 2 := by
  classical
  let mapIdx : ℤ × ℕ × ℕ → ℤ × ℕ × ℤ := fun ⟨w, r, j⟩ =>
    if 0 ≤ w then (w, r, -(w + (j : ℤ))) else (w, r, -(j : ℤ))
  have hinj : Function.Injective mapIdx := by
    rintro ⟨w1, r1, j1⟩ ⟨w2, r2, j2⟩ h
    dsimp only [mapIdx] at h
    split_ifs at h with h1 h2 h2 <;> simp only [Prod.mk.injEq] at h
    · rcases h with ⟨rfl, rfl, h3⟩
      have hj : (j1 : ℤ) = (j2 : ℤ) := by linarith
      exact Prod.ext rfl (Prod.ext rfl (Int.ofNat.inj hj))
    · rcases h with ⟨rfl, _, _⟩; exact absurd h1 h2
    · rcases h with ⟨rfl, _, _⟩; exact absurd h2 h1
    · rcases h with ⟨rfl, rfl, h3⟩
      have hj : (j1 : ℤ) = (j2 : ℤ) := by linarith
      exact Prod.ext rfl (Prod.ext rfl (Int.ofNat.inj hj))
  let layer : ℕ → Finset (ℤ × ℕ × ℕ) := fun m =>
    (Finset.Icc (-(m : ℤ)) (m : ℤ)).biUnion fun w =>
      (Finset.range (m - w.natAbs + 1)).image fun r => (w, r, m - w.natAbs - r)
  have hlayer_card : ∀ m : ℕ, (layer m).card = (m + 1) ^ 2 := fun m => by
    rw [Finset.card_biUnion (fun w1 _ w2 _ hne => Finset.disjoint_left.mpr fun p h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, he⟩
      exact hne (Prod.mk.inj he).1.symm)]
    have hc : ∀ w ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        ((Finset.range (m - w.natAbs + 1)).image fun r => (w, r, m - w.natAbs - r)).card =
          m + 1 - w.natAbs := fun w hw => by
      have hinj' : Function.Injective (fun r : ℕ => (w, r, m - w.natAbs - r)) :=
        fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1
      rw [Finset.card_image_of_injective _ hinj', Finset.card_range]
      have := Finset.mem_Icc.mp hw; omega
    rw [Finset.sum_congr rfl hc]
    clear hc
    induction m with
    | zero => simp
    | succ k ih =>
        have hsplit : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
            insert (-((k + 1 : ℕ) : ℤ))
              (insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
          ext w; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have h1 : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by rw [Int.natAbs_neg, Int.natAbs_natCast]
        have h2 : ((k + 1 : ℕ) : ℤ).natAbs = k + 1 := Int.natAbs_natCast (k + 1)
        rw [h1, h2]
        have hsum : ∑ x ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (k + 1 + 1 - x.natAbs) =
            ∑ x ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), ((k + 1 - x.natAbs) + 1) :=
          Finset.sum_congr rfl fun x hx => by have := Finset.mem_Icc.mp hx; omega
        rw [hsum, Finset.sum_add_distrib, ih, Finset.sum_const, Int.card_Icc]
        have hcardI : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
        rw [hcardI]; simp; ring
  have hlayer_deg : ∀ m p, p ∈ layer m → p.2.1 + p.2.2 + p.1.natAbs = m := by
    intro m _ hp
    rcases Finset.mem_biUnion.mp hp with ⟨w, hw, hp'⟩
    rcases Finset.mem_image.mp hp' with ⟨r, hr, rfl⟩
    have hwa : w.natAbs ≤ m := by rcases Finset.mem_Icc.mp hw with ⟨_, _⟩; omega
    have hrm : r < m - w.natAbs + 1 := Finset.mem_range.mp hr
    dsimp only; omega
  let G : Finset (ℤ × ℕ × ℕ) := (Finset.range (M + 1)).biUnion layer
  have hGcard : G.card = ∑ m ∈ Finset.range (M + 1), (m + 1) ^ 2 := by
    rw [Finset.card_biUnion (fun m1 _ m2 _ hne => Finset.disjoint_left.mpr fun p h1 h2 =>
      hne ((hlayer_deg m1 p h1).symm.trans (hlayer_deg m2 p h2)))]
    exact Finset.sum_congr rfl fun m _ => hlayer_card m
  refine ⟨G.image mapIdx, ?_, by rw [Finset.card_image_of_injective _ hinj, hGcard]⟩
  rintro _ ht
  rcases Finset.mem_image.mp ht with ⟨⟨w, r, j⟩, hg, rfl⟩
  rcases Finset.mem_biUnion.mp hg with ⟨m, hm, hl⟩
  have hdeg := hlayer_deg m (w, r, j) hl
  have hmM : m ≤ M := by have := Finset.mem_range.mp hm; omega
  dsimp only [mapIdx, isLFIdx, idxDeg]
  dsimp only at hdeg
  by_cases hw : 0 ≤ w
  · have hwa : (w.natAbs : ℤ) = w := Int.natAbs_of_nonneg hw
    have hnb : (-(-(w + (j : ℤ)))).toNat = w.natAbs + j := by
      have : -(-(w + (j : ℤ))) = ((w.natAbs + j : ℕ) : ℤ) := by rw [neg_neg, Nat.cast_add, hwa]
      rw [this]; exact Int.toNat_natCast _
    simp only [if_pos hw]
    refine ⟨by linarith, ?_⟩
    rw [hnb]; omega
  · have hwa : (w.natAbs : ℤ) = -w := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hw)
    have hnw : (-w).toNat = w.natAbs := by rw [← hwa]; exact Int.toNat_natCast _
    simp only [if_neg hw]
    refine ⟨by linarith, ?_⟩
    rw [neg_neg, Int.toNat_natCast, hnw]; omega

private lemma sumCycLe_zero : sumCycLe 0 = cycMod 0 := by simp [sumCycLe]
private lemma sumCycLe_succ (M : ℕ) : sumCycLe (M + 1) = sumCycLe M ⊔ cycMod (M + 1) := by
  apply le_antisymm
  · refine iSup₂_le fun m hm => ?_
    rcases Nat.of_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) with h | rfl
    · exact le_sup_of_le_left (cycMod_le_sumCycLe h)
    · exact le_sup_right
  · exact sup_le (sumCycLe_mono (Nat.le_succ M)) (cycMod_le_sumCycLe le_rfl)

private lemma cycMod_iSupIndep : iSupIndep cycMod := by
  have hfin_sum : ∀ M : ℕ, Module.Finite ℂ (sumCycLe M) := fun M => by
    induction M with
    | zero =>
        have : sumCycLe 0 = cycMod 0 := by simp [sumCycLe]
        rw [this]; exact kPow_neg_localFinite 0
    | succ M ih =>
        rw [sumCycLe_succ]
        have := ih; have : Module.Finite ℂ (cycMod (M + 1)) := kPow_neg_localFinite (M + 1)
        exact inferInstance
  have hfr_le : ∀ M : ℕ, Module.finrank ℂ (sumCycLe M) ≤
      ∑ m ∈ Finset.range (M + 1), Module.finrank ℂ (cycMod m) := fun M => by
    induction M with
    | zero => rw [sumCycLe_zero, Finset.sum_range_one]
    | succ M ih =>
        have := hfin_sum M
        have : Module.Finite ℂ (cycMod (M + 1)) := kPow_neg_localFinite (M + 1)
        rw [sumCycLe_succ, Finset.sum_range_succ]
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq (sumCycLe M) (cycMod (M + 1))
        omega
  have hfr_ge : ∀ M : ℕ, ∑ m ∈ Finset.range (M + 1), (m + 1) ^ 2 ≤
      Module.finrank ℂ (sumCycLe M) := fun M => by
    obtain ⟨F, hF, hcard⟩ := card_lfIdx_le M
    have hmem : ∀ t : F, casBasisVec t.1 ∈ sumCycLe M := fun ⟨t, ht⟩ =>
      sumCycLe_mono (hF t ht).2 (casBasisVec_mem_sumCycLe (hF t ht).1)
    have hli : LinearIndependent ℂ (fun t : F => (⟨casBasisVec t.1, hmem t⟩ : sumCycLe M)) :=
      LinearIndependent.of_comp (sumCycLe M).subtype
        (casBasis_linearIndependent.comp Subtype.val Subtype.val_injective)
    have := hfin_sum M
    have := hli.fintype_card_le_finrank
    simpa [Fintype.card_coe, hcard] using this
  have hfr_eq : ∀ M : ℕ, Module.finrank ℂ (sumCycLe M) =
      ∑ m ∈ Finset.range (M + 1), (m + 1) ^ 2 ∧
      Module.finrank ℂ (cycMod M) = (M + 1) ^ 2 := fun M => by
    have hsum_le : ∑ m ∈ Finset.range (M + 1), Module.finrank ℂ (cycMod m) ≤
        ∑ m ∈ Finset.range (M + 1), (m + 1) ^ 2 :=
      Finset.sum_le_sum fun m _ => finrank_cycMod_le m
    have hge := hfr_ge M
    have hle := hfr_le M
    have heq1 : Module.finrank ℂ (sumCycLe M) = ∑ m ∈ Finset.range (M + 1), (m + 1) ^ 2 :=
      le_antisymm (hle.trans hsum_le) hge
    have heq2 : ∑ m ∈ Finset.range (M + 1), Module.finrank ℂ (cycMod m) =
        ∑ m ∈ Finset.range (M + 1), (m + 1) ^ 2 :=
      le_antisymm hsum_le (heq1 ▸ hle)
    have hall : ∀ m ∈ Finset.range (M + 1), Module.finrank ℂ (cycMod m) = (m + 1) ^ 2 := by
      by_contra hne; push Not at hne; rcases hne with ⟨m0, hm0, hne0⟩
      have hlt : ∑ m ∈ Finset.range (M + 1), Module.finrank ℂ (cycMod m) <
          ∑ m ∈ Finset.range (M + 1), (m + 1) ^ 2 :=
        Finset.sum_lt_sum (fun m _ => finrank_cycMod_le m)
          ⟨m0, hm0, lt_of_le_of_ne (finrank_cycMod_le m0) hne0⟩
      omega
    exact ⟨heq1, hall M (Finset.mem_range.mpr (by omega))⟩
  have hdisj_prefix : ∀ M : ℕ, Disjoint (cycMod (M + 1)) (sumCycLe M) := fun M => by
    have := hfin_sum M
    have : Module.Finite ℂ (cycMod (M + 1)) := kPow_neg_localFinite (M + 1)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (cycMod (M + 1)) (sumCycLe M)
    have hsup : cycMod (M + 1) ⊔ sumCycLe M = sumCycLe (M + 1) := by
      rw [sup_comm, sumCycLe_succ]
    rw [hsup, (hfr_eq (M + 1)).1, (hfr_eq (M + 1)).2, (hfr_eq M).1, Finset.sum_range_succ] at hadd
    have : Module.Finite ℂ ↥(cycMod (M + 1) ⊓ sumCycLe M) :=
      submodule_finite_of_le (hfin_sum M) inf_le_right
    have hinf0 : Module.finrank ℂ ↥(cycMod (M + 1) ⊓ sumCycLe M) = 0 := by omega
    rw [disjoint_iff]
    exact Submodule.finrank_eq_zero.mp hinf0
  rw [iSupIndep_def]
  intro m
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro x ⟨hxm, hxrest⟩
  obtain ⟨s, hsx⟩ : ∃ s : Finset ℕ, m ∉ s ∧ x ∈ ⨆ i ∈ s, cycMod i := by
    have hmem : x ∈ ⨆ i : {i : ℕ // i ≠ m}, cycMod i.1 := by simpa [iSup_subtype] using hxrest
    exact Submodule.iSup_induction (fun i : {i : ℕ // i ≠ m} => cycMod i.1)
      (motive := fun y => ∃ s : Finset ℕ, m ∉ s ∧ y ∈ ⨆ i ∈ s, cycMod i) hmem
      (fun ⟨i, hi⟩ y hy => ⟨{i}, by simpa using hi.symm, by simpa using hy⟩)
      ⟨∅, by simp, by simp⟩
      (fun y1 y2 ⟨s1, h1, hy1⟩ ⟨s2, h2, hy2⟩ =>
        ⟨s1 ∪ s2, by simp [h1, h2], Submodule.add_mem _
          ((biSup_mono (Finset.subset_union_left (s₁ := s1) (s₂ := s2)) :
            (⨆ i ∈ s1, cycMod i) ≤ _) hy1)
          ((biSup_mono (Finset.subset_union_right (s₁ := s1) (s₂ := s2)) :
            (⨆ i ∈ s2, cycMod i) ≤ _) hy2)⟩)
  rcases hsx with ⟨hms, hsx⟩
  let N := (insert m s).max' (Finset.insert_nonempty m s)
  have hzero : ∀ K : ℕ, ∀ (t : Finset ℕ), (∀ i ∈ t, i ≤ K) → m ∉ t →
      ∀ y, y ∈ cycMod m → y ∈ (⨆ i ∈ t, cycMod i) → y = 0 := by
    intro K; induction K with
    | zero =>
        intro t ht hmt y hym hyt
        have hsub : t = ∅ ∨ t = {0} := by
          by_cases h0 : 0 ∈ t
          · right; ext i; exact ⟨fun hi => Finset.mem_singleton.mpr (Nat.eq_zero_of_le_zero (ht i hi)),
              fun hi => (Finset.mem_singleton.mp hi) ▸ h0⟩
          · left; ext i; simp only [Finset.notMem_empty, iff_false]
            exact fun hi => h0 (Nat.eq_zero_of_le_zero (ht i hi) ▸ hi)
        rcases hsub with rfl | rfl
        · simpa using hyt
        · have hmpos : 0 < m := Nat.pos_of_ne_zero fun h0 => hmt (by simp [h0])
          obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
          have hy0 : y ∈ sumCycLe k := cycMod_le_sumCycLe (Nat.zero_le k) (by simpa using hyt)
          exact Submodule.disjoint_def.mp (hdisj_prefix k) y hym hy0
    | succ K ih =>
        intro t ht hmt y hym hyt
        by_cases hKm : m = K + 1
        · subst hKm
          have hle : (⨆ i ∈ t, cycMod i) ≤ sumCycLe K :=
            iSup₂_le fun i hi => cycMod_le_sumCycLe (by have := ht i hi; have : i ≠ K + 1 := fun h => hmt (h ▸ hi); omega)
          exact Submodule.disjoint_def.mp (hdisj_prefix K) y hym (hle hyt)
        · by_cases hKt : K + 1 ∈ t
          · have hsplit : (⨆ i ∈ t, cycMod i) = cycMod (K + 1) ⊔ ⨆ i ∈ t.erase (K + 1), cycMod i := by
              exact le_antisymm (iSup₂_le fun i hi => by
                by_cases hik : i = K + 1
                · subst hik; exact le_sup_left
                · exact le_sup_of_le_right (le_biSup cycMod (Finset.mem_erase.mpr ⟨hik, hi⟩)))
                (sup_le (le_biSup cycMod hKt) (iSup₂_le fun i hi =>
                  le_biSup cycMod (Finset.mem_of_mem_erase hi)))
            rw [hsplit] at hyt
            obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hyt
            have hmle : m ≤ K ∨ K + 1 < m := by omega
            rcases hmle with hmK | hmgt
            · have hu_in : u ∈ sumCycLe K := by
                have : u = (u + v) - v := by abel
                rw [this]
                refine Submodule.sub_mem _ (cycMod_le_sumCycLe hmK hym) ?_
                exact (iSup₂_le fun i hi => cycMod_le_sumCycLe (by
                  have h1 := ht i (Finset.mem_of_mem_erase hi)
                  have h2 := Finset.ne_of_mem_erase hi; omega)) hv
              have hu0 : u = 0 := Submodule.disjoint_def.mp (hdisj_prefix K) u hu hu_in
              rw [hu0, zero_add] at hym ⊢
              exact ih (t.erase (K + 1)) (fun i hi => by
                have h1 := ht i (Finset.mem_of_mem_erase hi)
                have h2 := Finset.ne_of_mem_erase hi; omega)
                (fun h => hmt (Finset.mem_of_mem_erase h)) v hym hv
            · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
              have hle : u + v ∈ sumCycLe k := Submodule.add_mem _
                (cycMod_le_sumCycLe (by omega) hu)
                ((iSup₂_le fun i hi => cycMod_le_sumCycLe (by
                  have := ht i (Finset.mem_of_mem_erase hi); omega)) hv)
              exact Submodule.disjoint_def.mp (hdisj_prefix k) (u + v) hym hle
          · exact ih t (fun i hi => by
              have h1 := ht i hi; have h2 : i ≠ K + 1 := fun h => hKt (h ▸ hi); omega)
              hmt y hym hyt
  exact hzero N s (fun i hi => Finset.le_max' _ i (Finset.mem_insert_of_mem hi)) hms x hxm hsx

private lemma sl2_peterWeyl : HasPeterWeylDecomposition sl2Gen (peterWeylWeights sl2Datum) := by
  let R := peterWeylWeights sl2Datum
  let toNatEquiv : R ≃ ℕ :=
    { toFun := fun μ => (μ.1 0).toNat
      invFun := fun m => ⟨fun _ => (m : ℤ), (mem_peterWeyl_sl2 _).mpr (Int.natCast_nonneg m)⟩
      left_inv := fun ⟨μ, hμ⟩ => Subtype.ext (funext fun i => by
        rw [Subsingleton.elim i 0]; exact Int.toNat_of_nonneg ((mem_peterWeyl_sl2 μ).mp hμ))
      right_inv := fun m => Int.toNat_natCast m }
  have hmod_eq : ∀ μ : R, cyclicAdModule ℂ Uq (sl2Gen.K (-μ.1)) = cycMod (toNatEquiv μ) :=
    fun ⟨μ, hμ⟩ => by
      have h0 := (mem_peterWeyl_sl2 μ).mp hμ
      change cyclicAdModule ℂ Uq (kPow (-(μ 0))) = cyclicAdModule ℂ Uq (kPow (-(((μ 0).toNat : ℤ))))
      rw [Int.toNat_of_nonneg h0]
  have hsup_eq : (⨆ μ ∈ R, cyclicAdModule ℂ Uq (sl2Gen.K (-μ))) = ⨆ m : ℕ, cycMod m :=
    le_antisymm (iSup₂_le fun μ hμ => (hmod_eq ⟨μ, hμ⟩).le.trans (le_iSup cycMod _))
      (iSup_le fun m => by
        let μ := toNatEquiv.symm m
        have hm : cyclicAdModule ℂ Uq (sl2Gen.K (-μ.1)) = cycMod m := by
          simpa [μ] using hmod_eq μ
        exact hm.symm.le.trans (le_biSup (fun ν => cyclicAdModule ℂ Uq (sl2Gen.K (-ν))) μ.2))
  refine ⟨fun x => ?_, ?_⟩
  · rw [hsup_eq]
    refine ⟨localFinite_subset_sumCyc, fun hx => ?_⟩
    exact Submodule.iSup_induction cycMod (motive := fun y => y ∈ locallyFinitePart ℂ Uq) hx
      (fun m y hy => localFinite_of_le (kPow_neg_localFinite m)
        (cyclic_le_of_closed hy (fun _ => ad_mem_cyclic uE) (fun _ => ad_mem_cyclic uF)
          (fun _ => ad_mem_cyclic uK) (fun _ => ad_mem_cyclic uKi)))
      (localFinite_of_le (kPow_neg_localFinite 0) (by
        rintro _ ⟨u, rfl⟩; change ad u 0 ∈ _; rw [ad_zero]; exact Submodule.zero_mem _))
      (fun y1 y2 h1 h2 => by
        have : Module.Finite ℂ (cyclicAdModule ℂ Uq y1) := h1
        have : Module.Finite ℂ (cyclicAdModule ℂ Uq y2) := h2
        refine localFinite_of_le (W := cyclicAdModule ℂ Uq y1 ⊔ cyclicAdModule ℂ Uq y2)
          inferInstance ?_
        rintro _ ⟨u, rfl⟩
        change ad u (y1 + y2) ∈ _; rw [ad_add]
        exact Submodule.mem_sup.mpr ⟨ad u y1, ⟨u, rfl⟩, ad u y2, ⟨u, rfl⟩, rfl⟩)
  · have : (fun μ : R => cyclicAdModule ℂ Uq (sl2Gen.K (-μ.1))) = cycMod ∘ toNatEquiv :=
      funext hmod_eq
    rw [this]
    exact cycMod_iSupIndep.comp toNatEquiv.injective

/-! ### 6. Lusztig braid group operator `T_0` and failure of invariance of `ad(U_2(sl_2))(K_{-α_0})` -/

private noncomputable def lusztigFwd : Uq →ₐ[ℂ] Uq :=
  uqLift (-(uF * uK)) (-(uKi * uE)) uKi uK uKi_mul_uK uK_mul_uKi
    (by
      rw [uq_mul_neg, uq_neg_mul, uq_smul_neg, neg_inj]
      calc uKi * (uF * uK) * uK = (uKi * uF) * uK * uK := by simp [mul_assoc]
        _ = (4 : ℂ) • (uF * uK) := by
          rw [uKi_mul_uF, smul_mul_assoc, smul_mul_assoc, mul_assoc uF uKi uK, uKi_mul_uK, mul_one])
    (by
      rw [uq_mul_neg, uq_neg_mul, uq_smul_neg, neg_inj]
      calc uKi * (uKi * uE) * uK = uKi * (uKi * (uE * uK)) := by simp [mul_assoc]
        _ = (1 / 4 : ℂ) • (uKi * uE) := by
          rw [uE_mul_uK, mul_smul_comm, mul_smul_comm, ← mul_assoc uKi uK, uKi_mul_uK, one_mul])
    (by
      rw [uq_neg_mul_neg, uq_neg_mul_neg]
      have h1 : uF * uK * (uKi * uE) = uF * uE := by
        rw [show uF * uK * (uKi * uE) = uF * (uK * uKi) * uE by simp [mul_assoc], uK_mul_uKi,
          mul_one]
      have h2 : uKi * uE * (uF * uK) = uE * uF := by
        rw [show uKi * uE * (uF * uK) = uKi * (uE * uF) * uK by simp [mul_assoc], uE_mul_uF]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
          mul_assoc, uKi_mul_uK]
        rw [show uKi * (uF * (uE * uK)) = (uKi * uF) * (uE * uK) by simp [mul_assoc],
          uKi_mul_uF, uE_mul_uK, smul_mul_assoc, mul_smul_comm, smul_smul]
        norm_num
        rw [show uF * uKi * (uK * uE) = uF * (uKi * uK) * uE by simp only [mul_assoc],
          uKi_mul_uK, mul_one]
      rw [h1, h2, ← neg_sub, uE_mul_uF_sub, ← uq_smul_neg, neg_sub])

private noncomputable def lusztigInv : Uq →ₐ[ℂ] Uq :=
  uqLift (-(uKi * uF)) (-(uE * uK)) uKi uK uKi_mul_uK uK_mul_uKi
    (by
      rw [uq_mul_neg, uq_neg_mul, uq_smul_neg, neg_inj]
      have hconj : uKi * uF * uK = (4 : ℂ) • uF := by
        rw [uKi_mul_uF, smul_mul_assoc, mul_assoc uF, uKi_mul_uK, mul_one]
      rw [show uKi * (uKi * uF) * uK = uKi * (uKi * uF * uK) by simp only [mul_assoc],
        hconj, mul_smul_comm])
    (by
      rw [uq_mul_neg, uq_neg_mul, uq_smul_neg, neg_inj]
      have hconj : uKi * uE * uK = (1 / 4 : ℂ) • uE := by
        rw [mul_assoc uKi, uE_mul_uK, mul_smul_comm, ← mul_assoc uKi, uKi_mul_uK, one_mul]
      rw [show uKi * (uE * uK) * uK = (uKi * uE * uK) * uK by simp only [mul_assoc],
        hconj, smul_mul_assoc])
    (by
      rw [uq_neg_mul_neg, uq_neg_mul_neg]
      have h1 : uKi * uF * (uE * uK) = uF * uE := by
        rw [uKi_mul_uF, uE_mul_uK, smul_mul_assoc, mul_smul_comm, smul_smul]
        norm_num
        rw [show uF * uKi * (uK * uE) = uF * (uKi * uK) * uE by simp only [mul_assoc],
          uKi_mul_uK, mul_one]
      have h2 : uE * uK * (uKi * uF) = uE * uF := by
        rw [show uE * uK * (uKi * uF) = uE * (uK * uKi) * uF by simp only [mul_assoc],
          uK_mul_uKi, mul_one]
      rw [h1, h2, ← neg_sub, uE_mul_uF_sub, ← uq_smul_neg, neg_sub])

private noncomputable def lusztigT : Uq ≃ₐ[ℂ] Uq :=
  AlgEquiv.ofAlgHom lusztigFwd lusztigInv
    (uq_algHom_ext
      (by simp only [AlgHom.comp_apply, AlgHom.id_apply, lusztigFwd, lusztigInv, map_neg, map_mul,
            uqLift_uE, uqLift_uF, uqLift_uKi, uq_mul_neg, neg_neg, ← mul_assoc, uK_mul_uKi,
            one_mul])
      (by simp only [AlgHom.comp_apply, AlgHom.id_apply, lusztigFwd, lusztigInv, map_neg, map_mul,
            uqLift_uE, uqLift_uF, uqLift_uK, uq_neg_mul, neg_neg, mul_assoc, uK_mul_uKi, mul_one])
      (by simp [lusztigFwd, lusztigInv, uqLift_uK, uqLift_uKi])
      (by simp [lusztigFwd, lusztigInv, uqLift_uK, uqLift_uKi]))
    (uq_algHom_ext
      (by simp only [AlgHom.comp_apply, AlgHom.id_apply, lusztigFwd, lusztigInv, map_neg, map_mul,
            uqLift_uE, uqLift_uF, uqLift_uK, uq_neg_mul, neg_neg, mul_assoc, uK_mul_uKi, mul_one])
      (by simp only [AlgHom.comp_apply, AlgHom.id_apply, lusztigFwd, lusztigInv, map_neg, map_mul,
            uqLift_uE, uqLift_uF, uqLift_uKi, uq_mul_neg, neg_neg, ← mul_assoc, uK_mul_uKi,
            one_mul])
      (by simp [lusztigFwd, lusztigInv, uqLift_uK, uqLift_uKi])
      (by simp [lusztigFwd, lusztigInv, uqLift_uK, uqLift_uKi]))

private lemma lusztigT_isBraid : IsLusztigBraidOperator sl2Gen 0 lusztigT := by
  refine ⟨fun μ => ?_, ?_, ?_, fun j h => absurd (Subsingleton.elim j 0) h,
    fun j h => absurd (Subsingleton.elim j 0) h⟩
  · have hrefl : (simpleReflection sl2Datum 0 μ) 0 = -(μ 0) := by
      simp [simpleReflection, corootPair_sl2, simpleRoot]; ring
    change lusztigFwd (kPow (μ 0)) = kPow ((simpleReflection sl2Datum 0 μ) 0)
    rw [hrefl]
    let uInv : Uqˣ := ⟨uKi, uK, uKi_mul_uK, uK_mul_uKi⟩
    have hpow : ∀ b : ℤ, ((uInv ^ b : Uqˣ) : Uq) = kPow (-b) := fun b => by
      have : uInv = uKUnit⁻¹ := Units.ext rfl
      rw [this, inv_zpow', kPow]
    exact (map_kPow lusztigFwd uInv (uqLift_uK _ _ _ _ _ _ _ _ _)
      (uqLift_uKi _ _ _ _ _ _ _ _ _) (μ 0)).trans (hpow (μ 0))
  · simpa [lusztigT, lusztigFwd, sl2Gen, simpleRoot, kPow_one] using
      uqLift_uE (-(uF * uK)) (-(uKi * uE)) uKi uK uKi_mul_uK uK_mul_uKi _ _ _
  · simpa [lusztigT, lusztigFwd, sl2Gen, simpleRoot, kPow_neg_one] using
      uqLift_uF (-(uF * uK)) (-(uKi * uE)) uKi uK uKi_mul_uK uK_mul_uKi _ _ _

private lemma uK_not_locallyFinite : uK ∉ locallyFinitePart ℂ Uq := by
  intro hfin
  have hwt : ad uK uK = ((4 : ℂ) ^ (0 : ℤ)) • uK := by
    simp [ad_uK, mul_assoc, uK_mul_uKi]
  obtain ⟨s, hs⟩ := exists_adE_nilp hfin hwt
  have hiter := ad_uE_iter_kPow_mul_uE_pow 1 0 s
  simp only [kPow_one, pow_zero, mul_one, zero_add] at hiter
  rw [hiter] at hs
  have hc : ∏ j ∈ Finset.range s, ((4 : ℂ) ^ (-1 : ℤ) - (4 : ℂ) ^ (j : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr fun he => by
      have := pow4_inj he; omega
  have hke : pbwMon (0, 1, s) = 0 := by
    simpa [pbwMon, kPow_one] using (smul_eq_zero.mp hs).resolve_left hc
  exact pbw_linearIndependent.ne_zero (0, 1, s) hke

end Mo476796

end Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476796.main) := by
  intro hmain
  have hinv := hmain 1 Nat.one_pos Mo476796.sl2Datum ℂ Mo476796.q2 Mo476796.q2_not_isOfFinOrder
    Mo476796.Uq Mo476796.sl2Gen Mo476796.sl2_isDJ Mo476796.sl2_peterWeyl 0 Mo476796.lusztigT
    Mo476796.lusztigT_isBraid (OMA.S_mo_476796.simpleRoot 0)
    ((Mo476796.mem_peterWeyl_sl2 _).mpr (by simp [OMA.S_mo_476796.simpleRoot]))
    (Mo476796.sl2Gen.K (-OMA.S_mo_476796.simpleRoot 0)) (Mo476796.self_mem_cyclic _)
  have hT : Mo476796.lusztigT (Mo476796.sl2Gen.K (-OMA.S_mo_476796.simpleRoot 0)) = Mo476796.uK := by
    change Mo476796.lusztigFwd (Mo476796.kPow (-1)) = Mo476796.uK
    rw [Mo476796.kPow_neg_one]; exact Mo476796.uqLift_uKi _ _ _ _ _ _ _ _ _
  rw [hT] at hinv
  have hfin : Mo476796.uK ∈ OMA.S_mo_476796.locallyFinitePart ℂ Mo476796.Uq :=
    (Mo476796.sl2_peterWeyl.1 Mo476796.uK).mpr
      (le_biSup (fun μ => OMA.S_mo_476796.cyclicAdModule ℂ Mo476796.Uq (Mo476796.sl2Gen.K (-μ)))
        ((Mo476796.mem_peterWeyl_sl2 _).mpr (by simp [OMA.S_mo_476796.simpleRoot])) hinv)
  exact Mo476796.uK_not_locallyFinite hfin
