import OMAStatements.S_mo_52643
import Mathlib

namespace OMA.S_mo_52643.Proof

private noncomputable def mkSpin3 (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) : Spin3 :=
  let q : Quaternion ℝ := ⟨a, b, c, d⟩
  ⟨q, by rw [Quaternion.normSq_def']; exact h⟩

private noncomputable def qi : Spin3 := mkSpin3 0 1 0 0 (by norm_num)
private noncomputable def qj : Spin3 := mkSpin3 0 0 1 0 (by norm_num)

private lemma qi_pow_four : qi ^ 4 = 1 := by
  simp only [show (4 : ℕ) = 3 + 1 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
    show (2 : ℕ) = 1 + 1 from rfl, pow_succ, pow_zero, one_mul]
  apply Subtype.ext
  change qi.1 * qi.1 * qi.1 * qi.1 = (⟨1, 0, 0, 0⟩ : Quaternion ℝ)
  ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [qi, mkSpin3]

private lemma qj_mul_qj : qj * qj = qi ^ 2 := by
  rw [pow_two]
  apply Subtype.ext
  change qj.1 * qj.1 = qi.1 * qi.1
  ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [qi, qj, mkSpin3]

private lemma qi_mul_qj : qi * qj = qj * qi ^ 3 := by
  simp only [show (3 : ℕ) = 2 + 1 from rfl, show (2 : ℕ) = 1 + 1 from rfl,
    pow_succ, pow_zero, one_mul]
  apply Subtype.ext
  change qi.1 * qj.1 = qj.1 * (qi.1 * qi.1 * qi.1)
  ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [qi, qj, mkSpin3]

private lemma qi_pow_mod_four (n : ℕ) : qi ^ (n % 4) = qi ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, qi_pow_four, one_pow, one_mul]

private lemma qi_pow_mul_qj (n : ℕ) : qi ^ n * qj = qj * qi ^ (3 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, qi_mul_qj, mul_assoc, ← pow_add]
    congr 1
    ring_nf

private noncomputable def qLiftFun : QuaternionGroup 2 → Spin3
  | QuaternionGroup.a i => qi ^ i.val
  | QuaternionGroup.xa i => qj * qi ^ i.val

private lemma zmod4_val_sub (a b : ZMod 4) : (a - b).val = (a.val + 3 * b.val) % 4 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod4_val_two_add_sub (a b : ZMod 4) :
    (2 + a - b).val = (2 + a.val + 3 * b.val) % 4 := by
  fin_cases a <;> fin_cases b <;> decide

private noncomputable def qLift : QuaternionGroup 2 →* Spin3 where
  toFun := qLiftFun
  map_one' := by
    change qi ^ (0 : ZMod 4).val = 1
    simp
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j
    · rw [QuaternionGroup.a_mul_a]
      change qi ^ (i + j).val = qi ^ i.val * qi ^ j.val
      rw [ZMod.val_add, qi_pow_mod_four, pow_add]
    · rw [QuaternionGroup.a_mul_xa]
      change qj * qi ^ (j - i).val = qi ^ i.val * (qj * qi ^ j.val)
      rw [zmod4_val_sub, qi_pow_mod_four, ← mul_assoc, qi_pow_mul_qj, mul_assoc, ← pow_add,
        add_comm j.val]
    · rw [QuaternionGroup.xa_mul_a]
      change qj * qi ^ (i + j).val = qj * qi ^ i.val * qi ^ j.val
      rw [ZMod.val_add, qi_pow_mod_four, pow_add, mul_assoc]
    · rw [QuaternionGroup.xa_mul_xa]
      change qi ^ ((2 : ZMod 4) + j - i).val = qj * qi ^ i.val * (qj * qi ^ j.val)
      rw [zmod4_val_two_add_sub, qi_pow_mod_four]
      calc qi ^ (2 + j.val + 3 * i.val)
          = qi ^ 2 * qi ^ (3 * i.val) * qi ^ j.val := by rw [← pow_add, ← pow_add]; congr 1; omega
        _ = qj * qj * qi ^ (3 * i.val) * qi ^ j.val := by rw [qj_mul_qj]
        _ = qj * (qj * qi ^ (3 * i.val)) * qi ^ j.val := by simp [mul_assoc]
        _ = qj * (qi ^ i.val * qj) * qi ^ j.val := by rw [qi_pow_mul_qj]
        _ = qj * qi ^ i.val * (qj * qi ^ j.val) := by simp [mul_assoc]

private abbrev K4 : Type := Multiplicative (ZMod 2 × ZMod 2)

private def sign2 (z : ZMod 2) : ℝ :=
  if z = 0 then 1 else -1

private lemma sign2_zero : sign2 0 = 1 := by
  simp [sign2]

private lemma sign2_one : sign2 1 = -1 := by
  simp [sign2]

private lemma sign2_mul_self (z : ZMod 2) : sign2 z * sign2 z = 1 := by
  fin_cases z
  · change sign2 0 * sign2 0 = 1; simp [sign2_zero]
  · change sign2 1 * sign2 1 = 1; simp [sign2_one]

private lemma sign2_add (a b : ZMod 2) : sign2 (a + b) = sign2 a * sign2 b := by
  fin_cases a <;> fin_cases b
  · change sign2 (0 + 0) = sign2 0 * sign2 0; simp [sign2_zero]
  · change sign2 (0 + 1) = sign2 0 * sign2 1; simp [sign2_zero, sign2_one]
  · change sign2 (1 + 0) = sign2 1 * sign2 0; simp [sign2_zero, sign2_one]
  · change sign2 (1 + 1) = sign2 1 * sign2 1
    rw [show (1 : ZMod 2) + 1 = 0 by decide]; simp [sign2_zero, sign2_one]

private def k4DiagVec (g : K4) : Fin 3 → ℝ
  | 0 => sign2 g.toAdd.2
  | 1 => sign2 g.toAdd.1
  | 2 => sign2 (g.toAdd.1 + g.toAdd.2)

private def k4DiagMat (g : K4) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (k4DiagVec g)

private noncomputable def k4ToSO3 : K4 →* Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun g :=
    ⟨k4DiagMat g, by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      constructor
      · simp only [k4DiagMat, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
        rw [← Matrix.diagonal_one]
        congr 1
        funext k
        fin_cases k <;> exact sign2_mul_self _
      · simp only [k4DiagMat, Matrix.det_diagonal, Fin.prod_univ_three, k4DiagVec, sign2_add]
        have h1 := sign2_mul_self g.toAdd.1
        have h2 := sign2_mul_self g.toAdd.2
        calc sign2 g.toAdd.2 * sign2 g.toAdd.1 * (sign2 g.toAdd.1 * sign2 g.toAdd.2)
            = (sign2 g.toAdd.1 * sign2 g.toAdd.1) * (sign2 g.toAdd.2 * sign2 g.toAdd.2) := by ring
          _ = 1 := by rw [h1, h2, mul_one]⟩
  map_one' := by
    apply Subtype.ext
    change Matrix.diagonal (k4DiagVec 1) = 1
    rw [← Matrix.diagonal_one]
    congr 1
    funext k
    fin_cases k <;> simp [k4DiagVec, sign2_zero]
  map_mul' x y := by
    apply Subtype.ext
    change Matrix.diagonal (k4DiagVec (x * y)) =
      Matrix.diagonal (k4DiagVec x) * Matrix.diagonal (k4DiagVec y)
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    fin_cases k
    · change sign2 (x.toAdd.2 + y.toAdd.2) = sign2 x.toAdd.2 * sign2 y.toAdd.2
      exact sign2_add _ _
    · change sign2 (x.toAdd.1 + y.toAdd.1) = sign2 x.toAdd.1 * sign2 y.toAdd.1
      exact sign2_add _ _
    · change sign2 ((x.toAdd.1 + y.toAdd.1) + (x.toAdd.2 + y.toAdd.2)) =
        sign2 (x.toAdd.1 + x.toAdd.2) * sign2 (y.toAdd.1 + y.toAdd.2)
      rw [add_add_add_comm, sign2_add]

private def q8ToK4 : QuaternionGroup 2 →* K4 where
  toFun
    | QuaternionGroup.a i => Multiplicative.ofAdd ((i.val : ZMod 2), 0)
    | QuaternionGroup.xa i => Multiplicative.ofAdd ((i.val : ZMod 2), 1)
  map_one' := rfl
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;>
      fin_cases i <;> fin_cases j <;>
      decide

private def d8ToK4 : DihedralGroup 4 →* K4 where
  toFun
    | DihedralGroup.r i => Multiplicative.ofAdd ((i.val : ZMod 2), 0)
    | DihedralGroup.sr i => Multiplicative.ofAdd ((i.val : ZMod 2), 1)
  map_one' := rfl
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;>
      fin_cases i <;> fin_cases j <;>
      decide

private noncomputable def ρ₁ : QuaternionGroup 2 →* Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  k4ToSO3.comp q8ToK4

private noncomputable def ρ₂ : DihedralGroup 4 →* Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  k4ToSO3.comp d8ToK4

private def bijQ8D8 : QuaternionGroup 2 ≃ DihedralGroup 4 where
  toFun
    | QuaternionGroup.a i => DihedralGroup.r i
    | QuaternionGroup.xa i => DihedralGroup.sr i
  invFun
    | DihedralGroup.r i => QuaternionGroup.a i
    | DihedralGroup.sr i => QuaternionGroup.xa i
  left_inv x := by rcases x with i | i <;> rfl
  right_inv x := by rcases x with i | i <;> rfl

private lemma spin3Cover_qi : spin3Cover qi = k4ToSO3 (Multiplicative.ofAdd (1, 0)) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin3Cover, spin3Matrix, qi, mkSpin3, k4ToSO3, k4DiagMat, k4DiagVec,
      sign2_zero, sign2_one]

private lemma spin3Cover_qj : spin3Cover qj = k4ToSO3 (Multiplicative.ofAdd (0, 1)) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin3Cover, spin3Matrix, qj, mkSpin3, k4ToSO3, k4DiagMat, k4DiagVec,
      sign2_zero, sign2_one]

private lemma lift_ρ₁ : spin3Cover.comp qLift = ρ₁ := by
  ext x : 1
  change spin3Cover (qLiftFun x) = k4ToSO3 (q8ToK4 x)
  rcases x with i | i
  · change spin3Cover (qi ^ i.val) = k4ToSO3 (Multiplicative.ofAdd ((i.val : ZMod 2), 0))
    rw [map_pow, spin3Cover_qi, ← map_pow]
    congr 1
    fin_cases i <;> decide
  · change spin3Cover (qj * qi ^ i.val) = k4ToSO3 (Multiplicative.ofAdd ((i.val : ZMod 2), 1))
    rw [map_mul, map_pow, spin3Cover_qj, spin3Cover_qi, ← map_pow, ← map_mul]
    congr 1
    fin_cases i <;> decide

private lemma trace_pow_eq (g : QuaternionGroup 2) (k : ℕ) :
    Matrix.trace (ρ₁ (g ^ k) : Matrix (Fin 3) (Fin 3) ℝ) =
    Matrix.trace (ρ₂ ((bijQ8D8 g) ^ k) : Matrix (Fin 3) (Fin 3) ℝ) := by
  have h1 : ρ₂ (bijQ8D8 g) = ρ₁ g := by
    rcases g with i | i <;> fin_cases i <;> rfl
  rw [map_pow, map_pow, h1]

private lemma not_lift_ρ₂ : ¬ ∃ φ₂ : DihedralGroup 4 →* Spin3, spin3Cover.comp φ₂ = ρ₂ := by
  rintro ⟨φ₂, hcomp⟩
  let s : DihedralGroup 4 := DihedralGroup.sr 0
  have hs2 : s * s = 1 := by decide
  have hq2 : (φ₂ s).1 * (φ₂ s).1 = 1 := by
    have hmul : φ₂ s * φ₂ s = 1 := by
      rw [← map_mul, hs2, map_one]
    exact congrArg Subtype.val hmul
  have hcov : (spin3Cover (φ₂ s)).1 = (ρ₂ s).1 :=
    congrArg Subtype.val (DFunLike.congr_fun hcomp s)
  have hnorm : (φ₂ s).1.re ^ 2 + (φ₂ s).1.imI ^ 2 + (φ₂ s).1.imJ ^ 2 + (φ₂ s).1.imK ^ 2 = 1 := by
    have h := (φ₂ s).2
    rw [Quaternion.normSq_def'] at h
    exact h
  have h00 : (φ₂ s).1.re ^ 2 + (φ₂ s).1.imI ^ 2 - (φ₂ s).1.imJ ^ 2 - (φ₂ s).1.imK ^ 2 = -1 := by
    have h := congrFun (congrFun hcov 0) 0
    simpa [spin3Cover, spin3Matrix, ρ₂, k4ToSO3, d8ToK4, k4DiagMat, k4DiagVec,
      sign2_zero, sign2_one, s] using h
  have h11 : (φ₂ s).1.re ^ 2 - (φ₂ s).1.imI ^ 2 + (φ₂ s).1.imJ ^ 2 - (φ₂ s).1.imK ^ 2 = 1 := by
    have h := congrFun (congrFun hcov 1) 1
    simpa [spin3Cover, spin3Matrix, ρ₂, k4ToSO3, d8ToK4, k4DiagMat, k4DiagVec,
      sign2_zero, sign2_one, s] using h
  have hre : ((φ₂ s).1 * (φ₂ s).1).re = 1 := by
    rw [hq2]; rfl
  simp only [Quaternion.re_mul] at hre
  nlinarith [sq_nonneg (φ₂ s).1.re, sq_nonneg (φ₂ s).1.imI, sq_nonneg (φ₂ s).1.imK]

end OMA.S_mo_52643.Proof

theorem OMA.solution : type_of% @OMA.S_mo_52643.main :=
  ⟨QuaternionGroup 2, DihedralGroup 4, inferInstance, inferInstance,
    inferInstance, inferInstance,
    OMA.S_mo_52643.Proof.bijQ8D8,
    OMA.S_mo_52643.Proof.ρ₁,
    OMA.S_mo_52643.Proof.ρ₂,
    OMA.S_mo_52643.Proof.trace_pow_eq,
    ⟨OMA.S_mo_52643.Proof.qLift, OMA.S_mo_52643.Proof.lift_ρ₁⟩,
    OMA.S_mo_52643.Proof.not_lift_ρ₂⟩
