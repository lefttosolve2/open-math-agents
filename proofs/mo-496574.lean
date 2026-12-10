import OMAStatements.S_mo_496574

namespace OMA.M4

open scoped TensorProduct
open OMA.S_mo_496574

private abbrev qs : Type := ℤ × List Bool
private abbrev H0 : Type := qs →₀ ℚ

private def qBit (b : Bool) : ℚ := if b then 3 else 2

private lemma qZ (b : Bool) : qBit b ≠ 0 := by
  cases b <;> norm_num [qBit]

private def chi : List Bool → ℤ → ℚ
  | [], _ => 1
  | b :: w, k => (qBit b) ^ (-k) * chi w k

private lemma qU (k : ℤ) : chi [] k = 1 := rfl

private lemma zi : ∀ w : List Bool, chi w 0 = 1
  | [] => rfl
  | b :: w => by simp [chi, zi w]

private lemma zj : ∀ (w₁ w₂ : List Bool) (k : ℤ),
    chi (w₁ ++ w₂) k = chi w₁ k * chi w₂ k
  | [], _, _ => by simp [chi]
  | b :: w₁, w₂, k => by simp [chi, zj w₁ w₂ k, mul_assoc]

private lemma zq : ∀ (w : List Bool) (k₁ k₂ : ℤ),
    chi w (k₁ + k₂) = chi w k₁ * chi w k₂
  | [], _, _ => by simp [chi]
  | b :: w, k₁, k₂ => by
    simp only [chi, neg_add, zpow_add₀ (qZ b), zq w k₁ k₂]
    ring

private noncomputable def qz (p₁ p₂ : qs) : H0 :=
  Finsupp.single (p₁.1 + p₂.1, p₁.2 ++ p₂.2) (chi p₁.2 p₂.1)

private noncomputable def qh : H0 →ₗ[ℚ] H0 →ₗ[ℚ] H0 :=
  Finsupp.linearCombination ℚ (fun p₁ =>
    Finsupp.linearCombination ℚ (fun p₂ => qz p₁ p₂))

private lemma qj (p₁ p₂ : qs) (c₁ c₂ : ℚ) :
    qh (Finsupp.single p₁ c₁) (Finsupp.single p₂ c₂) =
      (c₁ * c₂) • qz p₁ p₂ := by
  simp [qh, mul_smul]

private lemma qJ (a : H0) :
    qh (Finsupp.single ((0 : ℤ), ([] : List Bool)) 1) a = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p c => simp [qj, qz, qU, Finsupp.smul_single]

private lemma qR (a : H0) :
    qh a (Finsupp.single ((0 : ℤ), ([] : List Bool)) 1) = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p c => simp [qj, qz, zi, Finsupp.smul_single]

private lemma zk (a b c : H0) :
    qh (qh a b) c = qh a (qh b c) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p₁ c₁ =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single p₂ c₂ =>
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | single p₃ c₃ =>
        have hL : qh (Finsupp.single p₁ c₁) (Finsupp.single p₂ c₂) =
            Finsupp.single (p₁.1 + p₂.1, p₁.2 ++ p₂.2) (c₁ * c₂ * chi p₁.2 p₂.1) := by
          simp [qj, qz, Finsupp.smul_single]
        have hR : qh (Finsupp.single p₂ c₂) (Finsupp.single p₃ c₃) =
            Finsupp.single (p₂.1 + p₃.1, p₂.2 ++ p₃.2) (c₂ * c₃ * chi p₂.2 p₃.1) := by
          simp [qj, qz, Finsupp.smul_single]
        rw [hL, hR, qj, qj]
        simp only [qz, Finsupp.smul_single]
        rw [add_assoc, List.append_assoc, zj, zq]
        congr 1
        ring

/-- Wrapper around `qs →₀ ℚ` carrying the twisted Hopf algebra structure of
`ℚ[g, g⁻¹]⟨x, y⟩ / (gx = 2xg, gy = 3yg)`, avoiding any collision with `Finsupp`'s pointwise
multiplication and coalgebra instances. -/
private structure H : Type where
  toFinsupp : H0

private lemma H.ext {a b : H} (h : a.toFinsupp = b.toFinsupp) : a = b := by
  cases a; cases b; cases h; rfl

private noncomputable instance instRingH : Ring H where
  add a b := ⟨a.toFinsupp + b.toFinsupp⟩
  zero := ⟨0⟩
  neg a := ⟨-a.toFinsupp⟩
  sub a b := ⟨a.toFinsupp - b.toFinsupp⟩
  nsmul n a := ⟨n • a.toFinsupp⟩
  zsmul n a := ⟨n • a.toFinsupp⟩
  mul a b := ⟨qh a.toFinsupp b.toFinsupp⟩
  one := ⟨Finsupp.single (0, []) 1⟩
  add_assoc a b c := by apply H.ext; exact add_assoc _ _ _
  zero_add a := by apply H.ext; exact zero_add _
  add_zero a := by apply H.ext; exact add_zero _
  add_comm a b := by apply H.ext; exact add_comm _ _
  neg_add_cancel a := by apply H.ext; exact neg_add_cancel _
  sub_eq_add_neg a b := by apply H.ext; exact sub_eq_add_neg _ _
  nsmul_zero a := by apply H.ext; exact zero_smul ℕ _
  nsmul_succ n a := by apply H.ext; exact succ_nsmul _ _
  zsmul_zero' a := by apply H.ext; exact zero_smul ℤ _
  zsmul_succ' n a := by apply H.ext; exact SubNegMonoid.zsmul_succ' n a.toFinsupp
  zsmul_neg' n a := by apply H.ext; exact SubNegMonoid.zsmul_neg' n a.toFinsupp
  left_distrib a b c := by apply H.ext; exact map_add (qh a.toFinsupp) _ _
  right_distrib a b c := by
    apply H.ext
    change qh (a.toFinsupp + b.toFinsupp) c.toFinsupp =
      qh a.toFinsupp c.toFinsupp + qh b.toFinsupp c.toFinsupp
    rw [map_add, LinearMap.add_apply]
  zero_mul a := by apply H.ext; change qh 0 a.toFinsupp = 0; simp
  mul_zero a := by apply H.ext; exact map_zero (qh a.toFinsupp)
  mul_assoc a b c := by apply H.ext; exact zk _ _ _
  one_mul a := by apply H.ext; exact qJ _
  mul_one a := by apply H.ext; exact qR _

private noncomputable instance instAlgebraH : Algebra ℚ H where
  smul q a := ⟨q • a.toFinsupp⟩
  algebraMap :=
    { toFun := fun q => ⟨Finsupp.single (0, []) q⟩
      map_one' := rfl
      map_mul' := fun q₁ q₂ => by
        apply H.ext
        change Finsupp.single ((0 : ℤ), ([] : List Bool)) (q₁ * q₂) =
          qh (Finsupp.single (0, []) q₁) (Finsupp.single (0, []) q₂)
        simp [qj, qz, qU, Finsupp.smul_single]
      map_zero' := by
        apply H.ext
        change Finsupp.single ((0 : ℤ), ([] : List Bool)) (0 : ℚ) = 0
        simp
      map_add' := fun q₁ q₂ => by
        apply H.ext
        change Finsupp.single ((0 : ℤ), ([] : List Bool)) (q₁ + q₂) =
          Finsupp.single (0, []) q₁ + Finsupp.single (0, []) q₂
        exact Finsupp.single_add _ _ _ }
  commutes' := fun q a => by
    apply H.ext
    change qh (Finsupp.single (0, []) q) a.toFinsupp =
      qh a.toFinsupp (Finsupp.single (0, []) q)
    have hq : Finsupp.single ((0 : ℤ), ([] : List Bool)) q =
        q • Finsupp.single ((0 : ℤ), ([] : List Bool)) 1 := by
      simp [Finsupp.smul_single]
    rw [hq, map_smul, LinearMap.smul_apply, map_smul, qJ, qR]
  smul_def' := fun q a => by
    apply H.ext
    change q • a.toFinsupp = qh (Finsupp.single (0, []) q) a.toFinsupp
    have hq : Finsupp.single ((0 : ℤ), ([] : List Bool)) q =
        q • Finsupp.single ((0 : ℤ), ([] : List Bool)) 1 := by
      simp [Finsupp.smul_single]
    rw [hq, map_smul, LinearMap.smul_apply, qJ]

private noncomputable def bElem (k : ℤ) (w : List Bool) : H :=
  ⟨Finsupp.single (k, w) 1⟩

private noncomputable def zn : H →ₗ[ℚ] H0 where
  toFun := H.toFinsupp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def liftH {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (v : qs → M) : H →ₗ[ℚ] M :=
  (Finsupp.linearCombination ℚ v).comp zn

private lemma qS {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (v : qs → M) (k : ℤ) (w : List Bool) :
    liftH v (bElem k w) = v (k, w) := by
  change Finsupp.linearCombination ℚ v (Finsupp.single (k, w) 1) = v (k, w)
  simp

private lemma H.induction {P : H → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : ℚ) x, P x → P (c • x))
    (hbasis : ∀ (k : ℤ) (w : List Bool), P (bElem k w)) :
    ∀ a : H, P a := by
  rintro ⟨f⟩
  induction f using Finsupp.induction_linear with
  | zero => exact h0
  | add x y hx hy => exact hadd ⟨x⟩ ⟨y⟩ hx hy
  | single p c =>
    have heq : (⟨Finsupp.single p c⟩ : H) = c • bElem p.1 p.2 := by
      apply H.ext
      change Finsupp.single p c = c • Finsupp.single (p.1, p.2) 1
      simp [Finsupp.smul_single]
    rw [heq]
    exact hsmul c _ (hbasis p.1 p.2)

private def z2 (u : qs) (h : H) : ℚ := h.toFinsupp u

private lemma z1 (u : qs) (h₁ h₂ : H) :
    z2 u (h₁ + h₂) = z2 u h₁ + z2 u h₂ :=
  Finsupp.add_apply h₁.toFinsupp h₂.toFinsupp u

private lemma qT (u : qs) (q : ℚ) (h : H) :
    z2 u (q • h) = q * z2 u h :=
  Finsupp.smul_apply q h.toFinsupp u

private lemma qP (u : qs) (k : ℤ) (w : List Bool) :
    z2 u (bElem k w) = if (k, w) = u then 1 else 0 :=
  Finsupp.single_apply

private lemma z7 (u : qs) :
    z2 u 1 = if ((0 : ℤ), ([] : List Bool)) = u then 1 else 0 :=
  qP u 0 []

private noncomputable def gPow (k : ℤ) : H := bElem k []
private noncomputable def gElem : H := gPow 1
private noncomputable def q0 : H := gPow (-1)
private noncomputable def xBit (b : Bool) : H := bElem 0 [b]
private noncomputable def xElem : H := xBit false
private noncomputable def yElem : H := xBit true

private lemma qG (k₁ k₂ : ℤ) (w₁ w₂ : List Bool) :
    bElem k₁ w₁ * bElem k₂ w₂ = chi w₁ k₂ • bElem (k₁ + k₂) (w₁ ++ w₂) := by
  apply H.ext
  change qh (Finsupp.single (k₁, w₁) 1) (Finsupp.single (k₂, w₂) 1) =
    chi w₁ k₂ • Finsupp.single (k₁ + k₂, w₁ ++ w₂) 1
  simp [qj, qz, Finsupp.smul_single]

private lemma qE : gPow 0 = 1 := rfl

private lemma qt (k₁ k₂ : ℤ) : gPow k₁ * gPow k₂ = gPow (k₁ + k₂) := by
  simp [gPow, qG, qU]

private lemma z4 (k₁ k₂ : ℤ) (w : List Bool) :
    gPow k₁ * bElem k₂ w = bElem (k₁ + k₂) w := by
  simp [gPow, qG, qU]

private lemma zf (b : Bool) (w : List Bool) :
    xBit b * bElem 0 w = bElem 0 (b :: w) := by
  simp [xBit, qG, zi]

private lemma qw (b : Bool) (k : ℤ) :
    xBit b * gPow k = (qBit b) ^ (-k) • (gPow k * xBit b) := by
  simp [xBit, gPow, qG, chi]

private lemma qi : gElem * q0 = 1 := by
  rw [gElem, q0, qt]; simp [qE]

private lemma qp : q0 * gElem = 1 := by
  rw [gElem, q0, qt]; simp [qE]

private lemma qk (P : H → Prop)
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (q : ℚ) a, P a → P (q • a))
    (h1 : P 1) (hmul : ∀ a b, P a → P b → P (a * b))
    (hg : P gElem) (hgi : P q0) (hx : P xElem) (hy : P yElem) :
    ∀ a : H, P a := by
  have hgPow : ∀ k : ℤ, P (gPow k) := by
    intro k
    induction k using Int.induction_on with
    | zero => exact h1
    | succ n ih =>
      have : gPow (↑n + 1) = gPow ↑n * gElem := (qt ↑n 1).symm
      rw [this]; exact hmul _ _ ih hg
    | pred n ih =>
      have : gPow (-↑n - 1) = gPow (-↑n) * q0 := by
        rw [q0, qt]; rfl
      rw [this]; exact hmul _ _ ih hgi
  have hb0 : ∀ w : List Bool, P (bElem 0 w) := by
    intro w
    induction w with
    | nil => exact h1
    | cons b w ih =>
      rw [← zf b w]
      refine hmul _ _ ?_ ih
      cases b
      · exact hx
      · exact hy
  exact H.induction h0 hadd hsmul (fun k w => by
    have : bElem k w = gPow k * bElem 0 w := by rw [z4, add_zero]
    rw [this]
    exact hmul _ _ (hgPow k) (hb0 w))

private lemma qN {A : Type*} [Semiring A] [Algebra ℚ A]
    {f₁ f₂ : H →ₐ[ℚ] A}
    (hg : f₁ gElem = f₂ gElem) (hgi : f₁ q0 = f₂ q0)
    (hx : f₁ xElem = f₂ xElem) (hy : f₁ yElem = f₂ yElem) :
    f₁ = f₂ := by
  apply AlgHom.ext
  exact qk (fun a => f₁ a = f₂ a)
    (by simp) (fun _ _ ha hb => by simp [ha, hb])
    (fun q _ ha => by simp [ha]) (by simp)
    (fun _ _ ha hb => by simp [ha, hb]) hg hgi hx hy

private noncomputable def q5 : List Bool → H ⊗[ℚ] H
  | [] => 1
  | b :: w => (xBit b ⊗ₜ[ℚ] (1 : H) + gElem ⊗ₜ[ℚ] xBit b) * q5 w

private lemma qX : ∀ w₁ w₂ : List Bool,
    q5 (w₁ ++ w₂) = q5 w₁ * q5 w₂
  | [], w₂ => by simp [q5]
  | b :: w₁, w₂ => by simp [q5, qX w₁ w₂, mul_assoc]

private lemma z6 (w : List Bool) (k : ℤ) :
    q5 w * (gPow k ⊗ₜ[ℚ] gPow k) =
      chi w k • ((gPow k ⊗ₜ[ℚ] gPow k) * q5 w) := by
  induction w with
  | nil => simp [q5, qU]
  | cons b w ih =>
    have hstep : (xBit b ⊗ₜ[ℚ] (1 : H) + gElem ⊗ₜ[ℚ] xBit b) * (gPow k ⊗ₜ[ℚ] gPow k) =
        (qBit b) ^ (-k) • ((gPow k ⊗ₜ[ℚ] gPow k) *
          (xBit b ⊗ₜ[ℚ] (1 : H) + gElem ⊗ₜ[ℚ] xBit b)) := by
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        qw, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]
      have hgcomm : gElem * gPow k = gPow k * gElem := by
        rw [gElem, qt, qt, add_comm]
      rw [hgcomm]
    calc q5 (b :: w) * (gPow k ⊗ₜ[ℚ] gPow k)
        = (xBit b ⊗ₜ[ℚ] (1 : H) + gElem ⊗ₜ[ℚ] xBit b) *
            (q5 w * (gPow k ⊗ₜ[ℚ] gPow k)) := by simp [q5, mul_assoc]
      _ = chi w k • (((xBit b ⊗ₜ[ℚ] (1 : H) + gElem ⊗ₜ[ℚ] xBit b) *
            (gPow k ⊗ₜ[ℚ] gPow k)) * q5 w) := by
          rw [ih, mul_smul_comm, mul_assoc]
      _ = chi (b :: w) k • ((gPow k ⊗ₜ[ℚ] gPow k) * q5 (b :: w)) := by
          rw [hstep, smul_mul_assoc, smul_smul, mul_comm (chi w k)]
          simp only [q5, chi, mul_assoc]

private noncomputable def qH : H →ₗ[ℚ] H ⊗[ℚ] H :=
  liftH (fun p => (gPow p.1 ⊗ₜ[ℚ] gPow p.1) * q5 p.2)

private lemma qu (k : ℤ) (w : List Bool) :
    qH (bElem k w) = (gPow k ⊗ₜ[ℚ] gPow k) * q5 w :=
  qS _ k w

private lemma zo : qH 1 = 1 := by
  change qH (bElem 0 []) = 1
  rw [qu, qE, q5, mul_one]
  rfl

private lemma zp (a b : H) : qH (a * b) = qH a * qH b := by
  induction a using H.induction with
  | h0 => simp
  | hadd x y hx hy => simp [add_mul, hx, hy]
  | hsmul q x hx => simp [hx]
  | hbasis k₁ w₁ =>
    induction b using H.induction with
    | h0 => simp
    | hadd x y hx hy => simp [mul_add, hx, hy]
    | hsmul q x hx => simp [hx]
    | hbasis k₂ w₂ =>
      rw [qG, map_smul, qu, qu, qu,
        qX, ← qt, ← Algebra.TensorProduct.tmul_mul_tmul]
      calc chi w₁ k₂ •
            ((gPow k₁ ⊗ₜ[ℚ] gPow k₁) * (gPow k₂ ⊗ₜ[ℚ] gPow k₂) *
              (q5 w₁ * q5 w₂))
          = (gPow k₁ ⊗ₜ[ℚ] gPow k₁) *
              (chi w₁ k₂ • ((gPow k₂ ⊗ₜ[ℚ] gPow k₂) * q5 w₁)) *
              q5 w₂ := by
            simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = (gPow k₁ ⊗ₜ[ℚ] gPow k₁) * q5 w₁ *
              ((gPow k₂ ⊗ₜ[ℚ] gPow k₂) * q5 w₂) := by
            rw [← z6]; simp only [mul_assoc]

private noncomputable def qn : H →ₐ[ℚ] H ⊗[ℚ] H :=
  AlgHom.ofLinearMap qH zo zp

private noncomputable def qB : H →ₗ[ℚ] ℚ :=
  liftH (fun p : qs => if p.2 = [] then (1 : ℚ) else 0)

private lemma qq (k : ℤ) (w : List Bool) :
    qB (bElem k w) = if w = [] then 1 else 0 :=
  qS _ k w

private lemma zl : qB 1 = 1 := by
  change qB (bElem 0 []) = 1
  simp [qq]

private lemma zm (a b : H) : qB (a * b) = qB a * qB b := by
  induction a using H.induction with
  | h0 => simp
  | hadd x y hx hy => simp [add_mul, hx, hy]
  | hsmul q x hx => simp [hx]; ring
  | hbasis k₁ w₁ =>
    induction b using H.induction with
    | h0 => simp
    | hadd x y hx hy => simp [mul_add, hx, hy]
    | hsmul q x hx => simp [hx]; ring
    | hbasis k₂ w₂ =>
      rw [qG, map_smul, qq, qq, qq]
      cases w₁ with
      | nil => cases w₂ <;> simp [qU]
      | cons _ _ => simp

private noncomputable def qf : H →ₐ[ℚ] ℚ :=
  AlgHom.ofLinearMap qB zl zm

private lemma q6 (k : ℤ) : qn (gPow k) = gPow k ⊗ₜ[ℚ] gPow k := by
  change qH (bElem k []) = _
  rw [qu, q5, mul_one]

private lemma q8 (b : Bool) :
    qn (xBit b) = xBit b ⊗ₜ[ℚ] (1 : H) + gElem ⊗ₜ[ℚ] xBit b := by
  change qH (bElem 0 [b]) = _
  rw [qu, qE, q5, q5, mul_one]
  change (1 : H ⊗[ℚ] H) * _ = _
  rw [one_mul]

private lemma q7 (k : ℤ) : qf (gPow k) = 1 := by
  change qB (bElem k []) = 1
  simp [qq]

private lemma qa (b : Bool) : qf (xBit b) = 0 := by
  change qB (bElem 0 [b]) = 0
  simp [qq]

private noncomputable instance instBialgebraH : Bialgebra ℚ H :=
  Bialgebra.ofAlgHom qn qf
    (by
      apply qN
      · simp [gElem, q6]
      · simp [q0, q6]
      · simp [xElem, gElem, q8, q6, Algebra.TensorProduct.one_def,
          TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc]
      · simp [yElem, gElem, q8, q6, Algebra.TensorProduct.one_def,
          TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc])
    (by
      apply qN
      · simp [gElem, q6, q7]
      · simp [q0, q6, q7]
      · simp [xElem, gElem, q8, qa, q7]
      · simp [yElem, gElem, q8, qa, q7])
    (by
      apply qN
      · simp [gElem, q6, q7]
      · simp [q0, q6, q7]
      · simp [xElem, gElem, q8, qa]
      · simp [yElem, gElem, q8, qa])

private noncomputable def q3 : List Bool → H
  | [] => 1
  | b :: w => q3 w * (-(q0 * xBit b))

private lemma qO : ∀ w₁ w₂ : List Bool,
    q3 (w₁ ++ w₂) = q3 w₂ * q3 w₁
  | [], w₂ => by simp [q3]
  | b :: w₁, w₂ => by simp [q3, qO w₁ w₂, mul_assoc]

private lemma qQ (w : List Bool) (k : ℤ) :
    gPow (-k) * q3 w = chi w k • (q3 w * gPow (-k)) := by
  induction w with
  | nil => simp [q3, qU]
  | cons b w ih =>
    have hstep : gPow (-k) * (-(q0 * xBit b)) =
        (qBit b) ^ (-k) • ((-(q0 * xBit b)) * gPow (-k)) := by
      have hcomm : gPow (-k) * q0 = q0 * gPow (-k) := by
        rw [q0, qt, qt, add_comm]
      have hxk : xBit b * gPow (-k) = (qBit b) ^ k • (gPow (-k) * xBit b) := by
        simpa using qw b (-k)
      calc gPow (-k) * (-(q0 * xBit b))
          = -(q0 * (gPow (-k) * xBit b)) := by
            rw [mul_neg, ← mul_assoc, hcomm, mul_assoc]
        _ = (qBit b) ^ (-k) • (-((qBit b) ^ k • (q0 * (gPow (-k) * xBit b)))) := by
            rw [smul_neg, smul_smul, ← zpow_add₀ (qZ b), neg_add_cancel, zpow_zero,
              one_smul]
        _ = (qBit b) ^ (-k) • ((-(q0 * xBit b)) * gPow (-k)) := by
            rw [neg_mul, mul_assoc, hxk, mul_smul_comm]
    calc gPow (-k) * q3 (b :: w)
        = (gPow (-k) * q3 w) * (-(q0 * xBit b)) := by
          simp [q3, mul_assoc]
      _ = chi w k • (q3 w * (gPow (-k) * (-(q0 * xBit b)))) := by
          rw [ih, smul_mul_assoc, mul_assoc]
      _ = chi (b :: w) k • (q3 (b :: w) * gPow (-k)) := by
          rw [hstep, mul_smul_comm, smul_smul, mul_comm (chi w k)]
          simp only [q3, chi, mul_assoc]

private noncomputable def q1 : H →ₗ[ℚ] H :=
  liftH (fun p => q3 p.2 * gPow (-p.1))

private lemma qe (k : ℤ) (w : List Bool) :
    q1 (bElem k w) = q3 w * gPow (-k) :=
  qS _ k w

private lemma qm : q1 1 = 1 := by
  change q1 (bElem 0 []) = 1
  simp [qe, q3, qE]

private lemma qr (a b : H) :
    q1 (a * b) = q1 b * q1 a := by
  induction a using H.induction with
  | h0 => simp
  | hadd x y hx hy => simp [add_mul, mul_add, hx, hy]
  | hsmul q x hx => simp [hx]
  | hbasis k₁ w₁ =>
    induction b using H.induction with
    | h0 => simp
    | hadd x y hx hy => simp [mul_add, add_mul, hx, hy]
    | hsmul q x hx => simp [hx]
    | hbasis k₂ w₂ =>
      rw [qG, map_smul, qe, qe, qe,
        qO, neg_add, add_comm (-k₁), ← qt]
      calc chi w₁ k₂ • (q3 w₂ * q3 w₁ * (gPow (-k₂) * gPow (-k₁)))
          = q3 w₂ * (chi w₁ k₂ • (q3 w₁ * gPow (-k₂))) * gPow (-k₁) := by
            simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = q3 w₂ * gPow (-k₂) * (q3 w₁ * gPow (-k₁)) := by
            rw [← qQ]; simp only [mul_assoc]

private lemma qd : q1 gElem = q0 := by
  change q1 (bElem 1 []) = gPow (-1)
  simp [qe, q3]

private lemma qc : q1 q0 = gElem := by
  change q1 (bElem (-1) []) = gPow 1
  simp [qe, q3]

private lemma q9 (b : Bool) : q1 (xBit b) = -(q0 * xBit b) := by
  change q1 (bElem 0 [b]) = _
  simp [qe, q3, qE]

private lemma qK :
    LinearMap.mul' ℚ H ∘ₗ q1.rTensor H ∘ₗ Coalgebra.comul =
      Algebra.linearMap ℚ H ∘ₗ Coalgebra.counit := by
  let ϕ : H ⊗[ℚ] H →ₗ[ℚ] H := LinearMap.mul' ℚ H ∘ₗ q1.rTensor H
  have hϕ_step : ∀ (t₁ : H ⊗[ℚ] H) (u₂ v₂ : H),
      ϕ (t₁ * (u₂ ⊗ₜ[ℚ] v₂)) = q1 u₂ * ϕ t₁ * v₂ := by
    intro t₁ u₂ v₂
    induction t₁ using TensorProduct.induction_on with
    | zero => simp
    | tmul u₁ v₁ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      change q1 (u₁ * u₂) * (v₁ * v₂) = q1 u₂ * (q1 u₁ * v₁) * v₂
      rw [qr]; simp only [mul_assoc]
    | add x y hx hy => simp only [add_mul, map_add, hx, hy, mul_add]
  have hϕ_mul : ∀ (t₁ t₂ : H ⊗[ℚ] H) (c : ℚ),
      ϕ t₁ = algebraMap ℚ H c → ϕ (t₁ * t₂) = c • ϕ t₂ := by
    intro t₁ t₂ c hc
    induction t₂ using TensorProduct.induction_on with
    | zero => simp
    | tmul u₂ v₂ =>
      rw [hϕ_step, hc, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
      rfl
    | add x y hx hy => simp only [mul_add, map_add, hx, hy, smul_add]
  apply LinearMap.ext
  exact qk
    (fun a => ϕ (Coalgebra.comul a) = algebraMap ℚ H (Coalgebra.counit a))
    (by simp)
    (fun _ _ ha hb => by simp [ha, hb])
    (fun q _ ha => by
      rw [map_smul, map_smul, ha, map_smul, smul_eq_mul, map_mul, Algebra.smul_def])
    (by
      rw [Bialgebra.comul_one, Bialgebra.counit_one]
      change q1 1 * 1 = 1
      rw [qm, mul_one])
    (fun x y hx hy => by
      rw [Bialgebra.comul_mul, hϕ_mul _ _ _ hx, hy, Bialgebra.counit_mul,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul])
    (by
      change ϕ (qn gElem) = algebraMap ℚ H (qf gElem)
      rw [gElem, q6, q7]
      change q1 gElem * gElem = 1
      rw [qd, qp])
    (by
      change ϕ (qn q0) = algebraMap ℚ H (qf q0)
      rw [q0, q6, q7]
      change q1 q0 * q0 = 1
      rw [qc, qi])
    (by
      change ϕ (qn xElem) = algebraMap ℚ H (qf xElem)
      rw [xElem, q8, qa, map_add, map_zero]
      change q1 (xBit false) * 1 + q1 gElem * xBit false = 0
      rw [q9, qd, mul_one, neg_add_cancel])
    (by
      change ϕ (qn yElem) = algebraMap ℚ H (qf yElem)
      rw [yElem, q8, qa, map_add, map_zero]
      change q1 (xBit true) * 1 + q1 gElem * xBit true = 0
      rw [q9, qd, mul_one, neg_add_cancel])

private lemma qL :
    LinearMap.mul' ℚ H ∘ₗ q1.lTensor H ∘ₗ Coalgebra.comul =
      Algebra.linearMap ℚ H ∘ₗ Coalgebra.counit := by
  let ψ : H ⊗[ℚ] H →ₗ[ℚ] H := LinearMap.mul' ℚ H ∘ₗ q1.lTensor H
  have hψ_step : ∀ (u₁ v₁ : H) (t₂ : H ⊗[ℚ] H),
      ψ ((u₁ ⊗ₜ[ℚ] v₁) * t₂) = u₁ * ψ t₂ * q1 v₁ := by
    intro u₁ v₁ t₂
    induction t₂ using TensorProduct.induction_on with
    | zero => simp
    | tmul u₂ v₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      change (u₁ * u₂) * q1 (v₁ * v₂) = u₁ * (u₂ * q1 v₂) * q1 v₁
      rw [qr]; simp only [mul_assoc]
    | add x y hx hy => simp only [mul_add, map_add, hx, hy, add_mul]
  have hψ_mul : ∀ (t₁ t₂ : H ⊗[ℚ] H) (c : ℚ),
      ψ t₂ = algebraMap ℚ H c → ψ (t₁ * t₂) = c • ψ t₁ := by
    intro t₁ t₂ c hc
    induction t₁ using TensorProduct.induction_on with
    | zero => simp
    | tmul u₁ v₁ =>
      rw [hψ_step, hc, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
      rfl
    | add x y hx hy => simp only [add_mul, map_add, hx, hy, smul_add]
  apply LinearMap.ext
  exact qk
    (fun a => ψ (Coalgebra.comul a) = algebraMap ℚ H (Coalgebra.counit a))
    (by simp)
    (fun _ _ ha hb => by simp [ha, hb])
    (fun q _ ha => by
      rw [map_smul, map_smul, ha, map_smul, smul_eq_mul, map_mul, Algebra.smul_def])
    (by
      rw [Bialgebra.comul_one, Bialgebra.counit_one]
      change 1 * q1 1 = 1
      rw [qm, mul_one])
    (fun x y hx hy => by
      rw [Bialgebra.comul_mul, hψ_mul _ _ _ hy, hx, Bialgebra.counit_mul,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm])
    (by
      change ψ (qn gElem) = algebraMap ℚ H (qf gElem)
      rw [gElem, q6, q7]
      change gElem * q1 gElem = 1
      rw [qd, qi])
    (by
      change ψ (qn q0) = algebraMap ℚ H (qf q0)
      rw [q0, q6, q7]
      change q0 * q1 q0 = 1
      rw [qc, qp])
    (by
      change ψ (qn xElem) = algebraMap ℚ H (qf xElem)
      rw [xElem, q8, qa, map_add, map_zero]
      change xBit false * q1 1 + gElem * q1 (xBit false) = 0
      rw [qm, q9, mul_one, mul_neg, ← mul_assoc, qi,
        one_mul, add_neg_cancel])
    (by
      change ψ (qn yElem) = algebraMap ℚ H (qf yElem)
      rw [yElem, q8, qa, map_add, map_zero]
      change xBit true * q1 1 + gElem * q1 (xBit true) = 0
      rw [qm, q9, mul_one, mul_neg, ← mul_assoc, qi,
        one_mul, add_neg_cancel])

private noncomputable instance instHopfAlgebraH : HopfAlgebra ℚ H where
  antipode := q1
  mul_antipode_rTensor_comul := qK
  mul_antipode_lTensor_comul := qL

private noncomputable def q2 : List Bool → H
  | [] => 1
  | b :: w => q2 w * (-(xBit b * q0))

private lemma qI : ∀ w₁ w₂ : List Bool,
    q2 (w₁ ++ w₂) = q2 w₂ * q2 w₁
  | [], w₂ => by simp [q2]
  | b :: w₁, w₂ => by simp [q2, qI w₁ w₂, mul_assoc]

private lemma qM (w : List Bool) (k : ℤ) :
    gPow (-k) * q2 w = chi w k • (q2 w * gPow (-k)) := by
  induction w with
  | nil => simp [q2, qU]
  | cons b w ih =>
    have hstep : gPow (-k) * (-(xBit b * q0)) =
        (qBit b) ^ (-k) • ((-(xBit b * q0)) * gPow (-k)) := by
      have hxb : xBit b * q0 = qBit b • (q0 * xBit b) := by
        simpa [q0] using qw b (-1)
      have hcomm : gPow (-k) * q0 = q0 * gPow (-k) := by
        rw [q0, qt, qt, add_comm]
      have hxk : xBit b * gPow (-k) = (qBit b) ^ k • (gPow (-k) * xBit b) := by
        simpa using qw b (-k)
      rw [hxb]
      calc gPow (-k) * (-(qBit b • (q0 * xBit b)))
          = -(qBit b • (q0 * (gPow (-k) * xBit b))) := by
            rw [mul_neg, mul_smul_comm, ← mul_assoc, hcomm, mul_assoc]
        _ = (qBit b) ^ (-k) • (-(qBit b • ((qBit b) ^ k • (q0 * (gPow (-k) * xBit b))))) := by
            rw [smul_neg, smul_comm ((qBit b) ^ (-k)) (qBit b)]
            congr 2
            rw [smul_smul, ← zpow_add₀ (qZ b), neg_add_cancel, zpow_zero, one_smul]
        _ = (qBit b) ^ (-k) • ((-(qBit b • (q0 * xBit b))) * gPow (-k)) := by
            rw [neg_mul, smul_mul_assoc, mul_assoc, hxk, mul_smul_comm]
    calc gPow (-k) * q2 (b :: w)
        = (gPow (-k) * q2 w) * (-(xBit b * q0)) := by
          simp [q2, mul_assoc]
      _ = chi w k • (q2 w * (gPow (-k) * (-(xBit b * q0)))) := by
          rw [ih, smul_mul_assoc, mul_assoc]
      _ = chi (b :: w) k • (q2 (b :: w) * gPow (-k)) := by
          rw [hstep, mul_smul_comm, smul_smul, mul_comm (chi w k)]
          simp only [q2, chi, mul_assoc]

private noncomputable def q4 : H →ₗ[ℚ] H :=
  liftH (fun p => q2 p.2 * gPow (-p.1))

private lemma qb (k : ℤ) (w : List Bool) :
    q4 (bElem k w) = q2 w * gPow (-k) :=
  qS _ k w

private lemma qD : q4 1 = 1 := by
  change q4 (bElem 0 []) = 1
  simp [qb, q2, qE]

private lemma qv (a b : H) :
    q4 (a * b) = q4 b * q4 a := by
  induction a using H.induction with
  | h0 => simp
  | hadd x y hx hy => simp [add_mul, mul_add, hx, hy]
  | hsmul q x hx => simp [hx]
  | hbasis k₁ w₁ =>
    induction b using H.induction with
    | h0 => simp
    | hadd x y hx hy => simp [mul_add, add_mul, hx, hy]
    | hsmul q x hx => simp [hx]
    | hbasis k₂ w₂ =>
      rw [qG, map_smul, qb, qb, qb,
        qI, neg_add, add_comm (-k₁), ← qt]
      calc chi w₁ k₂ •
            (q2 w₂ * q2 w₁ * (gPow (-k₂) * gPow (-k₁)))
          = q2 w₂ * (chi w₁ k₂ • (q2 w₁ * gPow (-k₂))) *
              gPow (-k₁) := by
            simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = q2 w₂ * gPow (-k₂) * (q2 w₁ * gPow (-k₁)) := by
            rw [← qM]; simp only [mul_assoc]

private lemma qy : q4 gElem = q0 := by
  change q4 (bElem 1 []) = gPow (-1)
  simp [qb, q2]

private lemma ql : q4 q0 = gElem := by
  change q4 (bElem (-1) []) = gPow 1
  simp [qb, q2]

private lemma qg (b : Bool) :
    q4 (xBit b) = -(xBit b * q0) := by
  change q4 (bElem 0 [b]) = _
  simp [qb, q2, qE]

private lemma zd :
    HopfAlgebra.antipode ℚ (A := H) ∘ₗ q4 = LinearMap.id := by
  apply LinearMap.ext
  exact qk (fun a => q1 (q4 a) = a)
    (by simp)
    (fun _ _ ha hb => by simp [ha, hb])
    (fun q _ ha => by simp [ha])
    (by rw [qD, qm])
    (fun _ _ ha hb => by rw [qv, qr, ha, hb])
    (by rw [qy, qc])
    (by rw [ql, qd])
    (by
      rw [xElem, qg, map_neg, qr, qc,
        q9, mul_neg, neg_neg, ← mul_assoc, qi, one_mul])
    (by
      rw [yElem, qg, map_neg, qr, qc,
        q9, mul_neg, neg_neg, ← mul_assoc, qi, one_mul])

private lemma zc :
    q4 ∘ₗ HopfAlgebra.antipode ℚ (A := H) = LinearMap.id := by
  apply LinearMap.ext
  exact qk (fun a => q4 (q1 a) = a)
    (by simp)
    (fun _ _ ha hb => by simp [ha, hb])
    (fun q _ ha => by simp [ha])
    (by rw [qm, qD])
    (fun _ _ ha hb => by rw [qr, qv, ha, hb])
    (by rw [qd, ql])
    (by rw [qc, qy])
    (by
      rw [xElem, q9, map_neg, qv, qg,
        ql, neg_mul, neg_neg, mul_assoc, qp, mul_one])
    (by
      rw [yElem, q9, map_neg, qv, qg,
        ql, neg_mul, neg_neg, mul_assoc, qp, mul_one])

private abbrev V : Type := Fin 2 → ℚ

private def e0 : V := Pi.single 0 1
private def e1 : V := Pi.single 1 1

private lemma z9 (v : V) : v = v 0 • e0 + v 1 • e1 := by
  ext i
  fin_cases i <;> simp [e0, e1]

private lemma qA {W : Type*} [AddCommMonoid W] [Module ℚ W]
    {f₁ f₂ : V →ₗ[ℚ] W} (h0 : f₁ e0 = f₂ e0) (h1 : f₁ e1 = f₂ e1) : f₁ = f₂ := by
  apply LinearMap.ext
  intro v
  conv_lhs => rw [z9 v]
  conv_rhs => rw [z9 v]
  simp [h0, h1]

private noncomputable def zh : V →ₗ[ℚ] V ⊗[ℚ] H where
  toFun v := v 0 • (e0 ⊗ₜ[ℚ] gElem) + v 1 • (e0 ⊗ₜ[ℚ] (xElem + yElem) + e1 ⊗ₜ[ℚ] (1 : H))
  map_add' u v := by simp [add_smul]; abel
  map_smul' q v := by simp [mul_smul, smul_add]

private lemma qY : zh e0 = e0 ⊗ₜ[ℚ] gElem := by
  simp [zh, e0]

private lemma z5 : zh e1 = e0 ⊗ₜ[ℚ] (xElem + yElem) + e1 ⊗ₜ[ℚ] (1 : H) := by
  simp [zh, e1]

private noncomputable def qx : RightComodule ℚ H V where
  coact := zh
  coassoc := by
    apply qA
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, qY, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, TensorProduct.assoc_tmul]
      change e0 ⊗ₜ[ℚ] (gElem ⊗ₜ[ℚ] gElem) = e0 ⊗ₜ[ℚ] (qn gElem)
      rw [gElem, q6]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, z5, map_add,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, qY, TensorProduct.add_tmul,
        TensorProduct.assoc_tmul]
      have hcomul_x : Coalgebra.comul (R := ℚ) xElem =
          xElem ⊗ₜ[ℚ] (1 : H) + gElem ⊗ₜ[ℚ] xElem := by
        change qn xElem = _; rw [xElem, q8]
      have hcomul_y : Coalgebra.comul (R := ℚ) yElem =
          yElem ⊗ₜ[ℚ] (1 : H) + gElem ⊗ₜ[ℚ] yElem := by
        change qn yElem = _; rw [yElem, q8]
      have hcomul_one : Coalgebra.comul (R := ℚ) (1 : H) = (1 : H) ⊗ₜ[ℚ] (1 : H) := by
        rw [Bialgebra.comul_one]; rfl
      rw [hcomul_x, hcomul_y, hcomul_one]
      simp only [TensorProduct.tmul_add]
      abel
  counit := by
    apply qA
    · simp only [LinearMap.comp_apply, qY, LinearMap.lTensor_tmul,
        LinearMap.flip_apply, TensorProduct.mk_apply]
      change e0 ⊗ₜ[ℚ] qf gElem = e0 ⊗ₜ[ℚ] (1 : ℚ)
      rw [gElem, q7]
    · simp only [LinearMap.comp_apply, z5, map_add, LinearMap.lTensor_tmul,
        LinearMap.flip_apply, TensorProduct.mk_apply]
      have hcx : Coalgebra.counit (R := ℚ) xElem = 0 := by
        change qf xElem = 0; rw [xElem, qa]
      have hcy : Coalgebra.counit (R := ℚ) yElem = 0 := by
        change qf yElem = 0; rw [yElem, qa]
      rw [hcx, hcy, add_zero, Bialgebra.counit_one, TensorProduct.tmul_zero, zero_add]

private lemma z3 (b : Bool) :
    Coalgebra.comul (R := ℚ) (q0 * xBit b) =
      (q0 * xBit b) ⊗ₜ[ℚ] q0 + (1 : H) ⊗ₜ[ℚ] (q0 * xBit b) := by
  change qn (q0 * xBit b) = _
  rw [map_mul, q0, q6, q8, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    show gPow (-1) * gElem = 1 from qp]

private lemma qW (b : Bool) :
    Coalgebra.counit (R := ℚ) (q0 * xBit b) = 0 := by
  change qf (q0 * xBit b) = 0
  rw [map_mul, qa, mul_zero]

private noncomputable def z8 (c₀ c₁ : ℚ) : V →ₗ[ℚ] H ⊗[ℚ] V where
  toFun v := v 0 • (q0 ⊗ₜ[ℚ] e0) +
    v 1 • ((c₀ • (q0 * xElem) + c₁ • (q0 * yElem)) ⊗ₜ[ℚ] e0 + (1 : H) ⊗ₜ[ℚ] e1)
  map_add' u v := by simp [add_smul]; abel
  map_smul' q v := by simp [mul_smul, smul_add]

private lemma qC (c₀ c₁ : ℚ) : z8 c₀ c₁ e0 = q0 ⊗ₜ[ℚ] e0 := by
  simp [z8, e0]

private lemma qF (c₀ c₁ : ℚ) :
    z8 c₀ c₁ e1 =
      (c₀ • (q0 * xElem) + c₁ • (q0 * yElem)) ⊗ₜ[ℚ] e0 + (1 : H) ⊗ₜ[ℚ] e1 := by
  simp [z8, e1]

private noncomputable def qo (c₀ c₁ : ℚ) : LeftComodule ℚ H V where
  coact := z8 c₀ c₁
  coassoc := by
    apply qA
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, qC, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul]
      change (TensorProduct.assoc ℚ H H V) (qn q0 ⊗ₜ[ℚ] e0) =
        q0 ⊗ₜ[ℚ] (q0 ⊗ₜ[ℚ] e0)
      rw [q0, q6, TensorProduct.assoc_tmul]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, qF, map_add, map_smul,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, qC]
      have h1 : Coalgebra.comul (R := ℚ) (1 : H) = (1 : H) ⊗ₜ[ℚ] (1 : H) := by
        rw [Bialgebra.comul_one]; rfl
      rw [xElem, yElem, z3 false, z3 true, h1]
      simp only [smul_add, TensorProduct.add_tmul, TensorProduct.tmul_add,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_add, map_smul,
        TensorProduct.assoc_tmul]
      abel
  counit := by
    apply qA
    · simp only [LinearMap.comp_apply, qC, LinearMap.rTensor_tmul, TensorProduct.mk_apply]
      change qf q0 ⊗ₜ[ℚ] e0 = (1 : ℚ) ⊗ₜ[ℚ] e0
      rw [q0, q7]
    · simp only [LinearMap.comp_apply, qF, map_add, map_smul, LinearMap.rTensor_tmul,
        TensorProduct.mk_apply]
      rw [xElem, yElem, qW false, qW true, Bialgebra.counit_one]
      simp

private lemma zg :
    (qo (-1) (-1)).coact =
      coactLeftVia ℚ H V qx (HopfAlgebra.antipode ℚ) := by
  apply qA
  · simp only [qo, qC, coactLeftVia, qx, LinearMap.comp_apply,
      LinearEquiv.coe_coe, qY, LinearMap.lTensor_tmul, TensorProduct.comm_tmul]
    change q0 ⊗ₜ[ℚ] e0 = q1 gElem ⊗ₜ[ℚ] e0
    rw [qd]
  · simp only [qo, qF, coactLeftVia, qx, LinearMap.comp_apply,
      LinearEquiv.coe_coe, z5, map_add, LinearMap.lTensor_tmul, TensorProduct.comm_tmul]
    change ((-1 : ℚ) • (q0 * xElem) + (-1 : ℚ) • (q0 * yElem)) ⊗ₜ[ℚ] e0 +
        (1 : H) ⊗ₜ[ℚ] e1 =
      (q1 xElem + q1 yElem) ⊗ₜ[ℚ] e0 + q1 1 ⊗ₜ[ℚ] e1
    rw [xElem, yElem, q9, q9, qm]
    simp

private lemma zb :
    (qo (-2) (-3)).coact = coactLeftVia ℚ H V qx q4 := by
  apply qA
  · simp only [qo, qC, coactLeftVia, qx, LinearMap.comp_apply,
      LinearEquiv.coe_coe, qY, LinearMap.lTensor_tmul, TensorProduct.comm_tmul,
      qy]
  · simp only [qo, qF, coactLeftVia, qx, LinearMap.comp_apply,
      LinearEquiv.coe_coe, z5, map_add, LinearMap.lTensor_tmul, TensorProduct.comm_tmul,
      qD]
    have hx : q4 xElem = (-2 : ℚ) • (q0 * xElem) := by
      rw [xElem, qg, q0, qw]
      simp [qBit]
    have hy : q4 yElem = (-3 : ℚ) • (q0 * yElem) := by
      rw [yElem, qg, q0, qw]
      simp [qBit]
    rw [hx, hy]

private noncomputable def ze (u : qs) (j : Fin 2) : H ⊗[ℚ] V →ₗ[ℚ] ℚ :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun h v => z2 u h * v j)
    (fun h₁ h₂ v => by simp [z1, add_mul])
    (fun q h v => by simp [qT, mul_assoc])
    (fun h v₁ v₂ => by simp [mul_add])
    (fun q h v => by simp [mul_left_comm]))

private lemma z0 (u : qs) (j : Fin 2) (h : H) (v : V) :
    ze u j (h ⊗ₜ[ℚ] v) = z2 u h * v j := rfl

private lemma qV (b : Bool) : q0 * xBit b = bElem (-1) [b] := by
  rw [q0, xBit, z4, add_zero]

private lemma za :
    ¬ Nonempty (LeftComoduleIso ℚ H (qo (-1) (-1)) (qo (-2) (-3))) := by
  rintro ⟨iso⟩
  let f : V ≃ₗ[ℚ] V := iso.toLinearEquiv
  have hinter : ∀ v : V,
      f.toLinearMap.lTensor H (z8 (-1) (-1) v) = z8 (-2) (-3) (f v) := fun v =>
    LinearMap.congr_fun iso.map_coact v
  let a : ℚ := f e0 0
  let c : ℚ := f e0 1
  let b : ℚ := f e1 0
  let d : ℚ := f e1 1
  have hfe0 : f e0 = a • e0 + c • e1 := z9 (f e0)
  have hfe1 : f e1 = b • e0 + d • e1 := z9 (f e1)
  have hc0 : c = 0 := by
    have heq := congrArg (ze (0, []) 1) (hinter e0)
    rw [qC, hfe0] at heq
    simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, hfe0, map_add, map_smul,
      qC, qF, z0, smul_eq_mul] at heq
    simp only [xElem, yElem, q0, gPow, z1, qT,
      qP, z7, e0, e1, Pi.single_apply] at heq
    norm_num at heq
    exact heq.symm
  have h1_eq := hinter e1
  rw [qF, hfe1] at h1_eq
  have ha2d : -a = -2 * d := by
    have heq := congrArg (ze (-1, [false]) 0) h1_eq
    simp only [map_add, map_smul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, hfe0, hfe1, hc0,
      zero_smul, add_zero, qC, qF, z0, smul_eq_mul] at heq
    simp only [xElem, yElem, qV] at heq
    simp only [q0, gPow, z1, qT,
      qP, z7, e0, e1, Pi.single_apply] at heq
    norm_num at heq
    linarith
  have ha3d : -a = -3 * d := by
    have heq := congrArg (ze (-1, [true]) 0) h1_eq
    simp only [map_add, map_smul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, hfe0, hfe1, hc0,
      zero_smul, add_zero, qC, qF, z0, smul_eq_mul] at heq
    simp only [xElem, yElem, qV] at heq
    simp only [q0, gPow, z1, qT,
      qP, z7, e0, e1, Pi.single_apply] at heq
    norm_num at heq
    linarith
  have ha0 : a = 0 := by linarith
  have hfe0_zero : f e0 = 0 := by rw [hfe0, ha0, hc0, zero_smul, zero_smul, add_zero]
  have he0_zero : e0 = 0 := f.injective (hfe0_zero.trans (map_zero f).symm)
  have h01 : (1 : ℚ) = 0 := by
    have := congrFun he0_zero 0
    simp [e0] at this
  norm_num at h01

end OMA.M4

theorem OMA.solution : type_of% @OMA.S_mo_496574.main :=
  ⟨OMA.M4.H, inferInstance, inferInstance, OMA.M4.q4,
    OMA.M4.zd, OMA.M4.zc,
    OMA.M4.V, inferInstance, inferInstance, OMA.M4.qx,
    OMA.M4.qo (-1) (-1), OMA.M4.qo (-2) (-3),
    OMA.M4.zg, OMA.M4.zb,
    OMA.M4.za⟩
