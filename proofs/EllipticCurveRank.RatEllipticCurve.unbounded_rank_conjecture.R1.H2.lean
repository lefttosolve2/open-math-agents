import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Every elliptic Weierstrass curve over `ℚ` admits a reduced short-Weierstrass
model in `RatEllipticCurve` with isomorphic Mordell-Weil group and equal rank. -/

namespace OMA.P_EllipticCurveRank_unbounded_rank_R1_H2

open WeierstrassCurve EllipticCurveRank

private lemma equation_vc_iff (W : WeierstrassCurve ℚ) (C : VariableChange ℚ) (x y : ℚ) :
    (C • W).toAffine.Equation x y ↔
      W.toAffine.Equation ((C.u : ℚ) ^ 2 * x + C.r)
        ((C.u : ℚ) ^ 3 * y + (C.u : ℚ) ^ 2 * C.s * x + C.t) := by
  simp only [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.variableChange_a₁,
    WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
    WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₆]
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  have hinv : ((C.u⁻¹ : ℚˣ) : ℚ) = (C.u : ℚ)⁻¹ := Units.val_inv_eq_inv_val C.u
  rw [hinv]
  constructor <;> intro h
  · have h' := congrArg ((C.u : ℚ) ^ 6 * ·) h
    field_simp [hu] at h'
    linarith
  · field_simp [hu]
    linarith

private lemma nonsingular_vc_iff (W : WeierstrassCurve ℚ) (C : VariableChange ℚ) (x y : ℚ) :
    (C • W).toAffine.Nonsingular x y ↔
      W.toAffine.Nonsingular ((C.u : ℚ) ^ 2 * x + C.r)
        ((C.u : ℚ) ^ 3 * y + (C.u : ℚ) ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  have hinv : ((C.u⁻¹ : ℚˣ) : ℚ) = (C.u : ℚ)⁻¹ := Units.val_inv_eq_inv_val C.u
  simp only [WeierstrassCurve.Affine.nonsingular_iff, equation_vc_iff]
  apply and_congr_right
  intro _
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄, hinv]
  set X := (C.u : ℚ) ^ 2 * x + C.r
  set Y := (C.u : ℚ) ^ 3 * y + (C.u : ℚ) ^ 2 * C.s * x + C.t
  have hY : 2 * y + (C.u : ℚ)⁻¹ * (W.a₁ + 2 * C.s) * x +
      (C.u : ℚ)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) =
      (C.u : ℚ)⁻¹ ^ 3 * (2 * Y + W.a₁ * X + W.a₃) := by
    dsimp only [X, Y]; field_simp [hu]; ring
  have hX : 3 * x ^ 2 + 2 * ((C.u : ℚ)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2)) * x +
      (C.u : ℚ)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
        3 * C.r ^ 2 - 2 * C.s * C.t) - (C.u : ℚ)⁻¹ * (W.a₁ + 2 * C.s) * y =
      (C.u : ℚ)⁻¹ ^ 4 * (3 * X ^ 2 + 2 * W.a₂ * X + W.a₄ - W.a₁ * Y) -
      (C.u : ℚ)⁻¹ ^ 4 * C.s * (2 * Y + W.a₁ * X + W.a₃) := by
    dsimp only [X, Y]; field_simp [hu]; ring
  have hX' : (C.u : ℚ)⁻¹ ^ 4 * (3 * X ^ 2 + 2 * W.a₂ * X + W.a₄ - W.a₁ * Y) =
      (3 * x ^ 2 + 2 * ((C.u : ℚ)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2)) * x +
        (C.u : ℚ)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
          3 * C.r ^ 2 - 2 * C.s * C.t) - (C.u : ℚ)⁻¹ * (W.a₁ + 2 * C.s) * y) +
      (C.u : ℚ)⁻¹ * C.s * (2 * y + (C.u : ℚ)⁻¹ * (W.a₁ + 2 * C.s) * x +
        (C.u : ℚ)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t)) := by
    rw [hY, hX]; field_simp [hu]; ring
  have hu3 : (C.u : ℚ)⁻¹ ^ 3 ≠ 0 := pow_ne_zero 3 (inv_ne_zero hu)
  have hu4 : (C.u : ℚ)⁻¹ ^ 4 ≠ 0 := pow_ne_zero 4 (inv_ne_zero hu)
  constructor
  · rintro (h | h)
    · by_cases hy : 2 * Y + W.a₁ * X + W.a₃ = 0
      · left; intro hx; apply h
        have hx0 : 3 * X ^ 2 + 2 * W.a₂ * X + W.a₄ - W.a₁ * Y = 0 := by linarith
        rw [hx0, hy] at hX; linarith
      · right; intro hy'; apply hy; linarith
    · right; intro hy; apply h
      have hy0 : 2 * Y + W.a₁ * X + W.a₃ = 0 := by linarith
      rw [hy0, mul_zero] at hY; linarith
  · rintro (h | h)
    · by_cases hy : 2 * y + (C.u : ℚ)⁻¹ * (W.a₁ + 2 * C.s) * x +
          (C.u : ℚ)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) = 0
      · left; intro hx; apply h
        have hx0 : 3 * x ^ 2 + 2 * ((C.u : ℚ)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2)) * x +
            (C.u : ℚ)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
              3 * C.r ^ 2 - 2 * C.s * C.t) - (C.u : ℚ)⁻¹ * (W.a₁ + 2 * C.s) * y = 0 := by linarith
        have : (C.u : ℚ)⁻¹ ^ 4 * (3 * X ^ 2 + 2 * W.a₂ * X + W.a₄ - W.a₁ * Y) = 0 := by
          rw [hX', hx0, hy]; ring
        have h0 := (mul_eq_zero.mp this).resolve_left hu4
        linarith
      · right; intro hy'; apply hy; linarith
    · right; intro hy; apply h
      have hy0 : 2 * y + (C.u : ℚ)⁻¹ * (W.a₁ + 2 * C.s) * x +
          (C.u : ℚ)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) = 0 := by linarith
      rw [hy0] at hY
      have h0 := (mul_eq_zero.mp hY.symm).resolve_left hu3
      linarith

private lemma negY_vc (W : WeierstrassCurve ℚ) (C : VariableChange ℚ) (x y : ℚ) :
    (C.u : ℚ) ^ 3 * (C • W).toAffine.negY x y + (C.u : ℚ) ^ 2 * C.s * x + C.t =
      W.toAffine.negY ((C.u : ℚ) ^ 2 * x + C.r)
        ((C.u : ℚ) ^ 3 * y + (C.u : ℚ) ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  have hinv : ((C.u⁻¹ : ℚˣ) : ℚ) = (C.u : ℚ)⁻¹ := Units.val_inv_eq_inv_val C.u
  simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.variableChange_a₁,
    WeierstrassCurve.variableChange_a₃, hinv]
  field_simp [hu]
  ring

private lemma slope_vc (W : WeierstrassCurve ℚ) (C : VariableChange ℚ)
    {x₁ x₂ y₁ y₂ : ℚ} (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hnot : ¬ (x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    (C.u : ℚ) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s =
      W.toAffine.slope ((C.u : ℚ) ^ 2 * x₁ + C.r) ((C.u : ℚ) ^ 2 * x₂ + C.r)
        ((C.u : ℚ) ^ 3 * y₁ + (C.u : ℚ) ^ 2 * C.s * x₁ + C.t)
        ((C.u : ℚ) ^ 3 * y₂ + (C.u : ℚ) ^ 2 * C.s * x₂ + C.t) := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  have hu2 : (C.u : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu3 : (C.u : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 hu
  have hinv : ((C.u⁻¹ : ℚˣ) : ℚ) = (C.u : ℚ)⁻¹ := Units.val_inv_eq_inv_val C.u
  have hx_iff : (C.u : ℚ) ^ 2 * x₁ + C.r = (C.u : ℚ) ^ 2 * x₂ + C.r ↔ x₁ = x₂ := by
    constructor <;> intro h
    · exact mul_left_cancel₀ hu2 (by linarith)
    · rw [h]
  unfold WeierstrassCurve.Affine.slope
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h => hnot ⟨rfl, h⟩
    have hy12 : y₁ = y₂ := by
      rw [WeierstrassCurve.Affine.equation_iff] at h₁ h₂
      have hdiff : (y₁ - y₂) * (y₁ - (C • W).toAffine.negY x₁ y₂) = 0 := by
        simp only [WeierstrassCurve.Affine.negY]; linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hy))
    subst hy12
    have hneg_ne : (C.u : ℚ) ^ 3 * y₁ + (C.u : ℚ) ^ 2 * C.s * x₁ + C.t ≠
        W.toAffine.negY ((C.u : ℚ) ^ 2 * x₁ + C.r)
          ((C.u : ℚ) ^ 3 * y₁ + (C.u : ℚ) ^ 2 * C.s * x₁ + C.t) := by
      rw [← negY_vc]; intro h; apply hy; exact mul_left_cancel₀ hu3 (by linarith)
    simp only [if_true, if_neg hy, if_neg hneg_ne]
    have hden1 : y₁ - (C • W).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hden2 : (C.u : ℚ) ^ 3 * y₁ + (C.u : ℚ) ^ 2 * C.s * x₁ + C.t -
        W.toAffine.negY ((C.u : ℚ) ^ 2 * x₁ + C.r)
          ((C.u : ℚ) ^ 3 * y₁ + (C.u : ℚ) ^ 2 * C.s * x₁ + C.t) ≠ 0 := sub_ne_zero.mpr hneg_ne
    simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
      WeierstrassCurve.variableChange_a₄, hinv] at hden1 hden2 ⊢
    rw [mul_div_assoc', div_add' _ _ _ hden1, div_eq_div_iff hden1 hden2]
    field_simp [hu]
    ring
  · have hx' : (C.u : ℚ) ^ 2 * x₁ + C.r ≠ (C.u : ℚ) ^ 2 * x₂ + C.r := mt hx_iff.mp hx
    simp only [if_neg hx, if_neg hx']
    have hsub1 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hsub2 : (C.u : ℚ) ^ 2 * x₁ + C.r - ((C.u : ℚ) ^ 2 * x₂ + C.r) ≠ 0 := sub_ne_zero.mpr hx'
    field_simp [hu, hsub1, hsub2]
    ring

private lemma addX_vc (W : WeierstrassCurve ℚ) (C : VariableChange ℚ) (x₁ x₂ ℓ : ℚ) :
    (C.u : ℚ) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r =
      W.toAffine.addX ((C.u : ℚ) ^ 2 * x₁ + C.r) ((C.u : ℚ) ^ 2 * x₂ + C.r)
        ((C.u : ℚ) * ℓ + C.s) := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  have hinv : ((C.u⁻¹ : ℚˣ) : ℚ) = (C.u : ℚ)⁻¹ := Units.val_inv_eq_inv_val C.u
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.variableChange_a₁,
    WeierstrassCurve.variableChange_a₂, hinv]
  field_simp [hu]
  ring

private lemma addY_vc (W : WeierstrassCurve ℚ) (C : VariableChange ℚ) (x₁ x₂ y₁ ℓ : ℚ) :
    (C.u : ℚ) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ +
      (C.u : ℚ) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t =
      W.toAffine.addY ((C.u : ℚ) ^ 2 * x₁ + C.r) ((C.u : ℚ) ^ 2 * x₂ + C.r)
        ((C.u : ℚ) ^ 3 * y₁ + (C.u : ℚ) ^ 2 * C.s * x₁ + C.t) ((C.u : ℚ) * ℓ + C.s) := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  have hinv : ((C.u⁻¹ : ℚˣ) : ℚ) = (C.u : ℚ)⁻¹ := Units.val_inv_eq_inv_val C.u
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, hinv]
  field_simp [hu]
  ring

private noncomputable def pointHom (W : WeierstrassCurve ℚ) (C : VariableChange ℚ) :
    (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some ((C.u : ℚ) ^ 2 * x + C.r)
        ((C.u : ℚ) ^ 3 * y + (C.u : ℚ) ^ 2 * C.s * x + C.t) ((nonsingular_vc_iff W C x y).mp h)
  map_zero' := rfl
  map_add' P Q := by
    have hu2 : (C.u : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 C.u.ne_zero
    have hu3 : (C.u : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 C.u.ne_zero
    cases P with
    | zero =>
      dsimp only
      simp only [← WeierstrassCurve.Affine.Point.zero_def, zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        dsimp only
        simp only [← WeierstrassCurve.Affine.Point.zero_def, add_zero]
      | some x₂ y₂ h₂ =>
        have hcond : (x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂) ↔
            ((C.u : ℚ) ^ 2 * x₁ + C.r = (C.u : ℚ) ^ 2 * x₂ + C.r ∧
              (C.u : ℚ) ^ 3 * y₁ + (C.u : ℚ) ^ 2 * C.s * x₁ + C.t =
                W.toAffine.negY ((C.u : ℚ) ^ 2 * x₂ + C.r)
                  ((C.u : ℚ) ^ 3 * y₂ + (C.u : ℚ) ^ 2 * C.s * x₂ + C.t)) := by
          constructor
          · rintro ⟨rfl, rfl⟩
            exact ⟨rfl, negY_vc W C x₁ y₂⟩
          · rintro ⟨hx, hy⟩
            have hx' : x₁ = x₂ := mul_left_cancel₀ hu2 (by linarith)
            subst hx'
            rw [← negY_vc] at hy
            exact ⟨rfl, mul_left_cancel₀ hu3 (by linarith)⟩
        by_cases h : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
        · have h' := hcond.mp h
          rw [WeierstrassCurve.Affine.Point.add_def, WeierstrassCurve.Affine.Point.add_def]
          simp only [WeierstrassCurve.Affine.Point.add, dif_pos h, dif_pos h']
          rfl
        · have h' := mt hcond.mpr h
          rw [WeierstrassCurve.Affine.Point.add_some h, WeierstrassCurve.Affine.Point.add_some h']
          have hs := slope_vc W C h₁.1 h₂.1 h
          dsimp only
          congr 1
          · rw [addX_vc, hs]
          · rw [addY_vc, hs]

private noncomputable def pointEquiv (W : WeierstrassCurve ℚ) (C : VariableChange ℚ) :
    (C • W).toAffine.Point ≃+ W.toAffine.Point where
  toFun := pointHom W C
  invFun
    | .zero => .zero
    | .some x y h =>
      .some ((C⁻¹.u : ℚ) ^ 2 * x + C⁻¹.r)
        ((C⁻¹.u : ℚ) ^ 3 * y + (C⁻¹.u : ℚ) ^ 2 * C⁻¹.s * x + C⁻¹.t)
        (by
          have h' : (C⁻¹ • (C • W)).toAffine.Nonsingular x y := by rwa [inv_smul_smul]
          exact (nonsingular_vc_iff (C • W) C⁻¹ x y).mp h')
  left_inv P := by
    cases P with
    | zero => rfl
    | some x y h =>
      have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
      have hinv : ((C.u⁻¹ : ℚˣ) : ℚ) = (C.u : ℚ)⁻¹ := Units.val_inv_eq_inv_val C.u
      dsimp only [pointHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      congr 1 <;> simp only [VariableChange.inv_def, hinv] <;> field_simp [hu] <;> ring
  right_inv P := by
    cases P with
    | zero => rfl
    | some x y h =>
      have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
      have hinv : ((C.u⁻¹ : ℚˣ) : ℚ) = (C.u : ℚ)⁻¹ := Units.val_inv_eq_inv_val C.u
      dsimp only [pointHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      congr 1 <;> simp only [VariableChange.inv_def, hinv] <;> field_simp [hu] <;> ring
  map_add' := (pointHom W C).map_add

private lemma exists_reduced_model :
    ∀ n : ℕ, ∀ (A B : ℤ), A.natAbs + B.natAbs = n → 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
      ∃ (u : ℚˣ) (A' B' : ℤ),
        (∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ A' ∧ (p ^ 6 : ℤ) ∣ B')) ∧
        4 * A' ^ 3 + 27 * B' ^ 2 ≠ 0 ∧
        (A' : ℚ) = (u⁻¹ : ℚ) ^ 4 * (A : ℚ) ∧ (B' : ℚ) = (u⁻¹ : ℚ) ^ 6 * (B : ℚ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B hn hΔ
    by_cases hred : ∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ A ∧ (p ^ 6 : ℤ) ∣ B)
    · exact ⟨1, A, B, hred, hΔ, by simp, by simp⟩
    · push Not at hred
      obtain ⟨p, hp, ⟨A₁, hA₁⟩, ⟨B₁, hB₁⟩⟩ := hred
      have hp2 : 2 ≤ p := hp.two_le
      have hnz : A ≠ 0 ∨ B ≠ 0 := by
        by_contra h0; push Not at h0; rw [h0.1, h0.2] at hΔ; norm_num at hΔ
      have hlt : A₁.natAbs + B₁.natAbs < n := by
        have hAabs : A.natAbs = p ^ 4 * A₁.natAbs := by
          rw [hA₁, Int.natAbs_mul]; simp
        have hBabs : B.natAbs = p ^ 6 * B₁.natAbs := by
          rw [hB₁, Int.natAbs_mul]; simp
        have hp4 : 2 ≤ p ^ 4 := by
          calc 2 ≤ p := hp2
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ 4 := Nat.pow_le_pow_right hp.pos (by decide)
        have hp6 : 2 ≤ p ^ 6 := by
          calc 2 ≤ p := hp2
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ 6 := Nat.pow_le_pow_right hp.pos (by decide)
        rcases hnz with hA0 | hB0
        · have hA1_pos : 0 < A₁.natAbs := Int.natAbs_pos.mpr (fun h => hA0 (by rw [hA₁, h, mul_zero]))
          have h1 : A₁.natAbs < p ^ 4 * A₁.natAbs := lt_mul_of_one_lt_left hA1_pos (by omega)
          have h2 : B₁.natAbs ≤ p ^ 6 * B₁.natAbs := Nat.le_mul_of_pos_left _ (by omega)
          omega
        · have hB1_pos : 0 < B₁.natAbs := Int.natAbs_pos.mpr (fun h => hB0 (by rw [hB₁, h, mul_zero]))
          have h1 : A₁.natAbs ≤ p ^ 4 * A₁.natAbs := Nat.le_mul_of_pos_left _ (by omega)
          have h2 : B₁.natAbs < p ^ 6 * B₁.natAbs := lt_mul_of_one_lt_left hB1_pos (by omega)
          omega
      have hΔ₁ : 4 * A₁ ^ 3 + 27 * B₁ ^ 2 ≠ 0 := by
        intro h0; apply hΔ
        rw [hA₁, hB₁]
        have : 4 * ((p : ℤ) ^ 4 * A₁) ^ 3 + 27 * ((p : ℤ) ^ 6 * B₁) ^ 2 =
            (p : ℤ) ^ 12 * (4 * A₁ ^ 3 + 27 * B₁ ^ 2) := by ring
        rw [this, h0, mul_zero]
      obtain ⟨u₁, A', B', hred', hΔ', hA', hB'⟩ := ih (A₁.natAbs + B₁.natAbs) hlt A₁ B₁ rfl hΔ₁
      have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      let up : ℚˣ := Units.mk0 (p : ℚ) hpq
      refine ⟨u₁ * up, A', B', hred', hΔ', ?_, ?_⟩
      · rw [hA', Units.val_mul, mul_inv, mul_pow]
        have hA1q : (A : ℚ) = (p : ℚ) ^ 4 * (A₁ : ℚ) := by exact_mod_cast hA₁
        rw [hA1q]
        have hup : (up : ℚ) = (p : ℚ) := rfl
        rw [hup]
        field_simp [hpq]
      · rw [hB', Units.val_mul, mul_inv, mul_pow]
        have hB1q : (B : ℚ) = (p : ℚ) ^ 6 * (B₁ : ℚ) := by exact_mod_cast hB₁
        rw [hB1q]
        have hup : (up : ℚ) = (p : ℚ) := rfl
        rw [hup]
        field_simp [hpq]

end OMA.P_EllipticCurveRank_unbounded_rank_R1_H2

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R1.H2 := by
  intro E hEll
  obtain ⟨C₀, hshort⟩ := WeierstrassCurve.exists_variableChange_isShortNF (E : WeierstrassCurve ℚ)
  set W₀ : WeierstrassCurve ℚ := C₀ • (E : WeierstrassCurve ℚ)
  have ha₁ : W₀.a₁ = 0 := hshort.a₁
  have ha₂ : W₀.a₂ = 0 := hshort.a₂
  have ha₃ : W₀.a₃ = 0 := hshort.a₃
  -- Clear denominators of W₀.a₄ and W₀.a₆
  let d : ℕ := W₀.a₄.den * W₀.a₆.den
  have hd_pos : 0 < d := Nat.mul_pos W₀.a₄.pos W₀.a₆.pos
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let A : ℤ := W₀.a₄.num * (W₀.a₄.den : ℤ) ^ 3 * (W₀.a₆.den : ℤ) ^ 4
  let B : ℤ := W₀.a₆.num * (W₀.a₄.den : ℤ) ^ 6 * (W₀.a₆.den : ℤ) ^ 5
  have hAq : (A : ℚ) = (d : ℚ) ^ 4 * W₀.a₄ := by
    have h4 : W₀.a₄ * (W₀.a₄.den : ℚ) = (W₀.a₄.num : ℚ) := Rat.mul_den_eq_num W₀.a₄
    dsimp only [A, d]
    push_cast
    linear_combination -(W₀.a₄.den : ℚ) ^ 3 * (W₀.a₆.den : ℚ) ^ 4 * h4
  have hBq : (B : ℚ) = (d : ℚ) ^ 6 * W₀.a₆ := by
    have h6 : W₀.a₆ * (W₀.a₆.den : ℚ) = (W₀.a₆.num : ℚ) := Rat.mul_den_eq_num W₀.a₆
    dsimp only [B, d]
    push_cast
    linear_combination -(W₀.a₄.den : ℚ) ^ 6 * (W₀.a₆.den : ℚ) ^ 5 * h6
  have hΔW₀ : W₀.Δ ≠ 0 := by
    have hEΔ : (E : WeierstrassCurve ℚ).Δ ≠ 0 := isUnit_iff_ne_zero.mp hEll.isUnit
    dsimp only [W₀]
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 C₀.u⁻¹.ne_zero) hEΔ
  have hΔAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0
    apply hΔW₀
    have hW₀Δ : W₀.Δ = -16 * (4 * W₀.a₄ ^ 3 + 27 * W₀.a₆ ^ 2) := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha₁, ha₂, ha₃]
      ring
    have h0q : (4 : ℚ) * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = 0 := by exact_mod_cast h0
    rw [hAq, hBq] at h0q
    have hfac : (d : ℚ) ^ 12 * (4 * W₀.a₄ ^ 3 + 27 * W₀.a₆ ^ 2) = 0 := by linarith
    have hsum0 : 4 * W₀.a₄ ^ 3 + 27 * W₀.a₆ ^ 2 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 12 hd_ne)
    rw [hW₀Δ, hsum0, mul_zero]
  obtain ⟨u₁, A', B', hred', hΔ', hA', hB'⟩ :=
    OMA.P_EllipticCurveRank_unbounded_rank_R1_H2.exists_reduced_model (A.natAbs + B.natAbs) A B rfl hΔAB
  let E' : EllipticCurveRank.RatEllipticCurve := ⟨A', B', hred', hΔ'⟩
  let ud : ℚˣ := (Units.mk0 (d : ℚ) hd_ne)⁻¹
  let C₁ : WeierstrassCurve.VariableChange ℚ := ⟨u₁ * ud, 0, 0, 0⟩
  have hEqCurve : (C₁ * C₀) • (E : WeierstrassCurve ℚ) = (E'.toWeierstrass : WeierstrassCurve ℚ) := by
    rw [mul_smul]
    change C₁ • W₀ = (E'.toWeierstrass : WeierstrassCurve ℚ)
    ext
    · simp [C₁, WeierstrassCurve.variableChange_a₁, E', EllipticCurveRank.RatEllipticCurve.toWeierstrass]
    · simp [C₁, WeierstrassCurve.variableChange_a₂, E', EllipticCurveRank.RatEllipticCurve.toWeierstrass]
    · simp [C₁, WeierstrassCurve.variableChange_a₃, E', EllipticCurveRank.RatEllipticCurve.toWeierstrass]
    · simp only [C₁, WeierstrassCurve.variableChange_a₄, E',
        EllipticCurveRank.RatEllipticCurve.toWeierstrass]
      simp only [mul_zero, zero_mul, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
      rw [hA', hAq, Units.val_inv_eq_inv_val, Units.val_mul, mul_inv, mul_pow]
      have hud : (ud : ℚ)⁻¹ = (d : ℚ) := by simp [ud]
      rw [hud]
      ring
    · simp only [C₁, WeierstrassCurve.variableChange_a₆, E',
        EllipticCurveRank.RatEllipticCurve.toWeierstrass]
      simp only [mul_zero, zero_mul, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 3 ≠ 0)]
      rw [hB', hBq, Units.val_inv_eq_inv_val, Units.val_mul, mul_inv, mul_pow]
      have hud : (ud : ℚ)⁻¹ = (d : ℚ) := by simp [ud]
      rw [hud]
      ring
  have heq1 : ((C₁ * C₀) • (E : WeierstrassCurve ℚ)).toAffine.Point ≃+ E'.toWeierstrass.Point := by
    rw [hEqCurve]
  have heq : E.Point ≃+ E'.toWeierstrass.Point :=
    (OMA.P_EllipticCurveRank_unbounded_rank_R1_H2.pointEquiv (E : WeierstrassCurve ℚ) (C₁ * C₀)).symm.trans heq1
  have hrank : Module.finrank ℤ E.Point = E'.rank :=
    heq.toIntLinearEquiv.finrank_eq
  exact ⟨E', le_of_eq hrank⟩
