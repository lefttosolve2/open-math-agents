import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3

-- Proof of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H2
-- Credit: @meat-daemon-404

/-!
# Boundedness of 2-primary rational torsion on elliptic curves over ℚ (Nagell-Lutz for 2-power torsion)

Proves `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H2`:
for every elliptic curve `E` over `ℚ`, there exists `b : ℕ` such that every rational point `P`
with `2 ^ (b + 1) • P = 0` already satisfies `2 ^ b • P = 0`.
-/

namespace NagellLutzTwoPrimary

private def shortCurve (A B : ℤ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩

private lemma exists_short_integral_model (E : WeierstrassCurve.Affine ℚ) [hE : E.IsElliptic] :
    ∃ (C : WeierstrassCurve.VariableChange ℚ) (A B : ℤ),
      4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧ C • E = shortCurve A B := by
  let C₁ : WeierstrassCurve.VariableChange ℚ := ⟨1, 0, -E.a₁ / 2, -E.a₃ / 2⟩
  let E₁ : WeierstrassCurve.Affine ℚ := C₁ • E
  have h1a1 : E₁.a₁ = 0 := by simp only [E₁, C₁, WeierstrassCurve.variableChange_def]; norm_num; ring
  have h1a3 : E₁.a₃ = 0 := by simp only [E₁, C₁, WeierstrassCurve.variableChange_def]; norm_num; ring
  let C₂ : WeierstrassCurve.VariableChange ℚ := ⟨1, -E₁.a₂ / 3, 0, 0⟩
  let E₂ : WeierstrassCurve.Affine ℚ := C₂ • E₁
  have h2a1 : E₂.a₁ = 0 := by simp only [E₂, C₂, WeierstrassCurve.variableChange_def, h1a1]; norm_num
  have h2a2 : E₂.a₂ = 0 := by simp only [E₂, C₂, WeierstrassCurve.variableChange_def, h1a1]; norm_num; ring
  have h2a3 : E₂.a₃ = 0 := by simp only [E₂, C₂, WeierstrassCurve.variableChange_def, h1a1, h1a3]; norm_num
  let d : ℕ := E₂.a₄.den * E₂.a₆.den
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos E₂.a₄.pos E₂.a₆.pos).ne'
  let u : ℚˣ := Units.mk0 (d : ℚ)⁻¹ (inv_ne_zero hd_ne)
  let C₃ : WeierstrassCurve.VariableChange ℚ := ⟨u, 0, 0, 0⟩
  let A : ℤ := E₂.a₄.num * (E₂.a₄.den : ℤ) ^ 3 * (E₂.a₆.den : ℤ) ^ 4
  let B : ℤ := E₂.a₆.num * (E₂.a₄.den : ℤ) ^ 6 * (E₂.a₆.den : ℤ) ^ 5
  have hA : (d : ℚ) ^ 4 * E₂.a₄ = (A : ℚ) := by
    have hnum : (E₂.a₄.num : ℚ) = E₂.a₄ * (E₂.a₄.den : ℚ) := (Rat.mul_den_eq_num E₂.a₄).symm
    simp only [d, A]; push_cast; rw [hnum]; ring
  have hB : (d : ℚ) ^ 6 * E₂.a₆ = (B : ℚ) := by
    have hnum : (E₂.a₆.num : ℚ) = E₂.a₆ * (E₂.a₆.den : ℚ) := (Rat.mul_den_eq_num E₂.a₆).symm
    simp only [d, B]; push_cast; rw [hnum]; ring
  let C : WeierstrassCurve.VariableChange ℚ := C₃ * C₂ * C₁
  have hCE : C • E = shortCurve A B := by
    have h1 : C • E = C₃ • E₂ := by simp only [C, E₂, E₁, mul_smul]
    rw [h1]; ext
    · simp only [shortCurve, C₃, WeierstrassCurve.variableChange_def, h2a1]; norm_num
    · simp only [shortCurve, C₃, WeierstrassCurve.variableChange_def, h2a1, h2a2]; norm_num
    · simp only [shortCurve, C₃, WeierstrassCurve.variableChange_def, h2a1, h2a3]; norm_num
    · simp only [shortCurve, C₃, WeierstrassCurve.variableChange_def, h2a1, h2a2, h2a3, u,
        Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]; simpa using hA
    · simp only [shortCurve, C₃, WeierstrassCurve.variableChange_def, h2a1, h2a2, h2a3, u,
        Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]; simpa using hB
  have hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    have hCE_ell : (C • E).IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.variableChange_Δ]
      exact (C.u⁻¹ ^ 12).isUnit.mul (E.isElliptic_iff.mp hE)
    have hΔ_ne : (C • E).Δ ≠ 0 := ((C • E).isElliptic_iff.mp hCE_ell).ne_zero
    rw [hCE] at hΔ_ne
    intro hzero; apply hΔ_ne
    have hΔ_eq : (shortCurve A B).Δ = -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
      simp only [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    rw [hΔ_eq]
    have hq : (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) = 0 := by exact_mod_cast hzero
    rw [hq, mul_zero]
  exact ⟨C, A, B, hΔ, hCE⟩

private lemma vc_nonsingular (E : WeierstrassCurve.Affine ℚ)
    (C : WeierstrassCurve.VariableChange ℚ) {x y : ℚ} (h : E.Nonsingular x y) :
    (C • E).Nonsingular (((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * (x - C.r))
      (((C.u⁻¹ : ℚˣ) : ℚ) ^ 3 * (y - C.s * (x - C.r) - C.t)) := by
  set u : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ)
  have hu : u ≠ 0 := Units.ne_zero C.u⁻¹
  rw [WeierstrassCurve.Affine.nonsingular_iff] at h ⊢
  rcases h with ⟨heq, hns⟩
  rw [WeierstrassCurve.Affine.equation_iff] at heq ⊢
  refine ⟨?_, ?_⟩
  · simp only [WeierstrassCurve.variableChange_def]
    linear_combination u ^ 6 * heq
  · simp only [WeierstrassCurve.variableChange_def]
    have hy_id : ∀ h0 :
        u ^ 3 * (y - C.s * (x - C.r) - C.t) =
          -(u ^ 3 * (y - C.s * (x - C.r) - C.t)) -
            u * (E.a₁ + 2 * C.s) * (u ^ 2 * (x - C.r)) -
            u ^ 3 * (E.a₃ + C.r * E.a₁ + 2 * C.t),
        y = -y - E.a₁ * x - E.a₃ := by
      intro h0
      have hmul : u ^ 3 * (2 * y + E.a₁ * x + E.a₃) = 0 := by linear_combination h0
      have hlin := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hu)
      linarith
    rcases hns with hx | hy
    · by_cases hdy : y = -y - E.a₁ * x - E.a₃
      · left
        intro h0
        have hmul : u ^ 4 * (E.a₁ * y - (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄)) = 0 := by
          linear_combination h0 - u ^ 4 * C.s * hdy
        have hlin := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 hu)
        exact hx (sub_eq_zero.mp hlin)
      · right
        intro h0
        exact hdy (hy_id h0)
    · right
      intro h0
      exact hy (hy_id h0)

private def vcPoint (E : WeierstrassCurve.Affine ℚ)
    (C : WeierstrassCurve.VariableChange ℚ) : E.Point → (C • E).Point
  | 0 => 0
  | .some x y h =>
    .some (((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * (x - C.r))
      (((C.u⁻¹ : ℚˣ) : ℚ) ^ 3 * (y - C.s * (x - C.r) - C.t))
      (vc_nonsingular E C h)

private lemma vcPoint_injective (E : WeierstrassCurve.Affine ℚ)
    (C : WeierstrassCurve.VariableChange ℚ) : Function.Injective (vcPoint E C) := by
  set u : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ)
  have hu : u ≠ 0 := Units.ne_zero C.u⁻¹
  intro P Q hPQ
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y h => cases hPQ
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => cases hPQ
    | some x₂ y₂ h₂ =>
      simp only [vcPoint, WeierstrassCurve.Affine.Point.some.injEq] at hPQ
      rcases hPQ with ⟨hx, hy⟩
      have hx' : x₁ = x₂ := by have := mul_left_cancel₀ (pow_ne_zero 2 hu) hx; linarith
      subst hx'
      have hy' : y₁ = y₂ := by have := mul_left_cancel₀ (pow_ne_zero 3 hu) hy; linarith
      subst hy'
      rfl

private lemma vcPoint_add_self (E : WeierstrassCurve.Affine ℚ)
    (C : WeierstrassCurve.VariableChange ℚ) (P : E.Point) :
    vcPoint E C (P + P) = vcPoint E C P + vcPoint E C P := by
  set u : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ)
  have hu : u ≠ 0 := Units.ne_zero C.u⁻¹
  cases P with
  | zero =>
    change vcPoint E C (0 + 0) = 0 + 0
    simp [vcPoint]
  | some x y h =>
    let x' : ℚ := u ^ 2 * (x - C.r)
    let y' : ℚ := u ^ 3 * (y - C.s * (x - C.r) - C.t)
    have hdiff : y' - (C • E).negY x' y' = u ^ 3 * (y - E.negY x y) := by
      simp only [x', y', WeierstrassCurve.Affine.negY, WeierstrassCurve.variableChange_def]
      ring
    by_cases hy : y = E.negY x y
    · have hy' : y' = (C • E).negY x' y' := by
        have h0 : y - E.negY x y = 0 := sub_eq_zero.mpr hy
        exact sub_eq_zero.mp (by rw [hdiff, h0, mul_zero])
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy]
      simp only [vcPoint]
      exact (WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy').symm
    · have hy' : y' ≠ (C • E).negY x' y' := by
        intro heq
        have h0 : u ^ 3 * (y - E.negY x y) = 0 := by
          rw [← hdiff]; exact sub_eq_zero.mpr heq
        exact hy (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero 3 hu)))
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
      simp only [vcPoint]
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy']
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      have hden : y - E.negY x y ≠ 0 := sub_ne_zero.mpr hy
      have hslope : (C • E).slope x' x' y' y' = u * (E.slope x x y y - C.s) := by
        simp only [WeierstrassCurve.Affine.slope, if_true, if_neg hy, if_neg hy']
        have hd1 : y - E.negY x y = 2 * y + E.a₁ * x + E.a₃ := by
          simp only [WeierstrassCurve.Affine.negY]; ring
        have h2y : 2 * y + E.a₁ * x + E.a₃ ≠ 0 := hd1 ▸ hden
        have hnum :
            3 * x' ^ 2 + 2 * (C • E).a₂ * x' + (C • E).a₄ - (C • E).a₁ * y' =
            u ^ 4 * ((3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) -
              C.s * (2 * y + E.a₁ * x + E.a₃)) := by
          simp only [x', y', WeierstrassCurve.variableChange_def]; ring
        rw [hnum, hdiff, hd1]
        apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 3 hu) h2y)
        rw [div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 3 hu) h2y)]
        have hrhs : u * ((3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (2 * y + E.a₁ * x + E.a₃) - C.s) *
            (u ^ 3 * (2 * y + E.a₁ * x + E.a₃)) =
            u ^ 4 * ((3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (2 * y + E.a₁ * x + E.a₃) *
              (2 * y + E.a₁ * x + E.a₃) - C.s * (2 * y + E.a₁ * x + E.a₃)) := by ring
        rw [hrhs, div_mul_cancel₀ _ h2y]
      have hX : (C • E).addX x' x' ((C • E).slope x' x' y' y') =
          u ^ 2 * (E.addX x x (E.slope x x y y) - C.r) := by
        rw [hslope]
        simp only [WeierstrassCurve.Affine.addX, x', WeierstrassCurve.variableChange_def]
        ring
      refine ⟨hX.symm, ?_⟩
      rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negY, hX, hslope]
      simp only [x', y', WeierstrassCurve.variableChange_def]
      ring

private lemma vcPoint_two_pow_smul (E : WeierstrassCurve.Affine ℚ)
    (C : WeierstrassCurve.VariableChange ℚ) (k : ℕ) (P : E.Point) :
    vcPoint E C ((2 ^ k : ℕ) • P) = (2 ^ k : ℕ) • vcPoint E C P := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, mul_smul, two_smul, two_smul, vcPoint_add_self, ih]

private lemma padicValRat_add_of_lt {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : a ≠ 0) (hlt : b = 0 ∨ padicValRat p a < padicValRat p b) :
    a + b ≠ 0 ∧ padicValRat p (a + b) = padicValRat p a := by
  by_cases hb : b = 0
  · simp [hb, ha]
  · rcases hlt with rfl | hlt
    · exact absurd rfl hb
    · have hne : padicValRat p a ≠ padicValRat p b := ne_of_lt hlt
      have hab : a + b ≠ 0 := by
        intro h0
        have hba : b = -a := eq_neg_of_add_eq_zero_right h0
        rw [hba, padicValRat.neg] at hne
        exact hne rfl
      refine ⟨hab, ?_⟩
      rw [padicValRat.add_eq_min hab ha hb hne, min_eq_left hlt.le]

private lemma padicValRat_int_nonneg {p : ℕ} [Fact p.Prime] (z : ℤ) :
    0 ≤ padicValRat p (z : ℚ) := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [padicValRat.of_int]
    exact Int.natCast_nonneg _

private lemma padicValRat_double_le {A B : ℤ} {p : ℕ} [Fact p.Prime]
    {x y : ℚ} (heq : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ))
    (hvx : padicValRat p x < 0) :
    y ≠ 0 ∧ padicValRat p ((x ^ 4 - 2 * (A : ℚ) * x ^ 2 - 8 * (B : ℚ) * x + (A : ℚ) ^ 2) /
      (4 * y ^ 2)) ≤ padicValRat p x := by
  have hx0 : x ≠ 0 := by intro h; rw [h, padicValRat.zero] at hvx; omega
  have h1 : x ^ 3 + (A : ℚ) * x ≠ 0 ∧ padicValRat p (x ^ 3 + (A : ℚ) * x) = 3 * padicValRat p x := by
    have h3 : padicValRat p (x ^ 3) = 3 * padicValRat p x := by rw [padicValRat.pow]; norm_num
    have hlt : (A : ℚ) * x = 0 ∨ padicValRat p (x ^ 3) < padicValRat p ((A : ℚ) * x) := by
      by_cases hA : (A : ℚ) = 0
      · left; simp [hA]
      · right; rw [h3, padicValRat.mul hA hx0]; have := padicValRat_int_nonneg (p := p) A; omega
    have := padicValRat_add_of_lt (pow_ne_zero 3 hx0) hlt
    rwa [h3] at this
  have h2 : x ^ 3 + (A : ℚ) * x + (B : ℚ) ≠ 0 ∧
      padicValRat p (x ^ 3 + (A : ℚ) * x + (B : ℚ)) = 3 * padicValRat p x := by
    have hlt : (B : ℚ) = 0 ∨ padicValRat p (x ^ 3 + (A : ℚ) * x) < padicValRat p (B : ℚ) := by
      by_cases hB : (B : ℚ) = 0
      · left; exact hB
      · right; rw [h1.2]; have := padicValRat_int_nonneg (p := p) B; omega
    have := padicValRat_add_of_lt h1.1 hlt
    rwa [h1.2] at this
  have hy2_ne : y ^ 2 ≠ 0 := heq.symm ▸ h2.1
  have hy0 : y ≠ 0 := fun hy => hy2_ne (by simp [hy])
  have hvy2 : padicValRat p (y ^ 2) = 3 * padicValRat p x := heq.symm ▸ h2.2
  have hn1 : x ^ 4 + (-(2 * (A : ℚ)) * x ^ 2) ≠ 0 ∧
      padicValRat p (x ^ 4 + (-(2 * (A : ℚ)) * x ^ 2)) = 4 * padicValRat p x := by
    have h4 : padicValRat p (x ^ 4) = 4 * padicValRat p x := by rw [padicValRat.pow]; norm_num
    have hlt : -(2 * (A : ℚ)) * x ^ 2 = 0 ∨
        padicValRat p (x ^ 4) < padicValRat p (-(2 * (A : ℚ)) * x ^ 2) := by
      by_cases hA : (A : ℚ) = 0
      · left; simp [hA]
      · right
        have h2A : (-(2 * (A : ℚ))) = (((-2 * A : ℤ) : ℚ)) := by push_cast; ring
        have h2A_ne : (-(2 * (A : ℚ))) ≠ 0 := by simp [hA]
        rw [h4, padicValRat.mul h2A_ne (pow_ne_zero 2 hx0), h2A, padicValRat.pow]
        have := padicValRat_int_nonneg (p := p) (-2 * A)
        norm_num at this ⊢; omega
    have := padicValRat_add_of_lt (pow_ne_zero 4 hx0) hlt
    rwa [h4] at this
  have hn2 : x ^ 4 + -(2 * (A : ℚ)) * x ^ 2 + (-(8 * (B : ℚ)) * x) ≠ 0 ∧
      padicValRat p (x ^ 4 + -(2 * (A : ℚ)) * x ^ 2 + (-(8 * (B : ℚ)) * x)) = 4 * padicValRat p x := by
    have hlt : -(8 * (B : ℚ)) * x = 0 ∨
        padicValRat p (x ^ 4 + -(2 * (A : ℚ)) * x ^ 2) < padicValRat p (-(8 * (B : ℚ)) * x) := by
      by_cases hB : (B : ℚ) = 0
      · left; simp [hB]
      · right
        have h8B : (-(8 * (B : ℚ))) = (((-8 * B : ℤ) : ℚ)) := by push_cast; ring
        have h8B_ne : (-(8 * (B : ℚ))) ≠ 0 := by simp [hB]
        rw [hn1.2, padicValRat.mul h8B_ne hx0, h8B]
        have := padicValRat_int_nonneg (p := p) (-8 * B)
        omega
    have := padicValRat_add_of_lt hn1.1 hlt
    rwa [hn1.2] at this
  have hn3 : x ^ 4 + -(2 * (A : ℚ)) * x ^ 2 + -(8 * (B : ℚ)) * x + (A : ℚ) ^ 2 ≠ 0 ∧
      padicValRat p (x ^ 4 + -(2 * (A : ℚ)) * x ^ 2 + -(8 * (B : ℚ)) * x + (A : ℚ) ^ 2) =
        4 * padicValRat p x := by
    have hlt : (A : ℚ) ^ 2 = 0 ∨
        padicValRat p (x ^ 4 + -(2 * (A : ℚ)) * x ^ 2 + -(8 * (B : ℚ)) * x) <
          padicValRat p ((A : ℚ) ^ 2) := by
      by_cases hA : (A : ℚ) = 0
      · left; simp [hA]
      · right; rw [hn2.2, padicValRat.pow]; have := padicValRat_int_nonneg (p := p) A; norm_num; omega
    have := padicValRat_add_of_lt hn2.1 hlt
    rwa [hn2.2] at this
  have hnum_eq : x ^ 4 - 2 * (A : ℚ) * x ^ 2 - 8 * (B : ℚ) * x + (A : ℚ) ^ 2 =
      x ^ 4 + -(2 * (A : ℚ)) * x ^ 2 + -(8 * (B : ℚ)) * x + (A : ℚ) ^ 2 := by ring
  refine ⟨hy0, ?_⟩
  rw [hnum_eq, padicValRat.div hn3.1 (mul_ne_zero (by norm_num) hy2_ne),
    hn3.2, padicValRat.mul (by norm_num) hy2_ne, hvy2]
  have hv4 : 0 ≤ padicValRat p (4 : ℚ) := by simpa using padicValRat_int_nonneg (p := p) 4
  omega

private lemma short_double_x {A B : ℤ} {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ)) (hy : y ≠ 0) :
    (shortCurve A B).addX x x ((shortCurve A B).slope x x y y) =
      (x ^ 4 - 2 * (A : ℚ) * x ^ 2 - 8 * (B : ℚ) * x + (A : ℚ) ^ 2) / (4 * y ^ 2) := by
  have hy_neg : y ≠ (shortCurve A B).negY x y := by
    simp only [shortCurve, WeierstrassCurve.Affine.negY]; intro h; apply hy; linarith
  rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hy_neg]
  simp only [WeierstrassCurve.Affine.negY, shortCurve]
  field_simp [hy]
  linear_combination -32 * x * y ^ 2 * heq

private lemma two_pow_smul_ne_zero_of_neg_val {A B : ℤ} {p : ℕ} [Fact p.Prime] (k : ℕ) :
    ∀ (x y : ℚ) (h : (shortCurve A B).Nonsingular x y), padicValRat p x < 0 →
      (2 ^ k : ℕ) • WeierstrassCurve.Affine.Point.some x y h ≠ 0 := by
  induction k with
  | zero => intro x y h _; simp
  | succ k ih =>
    intro x y h hvx
    have heq : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ) := by
      have h1 := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
      simpa [shortCurve] using h1
    obtain ⟨hy0, hvx2⟩ := padicValRat_double_le heq hvx
    have hy_neg : y ≠ (shortCurve A B).negY x y := by
      simp only [shortCurve, WeierstrassCurve.Affine.negY]; intro h0; apply hy0; linarith
    rw [pow_succ, mul_smul, two_smul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_neg]
    have hx2 : padicValRat p ((shortCurve A B).addX x x ((shortCurve A B).slope x x y y)) < 0 := by
      rw [short_double_x heq hy0]
      exact lt_of_le_of_lt hvx2 hvx
    exact ih _ _ _ hx2

private lemma exists_int_of_nonneg_padicValRat {q : ℚ}
    (h : ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p q) : ∃ z : ℤ, q = z := by
  by_cases hden : q.den = 1
  · refine ⟨q.num, ?_⟩
    have := Rat.mul_den_eq_num q
    rw [hden, Nat.cast_one, mul_one] at this
    exact this
  · exfalso
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hden
    have : Fact p.Prime := ⟨hp⟩
    have hq0 : q ≠ 0 := by intro h0; simp [h0] at hden
    have hval := h p hp
    have hnum_not_dvd : ¬ p ∣ q.num.natAbs := by
      intro hnd
      have := Nat.dvd_gcd hnd hdvd
      rw [q.reduced] at this
      exact hp.not_dvd_one this
    have hnum_val : padicValInt p q.num = 0 := by
      rw [padicValInt, padicValNat.eq_zero_of_not_dvd hnum_not_dvd]
    have hden_val : 1 ≤ padicValNat p q.den :=
      one_le_padicValNat_of_dvd q.den_nz hdvd
    rw [padicValRat, hnum_val] at hval
    omega

private lemma torsion_integral_coords {A B : ℤ} {x y : ℚ}
    (h : (shortCurve A B).Nonsingular x y)
    {k : ℕ} (htors : (2 ^ k : ℕ) • WeierstrassCurve.Affine.Point.some x y h = 0) :
    ∃ X Y : ℤ, x = X ∧ y = Y := by
  obtain ⟨X, rfl⟩ : ∃ X : ℤ, x = X := by
    apply exists_int_of_nonneg_padicValRat
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    by_contra hlt
    exact two_pow_smul_ne_zero_of_neg_val (A := A) (B := B) (p := p) k x y h (lt_of_not_ge hlt) htors
  have heq : y ^ 2 = ((X ^ 3 + A * X + B : ℤ) : ℚ) := by
    have h1 := (WeierstrassCurve.Affine.equation_iff (X : ℚ) y).mp h.1
    push_cast; simpa [shortCurve] using h1
  obtain ⟨Y, rfl⟩ : ∃ Y : ℤ, y = Y := by
    apply exists_int_of_nonneg_padicValRat
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have h2 : 0 ≤ padicValRat p (y ^ 2) := by
      rw [heq]; exact padicValRat_int_nonneg (X ^ 3 + A * X + B)
    rw [padicValRat.pow] at h2
    omega
  exact ⟨X, Y, rfl, rfl⟩

private lemma nagell_lutz_dvd {A B X Y : ℤ}
    (h : (shortCurve A B).Nonsingular (X : ℚ) (Y : ℚ))
    {k : ℕ} (htors : (2 ^ k : ℕ) • WeierstrassCurve.Affine.Point.some (X : ℚ) (Y : ℚ) h = 0)
    (hY : Y ≠ 0) : Y ^ 2 ∣ 4 * A ^ 3 + 27 * B ^ 2 := by
  have hY0 : (Y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hY
  have hy_neg : (Y : ℚ) ≠ (shortCurve A B).negY (X : ℚ) (Y : ℚ) := by
    simp only [shortCurve, WeierstrassCurve.Affine.negY]; intro h0; apply hY0; linarith
  have heq_q : (Y : ℚ) ^ 2 = (X : ℚ) ^ 3 + (A : ℚ) * (X : ℚ) + (B : ℚ) := by
    have h1 := (WeierstrassCurve.Affine.equation_iff (X : ℚ) (Y : ℚ)).mp h.1
    simpa [shortCurve] using h1
  have heq_z : Y ^ 2 = X ^ 3 + A * X + B := by exact_mod_cast heq_q
  have htors2 : (2 ^ k : ℕ) •
      (WeierstrassCurve.Affine.Point.some (X : ℚ) (Y : ℚ) h +
        WeierstrassCurve.Affine.Point.some (X : ℚ) (Y : ℚ) h) = 0 := by
    rw [nsmul_add, htors, add_zero]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_neg] at htors2
  obtain ⟨X₂, _, hX₂, _⟩ := torsion_integral_coords _ htors2
  have hx2_eq : (X₂ : ℚ) =
      ((3 * (X : ℚ) ^ 2 + (A : ℚ)) ^ 2 - 8 * (X : ℚ) * (Y : ℚ) ^ 2) / (4 * (Y : ℚ) ^ 2) := by
    rw [← hX₂, short_double_x heq_q hY0]
    congr 1; linear_combination 8 * (X : ℚ) * heq_q
  have hclear_q : (4 * (Y : ℚ) ^ 2) * (X₂ : ℚ) =
      (3 * (X : ℚ) ^ 2 + (A : ℚ)) ^ 2 - 8 * (X : ℚ) * (Y : ℚ) ^ 2 := by
    have h4y : 4 * (Y : ℚ) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hY0)
    rw [hx2_eq]; field_simp [h4y]
  have hclear_z : 4 * Y ^ 2 * X₂ = (3 * X ^ 2 + A) ^ 2 - 8 * X * Y ^ 2 := by
    exact_mod_cast hclear_q
  have hdvd1 : Y ^ 2 ∣ (3 * X ^ 2 + A) ^ 2 := ⟨4 * X₂ + 8 * X, by linarith⟩
  have hdvd2 : Y ^ 2 ∣ X ^ 3 + A * X + B := ⟨1, by linarith⟩
  have hid : 4 * A ^ 3 + 27 * B ^ 2 =
      (3 * X ^ 2 + 4 * A) * (3 * X ^ 2 + A) ^ 2 -
        (27 * X ^ 3 + 27 * A * X - 27 * B) * (X ^ 3 + A * X + B) := by ring
  rw [hid]
  exact dvd_sub (dvd_mul_of_dvd_right hdvd1 _) (dvd_mul_of_dvd_right hdvd2 _)

private lemma finite_two_primary_short {A B : ℤ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    Finite {P : (shortCurve A B).Point // ∃ k : ℕ, (2 ^ k : ℕ) • P = 0} := by
  classical
  let Δ₀ : ℤ := 4 * A ^ 3 + 27 * B ^ 2
  let YSet := {Y : ℤ // Y.natAbs ≤ Δ₀.natAbs}
  have hY_fin : Finite YSet := by
    have hIcc : Finite (Set.Icc (-(Δ₀.natAbs : ℤ)) (Δ₀.natAbs : ℤ)) :=
      (Set.finite_Icc (-(Δ₀.natAbs : ℤ)) (Δ₀.natAbs : ℤ)).to_subtype
    let f : YSet → Set.Icc (-(Δ₀.natAbs : ℤ)) (Δ₀.natAbs : ℤ) :=
      fun ⟨Y, hY⟩ => ⟨Y, by constructor <;> omega⟩
    exact Finite.of_injective f fun a b h => Subtype.ext (congrArg (fun z : Set.Icc (-(Δ₀.natAbs : ℤ)) (Δ₀.natAbs : ℤ) => z.1) h)
  let XSet (Y : YSet) := {X : ℤ // X ^ 3 + A * X + (B - Y.1 ^ 2) = 0}
  have hX_fin : ∀ Y : YSet, Finite (XSet Y) := fun Y => by
    let p : Polynomial ℤ :=
      Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C (B - Y.1 ^ 2)
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hc : p.coeff 3 = 1 := by
        simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_C]
        norm_num
      rw [hp0, Polynomial.coeff_zero] at hc
      norm_num at hc
    let g : XSet Y → {r : ℤ // r ∈ p.roots} := fun X =>
      ⟨X.1, by rw [Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]; simpa [p] using X.2⟩
    refine Finite.of_injective g ?_
    rintro ⟨a, _⟩ ⟨b, _⟩ hEq
    exact Subtype.ext (congrArg (fun z : {r : ℤ // r ∈ p.roots} => z.1) hEq)
  have hOpt_fin : Finite (Option (Σ Y : YSet, XSet Y)) := inferInstance
  let hmap : {P : (shortCurve A B).Point // ∃ k : ℕ, (2 ^ k : ℕ) • P = 0} →
      Option (Σ Y : YSet, XSet Y) :=
    fun ⟨P, hP⟩ =>
      match P, hP with
      | 0, _ => none
      | .some x y h, hP =>
        let hex := torsion_integral_coords h hP.choose_spec
        let X := hex.choose
        let Y := hex.choose_spec.choose
        have hXY : x = X ∧ y = Y := hex.choose_spec.choose_spec
        have hY_le : Y.natAbs ≤ Δ₀.natAbs := by
          by_cases hY0 : Y = 0
          · simp [hY0]
          · have h' : (shortCurve A B).Nonsingular (X : ℚ) (Y : ℚ) := hXY.1 ▸ hXY.2 ▸ h
            have ht' : (2 ^ hP.choose : ℕ) •
                WeierstrassCurve.Affine.Point.some (X : ℚ) (Y : ℚ) h' = 0 := by
              have hpt : WeierstrassCurve.Affine.Point.some (X : ℚ) (Y : ℚ) h' =
                  WeierstrassCurve.Affine.Point.some x y h := by
                simp only [WeierstrassCurve.Affine.Point.some.injEq]
                exact ⟨hXY.1.symm, hXY.2.symm⟩
              rw [hpt]; exact hP.choose_spec
            have hdvd : Y ∣ Δ₀ :=
              dvd_trans (dvd_pow_self Y (by decide)) (nagell_lutz_dvd h' ht' hY0)
            exact Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ) (Int.natAbs_dvd_natAbs.mpr hdvd)
        have hX_eq : X ^ 3 + A * X + (B - Y ^ 2) = 0 := by
          have h1 : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ) := by
            simpa [shortCurve] using (WeierstrassCurve.Affine.equation_iff x y).mp h.1
          have hx : x = X := hXY.1
          have hy : y = Y := hXY.2
          have h2 : (Y : ℚ) ^ 2 = (X : ℚ) ^ 3 + (A : ℚ) * (X : ℚ) + (B : ℚ) := by
            rw [← hx, ← hy]; exact h1
          have hz : Y ^ 2 = X ^ 3 + A * X + B := by exact_mod_cast h2
          linarith
        some ⟨⟨Y, hY_le⟩, ⟨X, hX_eq⟩⟩
  refine Finite.of_injective hmap ?_
  rintro ⟨P, hP⟩ ⟨Q, hQ⟩ hEq
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y h => simp [hmap] at hEq
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => simp [hmap] at hEq
    | some x₂ y₂ h₂ =>
      let proj : Option (Σ Y : YSet, XSet Y) → Option (ℤ × ℤ)
        | none => none
        | some ⟨Y, X⟩ => some (X.1, Y.1)
      have hp := congrArg proj hEq
      simp only [proj, hmap, Option.some.injEq, Prod.mk.injEq] at hp
      have hx : x₁ = x₂ := by
        rw [(torsion_integral_coords h₁ hP.choose_spec).choose_spec.choose_spec.1,
          (torsion_integral_coords h₂ hQ.choose_spec).choose_spec.choose_spec.1, hp.1]
      have hy : y₁ = y₂ := by
        rw [(torsion_integral_coords h₁ hP.choose_spec).choose_spec.choose_spec.2,
          (torsion_integral_coords h₂ hQ.choose_spec).choose_spec.choose_spec.2, hp.2]
      subst hx; subst hy; rfl

end NagellLutzTwoPrimary

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3.H2 := by
  intro E hE
  obtain ⟨C, A, B, hΔ, hCE⟩ := NagellLutzTwoPrimary.exists_short_integral_model E
  have hfinW : Finite {P : (NagellLutzTwoPrimary.shortCurve A B).Point // ∃ k : ℕ, (2 ^ k : ℕ) • P = 0} :=
    NagellLutzTwoPrimary.finite_two_primary_short hΔ
  have hfinCE : Finite {P : (C • E).Point // ∃ k : ℕ, (2 ^ k : ℕ) • P = 0} := by
    rw [hCE]; exact hfinW
  let emb : {P : E.Point // ∃ k : ℕ, (2 ^ k : ℕ) • P = 0} →
      {P : (C • E).Point // ∃ k : ℕ, (2 ^ k : ℕ) • P = 0} :=
    fun P => ⟨NagellLutzTwoPrimary.vcPoint E C P.1, P.2.choose, by
      rw [← NagellLutzTwoPrimary.vcPoint_two_pow_smul, P.2.choose_spec]; rfl⟩
  have hfinE : Finite {P : E.Point // ∃ k : ℕ, (2 ^ k : ℕ) • P = 0} :=
    Finite.of_injective emb fun a b h =>
      Subtype.ext (NagellLutzTwoPrimary.vcPoint_injective E C
        (congrArg (fun z : {P : (C • E).Point // ∃ k : ℕ, (2 ^ k : ℕ) • P = 0} => z.1) h))
  let _ := Fintype.ofFinite {P : E.Point // ∃ k : ℕ, (2 ^ k : ℕ) • P = 0}
  let b : ℕ := Fintype.card {P : E.Point // ∃ k : ℕ, (2 ^ k : ℕ) • P = 0}
  refine ⟨b, fun x hx => ?_⟩
  let seq : Fin (b + 1) → {P : E.Point // ∃ k : ℕ, (2 ^ k : ℕ) • P = 0} :=
    fun i => ⟨(2 ^ (i : ℕ) : ℕ) • x, b + 1, by
      rw [← mul_smul, mul_comm, mul_smul, hx, nsmul_zero]⟩
  have hlt : Fintype.card {P : E.Point // ∃ k : ℕ, (2 ^ k : ℕ) • P = 0} < Fintype.card (Fin (b + 1)) := by
    simp [b]
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt seq hlt
  have hval : (2 ^ (i : ℕ) : ℕ) • x = (2 ^ (j : ℕ) : ℕ) • x := congrArg Subtype.val heq
  wlog hlt_ij : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this j i hij.symm heq.symm hval.symm
      (lt_of_le_of_ne (Nat.le_of_not_lt hlt_ij) (fun h => hij (Fin.ext h.symm)))
  have hsub_eq : (2 ^ (i : ℕ) * (2 ^ ((j : ℕ) - (i : ℕ)) - 1) : ℕ) • x = 0 := by
    have hpow : 2 ^ (j : ℕ) = 2 ^ (i : ℕ) * 2 ^ ((j : ℕ) - (i : ℕ)) := by
      rw [← pow_add, Nat.add_sub_of_le hlt_ij.le]
    have hge1 : 1 ≤ 2 ^ ((j : ℕ) - (i : ℕ)) := Nat.one_le_pow _ _ (by decide)
    have hmul : 2 ^ (i : ℕ) * (2 ^ ((j : ℕ) - (i : ℕ)) - 1) + 2 ^ (i : ℕ) = 2 ^ (j : ℕ) := by
      rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel
        (Nat.le_mul_of_pos_right _ (by omega)), ← hpow]
    have hadd : (2 ^ (i : ℕ) * (2 ^ ((j : ℕ) - (i : ℕ)) - 1) : ℕ) • x + (2 ^ (i : ℕ) : ℕ) • x =
        (2 ^ (j : ℕ) : ℕ) • x := by rw [← add_smul, hmul]
    rw [hval] at hadd
    exact add_right_cancel (hadd.trans (zero_add _).symm)
  have hdvd1 : addOrderOf x ∣ 2 ^ (b + 1) := addOrderOf_dvd_of_nsmul_eq_zero hx
  have hdvd2 : addOrderOf x ∣ 2 ^ (i : ℕ) * (2 ^ ((j : ℕ) - (i : ℕ)) - 1) :=
    addOrderOf_dvd_of_nsmul_eq_zero hsub_eq
  have hodd : Odd (2 ^ ((j : ℕ) - (i : ℕ)) - 1) := by
    have hpos : 1 ≤ (j : ℕ) - (i : ℕ) := by omega
    have heven : Even (2 ^ ((j : ℕ) - (i : ℕ))) := (even_two).pow_of_ne_zero (by omega)
    rcases heven with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by
      have : 2 ≤ 2 ^ ((j : ℕ) - (i : ℕ)) := by
        calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ ((j : ℕ) - (i : ℕ)) := Nat.pow_le_pow_right (by decide) hpos
      omega
    exact ⟨m - 1, by omega⟩
  have hcop : Nat.Coprime (addOrderOf x) (2 ^ ((j : ℕ) - (i : ℕ)) - 1) := by
    have hcop2 : Nat.Coprime (2 ^ (b + 1)) (2 ^ ((j : ℕ) - (i : ℕ)) - 1) :=
      (Nat.coprime_two_left.mpr hodd).pow_left (b + 1)
    exact hcop2.coprime_dvd_left hdvd1
  have hdvd_i : addOrderOf x ∣ 2 ^ (i : ℕ) := hcop.dvd_of_dvd_mul_right hdvd2
  have hi_zero : (2 ^ (i : ℕ) : ℕ) • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd_i
  have hbi : 2 ^ b = 2 ^ (b - (i : ℕ)) * 2 ^ (i : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp i.isLt)]
  rw [hbi, mul_smul, hi_zero, nsmul_zero]
