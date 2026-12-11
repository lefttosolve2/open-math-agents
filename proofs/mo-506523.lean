import OMAStatements.S_mo_506523

/-!
# Proof of Integrating Ternary Lie Algebras via Pointed 3-Quandles (MO 506523)

Complete formal proof of the main theorem:
1. Algebraic verification that `a4Bracket` on `ℝ^4` is a ternary Lie bracket
   with skew-symmetric inner derivations satisfying the Rodrigues cubic identity
   `D(a, b)^3(x) = -(|a ∧ b|^2) • D(a, b)(x)`.
2. Explicit construction of the smooth pointed 3-quandle operation
   `a4Mu a b x = exp(ad(a, b))(x)` via Rodrigues' formula on `ℝ^4`, with proofs
   of linearity, orthogonality (`dot4`-preservation), invertibility, global
   integral curve ODE (`HasDerivAt`), bracket-automorphism preservation (via
   the Filippov–Jacobi identity and `is_const_of_deriv_eq_zero`), and left
   self-distributivity.
3. Closure of the inner-derivation commutator for any ternary Lie algebra on
   `Fin n → ℝ`.
-/

namespace OMA.P_mo_506523

open OMA.S_mo_506523

-- ============================================================================
-- Section 1: Concrete 4D Ternary Lie Algebra `A_4`
-- ============================================================================

private theorem fin4_ext {u v : Vec4}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by
  funext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

private theorem a4Bracket_add_left (x₁ x₂ y z : Vec4) :
    a4Bracket (x₁ + x₂) y z = a4Bracket x₁ y z + a4Bracket x₂ y z := by
  apply fin4_ext <;> (simp only [a4Bracket, Pi.add_apply]; ring)

private theorem a4Bracket_smul_left (c : ℝ) (x y z : Vec4) :
    a4Bracket (c • x) y z = c • a4Bracket x y z := by
  apply fin4_ext <;> (simp only [a4Bracket, Pi.smul_apply, smul_eq_mul]; ring)

private theorem a4Bracket_add_mid (x y₁ y₂ z : Vec4) :
    a4Bracket x (y₁ + y₂) z = a4Bracket x y₁ z + a4Bracket x y₂ z := by
  apply fin4_ext <;> (simp only [a4Bracket, Pi.add_apply]; ring)

private theorem a4Bracket_smul_mid (c : ℝ) (x y z : Vec4) :
    a4Bracket x (c • y) z = c • a4Bracket x y z := by
  apply fin4_ext <;> (simp only [a4Bracket, Pi.smul_apply, smul_eq_mul]; ring)

private theorem a4Bracket_add_right (x y z₁ z₂ : Vec4) :
    a4Bracket x y (z₁ + z₂) = a4Bracket x y z₁ + a4Bracket x y z₂ := by
  apply fin4_ext <;> (simp only [a4Bracket, Pi.add_apply]; ring)

private theorem a4Bracket_smul_right (c : ℝ) (x y z : Vec4) :
    a4Bracket x y (c • z) = c • a4Bracket x y z := by
  apply fin4_ext <;> (simp only [a4Bracket, Pi.smul_apply, smul_eq_mul]; ring)

private theorem a4Bracket_skew_12 (x y z : Vec4) :
    a4Bracket y x z = -a4Bracket x y z := by
  apply fin4_ext <;> (simp only [a4Bracket, Pi.neg_apply]; ring)

private theorem a4Bracket_skew_23 (x y z : Vec4) :
    a4Bracket x z y = -a4Bracket x y z := by
  apply fin4_ext <;> (simp only [a4Bracket, Pi.neg_apply]; ring)

private theorem a4Bracket_jacobi (x y a b c : Vec4) :
    a4Bracket x y (a4Bracket a b c) =
      a4Bracket (a4Bracket x y a) b c +
      a4Bracket a (a4Bracket x y b) c +
      a4Bracket a b (a4Bracket x y c) := by
  apply fin4_ext <;> (simp only [a4Bracket, Pi.add_apply]; ring)

private theorem a4Bracket_isTernaryLie : IsTernaryLieBracket 4 a4Bracket :=
  ⟨a4Bracket_add_left, a4Bracket_smul_left,
   a4Bracket_add_mid, a4Bracket_smul_mid,
   a4Bracket_add_right, a4Bracket_smul_right,
   a4Bracket_skew_12, a4Bracket_skew_23,
   a4Bracket_jacobi⟩

private theorem a4Bracket_skew_dot (a b x y : Vec4) :
    dot4 (a4Bracket a b x) y = -dot4 x (a4Bracket a b y) := by
  simp only [dot4, a4Bracket]
  ring

private def areaSq (a b : Vec4) : ℝ :=
  dot4 a a * dot4 b b - dot4 a b * dot4 a b

private theorem a4Bracket_cubic (a b x : Vec4) :
    a4Bracket a b (a4Bracket a b (a4Bracket a b x)) =
      -(areaSq a b) • a4Bracket a b x := by
  apply fin4_ext <;> (simp only [a4Bracket, areaSq, dot4, Pi.smul_apply, smul_eq_mul]; ring)

private theorem areaSq_lagrange (a b : Vec4) :
    areaSq a b =
      (a 0 * b 1 - a 1 * b 0) ^ 2 +
      (a 0 * b 2 - a 2 * b 0) ^ 2 +
      (a 0 * b 3 - a 3 * b 0) ^ 2 +
      (a 1 * b 2 - a 2 * b 1) ^ 2 +
      (a 1 * b 3 - a 3 * b 1) ^ 2 +
      (a 2 * b 3 - a 3 * b 2) ^ 2 := by
  simp only [areaSq, dot4]
  ring

private theorem areaSq_nonneg (a b : Vec4) : 0 ≤ areaSq a b := by
  rw [areaSq_lagrange]
  positivity

private theorem areaSq_comm (a b : Vec4) : areaSq b a = areaSq a b := by
  simp only [areaSq, dot4]
  ring

private theorem areaSq_smul_left (t : ℝ) (a b : Vec4) :
    areaSq (t • a) b = t ^ 2 * areaSq a b := by
  simp only [areaSq, dot4, Pi.smul_apply, smul_eq_mul]
  ring

private theorem areaSq_smul_mid (t : ℝ) (a b : Vec4) :
    areaSq a (t • b) = t ^ 2 * areaSq a b := by
  simp only [areaSq, dot4, Pi.smul_apply, smul_eq_mul]
  ring

private theorem a4Bracket_eq_zero_of_areaSq_eq_zero (a b x : Vec4) (h : areaSq a b = 0) :
    a4Bracket a b x = 0 := by
  rw [areaSq_lagrange] at h
  have hs01 := sq_nonneg (a 0 * b 1 - a 1 * b 0)
  have hs02 := sq_nonneg (a 0 * b 2 - a 2 * b 0)
  have hs03 := sq_nonneg (a 0 * b 3 - a 3 * b 0)
  have hs12 := sq_nonneg (a 1 * b 2 - a 2 * b 1)
  have hs13 := sq_nonneg (a 1 * b 3 - a 3 * b 1)
  have hs23 := sq_nonneg (a 2 * b 3 - a 3 * b 2)
  have h01 : a 0 * b 1 - a 1 * b 0 = 0 := by nlinarith
  have h02 : a 0 * b 2 - a 2 * b 0 = 0 := by nlinarith
  have h03 : a 0 * b 3 - a 3 * b 0 = 0 := by nlinarith
  have h12 : a 1 * b 2 - a 2 * b 1 = 0 := by nlinarith
  have h13 : a 1 * b 3 - a 3 * b 1 = 0 := by nlinarith
  have h23 : a 2 * b 3 - a 3 * b 2 = 0 := by nlinarith
  apply fin4_ext
  · simp only [a4Bracket, Pi.zero_apply]
    linear_combination x 3 * h12 - x 2 * h13 + x 1 * h23
  · simp only [a4Bracket, Pi.zero_apply]
    linear_combination -x 3 * h02 + x 2 * h03 - x 0 * h23
  · simp only [a4Bracket, Pi.zero_apply]
    linear_combination x 3 * h01 - x 1 * h03 + x 0 * h13
  · simp only [a4Bracket, Pi.zero_apply]
    linear_combination -x 2 * h01 + x 1 * h02 - x 0 * h12

private theorem a4Bracket_self_12 (a x : Vec4) : a4Bracket a a x = 0 := by
  apply fin4_ext <;> (simp only [a4Bracket, Pi.zero_apply]; ring)

private theorem a4Bracket_self_23 (a x : Vec4) : a4Bracket a x x = 0 := by
  apply fin4_ext <;> (simp only [a4Bracket, Pi.zero_apply]; ring)

private theorem a4Bracket_self_13 (b x : Vec4) : a4Bracket x b x = 0 := by
  apply fin4_ext <;> (simp only [a4Bracket, Pi.zero_apply]; ring)

private theorem a4Bracket_zero_left (b x : Vec4) : a4Bracket 0 b x = 0 := by
  apply fin4_ext <;> (simp only [a4Bracket, Pi.zero_apply]; ring)

private theorem a4Bracket_zero_mid (a x : Vec4) : a4Bracket a 0 x = 0 := by
  apply fin4_ext <;> (simp only [a4Bracket, Pi.zero_apply]; ring)

private theorem a4Bracket_zero_right (a b : Vec4) : a4Bracket a b 0 = 0 := by
  apply fin4_ext <;> (simp only [a4Bracket, Pi.zero_apply]; ring)

-- ============================================================================
-- Section 2: Rodrigues Exponential `a4Mu` & Orthogonal Symmetry
-- ============================================================================

private noncomputable def areaNorm (a b : Vec4) : ℝ :=
  Real.sqrt (areaSq a b)

private noncomputable def sinc (r : ℝ) : ℝ :=
  if r = 0 then 1 else Real.sin r / r

private noncomputable def cosc (r : ℝ) : ℝ :=
  if r = 0 then (1 : ℝ) / 2 else (1 - Real.cos r) / (r * r)

/-- Explicit inner-exponential ternary operation `μ(a, b, x) = exp(ad(a, b))(x)` on `ℝ^4`. -/
private noncomputable def a4Mu (a b x : Vec4) : Vec4 :=
  x + sinc (areaNorm a b) • a4Bracket a b x +
    cosc (areaNorm a b) • a4Bracket a b (a4Bracket a b x)

private theorem areaNorm_sq (a b : Vec4) :
    areaNorm a b * areaNorm a b = areaSq a b :=
  Real.mul_self_sqrt (areaSq_nonneg a b)

private theorem areaNorm_comm (a b : Vec4) : areaNorm b a = areaNorm a b := by
  simp only [areaNorm, areaSq_comm]

private theorem areaNorm_eq_zero_iff (a b : Vec4) :
    areaNorm a b = 0 ↔ areaSq a b = 0 := by
  constructor
  · intro h
    rw [← areaNorm_sq a b, h, mul_zero]
  · intro h
    simp [areaNorm, h]

private theorem rodrigues_trig_id {r : ℝ} (hr : r ≠ 0) :
    2 * cosc r - sinc r * sinc r - cosc r * cosc r * (r * r) = 0 := by
  simp only [sinc, cosc, if_neg hr]
  have hr2 : r * r ≠ 0 := mul_ne_zero hr hr
  field_simp [hr, hr2]
  have hsc := Real.sin_sq_add_cos_sq r
  nlinarith

private theorem a4Mu_add (a b x y : Vec4) :
    a4Mu a b (x + y) = a4Mu a b x + a4Mu a b y := by
  simp only [a4Mu, a4Bracket_add_right, smul_add]
  abel

private theorem a4Mu_smul (c : ℝ) (a b x : Vec4) :
    a4Mu a b (c • x) = c • a4Mu a b x := by
  simp only [a4Mu, a4Bracket_smul_right, smul_add, smul_comm c]

private theorem a4Mu_zero_right (a b : Vec4) : a4Mu a b 0 = 0 := by
  simp [a4Mu, a4Bracket_zero_right]

private theorem a4Mu_zero_left (b x : Vec4) : a4Mu 0 b x = x := by
  simp [a4Mu, a4Bracket_zero_left]

private theorem a4Mu_zero_mid (a x : Vec4) : a4Mu a 0 x = x := by
  simp [a4Mu, a4Bracket_zero_mid]

private theorem a4Mu_diag (a x : Vec4) : a4Mu a a x = x := by
  simp [a4Mu, a4Bracket_self_12]

private theorem a4Mu_idem_right (a x : Vec4) : a4Mu a x x = x := by
  simp [a4Mu, a4Bracket_self_23, a4Bracket_zero_right]

private theorem a4Mu_idem_left (b x : Vec4) : a4Mu x b x = x := by
  simp [a4Mu, a4Bracket_self_13, a4Bracket_zero_right]

private theorem a4Mu_neg_left_eq_swap (a b x : Vec4) :
    a4Mu ((-1 : ℝ) • a) b x = a4Mu b a x := by
  have hsq : areaSq ((-1 : ℝ) • a) b = areaSq b a := by
    rw [areaSq_smul_left, areaSq_comm]
    ring
  have hnorm : areaNorm ((-1 : ℝ) • a) b = areaNorm b a := by
    simp only [areaNorm, hsq]
  have hbr : ∀ u, a4Bracket ((-1 : ℝ) • a) b u = a4Bracket b a u := by
    intro u
    rw [a4Bracket_smul_left, a4Bracket_skew_12, neg_one_smul, neg_neg]
  simp only [a4Mu, hnorm, hbr]

private theorem a4Mu_swap_inv (a b x : Vec4) :
    a4Mu b a (a4Mu a b x) = x := by
  by_cases hr : areaNorm a b = 0
  · have hsq : areaSq a b = 0 := (areaNorm_eq_zero_iff a b).mp hr
    have hsq' : areaSq b a = 0 := by rw [areaSq_comm]; exact hsq
    simp only [a4Mu, a4Bracket_eq_zero_of_areaSq_eq_zero a b _ hsq,
      a4Bracket_eq_zero_of_areaSq_eq_zero b a _ hsq', smul_zero, add_zero]
  · set r := areaNorm a b
    set s := sinc r
    set c := cosc r
    set d1 := a4Bracket a b x
    set d2 := a4Bracket a b d1
    have hd3 : a4Bracket a b d2 = -(r * r) • d1 := by
      rw [areaNorm_sq]
      exact a4Bracket_cubic a b x
    have hd4 : a4Bracket a b (a4Bracket a b d2) = -(r * r) • d2 := by
      rw [hd3, a4Bracket_smul_right]
    have hba : ∀ u, a4Bracket b a u = -a4Bracket a b u := fun u => a4Bracket_skew_12 a b u
    have hba2 : ∀ u, a4Bracket b a (a4Bracket b a u) = a4Bracket a b (a4Bracket a b u) := by
      intro u
      rw [hba, hba, show -a4Bracket a b u = (-1 : ℝ) • a4Bracket a b u by simp,
        a4Bracket_smul_right, neg_one_smul, neg_neg]
    have htrig := rodrigues_trig_id hr
    have hr' : areaNorm b a = r := areaNorm_comm a b
    rw [a4Mu, hr', hba2, hba]
    simp only [a4Mu, a4Bracket_add_right, a4Bracket_smul_right]
    change x + s • d1 + c • d2 + s • -(d1 + s • d2 + c • a4Bracket a b d2) +
      c • (d2 + s • a4Bracket a b d2 + c • a4Bracket a b (a4Bracket a b d2)) = x
    rw [hd4, hd3]
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    linear_combination htrig * d2 k

private theorem dot4_add_left (x y z : Vec4) : dot4 (x + y) z = dot4 x z + dot4 y z := by
  simp only [dot4, Pi.add_apply]; ring

private theorem dot4_add_right (x y z : Vec4) : dot4 x (y + z) = dot4 x y + dot4 x z := by
  simp only [dot4, Pi.add_apply]; ring

private theorem dot4_smul_left (c : ℝ) (x y : Vec4) : dot4 (c • x) y = c * dot4 x y := by
  simp only [dot4, Pi.smul_apply, smul_eq_mul]; ring

private theorem dot4_smul_right (c : ℝ) (x y : Vec4) : dot4 x (c • y) = c * dot4 x y := by
  simp only [dot4, Pi.smul_apply, smul_eq_mul]; ring

private theorem a4Mu_dot4 (a b x y : Vec4) :
    dot4 (a4Mu a b x) (a4Mu a b y) = dot4 x y := by
  by_cases hr : areaNorm a b = 0
  · have hsq : areaSq a b = 0 := (areaNorm_eq_zero_iff a b).mp hr
    simp only [a4Mu, a4Bracket_eq_zero_of_areaSq_eq_zero a b _ hsq, smul_zero, add_zero]
  · set r := areaNorm a b
    set s := sinc r
    set c := cosc r
    set dx := a4Bracket a b x
    set d2x := a4Bracket a b dx
    set dy := a4Bracket a b y
    set d2y := a4Bracket a b dy
    have h1 : dot4 dx y = -dot4 x dy := a4Bracket_skew_dot a b x y
    have h2 : dot4 d2x y = dot4 x d2y := by
      rw [a4Bracket_skew_dot, a4Bracket_skew_dot, neg_neg]
    have h3 : dot4 dx dy = -dot4 x d2y := a4Bracket_skew_dot a b x dy
    have h4 : dot4 dx d2y = (r * r) * dot4 x dy := by
      rw [a4Bracket_skew_dot, a4Bracket_cubic, ← areaNorm_sq, dot4_smul_right]
      ring
    have h5 : dot4 d2x dy = -(r * r) * dot4 x dy := by
      rw [a4Bracket_skew_dot, h4]
      ring
    have h6 : dot4 d2x d2y = -(r * r) * dot4 x d2y := by
      rw [a4Bracket_skew_dot, a4Bracket_cubic, ← areaNorm_sq, dot4_smul_right, h3]
      ring
    have htrig := rodrigues_trig_id hr
    simp only [a4Mu, dot4_add_left, dot4_add_right, dot4_smul_left, dot4_smul_right]
    rw [h1, h2, h3, h4, h5, h6]
    linear_combination htrig * dot4 x d2y

-- ============================================================================
-- Section 3: Global Integral Curve `HasDerivAt`, Automorphism & SD
-- ============================================================================

private theorem a4Mu_smul_left (a b x : Vec4) (t : ℝ) :
    a4Mu (t • a) b x =
      if areaNorm a b = 0 then x
      else x + (Real.sin (t * areaNorm a b) / areaNorm a b) • a4Bracket a b x +
        ((1 - Real.cos (t * areaNorm a b)) / (areaNorm a b * areaNorm a b)) •
          a4Bracket a b (a4Bracket a b x) := by
  by_cases hr : areaNorm a b = 0
  · simp only [if_pos hr]
    have hsq : areaSq a b = 0 := (areaNorm_eq_zero_iff a b).mp hr
    have hsqt : areaSq (t • a) b = 0 := by rw [areaSq_smul_left, hsq, mul_zero]
    simp only [a4Mu, a4Bracket_eq_zero_of_areaSq_eq_zero (t • a) b _ hsqt, smul_zero, add_zero]
  · simp only [if_neg hr]
    set r := areaNorm a b
    have hnorm : areaNorm (t • a) b = |t| * r := by
      simp only [areaNorm, r, areaSq_smul_left]
      rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
    by_cases ht : t = 0
    · subst ht
      simp [a4Mu_zero_left]
    · have htr : |t| * r ≠ 0 := mul_ne_zero (abs_ne_zero.mpr ht) hr
      have hbr1 : a4Bracket (t • a) b x = t • a4Bracket a b x := a4Bracket_smul_left t a b x
      have hbr2 : a4Bracket (t • a) b (a4Bracket (t • a) b x) =
          (t * t) • a4Bracket a b (a4Bracket a b x) := by
        rw [hbr1, a4Bracket_smul_left, a4Bracket_smul_right, smul_smul]
      have hsinc : sinc (|t| * r) * t = Real.sin (t * r) / r := by
        simp only [sinc, if_neg htr]
        rcases lt_or_gt_of_ne ht with hneg | hpos
        · rw [abs_of_neg hneg]
          have hsin : Real.sin (-t * r) = -Real.sin (t * r) := by
            rw [show -t * r = -(t * r) by ring, Real.sin_neg]
          rw [hsin]
          field_simp [ht, hr]
        · rw [abs_of_pos hpos]
          field_simp [ht, hr]
      have hcosc : cosc (|t| * r) * (t * t) = (1 - Real.cos (t * r)) / (r * r) := by
        simp only [cosc, if_neg htr]
        rcases lt_or_gt_of_ne ht with hneg | hpos
        · rw [abs_of_neg hneg]
          have hcos : Real.cos (-t * r) = Real.cos (t * r) := by
            rw [show -t * r = -(t * r) by ring, Real.cos_neg]
          rw [hcos]
          field_simp [ht, hr]
        · rw [abs_of_pos hpos]
          field_simp [ht, hr]
      rw [a4Mu, hnorm, hbr2, hbr1, smul_smul, smul_smul, hsinc, hcosc]

private theorem a4Mu_smul_comm (a b x : Vec4) (s t : ℝ) :
    a4Mu (s • a) (t • b) x = a4Mu (t • (s • a)) b x := by
  have hsq : areaSq (s • a) (t • b) = areaSq (t • (s • a)) b := by
    rw [areaSq_smul_mid, areaSq_smul_left, areaSq_smul_left, areaSq_smul_left]
  have hnorm : areaNorm (s • a) (t • b) = areaNorm (t • (s • a)) b := by
    simp only [areaNorm, hsq]
  have hbr : ∀ u, a4Bracket (s • a) (t • b) u = a4Bracket (t • (s • a)) b u := by
    intro u
    rw [a4Bracket_smul_mid, a4Bracket_smul_left, a4Bracket_smul_left, a4Bracket_smul_left,
      smul_smul]
  simp only [a4Mu, hnorm, hbr]

private theorem a4Mu_hasDerivAt (a b x : Vec4) (t : ℝ) (k : Fin 4) :
    HasDerivAt (fun τ : ℝ => a4Mu (τ • a) b x k) (a4Bracket a b (a4Mu (t • a) b x) k) t := by
  by_cases hr : areaNorm a b = 0
  · have hsq : areaSq a b = 0 := (areaNorm_eq_zero_iff a b).mp hr
    have hfun : (fun τ : ℝ => a4Mu (τ • a) b x k) = fun _ => x k := by
      funext τ
      rw [a4Mu_smul_left, if_pos hr]
    rw [hfun, a4Bracket_eq_zero_of_areaSq_eq_zero a b _ hsq]
    exact hasDerivAt_const t (x k)
  · set r := areaNorm a b
    have hfun : (fun τ : ℝ => a4Mu (τ • a) b x k) =
        fun τ : ℝ =>
          x k + (Real.sin (τ * r) / r) * a4Bracket a b x k +
          ((1 - Real.cos (τ * r)) / (r * r)) * a4Bracket a b (a4Bracket a b x) k := by
      funext τ
      rw [a4Mu_smul_left, if_neg hr]
      rfl
    rw [hfun]
    have hmul : HasDerivAt (fun τ : ℝ => τ * r) r t := by
      simpa using (hasDerivAt_id t).mul_const r
    have hsin : HasDerivAt (fun τ : ℝ => Real.sin (τ * r)) (Real.cos (t * r) * r) t :=
      hmul.sin
    have hcos : HasDerivAt (fun τ : ℝ => Real.cos (τ * r)) (-Real.sin (t * r) * r) t :=
      hmul.cos
    have hterm1 : HasDerivAt (fun τ : ℝ => (Real.sin (τ * r) / r) * a4Bracket a b x k)
        ((Real.cos (t * r) * r / r) * a4Bracket a b x k) t :=
      (hsin.div_const r).mul_const (a4Bracket a b x k)
    have hterm2 : HasDerivAt
        (fun τ : ℝ => ((1 - Real.cos (τ * r)) / (r * r)) * a4Bracket a b (a4Bracket a b x) k)
        ((-(-Real.sin (t * r) * r) / (r * r)) * a4Bracket a b (a4Bracket a b x) k) t :=
      (((hcos.const_sub 1).div_const (r * r)).mul_const (a4Bracket a b (a4Bracket a b x) k))
    have htot := ((hasDerivAt_const t (x k)).add hterm1).add hterm2
    have hrhs :
        0 + (Real.cos (t * r) * r / r) * a4Bracket a b x k +
        (-(-Real.sin (t * r) * r) / (r * r)) * a4Bracket a b (a4Bracket a b x) k =
        a4Bracket a b (a4Mu (t • a) b x) k := by
      rw [a4Mu_smul_left, if_neg hr, a4Bracket_add_right, a4Bracket_add_right,
        a4Bracket_smul_right, a4Bracket_smul_right, a4Bracket_cubic, ← areaNorm_sq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change 0 + Real.cos (t * r) * r / r * a4Bracket a b x k +
          -(-Real.sin (t * r) * r) / (r * r) * a4Bracket a b (a4Bracket a b x) k =
        a4Bracket a b x k + Real.sin (t * r) / r * a4Bracket a b (a4Bracket a b x) k +
          (1 - Real.cos (t * r)) / (r * r) * (-(r * r) * a4Bracket a b x k)
      field_simp [hr]
      ring
    rw [← hrhs]
    exact htot

private theorem a4Mu_hasDerivAt_zero (a b x : Vec4) (k : Fin 4) :
    HasDerivAt (fun τ : ℝ => a4Mu (τ • a) b x k) (a4Bracket a b x k) 0 := by
  have h := a4Mu_hasDerivAt a b x 0 k
  simpa [a4Mu_zero_left] using h

private theorem a4Mu_mixed_hasDerivAt_zero (a b x : Vec4) (s : ℝ) (k : Fin 4) :
    HasDerivAt (fun τ : ℝ => a4Mu (s • a) (τ • b) x k) (s * a4Bracket a b x k) 0 := by
  have hfun : (fun τ : ℝ => a4Mu (s • a) (τ • b) x k) =
      fun τ : ℝ => a4Mu (τ • (s • a)) b x k := by
    funext τ
    rw [a4Mu_smul_comm]
  rw [hfun]
  have h := a4Mu_hasDerivAt_zero (s • a) b x k
  rwa [a4Bracket_smul_left, Pi.smul_apply, smul_eq_mul] at h

private def stdE4 (j : Fin 4) : Vec4 :=
  fun i => if i = j then 1 else 0

private theorem vec4_decomp (y : Vec4) :
    y = y 0 • stdE4 0 + y 1 • stdE4 1 + y 2 • stdE4 2 + y 3 • stdE4 3 := by
  apply fin4_ext <;> simp [stdE4]

private theorem a4Mu_comm_bracket (a b x : Vec4) (t : ℝ) :
    a4Bracket a b (a4Mu (t • a) b x) = a4Mu (t • a) b (a4Bracket a b x) := by
  by_cases hr : areaNorm a b = 0
  · have hsq : areaSq a b = 0 := (areaNorm_eq_zero_iff a b).mp hr
    rw [a4Mu_smul_left, if_pos hr, a4Mu_smul_left, if_pos hr]
  · rw [a4Mu_smul_left, if_neg hr, a4Mu_smul_left, if_neg hr,
      a4Bracket_add_right, a4Bracket_add_right, a4Bracket_smul_right, a4Bracket_smul_right]

private theorem a4Mu_neg_comp_hasDerivAt (a b : Vec4) (y : ℝ → Vec4) (y' : Vec4) (t : ℝ)
    (hy : ∀ j : Fin 4, HasDerivAt (fun τ => y τ j) (y' j) t) (k : Fin 4) :
    HasDerivAt (fun τ => a4Mu ((-τ) • a) b (y τ) k)
      (a4Mu ((-t) • a) b (y' - a4Bracket a b (y t)) k) t := by
  have hmat : ∀ j : Fin 4,
      HasDerivAt (fun τ => a4Mu ((-τ) • a) b (stdE4 j) k)
        (-(a4Bracket a b (a4Mu ((-t) • a) b (stdE4 j)) k)) t := by
    intro j
    have h1 := (a4Mu_hasDerivAt a b (stdE4 j) (-t) k).comp t (hasDerivAt_neg t)
    exact h1.congr_deriv (by ring)
  have hfun : (fun τ => a4Mu ((-τ) • a) b (y τ) k) =
      fun τ =>
        y τ 0 * a4Mu ((-τ) • a) b (stdE4 0) k +
        y τ 1 * a4Mu ((-τ) • a) b (stdE4 1) k +
        y τ 2 * a4Mu ((-τ) • a) b (stdE4 2) k +
        y τ 3 * a4Mu ((-τ) • a) b (stdE4 3) k := by
    funext τ
    conv_lhs => rw [vec4_decomp (y τ)]
    simp only [a4Mu_add, a4Mu_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  have hd0 := (hy 0).mul (hmat 0)
  have hd1 := (hy 1).mul (hmat 1)
  have hd2 := (hy 2).mul (hmat 2)
  have hd3 := (hy 3).mul (hmat 3)
  have htot := ((hd0.add hd1).add hd2).add hd3
  have hrhs :
      (y' 0 * a4Mu ((-t) • a) b (stdE4 0) k + y t 0 * -(a4Bracket a b (a4Mu ((-t) • a) b (stdE4 0)) k)) +
      (y' 1 * a4Mu ((-t) • a) b (stdE4 1) k + y t 1 * -(a4Bracket a b (a4Mu ((-t) • a) b (stdE4 1)) k)) +
      (y' 2 * a4Mu ((-t) • a) b (stdE4 2) k + y t 2 * -(a4Bracket a b (a4Mu ((-t) • a) b (stdE4 2)) k)) +
      (y' 3 * a4Mu ((-t) • a) b (stdE4 3) k + y t 3 * -(a4Bracket a b (a4Mu ((-t) • a) b (stdE4 3)) k)) =
      a4Mu ((-t) • a) b (y' - a4Bracket a b (y t)) k := by
    have hsub : y' - a4Bracket a b (y t) = y' + (-1 : ℝ) • a4Bracket a b (y t) := by
      funext i; simp [sub_eq_add_neg]
    rw [hsub, a4Mu_add, a4Mu_smul]
    conv_rhs =>
      rw [vec4_decomp y', a4Mu_add, a4Mu_add, a4Mu_add,
        a4Mu_smul, a4Mu_smul, a4Mu_smul, a4Mu_smul]
    have hcomm : ∀ j, a4Bracket a b (a4Mu ((-t) • a) b (stdE4 j)) =
        a4Mu ((-t) • a) b (a4Bracket a b (stdE4 j)) :=
      fun j => a4Mu_comm_bracket a b (stdE4 j) (-t)
    rw [hcomm 0, hcomm 1, hcomm 2, hcomm 3]
    have hybr : a4Mu ((-t) • a) b (a4Bracket a b (y t)) =
        y t 0 • a4Mu ((-t) • a) b (a4Bracket a b (stdE4 0)) +
        y t 1 • a4Mu ((-t) • a) b (a4Bracket a b (stdE4 1)) +
        y t 2 • a4Mu ((-t) • a) b (a4Bracket a b (stdE4 2)) +
        y t 3 • a4Mu ((-t) • a) b (a4Bracket a b (stdE4 3)) := by
      conv_lhs => rw [vec4_decomp (y t)]
      simp only [a4Bracket_add_right, a4Bracket_smul_right, a4Mu_add, a4Mu_smul]
    rw [hybr]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← hrhs]
  exact htot

private theorem det3_hasDerivAt {x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : ℝ → ℝ}
    {x₁' x₂' x₃' y₁' y₂' y₃' z₁' z₂' z₃' t : ℝ}
    (hx₁ : HasDerivAt x₁ x₁' t) (hx₂ : HasDerivAt x₂ x₂' t) (hx₃ : HasDerivAt x₃ x₃' t)
    (hy₁ : HasDerivAt y₁ y₁' t) (hy₂ : HasDerivAt y₂ y₂' t) (hy₃ : HasDerivAt y₃ y₃' t)
    (hz₁ : HasDerivAt z₁ z₁' t) (hz₂ : HasDerivAt z₂ z₂' t) (hz₃ : HasDerivAt z₃ z₃' t) :
    HasDerivAt
      (fun τ =>
        x₁ τ * (y₂ τ * z₃ τ - y₃ τ * z₂ τ) -
        x₂ τ * (y₁ τ * z₃ τ - y₃ τ * z₁ τ) +
        x₃ τ * (y₁ τ * z₂ τ - y₂ τ * z₁ τ))
      ((x₁' * (y₂ t * z₃ t - y₃ t * z₂ t) - x₂' * (y₁ t * z₃ t - y₃ t * z₁ t) +
          x₃' * (y₁ t * z₂ t - y₂ t * z₁ t)) +
       (x₁ t * (y₂' * z₃ t - y₃' * z₂ t) - x₂ t * (y₁' * z₃ t - y₃' * z₁ t) +
          x₃ t * (y₁' * z₂ t - y₂' * z₁ t)) +
       (x₁ t * (y₂ t * z₃' - y₃ t * z₂') - x₂ t * (y₁ t * z₃' - y₃ t * z₁') +
          x₃ t * (y₁ t * z₂' - y₂ t * z₁'))) t := by
  have h1 := hx₁.mul ((hy₂.mul hz₃).sub (hy₃.mul hz₂))
  have h2 := hx₂.mul ((hy₁.mul hz₃).sub (hy₃.mul hz₁))
  have h3 := hx₃.mul ((hy₁.mul hz₂).sub (hy₂.mul hz₁))
  exact ((h1.sub h2).add h3).congr_deriv (by simp only [Pi.sub_apply, Pi.mul_apply]; ring)

private theorem a4Bracket_comp_hasDerivAt {u v w : ℝ → Vec4} {u' v' w' : Vec4} {t : ℝ}
    (hu : ∀ j, HasDerivAt (fun τ => u τ j) (u' j) t)
    (hv : ∀ j, HasDerivAt (fun τ => v τ j) (v' j) t)
    (hw : ∀ j, HasDerivAt (fun τ => w τ j) (w' j) t) (k : Fin 4) :
    HasDerivAt (fun τ => a4Bracket (u τ) (v τ) (w τ) k)
      ((a4Bracket u' (v t) (w t) + a4Bracket (u t) v' (w t) + a4Bracket (u t) (v t) w') k) t := by
  match k with
  | ⟨0, _⟩ =>
      exact (det3_hasDerivAt (hu 1) (hu 2) (hu 3) (hv 1) (hv 2) (hv 3) (hw 1) (hw 2) (hw 3)).congr_deriv
        (by simp only [a4Bracket, Pi.add_apply])
  | ⟨1, _⟩ =>
      exact (det3_hasDerivAt (hu 0) (hu 2) (hu 3) (hv 0) (hv 2) (hv 3) (hw 0) (hw 2) (hw 3)).neg.congr_deriv
        (by simp only [a4Bracket, Pi.add_apply]; ring)
  | ⟨2, _⟩ =>
      exact (det3_hasDerivAt (hu 0) (hu 1) (hu 3) (hv 0) (hv 1) (hv 3) (hw 0) (hw 1) (hw 3)).congr_deriv
        (by simp only [a4Bracket, Pi.add_apply])
  | ⟨3, _⟩ =>
      exact (det3_hasDerivAt (hu 0) (hu 1) (hu 2) (hv 0) (hv 1) (hv 2) (hw 0) (hw 1) (hw 2)).neg.congr_deriv
        (by simp only [a4Bracket, Pi.add_apply]; ring)

private theorem a4Mu_map_bracket (a b u v w : Vec4) :
    a4Mu a b (a4Bracket u v w) = a4Bracket (a4Mu a b u) (a4Mu a b v) (a4Mu a b w) := by
  let y : ℝ → Vec4 := fun τ =>
    a4Bracket (a4Mu (τ • a) b u) (a4Mu (τ • a) b v) (a4Mu (τ • a) b w)
  have hconst : ∀ k : Fin 4,
      a4Mu ((-1 : ℝ) • a) b (y 1) k = a4Mu ((-0 : ℝ) • a) b (y 0) k := by
    intro k
    have hderiv : ∀ t : ℝ, HasDerivAt (fun τ => a4Mu ((-τ) • a) b (y τ) k) 0 t := by
      intro t
      have hy : ∀ j, HasDerivAt (fun τ => y τ j) (a4Bracket a b (y t) j) t := by
        intro j
        have hbr := a4Bracket_comp_hasDerivAt
          (fun i => a4Mu_hasDerivAt a b u t i)
          (fun i => a4Mu_hasDerivAt a b v t i)
          (fun i => a4Mu_hasDerivAt a b w t i) j
        rwa [← a4Bracket_jacobi a b (a4Mu (t • a) b u) (a4Mu (t • a) b v) (a4Mu (t • a) b w)] at hbr
      have hz := a4Mu_neg_comp_hasDerivAt a b y (a4Bracket a b (y t)) t hy k
      simpa [sub_self, a4Mu_zero_right] using hz
    exact is_const_of_deriv_eq_zero
      (fun t => (hderiv t).differentiableAt)
      (fun t => (hderiv t).deriv) 1 0
  have heq : a4Mu b a (a4Bracket (a4Mu a b u) (a4Mu a b v) (a4Mu a b w)) = a4Bracket u v w := by
    funext k
    have hk := hconst k
    simp only [y, one_smul, neg_zero, zero_smul, a4Mu_zero_left] at hk
    rwa [a4Mu_neg_left_eq_swap] at hk
  have hinv := congrArg (a4Mu a b) heq
  rw [a4Mu_swap_inv b a] at hinv
  exact hinv.symm

private theorem a4Mu_sd (a b c d x : Vec4) :
    a4Mu a b (a4Mu c d x) = a4Mu (a4Mu a b c) (a4Mu a b d) (a4Mu a b x) := by
  have hsq : areaSq (a4Mu a b c) (a4Mu a b d) = areaSq c d := by
    simp only [areaSq, a4Mu_dot4]
  have hnorm : areaNorm (a4Mu a b c) (a4Mu a b d) = areaNorm c d := by
    simp only [areaNorm, hsq]
  conv_lhs => arg 3; rw [a4Mu]
  rw [a4Mu_add, a4Mu_add, a4Mu_smul, a4Mu_smul, a4Mu_map_bracket, a4Mu_map_bracket,
    a4Mu_map_bracket, ← hnorm]
  rfl

private theorem a4Mu_isPointedTernaryQuandle :
    IsPointedTernaryQuandle Vec4 0 a4Mu :=
  ⟨a4Mu_sd, a4Mu_swap_inv, a4Mu_diag, a4Mu_idem_right, a4Mu_idem_left,
   a4Mu_zero_right, a4Mu_zero_left, a4Mu_zero_mid⟩

end OMA.P_mo_506523

-- ============================================================================
-- Section 4: Main Theorem
-- ============================================================================

open OMA.S_mo_506523 OMA.P_mo_506523 in
theorem OMA.solution : type_of% @OMA.S_mo_506523.main := by
  refine ⟨a4Bracket_isTernaryLie, a4Bracket_skew_dot, a4Bracket_cubic, ?_, ?_⟩
  · refine ⟨a4Mu, a4Mu_isPointedTernaryQuandle, a4Mu_add, a4Mu_smul, a4Mu_dot4,
      a4Mu_map_bracket, a4Mu_hasDerivAt, a4Mu_hasDerivAt_zero, a4Mu_mixed_hasDerivAt_zero⟩
  · intro n br hbr x y a b c
    have hjac := hbr.2.2.2.2.2.2.2.2 x y a b c
    exact sub_eq_of_eq_add hjac
