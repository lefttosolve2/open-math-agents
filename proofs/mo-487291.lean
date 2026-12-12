import OMAStatements.S_mo_487291
import Mathlib

/-!
# Disproof of MO 487291

We disprove `OMA.S_mo_487291.main` using the supersingular elliptic curve
`E3 : y^2 = x^3 - x` over `k3 = AlgebraicClosure (ZMod 3)`, the supersingular abelian
surface `A = E3 × E3`, the product-polarization ample divisor
`D = ({P₀} × E3) + (E3 × {P₀})` at `P₀ = (0, 0)`, and the rank-2 direct summand
`G = ZHatPrimeTo 3 · (e₁, 0) ⊕ ZHatPrimeTo 3 · (0, e₁) ⊆ T(E3 × E3)^{(3')}`
where `(e₁, e₂)` is a `ZHatPrimeTo 3`-basis of `T(E3)^{(3')}` with `(e₁)_2 = Q₁ = (1, 0)`
and `(e₂)_2 = P₀ = (0, 0)`.
-/

open scoped Classical DirectSum
open Polynomial WeierstrassCurve

namespace MO487291Proof
open OMA.S_mo_487291


abbrev k3 : Type := AlgebraicClosure (ZMod 3)

instance : CharP k3 3 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 3) k3).injective 3

/-- The supersingular elliptic curve `y² = x³ - x` over `𝔽_3`. -/
def E3Z : WeierstrassCurve (ZMod 3) where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -1
  a₆ := 0

/-- Base change of `E3Z` to `k3 = AlgebraicClosure (ZMod 3)`. -/
noncomputable def E3 : WeierstrassCurve k3 := E3Z.baseChange k3

lemma E3Z_Δ : E3Z.Δ = 1 := by decide

lemma E3_Δ : E3.Δ = 1 := by
  change (E3Z.map (algebraMap (ZMod 3) k3)).Δ = 1
  rw [WeierstrassCurve.map_Δ, E3Z_Δ, map_one]

instance instE3IsElliptic : E3.IsElliptic := ⟨by rw [E3_Δ]; exact isUnit_one⟩

lemma E3_a1 : E3.toAffine.a₁ = 0 := by
  simp [E3, E3Z, WeierstrassCurve.baseChange, WeierstrassCurve.map]
lemma E3_a2 : E3.toAffine.a₂ = 0 := by
  simp [E3, E3Z, WeierstrassCurve.baseChange, WeierstrassCurve.map]
lemma E3_a3 : E3.toAffine.a₃ = 0 := by
  simp [E3, E3Z, WeierstrassCurve.baseChange, WeierstrassCurve.map]
lemma E3_a4 : E3.toAffine.a₄ = -1 := by
  simp [E3, E3Z, WeierstrassCurve.baseChange, WeierstrassCurve.map]
lemma E3_a6 : E3.toAffine.a₆ = 0 := by
  simp [E3, E3Z, WeierstrassCurve.baseChange, WeierstrassCurve.map]

lemma char3_three_eq_zero : (3 : k3) = 0 := CharP.cast_eq_zero k3 3

lemma char3_two_eq_neg_one : (2 : k3) = -1 := by
  have h3 : (3 : k3) = 0 := char3_three_eq_zero
  linear_combination h3

lemma E3_equation_iff (x y : k3) : E3.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [E3_a1, E3_a2, E3_a3, E3_a4, E3_a6, sub_eq_add_neg]

lemma E3_nonsingular_iff (x y : k3) : E3.toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 - x := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, E3_equation_iff]
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    left
    simp [E3_a1, E3_a2, E3_a4, char3_three_eq_zero]

lemma E3_negY (x y : k3) : E3.toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, E3_a1, E3_a3]

lemma E3_addX (x₁ x₂ ℓ : k3) : E3.toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  simp [WeierstrassCurve.Affine.addX, E3_a1, E3_a2]

lemma E3_addY (x₁ x₂ y₁ ℓ : k3) :
    E3.toAffine.addY x₁ x₂ y₁ ℓ = -(ℓ * (E3.toAffine.addX x₁ x₂ ℓ - x₁) + y₁) := by
  simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, E3_a1, E3_a3]

/-- The Frobenius `ZMod 3`-algebra endomorphism `x ↦ x^3` on `k3`. -/
noncomputable def frobAlg : k3 →ₐ[ZMod 3] k3 where
  toRingHom := frobenius k3 3
  commutes' r := by
    change (algebraMap (ZMod 3) k3 r) ^ 3 = algebraMap (ZMod 3) k3 r
    rw [← map_pow, ZMod.pow_card]

/-- The Frobenius group endomorphism on `E3.toAffine.Point`. -/
noncomputable def Phi : E3.toAffine.Point →+ E3.toAffine.Point :=
  WeierstrassCurve.Affine.Point.map (W' := E3Z.toAffine) frobAlg

lemma E3_nonsingular_pow_three {x y : k3} (h : E3.toAffine.Nonsingular x y) :
    E3.toAffine.Nonsingular (x ^ 3) (y ^ 3) := by
  rw [E3_nonsingular_iff] at h ⊢
  calc (y ^ 3) ^ 2 = (y ^ 2) ^ 3 := by ring
    _ = (x ^ 3 - x) ^ 3 := by rw [h]
    _ = (x ^ 3) ^ 3 - x ^ 3 := by rw [sub_pow_char]

lemma E3_nonsingular_pow_three_pow (r : ℕ) {x y : k3} (h : E3.toAffine.Nonsingular x y) :
    E3.toAffine.Nonsingular (x ^ (3 ^ r)) (y ^ (3 ^ r)) := by
  rw [E3_nonsingular_iff] at h ⊢
  calc (y ^ (3 ^ r)) ^ 2 = (y ^ 2) ^ (3 ^ r) := by rw [← pow_mul, mul_comm, pow_mul]
    _ = (x ^ 3 - x) ^ (3 ^ r) := by rw [h]
    _ = (x ^ 3) ^ (3 ^ r) - x ^ (3 ^ r) := by rw [sub_pow_char_pow]
    _ = (x ^ (3 ^ r)) ^ 3 - x ^ (3 ^ r) := by rw [← pow_mul, mul_comm, pow_mul]

lemma Phi_some {x y : k3} (h : E3.toAffine.Nonsingular x y) :
    Phi (.some x y h) = .some (x ^ 3) (y ^ 3) (E3_nonsingular_pow_three h) := rfl

lemma Phi_injective : Function.Injective Phi :=
  WeierstrassCurve.Affine.Point.map_injective (W' := E3Z.toAffine) frobAlg

/-- Key identity on `y² = x³ - x` in characteristic 3: `Φ²(P) = -(3 • P)`. -/
lemma Phi_Phi_eq_neg_three_smul (P : E3.toAffine.Point) : Phi (Phi P) = -(3 • P) := by
  cases P with
  | zero =>
    change Phi (Phi 0) = -(3 • (0 : E3.toAffine.Point))
    simp
  | some x y h =>
    have heq : y ^ 2 = x ^ 3 - x := (E3_nonsingular_iff x y).mp h
    by_cases hy : y = 0
    · subst hy
      have hx3 : x ^ 3 = x := sub_eq_zero.mp (by simpa using heq.symm)
      have h2 : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x 0 h) = 0 := by
        rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_eq]
        rw [E3_negY, neg_zero]
      have h3 : (3 : ℕ) • (WeierstrassCurve.Affine.Point.some x 0 h) =
          WeierstrassCurve.Affine.Point.some x 0 h := by
        calc (3 : ℕ) • (WeierstrassCurve.Affine.Point.some x 0 h)
            = (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x 0 h) +
              (1 : ℕ) • (WeierstrassCurve.Affine.Point.some x 0 h) := add_nsmul _ 2 1
          _ = WeierstrassCurve.Affine.Point.some x 0 h := by rw [h2, zero_add, one_nsmul]
      rw [h3, Phi_some, Phi_some, WeierstrassCurve.Affine.Point.neg_some]
      simp only [zero_pow (by norm_num : 3 ≠ 0), hx3, E3_negY, neg_zero]
    · have hyn : y ≠ E3.toAffine.negY x y := by
        rw [E3_negY]
        intro hneg
        have : (2 : k3) * y = 0 := by linear_combination hneg
        rw [char3_two_eq_neg_one] at this
        exact hy (by linear_combination -this)
      have hslope1 : E3.toAffine.slope x x y y = y⁻¹ := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyn]
        rw [E3_negY]
        simp only [E3_a1, E3_a2, E3_a4, char3_three_eq_zero]
        have h2 : (2 : k3) = -1 := char3_two_eq_neg_one
        have : y - -y = -y := by linear_combination h2 * y
        rw [this]
        field_simp [hy]
        ring
      have h2P : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) =
          .some (x + y⁻¹ ^ 2) (-(y⁻¹ ^ 3 + y)) (by
            rw [E3_nonsingular_iff]
            have h3z : (3 : k3) = 0 := char3_three_eq_zero
            have : (x + y⁻¹ ^ 2) ^ 3 - (x + y⁻¹ ^ 2) = x ^ 3 - x + y⁻¹ ^ 6 - y⁻¹ ^ 2 := by
              rw [add_pow_char]; ring
            rw [this, ← heq]
            field_simp [hy]
            linear_combination h3z * y ^ 4) := by
        rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyn]
        congr 1
        · rw [E3_addX, hslope1]
          have h2 : (2 : k3) = -1 := char3_two_eq_neg_one
          linear_combination -h2 * x
        · rw [E3_addY, E3_addX, hslope1]
          have h3z : (3 : k3) = 0 := char3_three_eq_zero
          have : y⁻¹ ^ 2 - x - x - x = y⁻¹ ^ 2 := by linear_combination -h3z * x
          rw [this]
          ring
      set x₂ : k3 := x + y⁻¹ ^ 2
      set y₂ : k3 := -(y⁻¹ ^ 3 + y)
      have hx_ne : x ≠ x₂ := by
        intro hxx
        have : y⁻¹ ^ 2 = 0 := by
          have : x + y⁻¹ ^ 2 = x := hxx.symm
          linear_combination this
        exact inv_ne_zero hy (pow_eq_zero_iff (by norm_num) |>.mp this)
      have hslope2 : E3.toAffine.slope x x₂ y y₂ = y ^ 3 - y⁻¹ := by
        rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
        have h2 : (2 : k3) = -1 := char3_two_eq_neg_one
        have hsubx : x - x₂ = -(y⁻¹ ^ 2) := by simp [x₂]
        have hsuby : y - y₂ = y⁻¹ ^ 3 - y := by
          simp only [y₂]
          linear_combination h2 * y
        rw [hsubx, hsuby]
        field_simp [hy]
        ring
      have h3P : (3 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) =
          .some (x ^ 9) (-(y ^ 9)) (by
            rw [E3_nonsingular_iff]
            calc (-(y ^ 9)) ^ 2 = ((y ^ 2) ^ 3) ^ 3 := by ring
              _ = ((x ^ 3 - x) ^ 3) ^ 3 := by rw [heq]
              _ = (x ^ 9 - x ^ 3) ^ 3 := by rw [sub_pow_char]; ring_nf
              _ = (x ^ 9) ^ 3 - (x ^ 3) ^ 3 := by rw [sub_pow_char]
              _ = (x ^ 9) ^ 3 - x ^ 9 := by ring) := by
        have hsplit : (3 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) =
            WeierstrassCurve.Affine.Point.some x y h +
            (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) := by
          calc (3 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h)
              = (1 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) +
                (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) := add_nsmul _ 1 2
            _ = _ := by rw [one_nsmul]
        rw [hsplit, h2P, WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne]
        have h3z : (3 : k3) = 0 := char3_three_eq_zero
        have hy6 : y ^ 6 = x ^ 9 - x ^ 3 := by
          calc y ^ 6 = (y ^ 2) ^ 3 := by ring
            _ = (x ^ 3 - x) ^ 3 := by rw [heq]
            _ = x ^ 9 - x ^ 3 := by rw [sub_pow_char]; ring
        have hx3 : E3.toAffine.addX x x₂ (E3.toAffine.slope x x₂ y y₂) = x ^ 9 := by
          rw [E3_addX, hslope2]
          have : (y ^ 3 - y⁻¹) ^ 2 - x - x₂ = y ^ 6 + y ^ 2 + x := by
            simp only [x₂]
            have hinv : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
            calc (y ^ 3 - y⁻¹) ^ 2 - x - (x + y⁻¹ ^ 2)
                = y ^ 6 - 2 * (y ^ 2 * (y * y⁻¹)) + y⁻¹ ^ 2 - 2 * x - y⁻¹ ^ 2 := by ring
              _ = y ^ 6 - 2 * y ^ 2 - 2 * x := by rw [hinv]; ring
              _ = y ^ 6 + y ^ 2 + x := by linear_combination -h3z * (y ^ 2 + x)
          rw [this, hy6, heq]
          ring
        have hy3 : E3.toAffine.addY x x₂ y (E3.toAffine.slope x x₂ y y₂) = -(y ^ 9) := by
          rw [E3_addY, hx3, hslope2]
          have hsub : x ^ 9 - x = y ^ 6 + y ^ 2 := by rw [hy6, heq]; ring
          rw [hsub]
          have hinv : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
          calc -((y ^ 3 - y⁻¹) * (y ^ 6 + y ^ 2) + y)
              = -(y ^ 9 + y ^ 5 - y ^ 5 * (y * y⁻¹) - y * (y * y⁻¹) + y) := by ring
            _ = -(y ^ 9) := by rw [hinv]; ring
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hx3, hy3⟩
      rw [h3P, Phi_some, Phi_some, WeierstrassCurve.Affine.Point.neg_some]
      simp only [E3_negY, neg_neg]
      congr 1 <;> ring

lemma E3_isSupersingular : ∀ P : E3.toAffine.Point, 3 • P = 0 → P = 0 := by
  intro P hP
  apply Phi_injective
  apply Phi_injective
  rw [Phi_Phi_eq_neg_three_smul, hP, neg_zero, map_zero, map_zero]

lemma Phi_iter_two_mul (j : ℕ) (P : E3.toAffine.Point) :
    Phi^[2 * j] P = ((-3 : ℤ) ^ j) • P := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 + 2 * j by omega, Function.iterate_add_apply, ih]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [Phi_Phi_eq_neg_three_smul, pow_succ', mul_zsmul]
    change -(3 • ((-3 : ℤ) ^ j • P)) = (-3 : ℤ) • ((-3 : ℤ) ^ j • P)
    rw [neg_zsmul]
    rfl

lemma Phi_iter_some (r : ℕ) {x y : k3} (h : E3.toAffine.Nonsingular x y) :
    Phi^[r] (.some x y h) =
      .some (x ^ (3 ^ r)) (y ^ (3 ^ r)) (E3_nonsingular_pow_three_pow r h) := by
  induction r generalizing x y with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, Phi_some, ih]
    congr 1 <;> rw [← pow_mul, ← pow_succ']

/-- Trace polynomial sum `∑_{j < d} z^(3^j)` in `k3`. -/
noncomputable def tr3 (d : ℕ) (z : k3) : k3 :=
  ∑ j ∈ Finset.range d, z ^ (3 ^ j)

lemma tr3_zero (d : ℕ) : tr3 d 0 = 0 := by
  simp only [tr3]
  exact Finset.sum_eq_zero fun j _ => zero_pow (pow_ne_zero j (by norm_num))

lemma tr3_add (d : ℕ) (a b : k3) : tr3 d (a + b) = tr3 d a + tr3 d b := by
  simp only [tr3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => add_pow_char_pow a b 3 j

lemma tr3_neg (d : ℕ) (a : k3) : tr3 d (-a) = -tr3 d a := by
  have h := tr3_add d a (-a)
  rw [add_neg_cancel, tr3_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma tr3_pow_three_sub (d : ℕ) (x : k3) : tr3 d (x ^ 3 - x) = x ^ (3 ^ d) - x := by
  induction d with
  | zero => simp [tr3]
  | succ d ih =>
    rw [tr3, Finset.sum_range_succ, ← tr3, ih, sub_pow_char_pow]
    rw [← pow_mul, ← pow_succ']
    ring

lemma tr3_two_mul (m : ℕ) (u : k3) : tr3 (2 * m) u = tr3 m (u + u ^ (3 ^ m)) := by
  rw [two_mul, tr3, Finset.sum_range_add, tr3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_pow_char_pow, ← pow_mul, ← pow_add, add_comm]

/-- Subfield `F_q = {z : k3 | z^(3^d) = z}`. -/
noncomputable def F3Pow (d : ℕ) : Subfield k3 where
  carrier := {z : k3 | z ^ (3 ^ d) = z}
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [mul_pow, ha, hb]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [add_pow_char_pow, ha, hb]
  zero_mem' := by
    change (0 : k3) ^ (3 ^ d) = 0
    exact zero_pow (pow_ne_zero d (by norm_num))
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [neg_pow, Odd.neg_one_pow (Odd.pow (by decide : Odd 3)), neg_one_mul, ha]
  inv_mem' {a} ha := by simp only [Set.mem_ofPred_eq] at ha ⊢; rw [inv_pow, ha]

lemma card_roots_toFinset_of_separable (f : k3[X]) (hsep : f.Separable) :
    f.roots.toFinset.card = f.natDegree := by
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep)]
  exact IsAlgClosed.card_roots_eq_natDegree

lemma natCast_three_pow_eq_zero {d : ℕ} (hd : 0 < d) : ((3 ^ d : ℕ) : k3) = 0 := by
  have hdvd : (3 : ℕ) ∣ 3 ^ d := dvd_pow_self 3 (Nat.ne_of_gt hd)
  obtain ⟨t, ht⟩ := hdvd
  rw [ht, Nat.cast_mul, show ((3 : ℕ) : k3) = 0 from char3_three_eq_zero, zero_mul]

lemma card_F3Pow_and_finite (d : ℕ) (hd : 0 < d) :
    Finite (F3Pow d) ∧ Nat.card (F3Pow d) = 3 ^ d := by
  let q := 3 ^ d
  have hq : 1 < q := one_lt_pow₀ (by norm_num : 1 < 3) (Nat.ne_of_gt hd)
  let f : k3[X] := X ^ q - X
  have hf_deg : f.natDegree = q := by
    have h1 : (X ^ q : k3[X]).natDegree = q := natDegree_X_pow q
    have h2 : (X : k3[X]).natDegree = 1 := natDegree_X
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [h1, h2]; exact hq), h1]
  have hf_deriv : f.derivative = -1 := by
    simp only [f, derivative_sub, derivative_X_pow, derivative_X]
    rw [natCast_three_pow_eq_zero hd, map_zero, zero_mul, zero_sub]
  have hf_sep : f.Separable := by
    rw [Polynomial.Separable, hf_deriv]
    exact isCoprime_one_right.neg_right
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, derivative_zero] at hf_deriv
    exact zero_ne_one (neg_eq_zero.mp hf_deriv.symm).symm
  have hmem : ∀ z : k3, z ∈ f.roots.toFinset ↔ z ∈ F3Pow d := by
    intro z
    rw [Multiset.mem_toFinset, mem_roots hf_ne, IsRoot.def]
    simp only [f, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rfl
  have heq : (F3Pow d : Type) ≃ f.roots.toFinset :=
    Equiv.subtypeEquivRight fun z => (hmem z).symm
  refine ⟨Finite.of_equiv _ heq.symm, ?_⟩
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe,
    card_roots_toFinset_of_separable f hf_sep, hf_deg]

lemma card_artinSchreier_fiber (d : ℕ) (hd : 0 < d) (z : F3Pow d) :
    Nat.card {x : F3Pow d // x.1 ^ 3 - x.1 = z.1} = if tr3 d z.1 = 0 then 3 else 0 := by
  have hfinF : Finite (F3Pow d) := (card_F3Pow_and_finite d hd).1
  let : Fintype (F3Pow d) := Fintype.ofFinite _
  let g : k3[X] := X ^ 3 - X - C z.1
  have hg_deg : g.natDegree = 3 := by
    have h1 : (X ^ 3 - X : k3[X]).natDegree = 3 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp)]
      simp
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [h1, natDegree_C]; norm_num), h1]
  have hg_deriv : g.derivative = -1 := by
    simp only [g, derivative_sub, derivative_X_pow, derivative_X, derivative_C, sub_zero]
    rw [show ((3 : ℕ) : k3) = 0 from char3_three_eq_zero, map_zero, zero_mul, zero_sub]
  have hg_sep : g.Separable := by
    rw [Polynomial.Separable, hg_deriv]
    exact isCoprime_one_right.neg_right
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, derivative_zero] at hg_deriv
    exact zero_ne_one (neg_eq_zero.mp hg_deriv.symm).symm
  split_ifs with htr
  · have hmem : ∀ x : k3, x ∈ g.roots.toFinset ↔ ∃ hx : x ∈ F3Pow d, x ^ 3 - x = z.1 := by
      intro x
      rw [Multiset.mem_toFinset, mem_roots hg_ne, IsRoot.def]
      simp only [g, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
      constructor
      · intro hx
        have hmemF : x ∈ F3Pow d := by
          change x ^ (3 ^ d) = x
          have := tr3_pow_three_sub d x
          rw [hx, htr] at this
          exact sub_eq_zero.mp this.symm
        exact ⟨hmemF, hx⟩
      · rintro ⟨_, hx⟩; exact hx
    have heq : {x : F3Pow d // x.1 ^ 3 - x.1 = z.1} ≃ g.roots.toFinset :=
      { toFun := fun ⟨⟨x, hx⟩, hxz⟩ => ⟨x, (hmem x).mpr ⟨hx, hxz⟩⟩
        invFun := fun ⟨x, hx⟩ =>
          let h := (hmem x).mp hx
          ⟨⟨x, h.1⟩, h.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe,
      card_roots_toFinset_of_separable g hg_sep, hg_deg]
  · rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨⟨x, hx⟩, hxz⟩ => htr ?_⟩
    have := tr3_pow_three_sub d x
    rw [hxz] at this
    have hx' : x ^ (3 ^ d) = x := hx
    rw [hx', sub_self] at this
    exact this

lemma card_ker_tr3 (m : ℕ) (hm : 0 < m) :
    Nat.card {w : F3Pow m // tr3 m w.1 = 0} = 3 ^ (m - 1) := by
  have hfin_m : Finite (F3Pow m) := (card_F3Pow_and_finite m hm).1
  have hfin_1 : Finite (F3Pow 1) := (card_F3Pow_and_finite 1 Nat.one_pos).1
  let : Fintype (F3Pow m) := Fintype.ofFinite _
  let : Fintype (F3Pow 1) := Fintype.ofFinite _
  have hcard_m : Fintype.card (F3Pow m) = 3 ^ m := by
    rw [← Nat.card_eq_fintype_card]; exact (card_F3Pow_and_finite m hm).2
  have hcard_1 : Fintype.card (F3Pow 1) = 3 := by
    rw [← Nat.card_eq_fintype_card]; simpa using (card_F3Pow_and_finite 1 Nat.one_pos).2
  have hmem_F3 : ∀ w : F3Pow m, tr3 m w.1 ∈ F3Pow 1 := by
    intro w
    change (tr3 m w.1) ^ 3 = tr3 m w.1
    have h1 : (tr3 m w.1) ^ 3 - tr3 m w.1 = w.1 ^ (3 ^ m) - w.1 := by
      have : (tr3 m w.1) ^ 3 = ∑ j ∈ Finset.range m, w.1 ^ (3 ^ (j + 1)) := by
        rw [tr3, sum_pow_char]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← pow_mul, ← pow_succ]
      rw [this, tr3]
      have := Finset.sum_range_sub (fun j => w.1 ^ (3 ^ j)) m
      simpa [pow_zero, pow_one] using this
    have hw : w.1 ^ (3 ^ m) = w.1 := w.2
    rw [hw, sub_self] at h1
    exact sub_eq_zero.mp h1
  let f : F3Pow m →+ F3Pow 1 :=
    { toFun := fun w => ⟨tr3 m w.1, hmem_F3 w⟩
      map_zero' := Subtype.ext (tr3_zero m)
      map_add' := fun a b => Subtype.ext (tr3_add m a.1 b.1) }
  have hf_nontriv : ∃ w : F3Pow m, f w ≠ 0 := by
    let P : k3[X] := ∑ j ∈ Finset.range m, X ^ (3 ^ j)
    have hP_ne : P ≠ 0 := by
      intro h0
      have hcoeff : P.coeff (3 ^ (m - 1)) = 1 := by
        simp only [P, finsetSum_coeff, coeff_X_pow]
        rw [Finset.sum_eq_single (m - 1)]
        · simp
        · intro j hj hne
          rw [if_neg]
          intro hpow
          exact hne (Nat.pow_right_injective (by norm_num : 2 ≤ 3) hpow.symm)
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.sub_lt hm Nat.one_pos)) hnot
      rw [h0, coeff_zero] at hcoeff
      exact zero_ne_one hcoeff
    have hP_deg : P.natDegree ≤ 3 ^ (m - 1) := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      rw [natDegree_X_pow]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ.image (Subtype.val : F3Pow m → k3)) ⊆ P.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
      have hw0 : tr3 m w.1 = 0 := congrArg Subtype.val (hall w)
      simpa [P, tr3, eval_finsetSum] using hw0
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
      hcard_m] at hcard
    have hle := (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P) |>.trans hP_deg
    have hlt : 3 ^ (m - 1) < 3 ^ m :=
      Nat.pow_lt_pow_right (by norm_num : 1 < 3) (Nat.sub_lt hm Nat.one_pos)
    omega
  have hf_surj : Function.Surjective f := by
    have hprime : Nat.Prime (Nat.card (F3Pow 1)) := by
      rw [Nat.card_eq_fintype_card, hcard_1]; decide
    have hdvd : Nat.card f.range ∣ Nat.card (F3Pow 1) := by
      have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range
      exact ⟨_, hmul.trans (mul_comm _ _)⟩
    have hgt1 : 1 < Nat.card f.range := by
      obtain ⟨w, hw⟩ := hf_nontriv
      have hne1 : Fintype.card f.range ≠ 1 := by
        intro h1
        have : Subsingleton f.range := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
        exact hw (congrArg Subtype.val (Subsingleton.elim (⟨f w, w, rfl⟩ : f.range) 0))
      have hpos : 0 < Fintype.card f.range := Fintype.card_pos
      rw [Nat.card_eq_fintype_card]
      omega
    have hrange_card : Nat.card f.range = Nat.card (F3Pow 1) :=
      (hprime.eq_one_or_self_of_dvd _ hdvd).resolve_left (by omega)
    intro y
    have htop : f.range = ⊤ := AddSubgroup.eq_top_of_card_eq f.range hrange_card
    have hy : y ∈ f.range := by rw [htop]; trivial
    exact hy
  have hker_mul : Nat.card f.ker * Nat.card (F3Pow 1) = Nat.card (F3Pow m) := by
    have heq := (QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
    rw [← Nat.card_congr heq]
    have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
    linarith
  simp only [Nat.card_eq_fintype_card] at hker_mul
  rw [hcard_1, hcard_m] at hker_mul
  have hker_eq : {w : F3Pow m // tr3 m w.1 = 0} ≃ f.ker :=
    { toFun := fun ⟨w, hw⟩ => ⟨w, Subtype.ext hw⟩
      invFun := fun ⟨w, hw⟩ => ⟨w, congrArg Subtype.val hw⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr hker_eq, Nat.card_eq_fintype_card]
  have hpow : 3 ^ (m - 1) * 3 = 3 ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  omega

lemma card_norm_fiber (m : ℕ) (hm : 0 < m) (w : F3Pow m) (hw : w ≠ 0) :
    Nat.card {z : F3Pow (2 * m) // z.1 ^ (3 ^ m + 1) = w.1} = 3 ^ m + 1 := by
  have hw0 : w.1 ≠ 0 := fun h => hw (Subtype.ext h)
  let e := 3 ^ m + 1
  have he_pos : 0 < e := by positivity
  let h : k3[X] := X ^ e - C w.1
  have hh_deg : h.natDegree = e := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow e
    · rw [natDegree_X_pow, natDegree_C]; exact he_pos
  have hh_deriv : h.derivative = X ^ (3 ^ m) := by
    simp only [h, derivative_sub, derivative_X_pow, derivative_C, sub_zero, e]
    rw [Nat.cast_add, natCast_three_pow_eq_zero hm, zero_add, Nat.cast_one, map_one, one_mul,
      Nat.add_sub_cancel]
  have hh_sep : h.Separable := by
    rw [Polynomial.Separable, hh_deriv]
    refine ⟨C (-w.1⁻¹), C w.1⁻¹ * X, ?_⟩
    simp only [h]
    have : C (-w.1⁻¹) * (X ^ e - C w.1) + C w.1⁻¹ * X * X ^ (3 ^ m) =
        C (-w.1⁻¹) * X ^ (3 ^ m + 1) + C (w.1⁻¹ * w.1) + C w.1⁻¹ * (X * X ^ (3 ^ m)) := by
      simp only [e, map_neg, map_mul]
      ring
    rw [this, inv_mul_cancel₀ hw0, map_one, show X * X ^ (3 ^ m) = X ^ (3 ^ m + 1) by ring]
    simp only [map_neg]
    ring
  have hh_ne : h ≠ 0 := by
    intro h0; rw [h0, derivative_zero] at hh_deriv
    exact (pow_ne_zero _ X_ne_zero) hh_deriv.symm
  have hmem : ∀ z : k3, z ∈ h.roots.toFinset ↔
      ∃ hz : z ∈ F3Pow (2 * m), z ^ (3 ^ m + 1) = w.1 := by
    intro z
    rw [Multiset.mem_toFinset, mem_roots hh_ne, IsRoot.def]
    simp only [h, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero, e]
    constructor
    · intro hz
      have hmemK : z ∈ F3Pow (2 * m) := by
        change z ^ (3 ^ (2 * m)) = z
        have hwpow : w.1 ^ (3 ^ m - 1) = 1 := by
          have hw1 : w.1 ^ (3 ^ m) = w.1 := w.2
          have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
          have : w.1 ^ (3 ^ m - 1) * w.1 = 1 * w.1 := by
            rw [← pow_succ, Nat.sub_add_cancel hpos, hw1, one_mul]
          exact mul_right_cancel₀ hw0 this
        have hexp : 3 ^ (2 * m) = (3 ^ m + 1) * (3 ^ m - 1) + 1 := by
          have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
          have hpos2 : 1 ≤ (3 ^ m) ^ 2 := Nat.one_le_pow _ _ (by norm_num)
          have hsq : (3 ^ m + 1) * (3 ^ m - 1) = (3 ^ m) ^ 2 - 1 := by
            zify [hpos, hpos2]; ring
          rw [hsq, ← pow_mul, mul_comm m 2, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))]
        rw [hexp, pow_succ, pow_mul, hz, hwpow, one_mul]
      exact ⟨hmemK, hz⟩
    · rintro ⟨_, hz⟩; exact hz
  have heq : {z : F3Pow (2 * m) // z.1 ^ (3 ^ m + 1) = w.1} ≃ h.roots.toFinset :=
    { toFun := fun ⟨⟨z, hz⟩, hzw⟩ => ⟨z, (hmem z).mpr ⟨hz, hzw⟩⟩
      invFun := fun ⟨z, hz⟩ =>
        let h' := (hmem z).mp hz
        ⟨⟨z, h'.1⟩, h'.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe,
    card_roots_toFinset_of_separable h hh_sep, hh_deg]

lemma four_dvd_nine_pow_sub_one (k : ℕ) : 4 ∣ 9 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    have h1 : 1 ≤ 9 ^ k := Nat.one_le_pow _ _ (by norm_num)
    refine ⟨9 * t + 2, ?_⟩
    have : 9 ^ (k + 1) = 9 * 9 ^ k := by rw [pow_succ']
    omega

lemma card_E3_torsion_three_pow_sub_one (m : ℕ) (hm : 0 < m) (heven : Even m) :
    Finite {P : E3.toAffine.Point // (3 ^ m - 1) • P = 0} ∧
    Nat.card {P : E3.toAffine.Point // (3 ^ m - 1) • P = 0} = (3 ^ m - 1) ^ 2 := by
  have h1le : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have h2m_pos : 0 < 2 * m := by omega
  have hfin_2m : Finite (F3Pow (2 * m)) := (card_F3Pow_and_finite (2 * m) h2m_pos).1
  have hfin_m : Finite (F3Pow m) := (card_F3Pow_and_finite m hm).1
  let : Fintype (F3Pow (2 * m)) := Fintype.ofFinite _
  let : Fintype (F3Pow m) := Fintype.ofFinite _
  have htors_iff : ∀ P : E3.toAffine.Point, (3 ^ m - 1) • P = 0 ↔ Phi^[2 * m] P = P := by
    intro P
    rw [Phi_iter_two_mul]
    have hpow : (-3 : ℤ) ^ m = (3 ^ m : ℕ) := by
      rw [heven.neg_pow]; norm_cast
    rw [hpow, natCast_zsmul]
    constructor
    · intro h
      have := congrArg (· + P) h
      simp only [zero_add] at this
      rw [← succ_nsmul, Nat.sub_add_cancel h1le] at this
      exact this
    · intro h
      have h' : (3 ^ m - 1) • P + P = 0 + P := by
        rw [← succ_nsmul, Nat.sub_add_cancel h1le, zero_add, h]
      exact add_right_cancel h'
  let K := F3Pow (2 * m)
  let L := F3Pow m
  have hE_equiv : {P : E3.toAffine.Point // (3 ^ m - 1) • P = 0} ≃
      Option {xy : K × K // xy.2.1 ^ 2 = xy.1.1 ^ 3 - xy.1.1} :=
    { toFun := fun ⟨P, hP⟩ =>
        match P, hP with
        | .zero, _ => none
        | .some x y hxy, hP =>
          have hfix : Phi^[2 * m] (.some x y hxy) = .some x y hxy := (htors_iff _).mp hP
          have hxy' : x ^ (3 ^ (2 * m)) = x ∧ y ^ (3 ^ (2 * m)) = y := by
            rw [Phi_iter_some (2 * m) hxy] at hfix
            exact ⟨(WeierstrassCurve.Affine.Point.some.inj hfix).1,
                   (WeierstrassCurve.Affine.Point.some.inj hfix).2⟩
          some ⟨(⟨x, hxy'.1⟩, ⟨y, hxy'.2⟩), (E3_nonsingular_iff x y).mp hxy⟩
      invFun := fun o =>
        match o with
        | none => ⟨0, by simp⟩
        | some ⟨(⟨x, hx⟩, ⟨y, hy⟩), heq⟩ =>
          let hns : E3.toAffine.Nonsingular x y := (E3_nonsingular_iff x y).mpr heq
          ⟨.some x y hns, (htors_iff _).mpr (by
            rw [Phi_iter_some (2 * m) hns]
            simp only [WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨hx, hy⟩)⟩
      left_inv := fun ⟨P, _⟩ => by
        cases P with
        | zero => rfl
        | some _ _ _ => rfl
      right_inv := fun o => by
        cases o with
        | none => rfl
        | some xy =>
          rcases xy with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩
          rfl }
  refine ⟨Finite.of_equiv _ hE_equiv.symm, ?_⟩
  rw [Nat.card_congr hE_equiv, Nat.card_eq_fintype_card, Fintype.card_option]
  have haff_equiv : {xy : K × K // xy.2.1 ^ 2 = xy.1.1 ^ 3 - xy.1.1} ≃
      Σ y : K, {x : K // x.1 ^ 3 - x.1 = (y ^ 2).1} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨y, ⟨x, h.symm⟩⟩
      invFun := fun ⟨y, ⟨x, h⟩⟩ => ⟨⟨x, y⟩, h.symm⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr haff_equiv, Fintype.card_sigma]
  have hsum_as : (∑ y : K, Fintype.card {x : K // x.1 ^ 3 - x.1 = (y ^ 2).1}) =
      3 * Fintype.card {y : K // tr3 (2 * m) (y.1 ^ 2) = 0} := by
    have : ∀ y : K, Fintype.card {x : K // x.1 ^ 3 - x.1 = (y ^ 2).1} =
        if tr3 (2 * m) (y.1 ^ 2) = 0 then 3 else 0 := fun y => by
      rw [← Nat.card_eq_fintype_card]
      exact card_artinSchreier_fiber (2 * m) h2m_pos (y ^ 2)
    simp only [this, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      smul_eq_mul]
    rw [mul_comm, Fintype.card_subtype]
  rw [hsum_as]
  obtain ⟨i, hi_root⟩ := IsAlgClosed.exists_root (X ^ 2 + 1 : k3[X]) (by
    have hlt : (1 : k3[X]).degree < (X ^ 2 : k3[X]).degree := by
      rw [degree_X_pow, degree_one]; decide
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, degree_X_pow]
    decide)
  have hi2 : i ^ 2 = -1 := by
    rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hi_root
    exact eq_neg_of_add_eq_zero_left hi_root
  have hi_mem_L : i ∈ L := by
    change i ^ (3 ^ m) = i
    obtain ⟨k, rfl⟩ := heven
    have h4 : 4 ∣ 3 ^ (k + k) - 1 := by
      have hsq : 3 ^ (k + k) = 9 ^ k := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hsq]
      exact four_dvd_nine_pow_sub_one k
    obtain ⟨t, ht⟩ := h4
    have hpos : 1 ≤ 3 ^ (k + k) := Nat.one_le_pow _ _ (by norm_num)
    calc i ^ (3 ^ (k + k)) = i ^ (3 ^ (k + k) - 1) * i := by
          rw [← pow_succ, Nat.sub_add_cancel hpos]
      _ = (i ^ 4) ^ t * i := by rw [ht, pow_mul]
      _ = ((i ^ 2) ^ 2) ^ t * i := by ring
      _ = i := by rw [hi2]; norm_num
  have hK_pow : ∀ y : K, y.1 ^ (3 ^ m) ∈ K := fun y => by
    change (y.1 ^ (3 ^ m)) ^ (3 ^ (2 * m)) = y.1 ^ (3 ^ m)
    rw [← pow_mul, mul_comm (3 ^ m), pow_mul, y.2]
  have hL_le_K : ∀ a ∈ L, a ∈ K := fun a ha => by
    change a ^ (3 ^ (2 * m)) = a
    have ha' : a ^ (3 ^ m) = a := ha
    rw [two_mul, pow_add, pow_mul, ha', ha']
  have hi_mem_K : i ∈ K := hL_le_K i hi_mem_L
  let psiFun (y : k3) : k3 := -(y + y ^ (3 ^ m)) - i * (y - y ^ (3 ^ m))
  let psiInv (z : k3) : k3 := -(z + z ^ (3 ^ m)) + i * (z - z ^ (3 ^ m))
  have hpsi_mem : ∀ y : K, psiFun y.1 ∈ K := fun y =>
    K.sub_mem (K.neg_mem (K.add_mem y.2 (hK_pow y)))
      (K.mul_mem hi_mem_K (K.sub_mem y.2 (hK_pow y)))
  have hpsiInv_mem : ∀ z : K, psiInv z.1 ∈ K := fun z =>
    K.add_mem (K.neg_mem (K.add_mem z.2 (hK_pow z)))
      (K.mul_mem hi_mem_K (K.sub_mem z.2 (hK_pow z)))
  have hpsi_pow : ∀ y : K, (psiFun y.1) ^ (3 ^ m) =
      -(y.1 + y.1 ^ (3 ^ m)) + i * (y.1 - y.1 ^ (3 ^ m)) := by
    intro y
    have hy2m : (y.1 ^ (3 ^ m)) ^ (3 ^ m) = y.1 := by
      rw [← pow_mul, ← pow_add, ← two_mul]; exact y.2
    have hiL : i ^ (3 ^ m) = i := hi_mem_L
    simp only [psiFun]
    rw [sub_pow_char_pow, neg_pow, Odd.neg_one_pow (Odd.pow (by decide : Odd 3)),
      neg_one_mul, add_pow_char_pow, mul_pow, sub_pow_char_pow, hy2m, hiL]
    ring
  have hpsiInv_pow : ∀ z : K, (psiInv z.1) ^ (3 ^ m) =
      -(z.1 + z.1 ^ (3 ^ m)) - i * (z.1 - z.1 ^ (3 ^ m)) := by
    intro z
    have hz2m : (z.1 ^ (3 ^ m)) ^ (3 ^ m) = z.1 := by
      rw [← pow_mul, ← pow_add, ← two_mul]; exact z.2
    have hiL : i ^ (3 ^ m) = i := hi_mem_L
    simp only [psiInv]
    rw [add_pow_char_pow, neg_pow, Odd.neg_one_pow (Odd.pow (by decide : Odd 3)),
      neg_one_mul, add_pow_char_pow, mul_pow, sub_pow_char_pow, hz2m, hiL]
    ring
  let hpsi_equiv : K ≃ K :=
    { toFun := fun y => ⟨psiFun y.1, hpsi_mem y⟩
      invFun := fun z => ⟨psiInv z.1, hpsiInv_mem z⟩
      left_inv := fun y => Subtype.ext (by
        change psiInv (psiFun y.1) = y.1
        simp only [psiInv, hpsi_pow y, psiFun]
        have h3z : (3 : k3) = 0 := char3_three_eq_zero
        linear_combination -2 * (y.1 - y.1 ^ (3 ^ m)) * hi2 + h3z * y.1)
      right_inv := fun z => Subtype.ext (by
        change psiFun (psiInv z.1) = z.1
        simp only [psiFun, hpsiInv_pow z, psiInv]
        have h3z : (3 : k3) = 0 := char3_three_eq_zero
        linear_combination -2 * (z.1 - z.1 ^ (3 ^ m)) * hi2 + h3z * z.1) }
  have hpsi_norm : ∀ y : K, (hpsi_equiv y).1 ^ (3 ^ m + 1) = -(y.1 ^ 2 + (y.1 ^ 2) ^ (3 ^ m)) := by
    intro y
    change (psiFun y.1) ^ (3 ^ m + 1) = _
    rw [pow_succ, hpsi_pow y]
    simp only [psiFun]
    have h3z : (3 : k3) = 0 := char3_three_eq_zero
    have hsq : (y.1 ^ 2) ^ (3 ^ m) = (y.1 ^ (3 ^ m)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    rw [hsq]
    linear_combination -(y.1 - y.1 ^ (3 ^ m)) ^ 2 * hi2 +
      h3z * (y.1 ^ 2 + (y.1 ^ (3 ^ m)) ^ 2)
  have htr_equiv : {y : K // tr3 (2 * m) (y.1 ^ 2) = 0} ≃
      {z : K // tr3 m (z.1 ^ (3 ^ m + 1)) = 0} :=
    Equiv.subtypeEquiv hpsi_equiv fun y => by
      rw [tr3_two_mul, hpsi_norm y, tr3_neg, neg_eq_zero]
  rw [Fintype.card_congr htr_equiv]
  have hnorm_mem_L : ∀ z : K, z.1 ^ (3 ^ m + 1) ∈ L := fun z => by
    change (z.1 ^ (3 ^ m + 1)) ^ (3 ^ m) = z.1 ^ (3 ^ m + 1)
    have h3sq : 3 ^ m * 3 ^ m = 3 ^ (2 * m) := by rw [← pow_add, ← two_mul]
    rw [pow_succ, mul_pow, ← pow_mul, h3sq, z.2, mul_comm]
  have hsplit : {z : K // tr3 m (z.1 ^ (3 ^ m + 1)) = 0} ≃
      Option (Σ w : {w : L // w ≠ 0 ∧ tr3 m w.1 = 0},
        {z : K // z.1 ^ (3 ^ m + 1) = w.1.1}) :=
    { toFun := fun ⟨z, hz⟩ =>
        if hz0 : z = 0 then none
        else
          let w : L := ⟨z.1 ^ (3 ^ m + 1), hnorm_mem_L z⟩
          have hw0 : w ≠ 0 := by
            intro h0
            have : z.1 ^ (3 ^ m + 1) = 0 := congrArg Subtype.val h0
            exact hz0 (Subtype.ext (pow_eq_zero_iff (by positivity) |>.mp this))
          some ⟨⟨w, hw0, hz⟩, ⟨z, rfl⟩⟩
      invFun := fun o =>
        match o with
        | none => ⟨0, by
            simp only [ZeroMemClass.coe_zero, zero_pow (by positivity : 3 ^ m + 1 ≠ 0)]
            exact tr3_zero m⟩
        | some ⟨⟨w, _, hwtr⟩, ⟨z, hzw⟩⟩ => ⟨z, by rw [hzw, hwtr]⟩
      left_inv := fun ⟨z, hz⟩ => by
        by_cases hz0 : z = 0
        · subst hz0; simp
        · simp [hz0]
      right_inv := fun o => by
        cases o with
        | none => simp
        | some p =>
          rcases p with ⟨⟨w, hw0, hwtr⟩, ⟨z, hzw⟩⟩
          have hz0 : z ≠ 0 := by
            intro h0; subst h0
            simp only [ZeroMemClass.coe_zero, zero_pow (by positivity : 3 ^ m + 1 ≠ 0)] at hzw
            exact hw0 (Subtype.ext hzw.symm)
          simp only [dif_neg hz0]
          have hw_eq : (⟨z.1 ^ (3 ^ m + 1), hnorm_mem_L z⟩ : L) = w := Subtype.ext hzw
          cases hw_eq
          rfl }
  rw [Fintype.card_congr hsplit, Fintype.card_option, Fintype.card_sigma]
  have hfib : ∀ w : {w : L // w ≠ 0 ∧ tr3 m w.1 = 0},
      Fintype.card {z : K // z.1 ^ (3 ^ m + 1) = w.1.1} = 3 ^ m + 1 := fun w => by
    rw [← Nat.card_eq_fintype_card]
    exact card_norm_fiber m hm w.1 w.2.1
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hker_nz : Fintype.card {w : L // w ≠ 0 ∧ tr3 m w.1 = 0} = 3 ^ (m - 1) - 1 := by
    have heq_opt : {w : L // tr3 m w.1 = 0} ≃ Option {w : L // w ≠ 0 ∧ tr3 m w.1 = 0} :=
      { toFun := fun ⟨w, hw⟩ => if hw0 : w = 0 then none else some ⟨w, hw0, hw⟩
        invFun := fun o => match o with
          | none => ⟨0, tr3_zero m⟩
          | some ⟨w, _, hw⟩ => ⟨w, hw⟩
        left_inv := fun ⟨w, hw⟩ => by by_cases hw0 : w = 0 <;> simp [hw0]
        right_inv := fun o => by
          cases o with
          | none => simp
          | some p => rcases p with ⟨w, hw0, hw⟩; simp [hw0] }
    have hc := Nat.card_congr heq_opt
    rw [card_ker_tr3 m hm, Nat.card_eq_fintype_card, Fintype.card_option] at hc
    omega
  rw [hker_nz]
  have hpow : 3 * 3 ^ (m - 1) = 3 ^ m := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hm]
  have h1le_prev : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow _ _ (by norm_num)
  zify [h1le, h1le_prev]
  have hpowZ : (3 : ℤ) * (3 ^ (m - 1) : ℤ) = (3 ^ m : ℤ) := by exact_mod_cast hpow
  nlinarith


/-! ### Section 3: Torsion subgroups, coprime splitting, and finite abelian ℓ-group lemma -/

lemma coprime_prime_pow_three {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (n : ℕ) :
    Nat.Coprime (ℓ ^ n) 3 :=
  ((Nat.coprime_primes hℓ Nat.prime_three).mpr hℓ3).pow_left n

lemma ne_three_of_mem_primeFactors {m : IPrimeTo 3} {ℓ : ℕ} (h : ℓ ∈ m.1.primeFactors) : ℓ ≠ 3 := by
  intro heq
  have hd : 3 ∣ m.1 := by
    have h' := Nat.dvd_of_mem_primeFactors h
    rwa [heq] at h'
  have h1 : 3 ∣ 1 := by rw [← m.2.2.gcd_eq_one]; exact Nat.dvd_gcd hd dvd_rfl
  omega

def mkIPrimePow (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ) : IPrimeTo 3 :=
  ⟨ℓ ^ r, pow_pos hℓ.pos _, coprime_prime_pow_three hℓ hℓ3 r⟩

lemma prod_primeFactors_padicValNat {m : ℕ} (hm : m ≠ 0) :
    ∏ ℓ ∈ m.primeFactors, ℓ ^ padicValNat ℓ m = m := by
  have hfac := Nat.prod_factorization_pow_eq_self hm
  rw [Finsupp.prod] at hfac
  calc ∏ ℓ ∈ m.primeFactors, ℓ ^ padicValNat ℓ m
      = ∏ ℓ ∈ m.factorization.support, ℓ ^ m.factorization ℓ := by
        rw [Nat.support_factorization]
        refine Finset.prod_congr rfl fun ℓ hℓ => ?_
        rw [Nat.factorization_def m (Nat.prime_of_mem_primeFactors hℓ)]
    _ = m := hfac

lemma nat_prod_dvd_of_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ) (n : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) :
    (∏ i ∈ s, f i) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun i hi j hj => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
          (fun i hi => hdvd i (Finset.mem_insert_of_mem hi)))

lemma nsmul_eq_zero_of_dvd {M : Type*} [AddCommGroup M] {a b : ℕ} {x : M}
    (h : a ∣ b) (hx : a • x = 0) : b • x = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [mul_nsmul, hx, smul_zero]

/-- `n`-torsion subgroup of an `AddCommGroup`. -/
def nTorsion (M : Type*) [AddCommGroup M] (n : ℕ) : AddSubgroup M where
  carrier := {x : M | n • x = 0}
  zero_mem' := smul_zero n
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [smul_add, ha, hb, add_zero]
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢; rw [smul_neg, ha, neg_zero]

lemma nsmul_mod_eq {M : Type*} [AddCommGroup M] {m : ℕ} {x : M} (hx : m • x = 0) (u : ℕ) :
    (u % m) • x = u • x := by
  calc (u % m) • x = (u / m) • (m • x) + (u % m) • x := by rw [hx, smul_zero, zero_add]
    _ = (m * (u / m) + u % m) • x := by rw [add_nsmul, mul_nsmul]
    _ = u • x := by rw [Nat.div_add_mod]

lemma nsmul_eq_of_zmod_eq {M : Type*} [AddCommGroup M] {m : ℕ} [NeZero m] {x : M}
    (hx : m • x = 0) {u v : ℕ} (huv : (u : ZMod m) = (v : ZMod m)) :
    u • x = v • x := by
  have hval : u % m = v % m := by
    rw [← ZMod.val_natCast m u, ← ZMod.val_natCast m v, huv]
  rw [← nsmul_mod_eq hx u, ← nsmul_mod_eq hx v, hval]

noncomputable def nTorsion_coprime_equiv (M : Type*) [AddCommGroup M] {a b : ℕ}
    (hab : Nat.Coprime a b) :
    nTorsion M (a * b) ≃+ nTorsion M a × nTorsion M b := by
  let α : ℤ := Nat.gcdA a b
  let β : ℤ := Nat.gcdB a b
  have hbez : (a : ℤ) * α + (b : ℤ) * β = 1 := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hab.gcd_eq_one] at h
    exact h.symm
  refine
    { toFun := fun x =>
        (⟨((b : ℤ) * β) • x.1, by
            change a • (((b : ℤ) * β) • x.1) = 0
            rw [← natCast_zsmul, ← mul_zsmul]
            have hmul : (a : ℤ) * ((b : ℤ) * β) = β * ((a * b : ℕ) : ℤ) := by push_cast; ring
            rw [hmul, mul_zsmul, natCast_zsmul, x.2, smul_zero]⟩,
         ⟨((a : ℤ) * α) • x.1, by
            change b • (((a : ℤ) * α) • x.1) = 0
            rw [← natCast_zsmul, ← mul_zsmul]
            have hmul : (b : ℤ) * ((a : ℤ) * α) = α * ((a * b : ℕ) : ℤ) := by push_cast; ring
            rw [hmul, mul_zsmul, natCast_zsmul, x.2, smul_zero]⟩)
      invFun := fun y =>
        ⟨y.1.1 + y.2.1, by
          change (a * b) • (y.1.1 + y.2.1) = 0
          rw [smul_add, mul_nsmul, y.1.2, smul_zero, zero_add, mul_nsmul', y.2.2, smul_zero]⟩
      left_inv := fun x => Subtype.ext (by
        change ((b : ℤ) * β) • x.1 + ((a : ℤ) * α) • x.1 = x.1
        rw [← add_zsmul, add_comm, hbez, one_zsmul])
      right_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => Prod.ext (Subtype.ext (by
        change ((b : ℤ) * β) • (x + y) = x
        rw [smul_add]
        have hy0 : ((b : ℤ) * β) • y = 0 := by
          rw [mul_comm, mul_zsmul, natCast_zsmul, hy, smul_zero]
        have hx0 : ((a : ℤ) * α) • x = 0 := by
          rw [mul_comm, mul_zsmul, natCast_zsmul, hx, smul_zero]
        rw [hy0, add_zero]
        have : ((a : ℤ) * α + (b : ℤ) * β) • x = x := by rw [hbez, one_zsmul]
        rw [add_zsmul, hx0, zero_add] at this
        exact this)) (Subtype.ext (by
        change ((a : ℤ) * α) • (x + y) = y
        rw [smul_add]
        have hy0 : ((b : ℤ) * β) • y = 0 := by
          rw [mul_comm, mul_zsmul, natCast_zsmul, hy, smul_zero]
        have hx0 : ((a : ℤ) * α) • x = 0 := by
          rw [mul_comm, mul_zsmul, natCast_zsmul, hx, smul_zero]
        rw [hx0, zero_add]
        have : ((a : ℤ) * α + (b : ℤ) * β) • y = y := by rw [hbez, one_zsmul]
        rw [add_zsmul, hy0, add_zero] at this
        exact this))
      map_add' := fun x y => Prod.ext (Subtype.ext (smul_add _ _ _))
        (Subtype.ext (smul_add _ _ _)) }

lemma card_nTorsion_dvd_pow {M : Type*} [AddCommGroup M] {n : ℕ} [Finite (nTorsion M n)]
    {q : ℕ} (hq : q.Prime) (hdvd : q ∣ Nat.card (nTorsion M n)) : q ∣ n := by
  let : Fintype (nTorsion M n) := Fintype.ofFinite _
  have : Fact q.Prime := ⟨hq⟩
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card q hdvd
  have h0 : n • x = 0 := Subtype.ext x.2
  have hdvd' : addOrderOf x ∣ n := addOrderOf_dvd_of_nsmul_eq_zero h0
  rwa [hx] at hdvd'

noncomputable def zmod_nTorsion_equiv (ℓ a b : ℕ) (hℓ : 0 < ℓ) (hba : b ≤ a) :
    nTorsion (ZMod (ℓ ^ a)) (ℓ ^ b) ≃+ ZMod (ℓ ^ b) := by
  have hpos_a : 0 < ℓ ^ a := pow_pos hℓ a
  have hpos_b : 0 < ℓ ^ b := pow_pos hℓ b
  letI : NeZero (ℓ ^ a) := ⟨Nat.ne_of_gt hpos_a⟩
  letI : NeZero (ℓ ^ b) := ⟨Nat.ne_of_gt hpos_b⟩
  have hpow : ℓ ^ (a - b) * ℓ ^ b = ℓ ^ a := by rw [← pow_add, Nat.sub_add_cancel hba]
  have hto_mem : ∀ y : ZMod (ℓ ^ b), (ℓ ^ b) • ((ℓ ^ (a - b) * y.val : ℕ) : ZMod (ℓ ^ a)) = 0 := by
    intro y
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, mul_comm (ℓ ^ b), hpow, Nat.cast_mul,
      ZMod.natCast_self, zero_mul]
  let inv : ZMod (ℓ ^ b) →+ nTorsion (ZMod (ℓ ^ a)) (ℓ ^ b) :=
    { toFun := fun y => ⟨((ℓ ^ (a - b) * y.val : ℕ) : ZMod (ℓ ^ a)), hto_mem y⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun y z => Subtype.ext (by
        change ((ℓ ^ (a - b) * (y + z).val : ℕ) : ZMod (ℓ ^ a)) =
          ((ℓ ^ (a - b) * y.val : ℕ) : ZMod (ℓ ^ a)) +
          ((ℓ ^ (a - b) * z.val : ℕ) : ZMod (ℓ ^ a))
        rw [ZMod.val_add, ← Nat.cast_add, ← mul_add]
        rw [ZMod.natCast_eq_natCast_iff']
        have hmod : ℓ ^ (a - b) * ((y.val + z.val) % ℓ ^ b) % (ℓ ^ (a - b) * ℓ ^ b) =
            ℓ ^ (a - b) * (y.val + z.val) % (ℓ ^ (a - b) * ℓ ^ b) := by
          rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
        rwa [hpow] at hmod) }
  have hinv_inj : Function.Injective inv := by
    intro y z hyz
    have hval : ((ℓ ^ (a - b) * y.val : ℕ) : ZMod (ℓ ^ a)) =
        ((ℓ ^ (a - b) * z.val : ℕ) : ZMod (ℓ ^ a)) := congrArg Subtype.val hyz
    rw [ZMod.natCast_eq_natCast_iff'] at hval
    have hval' : ℓ ^ (a - b) * y.val % (ℓ ^ (a - b) * ℓ ^ b) =
        ℓ ^ (a - b) * z.val % (ℓ ^ (a - b) * ℓ ^ b) := by rwa [hpow]
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hval'
    have hpos_d : 0 < ℓ ^ (a - b) := pow_pos hℓ (a - b)
    have hmod := Nat.eq_of_mul_eq_mul_left hpos_d hval'
    rw [Nat.mod_eq_of_lt y.val_lt, Nat.mod_eq_of_lt z.val_lt] at hmod
    exact ZMod.val_injective _ hmod
  have hinv_surj : Function.Surjective inv := by
    rintro ⟨x, hx⟩
    have hx' : (ℓ ^ b) • x = 0 := hx
    have hmul0 : ((ℓ ^ b * x.val : ℕ) : ZMod (ℓ ^ a)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hx']
    rw [ZMod.natCast_eq_zero_iff] at hmul0
    have hmul0' : ℓ ^ b * ℓ ^ (a - b) ∣ ℓ ^ b * x.val := by
      rwa [mul_comm (ℓ ^ b), hpow]
    have hdvd : ℓ ^ (a - b) ∣ x.val := (Nat.mul_dvd_mul_iff_left hpos_b).mp hmul0'
    obtain ⟨q, hq⟩ := hdvd
    have hq_lt : q < ℓ ^ b := by
      have hlt : x.val < ℓ ^ a := x.val_lt
      rw [hq, ← hpow] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    refine ⟨(q : ZMod (ℓ ^ b)), Subtype.ext ?_⟩
    change ((ℓ ^ (a - b) * (q : ZMod (ℓ ^ b)).val : ℕ) : ZMod (ℓ ^ a)) = x
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt, ← hq, ZMod.natCast_zmod_val]
  exact (AddEquiv.ofBijective inv ⟨hinv_inj, hinv_surj⟩).symm

lemma card_zmod_nTorsion (ℓ a b : ℕ) (hℓ : 0 < ℓ) :
    Nat.card (nTorsion (ZMod (ℓ ^ a)) (ℓ ^ b)) = ℓ ^ min a b := by
  have : NeZero (ℓ ^ a) := ⟨Nat.ne_of_gt (pow_pos hℓ a)⟩
  have : NeZero (ℓ ^ b) := ⟨Nat.ne_of_gt (pow_pos hℓ b)⟩
  by_cases hba : b ≤ a
  · rw [min_eq_right hba, Nat.card_congr (zmod_nTorsion_equiv ℓ a b hℓ hba).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card]
  · have hab : a ≤ b := le_of_not_ge hba
    rw [min_eq_left hab]
    have hall : ∀ x : ZMod (ℓ ^ a), x ∈ nTorsion (ZMod (ℓ ^ a)) (ℓ ^ b) := fun x => by
      change (ℓ ^ b) • x = 0
      rw [nsmul_eq_mul]
      have hdvd : ℓ ^ a ∣ ℓ ^ b := pow_dvd_pow ℓ hab
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_mul]
    have heq : nTorsion (ZMod (ℓ ^ a)) (ℓ ^ b) ≃ ZMod (ℓ ^ a) :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, hall x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, ZMod.card]

/-- Pure finite abelian `ℓ`-group theorem: if `|M[ℓ^{s₁}]| = ℓ^{2 s₁}` and `|M[ℓ^{s₂}]| = ℓ^{2 s₂}`
with `1 ≤ s₁ < s₂`, then `M[ℓ^{s₂}] ≃+ ZMod (ℓ^{s₂}) × ZMod (ℓ^{s₂})`. -/
lemma prime_pow_torsion_iso_of_two_cards {M : Type*} [AddCommGroup M] {ℓ s₁ s₂ : ℕ}
    (hℓ : ℓ.Prime) (hs₁ : 1 ≤ s₁) (hs₁₂ : s₁ < s₂)
    [Finite (nTorsion M (ℓ ^ s₂))]
    (hc₁ : Nat.card (nTorsion M (ℓ ^ s₁)) = ℓ ^ (2 * s₁))
    (hc₂ : Nat.card (nTorsion M (ℓ ^ s₂)) = ℓ ^ (2 * s₂)) :
    Nonempty (nTorsion M (ℓ ^ s₂) ≃+ ZMod (ℓ ^ s₂) × ZMod (ℓ ^ s₂)) := by
  let : Fintype (nTorsion M (ℓ ^ s₂)) := Fintype.ofFinite _
  obtain ⟨ι, hι, p, hp, e, ⟨iso0⟩⟩ :=
    AddCommGroup.equiv_directSum_zmod_of_finite (nTorsion M (ℓ ^ s₂))
  let J := {i : ι // e i ≠ 0}
  have hpi : (⨁ i : ι, ZMod (p i ^ e i)) ≃+ ((j : J) → ZMod (p j.1 ^ e j.1)) :=
    { toFun := fun f j => f j.1
      invFun := fun g =>
        (DFinsupp.equivFunOnFintype).symm fun i =>
          if hi : e i = 0 then 0 else g ⟨i, hi⟩
      left_inv := fun f => by
        ext i
        change (if hi : e i = 0 then (0 : ZMod (p i ^ e i)) else f i) = f i
        split_ifs with hi
        · have : Subsingleton (ZMod (p i ^ e i)) := by rw [hi, pow_zero]; infer_instance
          exact Subsingleton.elim _ _
        · rfl
      right_inv := fun g => by
        ext j
        change (if hi : e j.1 = 0 then 0 else g ⟨j.1, hi⟩) = g j
        rw [dif_neg j.2]
      map_add' := fun f g => by ext j; rfl }
  let iso : nTorsion M (ℓ ^ s₂) ≃+ ((j : J) → ZMod (p j.1 ^ e j.1)) := iso0.trans hpi
  have hpe : ∀ j : J, p j.1 = ℓ ∧ 1 ≤ e j.1 ∧ e j.1 ≤ s₂ := by
    intro j
    have he_pos : 1 ≤ e j.1 := Nat.pos_of_ne_zero j.2
    have hgt1 : 1 < p j.1 ^ e j.1 := one_lt_pow₀ (hp j.1).one_lt j.2
    have : NeZero (p j.1 ^ e j.1) := ⟨by omega⟩
    let v : (k : J) → ZMod (p k.1 ^ e k.1) :=
      fun k => if hk : k = j then hk ▸ (1 : ZMod (p j.1 ^ e j.1)) else 0
    have hv0 : (ℓ ^ s₂) • v = 0 := by
      have hx := (iso.symm v).2
      have h0 : (ℓ ^ s₂) • iso.symm v = 0 := Subtype.ext hx
      have := congrArg iso h0
      rw [map_nsmul, map_zero, AddEquiv.apply_symm_apply] at this
      exact this
    have hvj : (ℓ ^ s₂) • (1 : ZMod (p j.1 ^ e j.1)) = 0 := by
      have := congrFun hv0 j
      simpa [v] using this
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at hvj
    have hp_dvd : p j.1 ∣ ℓ ^ s₂ := dvd_trans (dvd_pow_self _ j.2) hvj
    have hp_eq : p j.1 = ℓ :=
      ((Nat.Prime.dvd_iff_eq hℓ (hp j.1).ne_one).mp ((hp j.1).dvd_of_dvd_pow hp_dvd)).symm
    rw [hp_eq] at hvj
    have he_le : e j.1 ≤ s₂ := (Nat.pow_dvd_pow_iff_le_right hℓ.one_lt).mp hvj
    exact ⟨hp_eq, he_pos, he_le⟩
  have hsum_e : ∑ j : J, e j.1 = 2 * s₂ := by
    have hcard := Nat.card_congr iso.toEquiv
    rw [hc₂, Nat.card_pi] at hcard
    have hprod : (∏ j : J, Nat.card (ZMod (p j.1 ^ e j.1))) = ℓ ^ (∑ j : J, e j.1) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      have : NeZero (p j.1 ^ e j.1) := ⟨Nat.ne_of_gt (pow_pos (hp j.1).pos _)⟩
      rw [Nat.card_eq_fintype_card, ZMod.card, (hpe j).1]
    rw [hprod] at hcard
    exact Nat.pow_right_injective hℓ.two_le hcard.symm
  have hA1_equiv : nTorsion M (ℓ ^ s₁) ≃
      ((j : J) → nTorsion (ZMod (p j.1 ^ e j.1)) (ℓ ^ s₁)) := by
    have hle_sub : ∀ x : M, (ℓ ^ s₁) • x = 0 → (ℓ ^ s₂) • x = 0 := fun x hx =>
      nsmul_eq_zero_of_dvd (pow_dvd_pow ℓ (le_of_lt hs₁₂)) hx
    refine
      { toFun := fun x j =>
          ⟨iso ⟨x.1, hle_sub x.1 x.2⟩ j, by
            change (ℓ ^ s₁) • (iso ⟨x.1, hle_sub x.1 x.2⟩ j) = 0
            have h0 : (ℓ ^ s₁) • (⟨x.1, hle_sub x.1 x.2⟩ : nTorsion M (ℓ ^ s₂)) = 0 :=
              Subtype.ext x.2
            have := congrFun (congrArg iso h0) j
            simpa [map_nsmul] using this⟩
        invFun := fun g =>
          ⟨(iso.symm fun j => (g j).1).1, by
            have h0 : (ℓ ^ s₁) • (fun j : J => (g j).1) = 0 := by
              ext j; exact (g j).2
            have := congrArg iso.symm h0
            rw [map_nsmul, map_zero] at this
            exact congrArg Subtype.val this⟩
        left_inv := fun x => Subtype.ext (by
          change (iso.symm (iso ⟨x.1, hle_sub x.1 x.2⟩)).1 = x.1
          rw [AddEquiv.symm_apply_apply])
        right_inv := fun g => by
          ext j
          exact congrFun (AddEquiv.apply_symm_apply iso (fun k => (g k).1)) j }
  have hsum_min : ∑ j : J, min (e j.1) s₁ = 2 * s₁ := by
    have hcard := Nat.card_congr hA1_equiv
    rw [hc₁, Nat.card_pi] at hcard
    have hprod : (∏ j : J, Nat.card (nTorsion (ZMod (p j.1 ^ e j.1)) (ℓ ^ s₁))) =
        ℓ ^ (∑ j : J, min (e j.1) s₁) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [(hpe j).1]
      exact card_zmod_nTorsion ℓ (e j.1) s₁ hℓ.pos
    rw [hprod] at hcard
    exact Nat.pow_right_injective hℓ.two_le hcard.symm
  let S : Finset J := Finset.univ.filter fun j => s₁ < e j.1
  have hdiff : ∑ j ∈ S, (e j.1 - s₁) = 2 * (s₂ - s₁) := by
    have hsub : ∑ j : J, (e j.1 - min (e j.1) s₁) = 2 * s₂ - 2 * s₁ := by
      have hle_each : ∀ j : J, min (e j.1) s₁ ≤ e j.1 := fun j => min_le_left _ _
      have hadd : (∑ j : J, (e j.1 - min (e j.1) s₁)) + (∑ j : J, min (e j.1) s₁) =
          ∑ j : J, e j.1 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hle_each j)
      omega
    have hfilt : ∑ j : J, (e j.1 - min (e j.1) s₁) = ∑ j ∈ S, (e j.1 - s₁) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => s₁ < e j.1)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : J => ¬ s₁ < e j.1),
          (e j.1 - min (e j.1) s₁) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hle : e j.1 ≤ s₁ := le_of_not_gt (Finset.mem_filter.mp hj).2
        rw [min_eq_left hle, Nat.sub_self]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : s₁ < e j.1 := (Finset.mem_filter.mp hj).2
      rw [min_eq_right (le_of_lt hlt)]
    rw [← hfilt, hsub]
    omega
  have hS_ge2 : 2 ≤ S.card := by
    have hle : ∑ j ∈ S, (e j.1 - s₁) ≤ ∑ _j ∈ S, (s₂ - s₁) := by
      refine Finset.sum_le_sum fun j _ => Nat.sub_le_sub_right (hpe j).2.2 s₁
    rw [Finset.sum_const, smul_eq_mul, hdiff] at hle
    have hpos : 0 < s₂ - s₁ := by omega
    exact Nat.le_of_mul_le_mul_right hle hpos
  have hS_eq2_and_full :
      S.card = 2 ∧ (Finset.univ.filter fun j : J => ¬ s₁ < e j.1).card = 0 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => s₁ < e j.1)
      (fun j : J => min (e j.1) s₁)
    rw [hsum_min] at hsplit
    have hpart1 : ∑ j ∈ S, min (e j.1) s₁ = S.card * s₁ := by
      calc ∑ j ∈ S, min (e j.1) s₁ = ∑ _j ∈ S, s₁ := by
            refine Finset.sum_congr rfl fun j hj =>
              min_eq_right (le_of_lt (Finset.mem_filter.mp hj).2)
        _ = S.card * s₁ := by rw [Finset.sum_const, smul_eq_mul]
    have hpart2 : (Finset.univ.filter fun j : J => ¬ s₁ < e j.1).card ≤
        ∑ j ∈ Finset.univ.filter (fun j : J => ¬ s₁ < e j.1), min (e j.1) s₁ := by
      calc (Finset.univ.filter fun j : J => ¬ s₁ < e j.1).card
          = ∑ _j ∈ Finset.univ.filter (fun j : J => ¬ s₁ < e j.1), 1 := by simp
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : J => ¬ s₁ < e j.1), min (e j.1) s₁ := by
            refine Finset.sum_le_sum fun j _ => le_min (hpe j).2.1 hs₁
    have hmul_ge : 2 * s₁ ≤ S.card * s₁ := Nat.mul_le_mul_right s₁ hS_ge2
    have hsum_eq : S.card * s₁ +
        ∑ j ∈ Finset.univ.filter (fun j : J => ¬ s₁ < e j.1), min (e j.1) s₁ = 2 * s₁ := by
      rw [← hpart1]; exact hsplit
    have hcard_le : S.card * s₁ ≤ 2 * s₁ := by omega
    have hS_le2 : S.card ≤ 2 := Nat.le_of_mul_le_mul_right hcard_le (by omega)
    omega
  have hJ_card : Fintype.card J = 2 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset J))
      (fun j : J => s₁ < e j.1)
    rw [Finset.card_univ] at this
    change S.card + (Finset.univ.filter fun j : J => ¬ s₁ < e j.1).card = Fintype.card J at this
    omega
  have he_eq : ∀ j : J, e j.1 = s₂ := by
    intro j
    by_contra hne
    have hlt : e j.1 < s₂ := lt_of_le_of_ne (hpe j).2.2 hne
    have hsum_lt : ∑ k : J, e k.1 < ∑ _k : J, s₂ := by
      refine Finset.sum_lt_sum (fun k _ => (hpe k).2.2) ⟨j, Finset.mem_univ j, hlt⟩
    rw [Finset.sum_const, Finset.card_univ, hJ_card, smul_eq_mul, hsum_e] at hsum_lt
    omega
  have heq_fin2 : J ≃ Fin 2 := Fintype.equivFinOfCardEq hJ_card
  let iso2 : ((j : J) → ZMod (p j.1 ^ e j.1)) ≃+ ZMod (ℓ ^ s₂) × ZMod (ℓ ^ s₂) :=
    { toFun := fun f =>
        let j0 := heq_fin2.symm 0
        let j1 := heq_fin2.symm 1
        ((hpe j0).1 ▸ (he_eq j0) ▸ f j0, (hpe j1).1 ▸ (he_eq j1) ▸ f j1)
      invFun := fun xy j =>
        (hpe j).1.symm ▸ (he_eq j).symm ▸ (if heq_fin2 j = 0 then xy.1 else xy.2)
      left_inv := fun f => by
        ext j
        have h01 : heq_fin2 j = 0 ∨ heq_fin2 j = 1 := by
          have := (heq_fin2 j).isLt; omega
        rcases h01 with h0 | h1
        · have hj : heq_fin2.symm 0 = j := by rw [← h0, Equiv.symm_apply_apply]
          simp only [h0, ↓reduceIte]
          subst hj
          cases (hpe (heq_fin2.symm 0)).1
          cases (he_eq (heq_fin2.symm 0))
          rfl
        · have hj : heq_fin2.symm 1 = j := by rw [← h1, Equiv.symm_apply_apply]
          simp only [h1, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
          subst hj
          cases (hpe (heq_fin2.symm 1)).1
          cases (he_eq (heq_fin2.symm 1))
          rfl
      right_inv := fun ⟨x, y⟩ => by
        simp only [Equiv.apply_symm_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
        refine Prod.ext ?_ ?_
        · cases (hpe (heq_fin2.symm 0)).1; cases (he_eq (heq_fin2.symm 0)); rfl
        · cases (hpe (heq_fin2.symm 1)).1; cases (he_eq (heq_fin2.symm 1)); rfl
      map_add' := fun f g => by
        refine Prod.ext ?_ ?_
        · cases (hpe (heq_fin2.symm 0)).1; cases (he_eq (heq_fin2.symm 0)); rfl
        · cases (hpe (heq_fin2.symm 1)).1; cases (he_eq (heq_fin2.symm 1)); rfl }
  exact ⟨iso.trans iso2⟩

/-! ### Section 4: From `card M[3^m - 1] = (3^m - 1)^2` to `TateMod 3 M ≃ₗ (R × R)` -/

section AbstractTate

variable {M : Type*} [AddCommGroup M]
variable (hcard : ∀ m : ℕ, 0 < m → Even m →
  Finite (nTorsion M (3 ^ m - 1)) ∧ Nat.card (nTorsion M (3 ^ m - 1)) = (3 ^ m - 1) ^ 2)

include hcard

lemma exists_prime_pow_card (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ) (_hr : 1 ≤ r) :
    ∃ s : ℕ, r ≤ s ∧ Finite (nTorsion M (ℓ ^ s)) ∧
      Nat.card (nTorsion M (ℓ ^ s)) = ℓ ^ (2 * s) := by
  have hcop3 : Nat.Coprime 3 (ℓ ^ r) := (coprime_prime_pow_three hℓ hℓ3 r).symm
  let m := 2 * Nat.totient (ℓ ^ r)
  have hm_pos : 0 < m := Nat.mul_pos (by norm_num) (Nat.totient_pos.mpr (pow_pos hℓ.pos r))
  have hm_even : Even m := ⟨Nat.totient (ℓ ^ r), two_mul _⟩
  have hmod1 : 3 ^ Nat.totient (ℓ ^ r) ≡ 1 [MOD ℓ ^ r] := Nat.ModEq.pow_totient hcop3
  have hmod2 : 3 ^ m ≡ 1 [MOD ℓ ^ r] := by
    have : 3 ^ m = (3 ^ Nat.totient (ℓ ^ r)) ^ 2 := by rw [← pow_mul, mul_comm _ 2]
    rw [this]
    simpa using hmod1.pow 2
  have h1le : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have hdvd_r : ℓ ^ r ∣ 3 ^ m - 1 := (Nat.modEq_iff_dvd' h1le).mp hmod2.symm
  set N := 3 ^ m - 1
  have hN_pos : 0 < N := by
    have hgt : 1 < 3 ^ m := one_lt_pow₀ (by norm_num : 1 < 3) (Nat.ne_of_gt hm_pos)
    omega
  have : Fact ℓ.Prime := ⟨hℓ⟩
  set s := padicValNat ℓ N
  have hs_dvd : ℓ ^ s ∣ N := pow_padicValNat_dvd
  have hr_le_s : r ≤ s := (padicValNat_dvd_iff_le (Nat.ne_of_gt hN_pos)).mp hdvd_r
  set u := N / ℓ ^ s
  have hN_eq : ℓ ^ s * u = N := Nat.mul_div_cancel' hs_dvd
  have hℓ_ndvd_u : ¬ ℓ ∣ u := by
    intro hdu
    have hpow_dvd : ℓ ^ (s + 1) ∣ N := by
      rw [← hN_eq, pow_succ]
      exact mul_dvd_mul_left (ℓ ^ s) hdu
    have hle := (padicValNat_dvd_iff_le (Nat.ne_of_gt hN_pos)).mp hpow_dvd
    omega
  have hu_ne : u ≠ 0 := fun hu0 => hℓ_ndvd_u (hu0 ▸ dvd_zero ℓ)
  have hcop_su : Nat.Coprime (ℓ ^ s) u :=
    ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓ_ndvd_u).pow_left s
  obtain ⟨hfinN, hcardN⟩ := hcard m hm_pos hm_even
  have heq : nTorsion M N ≃+ nTorsion M (ℓ ^ s) × nTorsion M u := by
    rw [← hN_eq]; exact nTorsion_coprime_equiv M hcop_su
  have hfin_prod : Finite (nTorsion M (ℓ ^ s) × nTorsion M u) := Finite.of_equiv _ heq.toEquiv
  have hfin_s : Finite (nTorsion M (ℓ ^ s)) :=
    Finite.of_injective (fun x : nTorsion M (ℓ ^ s) => (x, (0 : nTorsion M u)))
      (fun _ _ h => (Prod.mk.inj h).1)
  have hfin_u : Finite (nTorsion M u) :=
    Finite.of_injective (fun y : nTorsion M u => ((0 : nTorsion M (ℓ ^ s)), y))
      (fun _ _ h => (Prod.mk.inj h).2)
  have hcard_mul :
      Nat.card (nTorsion M (ℓ ^ s)) * Nat.card (nTorsion M u) = ℓ ^ (2 * s) * u ^ 2 := by
    have h1 := Nat.card_congr heq.toEquiv
    rw [hcardN, Nat.card_prod] at h1
    rw [← h1]
    change N ^ 2 = ℓ ^ (2 * s) * u ^ 2
    rw [← hN_eq, mul_pow, ← pow_mul, mul_comm s 2]
  have hcard_s_pos : 0 < Nat.card (nTorsion M (ℓ ^ s)) := Nat.card_pos
  have hcard_u_pos : 0 < Nat.card (nTorsion M u) := Nat.card_pos
  have hcop_u_card : Nat.Coprime (Nat.card (nTorsion M u)) ℓ := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ]
    intro hd
    exact hℓ_ndvd_u (card_nTorsion_dvd_pow hℓ hd)
  have hcard_s_pow : ∃ t, Nat.card (nTorsion M (ℓ ^ s)) = ℓ ^ t := by
    have hdvd_pow : Nat.card (nTorsion M (ℓ ^ s)) ∣ ℓ ^ (2 * s) := by
      have hdvd_prod : Nat.card (nTorsion M (ℓ ^ s)) ∣ ℓ ^ (2 * s) * u ^ 2 := ⟨_, hcard_mul.symm⟩
      have hcop_s_u : Nat.Coprime (Nat.card (nTorsion M (ℓ ^ s))) (u ^ 2) := by
        refine Nat.Coprime.pow_right 2 ?_
        by_contra hnc
        have hgt : 1 < Nat.gcd (Nat.card (nTorsion M (ℓ ^ s))) u := by
          have hpos : 0 < Nat.gcd (Nat.card (nTorsion M (ℓ ^ s))) u :=
            Nat.gcd_pos_of_pos_left _ hcard_s_pos
          change Nat.gcd _ _ ≠ 1 at hnc
          omega
        let q := (Nat.gcd (Nat.card (nTorsion M (ℓ ^ s))) u).minFac
        have hq : q.Prime := Nat.minFac_prime (by omega)
        have hq_s : q ∣ Nat.card (nTorsion M (ℓ ^ s)) :=
          dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
        have hq_u : q ∣ u := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
        have hq_ℓs : q ∣ ℓ ^ s := card_nTorsion_dvd_pow hq hq_s
        have hq_eq : q = ℓ :=
          ((Nat.Prime.dvd_iff_eq hℓ hq.ne_one).mp (hq.dvd_of_dvd_pow hq_ℓs)).symm
        rw [hq_eq] at hq_u
        exact hℓ_ndvd_u hq_u
      exact hcop_s_u.dvd_of_dvd_mul_right hdvd_prod
    obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hℓ).mp hdvd_pow
    exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hcard_s_pow
  have ht_eq : t = 2 * s := by
    have hv := congrArg (padicValNat ℓ) hcard_mul
    rw [ht, padicValNat.mul (pow_ne_zero t hℓ.ne_zero) (Nat.ne_of_gt hcard_u_pos),
      padicValNat.mul (pow_ne_zero (2 * s) hℓ.ne_zero) (pow_ne_zero 2 hu_ne),
      padicValNat.prime_pow, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (Nat.Prime.coprime_iff_not_dvd hℓ |>.mp hcop_u_card.symm),
      padicValNat.eq_zero_of_not_dvd (fun h => hℓ_ndvd_u (hℓ.dvd_of_dvd_pow h))] at hv
    omega
  exact ⟨s, hr_le_s, hfin_s, by rw [ht, ht_eq]⟩

lemma prime_pow_torsion_iso (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ) (hr : 1 ≤ r) :
    Finite (nTorsion M (ℓ ^ r)) ∧
    Nonempty (nTorsion M (ℓ ^ r) ≃+ ZMod (ℓ ^ r) × ZMod (ℓ ^ r)) := by
  obtain ⟨s₁, hs₁, _, hc₁⟩ := exists_prime_pow_card hcard ℓ hℓ hℓ3 1 le_rfl
  obtain ⟨s₂, hs₂, hfin₂, hc₂⟩ :=
    exists_prime_pow_card hcard ℓ hℓ hℓ3 (max (s₁ + 1) r) (by omega)
  have hs₁₂ : s₁ < s₂ := by omega
  have hr_le : r ≤ s₂ := by omega
  obtain ⟨iso2⟩ := prime_pow_torsion_iso_of_two_cards hℓ hs₁ hs₁₂ hc₁ hc₂
  have hle_sub : ∀ x : M, (ℓ ^ r) • x = 0 → (ℓ ^ s₂) • x = 0 := fun x hx =>
    nsmul_eq_zero_of_dvd (pow_dvd_pow ℓ hr_le) hx
  let iso_r1 : nTorsion M (ℓ ^ r) ≃+
      nTorsion (ZMod (ℓ ^ s₂)) (ℓ ^ r) × nTorsion (ZMod (ℓ ^ s₂)) (ℓ ^ r) :=
    { toFun := fun x =>
        (⟨(iso2 ⟨x.1, hle_sub x.1 x.2⟩).1, by
            change (ℓ ^ r) • (iso2 ⟨x.1, hle_sub x.1 x.2⟩).1 = 0
            have h0 : (ℓ ^ r) • (⟨x.1, hle_sub x.1 x.2⟩ : nTorsion M (ℓ ^ s₂)) = 0 :=
              Subtype.ext x.2
            have := congrArg (Prod.fst ∘ iso2) h0
            simpa [map_nsmul] using this⟩,
         ⟨(iso2 ⟨x.1, hle_sub x.1 x.2⟩).2, by
            change (ℓ ^ r) • (iso2 ⟨x.1, hle_sub x.1 x.2⟩).2 = 0
            have h0 : (ℓ ^ r) • (⟨x.1, hle_sub x.1 x.2⟩ : nTorsion M (ℓ ^ s₂)) = 0 :=
              Subtype.ext x.2
            have := congrArg (Prod.snd ∘ iso2) h0
            simpa [map_nsmul] using this⟩)
      invFun := fun y =>
        ⟨(iso2.symm (y.1.1, y.2.1)).1, by
          have h0 : (ℓ ^ r) • (y.1.1, y.2.1) = 0 := Prod.ext y.1.2 y.2.2
          have := congrArg iso2.symm h0
          rw [map_nsmul, map_zero] at this
          exact congrArg Subtype.val this⟩
      left_inv := fun x => Subtype.ext (by
        change (iso2.symm (iso2 ⟨x.1, hle_sub x.1 x.2⟩)).1 = x.1
        rw [AddEquiv.symm_apply_apply])
      right_inv := fun ⟨⟨a, _⟩, ⟨b, _⟩⟩ => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (iso2 (iso2.symm (a, b))).1 = a; rw [AddEquiv.apply_symm_apply]
        · change (iso2 (iso2.symm (a, b))).2 = b; rw [AddEquiv.apply_symm_apply]
      map_add' := fun x y => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (iso2 (⟨x.1, hle_sub x.1 x.2⟩ + ⟨y.1, hle_sub y.1 y.2⟩)).1 = _
          rw [map_add]; rfl
        · change (iso2 (⟨x.1, hle_sub x.1 x.2⟩ + ⟨y.1, hle_sub y.1 y.2⟩)).2 = _
          rw [map_add]; rfl }
  let e1 := zmod_nTorsion_equiv ℓ s₂ r hℓ.pos hr_le
  let iso_r := iso_r1.trans (AddEquiv.prodCongr e1 e1)
  have : NeZero (ℓ ^ r) := ⟨Nat.ne_of_gt (pow_pos hℓ.pos r)⟩
  exact ⟨Finite.of_equiv _ iso_r.symm.toEquiv, ⟨iso_r⟩⟩

lemma mul_prime_surj (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ) (hr : 1 ≤ r)
    (y : nTorsion M (ℓ ^ r)) :
    ∃ x : nTorsion M (ℓ ^ (r + 1)), ℓ • x.1 = y.1 := by
  obtain ⟨_, ⟨iso⟩⟩ := prime_pow_torsion_iso hcard ℓ hℓ hℓ3 (r + 1) (by omega)
  have hy_sub : (ℓ ^ (r + 1)) • y.1 = 0 :=
    nsmul_eq_zero_of_dvd (pow_dvd_pow ℓ (Nat.le_succ r)) y.2
  let ab := iso ⟨y.1, hy_sub⟩
  have : NeZero (ℓ ^ (r + 1)) := ⟨Nat.ne_of_gt (pow_pos hℓ.pos (r + 1))⟩
  have h1 : (ℓ ^ r) • ab.1 = 0 := by
    have h0 : (ℓ ^ r) • (⟨y.1, hy_sub⟩ : nTorsion M (ℓ ^ (r + 1))) = 0 := Subtype.ext y.2
    have := congrArg (Prod.fst ∘ iso) h0
    simpa [map_nsmul] using this
  have h2 : (ℓ ^ r) • ab.2 = 0 := by
    have h0 : (ℓ ^ r) • (⟨y.1, hy_sub⟩ : nTorsion M (ℓ ^ (r + 1))) = 0 := Subtype.ext y.2
    have := congrArg (Prod.snd ∘ iso) h0
    simpa [map_nsmul] using this
  have hdvd1 : ℓ ∣ ab.1.val := by
    have hm : ((ℓ ^ r * ab.1.val : ℕ) : ZMod (ℓ ^ (r + 1))) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, h1]
    rw [ZMod.natCast_eq_zero_iff] at hm
    have hm' : ℓ ^ r * ℓ ∣ ℓ ^ r * ab.1.val := by rwa [← pow_succ]
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hℓ.pos r)).mp hm'
  have hdvd2 : ℓ ∣ ab.2.val := by
    have hm : ((ℓ ^ r * ab.2.val : ℕ) : ZMod (ℓ ^ (r + 1))) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, h2]
    rw [ZMod.natCast_eq_zero_iff] at hm
    have hm' : ℓ ^ r * ℓ ∣ ℓ ^ r * ab.2.val := by rwa [← pow_succ]
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hℓ.pos r)).mp hm'
  obtain ⟨q1, hq1⟩ := hdvd1
  obtain ⟨q2, hq2⟩ := hdvd2
  refine ⟨iso.symm ((q1 : ZMod (ℓ ^ (r + 1))), (q2 : ZMod (ℓ ^ (r + 1)))), ?_⟩
  have hsmul : ℓ • ((q1 : ZMod (ℓ ^ (r + 1))), (q2 : ZMod (ℓ ^ (r + 1)))) = ab := by
    refine Prod.ext ?_ ?_
    · change ℓ • (q1 : ZMod (ℓ ^ (r + 1))) = ab.1
      rw [nsmul_eq_mul, ← Nat.cast_mul, ← hq1, ZMod.natCast_zmod_val]
    · change ℓ • (q2 : ZMod (ℓ ^ (r + 1))) = ab.2
      rw [nsmul_eq_mul, ← Nat.cast_mul, ← hq2, ZMod.natCast_zmod_val]
  have := congrArg iso.symm hsmul
  rw [map_nsmul, AddEquiv.symm_apply_apply] at this
  exact congrArg Subtype.val this

/-- Recursive lift of a base point in `M[ℓ]` to a compatible sequence in `M[ℓ^r]`,
with `r = 0 ↦ 0`. -/
noncomputable def liftSeq (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3)
    (u1 : nTorsion M ℓ) : (r : ℕ) → nTorsion M (ℓ ^ r)
  | 0 => ⟨0, smul_zero 1⟩
  | 1 => ⟨u1.1, by simp [u1.2]⟩
  | r + 2 =>
    Classical.choose
      (mul_prime_surj hcard ℓ hℓ hℓ3 (r + 1) (Nat.succ_pos r) (liftSeq ℓ hℓ hℓ3 u1 (r + 1)))

lemma liftSeq_one (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (u1 : nTorsion M ℓ) :
    (liftSeq hcard ℓ hℓ hℓ3 u1 1).1 = u1.1 := rfl

lemma liftSeq_succ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (u1 : nTorsion M ℓ) (r : ℕ) :
    ℓ • (liftSeq hcard ℓ hℓ hℓ3 u1 (r + 1)).1 = (liftSeq hcard ℓ hℓ hℓ3 u1 r).1 := by
  cases r with
  | zero => exact u1.2
  | succ r =>
    exact Classical.choose_spec
      (mul_prime_surj hcard ℓ hℓ hℓ3 (r + 1) (Nat.succ_pos r) (liftSeq hcard ℓ hℓ hℓ3 u1 (r + 1)))

lemma liftSeq_pow (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (u1 : nTorsion M ℓ) (r k : ℕ) :
    (ℓ ^ k) • (liftSeq hcard ℓ hℓ hℓ3 u1 (r + k)).1 = (liftSeq hcard ℓ hℓ hℓ3 u1 r).1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show r + (k + 1) = (r + k) + 1 by omega, pow_succ, mul_nsmul', liftSeq_succ, ih]

lemma liftSeq_basis (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (u1 v1 : nTorsion M ℓ)
    (hli : ∀ a b : ℕ, a • u1.1 + b • v1.1 = 0 → ℓ ∣ a ∧ ℓ ∣ b) (r : ℕ) :
    Function.Bijective (fun ab : ZMod (ℓ ^ r) × ZMod (ℓ ^ r) =>
      (⟨ab.1.val • (liftSeq hcard ℓ hℓ hℓ3 u1 r).1 +
        ab.2.val • (liftSeq hcard ℓ hℓ hℓ3 v1 r).1, by
          change (ℓ ^ r) • _ = 0
          rw [smul_add, smul_comm, (liftSeq hcard ℓ hℓ hℓ3 u1 r).2, smul_zero,
            smul_comm, (liftSeq hcard ℓ hℓ hℓ3 v1 r).2, smul_zero, add_zero]⟩ :
        nTorsion M (ℓ ^ r))) := by
  cases r with
  | zero =>
    constructor
    · intro x y _
      have : Subsingleton (ZMod (ℓ ^ 0) × ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim x y
    · rintro ⟨x, hx⟩
      refine ⟨(0, 0), Subtype.ext ?_⟩
      have hx0 : x = 0 := by
        change (1 : ℕ) • x = 0 at hx
        rwa [one_nsmul] at hx
      simp [hx0, liftSeq]
  | succ r =>
    have : NeZero (ℓ ^ (r + 1)) := ⟨Nat.ne_of_gt (pow_pos hℓ.pos _)⟩
    have hli_all : ∀ k a b : ℕ,
        a • (liftSeq hcard ℓ hℓ hℓ3 u1 (k + 1)).1 +
        b • (liftSeq hcard ℓ hℓ hℓ3 v1 (k + 1)).1 = 0 →
        ℓ ^ (k + 1) ∣ a ∧ ℓ ^ (k + 1) ∣ b := by
      intro k
      induction k with
      | zero =>
        intro a b hab
        simpa [liftSeq_one] using hli a b hab
      | succ k ih =>
        intro a b hab
        have hmul : (ℓ ^ (k + 1)) • (a • (liftSeq hcard ℓ hℓ hℓ3 u1 (k + 2)).1 +
            b • (liftSeq hcard ℓ hℓ hℓ3 v1 (k + 2)).1) = 0 := by rw [hab, smul_zero]
        rw [smul_add, smul_comm _ a, smul_comm _ b] at hmul
        have hu : (ℓ ^ (k + 1)) • (liftSeq hcard ℓ hℓ hℓ3 u1 (k + 2)).1 = u1.1 := by
          have := liftSeq_pow hcard ℓ hℓ hℓ3 u1 1 (k + 1)
          rw [show 1 + (k + 1) = k + 2 by omega, liftSeq_one] at this
          exact this
        have hv : (ℓ ^ (k + 1)) • (liftSeq hcard ℓ hℓ hℓ3 v1 (k + 2)).1 = v1.1 := by
          have := liftSeq_pow hcard ℓ hℓ hℓ3 v1 1 (k + 1)
          rw [show 1 + (k + 1) = k + 2 by omega, liftSeq_one] at this
          exact this
        rw [hu, hv] at hmul
        obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := hli a b hmul
        rw [mul_nsmul, mul_nsmul, liftSeq_succ, liftSeq_succ] at hab
        obtain ⟨ha', hb'⟩ := ih a' b' hab
        rw [pow_succ']
        exact ⟨mul_dvd_mul_left ℓ ha', mul_dvd_mul_left ℓ hb'⟩
    let φ : ZMod (ℓ ^ (r + 1)) × ZMod (ℓ ^ (r + 1)) →+ nTorsion M (ℓ ^ (r + 1)) :=
      { toFun := fun ab =>
          ⟨ab.1.val • (liftSeq hcard ℓ hℓ hℓ3 u1 (r + 1)).1 +
           ab.2.val • (liftSeq hcard ℓ hℓ hℓ3 v1 (r + 1)).1, by
            change (ℓ ^ (r + 1)) • _ = 0
            rw [smul_add, smul_comm, (liftSeq hcard ℓ hℓ hℓ3 u1 (r + 1)).2, smul_zero,
              smul_comm, (liftSeq hcard ℓ hℓ hℓ3 v1 (r + 1)).2, smul_zero, add_zero]⟩
        map_zero' := Subtype.ext (by simp)
        map_add' := fun x y => Subtype.ext (by
          change (x.1 + y.1).val • _ + (x.2 + y.2).val • _ =
            (x.1.val • _ + x.2.val • _) + (y.1.val • _ + y.2.val • _)
          rw [ZMod.val_add, ZMod.val_add,
            nsmul_mod_eq (liftSeq hcard ℓ hℓ hℓ3 u1 (r + 1)).2,
            nsmul_mod_eq (liftSeq hcard ℓ hℓ hℓ3 v1 (r + 1)).2,
            add_nsmul, add_nsmul]
          abel) }
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro ab hab
      have h0 : ab.1.val • (liftSeq hcard ℓ hℓ hℓ3 u1 (r + 1)).1 +
          ab.2.val • (liftSeq hcard ℓ hℓ hℓ3 v1 (r + 1)).1 = 0 := congrArg Subtype.val hab
      obtain ⟨ha, hb⟩ := hli_all r ab.1.val ab.2.val h0
      refine Prod.ext ?_ ?_
      · change ab.1 = 0; rw [← ZMod.natCast_zmod_val ab.1, ZMod.natCast_eq_zero_iff]; exact ha
      · change ab.2 = 0; rw [← ZMod.natCast_zmod_val ab.2, ZMod.natCast_eq_zero_iff]; exact hb
    obtain ⟨hfin, ⟨iso⟩⟩ := prime_pow_torsion_iso hcard ℓ hℓ hℓ3 (r + 1) (by omega)
    let : Fintype (nTorsion M (ℓ ^ (r + 1))) := Fintype.ofFinite _
    have hcard_eq : Fintype.card (ZMod (ℓ ^ (r + 1)) × ZMod (ℓ ^ (r + 1))) =
        Fintype.card (nTorsion M (ℓ ^ (r + 1))) := (Fintype.card_congr iso.toEquiv).symm
    exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_eq⟩

noncomputable def basePair (P₀ Q₁ : M) (h2P₀ : 2 • P₀ = 0) (h2Q₁ : 2 • Q₁ = 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) : nTorsion M ℓ × nTorsion M ℓ :=
  if h2 : ℓ = 2 then
    (⟨Q₁, h2 ▸ h2Q₁⟩, ⟨P₀, h2 ▸ h2P₀⟩)
  else
    let iso := Classical.choice (prime_pow_torsion_iso hcard ℓ hℓ hℓ3 1 le_rfl).2
    let u := iso.symm (1, 0)
    let v := iso.symm (0, 1)
    (⟨u.1, by simpa using u.2⟩, ⟨v.1, by simpa using v.2⟩)

lemma basePair_li (P₀ Q₁ : M) (hP₀ : P₀ ≠ 0) (hQ₁ : Q₁ ≠ 0) (hPQ : P₀ ≠ Q₁)
    (h2P₀ : 2 • P₀ = 0) (h2Q₁ : 2 • Q₁ = 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (a b : ℕ)
    (hab : a • (basePair hcard P₀ Q₁ h2P₀ h2Q₁ ℓ hℓ hℓ3).1.1 +
           b • (basePair hcard P₀ Q₁ h2P₀ h2Q₁ ℓ hℓ hℓ3).2.1 = 0) :
    ℓ ∣ a ∧ ℓ ∣ b := by
  unfold basePair at hab
  split_ifs at hab with h2
  · subst h2
    have ha_mod := nsmul_mod_eq h2Q₁ a
    have hb_mod := nsmul_mod_eq h2P₀ b
    rw [← ha_mod, ← hb_mod] at hab
    have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha2 with ha0 | ha1 <;> rcases hb2 with hb0 | hb1
    · exact ⟨Nat.dvd_of_mod_eq_zero ha0, Nat.dvd_of_mod_eq_zero hb0⟩
    · simp only [ha0, hb1, zero_nsmul, one_nsmul, zero_add] at hab
      exact absurd hab hP₀
    · simp only [ha1, hb0, zero_nsmul, one_nsmul, add_zero] at hab
      exact absurd hab hQ₁
    · simp only [ha1, hb1, one_nsmul] at hab
      have hneg : Q₁ = -P₀ := eq_neg_of_add_eq_zero_left hab
      have hnegP : -P₀ = P₀ := by
        have h : P₀ + P₀ = 0 := by simpa [two_nsmul] using h2P₀
        exact (eq_neg_of_add_eq_zero_left h).symm
      rw [hnegP] at hneg
      exact absurd hneg.symm hPQ
  · set iso := Classical.choice (prime_pow_torsion_iso hcard ℓ hℓ hℓ3 1 le_rfl).2
    have h0 : a • iso.symm (1, 0) + b • iso.symm (0, 1) = 0 := Subtype.ext hab
    have h1 := congrArg iso h0
    rw [map_add, map_nsmul, map_nsmul, map_zero,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at h1
    have hf : (a : ZMod (ℓ ^ 1)) = 0 := by
      have := congrArg Prod.fst h1
      simpa [nsmul_eq_mul] using this
    have hs : (b : ZMod (ℓ ^ 1)) = 0 := by
      have := congrArg Prod.snd h1
      simpa [nsmul_eq_mul] using this
    rw [ZMod.natCast_eq_zero_iff, pow_one] at hf hs
    exact ⟨hf, hs⟩

omit hcard in
noncomputable def gluePrimeTerm
    (u : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 3 → (r : ℕ) → nTorsion M (ℓ ^ r))
    (m : IPrimeTo 3) (ℓ : ℕ) : M :=
  if h : ℓ ∈ m.1.primeFactors then
    let hℓ : ℓ.Prime := Nat.prime_of_mem_primeFactors h
    let hℓ3 : ℓ ≠ 3 := ne_three_of_mem_primeFactors h
    let r := padicValNat ℓ m.1
    let c := m.1 / ℓ ^ r
    ((c : ZMod (ℓ ^ r))⁻¹).val • (u ℓ hℓ hℓ3 r).1
  else 0

omit hcard in
/-- CRT gluing of prime-power sequences (indexed by `r : ℕ` for `ℓ^r`) into `TateMod 3 M`. -/
noncomputable def gluePrimeSeq
    (u : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 3 → (r : ℕ) → nTorsion M (ℓ ^ r))
    (hcompat : ∀ ℓ hℓ hℓ3 r, ℓ • (u ℓ hℓ hℓ3 (r + 1)).1 = (u ℓ hℓ hℓ3 r).1) :
    TateMod 3 M :=
  ⟨fun m => ∑ ℓ ∈ m.1.primeFactors, gluePrimeTerm u m ℓ,
   by
     intro m
     rw [Finset.smul_sum]
     refine Finset.sum_eq_zero fun ℓ hℓmem => ?_
     simp only [gluePrimeTerm, dif_pos hℓmem]
     have hℓ : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓmem
     have hℓ3 : ℓ ≠ 3 := ne_three_of_mem_primeFactors hℓmem
     have : Fact ℓ.Prime := ⟨hℓ⟩
     rw [smul_comm]
     have h0 : m.1 • (u ℓ hℓ hℓ3 (padicValNat ℓ m.1)).1 = 0 :=
       nsmul_eq_zero_of_dvd pow_padicValNat_dvd (u ℓ hℓ hℓ3 (padicValNat ℓ m.1)).2
     rw [h0, smul_zero],
   by
     have hpow : ∀ ℓ hℓ hℓ3 r k, (ℓ ^ k) • (u ℓ hℓ hℓ3 (r + k)).1 = (u ℓ hℓ hℓ3 r).1 := by
       intro ℓ hℓ hℓ3 r k
       induction k with
       | zero => simp
       | succ k ih =>
         rw [show r + (k + 1) = (r + k) + 1 by omega, pow_succ, mul_nsmul', hcompat, ih]
     intro m n hmn
     rw [Finset.smul_sum]
     have hsub : m.1.primeFactors ⊆ n.1.primeFactors :=
       Nat.primeFactors_mono hmn (Nat.ne_of_gt n.2.1)
     rw [← Finset.sum_subset hsub]
     · refine Finset.sum_congr rfl fun ℓ hℓm => ?_
       have hℓn : ℓ ∈ n.1.primeFactors := hsub hℓm
       simp only [gluePrimeTerm, dif_pos hℓm, dif_pos hℓn]
       have hℓ : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓm
       have hℓ3 : ℓ ≠ 3 := ne_three_of_mem_primeFactors hℓm
       have : Fact ℓ.Prime := ⟨hℓ⟩
       set rm := padicValNat ℓ m.1
       set rn := padicValNat ℓ n.1
       have hrm_le : rm ≤ rn :=
         (padicValNat_dvd_iff_le (Nat.ne_of_gt n.2.1)).mp (dvd_trans pow_padicValNat_dvd hmn)
       set q := n.1 / m.1
       have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd n.2.1 hmn) m.2.1
       have hqm : q * m.1 = n.1 := Nat.div_mul_cancel hmn
       have hrq : padicValNat ℓ q = rn - rm := by
         have hv := padicValNat.mul (p := ℓ) (Nat.ne_of_gt hq_pos) (Nat.ne_of_gt m.2.1)
         rw [hqm] at hv; omega
       have hq_dvd : ℓ ^ (rn - rm) ∣ q := hrq ▸ pow_padicValNat_dvd
       set q0 := q / ℓ ^ (rn - rm)
       have hq_eq : ℓ ^ (rn - rm) * q0 = q := Nat.mul_div_cancel' hq_dvd
       set cm := m.1 / ℓ ^ rm
       set cn := n.1 / ℓ ^ rn
       have hcm_mul : ℓ ^ rm * cm = m.1 := Nat.mul_div_cancel' pow_padicValNat_dvd
       have hcn_mul : ℓ ^ rn * cn = n.1 := Nat.mul_div_cancel' pow_padicValNat_dvd
       have hcn_eq : q0 * cm = cn := by
         have h1 : ℓ ^ rn * (q0 * cm) = ℓ ^ rn * cn := by
           calc ℓ ^ rn * (q0 * cm) = (ℓ ^ (rn - rm) * q0) * (ℓ ^ rm * cm) := by
                 rw [show ℓ ^ rn = ℓ ^ (rn - rm) * ℓ ^ rm by
                   rw [← pow_add, Nat.sub_add_cancel hrm_le]]
                 ring
             _ = q * m.1 := by rw [hq_eq, hcm_mul]
             _ = n.1 := hqm
             _ = ℓ ^ rn * cn := hcn_mul.symm
         exact Nat.eq_of_mul_eq_mul_left (pow_pos hℓ.pos rn) h1
       have hcop_cm : Nat.Coprime cm (ℓ ^ rm) := by
         refine ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr fun hd => ?_).symm.pow_right rm
         have hd' : ℓ ^ (rm + 1) ∣ m.1 := by
           rw [← hcm_mul, pow_succ]; exact mul_dvd_mul_left _ hd
         have := (padicValNat_dvd_iff_le (Nat.ne_of_gt m.2.1)).mp hd'
         omega
       have hcop_cn : Nat.Coprime cn (ℓ ^ rn) := by
         refine ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr fun hd => ?_).symm.pow_right rn
         have hd' : ℓ ^ (rn + 1) ∣ n.1 := by
           rw [← hcn_mul, pow_succ]; exact mul_dvd_mul_left _ hd
         have := (padicValNat_dvd_iff_le (Nat.ne_of_gt n.2.1)).mp hd'
         omega
       have : NeZero (ℓ ^ rm) := ⟨Nat.ne_of_gt (pow_pos hℓ.pos rm)⟩
       have : NeZero (ℓ ^ rn) := ⟨Nat.ne_of_gt (pow_pos hℓ.pos rn)⟩
       have hstep1 : q • (((cn : ZMod (ℓ ^ rn))⁻¹).val • (u ℓ hℓ hℓ3 rn).1) =
           (q0 * ((cn : ZMod (ℓ ^ rn))⁻¹).val) • (u ℓ hℓ hℓ3 rm).1 := by
         rw [← hq_eq, mul_comm (ℓ ^ (rn - rm)) q0, mul_nsmul', smul_comm (ℓ ^ (rn - rm))]
         have hp' : (ℓ ^ (rn - rm)) • (u ℓ hℓ hℓ3 rn).1 = (u ℓ hℓ hℓ3 rm).1 := by
           have := hpow ℓ hℓ hℓ3 rm (rn - rm)
           rwa [Nat.add_sub_cancel' hrm_le] at this
         rw [hp', ← mul_nsmul']
       rw [hstep1]
       refine nsmul_eq_of_zmod_eq (u ℓ hℓ hℓ3 rm).2 ?_
       rw [ZMod.natCast_zmod_val, Nat.cast_mul]
       have hcn_inv_n : (cn : ZMod (ℓ ^ rn)) * (cn : ZMod (ℓ ^ rn))⁻¹ = 1 :=
         ZMod.mul_inv_of_unit _ (ZMod.isUnit_iff_coprime cn (ℓ ^ rn) |>.mpr hcop_cn)
       have hcast_inv : (cn : ZMod (ℓ ^ rm)) *
           (((cn : ZMod (ℓ ^ rn))⁻¹).val : ZMod (ℓ ^ rm)) = 1 := by
         let hφ := ZMod.castHom (pow_dvd_pow ℓ hrm_le) (ZMod (ℓ ^ rm))
         have h1 := congrArg hφ hcn_inv_n
         rw [map_mul, map_one, map_natCast] at h1
         have h2 : hφ (cn : ZMod (ℓ ^ rn))⁻¹ =
             (((cn : ZMod (ℓ ^ rn))⁻¹).val : ZMod (ℓ ^ rm)) := by
           rw [← map_natCast hφ, ZMod.natCast_zmod_val]
         rwa [h2] at h1
       have hcm_inv : (cm : ZMod (ℓ ^ rm)) * (cm : ZMod (ℓ ^ rm))⁻¹ = 1 :=
         ZMod.mul_inv_of_unit _ (ZMod.isUnit_iff_coprime cm (ℓ ^ rm) |>.mpr hcop_cm)
       have hcn_m : (cn : ZMod (ℓ ^ rm)) = (q0 : ZMod (ℓ ^ rm)) * (cm : ZMod (ℓ ^ rm)) := by
         rw [← Nat.cast_mul, hcn_eq]
       rw [hcn_m] at hcast_inv
       calc (q0 : ZMod (ℓ ^ rm)) * (((cn : ZMod (ℓ ^ rn))⁻¹).val : ZMod (ℓ ^ rm))
           = ((q0 : ZMod (ℓ ^ rm)) * (((cn : ZMod (ℓ ^ rn))⁻¹).val : ZMod (ℓ ^ rm))) *
             ((cm : ZMod (ℓ ^ rm)) * (cm : ZMod (ℓ ^ rm))⁻¹) := by rw [hcm_inv, mul_one]
         _ = ((q0 : ZMod (ℓ ^ rm)) * (cm : ZMod (ℓ ^ rm)) *
             (((cn : ZMod (ℓ ^ rn))⁻¹).val : ZMod (ℓ ^ rm))) * (cm : ZMod (ℓ ^ rm))⁻¹ := by ring
         _ = (cm : ZMod (ℓ ^ rm))⁻¹ := by rw [hcast_inv, one_mul]
     · intro ℓ hℓn hℓm
       simp only [gluePrimeTerm, dif_pos hℓn]
       have hℓ : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓn
       have hℓ3 : ℓ ≠ 3 := ne_three_of_mem_primeFactors hℓn
       have : Fact ℓ.Prime := ⟨hℓ⟩
       have hndvd_m : ¬ ℓ ∣ m.1 := fun hd =>
         hℓm (Nat.mem_primeFactors.mpr ⟨hℓ, hd, Nat.ne_of_gt m.2.1⟩)
       have hq_dvd : ℓ ^ padicValNat ℓ n.1 ∣ n.1 / m.1 := by
         have hcop : Nat.Coprime (ℓ ^ padicValNat ℓ n.1) m.1 :=
           ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hndvd_m).pow_left _
         have hmul : (n.1 / m.1) * m.1 = n.1 := Nat.div_mul_cancel hmn
         have hd : ℓ ^ padicValNat ℓ n.1 ∣ (n.1 / m.1) * m.1 := hmul.symm ▸ pow_padicValNat_dvd
         exact hcop.dvd_of_dvd_mul_right hd
       rw [smul_comm]
       have h0 : (n.1 / m.1) • (u ℓ hℓ hℓ3 (padicValNat ℓ n.1)).1 = 0 :=
         nsmul_eq_zero_of_dvd hq_dvd (u ℓ hℓ hℓ3 (padicValNat ℓ n.1)).2
       rw [h0, smul_zero]⟩

omit hcard in
lemma gluePrimeSeq_prime_pow
    (u : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 3 → (r : ℕ) → nTorsion M (ℓ ^ r))
    (hcompat : ∀ ℓ hℓ hℓ3 r, ℓ • (u ℓ hℓ hℓ3 (r + 1)).1 = (u ℓ hℓ hℓ3 r).1)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ) (hr : 1 ≤ r) :
    (gluePrimeSeq u hcompat).1 (mkIPrimePow ℓ hℓ hℓ3 r) = (u ℓ hℓ hℓ3 r).1 := by
  let m := mkIPrimePow ℓ hℓ hℓ3 r
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hpf : m.1.primeFactors = {ℓ} := Nat.primeFactors_prime_pow (by omega) hℓ
  change (∑ p ∈ m.1.primeFactors, gluePrimeTerm u m p) = _
  rw [hpf, Finset.sum_singleton]
  have hmem : ℓ ∈ m.1.primeFactors := by rw [hpf]; simp
  simp only [gluePrimeTerm, dif_pos hmem]
  have hpad : padicValNat ℓ m.1 = r := padicValNat.prime_pow r
  have hdiv : m.1 / ℓ ^ r = 1 := Nat.div_self (pow_pos hℓ.pos _)
  have : NeZero (ℓ ^ r) := ⟨Nat.ne_of_gt (pow_pos hℓ.pos _)⟩
  generalize padicValNat ℓ m.1 = r' at hpad ⊢
  subst r'
  simp only [hdiv, Nat.cast_one, ZMod.inv_one]
  have h1 : (1 : ZMod (ℓ ^ r)).val • (u ℓ hℓ hℓ3 r).1 = (1 : ℕ) • (u ℓ hℓ hℓ3 r).1 := by
    refine nsmul_eq_of_zmod_eq (u ℓ hℓ hℓ3 r).2 ?_
    rw [ZMod.natCast_zmod_val, Nat.cast_one]
  rw [h1, one_nsmul]

omit hcard in
noncomputable def glueZHatTerm
    (α : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 3 → (r : ℕ) → ZMod (ℓ ^ r))
    (m : IPrimeTo 3) (ℓ : ℕ) : ZMod m.1 :=
  if h : ℓ ∈ m.1.primeFactors then
    let hℓ : ℓ.Prime := Nat.prime_of_mem_primeFactors h
    let hℓ3 : ℓ ≠ 3 := ne_three_of_mem_primeFactors h
    let r := padicValNat ℓ m.1
    let c := m.1 / ℓ ^ r
    ((c * ((c : ZMod (ℓ ^ r))⁻¹).val * (α ℓ hℓ hℓ3 r).val : ℕ) : ZMod m.1)
  else 0

omit hcard in
/-- CRT reconstruction of `a : ZHatPrimeTo 3` from compatible prime-power residues. -/
noncomputable def glueZHat
    (α : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 3 → (r : ℕ) → ZMod (ℓ ^ r))
    (hcompat : ∀ ℓ hℓ hℓ3 r,
      ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ r)) (ZMod (ℓ ^ r)) (α ℓ hℓ hℓ3 (r + 1)) =
        α ℓ hℓ hℓ3 r) :
    ZHatPrimeTo 3 :=
  ⟨fun m => ∑ ℓ ∈ m.1.primeFactors, glueZHatTerm α m ℓ,
   by
     have hcast_le : ∀ ℓ hℓ hℓ3 r s (hrs : r ≤ s),
         ZMod.castHom (pow_dvd_pow ℓ hrs) (ZMod (ℓ ^ r)) (α ℓ hℓ hℓ3 s) = α ℓ hℓ hℓ3 r := by
       intro ℓ hℓ hℓ3 r s hrs
       induction s, hrs using Nat.le_induction with
       | base => simp [ZMod.castHom_self]
       | succ s hrs ih =>
         rw [← ih, ← hcompat ℓ hℓ hℓ3 s]
         have hcomp := ZMod.castHom_comp (pow_dvd_pow ℓ hrs) (pow_dvd_pow ℓ (Nat.le_succ s))
         exact (congrFun (congrArg DFunLike.coe hcomp) (α ℓ hℓ hℓ3 (s + 1))).symm
     let a (m : IPrimeTo 3) : ZMod m.1 := ∑ ℓ ∈ m.1.primeFactors, glueZHatTerm α m ℓ
     have ha_mod : ∀ (m : IPrimeTo 3) (ℓ : ℕ) (hℓm : ℓ ∈ m.1.primeFactors),
         let hℓ : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓm
         let hℓ3 : ℓ ≠ 3 := ne_three_of_mem_primeFactors hℓm
         let : Fact ℓ.Prime := ⟨hℓ⟩
         ZMod.castHom (pow_padicValNat_dvd (p := ℓ) (n := m.1))
           (ZMod (ℓ ^ padicValNat ℓ m.1)) (a m) = α ℓ hℓ hℓ3 (padicValNat ℓ m.1) := by
       intro m ℓ hℓm
       dsimp only
       set hℓ : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓm
       set hℓ3 : ℓ ≠ 3 := ne_three_of_mem_primeFactors hℓm
       have : Fact ℓ.Prime := ⟨hℓ⟩
       set r := padicValNat ℓ m.1
       let φ := ZMod.castHom (pow_padicValNat_dvd (p := ℓ) (n := m.1)) (ZMod (ℓ ^ r))
       change φ (∑ p ∈ m.1.primeFactors, glueZHatTerm α m p) = α ℓ hℓ hℓ3 r
       rw [map_sum, Finset.sum_eq_single ℓ]
       · simp only [glueZHatTerm, dif_pos hℓm, map_natCast]
         have : NeZero (ℓ ^ r) := ⟨Nat.ne_of_gt (pow_pos hℓ.pos r)⟩
         set c := m.1 / ℓ ^ r
         have hcop : Nat.Coprime c (ℓ ^ r) := by
           refine ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr fun hd => ?_).symm.pow_right r
           have hd' : ℓ ^ (r + 1) ∣ m.1 := by
             rw [← Nat.mul_div_cancel' (pow_padicValNat_dvd (p := ℓ) (n := m.1)), pow_succ]
             exact mul_dvd_mul_left _ hd
           have := (padicValNat_dvd_iff_le (Nat.ne_of_gt m.2.1)).mp hd'
           omega
         rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
         rw [ZMod.mul_inv_of_unit _ (ZMod.isUnit_iff_coprime c (ℓ ^ r) |>.mpr hcop), one_mul]
       · intro p hp hne
         simp only [glueZHatTerm, dif_pos hp, map_natCast]
         have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
         have : Fact p.Prime := ⟨hp_prime⟩
         have hcop : Nat.Coprime (ℓ ^ r) (p ^ padicValNat p m.1) :=
           ((Nat.coprime_primes hℓ hp_prime).mpr (Ne.symm hne)).pow _ _
         have hdvd_c : ℓ ^ r ∣ m.1 / p ^ padicValNat p m.1 := by
           have hmul : p ^ padicValNat p m.1 * (m.1 / p ^ padicValNat p m.1) = m.1 :=
             Nat.mul_div_cancel' pow_padicValNat_dvd
           have hd : ℓ ^ r ∣ p ^ padicValNat p m.1 * (m.1 / p ^ padicValNat p m.1) :=
             hmul.symm ▸ pow_padicValNat_dvd
           exact hcop.dvd_of_dvd_mul_left hd
         rw [ZMod.natCast_eq_zero_iff]
         exact dvd_trans hdvd_c (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
       · intro hnot; exact absurd hℓm hnot
     have hzmod_eq_of_prime_pow : ∀ (m : IPrimeTo 3) (x y : ZMod m.1),
         (∀ ℓ (hℓm : ℓ ∈ m.1.primeFactors),
           let : Fact ℓ.Prime := ⟨Nat.prime_of_mem_primeFactors hℓm⟩
           ZMod.castHom (pow_padicValNat_dvd (p := ℓ) (n := m.1))
             (ZMod (ℓ ^ padicValNat ℓ m.1)) x =
           ZMod.castHom (pow_padicValNat_dvd (p := ℓ) (n := m.1))
             (ZMod (ℓ ^ padicValNat ℓ m.1)) y) →
         x = y := by
       intro m x y h
       have : NeZero m.1 := ⟨Nat.ne_of_gt m.2.1⟩
       rw [← sub_eq_zero]
       set d := x - y
       have hd_dvd : ∀ ℓ ∈ m.1.primeFactors, ℓ ^ padicValNat ℓ m.1 ∣ d.val := by
         intro ℓ hℓm
         have : Fact ℓ.Prime := ⟨Nat.prime_of_mem_primeFactors hℓm⟩
         have h0 : ZMod.castHom (pow_padicValNat_dvd (p := ℓ) (n := m.1))
             (ZMod (ℓ ^ padicValNat ℓ m.1)) d = 0 := by
           simp only [d, map_sub, sub_eq_zero]; exact h ℓ hℓm
         rw [← ZMod.natCast_zmod_val d, map_natCast, ZMod.natCast_eq_zero_iff] at h0
         exact h0
       have hprod_dvd : (∏ ℓ ∈ m.1.primeFactors, ℓ ^ padicValNat ℓ m.1) ∣ d.val :=
         nat_prod_dvd_of_coprime m.1.primeFactors (fun ℓ => ℓ ^ padicValNat ℓ m.1) d.val
           (fun p hp q hq hpq =>
             ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
               (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _)
           hd_dvd
       rw [prod_primeFactors_padicValNat (Nat.ne_of_gt m.2.1)] at hprod_dvd
       rw [← ZMod.natCast_zmod_val d, ZMod.natCast_eq_zero_iff]
       exact hprod_dvd
     intro m n hmn
     refine hzmod_eq_of_prime_pow m _ _ fun ℓ hℓm => ?_
     dsimp only
     have hℓn : ℓ ∈ n.1.primeFactors := Nat.primeFactors_mono hmn (Nat.ne_of_gt n.2.1) hℓm
     have hℓ : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓm
     have hℓ3 : ℓ ≠ 3 := ne_three_of_mem_primeFactors hℓm
     have : Fact ℓ.Prime := ⟨hℓ⟩
     have hrm_le : padicValNat ℓ m.1 ≤ padicValNat ℓ n.1 :=
       (padicValNat_dvd_iff_le (Nat.ne_of_gt n.2.1)).mp (dvd_trans pow_padicValNat_dvd hmn)
     have h1 := ha_mod m ℓ hℓm
     have h2 := ha_mod n ℓ hℓn
     dsimp only at h1 h2
     have hcomp1 : ZMod.castHom (pow_padicValNat_dvd (p := ℓ) (n := m.1))
         (ZMod (ℓ ^ padicValNat ℓ m.1)) (ZMod.castHom hmn (ZMod m.1) (a n)) =
         ZMod.castHom (dvd_trans pow_padicValNat_dvd hmn) (ZMod (ℓ ^ padicValNat ℓ m.1)) (a n) := by
       have hcomp := ZMod.castHom_comp (pow_padicValNat_dvd (p := ℓ) (n := m.1)) hmn
       exact congrFun (congrArg DFunLike.coe hcomp) (a n)
     have hpow_le : ℓ ^ padicValNat ℓ m.1 ∣ ℓ ^ padicValNat ℓ n.1 := pow_dvd_pow ℓ hrm_le
     have hcomp2 : ZMod.castHom (dvd_trans pow_padicValNat_dvd hmn)
         (ZMod (ℓ ^ padicValNat ℓ m.1)) (a n) =
         ZMod.castHom hpow_le (ZMod (ℓ ^ padicValNat ℓ m.1))
           (ZMod.castHom (pow_padicValNat_dvd (p := ℓ) (n := n.1))
             (ZMod (ℓ ^ padicValNat ℓ n.1)) (a n)) := by
       have hcomp := ZMod.castHom_comp hpow_le (pow_padicValNat_dvd (p := ℓ) (n := n.1))
       exact (congrFun (congrArg DFunLike.coe hcomp) (a n)).symm
     change ZMod.castHom _ _ (ZMod.castHom hmn (ZMod m.1) (a n)) = ZMod.castHom _ _ (a m)
     rw [hcomp1, hcomp2, h1, h2]
     exact hcast_le ℓ hℓ hℓ3 (padicValNat ℓ m.1) (padicValNat ℓ n.1) hrm_le⟩

omit hcard in
lemma glueZHat_prime_pow
    (α : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 3 → (r : ℕ) → ZMod (ℓ ^ r))
    (hcompat : ∀ ℓ hℓ hℓ3 r,
      ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ r)) (ZMod (ℓ ^ r)) (α ℓ hℓ hℓ3 (r + 1)) =
        α ℓ hℓ hℓ3 r)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ) (hr : 1 ≤ r) :
    (glueZHat α hcompat).1 (mkIPrimePow ℓ hℓ hℓ3 r) = α ℓ hℓ hℓ3 r := by
  let m := mkIPrimePow ℓ hℓ hℓ3 r
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hpf : m.1.primeFactors = {ℓ} := Nat.primeFactors_prime_pow (by omega) hℓ
  change (∑ p ∈ m.1.primeFactors, glueZHatTerm α m p) = _
  rw [hpf, Finset.sum_singleton]
  have hmem : ℓ ∈ m.1.primeFactors := by rw [hpf]; simp
  simp only [glueZHatTerm, dif_pos hmem]
  have hpad : padicValNat ℓ m.1 = r := padicValNat.prime_pow r
  have hdiv : m.1 / ℓ ^ r = 1 := Nat.div_self (pow_pos hℓ.pos _)
  have : NeZero (ℓ ^ r) := ⟨Nat.ne_of_gt (pow_pos hℓ.pos _)⟩
  generalize padicValNat ℓ m.1 = r' at hpad ⊢
  subst r'
  change (((m.1 / ℓ ^ r) * (((m.1 / ℓ ^ r : ℕ) : ZMod (ℓ ^ r))⁻¹).val * (α ℓ hℓ hℓ3 r).val : ℕ) :
      ZMod (ℓ ^ r)) = α ℓ hℓ hℓ3 r
  simp only [hdiv, Nat.cast_one, ZMod.inv_one, one_mul, Nat.cast_mul, ZMod.natCast_zmod_val]

omit hcard in
lemma tateMod_eq_of_prime_pow (s t : TateMod 3 M)
    (h : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ), 1 ≤ r →
      s.1 (mkIPrimePow ℓ hℓ hℓ3 r) = t.1 (mkIPrimePow ℓ hℓ hℓ3 r)) :
    s = t := by
  apply Subtype.ext
  funext m
  suffices h0 : (s - t).1 m = 0 from sub_eq_zero.mp h0
  set d := (s - t).1 m
  have hd_m : m.1 • d = 0 := (s - t).2.1 m
  have hd_cofactor : ∀ ℓ ∈ m.1.primeFactors, (m.1 / ℓ ^ padicValNat ℓ m.1) • d = 0 := by
    intro ℓ hℓm
    have hℓ : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓm
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have hℓ3 : ℓ ≠ 3 := ne_three_of_mem_primeFactors hℓm
    have hr : 1 ≤ padicValNat ℓ m.1 :=
      one_le_padicValNat_of_dvd (Nat.ne_of_gt m.2.1) (Nat.dvd_of_mem_primeFactors hℓm)
    let mr := mkIPrimePow ℓ hℓ hℓ3 (padicValNat ℓ m.1)
    have hdvd : mr.1 ∣ m.1 := pow_padicValNat_dvd
    have hcompat := (s - t).2.2 mr m hdvd
    change (m.1 / ℓ ^ padicValNat ℓ m.1) • d = s.1 mr - t.1 mr at hcompat
    rw [hcompat, h ℓ hℓ hℓ3 (padicValNat ℓ m.1) hr, sub_self]
  have hord_dvd_m : addOrderOf d ∣ m.1 := addOrderOf_dvd_of_nsmul_eq_zero hd_m
  have hord_pos : 0 < addOrderOf d := Nat.pos_of_dvd_of_pos hord_dvd_m m.2.1
  by_contra hd_ne
  have hord_gt1 : 1 < addOrderOf d := by
    have hne1 : addOrderOf d ≠ 1 := fun h1 => by
      have : (1 : ℕ) • d = 0 := h1 ▸ addOrderOf_nsmul_eq_zero d
      exact hd_ne (by simpa using this)
    omega
  let ℓ := (addOrderOf d).minFac
  have hℓ : ℓ.Prime := Nat.minFac_prime (by omega)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓ_ord : ℓ ∣ addOrderOf d := Nat.minFac_dvd _
  have hℓ_m : ℓ ∣ m.1 := dvd_trans hℓ_ord hord_dvd_m
  have hℓ_mem : ℓ ∈ m.1.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hℓ, hℓ_m, Nat.ne_of_gt m.2.1⟩
  have hord_dvd_c : addOrderOf d ∣ m.1 / ℓ ^ padicValNat ℓ m.1 :=
    addOrderOf_dvd_of_nsmul_eq_zero (hd_cofactor ℓ hℓ_mem)
  have hℓ_c : ℓ ∣ m.1 / ℓ ^ padicValNat ℓ m.1 := dvd_trans hℓ_ord hord_dvd_c
  set r := padicValNat ℓ m.1
  have hpow : ℓ ^ (r + 1) ∣ m.1 := by
    have hmul : ℓ ^ r * (m.1 / ℓ ^ r) = m.1 := Nat.mul_div_cancel' pow_padicValNat_dvd
    rw [← hmul, pow_succ]
    exact mul_dvd_mul_left (ℓ ^ r) hℓ_c
  have := (padicValNat_dvd_iff_le (Nat.ne_of_gt m.2.1)).mp hpow
  omega

/-- Complete `ZHatPrimeTo 3`-basis `(e₁, e₂)` of `TateMod 3 M` with `(c • e₁)_m ≠ P₀`. -/
lemma exists_tateMod_basis (P₀ Q₁ : M) (hP₀ : P₀ ≠ 0) (hQ₁ : Q₁ ≠ 0) (hPQ : P₀ ≠ Q₁)
    (h2P₀ : 2 • P₀ = 0) (h2Q₁ : 2 • Q₁ = 0) :
    ∃ (e₁ e₂ : TateMod 3 M)
      (iso : (ZHatPrimeTo 3 × ZHatPrimeTo 3) ≃ₗ[ZHatPrimeTo 3] TateMod 3 M),
      (∀ a b, iso (a, b) = a • e₁ + b • e₂) ∧
      (∀ (c : ZHatPrimeTo 3) (m : IPrimeTo 3), (c • e₁).1 m ≠ P₀) := by
  let u := fun ℓ hℓ hℓ3 r =>
    liftSeq hcard ℓ hℓ hℓ3 (basePair hcard P₀ Q₁ h2P₀ h2Q₁ ℓ hℓ hℓ3).1 r
  let v := fun ℓ hℓ hℓ3 r =>
    liftSeq hcard ℓ hℓ hℓ3 (basePair hcard P₀ Q₁ h2P₀ h2Q₁ ℓ hℓ hℓ3).2 r
  have hu_c : ∀ ℓ hℓ hℓ3 r, ℓ • (u ℓ hℓ hℓ3 (r + 1)).1 = (u ℓ hℓ hℓ3 r).1 :=
    fun ℓ hℓ hℓ3 r => liftSeq_succ hcard ℓ hℓ hℓ3 _ r
  have hv_c : ∀ ℓ hℓ hℓ3 r, ℓ • (v ℓ hℓ hℓ3 (r + 1)).1 = (v ℓ hℓ hℓ3 r).1 :=
    fun ℓ hℓ hℓ3 r => liftSeq_succ hcard ℓ hℓ hℓ3 _ r
  let e₁ : TateMod 3 M := gluePrimeSeq u hu_c
  let e₂ : TateMod 3 M := gluePrimeSeq v hv_c
  let f : (ZHatPrimeTo 3 × ZHatPrimeTo 3) →ₗ[ZHatPrimeTo 3] TateMod 3 M :=
    { toFun := fun ab => ab.1 • e₁ + ab.2 • e₂
      map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun r x => by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_eq_mul,
          mul_smul] }
  have hbij_at : ∀ ℓ hℓ hℓ3 r,
      Function.Bijective (fun ab : ZMod (ℓ ^ r) × ZMod (ℓ ^ r) =>
        (⟨ab.1.val • (u ℓ hℓ hℓ3 r).1 + ab.2.val • (v ℓ hℓ hℓ3 r).1, by
          change (ℓ ^ r) • _ = 0
          rw [smul_add, smul_comm, (u ℓ hℓ hℓ3 r).2, smul_zero,
            smul_comm, (v ℓ hℓ hℓ3 r).2, smul_zero, add_zero]⟩ : nTorsion M (ℓ ^ r))) :=
    fun ℓ hℓ hℓ3 r =>
      liftSeq_basis hcard ℓ hℓ hℓ3 _ _ (basePair_li hcard P₀ Q₁ hP₀ hQ₁ hPQ h2P₀ h2Q₁ ℓ hℓ hℓ3) r
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have hpp : ∀ ℓ (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) r, 1 ≤ r →
        a.1 (mkIPrimePow ℓ hℓ hℓ3 r) = 0 ∧ b.1 (mkIPrimePow ℓ hℓ hℓ3 r) = 0 := by
      intro ℓ hℓ hℓ3 r hr
      let m := mkIPrimePow ℓ hℓ hℓ3 r
      have h0 : (a • e₁ + b • e₂).1 m = 0 := congrArg (fun t : TateMod 3 M => t.1 m) hab
      change (a.1 m).val • e₁.1 m + (b.1 m).val • e₂.1 m = 0 at h0
      rw [gluePrimeSeq_prime_pow u hu_c ℓ hℓ hℓ3 r hr,
        gluePrimeSeq_prime_pow v hv_c ℓ hℓ hℓ3 r hr] at h0
      have hinj := (hbij_at ℓ hℓ hℓ3 r).1
      have heq0 : (a.1 m, b.1 m) = (0, 0) := hinj (Subtype.ext (by
        change (a.1 m).val • (u ℓ hℓ hℓ3 r).1 + (b.1 m).val • (v ℓ hℓ hℓ3 r).1 =
          (0 : ZMod (ℓ ^ r)).val • (u ℓ hℓ hℓ3 r).1 +
          (0 : ZMod (ℓ ^ r)).val • (v ℓ hℓ hℓ3 r).1
        have : NeZero (ℓ ^ r) := ⟨Nat.ne_of_gt (pow_pos hℓ.pos _)⟩
        simp [h0]))
      exact Prod.mk.inj heq0
    have hall : ∀ (c : ZHatPrimeTo 3),
        (∀ ℓ (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) r, 1 ≤ r → c.1 (mkIPrimePow ℓ hℓ hℓ3 r) = 0) →
        c = 0 := by
      intro c hc
      apply Subtype.ext
      funext m
      have : NeZero m.1 := ⟨Nat.ne_of_gt m.2.1⟩
      have hdvd : ∀ ℓ ∈ m.1.primeFactors, ℓ ^ padicValNat ℓ m.1 ∣ (c.1 m).val := by
        intro ℓ hℓm
        have hℓ : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓm
        have : Fact ℓ.Prime := ⟨hℓ⟩
        have hℓ3 : ℓ ≠ 3 := ne_three_of_mem_primeFactors hℓm
        have hr : 1 ≤ padicValNat ℓ m.1 :=
          one_le_padicValNat_of_dvd (Nat.ne_of_gt m.2.1) (Nat.dvd_of_mem_primeFactors hℓm)
        let mr := mkIPrimePow ℓ hℓ hℓ3 (padicValNat ℓ m.1)
        have hcm := c.2 mr m pow_padicValNat_dvd
        rw [hc ℓ hℓ hℓ3 (padicValNat ℓ m.1) hr] at hcm
        rw [← ZMod.natCast_zmod_val (c.1 m), map_natCast, ZMod.natCast_eq_zero_iff] at hcm
        exact hcm
      have hprod_dvd : (∏ ℓ ∈ m.1.primeFactors, ℓ ^ padicValNat ℓ m.1) ∣ (c.1 m).val :=
        nat_prod_dvd_of_coprime m.1.primeFactors (fun ℓ => ℓ ^ padicValNat ℓ m.1) (c.1 m).val
          (fun p hp q hq hpq =>
            ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
              (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _)
          hdvd
      rw [prod_primeFactors_padicValNat (Nat.ne_of_gt m.2.1)] at hprod_dvd
      change c.1 m = 0
      rw [← ZMod.natCast_zmod_val (c.1 m), ZMod.natCast_eq_zero_iff]
      exact hprod_dvd
    exact Prod.ext (hall a fun ℓ hℓ hℓ3 r hr => (hpp ℓ hℓ hℓ3 r hr).1)
      (hall b fun ℓ hℓ hℓ3 r hr => (hpp ℓ hℓ hℓ3 r hr).2)
  have hf_surj : Function.Surjective f := by
    intro t
    let pick := fun ℓ hℓ hℓ3 r =>
      Classical.choose
        ((hbij_at ℓ hℓ hℓ3 r).2 ⟨t.1 (mkIPrimePow ℓ hℓ hℓ3 r), t.2.1 (mkIPrimePow ℓ hℓ hℓ3 r)⟩)
    have hpick : ∀ ℓ hℓ hℓ3 r,
        (pick ℓ hℓ hℓ3 r).1.val • (u ℓ hℓ hℓ3 r).1 +
        (pick ℓ hℓ hℓ3 r).2.val • (v ℓ hℓ hℓ3 r).1 = t.1 (mkIPrimePow ℓ hℓ hℓ3 r) :=
      fun ℓ hℓ hℓ3 r => congrArg Subtype.val
        (Classical.choose_spec
          ((hbij_at ℓ hℓ hℓ3 r).2 ⟨t.1 (mkIPrimePow ℓ hℓ hℓ3 r), t.2.1 (mkIPrimePow ℓ hℓ hℓ3 r)⟩))
    have hpick_compat : ∀ ℓ hℓ hℓ3 r,
        ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ r)) (ZMod (ℓ ^ r))
          (pick ℓ hℓ hℓ3 (r + 1)).1 = (pick ℓ hℓ hℓ3 r).1 ∧
        ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ r)) (ZMod (ℓ ^ r))
          (pick ℓ hℓ hℓ3 (r + 1)).2 = (pick ℓ hℓ hℓ3 r).2 := by
      intro ℓ hℓ hℓ3 r
      have : NeZero (ℓ ^ r) := ⟨Nat.ne_of_gt (pow_pos hℓ.pos _)⟩
      have : NeZero (ℓ ^ (r + 1)) := ⟨Nat.ne_of_gt (pow_pos hℓ.pos _)⟩
      have hdvd : (mkIPrimePow ℓ hℓ hℓ3 r).1 ∣ (mkIPrimePow ℓ hℓ hℓ3 (r + 1)).1 :=
        pow_dvd_pow ℓ (Nat.le_succ r)
      have ht_c := t.2.2 (mkIPrimePow ℓ hℓ hℓ3 r) (mkIPrimePow ℓ hℓ hℓ3 (r + 1)) hdvd
      have hdiv : (mkIPrimePow ℓ hℓ hℓ3 (r + 1)).1 / (mkIPrimePow ℓ hℓ hℓ3 r).1 = ℓ := by
        change ℓ ^ (r + 1) / ℓ ^ r = ℓ
        rw [pow_succ, Nat.mul_div_cancel_left ℓ (pow_pos hℓ.pos _)]
      rw [hdiv, ← hpick ℓ hℓ hℓ3 (r + 1), smul_add, smul_comm ℓ, smul_comm ℓ, hu_c, hv_c] at ht_c
      let φ := ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ r)) (ZMod (ℓ ^ r))
      have hcast_eq : ∀ (x : ZMod (ℓ ^ (r + 1))) (w : nTorsion M (ℓ ^ r)),
          (φ x).val • w.1 = x.val • w.1 := fun x w => by
        refine nsmul_eq_of_zmod_eq w.2 ?_
        rw [ZMod.natCast_zmod_val, ← map_natCast φ, ZMod.natCast_zmod_val]
      have hsum : (φ (pick ℓ hℓ hℓ3 (r + 1)).1).val • (u ℓ hℓ hℓ3 r).1 +
          (φ (pick ℓ hℓ hℓ3 (r + 1)).2).val • (v ℓ hℓ hℓ3 r).1 =
          (pick ℓ hℓ hℓ3 r).1.val • (u ℓ hℓ hℓ3 r).1 +
          (pick ℓ hℓ hℓ3 r).2.val • (v ℓ hℓ hℓ3 r).1 := by
        rw [hcast_eq, hcast_eq, ht_c, hpick ℓ hℓ hℓ3 r]
      exact Prod.mk.inj ((hbij_at ℓ hℓ hℓ3 r).1 (Subtype.ext hsum))
    let a : ZHatPrimeTo 3 := glueZHat (fun ℓ hℓ hℓ3 r => (pick ℓ hℓ hℓ3 r).1)
      (fun ℓ hℓ hℓ3 r => (hpick_compat ℓ hℓ hℓ3 r).1)
    let b : ZHatPrimeTo 3 := glueZHat (fun ℓ hℓ hℓ3 r => (pick ℓ hℓ hℓ3 r).2)
      (fun ℓ hℓ hℓ3 r => (hpick_compat ℓ hℓ hℓ3 r).2)
    refine ⟨(a, b), tateMod_eq_of_prime_pow _ _ fun ℓ hℓ hℓ3 r hr => ?_⟩
    change (a.1 (mkIPrimePow ℓ hℓ hℓ3 r)).val • e₁.1 (mkIPrimePow ℓ hℓ hℓ3 r) +
      (b.1 (mkIPrimePow ℓ hℓ hℓ3 r)).val • e₂.1 (mkIPrimePow ℓ hℓ hℓ3 r) =
      t.1 (mkIPrimePow ℓ hℓ hℓ3 r)
    rw [glueZHat_prime_pow _ _ ℓ hℓ hℓ3 r hr, glueZHat_prime_pow _ _ ℓ hℓ hℓ3 r hr,
      gluePrimeSeq_prime_pow u hu_c ℓ hℓ hℓ3 r hr, gluePrimeSeq_prime_pow v hv_c ℓ hℓ hℓ3 r hr]
    exact hpick ℓ hℓ hℓ3 r
  let iso : (ZHatPrimeTo 3 × ZHatPrimeTo 3) ≃ₗ[ZHatPrimeTo 3] TateMod 3 M :=
    LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨e₁, e₂, iso, fun _ _ => rfl, ?_⟩
  intro c m hcm
  by_cases h2m : 2 ∣ m.1
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    set r := padicValNat 2 m.1
    have hr : 1 ≤ r := one_le_padicValNat_of_dvd (Nat.ne_of_gt m.2.1) h2m
    set q := m.1 / 2 ^ r
    have hq_mul : 2 ^ r * q = m.1 := Nat.mul_div_cancel' pow_padicValNat_dvd
    have hq_odd : ¬ 2 ∣ q := fun hd => by
      have hd' : 2 ^ (r + 1) ∣ m.1 := by rw [← hq_mul, pow_succ]; exact mul_dvd_mul_left _ hd
      have := (padicValNat_dvd_iff_le (Nat.ne_of_gt m.2.1)).mp hd'
      omega
    let m2 := mkIPrimePow 2 Nat.prime_two (by decide) r
    have hcompat := (c • e₁).2.2 m2 m pow_padicValNat_dvd
    change q • (c • e₁).1 m = (c • e₁).1 m2 at hcompat
    rw [hcm] at hcompat
    have hqP : q • P₀ = P₀ := by
      rw [← nsmul_mod_eq h2P₀ q]
      have hqmod : q % 2 = 1 := by omega
      rw [hqmod, one_nsmul]
    rw [hqP] at hcompat
    have hcompat' : (c.1 m2).val • e₁.1 m2 = P₀ := hcompat.symm
    rw [gluePrimeSeq_prime_pow u hu_c 2 Nat.prime_two (by decide) r hr] at hcompat'
    set k := (c.1 m2).val
    have h2k : (2 * k) • (u 2 Nat.prime_two (by decide) r).1 = 0 := by
      rw [mul_nsmul', hcompat', h2P₀]
    have : NeZero (2 ^ r) := ⟨Nat.ne_of_gt (pow_pos (by norm_num) _)⟩
    have hinj2 := (hbij_at 2 Nat.prime_two (by decide) r).1
    have h2k_zmod : ((2 * k : ℕ) : ZMod (2 ^ r)) = 0 := by
      have heq0 : (((2 * k : ℕ) : ZMod (2 ^ r)), (0 : ZMod (2 ^ r))) = (0, 0) :=
        hinj2 (Subtype.ext (by
          change ((2 * k : ℕ) : ZMod (2 ^ r)).val • _ + (0 : ZMod (2 ^ r)).val • _ =
            (0 : ZMod (2 ^ r)).val • _ + (0 : ZMod (2 ^ r)).val • _
          rw [ZMod.val_zero, zero_nsmul, add_zero, zero_nsmul, add_zero, ZMod.val_natCast,
            nsmul_mod_eq (u 2 Nat.prime_two (by decide) r).2, h2k]))
      exact (Prod.mk.inj heq0).1
    rw [ZMod.natCast_eq_zero_iff] at h2k_zmod
    have h2pow : 2 * 2 ^ (r - 1) ∣ 2 * k := by
      rwa [← pow_succ', Nat.sub_add_cancel hr]
    have hk_dvd : 2 ^ (r - 1) ∣ k :=
      (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp h2pow
    obtain ⟨t, ht⟩ := hk_dvd
    have hpow2 : (2 ^ (r - 1)) • (u 2 Nat.prime_two (by decide) r).1 = Q₁ := by
      have h := liftSeq_pow hcard 2 Nat.prime_two (by decide)
        (basePair hcard P₀ Q₁ h2P₀ h2Q₁ 2 Nat.prime_two (by decide)).1 1 (r - 1)
      rw [show 1 + (r - 1) = r by omega, liftSeq_one] at h
      simpa [u, basePair] using h
    rw [ht, mul_comm, mul_nsmul', hpow2] at hcompat'
    rw [← nsmul_mod_eq h2Q₁ t] at hcompat'
    have htmod : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases htmod with ht0 | ht1
    · rw [ht0, zero_nsmul] at hcompat'; exact hP₀ hcompat'.symm
    · rw [ht1, one_nsmul] at hcompat'; exact hPQ hcompat'.symm
  · have hmP : m.1 • P₀ = 0 := hcm ▸ (c • e₁).2.1 m
    have hm_mod : m.1 % 2 = 1 := by omega
    have h1P : P₀ = 0 := by
      calc P₀ = (1 : ℕ) • P₀ := (one_nsmul P₀).symm
        _ = (m.1 % 2) • P₀ := by rw [hm_mod]
        _ = m.1 • P₀ := nsmul_mod_eq h2P₀ m.1
        _ = 0 := hmP
    exact hP₀ h1P

end AbstractTate


/-! ### Section 5: Counterexample on `A = E3 × E3` and final disproof -/

noncomputable def tateModProdEquiv (p : ℕ) (M : Type*) [AddCommGroup M] :
    TateMod p (M × M) ≃ₗ[ZHatPrimeTo p] TateMod p M × TateMod p M where
  toFun t :=
    (⟨fun m => (t.1 m).1,
      fun m => congrArg Prod.fst (t.2.1 m),
      fun m n h => congrArg Prod.fst (t.2.2 m n h)⟩,
     ⟨fun m => (t.1 m).2,
      fun m => congrArg Prod.snd (t.2.1 m),
      fun m n h => congrArg Prod.snd (t.2.2 m n h)⟩)
  invFun st :=
    ⟨fun m => (st.1.1 m, st.2.1 m),
     fun m => Prod.ext (st.1.2.1 m) (st.2.2.1 m),
     fun m n h => Prod.ext (st.1.2.2 m n h) (st.2.2.2 m n h)⟩
  left_inv t := Subtype.ext (funext fun m => Prod.eta (t.1 m))
  right_inv _st := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_add' _ _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_smul' _ _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

noncomputable def prod4Equiv (R : Type*) [CommRing R] :
    ((R × R) × (R × R)) ≃ₗ[R] (Fin 4 → R) where
  toFun x := ![x.1.1, x.1.2, x.2.1, x.2.2]
  invFun v := ((v 0, v 1), (v 2, v 3))
  left_inv x := by rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl
  map_add' x y := by
    funext i
    fin_cases i <;> rfl
  map_smul' r x := by
    funext i
    fin_cases i <;> rfl

lemma disproof_main :
    ¬ (∀ (p : ℕ) [Fact p.Prime]
        (E : WeierstrassCurve (AlgebraicClosure (ZMod p)))
        [E.IsElliptic],
        IsSupersingular E →
        Nonempty (TateMod p (E.toAffine.Point × E.toAffine.Point) ≃ₗ[ZHatPrimeTo p]
          (Fin 4 → ZHatPrimeTo p)) →
        ∀ (P₀ Q₀ : E.toAffine.Point)
          (G : Submodule (ZHatPrimeTo p) (TateMod p (E.toAffine.Point × E.toAffine.Point))),
          Nonempty (G ≃ₗ[ZHatPrimeTo p] (Fin 2 → ZHatPrimeTo p)) →
          (∃ H : Submodule (ZHatPrimeTo p) (TateMod p (E.toAffine.Point × E.toAffine.Point)),
            IsCompl G H) →
          (tatePoints G ∩ ProductAmpleDivisor E P₀ Q₀).Nonempty) := by
  intro hmain
  let P₀ : E3.toAffine.Point := .some 0 0 (by rw [E3_nonsingular_iff]; ring)
  let Q₁ : E3.toAffine.Point := .some 1 0 (by rw [E3_nonsingular_iff]; ring)
  have hP₀ : P₀ ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  have hQ₁ : Q₁ ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  have hPQ : P₀ ≠ Q₁ := fun h => zero_ne_one (WeierstrassCurve.Affine.Point.some.inj h).1
  have h2P₀ : (2 : ℕ) • P₀ = 0 := by
    rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_eq]
    rw [E3_negY, neg_zero]
  have h2Q₁ : (2 : ℕ) • Q₁ = 0 := by
    rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_eq]
    rw [E3_negY, neg_zero]
  have hcard_E3 : ∀ m : ℕ, 0 < m → Even m →
      Finite (nTorsion E3.toAffine.Point (3 ^ m - 1)) ∧
      Nat.card (nTorsion E3.toAffine.Point (3 ^ m - 1)) = (3 ^ m - 1) ^ 2 := fun m hm heven =>
    card_E3_torsion_three_pow_sub_one m hm heven
  obtain ⟨e₁, e₂, iso, hiso, havoid⟩ :=
    exists_tateMod_basis hcard_E3 P₀ Q₁ hP₀ hQ₁ hPQ h2P₀ h2Q₁
  let R := ZHatPrimeTo 3
  let Φ₄ : TateMod 3 (E3.toAffine.Point × E3.toAffine.Point) ≃ₗ[R] (Fin 4 → R) :=
    (tateModProdEquiv 3 E3.toAffine.Point).trans
      ((LinearEquiv.prodCongr iso.symm iso.symm).trans (prod4Equiv R))
  let embG : (Fin 2 → R) →ₗ[R] (Fin 4 → R) :=
    { toFun := fun w => ![w 0, 0, w 1, 0]
      map_add' := fun w₁ w₂ => by funext i; fin_cases i <;> simp
      map_smul' := fun r w => by funext i; fin_cases i <;> simp }
  let embH : (Fin 2 → R) →ₗ[R] (Fin 4 → R) :=
    { toFun := fun w => ![0, w 0, 0, w 1]
      map_add' := fun w₁ w₂ => by funext i; fin_cases i <;> simp
      map_smul' := fun r w => by funext i; fin_cases i <;> simp }
  have hembG_inj : Function.Injective embG := by
    intro w₁ w₂ h
    funext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 2
  let mapG : (Fin 2 → R) →ₗ[R] TateMod 3 (E3.toAffine.Point × E3.toAffine.Point) :=
    Φ₄.symm.toLinearMap.comp embG
  let G : Submodule R (TateMod 3 (E3.toAffine.Point × E3.toAffine.Point)) := LinearMap.range mapG
  let H : Submodule R (TateMod 3 (E3.toAffine.Point × E3.toAffine.Point)) :=
    LinearMap.range (Φ₄.symm.toLinearMap.comp embH)
  have hmapG_inj : Function.Injective mapG := Φ₄.symm.injective.comp hembG_inj
  let isoG : G ≃ₗ[R] (Fin 2 → R) := (LinearEquiv.ofInjective mapG hmapG_inj).symm
  have hcompl : IsCompl G H := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro t ⟨htG, htH⟩
      rcases htG with ⟨w₁, rfl⟩
      rcases htH with ⟨w₂, hw⟩
      have heq : embG w₁ = embH w₂ := Φ₄.symm.injective hw.symm
      have h0 : w₁ 0 = 0 := congrFun heq 0
      have h1 : w₁ 1 = 0 := congrFun heq 2
      have hw1 : w₁ = 0 := by funext i; fin_cases i <;> simp [h0, h1]
      simp [hw1]
    · rw [codisjoint_iff, eq_top_iff]
      intro t _
      let v := Φ₄ t
      have hv : v = embG ![v 0, v 2] + embH ![v 1, v 3] := by
        funext i; fin_cases i <;> simp [embG, embH]
      have ht : t = mapG ![v 0, v 2] + (Φ₄.symm.toLinearMap.comp embH) ![v 1, v 3] :=
        (Φ₄.symm_apply_apply t).symm.trans ((congrArg Φ₄.symm hv).trans (map_add Φ₄.symm _ _))
      rw [ht]
      exact Submodule.add_mem_sup ⟨![v 0, v 2], rfl⟩ ⟨![v 1, v 3], rfl⟩
  have hnonempty := hmain 3 E3 E3_isSupersingular ⟨Φ₄⟩ P₀ P₀ G ⟨isoG⟩ ⟨H, hcompl⟩
  rcases hnonempty with ⟨xy, ⟨t, m, htG, htm⟩, hxyD⟩
  rcases htG with ⟨w, rfl⟩
  have hval : (mapG w).1 m = ((w 0 • e₁).1 m, (w 1 • e₁).1 m) := by
    have h1 : mapG w = (tateModProdEquiv 3 E3.toAffine.Point).symm
        (iso (w 0, 0), iso (w 1, 0)) := rfl
    rw [h1, hiso (w 0) 0, hiso (w 1) 0, zero_smul R e₂, add_zero, add_zero]
    rfl
  rw [hval] at htm
  rcases hxyD with hleft | hright
  · exact havoid (w 0) m (by rw [← hleft, ← htm])
  · exact havoid (w 1) m (by rw [← hright, ← htm])

end MO487291Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487291.main) :=
  MO487291Proof.disproof_main
