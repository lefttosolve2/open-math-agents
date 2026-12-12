import OMAStatements.S_mo_133615
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Nonarchimedean.Basic

/-!
Disproof of MathOverflow 133615 ("fixed vector of a generic representation of GL(n,F)").

We take `F = ℚ_[2]`, `O = ℤ_[2]`, `n = 3`, and construct the depth-zero supercuspidal
representation `π = c-Ind_{Z·K}^{GL₃(ℚ_[2])}(σ̃)`, where `σ : GL₃(𝔽₂) ↪ U₃(ℂ)` is realized
as the inverse of the mod-`ω` reduction isomorphism `Aut⁺(H) ≃* GL₃(𝔽₂)` for the unimodular
Hermitian lattice `H` over `ℤ[ω]` (`ω² = ω - 2`). This representation is smooth, admissible,
irreducible, generic, and supercuspidal (both compactly supported modulo center and having
zero Jacquet modules). Its fixed-vector spaces satisfy `V^{P_{3,0}} = V^{P_{3,1}} = ⊥`,
while `dim_ℂ V^{P_{3,2}} ≥ 2` (witnessed by `indVec (diag(2,2,1)) vecV1` and
`indVec (diag(2,1,1)) vecV2`). Hence `π` simultaneously refutes both Question 1 and
Question 2.
-/

namespace Mo133615Proof

/-! ### Part 1: Ring `ℤ[ω]` (`ω² = ω - 2`), Klein Hermitian form `H`, and `GL₃(𝔽₂) ↪ U₃(ℂ)` -/

private structure Zw where
  a : ℤ
  b : ℤ
  deriving DecidableEq

private lemma zw_ext {x y : Zw} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; cases ha; cases hb; rfl

private def zwAdd (x y : Zw) : Zw := ⟨x.a + y.a, x.b + y.b⟩
private def zwNeg (x : Zw) : Zw := ⟨-x.a, -x.b⟩
private def zwSub (x y : Zw) : Zw := ⟨x.a - y.a, x.b - y.b⟩
private def zwMul (x y : Zw) : Zw :=
  ⟨x.a * y.a - 2 * x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

private instance instCommRingZw : CommRing Zw where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add := zwAdd
  neg := zwNeg
  sub := zwSub
  mul := zwMul
  nsmul n x := ⟨(n : ℤ) * x.a, (n : ℤ) * x.b⟩
  zsmul n x := ⟨n * x.a, n * x.b⟩
  natCast n := ⟨(n : ℤ), 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc x y z := zw_ext (by change (x.a + y.a) + z.a = x.a + (y.a + z.a); ring)
    (by change (x.b + y.b) + z.b = x.b + (y.b + z.b); ring)
  zero_add x := zw_ext (by change 0 + x.a = x.a; ring) (by change 0 + x.b = x.b; ring)
  add_zero x := zw_ext (by change x.a + 0 = x.a; ring) (by change x.b + 0 = x.b; ring)
  nsmul_zero x := zw_ext (by change (0 : ℤ) * x.a = 0; ring)
    (by change (0 : ℤ) * x.b = 0; ring)
  nsmul_succ n x := zw_ext
    (by change ((n + 1 : ℕ) : ℤ) * x.a = (n : ℤ) * x.a + x.a; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℤ) * x.b = (n : ℤ) * x.b + x.b; push_cast; ring)
  zsmul_zero' x := zw_ext (by change (0 : ℤ) * x.a = 0; ring)
    (by change (0 : ℤ) * x.b = 0; ring)
  zsmul_succ' n x := zw_ext
    (by change ((n.succ : ℕ) : ℤ) * x.a = (n : ℤ) * x.a + x.a; push_cast; ring)
    (by change ((n.succ : ℕ) : ℤ) * x.b = (n : ℤ) * x.b + x.b; push_cast; ring)
  zsmul_neg' n x := zw_ext
    (by change (Int.negSucc n) * x.a = -(((n.succ : ℕ) : ℤ) * x.a)
        rw [Int.negSucc_eq]; push_cast; ring)
    (by change (Int.negSucc n) * x.b = -(((n.succ : ℕ) : ℤ) * x.b)
        rw [Int.negSucc_eq]; push_cast; ring)
  neg_add_cancel x := zw_ext (by change -x.a + x.a = 0; ring) (by change -x.b + x.b = 0; ring)
  sub_eq_add_neg x y := zw_ext (by change x.a - y.a = x.a + -y.a; ring)
    (by change x.b - y.b = x.b + -y.b; ring)
  add_comm x y := zw_ext (by change x.a + y.a = y.a + x.a; ring)
    (by change x.b + y.b = y.b + x.b; ring)
  mul_assoc x y z := zw_ext
    (by change (x.a * y.a - 2 * x.b * y.b) * z.a -
          2 * (x.a * y.b + x.b * y.a + x.b * y.b) * z.b =
          x.a * (y.a * z.a - 2 * y.b * z.b) -
          2 * x.b * (y.a * z.b + y.b * z.a + y.b * z.b); ring)
    (by change (x.a * y.a - 2 * x.b * y.b) * z.b +
          (x.a * y.b + x.b * y.a + x.b * y.b) * z.a +
          (x.a * y.b + x.b * y.a + x.b * y.b) * z.b =
          x.a * (y.a * z.b + y.b * z.a + y.b * z.b) +
          x.b * (y.a * z.a - 2 * y.b * z.b) +
          x.b * (y.a * z.b + y.b * z.a + y.b * z.b); ring)
  left_distrib x y z := zw_ext
    (by change x.a * (y.a + z.a) - 2 * x.b * (y.b + z.b) =
          (x.a * y.a - 2 * x.b * y.b) + (x.a * z.a - 2 * x.b * z.b); ring)
    (by change x.a * (y.b + z.b) + x.b * (y.a + z.a) + x.b * (y.b + z.b) =
          (x.a * y.b + x.b * y.a + x.b * y.b) + (x.a * z.b + x.b * z.a + x.b * z.b); ring)
  right_distrib x y z := zw_ext
    (by change (x.a + y.a) * z.a - 2 * (x.b + y.b) * z.b =
          (x.a * z.a - 2 * x.b * z.b) + (y.a * z.a - 2 * y.b * z.b); ring)
    (by change (x.a + y.a) * z.b + (x.b + y.b) * z.a + (x.b + y.b) * z.b =
          (x.a * z.b + x.b * z.a + x.b * z.b) + (y.a * z.b + y.b * z.a + y.b * z.b); ring)
  zero_mul x := zw_ext
    (by change 0 * x.a - 2 * 0 * x.b = 0; ring)
    (by change 0 * x.b + 0 * x.a + 0 * x.b = 0; ring)
  mul_zero x := zw_ext
    (by change x.a * 0 - 2 * x.b * 0 = 0; ring)
    (by change x.a * 0 + x.b * 0 + x.b * 0 = 0; ring)
  one_mul x := zw_ext
    (by change 1 * x.a - 2 * 0 * x.b = x.a; ring)
    (by change 1 * x.b + 0 * x.a + 0 * x.b = x.b; ring)
  mul_one x := zw_ext
    (by change x.a * 1 - 2 * x.b * 0 = x.a; ring)
    (by change x.a * 0 + x.b * 1 + x.b * 0 = x.b; ring)
  mul_comm x y := zw_ext
    (by change x.a * y.a - 2 * x.b * y.b = y.a * x.a - 2 * y.b * x.b; ring)
    (by change x.a * y.b + x.b * y.a + x.b * y.b = y.a * x.b + y.b * x.a + y.b * x.b; ring)
  natCast_zero := rfl
  natCast_succ n := zw_ext (by change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1; push_cast; ring) rfl
  intCast_ofNat _ := rfl
  intCast_negSucc n := zw_ext
    (by change Int.negSucc n = -((n + 1 : ℕ) : ℤ); rw [Int.negSucc_eq]; push_cast; ring) rfl

private lemma zw_add_a (x y : Zw) : (x + y).a = x.a + y.a := rfl
private lemma zw_mul_a (x y : Zw) : (x * y).a = x.a * y.a - 2 * x.b * y.b := rfl
private lemma zw_mul_b (x y : Zw) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl

private def zwConj : Zw →+* Zw where
  toFun x := ⟨x.a + x.b, -x.b⟩
  map_one' := zw_ext rfl rfl
  map_mul' x y := zw_ext
    (by change (x.a * y.a - 2 * x.b * y.b) + (x.a * y.b + x.b * y.a + x.b * y.b) =
          (x.a + x.b) * (y.a + y.b) - 2 * (-x.b) * (-y.b); ring)
    (by change -(x.a * y.b + x.b * y.a + x.b * y.b) =
          (x.a + x.b) * (-y.b) + (-x.b) * (y.a + y.b) + (-x.b) * (-y.b); ring)
  map_zero' := zw_ext rfl rfl
  map_add' x y := zw_ext
    (by change (x.a + y.a) + (x.b + y.b) = (x.a + x.b) + (y.a + y.b); ring)
    (by change -(x.b + y.b) = -x.b + -y.b; ring)

private def zwRed : Zw →+* ZMod 2 where
  toFun x := (x.a : ZMod 2)
  map_one' := by change ((1 : ℤ) : ZMod 2) = 1; norm_num
  map_mul' x y := by
    change ((x.a * y.a - 2 * x.b * y.b : ℤ) : ZMod 2) = (x.a : ZMod 2) * (y.a : ZMod 2)
    have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    push_cast
    linear_combination -((x.b : ZMod 2) * (y.b : ZMod 2)) * h2
  map_zero' := by change ((0 : ℤ) : ZMod 2) = 0; norm_num
  map_add' x y := by
    change ((x.a + y.a : ℤ) : ZMod 2) = (x.a : ZMod 2) + (y.a : ZMod 2)
    push_cast; rfl

private lemma zwRed_eq_zero_iff (x : Zw) : zwRed x = 0 ↔ x.a % 2 = 0 := by
  change (x.a : ZMod 2) = 0 ↔ x.a % 2 = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  omega

private lemma zwRed_eq_one_iff (x : Zw) : zwRed x = 1 ↔ x.a % 2 = 1 := by
  have h : zwRed x = 1 ↔ zwRed (x - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
  rw [h, zwRed_eq_zero_iff]
  change (x.a - 1) % 2 = 0 ↔ x.a % 2 = 1
  omega

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private noncomputable def omegaC : ℂ := ((1 : ℂ) + Complex.I * Real.sqrt 7) / 2

private lemma omegaC_sq : omegaC ^ 2 = omegaC - 2 := by
  unfold omegaC
  have hs : (Real.sqrt 7 : ℂ) ^ 2 = 7 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  have hsi : (Complex.I * Real.sqrt 7) ^ 2 = -7 := by
    rw [mul_pow, Complex.I_sq, hs]; norm_num
  linear_combination (1 / 4 : ℂ) * hsi

private lemma star_omegaC : starRingEnd ℂ omegaC = 1 - omegaC := by
  unfold omegaC
  simp only [map_div₀, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

private noncomputable def zwToC : Zw →+* ℂ where
  toFun x := (x.a : ℂ) + (x.b : ℂ) * omegaC
  map_one' := by change ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * omegaC = 1; simp
  map_mul' x y := by
    change ((x.a * y.a - 2 * x.b * y.b : ℤ) : ℂ) +
      ((x.a * y.b + x.b * y.a + x.b * y.b : ℤ) : ℂ) * omegaC =
      ((x.a : ℂ) + (x.b : ℂ) * omegaC) * ((y.a : ℂ) + (y.b : ℂ) * omegaC)
    push_cast
    linear_combination -(x.b : ℂ) * (y.b : ℂ) * omegaC_sq
  map_zero' := by change ((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * omegaC = 0; simp
  map_add' x y := by
    change ((x.a + y.a : ℤ) : ℂ) + ((x.b + y.b : ℤ) : ℂ) * omegaC =
      ((x.a : ℂ) + (x.b : ℂ) * omegaC) + ((y.a : ℂ) + (y.b : ℂ) * omegaC)
    push_cast; ring

private lemma zwToC_mk (a b : ℤ) : zwToC ⟨a, b⟩ = (a : ℂ) + (b : ℂ) * omegaC := rfl

private lemma zwToC_conj (x : Zw) : zwToC (zwConj x) = starRingEnd ℂ (zwToC x) := by
  change ((x.a + x.b : ℤ) : ℂ) + ((-x.b : ℤ) : ℂ) * omegaC =
    starRingEnd ℂ ((x.a : ℂ) + (x.b : ℂ) * omegaC)
  push_cast
  simp only [map_add, map_mul, map_intCast, star_omegaC]
  ring

private def adjZw (M : Matrix (Fin 3) (Fin 3) Zw) : Matrix (Fin 3) (Fin 3) Zw :=
  Matrix.of fun i j => zwConj (M j i)

private lemma adjZw_mul (A B : Matrix (Fin 3) (Fin 3) Zw) :
    adjZw (A * B) = adjZw B * adjZw A := by
  ext i j
  simp only [adjZw, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three, map_add, map_mul]
  ring

private lemma adjZw_one : adjZw 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private def Hmat : Matrix (Fin 3) (Fin 3) Zw :=
  ![![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, -1⟩],
    ![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩],
    ![⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩]]

private def ipZw (u v : Fin 3 → Zw) : Zw :=
  ∑ i : Fin 3, ∑ j : Fin 3, zwConj (u i) * Hmat i j * v j

private lemma ipZw_eq_mul (M : Matrix (Fin 3) (Fin 3) Zw) (i j : Fin 3) :
    ipZw (fun r => M r i) (fun r => M r j) = (adjZw M * Hmat * M) i j := by
  simp only [ipZw, adjZw, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
  ring

private lemma quadZw_int_eq (xa xb ya yb za zb : ℤ)
    (h : (ipZw ![⟨xa, xb⟩, ⟨ya, yb⟩, ⟨za, zb⟩] ![⟨xa, xb⟩, ⟨ya, yb⟩, ⟨za, zb⟩]).a = 2) :
    3 * ((2 * xa + ya + za + 2 * zb) ^ 2 +
         (2 * xa + ya + za + 2 * zb) * (2 * xb + yb - za) +
         2 * (2 * xb + yb - za) ^ 2) +
    ((3 * ya + za - 2 * zb) ^ 2 +
     (3 * ya + za - 2 * zb) * (3 * yb + za + 2 * zb) +
     2 * (3 * yb + za + 2 * zb) ^ 2) +
    2 * (za ^ 2 + za * zb + 2 * zb ^ 2) = 12 := by
  simp only [ipZw, Hmat, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zwConj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    zw_mul_a, zw_mul_b, zw_add_a] at h
  linarith

private noncomputable def HmatC : Matrix (Fin 3) (Fin 3) ℂ := Hmat.map zwToC

private lemma hmatC_00 : HmatC 0 0 = 2 := by
  change zwToC ⟨2, 0⟩ = 2; rw [zwToC_mk]; push_cast; ring
private lemma hmatC_11 : HmatC 1 1 = 2 := hmatC_00
private lemma hmatC_22 : HmatC 2 2 = 2 := hmatC_00
private lemma hmatC_01 : HmatC 0 1 = 1 := by
  change zwToC ⟨1, 0⟩ = 1; rw [zwToC_mk]; push_cast; ring
private lemma hmatC_10 : HmatC 1 0 = 1 := hmatC_01
private lemma hmatC_12 : HmatC 1 2 = 1 := hmatC_01
private lemma hmatC_21 : HmatC 2 1 = 1 := hmatC_01
private lemma hmatC_02 : HmatC 0 2 = 1 - omegaC := by
  change zwToC ⟨1, -1⟩ = 1 - omegaC; rw [zwToC_mk]; push_cast; ring
private lemma hmatC_20 : HmatC 2 0 = omegaC := by
  change zwToC ⟨0, 1⟩ = omegaC; rw [zwToC_mk]; push_cast; ring

private noncomputable def ipC (u v : Fin 3 → ℂ) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, starRingEnd ℂ (u i) * HmatC i j * v j

private lemma ipC_add_right (u v w : Fin 3 → ℂ) : ipC u (v + w) = ipC u v + ipC u w := by
  simp only [ipC, Pi.add_apply, Fin.sum_univ_three]; ring

private lemma ipC_smul_right (u v : Fin 3 → ℂ) (c : ℂ) :
    ipC u (c • v) = c * ipC u v := by
  simp only [ipC, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring

private lemma ipC_zero_right (u : Fin 3 → ℂ) : ipC u 0 = 0 := by
  simp only [ipC, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

private lemma ipC_add_left (u v w : Fin 3 → ℂ) : ipC (u + v) w = ipC u w + ipC v w := by
  simp only [ipC, Pi.add_apply, Fin.sum_univ_three, map_add]; ring

private lemma ipC_smul_left (u v : Fin 3 → ℂ) (c : ℂ) :
    ipC (c • u) v = starRingEnd ℂ c * ipC u v := by
  simp only [ipC, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, map_mul]; ring

private lemma ipC_zero_left (v : Fin 3 → ℂ) : ipC 0 v = 0 := by
  simp only [ipC, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]

private lemma ipC_conj_symm (u v : Fin 3 → ℂ) : starRingEnd ℂ (ipC u v) = ipC v u := by
  simp only [ipC, Fin.sum_univ_three, hmatC_00, hmatC_11, hmatC_22, hmatC_01, hmatC_10,
    hmatC_12, hmatC_21, hmatC_02, hmatC_20, map_add, map_sub, map_mul, map_one, map_ofNat,
    starRingEnd_self_apply, star_omegaC]
  ring

private lemma six_ipC_self (v : Fin 3 → ℂ) :
    6 * ipC v v =
      3 * (starRingEnd ℂ (2 * v 0 + v 1 + (1 - omegaC) * v 2) *
        (2 * v 0 + v 1 + (1 - omegaC) * v 2)) +
      (starRingEnd ℂ (3 * v 1 + (1 + omegaC) * v 2) *
        (3 * v 1 + (1 + omegaC) * v 2)) +
      2 * (starRingEnd ℂ (v 2) * v 2) := by
  simp only [ipC, Fin.sum_univ_three, hmatC_00, hmatC_11, hmatC_22, hmatC_01, hmatC_10,
    hmatC_12, hmatC_21, hmatC_02, hmatC_20, map_add, map_sub, map_mul, map_one, map_ofNat,
    star_omegaC]
  linear_combination 4 * (starRingEnd ℂ (v 2) * v 2) * omegaC_sq

private lemma re_conj_mul_self (z : ℂ) : (starRingEnd ℂ z * z).re = z.re ^ 2 + z.im ^ 2 := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private lemma re_nat_mul_c (n : ℕ) (z : ℂ) : ((n : ℂ) * z).re = (n : ℝ) * z.re := by
  rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]

private lemma six_ipC_self_re (v : Fin 3 → ℂ) :
    6 * (ipC v v).re =
      3 * ((2 * v 0 + v 1 + (1 - omegaC) * v 2).re ^ 2 +
           (2 * v 0 + v 1 + (1 - omegaC) * v 2).im ^ 2) +
      ((3 * v 1 + (1 + omegaC) * v 2).re ^ 2 +
       (3 * v 1 + (1 + omegaC) * v 2).im ^ 2) +
      2 * ((v 2).re ^ 2 + (v 2).im ^ 2) := by
  have h := congrArg Complex.re (six_ipC_self v)
  have h6 : (6 * ipC v v).re = 6 * (ipC v v).re := by
    have := re_nat_mul_c 6 (ipC v v); norm_cast at this ⊢
  have h3 : ∀ z : ℂ, (3 * z).re = 3 * z.re := fun z => by
    have := re_nat_mul_c 3 z; norm_cast at this ⊢
  have h2 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by
    have := re_nat_mul_c 2 z; norm_cast at this ⊢
  rw [h6, Complex.add_re, Complex.add_re, h3, h2, re_conj_mul_self, re_conj_mul_self,
    re_conj_mul_self] at h
  exact h

private lemma ipC_self_re_nonneg (v : Fin 3 → ℂ) : 0 ≤ (ipC v v).re := by
  have h := six_ipC_self_re v
  nlinarith [sq_nonneg (2 * v 0 + v 1 + (1 - omegaC) * v 2).re,
    sq_nonneg (2 * v 0 + v 1 + (1 - omegaC) * v 2).im,
    sq_nonneg (3 * v 1 + (1 + omegaC) * v 2).re,
    sq_nonneg (3 * v 1 + (1 + omegaC) * v 2).im,
    sq_nonneg (v 2).re, sq_nonneg (v 2).im]

private lemma ipC_self_im_zero (v : Fin 3 → ℂ) : (ipC v v).im = 0 := by
  have h := congrArg Complex.im (ipC_conj_symm v v)
  simp only [Complex.conj_im] at h
  linarith

private lemma ipC_self_eq_zero {v : Fin 3 → ℂ} (h : ipC v v = 0) : v = 0 := by
  have hr := six_ipC_self_re v
  rw [h, Complex.zero_re, mul_zero] at hr
  set a := 2 * v 0 + v 1 + (1 - omegaC) * v 2
  set b := 3 * v 1 + (1 + omegaC) * v 2
  have hv2r : (v 2).re = 0 := by
    nlinarith [sq_nonneg a.re, sq_nonneg a.im, sq_nonneg b.re, sq_nonneg b.im,
      sq_nonneg (v 2).re, sq_nonneg (v 2).im]
  have hv2i : (v 2).im = 0 := by
    nlinarith [sq_nonneg a.re, sq_nonneg a.im, sq_nonneg b.re, sq_nonneg b.im,
      sq_nonneg (v 2).re, sq_nonneg (v 2).im]
  have hbr : b.re = 0 := by
    nlinarith [sq_nonneg a.re, sq_nonneg a.im, sq_nonneg b.re, sq_nonneg b.im]
  have hbi : b.im = 0 := by
    nlinarith [sq_nonneg a.re, sq_nonneg a.im, sq_nonneg b.re, sq_nonneg b.im]
  have har : a.re = 0 := by nlinarith [sq_nonneg a.re, sq_nonneg a.im]
  have hai : a.im = 0 := by nlinarith [sq_nonneg a.re, sq_nonneg a.im]
  have hv2 : v 2 = 0 := Complex.ext hv2r hv2i
  have hb0 : b = 0 := Complex.ext hbr hbi
  have ha0 : a = 0 := Complex.ext har hai
  have hv1 : v 1 = 0 := by
    have : 3 * v 1 + (1 + omegaC) * v 2 = 0 := hb0
    rw [hv2, mul_zero, add_zero] at this
    linear_combination (1 / 3 : ℂ) * this
  have hv0 : v 0 = 0 := by
    have : 2 * v 0 + v 1 + (1 - omegaC) * v 2 = 0 := ha0
    rw [hv1, hv2, mul_zero, add_zero, add_zero] at this
    linear_combination (1 / 2 : ℂ) * this
  ext i; fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2

private lemma ipC_mulVec (M : Matrix (Fin 3) (Fin 3) Zw) (hM : adjZw M * Hmat * M = Hmat)
    (u v : Fin 3 → ℂ) :
    ipC ((M.map zwToC).mulVec u) ((M.map zwToC).mulVec v) = ipC u v := by
  have hMC : ∀ i j : Fin 3,
      ∑ k : Fin 3, ∑ l : Fin 3,
        starRingEnd ℂ (zwToC (M k i)) * HmatC k l * zwToC (M l j) = HmatC i j := by
    intro i j
    have hij := congrArg zwToC (congrFun (congrFun hM i) j)
    simp only [adjZw, HmatC, Matrix.map_apply, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_three, map_add, map_mul, zwToC_conj] at hij ⊢
    linear_combination hij
  calc ipC ((M.map zwToC).mulVec u) ((M.map zwToC).mulVec v)
      = ∑ i : Fin 3, ∑ j : Fin 3,
          starRingEnd ℂ (u i) *
            (∑ k : Fin 3, ∑ l : Fin 3,
              starRingEnd ℂ (zwToC (M k i)) * HmatC k l * zwToC (M l j)) * v j := by
        simp only [ipC, Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three,
          map_add, map_mul]
        ring
    _ = ipC u v := by simp only [hMC]; rfl

/-! #### Automorphism group `AutH` and isomorphism `redGL : AutH ≃* GL₃(𝔽₂)` -/

private def AutH : Subgroup (GL (Fin 3) Zw) where
  carrier := {M | adjZw M.val * Hmat * M.val = Hmat ∧ Matrix.det M.val = 1}
  one_mem' := by simp [adjZw_one]
  mul_mem' {A B} hA hB := by
    refine ⟨?_, by simp [Matrix.det_mul, hA.2, hB.2]⟩
    change adjZw (A.val * B.val) * Hmat * (A.val * B.val) = Hmat
    rw [adjZw_mul]
    calc adjZw B.val * adjZw A.val * Hmat * (A.val * B.val)
        = adjZw B.val * (adjZw A.val * Hmat * A.val) * B.val := by
          simp only [Matrix.mul_assoc]
      _ = adjZw B.val * Hmat * B.val := by rw [hA.1]
      _ = Hmat := hB.1
  inv_mem' {A} hA := by
    have hdet : Matrix.det (A⁻¹).val = 1 := by
      have h1 : Matrix.det A.val * Matrix.det (A⁻¹).val = 1 := by
        rw [← Matrix.det_mul]; exact congrArg Matrix.det A.mul_inv
      rw [hA.2, one_mul] at h1; exact h1
    refine ⟨?_, hdet⟩
    have hmul : adjZw (A⁻¹).val * (adjZw A.val * Hmat * A.val) * (A⁻¹).val =
        adjZw (A⁻¹).val * Hmat * (A⁻¹).val := by rw [hA.1]
    rw [← hmul]
    have hL : adjZw (A⁻¹).val * adjZw A.val = 1 := by
      rw [← adjZw_mul]; change adjZw (A * A⁻¹).val = 1; simp [adjZw_one]
    have hR : A.val * (A⁻¹).val = 1 := A.mul_inv
    calc adjZw (A⁻¹).val * (adjZw A.val * Hmat * A.val) * (A⁻¹).val
        = (adjZw (A⁻¹).val * adjZw A.val) * Hmat * (A.val * (A⁻¹).val) := by
          simp only [Matrix.mul_assoc]
      _ = Hmat := by rw [hL, hR, Matrix.one_mul, Matrix.mul_one]

private def mkAutH (M : Matrix (Fin 3) (Fin 3) Zw)
    (hH : adjZw M * Hmat * M = Hmat) (hdet : Matrix.det M = 1) : AutH :=
  ⟨⟨M, M.adjugate, by rw [Matrix.mul_adjugate, hdet, one_smul],
    by rw [Matrix.adjugate_mul, hdet, one_smul]⟩, hH, hdet⟩

private def redGL : AutH →* GL (Fin 3) (ZMod 2) :=
  (Matrix.GeneralLinearGroup.map zwRed).comp AutH.subtype

private lemma int_qf_nonneg (a b : ℤ) : 0 ≤ a ^ 2 + a * b + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]

private lemma int_qf_le_6_even {a b : ℤ} (h : a ^ 2 + a * b + 2 * b ^ 2 ≤ 6) (he : a % 2 = 0) :
    (a = 0 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = -2 ∧ b = 0) ∨
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) ∨ (a = -2 ∧ b = 1) ∨ (a = 2 ∧ b = -1) := by
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by
    have : 7 * b ^ 2 ≤ 24 := by nlinarith [sq_nonneg (2 * a + b)]
    have h1 : -1 ≤ b := by nlinarith
    have h2 : b ≤ 1 := by nlinarith
    omega
  rcases hb with rfl | rfl | rfl
  · have : -1 ≤ a ∧ a ≤ 2 := ⟨by nlinarith, by nlinarith⟩; omega
  · have : -2 ≤ a ∧ a ≤ 2 := ⟨by nlinarith, by nlinarith⟩; omega
  · have : -2 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega

private lemma int_qf_le_6_odd {a b : ℤ} (h : a ^ 2 + a * b + 2 * b ^ 2 ≤ 6) (ho : a % 2 = 1) :
    (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨
    (a = -1 ∧ b = 1) ∨ (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = -1) := by
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by
    have : 7 * b ^ 2 ≤ 24 := by nlinarith [sq_nonneg (2 * a + b)]
    have h1 : -1 ≤ b := by nlinarith
    have h2 : b ≤ 1 := by nlinarith
    omega
  rcases hb with rfl | rfl | rfl
  · have : -1 ≤ a ∧ a ≤ 2 := ⟨by nlinarith, by nlinarith⟩; omega
  · have : -2 ≤ a ∧ a ≤ 2 := ⟨by nlinarith, by nlinarith⟩; omega
  · have : -2 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega

private lemma int_qf_eq_zero {a b : ℤ} (h : a ^ 2 + a * b + 2 * b ^ 2 = 0) :
    a = 0 ∧ b = 0 := by
  have hb : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
  subst hb; exact ⟨by nlinarith, rfl⟩

private lemma int_qf_eq_one {a b : ℤ} (h : a ^ 2 + a * b + 2 * b ^ 2 = 1) :
    (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) := by
  have hb : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
  subst hb
  have h1 : -1 ≤ a := by nlinarith
  have h2 : a ≤ 1 := by nlinarith
  have hc : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  rcases hc with rfl | rfl | rfl <;> omega

private lemma int_qf_eq_two {a b : ℤ} (h : a ^ 2 + a * b + 2 * b ^ 2 = 2) :
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) ∨ (a = -1 ∧ b = 1) ∨ (a = 1 ∧ b = -1) := by
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by
    have : 7 * b ^ 2 ≤ 8 := by nlinarith [sq_nonneg (2 * a + b)]
    have h1 : -1 ≤ b := by nlinarith
    have h2 : b ≤ 1 := by nlinarith
    omega
  rcases hb with rfl | rfl | rfl
  · have h1 : -1 ≤ a := by nlinarith
    have h2 : a ≤ 2 := by nlinarith
    have : a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> omega
  · have h1 : -1 ≤ a := by nlinarith
    have h2 : a ≤ 1 := by nlinarith
    have : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl | rfl <;> omega
  · have h1 : -2 ≤ a := by nlinarith
    have h2 : a ≤ 1 := by nlinarith
    have : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> omega

private lemma int_qf_eq_four {a b : ℤ} (h : a ^ 2 + a * b + 2 * b ^ 2 = 4) :
    (a = 2 ∧ b = 0) ∨ (a = -2 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨
    (a = -1 ∧ b = -1) ∨ (a = -2 ∧ b = 1) ∨ (a = 2 ∧ b = -1) := by
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by
    have : 7 * b ^ 2 ≤ 16 := by nlinarith [sq_nonneg (2 * a + b)]
    have h1 : -1 ≤ b := by nlinarith
    have h2 : b ≤ 1 := by nlinarith
    omega
  rcases hb with rfl | rfl | rfl
  · have h1 : -1 ≤ a := by nlinarith
    have h2 : a ≤ 2 := by nlinarith
    have : a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> omega
  · have h1 : -2 ≤ a := by nlinarith
    have h2 : a ≤ 2 := by nlinarith
    have : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
  · have h1 : -2 ≤ a := by nlinarith
    have h2 : a ≤ 1 := by nlinarith
    have : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> omega

private lemma int_qf_le_12_bounds {a b : ℤ} (h : a ^ 2 + a * b + 2 * b ^ 2 ≤ 12) :
    -2 ≤ b ∧ b ≤ 2 ∧ -4 ≤ a ∧ a ≤ 4 := by
  have hb2 : 7 * b ^ 2 ≤ 48 := by nlinarith [sq_nonneg (2 * a + b)]
  have hb1 : -2 ≤ b := by nlinarith
  have hb3 : b ≤ 2 := by nlinarith
  have hs : (2 * a + b) ^ 2 ≤ 48 := by nlinarith [sq_nonneg b]
  have hs1 : -6 ≤ 2 * a + b := by nlinarith
  have hs2 : 2 * a + b ≤ 6 := by nlinarith
  omega

private lemma col_e0_cases {v : Fin 3 → Zw} (hq : (ipZw v v).a = 2)
    (h0 : (v 0).a % 2 = 1) (h1 : (v 1).a % 2 = 0) (h2 : (v 2).a % 2 = 0) :
    v = ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] ∨ v = ![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] ∨
    v = ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩] ∨ v = ![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩] ∨
    v = ![⟨1, 1⟩, ⟨-2, 0⟩, ⟨2, -1⟩] ∨ v = ![⟨-1, -1⟩, ⟨2, 0⟩, ⟨-2, 1⟩] := by
  have hv : v = ![⟨(v 0).a, (v 0).b⟩, ⟨(v 1).a, (v 1).b⟩, ⟨(v 2).a, (v 2).b⟩] := by
    ext i; fin_cases i <;> rfl
  rw [hv] at hq ⊢
  generalize (v 0).a = xa at h0 hq ⊢; generalize (v 0).b = xb at hq ⊢
  generalize (v 1).a = ya at h1 hq ⊢; generalize (v 1).b = yb at hq ⊢
  generalize (v 2).a = za at h2 hq ⊢; generalize (v 2).b = zb at hq ⊢
  have heq := quadZw_int_eq xa xb ya yb za zb hq
  have ht1 := int_qf_nonneg (2 * xa + ya + za + 2 * zb) (2 * xb + yb - za)
  have ht2 := int_qf_nonneg (3 * ya + za - 2 * zb) (3 * yb + za + 2 * zb)
  have hzb : za ^ 2 + za * zb + 2 * zb ^ 2 ≤ 6 := by linarith
  have ht2_le : (3 * ya + za - 2 * zb) ^ 2 + (3 * ya + za - 2 * zb) * (3 * yb + za + 2 * zb) +
      2 * (3 * yb + za + 2 * zb) ^ 2 ≤ 12 := by linarith [int_qf_nonneg za zb]
  have hybd := int_qf_le_12_bounds ht2_le
  rcases int_qf_le_6_even hzb h2 with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hy : ya = 0 ∧ yb = 0 := by omega
    rcases hy with ⟨rfl, rfl⟩
    have hx4 : (2 * xa) ^ 2 + (2 * xa) * (2 * xb) + 2 * (2 * xb) ^ 2 = 4 := by linarith
    rcases int_qf_eq_four hx4 with
      ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩
    · have : xa = 1 := by omega
      have : xb = 0 := by omega
      subst_vars; exact Or.inl rfl
    · have : xa = -1 := by omega
      have : xb = 0 := by omega
      subst_vars; exact Or.inr (Or.inl rfl)
    · omega
    · omega
    · omega
    · omega
  · have hy : (ya = 0 ∧ yb = 0) ∨ (ya = 0 ∧ yb = -1) ∨ (ya = -2 ∧ yb = 0) ∨
        (ya = -2 ∧ yb = -1) := by omega
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · have hx0 : (2 * xa + 2) ^ 2 + (2 * xa + 2) * (2 * xb - 3) + 2 * (2 * xb - 3) ^ 2 = 0 := by
        linarith
      have := int_qf_eq_zero hx0; omega
    · linarith
    · linarith
  · have hy : (ya = 0 ∧ yb = 0) ∨ (ya = 0 ∧ yb = 1) ∨ (ya = 2 ∧ yb = 0) ∨
        (ya = 2 ∧ yb = 1) := by omega
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · have hx0 : (2 * xa - 2) ^ 2 + (2 * xa - 2) * (2 * xb + 3) + 2 * (2 * xb + 3) ^ 2 = 0 := by
        linarith
      have := int_qf_eq_zero hx0; omega
    · linarith
    · linarith
  · have hy : (ya = 0 ∧ yb = 0) ∨ (ya = 0 ∧ yb = -1) ∨ (ya = 2 ∧ yb = 0) ∨
        (ya = 2 ∧ yb = -1) := by omega
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hx0 : (2 * xa + 2) ^ 2 + (2 * xa + 2) * (2 * xb) + 2 * (2 * xb) ^ 2 = 0 := by linarith
      have ⟨hxa, hxb⟩ := int_qf_eq_zero hx0
      have : xa = -1 := by omega
      have : xb = 0 := by omega
      subst_vars; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · have hx0 : (2 * xa + 2) ^ 2 + (2 * xa + 2) * (2 * xb - 1) + 2 * (2 * xb - 1) ^ 2 = 0 := by
        linarith
      have := int_qf_eq_zero hx0; omega
    · linarith
    · linarith
  · have hy : (ya = 0 ∧ yb = 0) ∨ (ya = 0 ∧ yb = 1) ∨ (ya = -2 ∧ yb = 0) ∨
        (ya = -2 ∧ yb = 1) := by omega
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hx0 : (2 * xa - 2) ^ 2 + (2 * xa - 2) * (2 * xb) + 2 * (2 * xb) ^ 2 = 0 := by linarith
      have ⟨hxa, hxb⟩ := int_qf_eq_zero hx0
      have : xa = 1 := by omega
      have : xb = 0 := by omega
      subst_vars; exact Or.inr (Or.inr (Or.inl rfl))
    · have hx0 : (2 * xa - 2) ^ 2 + (2 * xa - 2) * (2 * xb + 1) + 2 * (2 * xb + 1) ^ 2 = 0 := by
        linarith
      have := int_qf_eq_zero hx0; omega
    · linarith
    · linarith
  · have hy : (ya = 0 ∧ yb = 0) ∨ (ya = 2 ∧ yb = 0) := by omega
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · have hx0 : (2 * xa + 2) ^ 2 + (2 * xa + 2) * (2 * xb + 2) + 2 * (2 * xb + 2) ^ 2 = 0 := by
        linarith
      have ⟨hxa, hxb⟩ := int_qf_eq_zero hx0
      have : xa = -1 := by omega
      have : xb = -1 := by omega
      subst_vars; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · have hy : (ya = 0 ∧ yb = 0) ∨ (ya = -2 ∧ yb = 0) := by omega
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · have hx0 : (2 * xa - 2) ^ 2 + (2 * xa - 2) * (2 * xb - 2) + 2 * (2 * xb - 2) ^ 2 = 0 := by
        linarith
      have ⟨hxa, hxb⟩ := int_qf_eq_zero hx0
      have : xa = 1 := by omega
      have : xb = 1 := by omega
      subst_vars; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

private lemma col_e1_cases {v : Fin 3 → Zw} (hq : (ipZw v v).a = 2)
    (h0 : (v 0).a % 2 = 0) (h1 : (v 1).a % 2 = 1) (h2 : (v 2).a % 2 = 0) :
    v = ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩] ∨ v = ![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩] ∨
    v = ![⟨0, -1⟩, ⟨1, 0⟩, ⟨-2, 1⟩] ∨ v = ![⟨0, 1⟩, ⟨-1, 0⟩, ⟨2, -1⟩] ∨
    v = ![⟨2, -1⟩, ⟨-1, 1⟩, ⟨0, -1⟩] ∨ v = ![⟨-2, 1⟩, ⟨1, -1⟩, ⟨0, 1⟩] := by
  have hv : v = ![⟨(v 0).a, (v 0).b⟩, ⟨(v 1).a, (v 1).b⟩, ⟨(v 2).a, (v 2).b⟩] := by
    ext i; fin_cases i <;> rfl
  rw [hv] at hq ⊢
  generalize (v 0).a = xa at h0 hq ⊢; generalize (v 0).b = xb at hq ⊢
  generalize (v 1).a = ya at h1 hq ⊢; generalize (v 1).b = yb at hq ⊢
  generalize (v 2).a = za at h2 hq ⊢; generalize (v 2).b = zb at hq ⊢
  have heq := quadZw_int_eq xa xb ya yb za zb hq
  have ht1 := int_qf_nonneg (2 * xa + ya + za + 2 * zb) (2 * xb + yb - za)
  have ht2 := int_qf_nonneg (3 * ya + za - 2 * zb) (3 * yb + za + 2 * zb)
  have hzb : za ^ 2 + za * zb + 2 * zb ^ 2 ≤ 6 := by linarith
  have ht2_le : (3 * ya + za - 2 * zb) ^ 2 + (3 * ya + za - 2 * zb) * (3 * yb + za + 2 * zb) +
      2 * (3 * yb + za + 2 * zb) ^ 2 ≤ 12 := by linarith [int_qf_nonneg za zb]
  have hybd := int_qf_le_12_bounds ht2_le
  rcases int_qf_le_6_even hzb h2 with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hy : (ya = 1 ∧ yb = 0) ∨ (ya = -1 ∧ yb = 0) := by omega
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hx1 : (2 * xa + 1) ^ 2 + (2 * xa + 1) * (2 * xb) + 2 * (2 * xb) ^ 2 = 1 := by linarith
      rcases int_qf_eq_one hx1 with ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩
      · have : xa = 0 := by omega
        have : xb = 0 := by omega
        subst_vars; exact Or.inl rfl
      · omega
    · have hx1 : (2 * xa - 1) ^ 2 + (2 * xa - 1) * (2 * xb) + 2 * (2 * xb) ^ 2 = 1 := by linarith
      rcases int_qf_eq_one hx1 with ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩
      · omega
      · have : xa = 0 := by omega
        have : xb = 0 := by omega
        subst_vars; exact Or.inr (Or.inl rfl)
  · have hy : (ya = -1 ∧ yb = 0) ∨ (ya = -1 ∧ yb = -1) := by omega
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · have hx0 : (2 * xa + 1) ^ 2 + (2 * xa + 1) * (2 * xb - 3) + 2 * (2 * xb - 3) ^ 2 = 0 := by
        linarith
      have := int_qf_eq_zero hx0; omega
  · have hy : (ya = 1 ∧ yb = 0) ∨ (ya = 1 ∧ yb = 1) := by omega
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · have hx0 : (2 * xa - 1) ^ 2 + (2 * xa - 1) * (2 * xb + 3) + 2 * (2 * xb + 3) ^ 2 = 0 := by
        linarith
      have := int_qf_eq_zero hx0; omega
  · have hy : (ya = 1 ∧ yb = 0) ∨ (ya = 1 ∧ yb = -1) := by omega
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · have hx2 : (2 * xa + 3) ^ 2 + (2 * xa + 3) * (2 * xb - 1) + 2 * (2 * xb - 1) ^ 2 = 2 := by
        linarith
      rcases int_qf_eq_two hx2 with ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩
      · omega
      · omega
      · have : xa = -2 := by omega
        have : xb = 1 := by omega
        subst_vars; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · omega
  · have hy : (ya = -1 ∧ yb = 0) ∨ (ya = -1 ∧ yb = 1) := by omega
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · have hx2 : (2 * xa - 3) ^ 2 + (2 * xa - 3) * (2 * xb + 1) + 2 * (2 * xb + 1) ^ 2 = 2 := by
        linarith
      rcases int_qf_eq_two hx2 with ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩
      · omega
      · omega
      · omega
      · have : xa = 2 := by omega
        have : xb = -1 := by omega
        subst_vars; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · have hy : ya = 1 ∧ yb = 0 := by omega
    rcases hy with ⟨rfl, rfl⟩
    have hx1 : (2 * xa + 1) ^ 2 + (2 * xa + 1) * (2 * xb + 2) + 2 * (2 * xb + 2) ^ 2 = 1 := by
      linarith
    rcases int_qf_eq_one hx1 with ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩
    · have : xa = 0 := by omega
      have : xb = -1 := by omega
      subst_vars; exact Or.inr (Or.inr (Or.inl rfl))
    · omega
  · have hy : ya = -1 ∧ yb = 0 := by omega
    rcases hy with ⟨rfl, rfl⟩
    have hx1 : (2 * xa - 1) ^ 2 + (2 * xa - 1) * (2 * xb - 2) + 2 * (2 * xb - 2) ^ 2 = 1 := by
      linarith
    rcases int_qf_eq_one hx1 with ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩
    · omega
    · have : xa = 0 := by omega
      have : xb = 1 := by omega
      subst_vars; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

private lemma col_e2_cases {v : Fin 3 → Zw} (hq : (ipZw v v).a = 2)
    (h0 : (v 0).a % 2 = 0) (h1 : (v 1).a % 2 = 0) (h2 : (v 2).a % 2 = 1) :
    v = ![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩] ∨ v = ![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩] ∨
    v = ![⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩] ∨ v = ![⟨0, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩] ∨
    v = ![⟨-2, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩] ∨ v = ![⟨2, -1⟩, ⟨0, 1⟩, ⟨-1, -1⟩] := by
  have hv : v = ![⟨(v 0).a, (v 0).b⟩, ⟨(v 1).a, (v 1).b⟩, ⟨(v 2).a, (v 2).b⟩] := by
    ext i; fin_cases i <;> rfl
  rw [hv] at hq ⊢
  generalize (v 0).a = xa at h0 hq ⊢; generalize (v 0).b = xb at hq ⊢
  generalize (v 1).a = ya at h1 hq ⊢; generalize (v 1).b = yb at hq ⊢
  generalize (v 2).a = za at h2 hq ⊢; generalize (v 2).b = zb at hq ⊢
  have heq := quadZw_int_eq xa xb ya yb za zb hq
  have ht1 := int_qf_nonneg (2 * xa + ya + za + 2 * zb) (2 * xb + yb - za)
  have ht2 := int_qf_nonneg (3 * ya + za - 2 * zb) (3 * yb + za + 2 * zb)
  have hzb : za ^ 2 + za * zb + 2 * zb ^ 2 ≤ 6 := by linarith
  have ht2_le : (3 * ya + za - 2 * zb) ^ 2 + (3 * ya + za - 2 * zb) * (3 * yb + za + 2 * zb) +
      2 * (3 * yb + za + 2 * zb) ^ 2 ≤ 12 := by linarith [int_qf_nonneg za zb]
  have hybd := int_qf_le_12_bounds ht2_le
  rcases int_qf_le_6_odd hzb h2 with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hy : (ya = 0 ∧ yb = 0) ∨ (ya = 0 ∧ yb = -1) := by omega
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hx2 : (2 * xa + 1) ^ 2 + (2 * xa + 1) * (2 * xb - 1) + 2 * (2 * xb - 1) ^ 2 = 2 := by
        linarith
      rcases int_qf_eq_two hx2 with ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩
      · omega
      · omega
      · omega
      · have : xa = 0 := by omega
        have : xb = 0 := by omega
        subst_vars; exact Or.inl rfl
    · have hx1 : (2 * xa + 1) ^ 2 + (2 * xa + 1) * (2 * xb - 2) + 2 * (2 * xb - 2) ^ 2 = 1 := by
        linarith
      rcases int_qf_eq_one hx1 with ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩
      · have : xa = 0 := by omega
        have : xb = 1 := by omega
        subst_vars; exact Or.inr (Or.inr (Or.inl rfl))
      · omega
  · have hy : (ya = 0 ∧ yb = 0) ∨ (ya = 0 ∧ yb = 1) := by omega
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hx2 : (2 * xa - 1) ^ 2 + (2 * xa - 1) * (2 * xb + 1) + 2 * (2 * xb + 1) ^ 2 = 2 := by
        linarith
      rcases int_qf_eq_two hx2 with ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩
      · omega
      · omega
      · have : xa = 0 := by omega
        have : xb = 0 := by omega
        subst_vars; exact Or.inr (Or.inl rfl)
      · omega
    · have hx1 : (2 * xa - 1) ^ 2 + (2 * xa - 1) * (2 * xb + 2) + 2 * (2 * xb + 2) ^ 2 = 1 := by
        linarith
      rcases int_qf_eq_one hx1 with ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩
      · omega
      · have : xa = 0 := by omega
        have : xb = -1 := by omega
        subst_vars; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · have hy : ya = 0 ∧ yb = -1 := by omega
    rcases hy with ⟨rfl, rfl⟩
    have hx1 : (2 * xa + 3) ^ 2 + (2 * xa + 3) * (2 * xb - 2) + 2 * (2 * xb - 2) ^ 2 = 1 := by
      linarith
    rcases int_qf_eq_one hx1 with ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩
    · omega
    · have : xa = -2 := by omega
      have : xb = 1 := by omega
      subst_vars; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · have hy : (ya = 0 ∧ yb = 0) ∨ (ya = 2 ∧ yb = 0) ∨ (ya = 0 ∧ yb = -1) ∨
        (ya = 2 ∧ yb = -1) := by omega
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hx0 : (2 * xa + 1) ^ 2 + (2 * xa + 1) * (2 * xb + 1) + 2 * (2 * xb + 1) ^ 2 = 0 := by
        linarith
      have := int_qf_eq_zero hx0; omega
    · linarith
    · linarith
    · linarith
  · have hy : (ya = 0 ∧ yb = 0) ∨ (ya = -2 ∧ yb = 0) ∨ (ya = 0 ∧ yb = 1) ∨
        (ya = -2 ∧ yb = 1) := by omega
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hx0 : (2 * xa - 1) ^ 2 + (2 * xa - 1) * (2 * xb - 1) + 2 * (2 * xb - 1) ^ 2 = 0 := by
        linarith
      have := int_qf_eq_zero hx0; omega
    · linarith
    · linarith
    · linarith
  · have hy : ya = 0 ∧ yb = 1 := by omega
    rcases hy with ⟨rfl, rfl⟩
    have hx1 : (2 * xa - 3) ^ 2 + (2 * xa - 3) * (2 * xb + 2) + 2 * (2 * xb + 2) ^ 2 = 1 := by
      linarith
    rcases int_qf_eq_one hx1 with ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩
    · have : xa = 2 := by omega
      have : xb = -1 := by omega
      subst_vars; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · omega

private lemma redGL_inj : Function.Injective redGL := by
  rw [injective_iff_map_eq_one]
  intro A hA
  have hH : adjZw A.1.val * Hmat * A.1.val = Hmat := A.2.1
  have hdet : Matrix.det A.1.val = 1 := A.2.2
  have hred : ∀ i j : Fin 3, zwRed (A.1.val i j) = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j :=
    fun i j => congrArg (fun X : GL (Fin 3) (ZMod 2) => X.val i j) hA
  set c0 : Fin 3 → Zw := fun r => A.1.val r 0
  set c1 : Fin 3 → Zw := fun r => A.1.val r 1
  set c2 : Fin 3 → Zw := fun r => A.1.val r 2
  have hq0 : (ipZw c0 c0).a = 2 := by rw [ipZw_eq_mul, hH]; rfl
  have hq1 : (ipZw c1 c1).a = 2 := by rw [ipZw_eq_mul, hH]; rfl
  have hq2 : (ipZw c2 c2).a = 2 := by rw [ipZw_eq_mul, hH]; rfl
  have h01 : ipZw c0 c1 = ⟨1, 0⟩ := by rw [ipZw_eq_mul, hH]; rfl
  have h02 : ipZw c0 c2 = ⟨1, -1⟩ := by rw [ipZw_eq_mul, hH]; rfl
  have h12 : ipZw c1 c2 = ⟨1, 0⟩ := by rw [ipZw_eq_mul, hH]; rfl
  have h1_00 : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 0 = 1 := rfl
  have h1_11 : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 1 1 = 1 := rfl
  have h1_22 : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 2 2 = 1 := rfl
  have h1_10 : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 1 0 = 0 := rfl
  have h1_20 : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 2 0 = 0 := rfl
  have h1_01 : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 1 = 0 := rfl
  have h1_21 : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 2 1 = 0 := rfl
  have h1_02 : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 2 = 0 := rfl
  have h1_12 : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 1 2 = 0 := rfl
  have hc0 := col_e0_cases hq0
    ((zwRed_eq_one_iff _).mp ((hred 0 0).trans h1_00))
    ((zwRed_eq_zero_iff _).mp ((hred 1 0).trans h1_10))
    ((zwRed_eq_zero_iff _).mp ((hred 2 0).trans h1_20))
  have hc1 := col_e1_cases hq1
    ((zwRed_eq_zero_iff _).mp ((hred 0 1).trans h1_01))
    ((zwRed_eq_one_iff _).mp ((hred 1 1).trans h1_11))
    ((zwRed_eq_zero_iff _).mp ((hred 2 1).trans h1_21))
  have hc2 := col_e2_cases hq2
    ((zwRed_eq_zero_iff _).mp ((hred 0 2).trans h1_02))
    ((zwRed_eq_zero_iff _).mp ((hred 1 2).trans h1_12))
    ((zwRed_eq_one_iff _).mp ((hred 2 2).trans h1_22))
  have hAmat : A.1.val = Matrix.of fun i j =>
      match j with | 0 => c0 i | 1 => c1 i | 2 => c2 i := by
    ext i j; fin_cases j <;> rfl
  rcases hc0 with hc0 | hc0 | hc0 | hc0 | hc0 | hc0 <;>
    rcases hc2 with hc2 | hc2 | hc2 | hc2 | hc2 | hc2
  all_goals
    rw [hc0, hc2] at h02
    first
    | (exfalso; have ht := congrArg Zw.a h02; cases ht; done)
    | (exfalso; have ht := congrArg Zw.b h02; cases ht; done)
    | (rcases hc1 with hc1 | hc1 | hc1 | hc1 | hc1 | hc1 <;>
        (rw [hc0, hc1] at h01; rw [hc1, hc2] at h12;
         first
         | (exfalso; have ht := congrArg Zw.a h01; cases ht; done)
         | (exfalso; have ht := congrArg Zw.b h01; cases ht; done)
         | (exfalso; have ht := congrArg Zw.a h12; cases ht; done)
         | (exfalso; have ht := congrArg Zw.b h12; cases ht; done)
         | (apply Subtype.ext; apply Units.ext;
            change A.1.val = (1 : Matrix (Fin 3) (Fin 3) Zw);
            rw [hAmat, hc0, hc1, hc2]; ext i j; fin_cases i <;> fin_cases j <;> rfl)
         | (exfalso; rw [hAmat, hc0, hc1, hc2] at hdet;
            have ht := congrArg Zw.a hdet; cases ht)))

private def matE12 : Matrix (Fin 3) (Fin 3) Zw :=
  ![![⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨-2, 1⟩, ⟨-1, 0⟩]]

private def matE23 : Matrix (Fin 3) (Fin 3) Zw :=
  ![![⟨1, 1⟩, ⟨0, 0⟩, ⟨2, -1⟩], ![⟨-2, 0⟩, ⟨-1, 0⟩, ⟨-1, 1⟩], ![⟨2, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩]]

private def matE13 : Matrix (Fin 3) (Fin 3) Zw :=
  ![![⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, 1⟩], ![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩]]

private def matE21 : Matrix (Fin 3) (Fin 3) Zw :=
  ![![⟨-1, -1⟩, ⟨0, 0⟩, ⟨-2, 1⟩], ![⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩], ![⟨-2, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩]]

private def matE32 : Matrix (Fin 3) (Fin 3) Zw :=
  ![![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩], ![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩]]

private def matE31 : Matrix (Fin 3) (Fin 3) Zw :=
  ![![⟨-1, 1⟩, ⟨-2, 1⟩, ⟨0, 0⟩], ![⟨0, -1⟩, ⟨1, -1⟩, ⟨0, 0⟩], ![⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩]]

private def gE12 : AutH := mkAutH matE12
  (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  (by rw [Matrix.det_fin_three]; rfl)

private def gE23 : AutH := mkAutH matE23
  (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  (by rw [Matrix.det_fin_three]; rfl)

private def gE13 : AutH := mkAutH matE13
  (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  (by rw [Matrix.det_fin_three]; rfl)

private def gE21 : AutH := mkAutH matE21
  (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  (by rw [Matrix.det_fin_three]; rfl)

private def gE32 : AutH := mkAutH matE32
  (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  (by rw [Matrix.det_fin_three]; rfl)

private def gE31 : AutH := mkAutH matE31
  (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  (by rw [Matrix.det_fin_three]; rfl)

private def mkGL2 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) (h : M * M = 1) : GL (Fin 3) (ZMod 2) :=
  ⟨M, M, h, h⟩

private def fE12 : GL (Fin 3) (ZMod 2) := mkGL2 ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]]
  (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
private def fE23 : GL (Fin 3) (ZMod 2) := mkGL2 ![![1, 0, 0], ![0, 1, 1], ![0, 0, 1]]
  (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
private def fE13 : GL (Fin 3) (ZMod 2) := mkGL2 ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1]]
  (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
private def fE21 : GL (Fin 3) (ZMod 2) := mkGL2 ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]]
  (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
private def fE32 : GL (Fin 3) (ZMod 2) := mkGL2 ![![1, 0, 0], ![0, 1, 0], ![0, 1, 1]]
  (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
private def fE31 : GL (Fin 3) (ZMod 2) := mkGL2 ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]]
  (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

private lemma redGL_gE12 : redGL gE12 = fE12 := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma redGL_gE23 : redGL gE23 = fE23 := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma redGL_gE13 : redGL gE13 = fE13 := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma redGL_gE21 : redGL gE21 = fE21 := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma redGL_gE32 : redGL gE32 = fE32 := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma redGL_gE31 : redGL gE31 = fE31 := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mem_range_redGL_of_mul_left {x y : GL (Fin 3) (ZMod 2)}
    (hx : x ∈ redGL.range) (hxy : x * y ∈ redGL.range) : y ∈ redGL.range := by
  have := redGL.range.mul_mem (redGL.range.inv_mem hx) hxy
  rwa [inv_mul_cancel_left] at this

private lemma ut_mem_range_redGL (A : GL (Fin 3) (ZMod 2))
    (h00 : A.val 0 0 = 1) (h10 : A.val 1 0 = 0) (h20 : A.val 2 0 = 0)
    (h11 : A.val 1 1 = 1) (h21 : A.val 2 1 = 0) (h22 : A.val 2 2 = 1) :
    A ∈ redGL.range := by
  have h12 : fE12 ∈ redGL.range := ⟨gE12, redGL_gE12⟩
  have h23 : fE23 ∈ redGL.range := ⟨gE23, redGL_gE23⟩
  have h13 : fE13 ∈ redGL.range := ⟨gE13, redGL_gE13⟩
  have hM : ∀ B : GL (Fin 3) (ZMod 2),
      A.val 0 1 = B.val 0 1 → A.val 0 2 = B.val 0 2 → A.val 1 2 = B.val 1 2 →
      B.val 0 0 = 1 → B.val 1 0 = 0 → B.val 2 0 = 0 →
      B.val 1 1 = 1 → B.val 2 1 = 0 → B.val 2 2 = 1 → A = B := by
    intro B e01 e02 e12 b00 b10 b20 b11 b21 b22
    apply Units.ext; ext i j
    fin_cases i <;> fin_cases j
    · exact h00.trans b00.symm
    · exact e01
    · exact e02
    · exact h10.trans b10.symm
    · exact h11.trans b11.symm
    · exact e12
    · exact h20.trans b20.symm
    · exact h21.trans b21.symm
    · exact h22.trans b22.symm
  rcases zmod2_cases (A.val 0 1) with h01 | h01 <;>
    rcases zmod2_cases (A.val 0 2) with h02 | h02 <;>
    rcases zmod2_cases (A.val 1 2) with h12' | h12'
  · rw [hM 1 h01 h02 h12' rfl rfl rfl rfl rfl rfl]; exact redGL.range.one_mem
  · rw [hM fE23 h01 h02 h12' rfl rfl rfl rfl rfl rfl]; exact h23
  · rw [hM fE13 h01 h02 h12' rfl rfl rfl rfl rfl rfl]; exact h13
  · rw [hM (fE13 * fE23) h01 h02 h12' rfl rfl rfl rfl rfl rfl]
    exact redGL.range.mul_mem h13 h23
  · rw [hM fE12 h01 h02 h12' rfl rfl rfl rfl rfl rfl]; exact h12
  · rw [hM (fE23 * fE12) h01 h02 h12' rfl rfl rfl rfl rfl rfl]
    exact redGL.range.mul_mem h23 h12
  · rw [hM (fE13 * fE12) h01 h02 h12' rfl rfl rfl rfl rfl rfl]
    exact redGL.range.mul_mem h13 h12
  · rw [hM (fE12 * fE23) h01 h02 h12' rfl rfl rfl rfl rfl rfl]
    exact redGL.range.mul_mem h12 h23

private lemma redGL_surj : Function.Surjective redGL := by
  have h12 : fE12 ∈ redGL.range := ⟨gE12, redGL_gE12⟩
  have h23 : fE23 ∈ redGL.range := ⟨gE23, redGL_gE23⟩
  have h13 : fE13 ∈ redGL.range := ⟨gE13, redGL_gE13⟩
  have h21 : fE21 ∈ redGL.range := ⟨gE21, redGL_gE21⟩
  have h32 : fE32 ∈ redGL.range := ⟨gE32, redGL_gE32⟩
  have h31 : fE31 ∈ redGL.range := ⟨gE31, redGL_gE31⟩
  let fS01 := mkGL2 ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  let fS12 := mkGL2 ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  let fS02 := mkGL2 ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have hS01 : fS01 ∈ redGL.range := by
    have heq : fE12 * fE21 * fE12 = fS01 := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [← heq]; exact redGL.range.mul_mem (redGL.range.mul_mem h12 h21) h12
  have hS12 : fS12 ∈ redGL.range := by
    have heq : fE23 * fE32 * fE23 = fS12 := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [← heq]; exact redGL.range.mul_mem (redGL.range.mul_mem h23 h32) h23
  have hS02 : fS02 ∈ redGL.range := by
    have heq : fE13 * fE31 * fE13 = fS02 := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [← heq]; exact redGL.range.mul_mem (redGL.range.mul_mem h13 h31) h13
  have hdet_ne : ∀ B : GL (Fin 3) (ZMod 2), Matrix.det B.val ≠ 0 := by
    intro B hz
    have h1 : Matrix.det B.val * Matrix.det (B⁻¹).val = 1 := by
      rw [← Matrix.det_mul]; exact congrArg Matrix.det B.mul_inv
    rw [hz, zero_mul] at h1; exact zero_ne_one h1
  have hstep : ∀ B : GL (Fin 3) (ZMod 2),
      B.val 0 0 = 1 → B.val 1 0 = 0 → B.val 2 0 = 0 → B.val 1 1 = 1 → B ∈ redGL.range := by
    intro B b00 b10 b20 b11
    rcases zmod2_cases (B.val 2 1) with b21 | b21
    · rcases zmod2_cases (B.val 2 2) with b22 | b22
      · exfalso; apply hdet_ne B
        rw [Matrix.det_fin_three, b00, b10, b20, b11, b21, b22]; ring
      · exact ut_mem_range_redGL B b00 b10 b20 b11 b21 b22
    · apply mem_range_redGL_of_mul_left h32
      have h00' : (fE32 * B).val 0 0 = 1 := by
        change (fE32.val * B.val) 0 0 = 1
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        change 1 * B.val 0 0 + 0 * B.val 1 0 + 0 * B.val 2 0 = 1; rw [b00]; ring
      have h10' : (fE32 * B).val 1 0 = 0 := by
        change (fE32.val * B.val) 1 0 = 0
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        change 0 * B.val 0 0 + 1 * B.val 1 0 + 0 * B.val 2 0 = 0; rw [b10]; ring
      have h20' : (fE32 * B).val 2 0 = 0 := by
        change (fE32.val * B.val) 2 0 = 0
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        change 0 * B.val 0 0 + 1 * B.val 1 0 + 1 * B.val 2 0 = 0; rw [b10, b20]; ring
      have h11' : (fE32 * B).val 1 1 = 1 := by
        change (fE32.val * B.val) 1 1 = 1
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        change 0 * B.val 0 1 + 1 * B.val 1 1 + 0 * B.val 2 1 = 1; rw [b11]; ring
      have h21' : (fE32 * B).val 2 1 = 0 := by
        change (fE32.val * B.val) 2 1 = 0
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        change 0 * B.val 0 1 + 1 * B.val 1 1 + 1 * B.val 2 1 = 0; rw [b11, b21]
        have : (0 : ZMod 2) * B.val 0 1 + 1 * 1 + 1 * 1 = (2 : ZMod 2) := by ring
        rw [this]; exact ZMod.natCast_self 2
      rcases zmod2_cases ((fE32 * B).val 2 2) with b22 | b22
      · exfalso; apply hdet_ne (fE32 * B)
        rw [Matrix.det_fin_three, h00', h10', h20', h11', h21', b22]; ring
      · exact ut_mem_range_redGL (fE32 * B) h00' h10' h20' h11' h21' b22
  have h_col0_done : ∀ A : GL (Fin 3) (ZMod 2),
      A.val 0 0 = 1 → A.val 1 0 = 0 → A.val 2 0 = 0 → A ∈ redGL.range := by
    intro A h00 h10 h20
    rcases zmod2_cases (A.val 1 1) with a11 | a11
    · rcases zmod2_cases (A.val 2 1) with a21 | a21
      · exfalso; apply hdet_ne A
        rw [Matrix.det_fin_three, h00, h10, h20, a11, a21]; ring
      · apply mem_range_redGL_of_mul_left hS12
        apply hstep
        · change (fS12.val * A.val) 0 0 = 1
          rw [Matrix.mul_apply, Fin.sum_univ_three]
          change 1 * A.val 0 0 + 0 * A.val 1 0 + 0 * A.val 2 0 = 1; rw [h00]; ring
        · change (fS12.val * A.val) 1 0 = 0
          rw [Matrix.mul_apply, Fin.sum_univ_three]
          change 0 * A.val 0 0 + 0 * A.val 1 0 + 1 * A.val 2 0 = 0; rw [h20]; ring
        · change (fS12.val * A.val) 2 0 = 0
          rw [Matrix.mul_apply, Fin.sum_univ_three]
          change 0 * A.val 0 0 + 1 * A.val 1 0 + 0 * A.val 2 0 = 0; rw [h10]; ring
        · change (fS12.val * A.val) 1 1 = 1
          rw [Matrix.mul_apply, Fin.sum_univ_three]
          change 0 * A.val 0 1 + 0 * A.val 1 1 + 1 * A.val 2 1 = 1; rw [a21]; ring
    · exact hstep A h00 h10 h20 a11
  have h_piv0 : ∀ A : GL (Fin 3) (ZMod 2), A.val 0 0 = 1 → A ∈ redGL.range := by
    intro A h00
    have hclear2 : ∀ B : GL (Fin 3) (ZMod 2),
        B.val 0 0 = 1 → B.val 1 0 = 0 → B ∈ redGL.range := by
      intro B b00 b10
      rcases zmod2_cases (B.val 2 0) with b20 | b20
      · exact h_col0_done B b00 b10 b20
      · apply mem_range_redGL_of_mul_left h31
        apply h_col0_done
        · change (fE31.val * B.val) 0 0 = 1
          rw [Matrix.mul_apply, Fin.sum_univ_three]
          change 1 * B.val 0 0 + 0 * B.val 1 0 + 0 * B.val 2 0 = 1; rw [b00]; ring
        · change (fE31.val * B.val) 1 0 = 0
          rw [Matrix.mul_apply, Fin.sum_univ_three]
          change 0 * B.val 0 0 + 1 * B.val 1 0 + 0 * B.val 2 0 = 0; rw [b10]; ring
        · change (fE31.val * B.val) 2 0 = 0
          rw [Matrix.mul_apply, Fin.sum_univ_three]
          change 1 * B.val 0 0 + 0 * B.val 1 0 + 1 * B.val 2 0 = 0; rw [b00, b20]
          have : (1 : ZMod 2) * 1 + 0 * B.val 1 0 + 1 * 1 = (2 : ZMod 2) := by ring
          rw [this]; exact ZMod.natCast_self 2
    rcases zmod2_cases (A.val 1 0) with a10 | a10
    · exact hclear2 A h00 a10
    · apply mem_range_redGL_of_mul_left h21
      apply hclear2
      · change (fE21.val * A.val) 0 0 = 1
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        change 1 * A.val 0 0 + 0 * A.val 1 0 + 0 * A.val 2 0 = 1; rw [h00]; ring
      · change (fE21.val * A.val) 1 0 = 0
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        change 1 * A.val 0 0 + 1 * A.val 1 0 + 0 * A.val 2 0 = 0; rw [h00, a10]
        have : (1 : ZMod 2) * 1 + 1 * 1 + 0 * A.val 2 0 = (2 : ZMod 2) := by ring
        rw [this]; exact ZMod.natCast_self 2
  intro A
  rcases zmod2_cases (A.val 0 0) with a00 | a00
  · rcases zmod2_cases (A.val 1 0) with a10 | a10
    · rcases zmod2_cases (A.val 2 0) with a20 | a20
      · exfalso
        have h1 : Matrix.det A.val * Matrix.det (A⁻¹).val = 1 := by
          rw [← Matrix.det_mul]; exact congrArg Matrix.det A.mul_inv
        have hz : Matrix.det A.val = 0 := by
          rw [Matrix.det_fin_three, a00, a10, a20]; ring
        rw [hz, zero_mul] at h1; exact zero_ne_one h1
      · exact mem_range_redGL_of_mul_left hS02 (h_piv0 _ (by
          change (fS02.val * A.val) 0 0 = 1
          rw [Matrix.mul_apply, Fin.sum_univ_three]
          change 0 * A.val 0 0 + 0 * A.val 1 0 + 1 * A.val 2 0 = 1; rw [a20]; ring))
    · exact mem_range_redGL_of_mul_left hS01 (h_piv0 _ (by
        change (fS01.val * A.val) 0 0 = 1
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        change 0 * A.val 0 0 + 1 * A.val 1 0 + 0 * A.val 2 0 = 1; rw [a10]; ring))
  · exact h_piv0 A a00

private noncomputable def sigmaZw : GL (Fin 3) (ZMod 2) ≃* AutH :=
  (MulEquiv.ofBijective redGL ⟨redGL_inj, redGL_surj⟩).symm

private noncomputable def sigma (g : GL (Fin 3) (ZMod 2)) : GL (Fin 3) ℂ :=
  Matrix.GeneralLinearGroup.map zwToC (sigmaZw g).1

private lemma sigma_mul (g h : GL (Fin 3) (ZMod 2)) : sigma (g * h) = sigma g * sigma h := by
  unfold sigma; rw [map_mul, Subgroup.coe_mul, map_mul]

private lemma sigma_one : sigma 1 = 1 := by
  unfold sigma; simp

private lemma sigma_act (g : GL (Fin 3) (ZMod 2)) (v : Fin 3 → ℂ) :
    (sigma g).val.mulVec v = ((sigmaZw g).1.val.map zwToC).mulVec v := rfl

private lemma sigma_unitary (g : GL (Fin 3) (ZMod 2)) (u v : Fin 3 → ℂ) :
    ipC ((sigma g).val.mulVec u) ((sigma g).val.mulVec v) = ipC u v :=
  ipC_mulVec (sigmaZw g).1.val (sigmaZw g).2.1 u v

private lemma sigmaZw_eq_of_red {g : GL (Fin 3) (ZMod 2)} {M : AutH} (h : redGL M = g) :
    sigmaZw g = M := by
  apply redGL_inj
  have h1 : redGL (sigmaZw g) = g :=
    (MulEquiv.ofBijective redGL ⟨redGL_inj, redGL_surj⟩).apply_symm_apply g
  exact h1.trans h.symm

private lemma sigma_fE12 : (sigma fE12).val = matE12.map zwToC := by
  change (sigmaZw fE12).1.val.map zwToC = matE12.map zwToC
  rw [sigmaZw_eq_of_red redGL_gE12]; rfl
private lemma sigma_fE23 : (sigma fE23).val = matE23.map zwToC := by
  change (sigmaZw fE23).1.val.map zwToC = matE23.map zwToC
  rw [sigmaZw_eq_of_red redGL_gE23]; rfl
private lemma sigma_fE13 : (sigma fE13).val = matE13.map zwToC := by
  change (sigmaZw fE13).1.val.map zwToC = matE13.map zwToC
  rw [sigmaZw_eq_of_red redGL_gE13]; rfl
private lemma sigma_fE21 : (sigma fE21).val = matE21.map zwToC := by
  change (sigmaZw fE21).1.val.map zwToC = matE21.map zwToC
  rw [sigmaZw_eq_of_red redGL_gE21]; rfl
private lemma sigma_fE32 : (sigma fE32).val = matE32.map zwToC := by
  change (sigmaZw fE32).1.val.map zwToC = matE32.map zwToC
  rw [sigmaZw_eq_of_red redGL_gE32]; rfl
private lemma sigma_fE31 : (sigma fE31).val = matE31.map zwToC := by
  change (sigmaZw fE31).1.val.map zwToC = matE31.map zwToC
  rw [sigmaZw_eq_of_red redGL_gE31]; rfl

private lemma sigma_mulVec_fE12 (v : Fin 3 → ℂ) :
    (sigma fE12).val.mulVec v =
      ![-v 0 + (-1 - omegaC) * v 1, v 1, (-2 + omegaC) * v 1 - v 2] := by
  rw [sigma_fE12]; ext i; fin_cases i <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change zwToC ⟨-1, 0⟩ * v 0 + zwToC ⟨-1, -1⟩ * v 1 + zwToC ⟨0, 0⟩ * v 2 = _
    simp only [zwToC_mk]; push_cast; ring
  · change zwToC ⟨0, 0⟩ * v 0 + zwToC ⟨1, 0⟩ * v 1 + zwToC ⟨0, 0⟩ * v 2 = _
    simp only [zwToC_mk]; push_cast; ring
  · change zwToC ⟨0, 0⟩ * v 0 + zwToC ⟨-2, 1⟩ * v 1 + zwToC ⟨-1, 0⟩ * v 2 = _
    simp only [zwToC_mk]; push_cast; ring

private lemma sigma_mulVec_fE32 (v : Fin 3 → ℂ) :
    (sigma fE32).val.mulVec v = ![-v 0, -v 1, omegaC * v 0 + v 1 + v 2] := by
  rw [sigma_fE32]; ext i; fin_cases i <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change zwToC ⟨-1, 0⟩ * v 0 + zwToC ⟨0, 0⟩ * v 1 + zwToC ⟨0, 0⟩ * v 2 = _
    simp only [zwToC_mk]; push_cast; ring
  · change zwToC ⟨0, 0⟩ * v 0 + zwToC ⟨-1, 0⟩ * v 1 + zwToC ⟨0, 0⟩ * v 2 = _
    simp only [zwToC_mk]; push_cast; ring
  · change zwToC ⟨0, 1⟩ * v 0 + zwToC ⟨1, 0⟩ * v 1 + zwToC ⟨1, 0⟩ * v 2 = _
    simp only [zwToC_mk]; push_cast; ring

private lemma sigma_mulVec_fE13 (v : Fin 3 → ℂ) :
    (sigma fE13).val.mulVec v =
      ![-v 0 + omegaC * v 1 + (-1 + omegaC) * v 2, -v 1, (2 - omegaC) * v 1 + v 2] := by
  rw [sigma_fE13]; ext i; fin_cases i <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change zwToC ⟨-1, 0⟩ * v 0 + zwToC ⟨0, 1⟩ * v 1 + zwToC ⟨-1, 1⟩ * v 2 = _
    simp only [zwToC_mk]; push_cast; ring
  · change zwToC ⟨0, 0⟩ * v 0 + zwToC ⟨-1, 0⟩ * v 1 + zwToC ⟨0, 0⟩ * v 2 = _
    simp only [zwToC_mk]; push_cast; ring
  · change zwToC ⟨0, 0⟩ * v 0 + zwToC ⟨2, -1⟩ * v 1 + zwToC ⟨1, 0⟩ * v 2 = _
    simp only [zwToC_mk]; push_cast; ring

private lemma sigma_mulVec_fE23 (v : Fin 3 → ℂ) :
    (sigma fE23).val.mulVec v =
      ![(1 + omegaC) * v 0 + (2 - omegaC) * v 2,
        -2 * v 0 - v 1 + (-1 + omegaC) * v 2,
        (2 - omegaC) * v 0 + (-1 - omegaC) * v 2] := by
  rw [sigma_fE23]; ext i; fin_cases i <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change zwToC ⟨1, 1⟩ * v 0 + zwToC ⟨0, 0⟩ * v 1 + zwToC ⟨2, -1⟩ * v 2 = _
    simp only [zwToC_mk]; push_cast; ring
  · change zwToC ⟨-2, 0⟩ * v 0 + zwToC ⟨-1, 0⟩ * v 1 + zwToC ⟨-1, 1⟩ * v 2 = _
    simp only [zwToC_mk]; push_cast; ring
  · change zwToC ⟨2, -1⟩ * v 0 + zwToC ⟨0, 0⟩ * v 1 + zwToC ⟨-1, -1⟩ * v 2 = _
    simp only [zwToC_mk]; push_cast; ring

private lemma sigma_mulVec_fE21 (v : Fin 3 → ℂ) :
    (sigma fE21).val.mulVec v =
      ![(-1 - omegaC) * v 0 + (-2 + omegaC) * v 2,
        v 0 - v 1 - omegaC * v 2,
        (-2 + omegaC) * v 0 + (1 + omegaC) * v 2] := by
  rw [sigma_fE21]; ext i; fin_cases i <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change zwToC ⟨-1, -1⟩ * v 0 + zwToC ⟨0, 0⟩ * v 1 + zwToC ⟨-2, 1⟩ * v 2 = _
    simp only [zwToC_mk]; push_cast; ring
  · change zwToC ⟨1, 0⟩ * v 0 + zwToC ⟨-1, 0⟩ * v 1 + zwToC ⟨0, -1⟩ * v 2 = _
    simp only [zwToC_mk]; push_cast; ring
  · change zwToC ⟨-2, 1⟩ * v 0 + zwToC ⟨0, 0⟩ * v 1 + zwToC ⟨1, 1⟩ * v 2 = _
    simp only [zwToC_mk]; push_cast; ring

private lemma sigma_mulVec_fE31 (v : Fin 3 → ℂ) :
    (sigma fE31).val.mulVec v =
      ![(-1 + omegaC) * v 0 + (-2 + omegaC) * v 1,
        -omegaC * v 0 + (1 - omegaC) * v 1,
        v 0 + omegaC * v 1 - v 2] := by
  rw [sigma_fE31]; ext i; fin_cases i <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change zwToC ⟨-1, 1⟩ * v 0 + zwToC ⟨-2, 1⟩ * v 1 + zwToC ⟨0, 0⟩ * v 2 = _
    simp only [zwToC_mk]; push_cast; ring
  · change zwToC ⟨0, -1⟩ * v 0 + zwToC ⟨1, -1⟩ * v 1 + zwToC ⟨0, 0⟩ * v 2 = _
    simp only [zwToC_mk]; push_cast; ring
  · change zwToC ⟨1, 0⟩ * v 0 + zwToC ⟨0, 1⟩ * v 1 + zwToC ⟨-1, 0⟩ * v 2 = _
    simp only [zwToC_mk]; push_cast; ring

private lemma omegaC_ne_one : omegaC ≠ 1 := by
  intro h
  have h1 := congrArg Complex.im h
  unfold omegaC at h1
  have hs : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : (((1 : ℂ) + Complex.I * Real.sqrt 7) / 2).im = Real.sqrt 7 / 2 := by
    simp [Complex.div_ofNat_im]
  rw [h2, Complex.one_im] at h1
  linarith

private lemma sigma_no_fix_N12 {v : Fin 3 → ℂ}
    (h12 : (sigma fE12).val.mulVec v = v) (h13 : (sigma fE13).val.mulVec v = v) : v = 0 := by
  rw [sigma_mulVec_fE12] at h12
  rw [sigma_mulVec_fE13] at h13
  have e0 : -v 0 + (-1 - omegaC) * v 1 = v 0 := congrFun h12 0
  have e2 : (-2 + omegaC) * v 1 - v 2 = v 2 := congrFun h12 2
  have f1 : -v 1 = v 1 := congrFun h13 1
  have hv1 : v 1 = 0 := by linear_combination -(1 / 2 : ℂ) * f1
  have hv0 : v 0 = 0 := by rw [hv1] at e0; linear_combination -(1 / 2 : ℂ) * e0
  have hv2 : v 2 = 0 := by rw [hv1] at e2; linear_combination -(1 / 2 : ℂ) * e2
  ext i; fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2

private lemma sigma_no_fix_N21 {v : Fin 3 → ℂ}
    (h23 : (sigma fE23).val.mulVec v = v) (h13 : (sigma fE13).val.mulVec v = v) : v = 0 := by
  rw [sigma_mulVec_fE23] at h23
  rw [sigma_mulVec_fE13] at h13
  have f0 : -v 0 + omegaC * v 1 + (-1 + omegaC) * v 2 = v 0 := congrFun h13 0
  have f1 : -v 1 = v 1 := congrFun h13 1
  have g0 : (1 + omegaC) * v 0 + (2 - omegaC) * v 2 = v 0 := congrFun h23 0
  have hv1 : v 1 = 0 := by linear_combination -(1 / 2 : ℂ) * f1
  rw [hv1] at f0
  have hc : (2 : ℂ) * (1 - omegaC) * v 2 = 0 := by
    linear_combination omegaC * f0 + 2 * g0 - v 2 * omegaC_sq
  have hne : (2 : ℂ) * (1 - omegaC) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr omegaC_ne_one.symm)
  have hv2 : v 2 = 0 := (mul_eq_zero.mp hc).resolve_left hne
  have hv0 : v 0 = 0 := by rw [hv2] at f0; linear_combination -(1 / 2 : ℂ) * f0
  ext i; fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2

private lemma sigma_no_fix_N21_opp {v : Fin 3 → ℂ}
    (h32 : (sigma fE32).val.mulVec v = v) (h31 : (sigma fE31).val.mulVec v = v) : v = 0 := by
  rw [sigma_mulVec_fE32] at h32
  rw [sigma_mulVec_fE31] at h31
  have e0 : -v 0 = v 0 := congrFun h32 0
  have e1 : -v 1 = v 1 := congrFun h32 1
  have f2 : v 0 + omegaC * v 1 - v 2 = v 2 := congrFun h31 2
  have hv0 : v 0 = 0 := by linear_combination -(1 / 2 : ℂ) * e0
  have hv1 : v 1 = 0 := by linear_combination -(1 / 2 : ℂ) * e1
  have hv2 : v 2 = 0 := by rw [hv0, hv1] at f2; linear_combination -(1 / 2 : ℂ) * f2
  ext i; fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2

private lemma sigma_no_fix_N12_opp {v : Fin 3 → ℂ}
    (h21 : (sigma fE21).val.mulVec v = v) (h31 : (sigma fE31).val.mulVec v = v) : v = 0 := by
  rw [sigma_mulVec_fE21] at h21
  rw [sigma_mulVec_fE31] at h31
  have e1 : v 0 - v 1 - omegaC * v 2 = v 1 := congrFun h21 1
  have f0 : (-1 + omegaC) * v 0 + (-2 + omegaC) * v 1 = v 0 := congrFun h31 0
  have f2 : v 0 + omegaC * v 1 - v 2 = v 2 := congrFun h31 2
  have h01 : v 0 + v 1 = 0 := by
    have : (omegaC - 2) * (v 0 + v 1) = 0 := by linear_combination f0
    have hne : omegaC - 2 ≠ 0 := by
      intro h; have hi := congrArg Complex.im h; unfold omegaC at hi
      have hs : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
      have h2 : (((1 : ℂ) + Complex.I * Real.sqrt 7) / 2 - 2).im = Real.sqrt 7 / 2 := by
        simp [Complex.div_ofNat_im]
      rw [h2, Complex.zero_im] at hi; linarith
    exact (mul_eq_zero.mp this).resolve_left hne
  have hv1_eq : v 1 = -v 0 := by linear_combination h01
  rw [hv1_eq] at e1 f2
  have hv0 : v 0 = 0 := by
    linear_combination (1 / 2 : ℂ) * e1 - (1 / 4 : ℂ) * omegaC * f2 - (1 / 4 : ℂ) * v 0 * omegaC_sq
  have hv1 : v 1 = 0 := by rw [hv0] at hv1_eq; simpa using hv1_eq
  have hv2 : v 2 = 0 := by rw [hv0] at f2; linear_combination -(1 / 2 : ℂ) * f2
  ext i; fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2

private lemma sigma_no_common_eig {v : Fin 3 → ℂ} (hv : v ≠ 0)
    {c1 c2 c3 : ℂ}
    (h1 : (sigma fE12).val.mulVec v = c1 • v)
    (h2 : (sigma fE32).val.mulVec v = c2 • v)
    (h3 : (sigma fE23).val.mulVec v = c3 • v) : False := by
  have hc_sq : ∀ {g : GL (Fin 3) (ZMod 2)} {c : ℂ}, g * g = 1 →
      (sigma g).val.mulVec v = c • v → c = 1 ∨ c = -1 := by
    intro g c hg he
    have hmul : (sigma g).val.mulVec ((sigma g).val.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec]; change (sigma g * sigma g).val.mulVec v = v
      rw [← sigma_mul, hg, sigma_one]; simp
    rw [he, Matrix.mulVec_smul, he, smul_smul] at hmul
    have h0 : (c * c - 1) • v = 0 := by rw [sub_smul, one_smul, hmul, sub_self]
    rcases smul_eq_zero.mp h0 with hcc | hvv
    · have : (c - 1) * (c + 1) = 0 := by linear_combination hcc
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (by linear_combination h)
      · exact Or.inr (by linear_combination h)
    · exact (hv hvv).elim
  have hsq12 : fE12 * fE12 = 1 := by apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hsq32 : fE32 * fE32 = 1 := by apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hsq23 : fE23 * fE23 = 1 := by apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hc3 := hc_sq hsq23 h3
  rcases hc_sq hsq12 h1 with rfl | rfl <;> rcases hc_sq hsq32 h2 with rfl | rfl
  · rw [sigma_mulVec_fE12, one_smul] at h1
    rw [sigma_mulVec_fE32, one_smul] at h2
    have e0 : -v 0 = v 0 := congrFun h2 0
    have e1 : -v 1 = v 1 := congrFun h2 1
    have f2 : (-2 + omegaC) * v 1 - v 2 = v 2 := congrFun h1 2
    have hv0 : v 0 = 0 := by linear_combination -(1 / 2 : ℂ) * e0
    have hv1 : v 1 = 0 := by linear_combination -(1 / 2 : ℂ) * e1
    have hv2 : v 2 = 0 := by rw [hv1] at f2; linear_combination -(1 / 2 : ℂ) * f2
    apply hv; ext i; fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2
  · rw [sigma_mulVec_fE12, one_smul] at h1
    rw [sigma_mulVec_fE23] at h3
    have f0 : -v 0 + (-1 - omegaC) * v 1 = v 0 := congrFun h1 0
    have f2 : (-2 + omegaC) * v 1 - v 2 = v 2 := congrFun h1 2
    have g1 : -2 * v 0 - v 1 + (-1 + omegaC) * v 2 = c3 * v 1 := congrFun h3 1
    have hx : 2 * v 0 = (-1 - omegaC) * v 1 := by linear_combination -f0
    have hz : 2 * v 2 = (-2 + omegaC) * v 1 := by linear_combination -f2
    have hmid : 2 * (c3 * v 1) = 0 := by
      linear_combination -2 * g1 - 2 * hx + (-1 + omegaC) * hz + v 1 * omegaC_sq
    have hv1 : v 1 = 0 := by
      rcases hc3 with rfl | rfl
      · linear_combination (1 / 2 : ℂ) * hmid
      · linear_combination -(1 / 2 : ℂ) * hmid
    have hv0 : v 0 = 0 := by rw [hv1] at hx; linear_combination (1 / 2 : ℂ) * hx
    have hv2 : v 2 = 0 := by rw [hv1] at hz; linear_combination (1 / 2 : ℂ) * hz
    apply hv; ext i; fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2
  · rw [sigma_mulVec_fE32, one_smul] at h2
    rw [sigma_mulVec_fE23] at h3
    have e0 : -v 0 = v 0 := congrFun h2 0
    have e1 : -v 1 = v 1 := congrFun h2 1
    have g1 : -2 * v 0 - v 1 + (-1 + omegaC) * v 2 = c3 * v 1 := congrFun h3 1
    have hv0 : v 0 = 0 := by linear_combination -(1 / 2 : ℂ) * e0
    have hv1 : v 1 = 0 := by linear_combination -(1 / 2 : ℂ) * e1
    rw [hv0, hv1] at g1
    have hv2 : v 2 = 0 := by
      have : (omegaC - 1) * v 2 = 0 := by linear_combination g1
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr omegaC_ne_one)
    apply hv; ext i; fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2
  · rw [sigma_mulVec_fE12] at h1
    rw [sigma_mulVec_fE32] at h2
    rw [sigma_mulVec_fE23] at h3
    have f1 : v 1 = (-1 : ℂ) * v 1 := congrFun h1 1
    have e2 : omegaC * v 0 + v 1 + v 2 = (-1 : ℂ) * v 2 := congrFun h2 2
    have g1 : -2 * v 0 - v 1 + (-1 + omegaC) * v 2 = c3 * v 1 := congrFun h3 1
    have hv1 : v 1 = 0 := by linear_combination (1 / 2 : ℂ) * f1
    rw [hv1] at e2 g1
    have hxz : 2 * v 2 = -omegaC * v 0 := by linear_combination e2
    have hmid : (2 : ℂ) * v 0 = 0 := by
      linear_combination -2 * g1 + (-1 + omegaC) * hxz - v 0 * omegaC_sq
    have hv0 : v 0 = 0 := by linear_combination (1 / 2 : ℂ) * hmid
    have hv2 : v 2 = 0 := by rw [hv0] at hxz; linear_combination (1 / 2 : ℂ) * hxz
    apply hv; ext i; fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2

private noncomputable def vecV1 : Fin 3 → ℂ := ![-1 - omegaC, 2, -2 + omegaC]
private noncomputable def vecV2 : Fin 3 → ℂ := ![-2 - omegaC, 2, -2 + omegaC]
private noncomputable def vecW : Fin 3 → ℂ := ![-1, 0, omegaC]

private lemma vecV1_ne_zero : vecV1 ≠ 0 := by
  intro h; have h1 : (2 : ℂ) = 0 := congrFun h 1; norm_num at h1

private lemma vecV2_ne_zero : vecV2 ≠ 0 := by
  intro h; have h1 : (2 : ℂ) = 0 := congrFun h 1; norm_num at h1

private lemma vecW_ne_zero : vecW ≠ 0 := by
  intro h; have h0 : (-1 : ℂ) = 0 := congrFun h 0; norm_num at h0

private lemma sigma_fE12_vecV1 : (sigma fE12).val.mulVec vecV1 = vecV1 := by
  rw [sigma_mulVec_fE12]; ext i; fin_cases i
  · change -(-1 - omegaC) + (-1 - omegaC) * 2 = -1 - omegaC; ring
  · change (2 : ℂ) = 2; rfl
  · change (-2 + omegaC) * 2 - (-2 + omegaC) = -2 + omegaC; ring

private lemma sigma_fE23_vecV2 : (sigma fE23).val.mulVec vecV2 = vecV2 := by
  rw [sigma_mulVec_fE23]; ext i; fin_cases i
  · change (1 + omegaC) * (-2 - omegaC) + (2 - omegaC) * (-2 + omegaC) = -2 - omegaC
    linear_combination -2 * omegaC_sq
  · change -2 * (-2 - omegaC) - 2 + (-1 + omegaC) * (-2 + omegaC) = 2
    linear_combination omegaC_sq
  · change (2 - omegaC) * (-2 - omegaC) + (-1 - omegaC) * (-2 + omegaC) = -2 + omegaC
    ring

private lemma sigma_fE12_vecW : (sigma fE12).val.mulVec vecW = -vecW := by
  rw [sigma_mulVec_fE12]; ext i; fin_cases i
  · change -(-1 : ℂ) + (-1 - omegaC) * 0 = -(-1); ring
  · change (0 : ℂ) = -(0 : ℂ); ring
  · change (-2 + omegaC) * 0 - omegaC = -omegaC; ring

private lemma sigma_fE23_vecW : (sigma fE23).val.mulVec vecW = -vecW := by
  rw [sigma_mulVec_fE23]; ext i; fin_cases i
  · change (1 + omegaC) * (-1) + (2 - omegaC) * omegaC = -(-1)
    linear_combination -omegaC_sq
  · change -2 * (-1) - 0 + (-1 + omegaC) * omegaC = -(0 : ℂ)
    linear_combination omegaC_sq
  · change (2 - omegaC) * (-1) + (-1 - omegaC) * omegaC = -omegaC
    linear_combination -omegaC_sq

private lemma sigma_fE13_vecW : (sigma fE13).val.mulVec vecW = vecW := by
  rw [sigma_mulVec_fE13]; ext i; fin_cases i
  · change -(-1) + omegaC * 0 + (-1 + omegaC) * omegaC = -1
    linear_combination omegaC_sq
  · change -(0 : ℂ) = 0; ring
  · change (2 - omegaC) * 0 + omegaC = omegaC; ring

private instance factPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma zmod2_unit_eq_one (u : (ZMod 2)ˣ) : u = 1 := by
  apply Units.ext
  rcases zmod2_cases u.val with h | h
  · exfalso; have := u.val_inv; rw [h, zero_mul] at this; exact zero_ne_one this
  · exact h

/-! ### Part 2: `ℚ_[2]` local field pair, reduction homomorphisms, and additive character `ψ₀` -/

private lemma range_algebraMap_padicInt :
    Set.range (algebraMap ℤ_[2] ℚ_[2]) = Metric.closedBall (0 : ℚ_[2]) 1 := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact PadicInt.norm_le_one a
  · intro hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact ⟨⟨x, hx⟩, rfl⟩

private lemma padic2_norm_add_le_max (a b : ℚ_[2]) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := by
  have h := IsUltrametricDist.dist_triangle_max a 0 (-b)
  simpa [dist_eq_norm, sub_neg_eq_add, norm_neg] using h

private lemma padic2_norm_sub_le_max (a b : ℚ_[2]) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]; simpa [norm_neg] using padic2_norm_add_le_max a (-b)

private lemma nonarchAddGroup_padic2 : NonarchimedeanAddGroup ℚ_[2] := by
  refine ⟨fun U hU => ?_⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨r, hr, hball⟩
  refine ⟨{
    carrier := Metric.ball (0 : ℚ_[2]) r
    isOpen' := Metric.isOpen_ball
    zero_mem' := Metric.mem_ball_self hr
    add_mem' := fun {a b} ha hb => by
      rw [Metric.mem_ball, dist_zero_right] at ha hb ⊢
      exact lt_of_le_of_lt (padic2_norm_add_le_max a b) (max_lt ha hb)
    neg_mem' := fun {a} ha => by
      rw [Metric.mem_ball, dist_zero_right] at ha ⊢
      rwa [norm_neg]
  }, hball⟩

private lemma pow_two_inv_lt (r : ℝ) (hr : 0 < r) : ∃ m : ℕ, ((2 : ℝ) ^ m)⁻¹ < r := by
  rcases exists_nat_gt r⁻¹ with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have hpow : (m : ℝ) < (2 : ℝ) ^ m := by
    exact_mod_cast Nat.lt_two_pow_self (n := m)
  have hgt : r⁻¹ < (2 : ℝ) ^ m := lt_trans hm hpow
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [inv_lt_comm₀ h2pos hr]
  exact hgt

private lemma padicInt_maxIdeal_pow (m : ℕ) :
    (IsLocalRing.maximalIdeal ℤ_[2] ^ m : Ideal ℤ_[2]) = Ideal.span {(2 : ℤ_[2]) ^ m} := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]
  norm_cast

private lemma padic2_nhds_zero_basis :
    ∀ U ∈ nhds (0 : ℚ_[2]), ∃ m : ℕ,
      algebraMap ℤ_[2] ℚ_[2] '' ((IsLocalRing.maximalIdeal ℤ_[2] ^ m : Ideal ℤ_[2]) : Set ℤ_[2])
        ⊆ U := by
  intro U hU
  rcases Metric.mem_nhds_iff.mp hU with ⟨r, hr, hball⟩
  rcases pow_two_inv_lt r hr with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  rw [SetLike.mem_coe, padicInt_maxIdeal_pow, Ideal.mem_span_singleton] at ha
  rcases ha with ⟨b, rfl⟩
  apply hball
  rw [Metric.mem_ball, dist_zero_right, map_mul, map_pow, norm_mul]
  have hp : ‖(algebraMap ℤ_[2] ℚ_[2] 2) ^ m‖ = ((2 : ℝ) ^ m)⁻¹ := by
    change ‖((2 : ℕ) : ℚ_[2]) ^ m‖ = _
    rw [Padic.norm_p_pow]
    simp [zpow_neg, zpow_natCast]
  have hb : ‖algebraMap ℤ_[2] ℚ_[2] b‖ ≤ 1 := PadicInt.norm_le_one b
  rw [hp]
  calc ((2 : ℝ) ^ m)⁻¹ * ‖algebraMap ℤ_[2] ℚ_[2] b‖
      ≤ ((2 : ℝ) ^ m)⁻¹ * 1 := by gcongr
    _ < r := by simpa using hm

private lemma padicInt_finite_residue : Finite (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]) := by
  have heq : RingHom.ker (PadicInt.toZMod (p := 2)) = IsLocalRing.maximalIdeal ℤ_[2] :=
    PadicInt.ker_toZMod
  let e : (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]) ≃+* ZMod 2 :=
    (Ideal.quotEquivOfEq heq.symm).trans
      (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective _))
  exact Finite.of_equiv (ZMod 2) e.toEquiv.symm

private lemma padicInt_isCompact_range : IsCompact (Set.range (algebraMap ℤ_[2] ℚ_[2])) := by
  rw [range_algebraMap_padicInt]; exact isCompact_closedBall 0 1

private lemma padicInt_isOpen_range : IsOpen (Set.range (algebraMap ℤ_[2] ℚ_[2])) := by
  rw [range_algebraMap_padicInt]
  exact IsUltrametricDist.isOpen_closedBall (0 : ℚ_[2]) one_ne_zero

/-! #### Valuation / integer helpers on `ℚ_[2]` -/

private lemma padic2_mem_int_iff (x : ℚ_[2]) :
    (∃ a : ℤ_[2], (a : ℚ_[2]) = x) ↔ ‖x‖ ≤ 1 := by
  constructor
  · rintro ⟨a, rfl⟩; exact PadicInt.norm_le_one a
  · intro h; exact ⟨⟨x, h⟩, rfl⟩

private lemma padic2_norm_two_zpow (e : ℤ) : ‖(2 : ℚ_[2]) ^ e‖ = (2 : ℝ) ^ (-e) := by
  have h : ‖((2 : ℕ) : ℚ_[2])‖ = (2 : ℝ)⁻¹ := Padic.norm_p
  rw [norm_zpow]
  norm_cast at h
  rw [h, inv_zpow, ← zpow_neg]

private lemma padic2_norm_eq_of_ne_zero {x : ℚ_[2]} (hx : x ≠ 0) :
    ‖x‖ = (2 : ℝ) ^ (-Padic.valuation x) := by
  simpa using Padic.norm_eq_zpow_neg_valuation hx

private lemma padic2_int_iff_val {x : ℚ_[2]} (hx : x ≠ 0) :
    ‖x‖ ≤ 1 ↔ 0 ≤ Padic.valuation x := by
  rw [padic2_norm_eq_of_ne_zero hx]
  have h1 : (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := by simp
  rw [h1, zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
  omega

private lemma padic2_mem_span_pow_iff (a : ℤ_[2]) (m : ℕ) :
    a ∈ (IsLocalRing.maximalIdeal ℤ_[2] ^ m : Ideal ℤ_[2]) ↔
      PadicInt.toZModPow m a = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, padicInt_maxIdeal_pow]
  norm_cast

private lemma padic2_norm_le_of_toZModPow_eq_zero (a : ℤ_[2]) (m : ℕ) :
    PadicInt.toZModPow m a = 0 ↔ ‖(a : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b, rfl⟩
    change ‖((2 : ℚ_[2]) ^ m) * (b : ℚ_[2])‖ ≤ _
    rw [norm_mul, norm_pow]
    have h2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
    rw [h2, inv_pow, ← zpow_natCast, ← zpow_neg]
    calc (2 : ℝ) ^ (-(m : ℤ)) * ‖(b : ℚ_[2])‖
        ≤ (2 : ℝ) ^ (-(m : ℤ)) * 1 := by gcongr; exact PadicInt.norm_le_one b
      _ = (2 : ℝ) ^ (-(m : ℤ)) := mul_one _
  · intro h
    have hq : ‖(a : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(m : ℤ))‖ ≤ 1 := by
      rw [norm_mul, padic2_norm_two_zpow, neg_neg]
      calc ‖(a : ℚ_[2])‖ * (2 : ℝ) ^ (m : ℤ)
          ≤ (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ (m : ℤ) := by gcongr
        _ = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
    refine ⟨⟨(a : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(m : ℤ)), hq⟩, ?_⟩
    apply Subtype.ext
    change (a : ℚ_[2]) = ((2 : ℚ_[2]) ^ m) * ((a : ℚ_[2]) * (2 : ℚ_[2]) ^ (-(m : ℤ)))
    rw [← zpow_natCast, mul_left_comm, ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
    simp

private lemma padic2_unit_of_norm_eq_one {x : ℚ_[2]} (h : ‖x‖ = 1) :
    ∃ u : ℤ_[2]ˣ, (u.val : ℚ_[2]) = x := by
  have hx : x ≠ 0 := by intro hz; rw [hz, norm_zero] at h; norm_num at h
  have h1 : ‖x‖ ≤ 1 := h.le
  have h2 : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, h, inv_one]
  refine ⟨⟨⟨x, h1⟩, ⟨x⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ hx),
    Subtype.ext (inv_mul_cancel₀ hx)⟩, rfl⟩

private lemma padic2_mul_two_zpow_int (x : ℚ_[2]) :
    ∃ n : ℕ, ‖(2 : ℚ_[2]) ^ n * x‖ ≤ 1 := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · refine ⟨(-Padic.valuation x).toNat, ?_⟩
    rw [norm_mul, ← zpow_natCast, padic2_norm_two_zpow, padic2_norm_eq_of_ne_zero hx,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have h1 : (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := by simp
    rw [h1, zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
    omega

/-! #### Smooth nontrivial additive character `psi0 : ℚ_[2] → ℂ` (conductor `2 ℤ_[2]`) -/

private lemma cexp_two_pi_i_int (k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma psi0_shift (n m : ℕ) (a : ℤ_[2]) (b : ℤ_[2])
    (h : (b : ℚ_[2]) = (2 : ℚ_[2]) ^ m * (a : ℚ_[2])) :
    Complex.exp (2 * Real.pi * Complex.I *
      ((PadicInt.toZModPow (n + m + 1) b).val : ℂ) / (2 : ℂ) ^ (n + m + 1)) =
    Complex.exp (2 * Real.pi * Complex.I *
      ((PadicInt.toZModPow (n + 1) a).val : ℂ) / (2 : ℂ) ^ (n + 1)) := by
  have hb_eq : b = (2 : ℤ_[2]) ^ m * a := by
    apply Subtype.ext
    change (b : ℚ_[2]) = (2 : ℚ_[2]) ^ m * (a : ℚ_[2])
    exact h
  set ra : ℕ := (PadicInt.toZModPow (n + 1) a).val
  set rb : ℕ := (PadicInt.toZModPow (n + m + 1) b).val
  have ha_sub : PadicInt.toZModPow (n + 1) (a - (ra : ℤ_[2])) = 0 := by
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  have ha_dvd : (2 : ℤ_[2]) ^ (n + 1) ∣ a - (ra : ℤ_[2]) := by
    rw [← Ideal.mem_span_singleton]
    have hk := PadicInt.ker_toZModPow (p := 2) (n + 1)
    rw [← RingHom.mem_ker, hk] at ha_sub
    simpa using ha_sub
  rcases ha_dvd with ⟨c, hc⟩
  have hb_sub : b - ((2 ^ m * ra : ℕ) : ℤ_[2]) = (2 : ℤ_[2]) ^ (n + m + 1) * c := by
    rw [hb_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_sub, hc, ← mul_assoc, ← pow_add]
    congr 1; ring
  have hbm : PadicInt.toZModPow (n + m + 1) b = ((2 ^ m * ra : ℕ) : ZMod (2 ^ (n + m + 1))) := by
    rw [← sub_eq_zero, ← map_natCast (PadicInt.toZModPow (n + m + 1)), ← map_sub, hb_sub,
      ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact ⟨c, by norm_cast⟩
  have hmod : (rb : ℤ) ≡ (2 ^ m * ra : ℕ) [ZMOD (2 ^ (n + m + 1) : ℕ)] := by
    rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hr : (rb : ZMod (2 ^ (n + m + 1))) = PadicInt.toZModPow (n + m + 1) b :=
      ZMod.natCast_zmod_val _
    push_cast
    rw [hr, hbm]; push_cast; ring
  rcases Int.modEq_iff_dvd.mp hmod with ⟨t, ht⟩
  have hdiff :
      (2 * Real.pi * Complex.I * (rb : ℂ) / (2 : ℂ) ^ (n + m + 1)) -
      (2 * Real.pi * Complex.I * (ra : ℂ) / (2 : ℂ) ^ (n + 1)) =
      2 * Real.pi * Complex.I * ((-t : ℤ) : ℂ) := by
    have h2ne1 : (2 : ℂ) ^ (n + m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2ne2 : (2 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have htC : ((2 ^ m * ra : ℕ) : ℂ) - (rb : ℂ) = ((2 ^ (n + m + 1) : ℕ) : ℂ) * (t : ℂ) := by
      exact_mod_cast ht
    push_cast at htC ⊢
    have hpow : (2 : ℂ) ^ (n + m + 1) = (2 : ℂ) ^ (n + 1) * (2 : ℂ) ^ m := by
      rw [← pow_add]; congr 1; omega
    have hfrac : (rb : ℂ) / (2 : ℂ) ^ (n + m + 1) - (ra : ℂ) / (2 : ℂ) ^ (n + 1) = -(t : ℂ) := by
      rw [div_sub_div _ _ h2ne1 h2ne2, div_eq_iff (mul_ne_zero h2ne1 h2ne2)]
      linear_combination -(2 : ℂ) ^ (n + 1) * htC - (ra : ℂ) * hpow
    linear_combination 2 * (Real.pi : ℂ) * Complex.I * hfrac
  have he := congrArg Complex.exp hdiff
  rw [Complex.exp_sub, cexp_two_pi_i_int] at he
  exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp he

private noncomputable def psi0Aux (n : ℕ) (a : ℤ_[2]) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((PadicInt.toZModPow (n + 1) a).val : ℂ) / (2 : ℂ) ^ (n + 1))

private lemma psi0Aux_eq {x : ℚ_[2]} {n1 n2 : ℕ} {a1 a2 : ℤ_[2]}
    (h1 : (a1 : ℚ_[2]) = (2 : ℚ_[2]) ^ n1 * x)
    (h2 : (a2 : ℚ_[2]) = (2 : ℚ_[2]) ^ n2 * x) : psi0Aux n1 a1 = psi0Aux n2 a2 := by
  rcases le_total n1 n2 with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    refine (psi0_shift n1 m a1 a2 ?_).symm
    rw [h1, h2, pow_add]; ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    refine psi0_shift n2 m a2 a1 ?_
    rw [h1, h2, pow_add]; ring

private noncomputable def psi0 (x : ℚ_[2]) : ℂ :=
  psi0Aux (Classical.choose (padic2_mul_two_zpow_int x))
    ⟨(2 : ℚ_[2]) ^ Classical.choose (padic2_mul_two_zpow_int x) * x,
      Classical.choose_spec (padic2_mul_two_zpow_int x)⟩

private lemma psi0_eq_of_int (x : ℚ_[2]) (n : ℕ) (a : ℤ_[2])
    (ha : (a : ℚ_[2]) = (2 : ℚ_[2]) ^ n * x) :
    psi0 x = Complex.exp (2 * Real.pi * Complex.I *
      ((PadicInt.toZModPow (n + 1) a).val : ℂ) / (2 : ℂ) ^ (n + 1)) :=
  psi0Aux_eq rfl ha

private lemma psi0_zero : psi0 0 = 1 := by
  rw [psi0_eq_of_int 0 0 0 (by simp)]
  simp

private lemma psi0_add (x y : ℚ_[2]) : psi0 (x + y) = psi0 x * psi0 y := by
  obtain ⟨nx, hx⟩ := padic2_mul_two_zpow_int x
  obtain ⟨ny, hy⟩ := padic2_mul_two_zpow_int y
  let n := max nx ny
  have hxn : ‖(2 : ℚ_[2]) ^ n * x‖ ≤ 1 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (le_max_left nx ny)
    change ‖(2 : ℚ_[2]) ^ max nx ny * x‖ ≤ 1
    rw [hm, pow_add, mul_right_comm, norm_mul, norm_pow]
    have h2 : ‖(2 : ℚ_[2])‖ ≤ 1 := by
      have : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
      linarith
    calc ‖(2 : ℚ_[2]) ^ nx * x‖ * ‖(2 : ℚ_[2])‖ ^ m ≤ 1 * 1 ^ m := by gcongr
      _ = 1 := by simp
  have hyn : ‖(2 : ℚ_[2]) ^ n * y‖ ≤ 1 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (le_max_right nx ny)
    change ‖(2 : ℚ_[2]) ^ max nx ny * y‖ ≤ 1
    rw [hm, pow_add, mul_right_comm, norm_mul, norm_pow]
    have h2 : ‖(2 : ℚ_[2])‖ ≤ 1 := by
      have : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
      linarith
    calc ‖(2 : ℚ_[2]) ^ ny * y‖ * ‖(2 : ℚ_[2])‖ ^ m ≤ 1 * 1 ^ m := by gcongr
      _ = 1 := by simp
  let ax : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ n * x, hxn⟩
  let ay : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ n * y, hyn⟩
  rw [psi0_eq_of_int (x + y) n (ax + ay) (by change (ax : ℚ_[2]) + (ay : ℚ_[2]) = _; ring),
    psi0_eq_of_int x n ax rfl, psi0_eq_of_int y n ay rfl, ← Complex.exp_add]
  set rx := (PadicInt.toZModPow (n + 1) ax).val
  set ry := (PadicInt.toZModPow (n + 1) ay).val
  set rxy := (PadicInt.toZModPow (n + 1) (ax + ay)).val
  have hmod : (rxy : ℤ) ≡ (rx + ry : ℕ) [ZMOD (2 ^ (n + 1) : ℕ)] := by
    rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h1 : (rxy : ZMod (2 ^ (n + 1))) = PadicInt.toZModPow (n + 1) (ax + ay) :=
      ZMod.natCast_zmod_val _
    have h2 : (rx : ZMod (2 ^ (n + 1))) = PadicInt.toZModPow (n + 1) ax :=
      ZMod.natCast_zmod_val _
    have h3 : (ry : ZMod (2 ^ (n + 1))) = PadicInt.toZModPow (n + 1) ay :=
      ZMod.natCast_zmod_val _
    rw [h1, h2, h3, map_add]; ring
  rcases Int.modEq_iff_dvd.mp hmod with ⟨t, ht⟩
  have hdiff :
      (2 * Real.pi * Complex.I * (rxy : ℂ) / (2 : ℂ) ^ (n + 1)) -
      (2 * Real.pi * Complex.I * (rx : ℂ) / (2 : ℂ) ^ (n + 1) +
       2 * Real.pi * Complex.I * (ry : ℂ) / (2 : ℂ) ^ (n + 1)) =
      2 * Real.pi * Complex.I * ((-t : ℤ) : ℂ) := by
    have h2ne : (2 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have htC : ((rx + ry : ℕ) : ℂ) - (rxy : ℂ) = ((2 ^ (n + 1) : ℕ) : ℂ) * (t : ℂ) := by
      exact_mod_cast ht
    push_cast at htC ⊢
    have hfrac : ((rxy : ℂ) - (rx : ℂ) - (ry : ℂ)) / (2 : ℂ) ^ (n + 1) = -(t : ℂ) := by
      rw [div_eq_iff h2ne]; linear_combination -htC
    linear_combination 2 * (Real.pi : ℂ) * Complex.I * hfrac
  have he := congrArg Complex.exp hdiff
  rw [Complex.exp_sub, cexp_two_pi_i_int] at he
  exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp he

private lemma psi0_on_int (a : ℤ_[2]) :
    psi0 (a : ℚ_[2]) = if PadicInt.toZMod a = 0 then 1 else -1 := by
  rw [psi0_eq_of_int (a : ℚ_[2]) 0 a (by simp)]
  have h1 : (PadicInt.toZModPow 1 a).val = (PadicInt.toZMod a).val := by
    have hker : PadicInt.toZModPow 1 a = 0 ↔ PadicInt.toZMod a = 0 := by
      rw [← RingHom.mem_ker, ← RingHom.mem_ker, PadicInt.ker_toZModPow, PadicInt.ker_toZMod,
        PadicInt.maximalIdeal_eq_span_p, pow_one]
    rcases zmod2_cases (PadicInt.toZMod a) with hz | ho
    · have hz1 : PadicInt.toZModPow 1 a = 0 := hker.mpr hz
      rw [hz, hz1]
    · have hne1 : PadicInt.toZModPow 1 a ≠ 0 := fun h => by
        have := hker.mp h; rw [ho] at this; exact one_ne_zero this
      have hv1 : (PadicInt.toZModPow 1 a).val = 1 := by
        have hlt := (PadicInt.toZModPow 1 a).val_lt
        have hnz : (PadicInt.toZModPow 1 a).val ≠ 0 := fun h => hne1 (by
          rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow 1 a), h]; simp)
        omega
      rw [ho, hv1]; rfl
  rw [h1]
  rcases zmod2_cases (PadicInt.toZMod a) with hz | ho
  · simp [hz]
  · simp only [ho, one_ne_zero, ↓reduceIte]
    have hv : (1 : ZMod 2).val = 1 := rfl
    rw [hv]
    have : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / (2 : ℂ) ^ (0 + 1) =
        Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]

private lemma psi0_one : psi0 1 = -1 := by
  have h := psi0_on_int (1 : ℤ_[2])
  simpa using h

private lemma psi0_trivial_on_maxIdeal (a : ℤ_[2])
    (ha : a ∈ (IsLocalRing.maximalIdeal ℤ_[2] ^ 1 : Ideal ℤ_[2])) :
    psi0 (algebraMap ℤ_[2] ℚ_[2] a) = 1 := by
  rw [pow_one, ← PadicInt.ker_toZMod, RingHom.mem_ker] at ha
  change psi0 (a : ℚ_[2]) = 1
  rw [psi0_on_int, if_pos ha]

private lemma psi0_ne_zero (x : ℚ_[2]) : psi0 x ≠ 0 := by
  unfold psi0 psi0Aux; exact Complex.exp_ne_zero _

private lemma psi0_neg (x : ℚ_[2]) : psi0 (-x) = (psi0 x)⁻¹ := by
  have h := psi0_add x (-x)
  rw [add_neg_cancel, psi0_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-! ### Part 3: Cartan, Iwasawa, and Bruhat decompositions for `GL₃(ℚ_[2])` -/

private noncomputable def embedK : GL (Fin 3) ℤ_[2] →* GL (Fin 3) ℚ_[2] :=
  Matrix.GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2])

private noncomputable def redK1 : GL (Fin 3) ℤ_[2] →* GL (Fin 3) (ZMod 2) :=
  Matrix.GeneralLinearGroup.map PadicInt.toZMod

private noncomputable def redKm (m : ℕ) : GL (Fin 3) ℤ_[2] →* GL (Fin 3) (ZMod (2 ^ m)) :=
  Matrix.GeneralLinearGroup.map (PadicInt.toZModPow m)

private lemma embedK_inj : Function.Injective embedK := by
  intro A B h
  apply Units.ext; ext i j
  apply Subtype.ext
  exact congrArg (fun X : GL (Fin 3) ℚ_[2] => X.val i j) h

private lemma det_map_padicInt (A : Matrix (Fin 3) (Fin 3) ℤ_[2]) :
    (A.map (algebraMap ℤ_[2] ℚ_[2])).det = algebraMap ℤ_[2] ℚ_[2] A.det := by
  simp only [Matrix.det_fin_three, Matrix.map_apply, map_add, map_sub, map_mul]

private noncomputable def mkGLZ (A : Matrix (Fin 3) (Fin 3) ℤ_[2]) (h : ‖(A.det : ℚ_[2])‖ = 1) :
    GL (Fin 3) ℤ_[2] :=
  let u : ℤ_[2]ˣ :=
    ⟨A.det, ⟨(A.det : ℚ_[2])⁻¹, by rw [norm_inv, h, inv_one]⟩,
      Subtype.ext (mul_inv_cancel₀ (by intro hz; rw [hz, norm_zero] at h; norm_num at h)),
      Subtype.ext (inv_mul_cancel₀ (by intro hz; rw [hz, norm_zero] at h; norm_num at h))⟩
  ⟨A, (u⁻¹ : ℤ_[2]ˣ).val • A.adjugate,
    by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]; change (u⁻¹ * u).val • (1 : _) = 1
       simp,
    by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]; change (u⁻¹ * u).val • (1 : _) = 1
       simp⟩

private noncomputable def diagPow (e : Fin 3 → ℤ) : GL (Fin 3) ℚ_[2] :=
  ⟨Matrix.diagonal (fun i => (2 : ℚ_[2]) ^ e i),
   Matrix.diagonal (fun i => (2 : ℚ_[2]) ^ (-e i)),
   by ext i j; rw [Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        rw [← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0), add_neg_cancel, zpow_zero]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij],
   by ext i j; rw [Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        rw [← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0), neg_add_cancel, zpow_zero]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]⟩

private noncomputable def transvZ (i j : Fin 3) (hij : i ≠ j) (c : ℤ_[2]) : GL (Fin 3) ℤ_[2] :=
  ⟨1 + Matrix.single i j c, 1 + Matrix.single i j (-c),
   by ext r s
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
        Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
        first | exact (hij rfl).elim | simp,
   by ext r s
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
        Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
        first | exact (hij rfl).elim | simp⟩

private noncomputable def swapZ (p : Equiv.Perm (Fin 3)) : GL (Fin 3) ℤ_[2] :=
  ⟨Matrix.of fun i j => if p j = i then 1 else 0,
   Matrix.of fun i j => if p i = j then 1 else 0,
   by ext r s
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (p.symm r)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      · intro k _ hk
        have : p k ≠ r := fun h => hk (p.symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim,
   by ext r s
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (p r)]
      · simp only [↓reduceIte, one_mul]
        by_cases h : r = s
        · subst h; simp only [↓reduceIte]
        · have hne : ¬(p s = p r) := fun h' => h (p.injective h').symm
          simp [h, hne]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ _)).elim⟩

private noncomputable def permF2 (p : Equiv.Perm (Fin 3)) : GL (Fin 3) (ZMod 2) := redK1 (swapZ p)

private lemma embedK_transvZ_mul (i j : Fin 3) (hij : i ≠ j) (c : ℤ_[2]) (A : GL (Fin 3) ℚ_[2])
    (r s : Fin 3) :
    (embedK (transvZ i j hij c) * A).val r s =
      A.val r s + if r = i then (c : ℚ_[2]) * A.val j s else 0 := by
  change ((transvZ i j hij c).val.map (algebraMap ℤ_[2] ℚ_[2]) * A.val) r s = _
  rw [Matrix.mul_apply]
  have hrow : ∀ k : Fin 3,
      (transvZ i j hij c).val.map (algebraMap ℤ_[2] ℚ_[2]) r k =
        (if r = k then 1 else 0) + (if i = r ∧ j = k then (c : ℚ_[2]) else 0) := by
    intro k
    simp only [transvZ, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
      map_add]
    by_cases hrk : r = k
    · subst hrk
      have hne : ¬(i = r ∧ j = r) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
      simp [hne]
    · by_cases hri : i = r ∧ j = k <;> simp [hrk, hri]
  simp_rw [hrow, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single r]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · by_cases hri : r = i
    · subst hri; rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [hri, Ne.symm hri]

private lemma mul_embedK_transvZ (A : GL (Fin 3) ℚ_[2]) (i j : Fin 3) (hij : i ≠ j) (c : ℤ_[2])
    (r s : Fin 3) :
    (A * embedK (transvZ i j hij c)).val r s =
      A.val r s + if s = j then A.val r i * (c : ℚ_[2]) else 0 := by
  change (A.val * (transvZ i j hij c).val.map (algebraMap ℤ_[2] ℚ_[2])) r s = _
  rw [Matrix.mul_apply]
  have hcol : ∀ k : Fin 3,
      (transvZ i j hij c).val.map (algebraMap ℤ_[2] ℚ_[2]) k s =
        (if k = s then 1 else 0) + (if i = k ∧ j = s then (c : ℚ_[2]) else 0) := by
    intro k
    simp only [transvZ, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
      map_add]
    by_cases hks : k = s
    · subst hks
      have hne : ¬(i = k ∧ j = k) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
      simp [hne]
    · by_cases hki : i = k ∧ j = s <;> simp [hks, hki]
  simp_rw [hcol, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single s]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · by_cases hsj : s = j
    · subst hsj; rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [hsj, Ne.symm hsj]

private lemma embedK_swapZ_mul (p : Equiv.Perm (Fin 3)) (A : GL (Fin 3) ℚ_[2]) (r s : Fin 3) :
    (embedK (swapZ p) * A).val r s = A.val (p.symm r) s := by
  change ((swapZ p).val.map (algebraMap ℤ_[2] ℚ_[2]) * A.val) r s = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (p.symm r)]
  · simp [swapZ]
  · intro k _ hk; have : p k ≠ r := fun h => hk (p.symm_apply_eq.mpr h.symm).symm
    simp [swapZ, this]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma mul_embedK_swapZ (A : GL (Fin 3) ℚ_[2]) (p : Equiv.Perm (Fin 3)) (r s : Fin 3) :
    (A * embedK (swapZ p)).val r s = A.val r (p s) := by
  change (A.val * (swapZ p).val.map (algebraMap ℤ_[2] ℚ_[2])) r s = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (p s)]
  · simp [swapZ]
  · intro k _ hk; simp [swapZ, Ne.symm hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma gl_det_ne_zero (A : GL (Fin 3) ℚ_[2]) : A.val.det ≠ 0 := by
  intro hz
  have h1 : A.val.det * (A⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul]; exact (congrArg Matrix.det A.mul_inv).trans Matrix.det_one
  rw [hz, zero_mul] at h1; exact zero_ne_one h1

private lemma norm_div_le_one {x y : ℚ_[2]} (hy : y ≠ 0) (h : ‖x‖ ≤ ‖y‖) : ‖x / y‖ ≤ 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.mpr hy)]; exact h

private lemma exists_max_norm_finset {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℚ_[2]) : ∃ a ∈ s, ∀ b ∈ s, ‖f b‖ ≤ ‖f a‖ := by
  obtain ⟨a, ha, hmax⟩ := s.exists_max_image (fun x => ‖f x‖) hs
  exact ⟨a, ha, fun b hb => hmax b hb⟩

private lemma padic2_eq_unit_mul_zpow {x : ℚ_[2]} (hx : x ≠ 0) :
    ∃ u : ℤ_[2]ˣ, x = (u.val : ℚ_[2]) * (2 : ℚ_[2]) ^ Padic.valuation x := by
  have hn : ‖x * (2 : ℚ_[2]) ^ (-Padic.valuation x)‖ = 1 := by
    rw [norm_mul, padic2_norm_eq_of_ne_zero hx, padic2_norm_two_zpow, neg_neg,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp
  obtain ⟨u, hu⟩ := padic2_unit_of_norm_eq_one hn
  refine ⟨u, ?_⟩
  rw [hu, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
  simp

private noncomputable def diagUnitZ (u : Fin 3 → ℤ_[2]ˣ) : GL (Fin 3) ℤ_[2] :=
  ⟨Matrix.diagonal (fun i => (u i).val),
   Matrix.diagonal (fun i => (u i)⁻¹.val),
   by ext i j; rw [Matrix.diagonal_mul_diagonal]
      by_cases h : i = j
      · subst h; simp
      · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h],
   by ext i j; rw [Matrix.diagonal_mul_diagonal]
      by_cases h : i = j
      · subst h; simp
      · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]⟩

private lemma cartan_step1 (A : GL (Fin 3) ℚ_[2]) :
    ∃ (kL kR : GL (Fin 3) ℤ_[2]) (B : GL (Fin 3) ℚ_[2]),
      B = embedK kL * A * embedK kR ∧
      B.val 2 0 = 0 ∧ B.val 2 1 = 0 ∧ B.val 0 2 = 0 ∧ B.val 1 2 = 0 ∧
      B.val 2 2 ≠ 0 ∧ ∀ i j : Fin 3, ‖B.val i j‖ ≤ ‖B.val 2 2‖ := by
  obtain ⟨⟨r0, c0⟩, _, hmax0⟩ := exists_max_norm_finset Finset.univ
    ⟨(0, 0), Finset.mem_univ _⟩ (fun p : Fin 3 × Fin 3 => A.val p.1 p.2)
  let pR0 := Equiv.swap r0 (2 : Fin 3)
  let pC0 := Equiv.swap c0 (2 : Fin 3)
  let B0 := embedK (swapZ pR0) * A * embedK (swapZ pC0)
  have hB0_max : ∀ i j : Fin 3, ‖B0.val i j‖ ≤ ‖B0.val 2 2‖ := fun i j => by
    have h1 : B0.val i j = A.val (pR0.symm i) (pC0 j) := by
      change ((embedK (swapZ pR0) * A) * embedK (swapZ pC0)).val i j = _
      rw [mul_embedK_swapZ, embedK_swapZ_mul]
    have h2 : B0.val 2 2 = A.val r0 c0 := by
      change ((embedK (swapZ pR0) * A) * embedK (swapZ pC0)).val 2 2 = _
      rw [mul_embedK_swapZ, embedK_swapZ_mul]; simp [pR0, pC0]
    rw [h1, h2]; exact hmax0 (pR0.symm i, pC0 j) (Finset.mem_univ _)
  have hB0_22 : B0.val 2 2 ≠ 0 := by
    intro hz; apply gl_det_ne_zero B0
    have hall : ∀ i j, B0.val i j = 0 := fun i j =>
      norm_eq_zero.mp (le_antisymm (by have := hB0_max i j; rwa [hz, norm_zero] at this)
        (norm_nonneg _))
    rw [Matrix.det_fin_three]; simp [hall]
  let q0 : ℤ_[2] := ⟨-(B0.val 0 2 / B0.val 2 2), by
    rw [norm_neg]; exact norm_div_le_one hB0_22 (hB0_max 0 2)⟩
  let q1 : ℤ_[2] := ⟨-(B0.val 1 2 / B0.val 2 2), by
    rw [norm_neg]; exact norm_div_le_one hB0_22 (hB0_max 1 2)⟩
  let s0 : ℤ_[2] := ⟨-(B0.val 2 0 / B0.val 2 2), by
    rw [norm_neg]; exact norm_div_le_one hB0_22 (hB0_max 2 0)⟩
  let s1 : ℤ_[2] := ⟨-(B0.val 2 1 / B0.val 2 2), by
    rw [norm_neg]; exact norm_div_le_one hB0_22 (hB0_max 2 1)⟩
  let tL0 := transvZ 0 2 (by intro h; cases h) q0
  let tL1 := transvZ 1 2 (by intro h; cases h) q1
  let tR0 := transvZ 2 0 (by intro h; cases h) s0
  let tR1 := transvZ 2 1 (by intro h; cases h) s1
  let B1 := embedK tL1 * (embedK tL0 * B0) * embedK tR0 * embedK tR1
  have hB1_val : ∀ r s : Fin 3, B1.val r s =
      (if r = 2 ∧ s = 2 then B0.val 2 2
       else if r = 2 ∨ s = 2 then 0
       else B0.val r s - B0.val r 2 * B0.val 2 s / B0.val 2 2) := by
    intro r s
    have hL : ∀ a b : Fin 3, (embedK tL1 * (embedK tL0 * B0)).val a b =
        B0.val a b + (if a = 0 then (q0 : ℚ_[2]) * B0.val 2 b else 0) +
          (if a = 1 then (q1 : ℚ_[2]) * B0.val 2 b else 0) := by
      intro a b; rw [embedK_transvZ_mul, embedK_transvZ_mul, embedK_transvZ_mul]
      fin_cases a <;> simp
    have hq0 : (q0 : ℚ_[2]) = -(B0.val 0 2 / B0.val 2 2) := rfl
    have hq1 : (q1 : ℚ_[2]) = -(B0.val 1 2 / B0.val 2 2) := rfl
    have hs0 : (s0 : ℚ_[2]) = -(B0.val 2 0 / B0.val 2 2) := rfl
    have hs1 : (s1 : ℚ_[2]) = -(B0.val 2 1 / B0.val 2 2) := rfl
    change (((embedK tL1 * (embedK tL0 * B0)) * embedK tR0) * embedK tR1).val r s = _
    rw [mul_embedK_transvZ, mul_embedK_transvZ, mul_embedK_transvZ]
    simp_rw [hL]
    match r, s with
    | 0, 0 =>
      simp only [Fin.reduceEq, and_self, or_self, ↓reduceIte, add_zero, hq0, hs0]
      field_simp; ring
    | 0, 1 =>
      simp only [Fin.reduceEq, and_self, or_self, ↓reduceIte, add_zero, hq0, hs1]
      field_simp; ring
    | 0, 2 =>
      simp only [Fin.reduceEq, false_and, or_true, ↓reduceIte, add_zero, hq0]
      field_simp; ring
    | 1, 0 =>
      simp only [Fin.reduceEq, and_self, or_self, ↓reduceIte, add_zero, hq1, hs0]
      field_simp; ring
    | 1, 1 =>
      simp only [Fin.reduceEq, and_self, or_self, ↓reduceIte, add_zero, hq1, hs1]
      field_simp; ring
    | 1, 2 =>
      simp only [Fin.reduceEq, false_and, or_true, ↓reduceIte, add_zero, hq1]
      field_simp; ring
    | 2, 0 =>
      simp only [Fin.reduceEq, and_false, true_or, ↓reduceIte, add_zero, hs0]
      field_simp; ring
    | 2, 1 =>
      simp only [Fin.reduceEq, and_false, true_or, ↓reduceIte, add_zero, hs1]
      field_simp; ring
    | 2, 2 =>
      simp only [and_self, Fin.reduceEq, ↓reduceIte, add_zero]
  refine ⟨tL1 * tL0 * swapZ pR0, swapZ pC0 * tR0 * tR1, B1, ?_,
    by rw [hB1_val]; simp, by rw [hB1_val]; simp, by rw [hB1_val]; simp, by rw [hB1_val]; simp,
    by rw [hB1_val]; simpa using hB0_22, fun i j => ?_⟩
  · simp only [B1, B0, map_mul, mul_assoc]
  · rw [hB1_val 2 2]; simp only [and_self, ↓reduceIte]
    rw [hB1_val i j]
    by_cases h22 : i = 2 ∧ j = 2
    · simp [h22]
    · simp only [h22, ↓reduceIte]
      by_cases h2 : i = 2 ∨ j = 2
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        refine le_trans (padic2_norm_sub_le_max _ _) (max_le (hB0_max i j) ?_)
        rw [norm_div, norm_mul, div_le_iff₀ (norm_pos_iff.mpr hB0_22)]
        have hi := hB0_max i 2; have hj := hB0_max 2 j
        nlinarith [norm_nonneg (B0.val i 2), norm_nonneg (B0.val 2 j)]

private lemma cartan_step2 (B1 : GL (Fin 3) ℚ_[2])
    (h20 : B1.val 2 0 = 0) (h21 : B1.val 2 1 = 0) (h02 : B1.val 0 2 = 0) (h12 : B1.val 1 2 = 0)
    (h22 : B1.val 2 2 ≠ 0) (hle : ∀ i j : Fin 3, ‖B1.val i j‖ ≤ ‖B1.val 2 2‖) :
    ∃ (kL kR : GL (Fin 3) ℤ_[2]) (B3 : GL (Fin 3) ℚ_[2]),
      B3 = embedK kL * B1 * embedK kR ∧
      (∀ i j : Fin 3, i ≠ j → B3.val i j = 0) ∧
      B3.val 0 0 ≠ 0 ∧ B3.val 1 1 ≠ 0 ∧ B3.val 2 2 ≠ 0 ∧
      ‖B3.val 0 0‖ ≤ ‖B3.val 1 1‖ ∧ ‖B3.val 1 1‖ ≤ ‖B3.val 2 2‖ := by
  let S2 : Finset (Fin 3 × Fin 3) := {(0, 0), (0, 1), (1, 0), (1, 1)}
  obtain ⟨⟨r1, c1⟩, hrc1, hmax1⟩ := exists_max_norm_finset S2
    ⟨(0, 0), by simp [S2]⟩ (fun p => B1.val p.1 p.2)
  have hrc_cases : (r1 = 0 ∨ r1 = 1) ∧ (c1 = 0 ∨ c1 = 1) := by
    simp only [S2, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hrc1
    rcases hrc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  let pR1 := Equiv.swap r1 (1 : Fin 3)
  let pC1 := Equiv.swap c1 (1 : Fin 3)
  have hpR1_2 : pR1.symm 2 = 2 := by
    rcases hrc_cases.1 with h | h <;> simp [pR1, h, Equiv.swap_apply_of_ne_of_ne]
  have hpC1_2 : pC1 2 = 2 := by
    rcases hrc_cases.2 with h | h <;> simp [pC1, h, Equiv.swap_apply_of_ne_of_ne]
  have hpR1_01 : ∀ i : Fin 3, i ≠ 2 → pR1.symm i = 0 ∨ pR1.symm i = 1 := fun i hi => by
    rcases hrc_cases.1 with h | h <;> fin_cases i <;> simp_all [pR1, Equiv.swap_apply_def]
  have hpC1_01 : ∀ j : Fin 3, j ≠ 2 → pC1 j = 0 ∨ pC1 j = 1 := fun j hj => by
    rcases hrc_cases.2 with h | h <;> fin_cases j <;> simp_all [pC1, Equiv.swap_apply_def]
  let B2 := embedK (swapZ pR1) * B1 * embedK (swapZ pC1)
  have hB2_entry : ∀ i j, B2.val i j = B1.val (pR1.symm i) (pC1 j) := fun i j => by
    change ((embedK (swapZ pR1) * B1) * embedK (swapZ pC1)).val i j = _
    rw [mul_embedK_swapZ, embedK_swapZ_mul]
  have hB2_22 : B2.val 2 2 = B1.val 2 2 := by rw [hB2_entry, hpR1_2, hpC1_2]
  have hB2_20 : B2.val 2 0 = 0 := by
    rw [hB2_entry, hpR1_2]; rcases hpC1_01 0 (by intro h; cases h) with h | h <;> simp [h, h20, h21]
  have hB2_21 : B2.val 2 1 = 0 := by
    rw [hB2_entry, hpR1_2]; rcases hpC1_01 1 (by intro h; cases h) with h | h <;> simp [h, h20, h21]
  have hB2_02 : B2.val 0 2 = 0 := by
    rw [hB2_entry, hpC1_2]; rcases hpR1_01 0 (by intro h; cases h) with h | h <;> simp [h, h02, h12]
  have hB2_12 : B2.val 1 2 = 0 := by
    rw [hB2_entry, hpC1_2]; rcases hpR1_01 1 (by intro h; cases h) with h | h <;> simp [h, h02, h12]
  have hB2_max : ∀ i j : Fin 3, i ≠ 2 → j ≠ 2 → ‖B2.val i j‖ ≤ ‖B2.val 1 1‖ := by
    intro i j hi hj
    rw [hB2_entry, hB2_entry, show pR1.symm 1 = r1 by simp [pR1], show pC1 1 = c1 by simp [pC1]]
    exact hmax1 (pR1.symm i, pC1 j)
      (by rcases hpR1_01 i hi with h1 | h1 <;>
            rcases hpC1_01 j hj with h2 | h2 <;> simp [S2, h1, h2])
  have hB2_11_ne : B2.val 1 1 ≠ 0 := by
    intro hz; apply gl_det_ne_zero B2
    have h00 : B2.val 0 0 = 0 := norm_eq_zero.mp (le_antisymm
      (by have h := hB2_max 0 0 (by intro h; cases h) (by intro h; cases h)
          rwa [hz, norm_zero] at h)
      (norm_nonneg _))
    have h01 : B2.val 0 1 = 0 := norm_eq_zero.mp (le_antisymm
      (by have h := hB2_max 0 1 (by intro h; cases h) (by intro h; cases h)
          rwa [hz, norm_zero] at h)
      (norm_nonneg _))
    have h10 : B2.val 1 0 = 0 := norm_eq_zero.mp (le_antisymm
      (by have h := hB2_max 1 0 (by intro h; cases h) (by intro h; cases h)
          rwa [hz, norm_zero] at h)
      (norm_nonneg _))
    rw [Matrix.det_fin_three, h00, h01, h10, hz, hB2_20, hB2_21, hB2_02, hB2_12]; ring
  let q2 : ℤ_[2] := ⟨-(B2.val 0 1 / B2.val 1 1), by
    rw [norm_neg]
    exact norm_div_le_one hB2_11_ne (hB2_max 0 1 (by intro h; cases h) (by intro h; cases h))⟩
  let s2 : ℤ_[2] := ⟨-(B2.val 1 0 / B2.val 1 1), by
    rw [norm_neg]
    exact norm_div_le_one hB2_11_ne (hB2_max 1 0 (by intro h; cases h) (by intro h; cases h))⟩
  let tL2 := transvZ 0 1 (by intro h; cases h) q2
  let tR2 := transvZ 1 0 (by intro h; cases h) s2
  let B3 := embedK tL2 * B2 * embedK tR2
  have hB3_entry : ∀ r s : Fin 3, B3.val r s =
      B2.val r s + (if r = 0 then (q2 : ℚ_[2]) * B2.val 1 s else 0) +
        (if s = 0 then (B2.val r 1 + if r = 0 then (q2 : ℚ_[2]) * B2.val 1 1 else 0) *
          (s2 : ℚ_[2]) else 0) := fun r s => by
    change ((embedK tL2 * B2) * embedK tR2).val r s = _
    rw [mul_embedK_transvZ, embedK_transvZ_mul, embedK_transvZ_mul]
  have hB3_off : ∀ i j : Fin 3, i ≠ j → B3.val i j = 0 := fun i j hij => by
    have hq2 : (q2 : ℚ_[2]) = -(B2.val 0 1 / B2.val 1 1) := rfl
    have hs2 : (s2 : ℚ_[2]) = -(B2.val 1 0 / B2.val 1 1) := rfl
    match i, j with
    | 0, 0 => exact (hij rfl).elim
    | 0, 1 => rw [hB3_entry]; simp only [Fin.reduceEq, ↓reduceIte, add_zero, hq2]; field_simp; ring
    | 0, 2 =>
      rw [hB3_entry]; simp only [Fin.reduceEq, ↓reduceIte, add_zero, hB2_02, hB2_12, mul_zero]
    | 1, 0 => rw [hB3_entry]; simp only [Fin.reduceEq, ↓reduceIte, add_zero, hs2]; field_simp; ring
    | 1, 1 => exact (hij rfl).elim
    | 1, 2 => rw [hB3_entry]; simp only [Fin.reduceEq, ↓reduceIte, add_zero, hB2_12]
    | 2, 0 =>
      rw [hB3_entry]; simp only [Fin.reduceEq, ↓reduceIte, add_zero, hB2_20, hB2_21, zero_mul]
    | 2, 1 => rw [hB3_entry]; simp only [Fin.reduceEq, ↓reduceIte, add_zero, hB2_21]
    | 2, 2 => exact (hij rfl).elim
  have hB3_11 : B3.val 1 1 = B2.val 1 1 := by rw [hB3_entry]; simp
  have hB3_22 : B3.val 2 2 = B1.val 2 2 := by rw [hB3_entry, hB2_22]; simp
  have hB3_00 : B3.val 0 0 = B2.val 0 0 - B2.val 0 1 * B2.val 1 0 / B2.val 1 1 := by
    rw [hB3_entry]; simp only [↓reduceIte]; dsimp only [q2, s2]; field_simp; ring
  have hB3_00_ne : B3.val 0 0 ≠ 0 := by
    intro hz; apply gl_det_ne_zero B3
    rw [Matrix.det_fin_three, hz, hB3_off 0 1 (by intro h; cases h),
      hB3_off 0 2 (by intro h; cases h), hB3_off 1 0 (by intro h; cases h),
      hB3_off 1 2 (by intro h; cases h), hB3_off 2 0 (by intro h; cases h),
      hB3_off 2 1 (by intro h; cases h)]; ring
  refine ⟨tL2 * swapZ pR1, swapZ pC1 * tR2, B3,
    by simp only [B3, B2, map_mul, mul_assoc], hB3_off, hB3_00_ne,
    by rwa [hB3_11], by rwa [hB3_22], ?_, ?_⟩
  · rw [hB3_00, hB3_11]
    refine le_trans (padic2_norm_sub_le_max _ _)
      (max_le (hB2_max 0 0 (by intro h; cases h) (by intro h; cases h)) ?_)
    rw [norm_div, norm_mul, div_le_iff₀ (norm_pos_iff.mpr hB2_11_ne)]
    have h01 := hB2_max 0 1 (by intro h; cases h) (by intro h; cases h)
    have h10 := hB2_max 1 0 (by intro h; cases h) (by intro h; cases h)
    nlinarith [norm_nonneg (B2.val 0 1), norm_nonneg (B2.val 1 0)]
  · rw [hB3_11, hB3_22, hB2_entry]; exact hle _ _

private lemma cartan_decomp (A : GL (Fin 3) ℚ_[2]) :
    ∃ (k1 k2 : GL (Fin 3) ℤ_[2]) (e : Fin 3 → ℤ),
      e 2 ≤ e 1 ∧ e 1 ≤ e 0 ∧ A = embedK k1 * diagPow e * embedK k2 := by
  obtain ⟨kL1, kR1, B1, hB1, h20, h21, h02, h12, h22, hle1⟩ := cartan_step1 A
  obtain ⟨kL2, kR2, B3, hB3, hoff, h00, h11, h22', hle01, hle12⟩ :=
    cartan_step2 B1 h20 h21 h02 h12 h22 hle1
  obtain ⟨u0, hu0⟩ := padic2_eq_unit_mul_zpow h00
  obtain ⟨u1, hu1⟩ := padic2_eq_unit_mul_zpow h11
  obtain ⟨u2, hu2⟩ := padic2_eq_unit_mul_zpow h22'
  let e : Fin 3 → ℤ := fun i => Padic.valuation (B3.val i i)
  let u : Fin 3 → ℤ_[2]ˣ := ![u0, u1, u2]
  have hB3_eq : B3 = embedK (diagUnitZ u) * diagPow e := by
    have hdu : (embedK (diagUnitZ u)).val = Matrix.diagonal (fun r => ((u r : ℤ_[2]) : ℚ_[2])) := by
      ext a b
      change algebraMap ℤ_[2] ℚ_[2] (Matrix.diagonal (fun r => (u r : ℤ_[2])) a b) = _
      by_cases h : a = b <;> simp [h]
    apply Units.ext; ext i j
    change B3.val i j = ((embedK (diagUnitZ u)).val * (diagPow e).val) i j
    rw [hdu]
    change B3.val i j =
      (Matrix.diagonal (fun r => ((u r : ℤ_[2]) : ℚ_[2])) *
        Matrix.diagonal (fun r => (2 : ℚ_[2]) ^ e r)) i j
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    match i, j with
    | 0, 0 => simp only [↓reduceIte, u, e, Matrix.cons_val_zero]; exact hu0
    | 0, 1 => simp only [Fin.reduceEq, ↓reduceIte]; exact hoff 0 1 (by intro h; cases h)
    | 0, 2 => simp only [Fin.reduceEq, ↓reduceIte]; exact hoff 0 2 (by intro h; cases h)
    | 1, 0 => simp only [Fin.reduceEq, ↓reduceIte]; exact hoff 1 0 (by intro h; cases h)
    | 1, 1 => simp only [↓reduceIte, u, e, Matrix.cons_val_one, Matrix.cons_val_zero]; exact hu1
    | 1, 2 => simp only [Fin.reduceEq, ↓reduceIte]; exact hoff 1 2 (by intro h; cases h)
    | 2, 0 => simp only [Fin.reduceEq, ↓reduceIte]; exact hoff 2 0 (by intro h; cases h)
    | 2, 1 => simp only [Fin.reduceEq, ↓reduceIte]; exact hoff 2 1 (by intro h; cases h)
    | 2, 2 => simp only [↓reduceIte, u, e, Matrix.cons_val]; exact hu2
  have he21 : e 2 ≤ e 1 := by
    rw [padic2_norm_eq_of_ne_zero h11, padic2_norm_eq_of_ne_zero h22',
      zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at hle12
    dsimp [e]; omega
  have he10 : e 1 ≤ e 0 := by
    rw [padic2_norm_eq_of_ne_zero h00, padic2_norm_eq_of_ne_zero h11,
      zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at hle01
    dsimp [e]; omega
  refine ⟨(kL2 * kL1)⁻¹ * diagUnitZ u, (kR1 * kR2)⁻¹, e, he21, he10, ?_⟩
  have hrel : embedK (kL2 * kL1) * A * embedK (kR1 * kR2) = B3 := by
    rw [hB3, hB1]; simp only [map_mul, mul_assoc]
  have hA1 : A = (embedK (kL2 * kL1))⁻¹ * B3 * (embedK (kR1 * kR2))⁻¹ := by
    rw [← hrel]; group
  rw [hA1, hB3_eq]
  simp only [map_mul, map_inv]
  group

private lemma iwasawa_decomp (A : GL (Fin 3) ℚ_[2]) :
    ∃ (k : GL (Fin 3) ℤ_[2]) (b : GL (Fin 3) ℚ_[2]),
      (∀ i j : Fin 3, j < i → b.val i j = 0) ∧ A = embedK k * b := by
  -- Maximize norm in column 0, swap to (0, 0), clear (1, 0) and (2, 0)
  obtain ⟨r0, _, hmax0⟩ := exists_max_norm_finset Finset.univ
    ⟨(0 : Fin 3), Finset.mem_univ _⟩ (fun r : Fin 3 => A.val r 0)
  let p0 := Equiv.swap r0 (0 : Fin 3)
  let B0 := embedK (swapZ p0) * A
  have hB0_max : ∀ r : Fin 3, ‖B0.val r 0‖ ≤ ‖B0.val 0 0‖ := fun r => by
    rw [embedK_swapZ_mul, embedK_swapZ_mul]
    have : p0.symm 0 = r0 := by simp [p0]
    rw [this]; exact hmax0 _ (Finset.mem_univ _)
  have hB0_00 : B0.val 0 0 ≠ 0 := by
    intro hz; apply gl_det_ne_zero B0
    have hall : ∀ r, B0.val r 0 = 0 := fun r => norm_eq_zero.mp (le_antisymm
      (by have := hB0_max r; rwa [hz, norm_zero] at this) (norm_nonneg _))
    rw [Matrix.det_fin_three, hall 0, hall 1, hall 2]; ring
  let c10 : ℤ_[2] := ⟨-(B0.val 1 0 / B0.val 0 0), by
    rw [norm_neg]; exact norm_div_le_one hB0_00 (hB0_max 1)⟩
  let c20 : ℤ_[2] := ⟨-(B0.val 2 0 / B0.val 0 0), by
    rw [norm_neg]; exact norm_div_le_one hB0_00 (hB0_max 2)⟩
  let t10 := transvZ 1 0 (by intro h; cases h) c10
  let t20 := transvZ 2 0 (by intro h; cases h) c20
  let B1 := embedK t20 * (embedK t10 * B0)
  have hB1_10 : B1.val 1 0 = 0 := by
    change (embedK t20 * (embedK t10 * B0)).val 1 0 = 0
    rw [embedK_transvZ_mul, embedK_transvZ_mul]
    simp only [Fin.reduceEq, ↓reduceIte, add_zero]
    dsimp only [c10]; field_simp; ring
  have hB1_20 : B1.val 2 0 = 0 := by
    change (embedK t20 * (embedK t10 * B0)).val 2 0 = 0
    rw [embedK_transvZ_mul, embedK_transvZ_mul, embedK_transvZ_mul]
    simp only [Fin.reduceEq, ↓reduceIte, add_zero]
    dsimp only [c20]; field_simp; ring
  -- Maximize norm in column 1 among rows {1, 2}, swap to (1, 1), clear (2, 1)
  let p1 : Equiv.Perm (Fin 3) :=
    if ‖B1.val 1 1‖ < ‖B1.val 2 1‖ then Equiv.swap (1 : Fin 3) 2 else 1
  let B2 := embedK (swapZ p1) * B1
  have hp1_0 : p1.symm 0 = 0 := by
    unfold p1; split_ifs
    · simp [Equiv.swap_apply_of_ne_of_ne]
    · rfl
  have hB2_10 : B2.val 1 0 = 0 := by
    rw [embedK_swapZ_mul]; unfold p1; split_ifs
    · simpa [Equiv.swap_apply_left] using hB1_20
    · exact hB1_10
  have hB2_20 : B2.val 2 0 = 0 := by
    rw [embedK_swapZ_mul]; unfold p1; split_ifs
    · simpa [Equiv.swap_apply_right] using hB1_10
    · exact hB1_20
  have hB2_le : ‖B2.val 2 1‖ ≤ ‖B2.val 1 1‖ := by
    rw [embedK_swapZ_mul, embedK_swapZ_mul]; unfold p1; split_ifs with hlt
    · simp only [Equiv.symm_swap, Equiv.swap_apply_right, Equiv.swap_apply_left]; exact hlt.le
    · exact le_of_not_gt hlt
  have hB2_11 : B2.val 1 1 ≠ 0 := by
    intro hz; apply gl_det_ne_zero B2
    have h21 : B2.val 2 1 = 0 := norm_eq_zero.mp (le_antisymm
      (by rwa [hz, norm_zero] at hB2_le) (norm_nonneg _))
    rw [Matrix.det_fin_three, hB2_10, hB2_20, hz, h21]; ring
  let c21 : ℤ_[2] := ⟨-(B2.val 2 1 / B2.val 1 1), by
    rw [norm_neg]; exact norm_div_le_one hB2_11 hB2_le⟩
  let t21 := transvZ 2 1 (by intro h; cases h) c21
  let b := embedK t21 * B2
  have hb_ut : ∀ i j : Fin 3, j < i → b.val i j = 0 := by
    intro i j hij
    change (embedK t21 * B2).val i j = 0
    rw [embedK_transvZ_mul]
    fin_cases i <;> fin_cases j
    · exfalso; simp at hij
    · exfalso; simp at hij
    · exfalso; simp at hij
    · change B2.val 1 0 + 0 = 0; rw [add_zero]; exact hB2_10
    · exfalso; simp at hij
    · exfalso; simp at hij
    · change B2.val 2 0 + (c21 : ℚ_[2]) * B2.val 1 0 = 0; rw [hB2_20, hB2_10, mul_zero, add_zero]
    · change B2.val 2 1 + (c21 : ℚ_[2]) * B2.val 1 1 = 0
      dsimp only [c21]; field_simp; ring
    · exfalso; simp at hij
  let kL : GL (Fin 3) ℤ_[2] := t21 * swapZ p1 * t20 * t10 * swapZ p0
  refine ⟨kL⁻¹, b, hb_ut, ?_⟩
  have hrel : embedK kL * A = b := by
    simp only [kL, b, B2, B1, B0, map_mul, mul_assoc]
  rw [map_inv, ← hrel]; group

private noncomputable def liftUpperF2 (B : GL (Fin 3) (ZMod 2)) : GL (Fin 3) ℤ_[2] :=
  let c01 : ℤ_[2] := if B.val 0 1 = 0 then 0 else 1
  let c02 : ℤ_[2] := if B.val 0 2 = 0 then 0 else 1
  let c12 : ℤ_[2] := if B.val 1 2 = 0 then 0 else 1
  transvZ 0 2 (by intro h; cases h) c02 *
    transvZ 1 2 (by intro h; cases h) c12 *
    transvZ 0 1 (by intro h; cases h) c01

private lemma liftUpperF2_ut (B : GL (Fin 3) (ZMod 2)) (i j : Fin 3) (hij : j < i) :
    (liftUpperF2 B).val i j = 0 := by
  unfold liftUpperF2
  change ((transvZ 0 2 _ _).val * (transvZ 1 2 _ _).val * (transvZ 0 1 _ _).val) i j = 0
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    (simp [transvZ, Matrix.mul_apply, Fin.sum_univ_three])

private lemma liftUpperF2_diag (B : GL (Fin 3) (ZMod 2)) (i : Fin 3) :
    (liftUpperF2 B).val i i = 1 := by
  unfold liftUpperF2
  change ((transvZ 0 2 _ _).val * (transvZ 1 2 _ _).val * (transvZ 0 1 _ _).val) i i = 1
  fin_cases i <;> simp [transvZ, Matrix.mul_apply, Fin.sum_univ_three]

private lemma redK1_liftUpperF2 (B : GL (Fin 3) (ZMod 2))
    (hB : ∀ i j : Fin 3, j < i → B.val i j = 0) :
    redK1 (liftUpperF2 B) = B := by
  have hdet : B.val.det ≠ 0 := by
    intro hz
    have h1 : B.val.det * (B⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul]; exact congrArg Matrix.det B.mul_inv
    rw [hz, zero_mul] at h1; exact zero_ne_one h1
  have h10 : B.val 1 0 = 0 := hB 1 0 (by omega)
  have h20 : B.val 2 0 = 0 := hB 2 0 (by omega)
  have h21 : B.val 2 1 = 0 := hB 2 1 (by omega)
  have hd : B.val 0 0 * B.val 1 1 * B.val 2 2 ≠ 0 := by
    rw [Matrix.det_fin_three, h10, h20, h21] at hdet
    intro hz; apply hdet; linear_combination hz
  have h00 : B.val 0 0 = 1 := (zmod2_cases _).resolve_left (fun h => hd (by simp [h]))
  have h11 : B.val 1 1 = 1 := (zmod2_cases _).resolve_left (fun h => hd (by simp [h]))
  have h22 : B.val 2 2 = 1 := (zmod2_cases _).resolve_left (fun h => hd (by simp [h]))
  apply Units.ext; ext i j
  change PadicInt.toZMod ((liftUpperF2 B).val i j) = B.val i j
  fin_cases i <;> fin_cases j
  · change PadicInt.toZMod ((liftUpperF2 B).val 0 0) = B.val 0 0
    rw [liftUpperF2_diag, map_one, h00]
  · change PadicInt.toZMod (((transvZ 0 2 _ _).val * (transvZ 1 2 _ _).val *
        (transvZ 0 1 _ _).val) 0 1) = B.val 0 1
    simp only [transvZ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, Fin.reduceEq, and_false, false_and,
      and_self, ↓reduceIte, add_zero, zero_add, mul_one, one_mul, mul_zero, zero_mul]
    rcases zmod2_cases (B.val 0 1) with h | h <;> simp [h]
  · change PadicInt.toZMod (((transvZ 0 2 _ _).val * (transvZ 1 2 _ _).val *
        (transvZ 0 1 _ _).val) 0 2) = B.val 0 2
    simp only [transvZ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, Fin.reduceEq, and_false, false_and,
      and_self, ↓reduceIte, add_zero, zero_add, mul_one, one_mul, mul_zero, zero_mul]
    rcases zmod2_cases (B.val 0 2) with h | h <;> simp [h]
  · change PadicInt.toZMod ((liftUpperF2 B).val 1 0) = B.val 1 0
    rw [liftUpperF2_ut B 1 0 (by omega), map_zero, h10]
  · change PadicInt.toZMod ((liftUpperF2 B).val 1 1) = B.val 1 1
    rw [liftUpperF2_diag, map_one, h11]
  · change PadicInt.toZMod (((transvZ 0 2 _ _).val * (transvZ 1 2 _ _).val *
        (transvZ 0 1 _ _).val) 1 2) = B.val 1 2
    simp only [transvZ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, Fin.reduceEq, and_false, false_and,
      and_self, ↓reduceIte, add_zero, zero_add, mul_one, one_mul, mul_zero, zero_mul]
    rcases zmod2_cases (B.val 1 2) with h | h <;> simp [h]
  · change PadicInt.toZMod ((liftUpperF2 B).val 2 0) = B.val 2 0
    rw [liftUpperF2_ut B 2 0 (by omega), map_zero, h20]
  · change PadicInt.toZMod ((liftUpperF2 B).val 2 1) = B.val 2 1
    rw [liftUpperF2_ut B 2 1 (by omega), map_zero, h21]
  · change PadicInt.toZMod ((liftUpperF2 B).val 2 2) = B.val 2 2
    rw [liftUpperF2_diag, map_one, h22]

private lemma isUpper_mul_F2 {A B : GL (Fin 3) (ZMod 2)}
    (hA : ∀ i j : Fin 3, j < i → A.val i j = 0)
    (hB : ∀ i j : Fin 3, j < i → B.val i j = 0) :
    ∀ i j : Fin 3, j < i → (A * B).val i j = 0 := by
  intro i j hij
  change (A.val * B.val) i j = 0
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero; intro k _
  by_cases hki : k < i
  · rw [hA i k hki, zero_mul]
  · rw [hB k j (lt_of_lt_of_le hij (le_of_not_gt hki)), mul_zero]

private lemma uF2_mul (i j : Fin 3) (hij : i ≠ j) (A : GL (Fin 3) (ZMod 2)) (r s : Fin 3) :
    (redK1 (transvZ i j hij 1) * A).val r s =
      A.val r s + if r = i then A.val j s else 0 := by
  have h1 : ∀ k : Fin 3, (redK1 (transvZ i j hij 1)).val r k =
      (if r = k then 1 else 0) + (if i = r ∧ j = k then 1 else 0) := by
    intro k
    change PadicInt.toZMod ((1 + Matrix.single i j (1 : ℤ_[2])) r k) = _
    rw [Matrix.add_apply, map_add, Matrix.one_apply, Matrix.single_apply]
    by_cases hrk : r = k <;> by_cases hri : i = r ∧ j = k <;> simp [hrk, hri]
  change ((redK1 (transvZ i j hij 1)).val * A.val) r s = _
  rw [Matrix.mul_apply]
  simp_rw [h1, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single r]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · by_cases hri : r = i
    · subst hri; rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [hri, Ne.symm hri]

private lemma mul_uF2 (A : GL (Fin 3) (ZMod 2)) (i j : Fin 3) (hij : i ≠ j) (r s : Fin 3) :
    (A * redK1 (transvZ i j hij 1)).val r s =
      A.val r s + if s = j then A.val r i else 0 := by
  have h1 : ∀ k : Fin 3, (redK1 (transvZ i j hij 1)).val k s =
      (if k = s then 1 else 0) + (if i = k ∧ j = s then 1 else 0) := by
    intro k
    change PadicInt.toZMod ((1 + Matrix.single i j (1 : ℤ_[2])) k s) = _
    rw [Matrix.add_apply, map_add, Matrix.one_apply, Matrix.single_apply]
    by_cases hks : k = s <;> by_cases hki : i = k ∧ j = s <;> simp [hks, hki]
  change (A.val * (redK1 (transvZ i j hij 1)).val) r s = _
  rw [Matrix.mul_apply]
  simp_rw [h1, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single s]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · by_cases hsj : s = j
    · subst hsj; rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [hsj, Ne.symm hsj]

private lemma uF2_ut (i j : Fin 3) (hij : i < j) :
    ∀ r s : Fin 3, s < r → (redK1 (transvZ i j (ne_of_lt hij) 1)).val r s = 0 := by
  intro r s hrs
  change PadicInt.toZMod ((1 + Matrix.single i j (1 : ℤ_[2])) r s) = 0
  have hne : r ≠ s := ne_of_gt hrs
  have h2 : ¬(i = r ∧ j = s) := by rintro ⟨rfl, rfl⟩; omega
  simp [Matrix.one_apply_ne hne, h2]

private lemma uF2_inv_eq (i j : Fin 3) (hij : i ≠ j) :
    (redK1 (transvZ i j hij 1))⁻¹ = redK1 (transvZ i j hij 1) := by
  apply inv_eq_of_mul_eq_one_left
  apply Units.ext; ext r s
  rw [uF2_mul]
  change PadicInt.toZMod ((1 + Matrix.single i j (1 : ℤ_[2])) r s) +
    (if r = i then PadicInt.toZMod ((1 + Matrix.single i j (1 : ℤ_[2])) j s) else 0) =
    (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) r s
  simp only [Matrix.add_apply, map_add, Matrix.one_apply, Matrix.single_apply]
  by_cases hrs : r = s <;> by_cases hri : r = i <;> by_cases hsj : s = j
  · exact (hij (hri.symm.trans (hrs.trans hsj))).elim
  · subst hrs; subst hri; simp [hij, hij.symm]
  · subst hrs; subst hsj; simp [hri, Ne.symm hri]
  · subst hrs; simp [hri, Ne.symm hri, Ne.symm hsj]
  · subst hri; subst hsj
    simp only [hrs, ↓reduceIte, and_self, false_and, map_zero, map_one, zero_add, add_zero]
    exact ZMod.natCast_self 2
  · subst hri; simp [hrs, Ne.symm hsj]
  · subst hsj; simp [hrs, hri, Ne.symm hri]
  · simp [hrs, hri, Ne.symm hri, Ne.symm hsj]

private lemma bruhat_step_left {g : GL (Fin 3) (ZMod 2)} {i j : Fin 3} (hij : i < j)
    (h : ∃ b1 b2 w, (∀ r s, s < r → b1.val r s = 0) ∧ (∀ r s, s < r → b2.val r s = 0) ∧
      redK1 (transvZ i j (ne_of_lt hij) 1) * g = b1 * permF2 w * b2) :
    ∃ b1 b2 w, (∀ r s, s < r → b1.val r s = 0) ∧ (∀ r s, s < r → b2.val r s = 0) ∧
      g = b1 * permF2 w * b2 := by
  rcases h with ⟨b1, b2, w, hb1, hb2, heq⟩
  refine ⟨redK1 (transvZ i j (ne_of_lt hij) 1) * b1, b2, w,
    isUpper_mul_F2 (uF2_ut i j hij) hb1, hb2, ?_⟩
  have hsq : redK1 (transvZ i j (ne_of_lt hij) 1) * redK1 (transvZ i j (ne_of_lt hij) 1) = 1 := by
    have hi := uF2_inv_eq i j (ne_of_lt hij)
    calc redK1 (transvZ i j (ne_of_lt hij) 1) * redK1 (transvZ i j (ne_of_lt hij) 1)
        = (redK1 (transvZ i j (ne_of_lt hij) 1))⁻¹ * redK1 (transvZ i j (ne_of_lt hij) 1) := by
          rw [hi]
      _ = 1 := inv_mul_cancel _
  calc g = 1 * g := (one_mul g).symm
    _ = redK1 (transvZ i j (ne_of_lt hij) 1) * (redK1 (transvZ i j (ne_of_lt hij) 1) * g) := by
        rw [← mul_assoc, hsq]
    _ = (redK1 (transvZ i j (ne_of_lt hij) 1) * b1) * permF2 w * b2 := by
        rw [heq]; simp only [mul_assoc]

private lemma bruhat_step_right {g : GL (Fin 3) (ZMod 2)} {i j : Fin 3} (hij : i < j)
    (h : ∃ b1 b2 w, (∀ r s, s < r → b1.val r s = 0) ∧ (∀ r s, s < r → b2.val r s = 0) ∧
      g * redK1 (transvZ i j (ne_of_lt hij) 1) = b1 * permF2 w * b2) :
    ∃ b1 b2 w, (∀ r s, s < r → b1.val r s = 0) ∧ (∀ r s, s < r → b2.val r s = 0) ∧
      g = b1 * permF2 w * b2 := by
  rcases h with ⟨b1, b2, w, hb1, hb2, heq⟩
  refine ⟨b1, b2 * redK1 (transvZ i j (ne_of_lt hij) 1), w,
    hb1, isUpper_mul_F2 hb2 (uF2_ut i j hij), ?_⟩
  have hsq : redK1 (transvZ i j (ne_of_lt hij) 1) * redK1 (transvZ i j (ne_of_lt hij) 1) = 1 := by
    have hi := uF2_inv_eq i j (ne_of_lt hij)
    calc redK1 (transvZ i j (ne_of_lt hij) 1) * redK1 (transvZ i j (ne_of_lt hij) 1)
        = (redK1 (transvZ i j (ne_of_lt hij) 1))⁻¹ * redK1 (transvZ i j (ne_of_lt hij) 1) := by
          rw [hi]
      _ = 1 := inv_mul_cancel _
  calc g = g * 1 := (mul_one g).symm
    _ = (g * redK1 (transvZ i j (ne_of_lt hij) 1)) * redK1 (transvZ i j (ne_of_lt hij) 1) := by
        rw [mul_assoc, hsq]
    _ = b1 * permF2 w * (b2 * redK1 (transvZ i j (ne_of_lt hij) 1)) := by
        rw [heq]; simp only [mul_assoc]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl
  · rfl
  · exact ZMod.natCast_self 2

private lemma bruhat_F2_perm_of_entries (g : GL (Fin 3) (ZMod 2)) (w : Equiv.Perm (Fin 3))
    (h : ∀ i j : Fin 3, g.val i j = if w j = i then 1 else 0) :
    ∃ b1 b2 : GL (Fin 3) (ZMod 2), ∃ w' : Equiv.Perm (Fin 3),
      (∀ r s, s < r → b1.val r s = 0) ∧ (∀ r s, s < r → b2.val r s = 0) ∧
      g = b1 * permF2 w' * b2 := by
  refine ⟨1, 1, w, fun _ _ hlt => Matrix.one_apply_ne (ne_of_gt hlt),
    fun _ _ hlt => Matrix.one_apply_ne (ne_of_gt hlt), ?_⟩
  rw [one_mul, mul_one]
  apply Units.ext; ext i j
  rw [h i j]
  change _ = PadicInt.toZMod (if w j = i then (1 : ℤ_[2]) else 0)
  by_cases hw : w j = i <;> simp [hw]

private lemma bruhat_F2_col01 (g : GL (Fin 3) (ZMod 2)) (i0 i1 : Fin 3) (h01 : i0 ≠ i1)
    (hc0 : ∀ r, g.val r 0 = if r = i0 then 1 else 0)
    (hc1 : ∀ r, g.val r 1 = if r = i1 then 1 else 0) :
    ∃ b1 b2 w, (∀ r s, s < r → b1.val r s = 0) ∧ (∀ r s, s < r → b2.val r s = 0) ∧
      g = b1 * permF2 w * b2 := by
  -- Clear g i0 2 via right (0,2), then g i1 2 via right (1,2)
  have hclear2 : ∀ A : GL (Fin 3) (ZMod 2),
      (∀ r, A.val r 0 = if r = i0 then 1 else 0) →
      (∀ r, A.val r 1 = if r = i1 then 1 else 0) →
      A.val i0 2 = 0 → A.val i1 2 = 0 →
      ∃ b1 b2 w, (∀ r s, s < r → b1.val r s = 0) ∧ (∀ r s, s < r → b2.val r s = 0) ∧
        A = b1 * permF2 w * b2 := by
    intro A a0 a1 z0 z1
    have hdet : A.val.det ≠ 0 := by
      intro hz
      have h1 : A.val.det * (A⁻¹).val.det = 1 := by
        rw [← Matrix.det_mul]; exact congrArg Matrix.det A.mul_inv
      rw [hz, zero_mul] at h1; exact zero_ne_one h1
    let i2 : Fin 3 := if i0 ≠ 0 ∧ i1 ≠ 0 then 0 else if i0 ≠ 1 ∧ i1 ≠ 1 then 1 else 2
    have hi2_ne0 : i2 ≠ i0 := by
      dsimp [i2]; fin_cases i0 <;> fin_cases i1 <;> simp_all
    have hi2_ne1 : i2 ≠ i1 := by
      dsimp [i2]; fin_cases i0 <;> fin_cases i1 <;> simp_all
    have hi2_val : A.val i2 2 = 1 := by
      rcases zmod2_cases (A.val i2 2) with hz | ho
      · exfalso; apply hdet
        have hcol2 : ∀ r : Fin 3, A.val r 2 = 0 := fun r => by
          have hmem : r = i0 ∨ r = i1 ∨ r = i2 := by
            dsimp [i2]; fin_cases i0 <;> fin_cases i1 <;> fin_cases r <;> simp_all
          rcases hmem with rfl | rfl | rfl <;> assumption
        rw [Matrix.det_fin_three, hcol2 0, hcol2 1, hcol2 2]; ring
      · exact ho
    let f : Fin 3 → Fin 3 := ![i0, i1, i2]
    have hfinj : Function.Injective f := by
      intro x y hxy; fin_cases x <;> fin_cases y <;> simp [f, h01, h01.symm, hi2_ne0,
        hi2_ne0.symm, hi2_ne1, hi2_ne1.symm] at hxy ⊢
    let w : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    apply bruhat_F2_perm_of_entries A w
    intro r s; fin_cases s
    · change A.val r 0 = if i0 = r then 1 else 0
      rw [a0 r]; by_cases h : r = i0 <;> simp [h, Ne.symm]
    · change A.val r 1 = if i1 = r then 1 else 0
      rw [a1 r]; by_cases h : r = i1 <;> simp [h, Ne.symm]
    · change A.val r 2 = if i2 = r then 1 else 0
      have hmem : r = i0 ∨ r = i1 ∨ r = i2 := by
        dsimp [i2]; fin_cases i0 <;> fin_cases i1 <;> fin_cases r <;> simp_all
      rcases hmem with rfl | rfl | rfl
      · simp [hi2_ne0, z0]
      · simp [hi2_ne1, z1]
      · simp [hi2_val]
  have hstep1 : ∀ A : GL (Fin 3) (ZMod 2),
      (∀ r, A.val r 0 = if r = i0 then 1 else 0) →
      (∀ r, A.val r 1 = if r = i1 then 1 else 0) →
      A.val i0 2 = 0 →
      ∃ b1 b2 w, (∀ r s, s < r → b1.val r s = 0) ∧ (∀ r s, s < r → b2.val r s = 0) ∧
        A = b1 * permF2 w * b2 := by
    intro A a0 a1 z0
    rcases zmod2_cases (A.val i1 2) with z1 | o1
    · exact hclear2 A a0 a1 z0 z1
    · apply bruhat_step_right (show (1 : Fin 3) < 2 by omega)
      apply hclear2
      · intro r; rw [mul_uF2]; simp [a0 r]
      · intro r; rw [mul_uF2]; simp [a1 r]
      · rw [mul_uF2]; simp [z0, a1 i0, h01]
      · rw [mul_uF2]; simp [o1, a1 i1, zmod2_add_self]
  rcases zmod2_cases (g.val i0 2) with z0 | o0
  · exact hstep1 g hc0 hc1 z0
  · apply bruhat_step_right (show (0 : Fin 3) < 2 by omega)
    apply hstep1
    · intro r; rw [mul_uF2]; simp [hc0 r]
    · intro r; rw [mul_uF2]; simp [hc1 r]
    · rw [mul_uF2]; simp [o0, hc0 i0, zmod2_add_self]

private lemma bruhat_F2_col0 (g : GL (Fin 3) (ZMod 2)) (i0 : Fin 3)
    (hc0 : ∀ r, g.val r 0 = if r = i0 then 1 else 0) :
    ∃ b1 b2 w, (∀ r s, s < r → b1.val r s = 0) ∧ (∀ r s, s < r → b2.val r s = 0) ∧
      g = b1 * permF2 w * b2 := by
  have hafter : ∀ A : GL (Fin 3) (ZMod 2),
      (∀ r, A.val r 0 = if r = i0 then 1 else 0) → A.val i0 1 = 0 →
      ∃ b1 b2 w, (∀ r s, s < r → b1.val r s = 0) ∧ (∀ r s, s < r → b2.val r s = 0) ∧
        A = b1 * permF2 w * b2 := by
    intro A a0 z01
    have hdet : A.val.det ≠ 0 := by
      intro hz
      have h1 : A.val.det * (A⁻¹).val.det = 1 := by
        rw [← Matrix.det_mul]; exact congrArg Matrix.det A.mul_inv
      rw [hz, zero_mul] at h1; exact zero_ne_one h1
    rcases zmod2_cases (A.val 2 1) with z2 | o2
    · rcases zmod2_cases (A.val 1 1) with z1 | o1
      · rcases zmod2_cases (A.val 0 1) with z0 | o0
        · exfalso; apply hdet; rw [Matrix.det_fin_three, z0, z1, z2]; ring
        · have hne : i0 ≠ 0 := fun h => by rw [h, o0] at z01; exact one_ne_zero z01
          exact bruhat_F2_col01 A i0 0 hne a0 (fun r => by fin_cases r <;> simp [o0, z1, z2])
      · have hne : i0 ≠ 1 := fun h => by rw [h, o1] at z01; exact one_ne_zero z01
        rcases zmod2_cases (A.val 0 1) with z0 | o0
        · exact bruhat_F2_col01 A i0 1 hne a0 (fun r => by fin_cases r <;> simp [z0, o1, z2])
        · apply bruhat_step_left (show (0 : Fin 3) < 1 by omega)
          exact bruhat_F2_col01 _ i0 1 hne
            (fun r => by rw [uF2_mul]; fin_cases r <;> simp [a0, hne.symm])
            (fun r => by rw [uF2_mul]; fin_cases r <;> simp [o0, o1, z2, zmod2_add_self])
    · have hne : i0 ≠ 2 := fun h => by rw [h, o2] at z01; exact one_ne_zero z01
      have hc01 : ∀ B : GL (Fin 3) (ZMod 2),
          (∀ r, B.val r 0 = if r = i0 then 1 else 0) → B.val 2 1 = 1 → B.val 1 1 = 0 →
          ∃ b1 b2 w, (∀ r s, s < r → b1.val r s = 0) ∧ (∀ r s, s < r → b2.val r s = 0) ∧
            B = b1 * permF2 w * b2 := by
        intro B b0 b21 b11
        rcases zmod2_cases (B.val 0 1) with b01 | b01
        · exact bruhat_F2_col01 B i0 2 hne b0 (fun r => by fin_cases r <;> simp [b01, b11, b21])
        · apply bruhat_step_left (show (0 : Fin 3) < 2 by omega)
          exact bruhat_F2_col01 _ i0 2 hne
            (fun r => by rw [uF2_mul]; fin_cases r <;> simp [b0, hne.symm])
            (fun r => by rw [uF2_mul]; fin_cases r <;> simp [b01, b11, b21, zmod2_add_self])
      rcases zmod2_cases (A.val 1 1) with z1 | o1
      · exact hc01 A a0 o2 z1
      · apply bruhat_step_left (show (1 : Fin 3) < 2 by omega)
        exact hc01 _
          (fun r => by rw [uF2_mul]; fin_cases r <;> simp [a0, hne.symm])
          (by rw [uF2_mul]; simp [o2])
          (by rw [uF2_mul]; simp [o1, o2, zmod2_add_self])
  rcases zmod2_cases (g.val i0 1) with z01 | o01
  · exact hafter g hc0 z01
  · apply bruhat_step_right (show (0 : Fin 3) < 1 by omega)
    exact hafter _ (fun r => by rw [mul_uF2]; simp [hc0 r])
      (by rw [mul_uF2]; simp [o01, hc0 i0, zmod2_add_self])

private lemma bruhat_F2 (g : GL (Fin 3) (ZMod 2)) :
    ∃ (b1 b2 : GL (Fin 3) (ZMod 2)) (w : Equiv.Perm (Fin 3)),
      (∀ i j : Fin 3, j < i → b1.val i j = 0) ∧
      (∀ i j : Fin 3, j < i → b2.val i j = 0) ∧
      g = b1 * permF2 w * b2 := by
  have hdet : g.val.det ≠ 0 := by
    intro hz
    have h1 : g.val.det * (g⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul]; exact congrArg Matrix.det g.mul_inv
    rw [hz, zero_mul] at h1; exact zero_ne_one h1
  rcases zmod2_cases (g.val 2 0) with z2 | o2
  · rcases zmod2_cases (g.val 1 0) with z1 | o1
    · rcases zmod2_cases (g.val 0 0) with z0 | o0
      · exfalso; apply hdet; rw [Matrix.det_fin_three, z0, z1, z2]; ring
      · exact bruhat_F2_col0 g 0 (fun r => by fin_cases r <;> simp [o0, z1, z2])
    · rcases zmod2_cases (g.val 0 0) with z0 | o0
      · exact bruhat_F2_col0 g 1 (fun r => by fin_cases r <;> simp [z0, o1, z2])
      · apply bruhat_step_left (show (0 : Fin 3) < 1 by omega)
        exact bruhat_F2_col0 _ 1 (fun r => by
          rw [uF2_mul]; fin_cases r <;> simp [o0, o1, z2, zmod2_add_self])
  · have hc2 : ∀ B : GL (Fin 3) (ZMod 2), B.val 2 0 = 1 → B.val 1 0 = 0 →
        ∃ b1 b2 w, (∀ r s, s < r → b1.val r s = 0) ∧ (∀ r s, s < r → b2.val r s = 0) ∧
          B = b1 * permF2 w * b2 := by
      intro B b20 b10
      rcases zmod2_cases (B.val 0 0) with b00 | b00
      · exact bruhat_F2_col0 B 2 (fun r => by fin_cases r <;> simp [b00, b10, b20])
      · apply bruhat_step_left (show (0 : Fin 3) < 2 by omega)
        exact bruhat_F2_col0 _ 2 (fun r => by
          rw [uF2_mul]; fin_cases r <;> simp [b00, b10, b20, zmod2_add_self])
    rcases zmod2_cases (g.val 1 0) with z1 | o1
    · exact hc2 g o2 z1
    · apply bruhat_step_left (show (1 : Fin 3) < 2 by omega)
      exact hc2 _ (by rw [uF2_mul]; simp [o2])
        (by rw [uF2_mul]; simp [o1, o2, zmod2_add_self])

private lemma iwahori_cartan_decomp (A : GL (Fin 3) ℚ_[2]) :
    ∃ (k : GL (Fin 3) ℤ_[2]) (e : Fin 3 → ℤ) (w : Equiv.Perm (Fin 3)) (iw : GL (Fin 3) ℤ_[2]),
      e 2 ≤ e 1 ∧ e 1 ≤ e 0 ∧
      (∀ i j : Fin 3, j < i → (redK1 iw).val i j = 0) ∧
      A = embedK k * diagPow e * embedK (swapZ w) * embedK iw := by
  obtain ⟨k1, k2, e, he21, he10, rfl⟩ := cartan_decomp A
  obtain ⟨b1, b2, w, hb1, hb2, hk2⟩ := bruhat_F2 (redK1 k2)
  let B1 := liftUpperF2 b1
  have hB1_red : redK1 B1 = b1 := redK1_liftUpperF2 b1 hb1
  let iw : GL (Fin 3) ℤ_[2] := (swapZ w)⁻¹ * B1⁻¹ * k2
  have hiw_red : redK1 iw = b2 := by
    simp only [iw, map_mul, map_inv, hB1_red, hk2]
    change (permF2 w)⁻¹ * b1⁻¹ * (b1 * permF2 w * b2) = b2
    group
  have hconj_int : ∀ i j : Fin 3, ‖(diagPow e * embedK B1 * (diagPow e)⁻¹).val i j‖ ≤ 1 := by
    intro i j
    have hij : (diagPow e * embedK B1 * (diagPow e)⁻¹).val i j =
        (2 : ℚ_[2]) ^ (e i - e j) * ((B1.val i j : ℚ_[2])) := by
      let M : Matrix (Fin 3) (Fin 3) ℚ_[2] := B1.val.map (algebraMap ℤ_[2] ℚ_[2])
      change (Matrix.diagonal (fun r => (2 : ℚ_[2]) ^ e r) * M *
        Matrix.diagonal (fun r => (2 : ℚ_[2]) ^ (-e r))) i j = _
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      change (2 : ℚ_[2]) ^ e i * ((B1.val i j : ℚ_[2])) * (2 : ℚ_[2]) ^ (-e j) = _
      rw [mul_right_comm, ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0), sub_eq_add_neg]
    rw [hij]
    by_cases hlt : j < i
    · rw [liftUpperF2_ut b1 i j hlt]; simp
    · have hle : i ≤ j := le_of_not_gt hlt
      have heij : 0 ≤ e i - e j := by
        have hval : ∀ x y : Fin 3, x ≤ y → e y ≤ e x := by
          intro x y hxy
          match x, y with
          | 0, 0 => exact le_rfl
          | 0, 1 => exact he10
          | 0, 2 => exact le_trans he21 he10
          | 1, 0 => exact absurd (show (1 : ℕ) ≤ 0 from hxy) (by omega)
          | 1, 1 => exact le_rfl
          | 1, 2 => exact he21
          | 2, 0 => exact absurd (show (2 : ℕ) ≤ 0 from hxy) (by omega)
          | 2, 1 => exact absurd (show (2 : ℕ) ≤ 1 from hxy) (by omega)
          | 2, 2 => exact le_rfl
        have := hval i j hle; omega
      rw [norm_mul, padic2_norm_two_zpow]
      have h1 : (2 : ℝ) ^ (-(e i - e j)) ≤ 1 := by
        have : (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := by simp
        rw [this, zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]; omega
      calc (2 : ℝ) ^ (-(e i - e j)) * ‖(B1.val i j : ℚ_[2])‖
          ≤ 1 * 1 := by gcongr; exact PadicInt.norm_le_one _
        _ = 1 := one_mul 1
  let Cmat : Matrix (Fin 3) (Fin 3) ℤ_[2] :=
    Matrix.of fun i j => ⟨(diagPow e * embedK B1 * (diagPow e)⁻¹).val i j, hconj_int i j⟩
  have hCdet : ‖(Cmat.det : ℚ_[2])‖ = 1 := by
    have hcm : Cmat.map (algebraMap ℤ_[2] ℚ_[2]) = (diagPow e * embedK B1 * (diagPow e)⁻¹).val := by
      ext i j; rfl
    have hd : (Cmat.det : ℚ_[2]) = (diagPow e * embedK B1 * (diagPow e)⁻¹).val.det := by
      change algebraMap ℤ_[2] ℚ_[2] Cmat.det = _
      rw [← det_map_padicInt, hcm]
    rw [hd]
    have hmul : (diagPow e * embedK B1 * (diagPow e)⁻¹).val.det = (embedK B1).val.det := by
      change ((diagPow e).val * (embedK B1).val * (diagPow e)⁻¹.val).det = _
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul]
      have : (diagPow e).val * (diagPow e)⁻¹.val = 1 := (diagPow e).mul_inv
      rw [this, Matrix.det_one, one_mul]
    rw [hmul]
    have hB1det : B1.val.det = 1 := by
      rw [Matrix.det_fin_three, liftUpperF2_diag, liftUpperF2_diag, liftUpperF2_diag,
        liftUpperF2_ut b1 1 0 (by omega), liftUpperF2_ut b1 2 0 (by omega),
        liftUpperF2_ut b1 2 1 (by omega)]; ring
    change ‖(B1.val.map (algebraMap ℤ_[2] ℚ_[2])).det‖ = 1
    rw [det_map_padicInt, hB1det, map_one, norm_one]
  let C := mkGLZ Cmat hCdet
  have hCeq : embedK C = diagPow e * embedK B1 * (diagPow e)⁻¹ := by
    apply Units.ext; ext i j; rfl
  refine ⟨k1 * C, e, w, iw, he21, he10, fun i j hij => by rw [hiw_red]; exact hb2 i j hij, ?_⟩
  have hk2_eq : embedK k2 = embedK B1 * embedK (swapZ w) * embedK iw := by
    simp only [iw, map_mul, map_inv]; group
  rw [map_mul, hCeq, hk2_eq]; group

/-! ### Part 4: Compact induction `cInd = c-Ind_{Z·K}^{GL₃(ℚ_[2])}(σ̃)` and disproof -/

private lemma padic2_norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℚ_[2]) (C : ℝ)
    (hC : 0 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (padic2_norm_add_le_max _ _) (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a t)
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma exists_orth_proj {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ip : E → E → ℂ)
    (haddR : ∀ u v w, ip u (v + w) = ip u v + ip u w)
    (hsmulR : ∀ u v c, ip u (c • v) = c * ip u v)
    (haddL : ∀ u v w, ip (u + v) w = ip u w + ip v w)
    (hsmulL : ∀ u v c, ip (c • u) v = starRingEnd ℂ c * ip u v)
    (hpos : ∀ v, ip v v = 0 → v = 0)
    (W : Submodule ℂ E) [Module.Finite ℂ W] (x : E) :
    ∃ w ∈ W, ∀ u ∈ W, ip u (x - w) = 0 := by
  have hsubR : ∀ u v w, ip u (v - w) = ip u v - ip u w := fun u v w => by
    rw [sub_eq_add_neg, haddR, ← neg_one_smul ℂ w, hsmulR]; ring
  have hzeroR : ∀ u, ip u 0 = 0 := fun u => by
    have := hsmulR u 0 0; simpa using this
  suffices h : ∀ n : ℕ, ∀ (U : Submodule ℂ E), Module.Finite ℂ U →
      Module.finrank ℂ U ≤ n → ∀ y : E, ∃ w ∈ U, ∀ u ∈ U, ip u (y - w) = 0 by
    exact h (Module.finrank ℂ W) W inferInstance le_rfl x
  intro n
  induction n with
  | zero =>
    intro U hfin hle y
    have hbot : U = ⊥ := by
      have h0 : Module.finrank ℂ U = 0 := Nat.eq_zero_of_le_zero hle
      exact Submodule.finrank_eq_zero.mp h0
    refine ⟨0, U.zero_mem, fun u hu => ?_⟩
    rw [hbot] at hu
    have hu0 : u = 0 := hu
    subst hu0
    have := hsmulL 0 (y - 0) 0; simpa using this
  | succ n ih =>
    intro U hfin hle y
    by_cases hbot : U = ⊥
    · refine ⟨0, U.zero_mem, fun u hu => ?_⟩
      rw [hbot] at hu
      have hu0 : u = 0 := hu
      subst hu0
      have := hsmulL 0 (y - 0) 0; simpa using this
    · have hne : ∃ e ∈ U, e ≠ (0 : E) := by
        by_contra hc
        apply hbot; ext u; simp only [Submodule.mem_bot]
        constructor
        · intro hu; by_contra hu0; exact hc ⟨u, hu, hu0⟩
        · rintro rfl; exact U.zero_mem
      rcases hne with ⟨e, heU, he0⟩
      have hee : ip e e ≠ 0 := fun h => he0 (hpos e h)
      let f : E →ₗ[ℂ] ℂ := {
        toFun := fun u => ip e u
        map_add' := fun a b => haddR e a b
        map_smul' := fun c a => by simp [hsmulR]
      }
      let U' : Submodule ℂ E := U ⊓ LinearMap.ker f
      have hU'le : U' ≤ U := inf_le_left
      have hlt : U' < U := lt_of_le_of_ne hU'le (fun heq => by
        have heU' : e ∈ U' := heq ▸ heU
        exact hee heU'.2)
      have hlt_fr : Module.finrank ℂ U' < Module.finrank ℂ U := by
        by_contra hge
        have hle : Module.finrank ℂ U' ≤ Module.finrank ℂ U :=
          Submodule.finrank_mono hU'le
        have heq : U' = U := Submodule.eq_of_le_of_finrank_eq hU'le (le_antisymm hle (by omega))
        exact hlt.ne heq
      have hU'fin : Module.Finite ℂ U' :=
        Module.Finite.of_injective (Submodule.inclusion hU'le) (Submodule.inclusion_injective hU'le)
      let c0 : ℂ := ip e y / ip e e
      obtain ⟨w', hw'U', hperp⟩ := ih U' hU'fin (by omega) (y - c0 • e)
      refine ⟨c0 • e + w', U.add_mem (U.smul_mem c0 heU) hw'U'.1, fun u hu => ?_⟩
      have hsub_eq : y - (c0 • e + w') = (y - c0 • e) - w' := by abel
      rw [hsub_eq]
      let cu : ℂ := ip e u / ip e e
      have hu' : u - cu • e ∈ U' := by
        refine ⟨U.sub_mem hu (U.smul_mem cu heU), ?_⟩
        change ip e (u - cu • e) = 0
        rw [hsubR, hsmulR]; dsimp [cu]; field_simp; ring
      have he_r : ip e ((y - c0 • e) - w') = 0 := by
        rw [hsubR, hsubR, hsmulR, show ip e w' = 0 from hw'U'.2]
        dsimp [c0]; field_simp; ring
      have hu_decomp : u = cu • e + (u - cu • e) := by abel
      conv_lhs => rw [hu_decomp]
      rw [haddL, hsmulL, he_r, hperp _ hu', mul_zero, add_zero]

private lemma sigma_irred (W : Submodule ℂ (Fin 3 → ℂ))
    (hinv : ∀ g : GL (Fin 3) (ZMod 2), ∀ v ∈ W, (sigma g).val.mulVec v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  have hfr_le : Module.finrank ℂ W ≤ 3 := by
    have := Submodule.finrank_le W
    simpa [Module.finrank_fin_fun] using this
  have h1d : ∀ (U : Submodule ℂ (Fin 3 → ℂ)),
      (∀ g : GL (Fin 3) (ZMod 2), ∀ v ∈ U, (sigma g).val.mulVec v ∈ U) →
      Module.finrank ℂ U = 1 → False := by
    intro U hU h1
    have hne : ∃ v ∈ U, v ≠ (0 : Fin 3 → ℂ) := by
      by_contra hc
      have hbot : U = ⊥ := by
        ext u; simp only [Submodule.mem_bot]
        exact ⟨fun hu => by by_contra h0; exact hc ⟨u, hu, h0⟩, fun h => h ▸ U.zero_mem⟩
      rw [hbot, finrank_bot] at h1; omega
    rcases hne with ⟨v, hvU, hv0⟩
    have hspan : U = Submodule.span ℂ {v} := by
      refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
      · rw [Submodule.span_singleton_le_iff_mem]; exact hvU
      · rw [finrank_span_singleton hv0, h1]
    have heig : ∀ g : GL (Fin 3) (ZMod 2), ∃ c : ℂ, (sigma g).val.mulVec v = c • v := fun g => by
      have hm : (sigma g).val.mulVec v ∈ Submodule.span ℂ {v} := hspan ▸ hU g v hvU
      rw [Submodule.mem_span_singleton] at hm
      exact hm.imp fun _ h => h.symm
    obtain ⟨c1, hc1⟩ := heig fE12
    obtain ⟨c2, hc2⟩ := heig fE32
    obtain ⟨c3, hc3⟩ := heig fE23
    exact sigma_no_common_eig hv0 hc1 hc2 hc3
  have hcases : Module.finrank ℂ W = 0 ∨ Module.finrank ℂ W = 1 ∨
      Module.finrank ℂ W = 2 ∨ Module.finrank ℂ W = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · exact Or.inl (Submodule.finrank_eq_zero.mp h0)
  · exact (h1d W hinv h1).elim
  · exfalso
    let Wp : Submodule ℂ (Fin 3 → ℂ) := {
      carrier := {x | ∀ u ∈ W, ipC u x = 0}
      add_mem' := fun {a b} ha hb u hu => by rw [ipC_add_right, ha u hu, hb u hu, add_zero]
      zero_mem' := fun u _ => ipC_zero_right u
      smul_mem' := fun c {a} ha u hu => by rw [ipC_smul_right, ha u hu, mul_zero]
    }
    have hWp_inv : ∀ g : GL (Fin 3) (ZMod 2), ∀ x ∈ Wp, (sigma g).val.mulVec x ∈ Wp := by
      intro g x hx u hu
      have hgu : (sigma g⁻¹).val.mulVec u ∈ W := hinv g⁻¹ u hu
      have heq : ipC u ((sigma g).val.mulVec x) = ipC ((sigma g⁻¹).val.mulVec u) x := by
        rw [← sigma_unitary g ((sigma g⁻¹).val.mulVec u) x, Matrix.mulVec_mulVec]
        have h1 : (sigma g).val * (sigma g⁻¹).val = 1 := by
          have hg : sigma g * sigma g⁻¹ = 1 := by rw [← sigma_mul, mul_inv_cancel, sigma_one]
          exact congrArg Units.val hg
        rw [h1, Matrix.one_mulVec]
      rw [heq]; exact hx _ hgu
    have hdisj : W ⊓ Wp = ⊥ := by
      ext u; simp only [Submodule.mem_inf, Submodule.mem_bot]
      exact ⟨fun ⟨huW, huWp⟩ => ipC_self_eq_zero (huWp u huW),
        fun h => h ▸ ⟨W.zero_mem, Wp.zero_mem⟩⟩
    have hsum : Module.finrank ℂ W + Module.finrank ℂ Wp = 3 := by
      let e : (W × Wp) →ₗ[ℂ] (Fin 3 → ℂ) := {
        toFun := fun p => p.1.1 + p.2.1
        map_add' := fun a b => by
          change (a.1.1 + b.1.1) + (a.2.1 + b.2.1) = (a.1.1 + a.2.1) + (b.1.1 + b.2.1)
          abel
        map_smul' := fun c a => by
          change c • a.1.1 + c • a.2.1 = c • (a.1.1 + a.2.1)
          exact (smul_add c a.1.1 a.2.1).symm
      }
      have hinj : Function.Injective e := by
        intro a b hab
        have hdiff : a.1.1 - b.1.1 = b.2.1 - a.2.1 := by
          have : a.1.1 + a.2.1 = b.1.1 + b.2.1 := hab
          ext i; have hi := congrFun this i; change a.1.1 i + a.2.1 i = b.1.1 i + b.2.1 i at hi
          change a.1.1 i - b.1.1 i = b.2.1 i - a.2.1 i; linear_combination hi
        have hmem : a.1.1 - b.1.1 ∈ W ⊓ Wp :=
          ⟨W.sub_mem a.1.2 b.1.2, hdiff ▸ Wp.sub_mem b.2.2 a.2.2⟩
        rw [hdisj, Submodule.mem_bot] at hmem
        have h1 : a.1 = b.1 := Subtype.ext (sub_eq_zero.mp hmem)
        have h2 : a.2 = b.2 := Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans hmem)).symm
        exact Prod.ext h1 h2
      have hsurj : Function.Surjective e := by
        intro x
        obtain ⟨w, hwW, hperp⟩ := exists_orth_proj ipC ipC_add_right ipC_smul_right
          ipC_add_left ipC_smul_left (fun _ h => ipC_self_eq_zero h) W x
        exact ⟨(⟨w, hwW⟩, ⟨x - w, hperp⟩), by change w + (x - w) = x; abel⟩
      have hfr := (LinearEquiv.ofBijective e ⟨hinj, hsurj⟩).finrank_eq
      rw [Module.finrank_prod, Module.finrank_fin_fun] at hfr
      exact hfr
    exact h1d Wp hWp_inv (by omega)
  · apply Or.inr
    exact Submodule.eq_top_of_finrank_eq (by rw [h3, Module.finrank_fin_fun])

private lemma sigma_schur (T : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
    (hcomm : ∀ g : GL (Fin 3) (ZMod 2), ∀ v : Fin 3 → ℂ,
      T ((sigma g).val.mulVec v) = (sigma g).val.mulVec (T v)) :
    ∃ c : ℂ, ∀ v : Fin 3 → ℂ, T v = c • v := by
  let u : Fin 3 → ℂ := T vecW
  have hu12 : (sigma fE12).val.mulVec u = -u := by
    change (sigma fE12).val.mulVec (T vecW) = -(T vecW)
    rw [← hcomm fE12 vecW, sigma_fE12_vecW, map_neg]
  have hu13 : (sigma fE13).val.mulVec u = u := by
    change (sigma fE13).val.mulVec (T vecW) = T vecW
    rw [← hcomm fE13 vecW, sigma_fE13_vecW]
  have hu1 : u 1 = 0 := by
    have h := congrFun hu12 1
    rw [sigma_mulVec_fE12] at h
    change u 1 = -(u 1) at h
    linear_combination h / 2
  have hu2 : u 2 = -(u 0) * omegaC := by
    have h := congrFun hu13 0
    rw [sigma_mulVec_fE13] at h
    change -(u 0) + omegaC * u 1 + (-1 + omegaC) * u 2 = u 0 at h
    linear_combination (-omegaC * h + omegaC ^ 2 * hu1 + u 2 * omegaC_sq) / 2
  let c : ℂ := -(u 0)
  have hTw : T vecW = c • vecW := by
    ext i; fin_cases i
    · change u 0 = -(u 0) * (-1); ring
    · change u 1 = -(u 0) * 0; rw [hu1]; ring
    · change u 2 = -(u 0) * omegaC; exact hu2
  have hker_ne : LinearMap.ker (T - c • LinearMap.id) ≠ ⊥ := by
    intro hbot
    have hmem : vecW ∈ LinearMap.ker (T - c • LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hTw,
        sub_self]
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrFun hmem 0
    change (-1 : ℂ) = 0 at h0
    norm_num at h0
  have hker_inv : ∀ g : GL (Fin 3) (ZMod 2), ∀ v ∈ LinearMap.ker (T - c • LinearMap.id),
      (sigma g).val.mulVec v ∈ LinearMap.ker (T - c • LinearMap.id) := by
    intro g v hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hv ⊢
    rw [hcomm g v, hv, Matrix.mulVec_smul]
  have hker_top : LinearMap.ker (T - c • LinearMap.id) = ⊤ :=
    (sigma_irred _ hker_inv).resolve_left hker_ne
  refine ⟨c, fun v => ?_⟩
  have hv : v ∈ LinearMap.ker (T - c • LinearMap.id) := hker_top ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hv
  exact hv

/-! #### The subgroup `Z · K` and inflated representation `sigmaZK` -/

private noncomputable def scalarQ : ℚ_[2]ˣ →* GL (Fin 3) ℚ_[2] :=
  Units.map (Matrix.scalar (Fin 3)).toMonoidHom

private lemma scalarQ_val (z : ℚ_[2]ˣ) :
    (scalarQ z).val = (z.val : ℚ_[2]) • (1 : Matrix (Fin 3) (Fin 3) ℚ_[2]) := by
  ext i j; simp [scalarQ, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

private lemma scalarQ_comm (z : ℚ_[2]ˣ) (g : GL (Fin 3) ℚ_[2]) :
    scalarQ z * g = g * scalarQ z := by
  apply Units.ext
  change (scalarQ z).val * g.val = g.val * (scalarQ z).val
  rw [scalarQ_val, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

private noncomputable def ZK : Subgroup (GL (Fin 3) ℚ_[2]) where
  carrier := {g | ∃ (z : ℚ_[2]ˣ) (k : GL (Fin 3) ℤ_[2]), g = scalarQ z * embedK k}
  one_mem' := ⟨1, 1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨z1, k1, rfl⟩ ⟨z2, k2, rfl⟩
    refine ⟨z1 * z2, k1 * k2, ?_⟩
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (embedK k1), ← scalarQ_comm z2 (embedK k1),
      mul_assoc, ← mul_assoc]
  inv_mem' := by
    rintro _ ⟨z, k, rfl⟩
    refine ⟨z⁻¹, k⁻¹, ?_⟩
    rw [mul_inv_rev, ← map_inv, ← map_inv, scalarQ_comm]

private lemma embedK_det_norm_one (k : GL (Fin 3) ℤ_[2]) : ‖(embedK k).val.det‖ = 1 := by
  have h1 : ‖(embedK k).val.det‖ ≤ 1 := by
    change ‖(k.val.map (algebraMap ℤ_[2] ℚ_[2])).det‖ ≤ 1
    rw [det_map_padicInt]; exact PadicInt.norm_le_one _
  have h2 : ‖(embedK k⁻¹).val.det‖ ≤ 1 := by
    change ‖((k⁻¹).val.map (algebraMap ℤ_[2] ℚ_[2])).det‖ ≤ 1
    rw [det_map_padicInt]; exact PadicInt.norm_le_one _
  have hprod : ‖(embedK k).val.det‖ * ‖(embedK k⁻¹).val.det‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul]
    have : (embedK k).val * (embedK k⁻¹).val = 1 := by
      change (embedK k * embedK k⁻¹).val = 1; rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [this, Matrix.det_one, norm_one]
  nlinarith [norm_nonneg (embedK k).val.det, norm_nonneg (embedK k⁻¹).val.det]

private lemma scalarQ_det (z : ℚ_[2]ˣ) : (scalarQ z).val.det = z.val ^ 3 := by
  rw [scalarQ_val, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

private lemma redK1_eq_of_zk_eq {z1 z2 : ℚ_[2]ˣ} {k1 k2 : GL (Fin 3) ℤ_[2]}
    (h : scalarQ z1 * embedK k1 = scalarQ z2 * embedK k2) : redK1 k1 = redK1 k2 := by
  have heq : scalarQ (z1 * z2⁻¹) = embedK (k2 * k1⁻¹) := by
    rw [map_mul, map_inv, map_mul, map_inv]
    calc scalarQ z1 * (scalarQ z2)⁻¹
        = (scalarQ z1 * embedK k1) * (embedK k1)⁻¹ * (scalarQ z2)⁻¹ := by group
      _ = (scalarQ z2 * embedK k2) * (embedK k1)⁻¹ * (scalarQ z2)⁻¹ := by rw [h]
      _ = embedK k2 * (embedK k1)⁻¹ := by
          have hc := scalarQ_comm z2 (embedK k2 * (embedK k1)⁻¹)
          calc (scalarQ z2 * embedK k2) * (embedK k1)⁻¹ * (scalarQ z2)⁻¹
              = scalarQ z2 * (embedK k2 * (embedK k1)⁻¹) * (scalarQ z2)⁻¹ := by
                simp only [mul_assoc]
            _ = (embedK k2 * (embedK k1)⁻¹) * scalarQ z2 * (scalarQ z2)⁻¹ := by rw [hc]
            _ = embedK k2 * (embedK k1)⁻¹ := mul_inv_cancel_right _ _
  have hd : ‖(z1 * z2⁻¹ : ℚ_[2]ˣ).val‖ ^ 3 = 1 := by
    rw [← norm_pow, ← scalarQ_det, heq, embedK_det_norm_one]
  have hz : ‖(z1 * z2⁻¹ : ℚ_[2]ˣ).val‖ = 1 := by
    have hnn : 0 ≤ ‖(z1 * z2⁻¹ : ℚ_[2]ˣ).val‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖(z1 * z2⁻¹ : ℚ_[2]ˣ).val‖ - 1)]
  obtain ⟨u, hu⟩ := padic2_unit_of_norm_eq_one hz
  have hk_val : ∀ i j : Fin 3, (k2 * k1⁻¹).val i j = if i = j then u.val else 0 := by
    intro i j
    apply Subtype.ext
    have hij : (embedK (k2 * k1⁻¹)).val i j = (scalarQ (z1 * z2⁻¹)).val i j :=
      congrArg (fun X : GL (Fin 3) ℚ_[2] => X.val i j) heq.symm
    change ((k2 * k1⁻¹).val i j : ℚ_[2]) = (scalarQ (z1 * z2⁻¹)).val i j at hij
    rw [hij, scalarQ_val, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ← hu]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hr : redK1 (k2 * k1⁻¹) = 1 := by
    apply Units.ext; ext i j
    change PadicInt.toZMod ((k2 * k1⁻¹).val i j) = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j
    rw [hk_val]
    have hu1 : PadicInt.toZMod u.val = 1 := by
      have := zmod2_unit_eq_one (Units.map PadicInt.toZMod.toMonoidHom u)
      exact congrArg Units.val this
    by_cases h : i = j <;> simp [h, hu1, Matrix.one_apply]
  rw [map_mul, map_inv, mul_inv_eq_one] at hr
  exact hr.symm

private noncomputable def sigmaZK : ZK →* GL (Fin 3) ℂ where
  toFun h := sigma (redK1 (Classical.choose (Classical.choose_spec h.2)))
  map_one' := by
    have hspec := Classical.choose_spec (Classical.choose_spec (ZK.one_mem))
    have h1 : (1 : GL (Fin 3) ℚ_[2]) = scalarQ 1 * embedK 1 := by simp
    rw [redK1_eq_of_zk_eq (hspec.symm.trans h1), map_one, sigma_one]
  map_mul' a b := by
    set za := Classical.choose a.2
    set ka := Classical.choose (Classical.choose_spec a.2)
    have ha : a.1 = scalarQ za * embedK ka := Classical.choose_spec (Classical.choose_spec a.2)
    set zb := Classical.choose b.2
    set kb := Classical.choose (Classical.choose_spec b.2)
    have hb : b.1 = scalarQ zb * embedK kb := Classical.choose_spec (Classical.choose_spec b.2)
    set zab := Classical.choose (a * b).2
    set kab := Classical.choose (Classical.choose_spec (a * b).2)
    have hab : (a * b).1 = scalarQ zab * embedK kab :=
      Classical.choose_spec (Classical.choose_spec (a * b).2)
    have hprod : scalarQ zab * embedK kab = scalarQ (za * zb) * embedK (ka * kb) := by
      rw [← hab]; change a.1 * b.1 = _; rw [ha, hb, map_mul, map_mul]
      rw [mul_assoc, ← mul_assoc (embedK ka), ← scalarQ_comm zb, mul_assoc, ← mul_assoc]
    change sigma (redK1 kab) = sigma (redK1 ka) * sigma (redK1 kb)
    rw [redK1_eq_of_zk_eq hprod, map_mul, sigma_mul]

private lemma sigmaZK_mk (z : ℚ_[2]ˣ) (k : GL (Fin 3) ℤ_[2]) :
    sigmaZK ⟨scalarQ z * embedK k, ⟨z, k, rfl⟩⟩ = sigma (redK1 k) := by
  have hs : scalarQ z * embedK k =
      scalarQ (Classical.choose (⟨z, k, rfl⟩ : scalarQ z * embedK k ∈ ZK)) *
      embedK (Classical.choose (Classical.choose_spec (⟨z, k, rfl⟩ : scalarQ z * embedK k ∈ ZK))) :=
    Classical.choose_spec (Classical.choose_spec (⟨z, k, rfl⟩ : scalarQ z * embedK k ∈ ZK))
  exact congrArg sigma (redK1_eq_of_zk_eq hs.symm)

private lemma sigmaZK_embedK (k : GL (Fin 3) ℤ_[2]) :
    sigmaZK ⟨embedK k, ⟨1, k, by simp⟩⟩ = sigma (redK1 k) := by
  have heq : (⟨embedK k, ⟨1, k, by simp⟩⟩ : ZK) = ⟨scalarQ 1 * embedK k, ⟨1, k, rfl⟩⟩ := by
    apply Subtype.ext; simp
  rw [heq, sigmaZK_mk]

private lemma sigmaZK_unitary (h : ZK) (u v : Fin 3 → ℂ) :
    ipC ((sigmaZK h).val.mulVec u) ((sigmaZK h).val.mulVec v) = ipC u v :=
  sigma_unitary _ u v

private lemma mem_K_of_zk_det_one {g : GL (Fin 3) ℚ_[2]} (hzk : g ∈ ZK)
    (hdet : ‖g.val.det‖ = 1) : ∃ k : GL (Fin 3) ℤ_[2], embedK k = g := by
  rcases hzk with ⟨z, k, rfl⟩
  have h1 : ‖(scalarQ z * embedK k).val.det‖ = 1 := hdet
  change ‖((scalarQ z).val * (embedK k).val).det‖ = 1 at h1
  rw [Matrix.det_mul, norm_mul, embedK_det_norm_one, mul_one, scalarQ_det, norm_pow] at h1
  have hz : ‖z.val‖ = 1 := by
    have hnn : 0 ≤ ‖z.val‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖z.val‖ - 1)]
  obtain ⟨u, hu⟩ := padic2_unit_of_norm_eq_one hz
  refine ⟨diagUnitZ (fun _ => u) * k, ?_⟩
  rw [map_mul]; congr 1
  apply Units.ext; ext i j
  change algebraMap ℤ_[2] ℚ_[2] ((diagUnitZ (fun _ => u)).val i j) = (scalarQ z).val i j
  rw [scalarQ_val, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  change algebraMap ℤ_[2] ℚ_[2] (Matrix.diagonal (fun _ : Fin 3 => u.val) i j) = _
  by_cases h : i = j <;> simp [h, hu]

/-! #### Right cosets `ZK \ G` and compact induction `cInd` -/

private noncomputable def zkSetoid : Setoid (GL (Fin 3) ℚ_[2]) where
  r a b := a * b⁻¹ ∈ ZK
  iseqv := {
    refl := fun a => by rw [mul_inv_cancel]; exact ZK.one_mem
    symm := fun {a b} h => by
      have := ZK.inv_mem h; rwa [mul_inv_rev, inv_inv] at this
    trans := fun {a b c} h1 h2 => by
      have := ZK.mul_mem h1 h2; rwa [mul_assoc, inv_mul_cancel_left] at this
  }

private abbrev ZKCoset := Quotient zkSetoid

private lemma zk_rel_iff (a b : GL (Fin 3) ℚ_[2]) :
    zkSetoid.r a b ↔ ∃ h : ZK, a = h.1 * b := by
  constructor
  · intro h; exact ⟨⟨a * b⁻¹, h⟩, by simp [mul_assoc]⟩
  · rintro ⟨h, rfl⟩; change h.1 * b * b⁻¹ ∈ ZK; rw [mul_inv_cancel_right]; exact h.2

private def isEquivCInd (f : GL (Fin 3) ℚ_[2] → (Fin 3 → ℂ)) : Prop :=
  ∀ (h : ZK) (g : GL (Fin 3) ℚ_[2]), f (h.1 * g) = (sigmaZK h).val.mulVec (f g)

private lemma equiv_ne_zero_iff {f : GL (Fin 3) ℚ_[2] → (Fin 3 → ℂ)}
    (hf : isEquivCInd f) {a b : GL (Fin 3) ℚ_[2]} (hab : zkSetoid.r a b) :
    f a ≠ 0 ↔ f b ≠ 0 := by
  rw [zk_rel_iff] at hab
  rcases hab with ⟨h, rfl⟩
  rw [hf h b]
  constructor
  · intro hne hb; rw [hb, Matrix.mulVec_zero] at hne; exact hne rfl
  · intro hb h0
    apply hb
    have := congrArg (sigmaZK h⁻¹).val.mulVec h0
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec] at this
    change (sigmaZK h⁻¹ * sigmaZK h).val.mulVec (f b) = 0 at this
    rw [← map_mul, inv_mul_cancel, map_one] at this
    simpa using this

private def cosetSupport (f : GL (Fin 3) ℚ_[2] → (Fin 3 → ℂ)) : Set ZKCoset :=
  {c | ∃ g : GL (Fin 3) ℚ_[2], Quotient.mk zkSetoid g = c ∧ f g ≠ 0}

private lemma mem_cosetSupport_mk {f : GL (Fin 3) ℚ_[2] → (Fin 3 → ℂ)} (hf : isEquivCInd f)
    (g : GL (Fin 3) ℚ_[2]) : Quotient.mk zkSetoid g ∈ cosetSupport f ↔ f g ≠ 0 := by
  constructor
  · rintro ⟨g', hq, hne⟩
    exact (equiv_ne_zero_iff hf (Quotient.exact hq)).mp hne
  · intro hne; exact ⟨g, rfl, hne⟩

private structure CInd where
  toFun : GL (Fin 3) ℚ_[2] → (Fin 3 → ℂ)
  equiv : isEquivCInd toFun
  finSupp : (cosetSupport toFun).Finite

private lemma cind_ext {f g : CInd} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; simp only [CInd.mk.injEq]; funext x; exact h x

private noncomputable instance instAddCommGroupCInd : AddCommGroup CInd where
  zero := {
    toFun := fun _ => 0
    equiv := fun _ _ => by simp [Matrix.mulVec_zero]
    finSupp := by
      have : cosetSupport (fun _ => (0 : Fin 3 → ℂ)) = ∅ := by ext c; simp [cosetSupport]
      rw [this]; exact Set.finite_empty
  }
  add f g := {
    toFun := fun x => f.toFun x + g.toFun x
    equiv := fun h x => by dsimp only; rw [f.equiv, g.equiv, ← Matrix.mulVec_add]
    finSupp := by
      refine (f.finSupp.union g.finSupp).subset ?_
      rintro c ⟨x, rfl, hne⟩
      by_cases hf : f.toFun x = 0
      · right; refine ⟨x, rfl, fun hg => hne (by simp [hf, hg])⟩
      · left; exact ⟨x, rfl, hf⟩
  }
  neg f := {
    toFun := fun x => -f.toFun x
    equiv := fun h x => by dsimp only; rw [f.equiv, ← Matrix.mulVec_neg]
    finSupp := by
      refine f.finSupp.subset ?_
      rintro c ⟨x, rfl, hne⟩; exact ⟨x, rfl, fun hf => hne (by simp [hf])⟩
  }
  sub f g := {
    toFun := fun x => f.toFun x - g.toFun x
    equiv := fun h x => by dsimp only; rw [f.equiv, g.equiv, ← Matrix.mulVec_sub]
    finSupp := by
      refine (f.finSupp.union g.finSupp).subset ?_
      rintro c ⟨x, rfl, hne⟩
      by_cases hf : f.toFun x = 0
      · right; refine ⟨x, rfl, fun hg => hne (by simp [hf, hg])⟩
      · left; exact ⟨x, rfl, hf⟩
  }
  nsmul n f := {
    toFun := fun x => n • f.toFun x
    equiv := fun h x => by dsimp only; rw [f.equiv, ← Matrix.mulVec_smul]
    finSupp := by
      refine f.finSupp.subset ?_
      rintro c ⟨x, rfl, hne⟩; exact ⟨x, rfl, fun hf => hne (by simp [hf])⟩
  }
  zsmul n f := {
    toFun := fun x => n • f.toFun x
    equiv := fun h x => by dsimp only; rw [f.equiv, ← Matrix.mulVec_smul]
    finSupp := by
      refine f.finSupp.subset ?_
      rintro c ⟨x, rfl, hne⟩; exact ⟨x, rfl, fun hf => hne (by simp [hf])⟩
  }
  nsmul_zero _ := cind_ext fun _ => zero_nsmul _
  nsmul_succ _ _ := cind_ext fun _ => succ_nsmul _ _
  zsmul_zero' _ := cind_ext fun _ => zero_zsmul _
  zsmul_succ' n f := cind_ext fun x => by
    change ((n + 1 : ℕ) : ℤ) • f.toFun x = (n : ℤ) • f.toFun x + f.toFun x
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n f := cind_ext fun x => by
    change Int.negSucc n • f.toFun x = -(((n + 1 : ℕ) : ℤ) • f.toFun x)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one]
  add_assoc _ _ _ := cind_ext fun _ => add_assoc _ _ _
  zero_add _ := cind_ext fun _ => zero_add _
  add_zero _ := cind_ext fun _ => add_zero _
  neg_add_cancel _ := cind_ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := cind_ext fun _ => sub_eq_add_neg _ _
  add_comm _ _ := cind_ext fun _ => add_comm _ _

private noncomputable instance instModuleCInd : Module ℂ CInd where
  smul c f := {
    toFun := fun x => c • f.toFun x
    equiv := fun h x => by dsimp only; rw [f.equiv, ← Matrix.mulVec_smul]
    finSupp := by
      refine f.finSupp.subset ?_
      rintro q ⟨x, rfl, hne⟩; exact ⟨x, rfl, fun hf => hne (by simp [hf])⟩
  }
  one_smul _ := cind_ext fun _ => one_smul _ _
  mul_smul _ _ _ := cind_ext fun _ => mul_smul _ _ _
  smul_zero _ := cind_ext fun _ => smul_zero _
  smul_add _ _ _ := cind_ext fun _ => smul_add _ _ _
  add_smul _ _ _ := cind_ext fun _ => add_smul _ _ _
  zero_smul _ := cind_ext fun _ => zero_smul _ _

private lemma cind_zero_apply (x : GL (Fin 3) ℚ_[2]) : (0 : CInd).toFun x = 0 := rfl
private lemma cind_add_apply (f g : CInd) (x : GL (Fin 3) ℚ_[2]) :
    (f + g).toFun x = f.toFun x + g.toFun x := rfl
private lemma cind_sub_apply (f g : CInd) (x : GL (Fin 3) ℚ_[2]) :
    (f - g).toFun x = f.toFun x - g.toFun x := rfl
private lemma cind_neg_apply (f : CInd) (x : GL (Fin 3) ℚ_[2]) :
    (-f).toFun x = -f.toFun x := rfl
private lemma cind_smul_apply (c : ℂ) (f : CInd) (x : GL (Fin 3) ℚ_[2]) :
    (c • f).toFun x = c • f.toFun x := rfl

private lemma cind_sum_apply {ι : Type*} (s : Finset ι) (F : ι → CInd) (x : GL (Fin 3) ℚ_[2]) :
    (∑ i ∈ s, F i).toFun x = ∑ i ∈ s, (F i).toFun x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cind_zero_apply]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cind_add_apply, ih]

private noncomputable def rightMulCoset (g : GL (Fin 3) ℚ_[2]) : ZKCoset ≃ ZKCoset where
  toFun := Quotient.lift (fun x => Quotient.mk zkSetoid (x * g)) (fun a b hab =>
    Quotient.sound (by
      change (a * g) * (b * g)⁻¹ ∈ ZK
      rw [mul_inv_rev, ← mul_assoc, mul_assoc a, mul_inv_cancel, mul_one]; exact hab))
  invFun := Quotient.lift (fun x => Quotient.mk zkSetoid (x * g⁻¹)) (fun a b hab =>
    Quotient.sound (by
      change (a * g⁻¹) * (b * g⁻¹)⁻¹ ∈ ZK
      rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc a, inv_mul_cancel, mul_one]; exact hab))
  left_inv := Quotient.ind fun x => Quotient.sound (by
    change (x * g * g⁻¹) * x⁻¹ ∈ ZK; simp [ZK.one_mem])
  right_inv := Quotient.ind fun x => Quotient.sound (by
    change (x * g⁻¹ * g) * x⁻¹ ∈ ZK; simp [ZK.one_mem])

private noncomputable def piRep : GL (Fin 3) ℚ_[2] →* (CInd →ₗ[ℂ] CInd) where
  toFun g := {
    toFun := fun f => {
      toFun := fun x => f.toFun (x * g)
      equiv := fun h x => by dsimp only; rw [mul_assoc, f.equiv]
      finSupp := by
        have hsub : cosetSupport (fun x => f.toFun (x * g)) ⊆
            (rightMulCoset g⁻¹) '' cosetSupport f.toFun := by
          rintro c ⟨x, rfl, hne⟩
          refine ⟨Quotient.mk zkSetoid (x * g), ⟨x * g, rfl, hne⟩, ?_⟩
          apply Quotient.sound
          change (x * g * g⁻¹) * x⁻¹ ∈ ZK; simp [ZK.one_mem]
        exact (f.finSupp.image _).subset hsub
    }
    map_add' := fun _ _ => cind_ext fun _ => rfl
    map_smul' := fun _ _ => cind_ext fun _ => rfl
  }
  map_one' := by ext f; apply cind_ext; intro x; simp
  map_mul' g1 g2 := by
    ext f; apply cind_ext; intro x
    change f.toFun (x * (g1 * g2)) = f.toFun (x * g1 * g2)
    rw [mul_assoc]

private lemma piRep_apply (g : GL (Fin 3) ℚ_[2]) (f : CInd) (x : GL (Fin 3) ℚ_[2]) :
    (piRep g f).toFun x = f.toFun (x * g) := rfl

open Classical in
private noncomputable def indVec (g : GL (Fin 3) ℚ_[2]) (v : Fin 3 → ℂ) : CInd where
  toFun x := if hx : x * g⁻¹ ∈ ZK then (sigmaZK ⟨x * g⁻¹, hx⟩).val.mulVec v else 0
  equiv h x := by
    dsimp only
    have hiff : (h.1 * x) * g⁻¹ ∈ ZK ↔ x * g⁻¹ ∈ ZK := by
      rw [mul_assoc]
      exact ⟨fun hm => by have := ZK.mul_mem (ZK.inv_mem h.2) hm; rwa [inv_mul_cancel_left] at this,
        fun hm => ZK.mul_mem h.2 hm⟩
    by_cases hx : x * g⁻¹ ∈ ZK
    · have hhx : (h.1 * x) * g⁻¹ ∈ ZK := hiff.mpr hx
      simp only [hx, hhx, ↓reduceDIte]
      have hmul : (⟨(h.1 * x) * g⁻¹, hhx⟩ : ZK) = h * ⟨x * g⁻¹, hx⟩ := by
        apply Subtype.ext; change h.1 * x * g⁻¹ = h.1 * (x * g⁻¹); rw [mul_assoc]
      rw [hmul, map_mul]
      exact (Matrix.mulVec_mulVec _ _ _).symm
    · have hhx : (h.1 * x) * g⁻¹ ∉ ZK := fun hm => hx (hiff.mp hm)
      simp only [hx, hhx, ↓reduceDIte, Matrix.mulVec_zero]
  finSupp := by
    refine (Set.finite_singleton (Quotient.mk zkSetoid g)).subset ?_
    rintro c ⟨x, rfl, hne⟩
    simp only [Set.mem_singleton_iff]
    by_contra hq
    have hx : x * g⁻¹ ∉ ZK := fun hm => hq (Quotient.sound hm)
    exact hne (by simp [hx])

private lemma indVec_self (g : GL (Fin 3) ℚ_[2]) (v : Fin 3 → ℂ) :
    (indVec g v).toFun g = v := by
  have hg : g * g⁻¹ ∈ ZK := by rw [mul_inv_cancel]; exact ZK.one_mem
  simp only [indVec, hg, ↓reduceDIte]
  have : (⟨g * g⁻¹, hg⟩ : ZK) = 1 := Subtype.ext (mul_inv_cancel g)
  rw [this, map_one]; simp

private lemma indVec_of_not_mem (g x : GL (Fin 3) ℚ_[2]) (v : Fin 3 → ℂ) (hx : x * g⁻¹ ∉ ZK) :
    (indVec g v).toFun x = 0 := by
  simp only [indVec, hx, ↓reduceDIte]

private lemma piRep_indVec (x g : GL (Fin 3) ℚ_[2]) (v : Fin 3 → ℂ) :
    piRep x (indVec g v) = indVec (g * x⁻¹) v := by
  apply cind_ext; intro y
  rw [piRep_apply]
  have heq : (y * x) * g⁻¹ = y * (g * x⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv, mul_assoc]
  change (indVec g v).toFun (y * x) = (indVec (g * x⁻¹) v).toFun y
  unfold indVec; dsimp only
  by_cases h1 : y * x * g⁻¹ ∈ ZK
  · have h2 : y * (g * x⁻¹)⁻¹ ∈ ZK := heq ▸ h1
    simp only [h1, h2, ↓reduceDIte]
    have hs : (⟨y * x * g⁻¹, h1⟩ : ZK) = ⟨y * (g * x⁻¹)⁻¹, h2⟩ := Subtype.ext heq
    rw [hs]
  · have h2 : y * (g * x⁻¹)⁻¹ ∉ ZK := fun hm => h1 (heq.symm ▸ hm)
    simp only [h1, h2, ↓reduceDIte]

private lemma cind_eq_sum_indVec (f : CInd) :
    f = ∑ c ∈ f.finSupp.toFinset, indVec (Quotient.out c) (f.toFun (Quotient.out c)) := by
  apply cind_ext; intro x
  rw [cind_sum_apply]
  by_cases hfx : f.toFun x = 0
  · rw [hfx]; symm; apply Finset.sum_eq_zero; intro c _
    by_cases hx : x * (Quotient.out c)⁻¹ ∈ ZK
    · have hr : zkSetoid.r x (Quotient.out c) := hx
      have h0 : f.toFun (Quotient.out c) = 0 := by
        by_contra hne
        exact ((equiv_ne_zero_iff f.equiv hr).mpr hne) hfx
      simp [indVec, h0, Matrix.mulVec_zero]
    · exact indVec_of_not_mem _ _ _ hx
  · have hmem : Quotient.mk zkSetoid x ∈ f.finSupp.toFinset := by
      rw [Set.Finite.mem_toFinset]; exact ⟨x, rfl, hfx⟩
    rw [Finset.sum_eq_single (Quotient.mk zkSetoid x)]
    · set y := Quotient.out (Quotient.mk zkSetoid x)
      have hr : zkSetoid.r x y := Quotient.exact (Quotient.out_eq _).symm
      rcases (zk_rel_iff _ _).mp hr with ⟨h, hh⟩
      have hx : x * y⁻¹ ∈ ZK := hr
      simp only [indVec, hx, ↓reduceDIte]
      have heq : (⟨x * y⁻¹, hx⟩ : ZK) = h := by
        apply Subtype.ext; change x * y⁻¹ = h.1; rw [hh, mul_inv_cancel_right]
      rw [heq, ← f.equiv, ← hh]
    · intro c _ hne
      apply indVec_of_not_mem; intro hx
      exact hne ((Quotient.sound hx).trans (Quotient.out_eq c)).symm
    · intro h; exact (h hmem).elim

private lemma cind_span_indVec (W : Submodule ℂ CInd)
    (h : ∀ g v, indVec g v ∈ W) : W = ⊤ := by
  ext f; simp only [Submodule.mem_top, iff_true]
  rw [cind_eq_sum_indVec f]
  exact W.sum_mem fun c _ => h _ _

/-! #### `G`-invariant positive-definite Hermitian inner product on `CInd` -/

private noncomputable def cosetPair (f1 f2 : CInd) : ZKCoset → ℂ :=
  Quotient.lift (fun g => ipC (f1.toFun g) (f2.toFun g)) (fun a b hab => by
    rcases (zk_rel_iff a b).mp hab with ⟨h, rfl⟩
    rw [f1.equiv, f2.equiv, sigmaZK_unitary])

private noncomputable def ipInd (f1 f2 : CInd) : ℂ :=
  ∑ c ∈ f1.finSupp.toFinset, cosetPair f1 f2 c

private lemma ipInd_eq_sum_of_subset {f1 f2 : CInd} {S : Finset ZKCoset}
    (hS : f1.finSupp.toFinset ⊆ S) :
    ipInd f1 f2 = ∑ c ∈ S, cosetPair f1 f2 c := by
  unfold ipInd
  refine Finset.sum_subset hS fun c _ hc => ?_
  rw [Set.Finite.mem_toFinset] at hc
  induction c using Quotient.ind with
  | _ g =>
    have hg0 : f1.toFun g = 0 := by
      by_contra hne; exact hc ⟨g, rfl, hne⟩
    change ipC (f1.toFun g) (f2.toFun g) = 0
    rw [hg0, ipC_zero_left]

private lemma ipInd_add_right (u v w : CInd) : ipInd u (v + w) = ipInd u v + ipInd u w := by
  unfold ipInd; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  induction c using Quotient.ind with
  | _ g => exact ipC_add_right _ _ _

private lemma ipInd_smul_right (u v : CInd) (a : ℂ) : ipInd u (a • v) = a * ipInd u v := by
  unfold ipInd; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  induction c using Quotient.ind with
  | _ g => exact ipC_smul_right _ _ _

private lemma ipInd_add_left (u v w : CInd) : ipInd (u + v) w = ipInd u w + ipInd v w := by
  classical
  let S := (u + v).finSupp.toFinset ∪ u.finSupp.toFinset ∪ v.finSupp.toFinset
  rw [ipInd_eq_sum_of_subset (S := S) (by intro c hc; simp [S, hc]),
      ipInd_eq_sum_of_subset (S := S) (by intro c hc; simp [S, hc]),
      ipInd_eq_sum_of_subset (S := S) (by intro c hc; simp [S, hc]),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  induction c using Quotient.ind with
  | _ g => exact ipC_add_left _ _ _

private lemma ipInd_smul_left (u v : CInd) (a : ℂ) :
    ipInd (a • u) v = starRingEnd ℂ a * ipInd u v := by
  classical
  let S := (a • u).finSupp.toFinset ∪ u.finSupp.toFinset
  rw [ipInd_eq_sum_of_subset (S := S) (by intro c hc; simp [S, hc]),
      ipInd_eq_sum_of_subset (S := S) (by intro c hc; simp [S, hc]),
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  induction c using Quotient.ind with
  | _ g => exact ipC_smul_left _ _ _

private lemma ipInd_self_eq_zero {f : CInd} (h : ipInd f f = 0) : f = 0 := by
  have hre : ∑ c ∈ f.finSupp.toFinset, (cosetPair f f c).re = 0 := by
    have := congrArg Complex.re h
    simpa [ipInd, Complex.re_sum] using this
  have hnn : ∀ c ∈ f.finSupp.toFinset, 0 ≤ (cosetPair f f c).re := fun c _ => by
    induction c using Quotient.ind with
    | _ g => exact ipC_self_re_nonneg (f.toFun g)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre
  apply cind_ext; intro g
  by_contra hne
  have hm : Quotient.mk zkSetoid g ∈ f.finSupp.toFinset := by
    rw [Set.Finite.mem_toFinset]; exact ⟨g, rfl, hne⟩
  have hrg : (ipC (f.toFun g) (f.toFun g)).re = 0 := hall _ hm
  have hig : (ipC (f.toFun g) (f.toFun g)).im = 0 := ipC_self_im_zero _
  exact hne (ipC_self_eq_zero (Complex.ext hrg hig))

private lemma ipInd_piRep (g : GL (Fin 3) ℚ_[2]) (f1 f2 : CInd) :
    ipInd (piRep g f1) (piRep g f2) = ipInd f1 f2 := by
  unfold ipInd
  refine Finset.sum_equiv (rightMulCoset g) ?_ ?_
  · intro c
    simp only [Set.Finite.mem_toFinset]
    induction c using Quotient.ind with
    | _ x =>
      change Quotient.mk zkSetoid x ∈ cosetSupport (piRep g f1).toFun ↔
        Quotient.mk zkSetoid (x * g) ∈ cosetSupport f1.toFun
      rw [mem_cosetSupport_mk (piRep g f1).equiv, mem_cosetSupport_mk f1.equiv]; rfl
  · intro c _
    induction c using Quotient.ind with
    | _ x => rfl

/-! #### Congruence subgroup bridge and conjugation -/

private lemma mem_principalCongruence_iff (m : ℕ) (g : GL (Fin 3) ℚ_[2]) :
    g ∈ OMA.S_mo_133615.principalCongruenceSet ℚ_[2] ℤ_[2] 3 m ↔
      ∃ A : GL (Fin 3) ℤ_[2], embedK A = g ∧ redKm m A = 1 := by
  constructor
  · rintro ⟨A, rfl, hA⟩
    refine ⟨A, rfl, ?_⟩
    apply Units.ext; ext i j
    have hij : Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[2] ^ m) (A.val i j) =
        Ideal.Quotient.mk _ ((1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) i j) := by
      have := congrArg (fun X : GL (Fin 3) _ => X.val i j) hA
      simpa [OMA.S_mo_133615.reductionHom, Matrix.one_apply] using this
    rw [Ideal.Quotient.eq] at hij
    have hz := (padic2_mem_span_pow_iff _ m).mp hij
    rw [map_sub, sub_eq_zero] at hz
    simpa [redKm, Matrix.one_apply] using hz
  · rintro ⟨A, rfl, hA⟩
    refine ⟨A, rfl, ?_⟩
    apply Units.ext; ext i j
    have hij : PadicInt.toZModPow m (A.val i j) =
        PadicInt.toZModPow m ((1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) i j) := by
      have := congrArg (fun X : GL (Fin 3) _ => X.val i j) hA
      simpa [redKm, Matrix.one_apply] using this
    have hz : PadicInt.toZModPow m (A.val i j - (1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) i j) = 0 := by
      rw [map_sub, hij, sub_self]
    have hm := (padic2_mem_span_pow_iff _ m).mpr hz
    have hq := Ideal.Quotient.eq.mpr hm
    simpa [OMA.S_mo_133615.reductionHom, Matrix.one_apply] using hq

private lemma mem_borelCongruence_iff (k : ℕ) (g : GL (Fin 3) ℚ_[2]) :
    g ∈ OMA.S_mo_133615.borelCongruenceSet ℚ_[2] ℤ_[2] 3 k ↔
      ∃ A : GL (Fin 3) ℤ_[2], embedK A = g ∧
        ∀ i j : Fin 3, j < i → (redKm k A).val i j = 0 := by
  constructor
  · rintro ⟨A, rfl, hA⟩
    refine ⟨A, rfl, fun i j hij => ?_⟩
    have h0 := hA i j hij
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[2] ^ k) (A.val i j) = 0 at h0
    rw [Ideal.Quotient.eq_zero_iff_mem] at h0
    exact (padic2_mem_span_pow_iff _ k).mp h0
  · rintro ⟨A, rfl, hA⟩
    refine ⟨A, rfl, fun i j hij => ?_⟩
    have h0 := hA i j hij
    change PadicInt.toZModPow k (A.val i j) = 0 at h0
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[2] ^ k) (A.val i j) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (padic2_mem_span_pow_iff _ k).mpr h0

private lemma redKm_one_eq_zero_iff (a : ℤ_[2]) :
    PadicInt.toZModPow 1 a = 0 ↔ PadicInt.toZMod a = 0 := by
  rw [← RingHom.mem_ker, ← RingHom.mem_ker, PadicInt.ker_toZModPow, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, pow_one]

private lemma redKm_le {m r : ℕ} (hmr : m ≤ r) {A : GL (Fin 3) ℤ_[2]} (hA : redKm r A = 1) :
    redKm m A = 1 := by
  apply Units.ext; ext i j
  have hij : PadicInt.toZModPow r (A.val i j - (1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) i j) = 0 := by
    rw [map_sub, sub_eq_zero]
    have := congrArg (fun X : GL (Fin 3) _ => X.val i j) hA
    simpa [redKm, Matrix.one_apply] using this
  have hn := (padic2_norm_le_of_toZModPow_eq_zero _ r).mp hij
  have hle : (2 : ℝ) ^ (-(r : ℤ)) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]; omega
  have hzm := (padic2_norm_le_of_toZModPow_eq_zero _ m).mpr (le_trans hn hle)
  rw [map_sub, sub_eq_zero] at hzm
  simpa [redKm, Matrix.one_apply] using hzm

private lemma redK1_eq_one_of_redKm_one {A : GL (Fin 3) ℤ_[2]} (hA : redKm 1 A = 1) :
    redK1 A = 1 := by
  apply Units.ext; ext i j
  have hij : PadicInt.toZModPow 1 (A.val i j - (1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) i j) = 0 := by
    rw [map_sub, sub_eq_zero]
    have := congrArg (fun X : GL (Fin 3) _ => X.val i j) hA
    simpa [redKm, Matrix.one_apply] using this
  rw [redKm_one_eq_zero_iff, map_sub, sub_eq_zero] at hij
  simpa [redK1, Matrix.one_apply] using hij

private lemma exists_mat_norm_bound (g : GL (Fin 3) ℚ_[2]) :
    ∃ t : ℕ, (∀ i j : Fin 3, ‖g.val i j‖ ≤ (2 : ℝ) ^ (t : ℤ)) ∧
      (∀ i j : Fin 3, ‖(g⁻¹).val i j‖ ≤ (2 : ℝ) ^ (t : ℤ)) := by
  let M : ℝ := max
    (∑ i : Fin 3, ∑ j : Fin 3, ‖g.val i j‖)
    (∑ i : Fin 3, ∑ j : Fin 3, ‖(g⁻¹).val i j‖)
  obtain ⟨t, ht⟩ := exists_nat_gt M
  refine ⟨t, fun i j => ?_, fun i j => ?_⟩
  · have h1 : ‖g.val i j‖ ≤ M := le_trans
      (le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j))
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ i))) (le_max_left _ _)
    have h2 : (t : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
    rw [zpow_natCast]; linarith
  · have h1 : ‖(g⁻¹).val i j‖ ≤ M := le_trans
      (le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j))
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ i))) (le_max_right _ _)
    have h2 : (t : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
    rw [zpow_natCast]; linarith

private lemma conj_congruence_sub (g : GL (Fin 3) ℚ_[2]) (r : ℕ) :
    ∃ m : ℕ, ∀ A : GL (Fin 3) ℤ_[2], redKm m A = 1 →
      ∃ B : GL (Fin 3) ℤ_[2], embedK B = g * embedK A * g⁻¹ ∧ redKm r B = 1 := by
  obtain ⟨t, hgt, hgit⟩ := exists_mat_norm_bound g
  refine ⟨r + 2 * t, fun A hA => ?_⟩
  have hdiff : ∀ X : GL (Fin 3) ℤ_[2], redKm (r + 2 * t) X = 1 →
      ∀ i j : Fin 3, ‖(g * embedK X * g⁻¹).val i j -
        (1 : Matrix (Fin 3) (Fin 3) ℚ_[2]) i j‖ ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
    intro X hX i j
    have he : (g * embedK X * g⁻¹).val - 1 = g.val * ((embedK X).val - 1) * (g⁻¹).val := by
      change g.val * (embedK X).val * (g⁻¹).val - 1 = _
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, g.mul_inv]
    have hij := congrFun (congrFun he i) j
    change (g * embedK X * g⁻¹).val i j - (1 : Matrix (Fin 3) (Fin 3) ℚ_[2]) i j = _ at hij
    rw [hij, Matrix.mul_apply]
    refine padic2_norm_sum_le Finset.univ _ _ (by positivity) fun l _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine padic2_norm_sum_le Finset.univ _ _ (by positivity) fun k _ => ?_
    rw [norm_mul, norm_mul]
    have hXkl : ‖((embedK X).val - 1) k l‖ ≤ (2 : ℝ) ^ (-((r + 2 * t : ℕ) : ℤ)) := by
      have hz : PadicInt.toZModPow (r + 2 * t)
          (X.val k l - (1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) k l) = 0 := by
        rw [map_sub, sub_eq_zero]
        have := congrArg (fun Y : GL (Fin 3) _ => Y.val k l) hX
        simpa [redKm, Matrix.one_apply] using this
      have hsub := (padic2_norm_le_of_toZModPow_eq_zero _ (r + 2 * t)).mp hz
      have hce : ((embedK X).val - 1) k l =
          ((X.val k l - (1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) k l : ℤ_[2]) : ℚ_[2]) := by
        change algebraMap ℤ_[2] ℚ_[2] (X.val k l) - (1 : Matrix (Fin 3) (Fin 3) ℚ_[2]) k l =
          algebraMap ℤ_[2] ℚ_[2] (X.val k l - (1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) k l)
        rw [map_sub, Matrix.one_apply, Matrix.one_apply]
        by_cases hkl : k = l <;> simp [hkl]
      rwa [hce]
    calc ‖g.val i k‖ * ‖((embedK X).val - 1) k l‖ * ‖(g⁻¹).val l j‖
        ≤ (2 : ℝ) ^ (t : ℤ) * (2 : ℝ) ^ (-((r + 2 * t : ℕ) : ℤ)) * (2 : ℝ) ^ (t : ℤ) := by
          gcongr; exact hgt i k; exact hgit l j
      _ = (2 : ℝ) ^ (-(r : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; push_cast; ring
  have h1le : (2 : ℝ) ^ (-(r : ℤ)) ≤ 1 := by
    have : (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := by simp
    rw [this, zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]; omega
  have hnorm_le1 : ∀ X : GL (Fin 3) ℤ_[2], redKm (r + 2 * t) X = 1 →
      ∀ i j : Fin 3, ‖(g * embedK X * g⁻¹).val i j‖ ≤ 1 := fun X hX i j => by
    have h := hdiff X hX i j
    rw [show (g * embedK X * g⁻¹).val i j =
        ((g * embedK X * g⁻¹).val i j - (1 : Matrix (Fin 3) (Fin 3) ℚ_[2]) i j) +
        (1 : Matrix (Fin 3) (Fin 3) ℚ_[2]) i j by ring]
    refine le_trans (padic2_norm_add_le_max _ _) (max_le (le_trans h h1le) ?_)
    rw [Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]
  let Bmat : Matrix (Fin 3) (Fin 3) ℤ_[2] :=
    Matrix.of fun i j => ⟨(g * embedK A * g⁻¹).val i j, hnorm_le1 A hA i j⟩
  have hAinv : redKm (r + 2 * t) A⁻¹ = 1 := by rw [map_inv, hA, inv_one]
  let Binv : Matrix (Fin 3) (Fin 3) ℤ_[2] :=
    Matrix.of fun i j => ⟨(g * embedK A⁻¹ * g⁻¹).val i j, hnorm_le1 A⁻¹ hAinv i j⟩
  let B : GL (Fin 3) ℤ_[2] := ⟨Bmat, Binv,
    by ext i j; apply Subtype.ext
       change algebraMap ℤ_[2] ℚ_[2] ((Bmat * Binv) i j) =
         algebraMap ℤ_[2] ℚ_[2] ((1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) i j)
       rw [Matrix.mul_apply, map_sum]
       have h1 : (g * embedK A * g⁻¹) * (g * embedK A⁻¹ * g⁻¹) = 1 := by rw [map_inv]; group
       have h2 := congrArg (fun Y : GL (Fin 3) ℚ_[2] => Y.val i j) h1
       change ∑ k : Fin 3, (g * embedK A * g⁻¹).val i k * (g * embedK A⁻¹ * g⁻¹).val k j =
         (1 : Matrix (Fin 3) (Fin 3) ℚ_[2]) i j at h2
       rw [show (∑ k : Fin 3, algebraMap ℤ_[2] ℚ_[2] (Bmat i k * Binv k j)) =
           ∑ k : Fin 3, (g * embedK A * g⁻¹).val i k * (g * embedK A⁻¹ * g⁻¹).val k j from
         Finset.sum_congr rfl fun k _ => by rw [map_mul]; rfl, h2]
       rw [Matrix.one_apply, Matrix.one_apply]; by_cases hij : i = j <;> simp [hij],
    by ext i j; apply Subtype.ext
       change algebraMap ℤ_[2] ℚ_[2] ((Binv * Bmat) i j) =
         algebraMap ℤ_[2] ℚ_[2] ((1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) i j)
       rw [Matrix.mul_apply, map_sum]
       have h1 : (g * embedK A⁻¹ * g⁻¹) * (g * embedK A * g⁻¹) = 1 := by rw [map_inv]; group
       have h2 := congrArg (fun Y : GL (Fin 3) ℚ_[2] => Y.val i j) h1
       change ∑ k : Fin 3, (g * embedK A⁻¹ * g⁻¹).val i k * (g * embedK A * g⁻¹).val k j =
         (1 : Matrix (Fin 3) (Fin 3) ℚ_[2]) i j at h2
       rw [show (∑ k : Fin 3, algebraMap ℤ_[2] ℚ_[2] (Binv i k * Bmat k j)) =
           ∑ k : Fin 3, (g * embedK A⁻¹ * g⁻¹).val i k * (g * embedK A * g⁻¹).val k j from
         Finset.sum_congr rfl fun k _ => by rw [map_mul]; rfl, h2]
       rw [Matrix.one_apply, Matrix.one_apply]; by_cases hij : i = j <;> simp [hij]⟩
  refine ⟨B, by apply Units.ext; ext i j; rfl, ?_⟩
  apply Units.ext; ext i j
  have hz : PadicInt.toZModPow r (B.val i j - (1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) i j) = 0 :=
    (padic2_norm_le_of_toZModPow_eq_zero _ r).mpr (by
      have hce : ((B.val i j - (1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) i j : ℤ_[2]) : ℚ_[2]) =
          (g * embedK A * g⁻¹).val i j - (1 : Matrix (Fin 3) (Fin 3) ℚ_[2]) i j := by
        change algebraMap ℤ_[2] ℚ_[2] (Bmat i j - (1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) i j) = _
        rw [map_sub, show algebraMap ℤ_[2] ℚ_[2] (Bmat i j) = (g * embedK A * g⁻¹).val i j from rfl,
          Matrix.one_apply, Matrix.one_apply]
        by_cases hij : i = j <;> simp [hij]
      rw [hce]; exact hdiff A hA i j)
  rw [map_sub, sub_eq_zero] at hz
  simpa [redKm, Matrix.one_apply] using hz

/-! #### Smoothness of `piRep` -/

private lemma piRep_indVec_fixed (g : GL (Fin 3) ℚ_[2]) (v : Fin 3 → ℂ) :
    ∃ m : ℕ, ∀ x ∈ OMA.S_mo_133615.principalCongruenceSet ℚ_[2] ℤ_[2] 3 m,
      piRep x (indVec g v) = indVec g v := by
  obtain ⟨m, hm⟩ := conj_congruence_sub g 1
  refine ⟨m, fun x hx => ?_⟩
  rcases (mem_principalCongruence_iff m x).mp hx with ⟨A, rfl, hA⟩
  obtain ⟨B, hB, hB1⟩ := hm A hA
  apply cind_ext; intro y
  rw [piRep_apply]
  have hrel : y * embedK A * g⁻¹ = (y * g⁻¹) * embedK B := by
    rw [hB]; group
  have hiff : y * embedK A * g⁻¹ ∈ ZK ↔ y * g⁻¹ ∈ ZK := by
    rw [hrel]
    have hBzk : embedK B ∈ ZK := ⟨1, B, by simp⟩
    exact ⟨fun h => by have := ZK.mul_mem h (ZK.inv_mem hBzk); rwa [mul_inv_cancel_right] at this,
      fun h => ZK.mul_mem h hBzk⟩
  by_cases hy : y * g⁻¹ ∈ ZK
  · have hya : y * embedK A * g⁻¹ ∈ ZK := hiff.mpr hy
    simp only [indVec, hy, hya, ↓reduceDIte]
    have heq : (⟨y * embedK A * g⁻¹, hya⟩ : ZK) =
        ⟨y * g⁻¹, hy⟩ * ⟨embedK B, ⟨1, B, by simp⟩⟩ := Subtype.ext hrel
    rw [heq, map_mul, sigmaZK_embedK, redK1_eq_one_of_redKm_one hB1, sigma_one, mul_one]
  · have hya : y * embedK A * g⁻¹ ∉ ZK := fun h => hy (hiff.mp h)
    simp only [indVec, hy, hya, ↓reduceDIte]

private lemma piRep_isSmooth : OMA.S_mo_133615.IsSmooth ℤ_[2] piRep := by
  intro f
  rw [cind_eq_sum_indVec f]
  have hfin : ∀ s : Finset ZKCoset, ∃ m : ℕ,
      ∀ x ∈ OMA.S_mo_133615.principalCongruenceSet ℚ_[2] ℤ_[2] 3 m,
        piRep x (∑ c ∈ s, indVec (Quotient.out c) (f.toFun (Quotient.out c))) =
          ∑ c ∈ s, indVec (Quotient.out c) (f.toFun (Quotient.out c)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ _ => by simp⟩
    | insert a t ha ih =>
      obtain ⟨m1, hm1⟩ := piRep_indVec_fixed (Quotient.out a) (f.toFun (Quotient.out a))
      obtain ⟨m2, hm2⟩ := ih
      refine ⟨max m1 m2, fun x hx => ?_⟩
      rcases (mem_principalCongruence_iff (max m1 m2) x).mp hx with ⟨A, rfl, hA⟩
      have hx1 : embedK A ∈ OMA.S_mo_133615.principalCongruenceSet ℚ_[2] ℤ_[2] 3 m1 :=
        (mem_principalCongruence_iff m1 _).mpr ⟨A, rfl, redKm_le (le_max_left _ _) hA⟩
      have hx2 : embedK A ∈ OMA.S_mo_133615.principalCongruenceSet ℚ_[2] ℤ_[2] 3 m2 :=
        (mem_principalCongruence_iff m2 _).mpr ⟨A, rfl, redKm_le (le_max_right _ _) hA⟩
      rw [Finset.sum_insert ha, map_add, hm1 _ hx1, hm2 _ hx2]
  exact hfin f.finSupp.toFinset

/-! #### Admissibility of `piRep` -/

private lemma diagPow_conj_transvZ (e : Fin 3 → ℤ) (i j : Fin 3) (hij : i ≠ j) (c : ℤ_[2])
    (hge : 0 ≤ e j - e i) :
    (diagPow e)⁻¹ * embedK (transvZ i j hij c) * diagPow e =
      embedK (transvZ i j hij (⟨(2 : ℚ_[2]) ^ (e j - e i) * (c : ℚ_[2]), by
        rw [norm_mul, padic2_norm_two_zpow]
        have h1 : (2 : ℝ) ^ (-(e j - e i)) ≤ 1 := by
          have : (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := by simp
          rw [this, zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]; omega
        calc (2 : ℝ) ^ (-(e j - e i)) * ‖(c : ℚ_[2])‖ ≤ 1 * 1 := by
              gcongr; exact PadicInt.norm_le_one c
          _ = 1 := one_mul 1⟩)) := by
  apply Units.ext; ext r s
  have htv : ∀ d : ℤ_[2], ((transvZ i j hij d).val r s : ℚ_[2]) =
      (if r = s then 1 else 0) + (if i = r ∧ j = s then (d : ℚ_[2]) else 0) := by
    intro d
    have h1 : (transvZ i j hij d).val r s =
        (if r = s then (1 : ℤ_[2]) else 0) + (if i = r ∧ j = s then d else 0) := by
      change ((1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) + Matrix.single i j d) r s = _
      rw [Matrix.add_apply, Matrix.one_apply]
      congr 1
    change algebraMap ℤ_[2] ℚ_[2] ((transvZ i j hij d).val r s) = _
    rw [h1, map_add]
    congr 1
    · by_cases h : r = s <;> simp [h]
    · by_cases h : i = r ∧ j = s <;> simp [h]
  let M : Matrix (Fin 3) (Fin 3) ℚ_[2] :=
    (transvZ i j hij c).val.map (algebraMap ℤ_[2] ℚ_[2])
  change (Matrix.diagonal (fun a => (2 : ℚ_[2]) ^ (-e a)) * M *
    Matrix.diagonal (fun a => (2 : ℚ_[2]) ^ e a)) r s =
    ((transvZ i j hij _).val r s : ℚ_[2])
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (2 : ℚ_[2]) ^ (-e r) * ((transvZ i j hij c).val r s : ℚ_[2]) * (2 : ℚ_[2]) ^ e s = _
  have hgoal : ∀ (d : ℤ_[2]), (d : ℚ_[2]) = (2 : ℚ_[2]) ^ (e j - e i) * (c : ℚ_[2]) →
      (2 : ℚ_[2]) ^ (-e r) * ((if r = s then 1 else 0) +
        (if i = r ∧ j = s then (c : ℚ_[2]) else 0)) * (2 : ℚ_[2]) ^ e s =
      (if r = s then 1 else 0) + (if i = r ∧ j = s then (d : ℚ_[2]) else 0) := by
    intro d hd
    by_cases hrs : r = s
    · subst hrs
      have hne : ¬(i = r ∧ j = r) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
      rw [if_pos rfl, if_neg hne, if_neg hne, add_zero, mul_one,
        ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0), neg_add_cancel, zpow_zero]
    · by_cases hri : i = r ∧ j = s
      · rcases hri with ⟨rfl, rfl⟩
        rw [if_neg hrs, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, zero_add, zero_add, hd,
          mul_right_comm, ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0),
          show -e i + e j = e j - e i by omega]
      · rw [if_neg hrs, if_neg hri, if_neg hri, add_zero, mul_zero, zero_mul]
  exact (congrArg (fun x => (2 : ℚ_[2]) ^ (-e r) * x * (2 : ℚ_[2]) ^ e s) (htv c)).trans
    ((hgoal _ rfl).trans (htv _).symm)

private lemma redKm_transvZ_of_ge (m : ℕ) (i j : Fin 3) (hij : i ≠ j) (c : ℤ_[2])
    (hc : ‖(c : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(m : ℤ))) : redKm m (transvZ i j hij c) = 1 := by
  apply Units.ext; ext r s
  change PadicInt.toZModPow m (((1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) + Matrix.single i j c) r s) =
    (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ m))) r s
  rw [Matrix.add_apply, map_add, Matrix.one_apply, Matrix.single_apply]
  have hcz : PadicInt.toZModPow m c = 0 := (padic2_norm_le_of_toZModPow_eq_zero c m).mpr hc
  by_cases hrs : r = s
  · subst hrs
    have hne : ¬(i = r ∧ j = r) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
    simp [hne]
  · by_cases hri : i = r ∧ j = s <;> simp [hrs, hri, hcz]

private lemma redK1_transvZ_eq (i j : Fin 3) (hij : i ≠ j) :
    (redK1 (transvZ i j hij 1)).val =
      (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) + Matrix.single i j 1 := by
  ext r s
  change PadicInt.toZMod ((1 + Matrix.single i j (1 : ℤ_[2])) r s) = _
  rw [Matrix.add_apply, map_add, Matrix.one_apply, Matrix.single_apply,
    Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hrs : r = s
  · subst hrs
    have hne : ¬(i = r ∧ j = r) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
    simp [hne]
  · by_cases hri : i = r ∧ j = s <;> simp [hrs, hri]

private lemma redK1_transvZ_12 : redK1 (transvZ 0 1 (by intro h; cases h) 1) = fE12 := by
  apply Units.ext; rw [redK1_transvZ_eq]; ext r s; fin_cases r <;> fin_cases s <;> rfl
private lemma redK1_transvZ_23 : redK1 (transvZ 1 2 (by intro h; cases h) 1) = fE23 := by
  apply Units.ext; rw [redK1_transvZ_eq]; ext r s; fin_cases r <;> fin_cases s <;> rfl
private lemma redK1_transvZ_13 : redK1 (transvZ 0 2 (by intro h; cases h) 1) = fE13 := by
  apply Units.ext; rw [redK1_transvZ_eq]; ext r s; fin_cases r <;> fin_cases s <;> rfl
private lemma redK1_transvZ_21 : redK1 (transvZ 1 0 (by intro h; cases h) 1) = fE21 := by
  apply Units.ext; rw [redK1_transvZ_eq]; ext r s; fin_cases r <;> fin_cases s <;> rfl
private lemma redK1_transvZ_32 : redK1 (transvZ 2 1 (by intro h; cases h) 1) = fE32 := by
  apply Units.ext; rw [redK1_transvZ_eq]; ext r s; fin_cases r <;> fin_cases s <;> rfl
private lemma redK1_transvZ_31 : redK1 (transvZ 2 0 (by intro h; cases h) 1) = fE31 := by
  apply Units.ext; rw [redK1_transvZ_eq]; ext r s; fin_cases r <;> fin_cases s <;> rfl

private lemma fixed_Km_diag_bound (m : ℕ) {f : CInd}
    (hf : ∀ x ∈ OMA.S_mo_133615.principalCongruenceSet ℚ_[2] ℤ_[2] 3 m, piRep x f = f)
    (e : Fin 3 → ℤ) (he21 : e 2 ≤ e 1) (he10 : e 1 ≤ e 0) (k2 : GL (Fin 3) ℤ_[2])
    (hne : f.toFun (diagPow e * embedK k2) ≠ 0) :
    e 0 - e 1 < m ∧ e 1 - e 2 < m := by
  have hfix : ∀ i j : Fin 3, (hij : i ≠ j) → (m : ℤ) ≤ e j - e i →
      (sigma (redK1 (transvZ i j hij 1))).val.mulVec (f.toFun (diagPow e * embedK k2)) =
        f.toFun (diagPow e * embedK k2) := by
    intro i j hij hge
    have hconj := diagPow_conj_transvZ e i j hij 1 (by omega)
    set u := transvZ i j hij 1
    set c' : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ (e j - e i) * ((1 : ℤ_[2]) : ℚ_[2]), _⟩
    have hc'_norm : ‖(c' : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
      change ‖(2 : ℚ_[2]) ^ (e j - e i) * 1‖ ≤ _
      rw [mul_one, padic2_norm_two_zpow, zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
      omega
    have hv_red : redKm m (transvZ i j hij c') = 1 := redKm_transvZ_of_ge m i j hij c' hc'_norm
    have hkv_red : redKm m (k2⁻¹ * transvZ i j hij c' * k2) = 1 := by
      rw [map_mul, map_mul, hv_red, mul_one, map_inv, inv_mul_cancel]
    have hmem := (mem_principalCongruence_iff m _).mpr ⟨_, rfl, hkv_red⟩
    have hact := congrArg (fun g : CInd => g.toFun (diagPow e * embedK k2)) (hf _ hmem)
    rw [piRep_apply] at hact
    have hmul : diagPow e * embedK k2 * embedK (k2⁻¹ * transvZ i j hij c' * k2) =
        embedK u * (diagPow e * embedK k2) := by
      rw [map_mul, map_mul, map_inv]
      have h' : diagPow e * embedK (transvZ i j hij c') = embedK u * diagPow e := by
        have := congrArg (diagPow e * ·) hconj
        simpa [mul_assoc] using this.symm
      calc diagPow e * embedK k2 * ((embedK k2)⁻¹ * embedK (transvZ i j hij c') * embedK k2)
          = (diagPow e * embedK (transvZ i j hij c')) * embedK k2 := by group
        _ = embedK u * (diagPow e * embedK k2) := by rw [h', mul_assoc]
    rw [hmul] at hact
    have heq := f.equiv ⟨embedK u, ⟨1, u, by simp⟩⟩ (diagPow e * embedK k2)
    rw [sigmaZK_embedK] at heq
    exact heq.symm.trans hact
  constructor
  · by_contra hle; apply hne
    exact sigma_no_fix_N12_opp
      (by rw [← redK1_transvZ_21]; exact hfix 1 0 (by intro h; cases h) (by omega))
      (by rw [← redK1_transvZ_31]; exact hfix 2 0 (by intro h; cases h) (by omega))
  · by_contra hle; apply hne
    exact sigma_no_fix_N21_opp
      (by rw [← redK1_transvZ_32]; exact hfix 2 1 (by intro h; cases h) (by omega))
      (by rw [← redK1_transvZ_31]; exact hfix 2 0 (by intro h; cases h) (by omega))

private lemma diagPow_conj_K_of_bound {e : Fin 3 → ℤ} {M : ℕ}
    (he : ∀ i : Fin 3, 0 ≤ e i ∧ e i ≤ M)
    {h : GL (Fin 3) ℤ_[2]} (hh : redKm M h = 1) :
    ∃ B : GL (Fin 3) ℤ_[2], embedK B = diagPow e * embedK h * (diagPow e)⁻¹ := by
  have hnorm : ∀ X : GL (Fin 3) ℤ_[2], redKm M X = 1 →
      ∀ i j : Fin 3, ‖(diagPow e * embedK X * (diagPow e)⁻¹).val i j‖ ≤ 1 := by
    intro X hX i j
    have hij : (diagPow e * embedK X * (diagPow e)⁻¹).val i j =
        (2 : ℚ_[2]) ^ (e i - e j) * (X.val i j : ℚ_[2]) := by
      let M : Matrix (Fin 3) (Fin 3) ℚ_[2] := X.val.map (algebraMap ℤ_[2] ℚ_[2])
      change (Matrix.diagonal (fun a => (2 : ℚ_[2]) ^ e a) * M *
        Matrix.diagonal (fun a => (2 : ℚ_[2]) ^ (-e a))) i j = _
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      change (2 : ℚ_[2]) ^ e i * (X.val i j : ℚ_[2]) * (2 : ℚ_[2]) ^ (-e j) = _
      rw [mul_right_comm, ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0), sub_eq_add_neg]
    rw [hij]
    by_cases h' : i = j
    · subst h'; simp [PadicInt.norm_le_one]
    · have hz : PadicInt.toZModPow M (X.val i j) = 0 := by
        have := congrArg (fun Y : GL (Fin 3) _ => Y.val i j) hX
        simpa [redKm, Matrix.one_apply_ne h'] using this
      have hxn := (padic2_norm_le_of_toZModPow_eq_zero _ M).mp hz
      rw [norm_mul, padic2_norm_two_zpow]
      have h1 := (he i).1; have h2 := (he j).2
      calc (2 : ℝ) ^ (-(e i - e j)) * ‖(X.val i j : ℚ_[2])‖
          ≤ (2 : ℝ) ^ (-(e i - e j)) * (2 : ℝ) ^ (-(M : ℤ)) := by gcongr
        _ = (2 : ℝ) ^ (-(e i - e j) - M) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; rfl
        _ ≤ (2 : ℝ) ^ (0 : ℤ) := by
            rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]; omega
        _ = 1 := by simp
  let Bm : Matrix (Fin 3) (Fin 3) ℤ_[2] :=
    Matrix.of fun i j => ⟨(diagPow e * embedK h * (diagPow e)⁻¹).val i j, hnorm h hh i j⟩
  have hhi : redKm M h⁻¹ = 1 := by rw [map_inv, hh, inv_one]
  let Bi : Matrix (Fin 3) (Fin 3) ℤ_[2] :=
    Matrix.of fun i j => ⟨(diagPow e * embedK h⁻¹ * (diagPow e)⁻¹).val i j, hnorm h⁻¹ hhi i j⟩
  refine ⟨⟨Bm, Bi,
    by ext i j; apply Subtype.ext
       change algebraMap ℤ_[2] ℚ_[2] ((Bm * Bi) i j) =
         algebraMap ℤ_[2] ℚ_[2] ((1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) i j)
       rw [Matrix.mul_apply, map_sum]
       have hp : (diagPow e * embedK h * (diagPow e)⁻¹) *
           (diagPow e * embedK h⁻¹ * (diagPow e)⁻¹) = 1 := by rw [map_inv]; group
       have h2 := congrArg (fun Y : GL (Fin 3) ℚ_[2] => Y.val i j) hp
       change ∑ k : Fin 3, (diagPow e * embedK h * (diagPow e)⁻¹).val i k *
           (diagPow e * embedK h⁻¹ * (diagPow e)⁻¹).val k j =
         (1 : Matrix (Fin 3) (Fin 3) ℚ_[2]) i j at h2
       rw [show (∑ k : Fin 3, algebraMap ℤ_[2] ℚ_[2] (Bm i k * Bi k j)) =
           ∑ k : Fin 3, (diagPow e * embedK h * (diagPow e)⁻¹).val i k *
             (diagPow e * embedK h⁻¹ * (diagPow e)⁻¹).val k j from
         Finset.sum_congr rfl fun k _ => by rw [map_mul]; rfl, h2]
       rw [Matrix.one_apply, Matrix.one_apply]; by_cases hij : i = j <;> simp [hij],
    by ext i j; apply Subtype.ext
       change algebraMap ℤ_[2] ℚ_[2] ((Bi * Bm) i j) =
         algebraMap ℤ_[2] ℚ_[2] ((1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) i j)
       rw [Matrix.mul_apply, map_sum]
       have hp : (diagPow e * embedK h⁻¹ * (diagPow e)⁻¹) *
           (diagPow e * embedK h * (diagPow e)⁻¹) = 1 := by rw [map_inv]; group
       have h2 := congrArg (fun Y : GL (Fin 3) ℚ_[2] => Y.val i j) hp
       change ∑ k : Fin 3, (diagPow e * embedK h⁻¹ * (diagPow e)⁻¹).val i k *
           (diagPow e * embedK h * (diagPow e)⁻¹).val k j =
         (1 : Matrix (Fin 3) (Fin 3) ℚ_[2]) i j at h2
       rw [show (∑ k : Fin 3, algebraMap ℤ_[2] ℚ_[2] (Bi i k * Bm k j)) =
           ∑ k : Fin 3, (diagPow e * embedK h⁻¹ * (diagPow e)⁻¹).val i k *
             (diagPow e * embedK h * (diagPow e)⁻¹).val k j from
         Finset.sum_congr rfl fun k _ => by rw [map_mul]; rfl, h2]
       rw [Matrix.one_apply, Matrix.one_apply]; by_cases hij : i = j <;> simp [hij]⟩,
    by apply Units.ext; ext i j; rfl⟩

private lemma finite_quot_ker_redKm (m : ℕ) : Finite (GL (Fin 3) ℤ_[2] ⧸ (redKm m).ker) :=
  Finite.of_injective (QuotientGroup.kerLift (redKm m)) (QuotientGroup.kerLift_injective (redKm m))

private lemma exists_finite_support_Km (m : ℕ) :
    ∃ S : Finset ZKCoset, ∀ f : CInd,
      (∀ x ∈ OMA.S_mo_133615.principalCongruenceSet ℚ_[2] ℤ_[2] 3 m, piRep x f = f) →
      f.finSupp.toFinset ⊆ S := by
  classical
  let ftQ : Fintype (GL (Fin 3) ℤ_[2] ⧸ (redKm (2 * m)).ker) :=
    @Fintype.ofFinite _ (finite_quot_ker_redKm (2 * m))
  let D : Finset (Fin (2 * m) × Fin m) := Finset.univ
  let S : Finset ZKCoset :=
    (D ×ˢ ftQ.elems).image
      (fun p => Quotient.mk zkSetoid
        (diagPow ![(p.1.1.val : ℤ), (p.1.2.val : ℤ), 0] * embedK (Quotient.out p.2)))
  refine ⟨S, fun f hf c hc => ?_⟩
  rw [Set.Finite.mem_toFinset] at hc
  rcases hc with ⟨g, rfl, hne⟩
  obtain ⟨k1, k2, e, he21, he10, rfl⟩ := cartan_decomp g
  have hne' : f.toFun (diagPow e * embedK k2) ≠ 0 := by
    intro hz; apply hne
    have := f.equiv ⟨embedK k1, ⟨1, k1, by simp⟩⟩ (diagPow e * embedK k2)
    rw [← mul_assoc] at this; rw [this, hz, Matrix.mulVec_zero]
  obtain ⟨hd1, hd2⟩ := fixed_Km_diag_bound m hf e he21 he10 k2 hne'
  have h2m : (e 0 - e 2).toNat < 2 * m := by omega
  have h1m : (e 1 - e 2).toNat < m := by omega
  let q := QuotientGroup.mk (s := (redKm (2 * m)).ker) k2
  rw [Finset.mem_image]
  refine ⟨((⟨(e 0 - e 2).toNat, h2m⟩, ⟨(e 1 - e 2).toNat, h1m⟩), q),
    Finset.mem_product.mpr ⟨Finset.mem_univ _, ftQ.complete q⟩, ?_⟩
  apply Quotient.sound
  let e' : Fin 3 → ℤ := ![((e 0 - e 2).toNat : ℤ), ((e 1 - e 2).toNat : ℤ), 0]
  have he'_eq : ∀ i : Fin 3, e' i = e i - e 2 := fun i => by
    fin_cases i <;> dsimp [e'] <;> omega
  let z2 : ℚ_[2]ˣ := Units.mk0 ((2 : ℚ_[2]) ^ (e 2)) (zpow_ne_zero _ (by norm_num))
  have hdiag : diagPow e = scalarQ z2 * diagPow e' := by
    apply Units.ext; ext i j
    change (diagPow e).val i j = ((scalarQ z2).val * (diagPow e').val) i j
    rw [scalarQ_val, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    change Matrix.diagonal (fun a => (2 : ℚ_[2]) ^ e a) i j =
      z2.val * Matrix.diagonal (fun a => (2 : ℚ_[2]) ^ e' a) i j
    simp only [Matrix.diagonal_apply, z2, Units.val_mk0]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte, he'_eq]
      rw [← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]; congr 1; omega
    · simp [h]
  have hker : redKm (2 * m) (Quotient.out q * k2⁻¹) = 1 := by
    have hq : QuotientGroup.mk (s := (redKm (2 * m)).ker) (Quotient.out q) = q := Quotient.out_eq q
    have hmem : (Quotient.out q)⁻¹ * k2 ∈ (redKm (2 * m)).ker := QuotientGroup.eq.mp hq
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hmem
    rw [map_mul, map_inv, hmem, mul_inv_cancel]
  have he'_bd : ∀ i : Fin 3, 0 ≤ e' i ∧ e' i ≤ (2 * m : ℕ) := fun i => by
    fin_cases i <;> dsimp [e'] <;> omega
  obtain ⟨B, hB⟩ := diagPow_conj_K_of_bound he'_bd hker
  change (diagPow e' * embedK (Quotient.out q)) *
      (embedK k1 * diagPow e * embedK k2)⁻¹ ∈ ZK
  have hcalc : (diagPow e' * embedK (Quotient.out q)) *
      (embedK k1 * diagPow e * embedK k2)⁻¹ =
      scalarQ z2⁻¹ * embedK (B * k1⁻¹) := by
    have hcomm_inv : ∀ x : GL (Fin 3) ℚ_[2], x * (scalarQ z2)⁻¹ = (scalarQ z2)⁻¹ * x := fun x => by
      rw [← map_inv, scalarQ_comm]
    rw [hdiag, map_mul, map_inv, hB]
    calc diagPow e' * embedK (Quotient.out q) *
          (embedK k1 * (scalarQ z2 * diagPow e') * embedK k2)⁻¹
        = diagPow e' * embedK (Quotient.out q) *
          ((embedK k2)⁻¹ * ((diagPow e')⁻¹ * (scalarQ z2)⁻¹) * (embedK k1)⁻¹) := by
          simp only [mul_inv_rev, mul_assoc]
      _ = (scalarQ z2)⁻¹ *
          ((diagPow e' * embedK (Quotient.out q) * (embedK k2)⁻¹ * (diagPow e')⁻¹) *
            (embedK k1)⁻¹) := by
          simp only [← mul_assoc]
          rw [hcomm_inv (diagPow e' * embedK (Quotient.out q) * (embedK k2)⁻¹ * (diagPow e')⁻¹)]
          simp only [mul_assoc]
      _ = scalarQ z2⁻¹ *
          (diagPow e' * embedK (Quotient.out q * k2⁻¹) * (diagPow e')⁻¹ * (embedK k1)⁻¹) := by
          rw [map_inv, map_mul, map_inv]; simp only [mul_assoc]
  rw [hcalc]; exact ⟨z2⁻¹, B * k1⁻¹, rfl⟩

private lemma piRep_isAdmissible : OMA.S_mo_133615.IsAdmissible ℤ_[2] piRep := by
  intro m
  obtain ⟨S, hS⟩ := exists_finite_support_Km m
  let ev : OMA.S_mo_133615.fixedSubspace piRep
      (OMA.S_mo_133615.principalCongruenceSet ℚ_[2] ℤ_[2] 3 m) →ₗ[ℂ]
      (S → (Fin 3 → ℂ)) := {
    toFun := fun f c => f.1.toFun (Quotient.out c.1)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hinj : Function.Injective ev := by
    intro f1 f2 heq
    apply Subtype.ext; apply cind_ext; intro g
    by_contra hne
    have hdiff_ne : (f1.1 - f2.1).toFun g ≠ 0 := sub_ne_zero.mpr hne
    have hdiff_fix : ∀ x ∈ OMA.S_mo_133615.principalCongruenceSet ℚ_[2] ℤ_[2] 3 m,
        piRep x (f1.1 - f2.1) = f1.1 - f2.1 := fun x hx => by
      rw [map_sub, f1.2 x hx, f2.2 x hx]
    have hmem : Quotient.mk zkSetoid g ∈ S :=
      hS (f1.1 - f2.1) hdiff_fix ((Set.Finite.mem_toFinset _).mpr ⟨g, rfl, hdiff_ne⟩)
    have h0 := congrFun heq ⟨Quotient.mk zkSetoid g, hmem⟩
    change f1.1.toFun (Quotient.out _) = f2.1.toFun (Quotient.out _) at h0
    have hsub0 : (f1.1 - f2.1).toFun (Quotient.out (Quotient.mk zkSetoid g)) = 0 :=
      sub_eq_zero.mpr h0
    have hr : zkSetoid.r g (Quotient.out (Quotient.mk zkSetoid g)) :=
      Quotient.exact (Quotient.out_eq _).symm
    exact ((equiv_ne_zero_iff (f1.1 - f2.1).equiv hr).mp hdiff_ne) hsub0
  exact Module.Finite.of_injective ev hinj

/-! #### Finite averaging over `K_m / K_r` -/

private lemma exists_avg_Km (m r : ℕ) (_hmr : m ≤ r) (f : CInd)
    (hf : ∀ x ∈ OMA.S_mo_133615.principalCongruenceSet ℚ_[2] ℤ_[2] 3 r, piRep x f = f) :
    ∃ (R : Finset (GL (Fin 3) ℤ_[2])), R.Nonempty ∧
      (∀ a ∈ R, redKm m a = 1) ∧
      let favg : CInd := ((1 : ℂ) / (R.card : ℂ)) • ∑ a ∈ R, piRep (embedK a) f
      ∀ x ∈ OMA.S_mo_133615.principalCongruenceSet ℚ_[2] ℤ_[2] 3 m, piRep x favg = favg := by
  classical
  let H : Subgroup (redKm m).ker := ((redKm r).ker).subgroupOf (redKm m).ker
  have hfinH : Finite ((redKm m).ker ⧸ H) := by
    let φ : (redKm m).ker →* GL (Fin 3) ℤ_[2] ⧸ (redKm r).ker :=
      (QuotientGroup.mk' (redKm r).ker).comp (redKm m).ker.subtype
    have hker : φ.ker = H := by
      ext x; simp [φ, H, Subgroup.mem_subgroupOf, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
    let e := QuotientGroup.quotientMulEquivOfEq hker.symm
    exact Finite.of_injective (fun q => QuotientGroup.kerLift φ (e q))
      ((QuotientGroup.kerLift_injective φ).comp e.injective)
  let ftQ : Fintype ((redKm m).ker ⧸ H) := @Fintype.ofFinite _ hfinH
  have hrep_eq : ∀ (a b : (redKm m).ker),
      (QuotientGroup.leftRel H) a b →
      piRep (embedK a.1) f = piRep (embedK b.1) f := by
    intro a b hab
    have hbr : redKm r (a.1⁻¹ * b.1) = 1 := (QuotientGroup.leftRel_apply).mp hab
    have hfix := hf (embedK (a.1⁻¹ * b.1)) ((mem_principalCongruence_iff r _).mpr ⟨_, rfl, hbr⟩)
    calc piRep (embedK a.1) f
        = piRep (embedK a.1) (piRep (embedK (a.1⁻¹ * b.1)) f) := by rw [hfix]
      _ = (piRep (embedK a.1) * piRep (embedK (a.1⁻¹ * b.1))) f := rfl
      _ = piRep (embedK (a.1 * (a.1⁻¹ * b.1))) f := by rw [← map_mul, ← map_mul]
      _ = piRep (embedK b.1) f := by rw [mul_inv_cancel_left]
  let liftFn : ((redKm m).ker ⧸ H) → CInd :=
    Quotient.lift (fun a : (redKm m).ker => piRep (embedK a.1) f) hrep_eq
  let R : Finset (GL (Fin 3) ℤ_[2]) := ftQ.elems.image (fun q => (Quotient.out q).1)
  have hinj_out :
      Set.InjOn (fun q : (redKm m).ker ⧸ H => (Quotient.out q).1) (ftQ.elems : Set _) := by
    intro q1 _ q2 _ heq
    have : Quotient.out q1 = Quotient.out q2 := Subtype.ext heq
    rw [← Quotient.out_eq q1, ← Quotient.out_eq q2, this]
  have hsum_eq : ∑ a ∈ R, piRep (embedK a) f = ∑ q ∈ ftQ.elems, liftFn q := by
    rw [Finset.sum_image (fun q1 h1 q2 h2 he => hinj_out h1 h2 he)]
    refine Finset.sum_congr rfl fun q _ => ?_
    conv_rhs => rw [← Quotient.out_eq q]
    rfl
  refine ⟨R, ?_, ?_, fun x hx => ?_⟩
  · exact ⟨(Quotient.out (1 : (redKm m).ker ⧸ H)).1,
      Finset.mem_image.mpr ⟨1, ftQ.complete 1, rfl⟩⟩
  · intro a ha; rcases Finset.mem_image.mp ha with ⟨q, _, rfl⟩; exact (Quotient.out q).2
  · rw [map_smul, hsum_eq]
    congr 1
    rcases (mem_principalCongruence_iff m x).mp hx with ⟨A, rfl, hA⟩
    rw [map_sum]
    let eL : ((redKm m).ker ⧸ H) ≃ ((redKm m).ker ⧸ H) :=
      Equiv.mulLeft (QuotientGroup.mk (s := H) ⟨A, hA⟩)
    refine Finset.sum_equiv eL (fun q => by simp [ftQ.complete]) fun q _ => ?_
    induction q using Quotient.ind with
    | _ b =>
      change piRep (embedK A) (piRep (embedK b.1) f) = piRep (embedK (A * b.1)) f
      rw [← Module.End.mul_apply, ← map_mul, ← map_mul]

/-! #### Irreducibility of `piRep` -/

private lemma piRep_end_scalar (T : CInd →ₗ[ℂ] CInd)
    (hcomm : ∀ g : GL (Fin 3) ℚ_[2], ∀ f : CInd, T (piRep g f) = piRep g (T f)) :
    ∃ c : ℂ, ∀ f : CInd, T f = c • f := by
  have hsupp : ∀ v : Fin 3 → ℂ, ∀ g : GL (Fin 3) ℚ_[2], g ∉ ZK →
      (T (indVec 1 v)).toFun g = 0 := by
    intro v g hg
    obtain ⟨k1, k2, e, he21, he10, rfl⟩ := cartan_decomp g
    have hne_e : e 0 ≠ e 2 := by
      intro heq; apply hg
      have he1 : e 1 = e 2 := by omega
      let z2 : ℚ_[2]ˣ := Units.mk0 ((2 : ℚ_[2]) ^ (e 2)) (zpow_ne_zero _ (by norm_num))
      refine ⟨z2, k1 * k2, ?_⟩
      have hd : diagPow e = scalarQ z2 := by
        apply Units.ext; ext i j; rw [scalarQ_val]
        simp only [diagPow, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, z2, Units.val_mk0]
        by_cases h : i = j
        · subst h; fin_cases i <;> simp [heq, he1]
        · simp [h]
      rw [hd, map_mul, mul_assoc]
      rw [← mul_assoc (embedK k1), ← scalarQ_comm z2 (embedK k1), mul_assoc]
    have hfix1 : ∀ x ∈ OMA.S_mo_133615.principalCongruenceSet ℚ_[2] ℤ_[2] 3 1,
        piRep x (T (indVec 1 v)) = T (indVec 1 v) := fun x hx => by
      rw [← hcomm]
      congr 1
      rcases (mem_principalCongruence_iff 1 x).mp hx with ⟨A, rfl, hA⟩
      apply cind_ext; intro y; rw [piRep_apply]
      have hAzk : embedK A ∈ ZK := ⟨1, A, by simp⟩
      by_cases hy : y ∈ ZK
      · have hya : y * embedK A ∈ ZK := ZK.mul_mem hy hAzk
        have hy1 : y * (1 : GL (Fin 3) ℚ_[2])⁻¹ ∈ ZK := by simpa using hy
        have hya1 : (y * embedK A) * (1 : GL (Fin 3) ℚ_[2])⁻¹ ∈ ZK := by simpa using hya
        simp only [indVec, hy1, hya1, ↓reduceDIte]
        have heq : (⟨y * embedK A * 1⁻¹, hya1⟩ : ZK) =
            ⟨y * 1⁻¹, hy1⟩ * ⟨embedK A, hAzk⟩ := Subtype.ext (by simp)
        rw [heq, map_mul, sigmaZK_embedK, redK1_eq_one_of_redKm_one hA, sigma_one, mul_one]
      · have hya : y * embedK A ∉ ZK := fun hm => hy (by
          have := ZK.mul_mem hm (ZK.inv_mem hAzk); rwa [mul_inv_cancel_right] at this)
        simp [indVec, hy, hya]
    have h0 : (T (indVec 1 v)).toFun (diagPow e * embedK k2) = 0 := by
      by_contra hne
      obtain ⟨hd1, hd2⟩ := fixed_Km_diag_bound 1 hfix1 e he21 he10 k2 hne
      omega
    have := (T (indVec 1 v)).equiv ⟨embedK k1, ⟨1, k1, by simp⟩⟩ (diagPow e * embedK k2)
    rw [← mul_assoc] at this; rw [this, h0, Matrix.mulVec_zero]
  let T0 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := {
    toFun := fun v => (T (indVec 1 v)).toFun 1
    map_add' := fun u v => by
      have : indVec 1 (u + v) = indVec 1 u + indVec 1 v := cind_ext fun x => by
        rw [cind_add_apply]
        by_cases hx : x * (1 : GL (Fin 3) ℚ_[2])⁻¹ ∈ ZK
        · simp only [indVec, hx, ↓reduceDIte, Matrix.mulVec_add]
        · simp only [indVec, hx, ↓reduceDIte, add_zero]
      rw [this, map_add, cind_add_apply]
    map_smul' := fun c v => by
      have : indVec 1 (c • v) = c • indVec 1 v := cind_ext fun x => by
        rw [cind_smul_apply]
        by_cases hx : x * (1 : GL (Fin 3) ℚ_[2])⁻¹ ∈ ZK
        · simp only [indVec, hx, ↓reduceDIte, Matrix.mulVec_smul]
        · simp only [indVec, hx, ↓reduceDIte, smul_zero]
      rw [this, map_smul, cind_smul_apply]; rfl
  }
  have hT0_comm : ∀ g : GL (Fin 3) (ZMod 2), ∀ v : Fin 3 → ℂ,
      T0 ((sigma g).val.mulVec v) = (sigma g).val.mulVec (T0 v) := by
    intro g v
    have hsurj : ∃ k : GL (Fin 3) ℤ_[2], redK1 k = g := by
      obtain ⟨b1, b2, w, hb1, hb2, rfl⟩ := bruhat_F2 g
      refine ⟨liftUpperF2 b1 * swapZ w * liftUpperF2 b2, ?_⟩
      rw [map_mul, map_mul, redK1_liftUpperF2 b1 hb1, redK1_liftUpperF2 b2 hb2]; rfl
    rcases hsurj with ⟨k, rfl⟩
    have hvec : piRep (embedK k) (indVec 1 v) = indVec 1 ((sigma (redK1 k)).val.mulVec v) := by
      apply cind_ext; intro x; rw [piRep_apply]
      have hkzk : embedK k ∈ ZK := ⟨1, k, by simp⟩
      by_cases hx : x ∈ ZK
      · have hxk : x * embedK k ∈ ZK := ZK.mul_mem hx hkzk
        have hx1 : x * (1 : GL (Fin 3) ℚ_[2])⁻¹ ∈ ZK := by simpa using hx
        have hxk1 : (x * embedK k) * (1 : GL (Fin 3) ℚ_[2])⁻¹ ∈ ZK := by simpa using hxk
        simp only [indVec, hx1, hxk1, ↓reduceDIte]
        have heq : (⟨x * embedK k * 1⁻¹, hxk1⟩ : ZK) =
            ⟨x * 1⁻¹, hx1⟩ * ⟨embedK k, hkzk⟩ := Subtype.ext (by simp)
        rw [heq, map_mul, sigmaZK_embedK, Matrix.mulVec_mulVec]; rfl
      · have hxk : x * embedK k ∉ ZK := fun hm => hx (by
          have := ZK.mul_mem hm (ZK.inv_mem hkzk); rwa [mul_inv_cancel_right] at this)
        simp [indVec, hx, hxk]
    change (T (indVec 1 ((sigma (redK1 k)).val.mulVec v))).toFun 1 = _
    rw [← hvec, hcomm, piRep_apply, one_mul]
    have heq := (T (indVec 1 v)).equiv ⟨embedK k, ⟨1, k, by simp⟩⟩ 1
    rw [mul_one, sigmaZK_embedK] at heq
    exact heq
  obtain ⟨c, hc⟩ := sigma_schur T0 hT0_comm
  refine ⟨c, fun f => ?_⟩
  have hind1 : ∀ v : Fin 3 → ℂ, T (indVec 1 v) = c • indVec 1 v := fun v => by
    apply cind_ext; intro x
    rw [cind_smul_apply]
    by_cases hx : x ∈ ZK
    · have heq := (T (indVec 1 v)).equiv ⟨x, hx⟩ 1
      rw [mul_one] at heq
      have h1 : (T (indVec 1 v)).toFun 1 = c • v := hc v
      rw [heq, h1, Matrix.mulVec_smul]
      have hx1 : x * (1 : GL (Fin 3) ℚ_[2])⁻¹ ∈ ZK := by simpa using hx
      simp only [indVec, hx1, ↓reduceDIte]
      have : (⟨x * 1⁻¹, hx1⟩ : ZK) = ⟨x, hx⟩ := Subtype.ext (by simp)
      rw [this]
    · rw [hsupp v x hx, indVec_of_not_mem _ _ _ (by simpa using hx), smul_zero]
  have hind : ∀ g v, T (indVec g v) = c • indVec g v := fun g v => by
    have : indVec g v = piRep g⁻¹ (indVec 1 v) := by rw [piRep_indVec]; simp
    rw [this, hcomm, hind1, map_smul]
  rw [cind_eq_sum_indVec f, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun q _ => hind _ _

private lemma piRep_isIrreducible : OMA.S_mo_133615.IsIrreducible piRep := by
  refine ⟨⟨⟨indVec 1 vecV1, 0, fun h => vecV1_ne_zero (by
    have := congrArg (fun f : CInd => f.toFun 1) h
    rwa [indVec_self, cind_zero_apply] at this)⟩⟩, fun W hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hneW : ∃ w0 ∈ W, w0 ≠ (0 : CInd) := by
      by_contra hc; apply hbot; ext u; simp only [Submodule.mem_bot]
      exact ⟨fun hu => by by_contra h0; exact hc ⟨u, hu, h0⟩, fun h => h ▸ W.zero_mem⟩
    rcases hneW with ⟨w0, hw0W, hw0ne⟩
    have hproj_ex : ∀ x : CInd, ∃ w ∈ W, ∀ u ∈ W, ipInd u (x - w) = 0 := by
      intro x
      obtain ⟨m, hm⟩ := piRep_isSmooth x
      let Vm := OMA.S_mo_133615.fixedSubspace piRep
        (OMA.S_mo_133615.principalCongruenceSet ℚ_[2] ℤ_[2] 3 m)
      have hfinVm : Module.Finite ℂ Vm := piRep_isAdmissible m
      have hfinWm : Module.Finite ℂ (W ⊓ Vm : Submodule ℂ CInd) :=
        Module.Finite.of_injective (Submodule.inclusion (inf_le_right : W ⊓ Vm ≤ Vm))
          (Submodule.inclusion_injective _)
      obtain ⟨w, hw, hperp⟩ := exists_orth_proj ipInd ipInd_add_right ipInd_smul_right
        ipInd_add_left ipInd_smul_left (fun _ h => ipInd_self_eq_zero h) (W ⊓ Vm) x
      refine ⟨w, hw.1, fun u hu => ?_⟩
      obtain ⟨ru, hru⟩ := piRep_isSmooth u
      let r := max m ru
      have hr_u : ∀ g ∈ OMA.S_mo_133615.principalCongruenceSet ℚ_[2] ℤ_[2] 3 r,
          piRep g u = u := fun g hg => by
        rcases (mem_principalCongruence_iff r g).mp hg with ⟨A, rfl, hA⟩
        exact hru _
          ((mem_principalCongruence_iff ru _).mpr ⟨A, rfl, redKm_le (le_max_right _ _) hA⟩)
      obtain ⟨R, hRne, hRm, hRfix⟩ := exists_avg_Km m r (le_max_left _ _) u hr_u
      let uavg : CInd := ((1 : ℂ) / (R.card : ℂ)) • ∑ a ∈ R, piRep (embedK a) u
      have huavgW : uavg ∈ W :=
        W.smul_mem _ (W.sum_mem fun a _ => hW (embedK a) u hu)
      have huavgVm : uavg ∈ Vm := hRfix
      have hxwVm : ∀ a ∈ R, piRep (embedK a) (x - w) = x - w := fun a ha => by
        have hmem := (mem_principalCongruence_iff m _).mpr ⟨a, rfl, hRm a ha⟩
        rw [map_sub, hm _ hmem, hw.2 _ hmem]
      have hcard_ne : (R.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hRne).ne'
      have hip_eq : ipInd uavg (x - w) = ipInd u (x - w) := by
        dsimp only [uavg]
        rw [ipInd_smul_left]
        have hsum_ip : ∀ s : Finset (GL (Fin 3) ℤ_[2]),
            ipInd (∑ a ∈ s, piRep (embedK a) u) (x - w) =
              ∑ a ∈ s, ipInd (piRep (embedK a) u) (x - w) := by
          classical
          intro s
          induction s using Finset.induction_on with
          | empty =>
            have h0 := ipInd_smul_left 0 (x - w) 0
            simpa using h0
          | insert a t ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ipInd_add_left, ih]
        rw [hsum_ip R]
        have hterm : ∀ a ∈ R, ipInd (piRep (embedK a) u) (x - w) = ipInd u (x - w) := fun a ha => by
          conv_lhs => arg 2; rw [← hxwVm a ha]
          exact ipInd_piRep (embedK a) u (x - w)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        have hconj : starRingEnd ℂ ((1 : ℂ) / (R.card : ℂ)) = (1 : ℂ) / (R.card : ℂ) := by
          simp
        rw [hconj]; field_simp
      rw [← hip_eq]
      exact hperp uavg ⟨huavgW, huavgVm⟩
    have hproj_uniq : ∀ x w1 w2, w1 ∈ W → w2 ∈ W →
        (∀ u ∈ W, ipInd u (x - w1) = 0) → (∀ u ∈ W, ipInd u (x - w2) = 0) → w1 = w2 := by
      intro x w1 w2 h1 h2 p1 p2
      have hsub : w1 - w2 ∈ W := W.sub_mem h1 h2
      have h0 : ipInd (w1 - w2) (w1 - w2) = 0 := by
        conv_lhs => arg 2; rw [show w1 - w2 = (x - w2) + (-1 : ℂ) • (x - w1) by module]
        rw [ipInd_add_right, ipInd_smul_right, p2 _ hsub, p1 _ hsub]
        ring
      exact sub_eq_zero.mp (ipInd_self_eq_zero h0)
    let P : CInd →ₗ[ℂ] CInd := {
      toFun := fun x => Classical.choose (hproj_ex x)
      map_add' := fun x y => by
        have hx := Classical.choose_spec (hproj_ex x)
        have hy := Classical.choose_spec (hproj_ex y)
        have hxy := Classical.choose_spec (hproj_ex (x + y))
        exact hproj_uniq (x + y) _ _ hxy.1 (W.add_mem hx.1 hy.1) hxy.2 fun u hu => by
          rw [show x + y - (Classical.choose (hproj_ex x) + Classical.choose (hproj_ex y)) =
            (x - Classical.choose (hproj_ex x)) + (y - Classical.choose (hproj_ex y)) by abel,
            ipInd_add_right, hx.2 u hu, hy.2 u hu, add_zero]
      map_smul' := fun c x => by
        have hx := Classical.choose_spec (hproj_ex x)
        have hcx := Classical.choose_spec (hproj_ex (c • x))
        exact hproj_uniq (c • x) _ _ hcx.1 (W.smul_mem c hx.1) hcx.2 fun u hu => by
          change ipInd u (c • x - c • Classical.choose (hproj_ex x)) = 0
          rw [← smul_sub, ipInd_smul_right, hx.2 u hu, mul_zero]
    }
    have hP_comm : ∀ g x, P (piRep g x) = piRep g (P x) := fun g x => by
      have hx := Classical.choose_spec (hproj_ex x)
      have hgx := Classical.choose_spec (hproj_ex (piRep g x))
      exact hproj_uniq (piRep g x) _ _ hgx.1 (hW g _ hx.1) hgx.2 fun u hu => by
        rw [← map_sub, ← ipInd_piRep g⁻¹ u, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
          map_one, Module.End.one_apply]
        exact hx.2 _ (hW g⁻¹ u hu)
    obtain ⟨c, hc⟩ := piRep_end_scalar P hP_comm
    have hPw0 : P w0 = w0 := by
      have h := Classical.choose_spec (hproj_ex w0)
      exact hproj_uniq w0 _ w0 h.1 hw0W h.2 fun u _ => by
        rw [sub_self]; have := ipInd_smul_right u 0 0; simpa using this
    have hc1 : c = 1 := by
      have h0 : (c - 1) • w0 = 0 := by rw [sub_smul, one_smul, ← hc w0, hPw0, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hw0ne)
    ext x; simp only [Submodule.mem_top, iff_true]
    have hx := (Classical.choose_spec (hproj_ex x)).1
    have hPx : P x = x := by rw [hc x, hc1, one_smul]
    rwa [← hPx]

/-! #### Supercuspidality of `piRep`: compact support mod center & zero Jacquet modules -/

private lemma k0_double_coset_finite (t : GL (Fin 3) ℚ_[2]) :
    ∃ S : Finset (GL (Fin 3) ℚ_[2]), ∀ k : GL (Fin 3) ℤ_[2],
      ∃ s ∈ S, ∃ k' : GL (Fin 3) ℤ_[2], embedK k * t = s * embedK k' := by
  classical
  obtain ⟨m, hm⟩ := conj_congruence_sub t⁻¹ 0
  let ftQ : Fintype (GL (Fin 3) ℤ_[2] ⧸ (redKm m).ker) :=
    @Fintype.ofFinite _ (finite_quot_ker_redKm m)
  refine ⟨ftQ.elems.image (fun q => embedK (Quotient.out q) * t), fun k => ?_⟩
  let q := QuotientGroup.mk (s := (redKm m).ker) k
  have hmem : (Quotient.out q)⁻¹ * k ∈ (redKm m).ker := QuotientGroup.eq.mp (Quotient.out_eq q)
  obtain ⟨B, hB, _⟩ := hm ((Quotient.out q)⁻¹ * k) hmem
  refine ⟨embedK (Quotient.out q) * t, Finset.mem_image.mpr ⟨q, ftQ.complete q, rfl⟩, B, ?_⟩
  rw [hB, map_mul, map_inv]; group

private lemma piRep_hasCompactSupportModCenter :
    OMA.S_mo_133615.HasCompactSupportModCenter ℤ_[2] piRep := by
  classical
  intro v ℓ ⟨m, hℓ⟩
  obtain ⟨Sm, hSm⟩ := exists_finite_support_Km m
  let S1 : Finset (GL (Fin 3) ℚ_[2]) :=
    v.finSupp.toFinset.biUnion fun d => (k0_double_coset_finite (Quotient.out d)).choose
  let T : Finset (GL (Fin 3) ℚ_[2]) :=
    (Sm ×ˢ S1).image fun p => (Quotient.out p.1)⁻¹ * p.2
  let S : Finset (GL (Fin 3) ℚ_[2]) :=
    T.biUnion fun t => (k0_double_coset_finite t).choose
  refine ⟨S, fun g hne => ?_⟩
  obtain ⟨rv, hrv⟩ := piRep_isSmooth (piRep g v)
  let r := max m rv
  have hgv_fix : ∀ x ∈ OMA.S_mo_133615.principalCongruenceSet ℚ_[2] ℤ_[2] 3 r,
      piRep x (piRep g v) = piRep g v := fun x hx => by
    rcases (mem_principalCongruence_iff r x).mp hx with ⟨A, rfl, hA⟩
    exact hrv _ ((mem_principalCongruence_iff rv _).mpr ⟨A, rfl, redKm_le (le_max_right _ _) hA⟩)
  obtain ⟨R, hRne, hRm, hRfix⟩ := exists_avg_Km m r (le_max_left _ _) (piRep g v) hgv_fix
  let w : CInd := ((1 : ℂ) / (R.card : ℂ)) • ∑ a ∈ R, piRep (embedK a) (piRep g v)
  have hℓw : ℓ w = ℓ (piRep g v) := by
    dsimp only [w]
    rw [map_smul, map_sum, smul_eq_mul]
    have ht : ∀ a ∈ R, ℓ (piRep (embedK a) (piRep g v)) = ℓ (piRep g v) := fun a ha =>
      hℓ _ ((mem_principalCongruence_iff m _).mpr ⟨a, rfl, hRm a ha⟩) _
    rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
    have hc : (R.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hRne).ne'
    field_simp
  have hw_ne : w ≠ 0 := fun h0 => hne (by rw [← hℓw, h0, map_zero])
  have hsupp_ne : w.finSupp.toFinset.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hw_ne; apply cind_ext; intro x
    by_contra hx
    have : Quotient.mk zkSetoid x ∈ w.finSupp.toFinset :=
      (Set.Finite.mem_toFinset _).mpr ⟨x, rfl, hx⟩
    rw [hemp] at this; exact Finset.notMem_empty _ this
  rcases hsupp_ne with ⟨c, hc⟩
  have hcSm : c ∈ Sm := hSm w hRfix hc
  have hwc_ne : w.toFun (Quotient.out c) ≠ 0 := by
    have hm' := (Set.Finite.mem_toFinset _).mp hc
    rwa [← Quotient.out_eq c, mem_cosetSupport_mk w.equiv] at hm'
  have hex_a : ∃ a ∈ R, v.toFun (Quotient.out c * embedK a * g) ≠ 0 := by
    by_contra hall
    apply hwc_ne
    dsimp only [w]
    rw [cind_smul_apply, cind_sum_apply]
    have hsz : ∑ a ∈ R, (piRep (embedK a) (piRep g v)).toFun (Quotient.out c) = 0 := by
      apply Finset.sum_eq_zero; intro a ha
      change v.toFun (Quotient.out c * embedK a * g) = 0
      by_contra h; exact hall ⟨a, ha, h⟩
    rw [hsz, smul_zero]
  rcases hex_a with ⟨a, _, hva⟩
  let d := Quotient.mk zkSetoid (Quotient.out c * embedK a * g)
  have hd : d ∈ v.finSupp.toFinset := (Set.Finite.mem_toFinset _).mpr ⟨_, rfl, hva⟩
  have hrel : zkSetoid.r (Quotient.out c * embedK a * g) (Quotient.out d) :=
    Quotient.exact (Quotient.out_eq d).symm
  rcases (zk_rel_iff _ _).mp hrel with ⟨⟨hzk, hzk_mem⟩, hmul⟩
  rcases hzk_mem with ⟨z, k, hzeq⟩
  change Quotient.out c * embedK a * g = hzk * Quotient.out d at hmul
  rw [hzeq] at hmul
  obtain ⟨s1, hs1, k1, hk1⟩ := (k0_double_coset_finite (Quotient.out d)).choose_spec k
  have hs1_mem : s1 ∈ S1 := Finset.mem_biUnion.mpr ⟨d, hd, hs1⟩
  have ht_mem : (Quotient.out c)⁻¹ * s1 ∈ T :=
    Finset.mem_image.mpr ⟨(c, s1), Finset.mem_product.mpr ⟨hcSm, hs1_mem⟩, rfl⟩
  obtain ⟨s2, hs2, k2, hk2⟩ :=
    (k0_double_coset_finite ((Quotient.out c)⁻¹ * s1)).choose_spec a⁻¹
  have hs2_mem : s2 ∈ S := Finset.mem_biUnion.mpr ⟨_, ht_mem, hs2⟩
  refine ⟨z, s2, hs2_mem, k2 * k1, ?_⟩
  have hg_eq : g = scalarQ z * (s2 * embedK (k2 * k1)) := by
    have h1 :
        g = (embedK a)⁻¹ * (Quotient.out c)⁻¹ * (scalarQ z * (embedK k * Quotient.out d)) := by
      rw [← mul_assoc (scalarQ z), ← hmul]; group
    have hc1 := scalarQ_comm z (embedK a⁻¹ * (Quotient.out c)⁻¹)
    calc g = (embedK a)⁻¹ * (Quotient.out c)⁻¹ * (scalarQ z * (embedK k * Quotient.out d)) := h1
      _ = embedK a⁻¹ * (Quotient.out c)⁻¹ * (scalarQ z * (s1 * embedK k1)) := by
          rw [hk1, ← map_inv]
      _ = (embedK a⁻¹ * (Quotient.out c)⁻¹ * scalarQ z) * (s1 * embedK k1) := by
          simp only [mul_assoc]
      _ = (scalarQ z * (embedK a⁻¹ * (Quotient.out c)⁻¹)) * (s1 * embedK k1) := by rw [← hc1]
      _ = scalarQ z * (embedK a⁻¹ * ((Quotient.out c)⁻¹ * s1) * embedK k1) := by
          simp only [mul_assoc]
      _ = scalarQ z * (s2 * embedK (k2 * k1)) := by rw [hk2, map_mul]; simp only [mul_assoc]
  have hv_eq := congrArg Units.val hg_eq
  change g.val = (scalarQ z).val * (s2.val * (embedK (k2 * k1)).val) at hv_eq
  rw [hv_eq, scalarQ_val, Matrix.smul_mul, Matrix.one_mul]; rfl

private lemma upper_tri_inv (b : GL (Fin 3) ℚ_[2])
    (hb : ∀ i j : Fin 3, j < i → b.val i j = 0) :
    ∀ i j : Fin 3, j < i → (b⁻¹).val i j = 0 := by
  have hb11 : b.val 1 1 ≠ 0 := fun hz => gl_det_ne_zero b (by
    rw [Matrix.det_fin_three, hz, hb 1 0 (by omega), hb 2 0 (by omega), hb 2 1 (by omega)]; ring)
  have hmul : ∀ r s : Fin 3, (b.val * (b⁻¹).val) r s =
      (1 : Matrix (Fin 3) (Fin 3) ℚ_[2]) r s := fun r s =>
    congrFun (congrFun b.mul_inv r) s
  have h20 : (b⁻¹).val 2 0 = 0 := by
    have := hmul 2 0
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hb 2 0 (by omega), hb 2 1 (by omega),
      zero_mul, zero_add] at this
    change b.val 2 2 * (b⁻¹).val 2 0 = 0 at this
    have hb22 : b.val 2 2 ≠ 0 := fun hz => gl_det_ne_zero b (by
      rw [Matrix.det_fin_three, hz, hb 1 0 (by omega), hb 2 0 (by omega), hb 2 1 (by omega)]; ring)
    exact (mul_eq_zero.mp this).resolve_left hb22
  have h21 : (b⁻¹).val 2 1 = 0 := by
    have := hmul 2 1
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hb 2 0 (by omega), hb 2 1 (by omega),
      zero_mul, zero_add] at this
    change b.val 2 2 * (b⁻¹).val 2 1 = 0 at this
    have hb22 : b.val 2 2 ≠ 0 := fun hz => gl_det_ne_zero b (by
      rw [Matrix.det_fin_three, hz, hb 1 0 (by omega), hb 2 0 (by omega), hb 2 1 (by omega)]; ring)
    exact (mul_eq_zero.mp this).resolve_left hb22
  have h10 : (b⁻¹).val 1 0 = 0 := by
    have := hmul 1 0
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hb 1 0 (by omega), h20,
      zero_mul, mul_zero, zero_add, add_zero] at this
    change b.val 1 1 * (b⁻¹).val 1 0 = 0 at this
    exact (mul_eq_zero.mp this).resolve_left hb11
  intro i j hij
  match i, j with
  | 1, 0 => exact h10
  | 2, 0 => exact h20
  | 2, 1 => exact h21
  | 0, 0 | 0, 1 | 0, 2 | 1, 1 | 1, 2 | 2, 2 => exact absurd hij (by omega)

private lemma conj_parabolicUnipotent (b : GL (Fin 3) ℚ_[2])
    (hb : ∀ i j : Fin 3, j < i → b.val i j = 0)
    (r : ℕ) (u : GL (Fin 3) ℚ_[2]) (hu : u ∈ OMA.S_mo_133615.parabolicUnipotentSet ℚ_[2] 3 r) :
    b⁻¹ * u * b ∈ OMA.S_mo_133615.parabolicUnipotentSet ℚ_[2] 3 r := by
  have hbi := upper_tri_inv b hb
  have hdiff : (b⁻¹ * u * b).val - 1 = (b⁻¹).val * (u.val - 1) * b.val := by
    change (b⁻¹).val * u.val * b.val - 1 = _
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, b.inv_mul]
  have hentry : ∀ i j : Fin 3, (b⁻¹ * u * b).val i j -
      (1 : Matrix (Fin 3) (Fin 3) ℚ_[2]) i j =
      ∑ p : Fin 3, ∑ q : Fin 3, (b⁻¹).val i p * (u.val p q -
        (1 : Matrix (Fin 3) (Fin 3) ℚ_[2]) p q) * b.val q j := fun i j => by
    have := congrFun (congrFun hdiff i) j
    change (b⁻¹ * u * b).val i j - _ = ((b⁻¹).val * (u.val - 1) * b.val) i j at this
    rw [this, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; rfl
  have hzero : ∀ i j : Fin 3, ¬(i.val < r ∧ r ≤ j.val) →
      (b⁻¹ * u * b).val i j = (1 : Matrix (Fin 3) (Fin 3) ℚ_[2]) i j := by
    intro i j hnot
    rw [← sub_eq_zero, hentry]
    apply Finset.sum_eq_zero; intro p _
    apply Finset.sum_eq_zero; intro q _
    by_cases hpq : p.val < r ∧ r ≤ q.val
    · by_cases hip : p < i
      · rw [hbi i p hip, zero_mul, zero_mul]
      · by_cases hqj : j < q
        · rw [hb q j hqj, mul_zero]
        · exfalso; apply hnot
          have h1 : i.val ≤ p.val := le_of_not_gt hip
          have h2 : q.val ≤ j.val := le_of_not_gt hqj
          exact ⟨lt_of_le_of_lt h1 hpq.1, le_trans hpq.2 h2⟩
    · by_cases heq : p = q
      · subst heq; simp [hu.1 p]
      · simp [hu.2 p q heq hpq, Matrix.one_apply_ne heq]
  refine ⟨fun i => ?_, fun i j hij hnot => ?_⟩
  · have := hzero i i (fun ⟨h1, h2⟩ => by omega); simpa using this
  · rw [hzero i j hnot, Matrix.one_apply_ne hij]

private lemma parabolicUnipotent_mul {r : ℕ} {u1 u2 : GL (Fin 3) ℚ_[2]}
    (h1 : u1 ∈ OMA.S_mo_133615.parabolicUnipotentSet ℚ_[2] 3 r)
    (h2 : u2 ∈ OMA.S_mo_133615.parabolicUnipotentSet ℚ_[2] 3 r) :
    u1 * u2 ∈ OMA.S_mo_133615.parabolicUnipotentSet ℚ_[2] 3 r := by
  have he : ∀ i j : Fin 3, (u1 * u2).val i j =
      (1 : Matrix (Fin 3) (Fin 3) ℚ_[2]) i j +
      (if i.val < r ∧ r ≤ j.val then u1.val i j + u2.val i j else 0) := by
    intro i j
    change (u1.val * u2.val) i j = _
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    by_cases hij : i = j
    · subst hij
      have hn : ¬(i.val < r ∧ r ≤ i.val) := fun ⟨a, b⟩ => by omega
      simp only [Matrix.one_apply_eq, hn, ↓reduceIte, add_zero]
      match i with
      | 0 =>
        have h10 : u2.val 1 0 = 0 := h2.2 1 0 (by intro h; cases h) (by dsimp; omega)
        have h20 : u2.val 2 0 = 0 := h2.2 2 0 (by intro h; cases h) (by dsimp; omega)
        rw [h1.1 0, h2.1 0, h10, h20]; ring
      | 1 =>
        have h01 : u1.val 1 0 = 0 := h1.2 1 0 (by intro h; cases h) (by dsimp; omega)
        have h21 : u2.val 2 1 = 0 := h2.2 2 1 (by intro h; cases h) (by dsimp; omega)
        rw [h1.1 1, h2.1 1, h01, h21]; ring
      | 2 =>
        have h20 : u1.val 2 0 = 0 := h1.2 2 0 (by intro h; cases h) (by dsimp; omega)
        have h21 : u1.val 2 1 = 0 := h1.2 2 1 (by intro h; cases h) (by dsimp; omega)
        rw [h1.1 2, h2.1 2, h20, h21]; ring
    · simp only [Matrix.one_apply_ne hij, zero_add]
      by_cases hblk : i.val < r ∧ r ≤ j.val
      · simp only [hblk, and_self, ↓reduceIte]
        have hmid : ∀ k : Fin 3, k ≠ i → k ≠ j → u1.val i k * u2.val k j = 0 := by
          intro k hki hkj
          by_cases hkr : k.val < r
          · rw [h1.2 i k hki.symm (by omega), zero_mul]
          · rw [h2.2 k j hkj (by omega), mul_zero]
        have heq : u1.val i 0 * u2.val 0 j + u1.val i 1 * u2.val 1 j + u1.val i 2 * u2.val 2 j =
            u1.val i i * u2.val i j + u1.val i j * u2.val j j := by
          match i, j with
          | 0, 0 => exact (hij rfl).elim
          | 0, 1 =>
            have h := hmid 2 (by intro h; cases h) (by intro h; cases h); linear_combination h
          | 0, 2 =>
            have h := hmid 1 (by intro h; cases h) (by intro h; cases h); linear_combination h
          | 1, 0 =>
            have h := hmid 2 (by intro h; cases h) (by intro h; cases h); linear_combination h
          | 1, 1 => exact (hij rfl).elim
          | 1, 2 =>
            have h := hmid 0 (by intro h; cases h) (by intro h; cases h); linear_combination h
          | 2, 0 =>
            have h := hmid 1 (by intro h; cases h) (by intro h; cases h); linear_combination h
          | 2, 1 =>
            have h := hmid 0 (by intro h; cases h) (by intro h; cases h); linear_combination h
          | 2, 2 => exact (hij rfl).elim
        rw [heq, h1.1 i, h2.1 j]; ring
      · simp only [hblk, ↓reduceIte]
        have hall : ∀ k : Fin 3, u1.val i k * u2.val k j = 0 := by
          intro k
          by_cases hki : i = k
          · subst hki; rw [h2.2 i j hij hblk, mul_zero]
          · by_cases hkj : k = j
            · subst hkj; rw [h1.2 i k hij hblk, zero_mul]
            · by_cases h1k : i.val < r ∧ r ≤ k.val
              · rw [h2.2 k j hkj (by omega), mul_zero]
              · rw [h1.2 i k hki h1k, zero_mul]
        rw [hall 0, hall 1, hall 2]; ring
  refine ⟨fun i => by
      rw [he i i]; have hn : ¬(i.val < r ∧ r ≤ i.val) := by omega
      simp only [Matrix.one_apply_eq, hn, ↓reduceIte, add_zero],
    fun i j hij hn => by rw [he i j, Matrix.one_apply_ne hij]; simp [hn]⟩

private lemma sigma_four_sum_zero {a b : GL (Fin 3) (ZMod 2)} (v' : Fin 3 → ℂ)
    (hcomm : a * b = b * a) (hsq1 : a * a = 1) (hsq2 : b * b = 1)
    (hnofix : ∀ w : Fin 3 → ℂ, (sigma a).val.mulVec w = w → (sigma b).val.mulVec w = w → w = 0) :
    (sigma 1).val.mulVec v' + (sigma a).val.mulVec v' +
      (sigma b).val.mulVec v' + (sigma (a * b)).val.mulVec v' = 0 := by
  have hm : ∀ x y : GL (Fin 3) (ZMod 2), (sigma x).val * (sigma y).val = (sigma (x * y)).val :=
    fun x y => by rw [sigma_mul, Units.val_mul]
  refine hnofix _ ?_ ?_
  · simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hm, mul_one, hsq1, ← mul_assoc, one_mul]
    abel
  · simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hm, mul_one, hsq2]
    have h12' : b * (a * b) = a := by rw [← mul_assoc, ← hcomm, mul_assoc, hsq2, mul_one]
    rw [h12', hcomm]; abel

private lemma four_sub_eq {M : Type*} [AddCommGroup M] (a0 a1 a2 a3 f : M)
    (h : a0 + a1 + a2 + a3 = 0) :
    -(f + f + f + f) = (a0 - f) + (a1 - f) + (a2 - f) + (a3 - f) := by
  calc -(f + f + f + f) = 0 - (f + f + f + f) := (zero_sub _).symm
    _ = (a0 + a1 + a2 + a3) - (f + f + f + f) := by rw [h]
    _ = (a0 - f) + (a1 - f) + (a2 - f) + (a3 - f) := by abel

private lemma jacquet_four_sum_zero (k : GL (Fin 3) ℤ_[2]) (b : GL (Fin 3) ℚ_[2])
    (v : Fin 3 → ℂ) (u1 u2 : GL (Fin 3) ℤ_[2])
    (hcomm : redK1 u1 * redK1 u2 = redK1 u2 * redK1 u1)
    (hsq1 : redK1 u1 * redK1 u1 = 1) (hsq2 : redK1 u2 * redK1 u2 = 1)
    (hnofix : ∀ w : Fin 3 → ℂ, (sigma (redK1 u1)).val.mulVec w = w →
      (sigma (redK1 u2)).val.mulVec w = w → w = 0) :
    let f := indVec (embedK k * b) v
    piRep (b⁻¹ * embedK 1 * b) f + piRep (b⁻¹ * embedK u1 * b) f +
      piRep (b⁻¹ * embedK u2 * b) f + piRep (b⁻¹ * embedK (u1 * u2) * b) f = 0 := by
  classical
  dsimp only
  apply cind_ext; intro x
  simp only [cind_add_apply, cind_zero_apply, piRep_apply]
  have hterm : ∀ q : GL (Fin 3) ℤ_[2],
      (indVec (embedK k * b) v).toFun (x * (b⁻¹ * embedK q * b)) =
        if hx : x * (embedK k * b)⁻¹ ∈ ZK then
          (sigmaZK (⟨x * (embedK k * b)⁻¹, hx⟩ *
            ⟨embedK (k * q * k⁻¹), ⟨1, k * q * k⁻¹, by simp⟩⟩)).val.mulVec v
        else 0 := by
    intro q
    have hrel : x * (b⁻¹ * embedK q * b) * (embedK k * b)⁻¹ =
        (x * (embedK k * b)⁻¹) * embedK (k * q * k⁻¹) := by
      rw [map_mul, map_mul, map_inv]; group
    have hkzk : embedK (k * q * k⁻¹) ∈ ZK := ⟨1, k * q * k⁻¹, by simp⟩
    have hiff : x * (b⁻¹ * embedK q * b) * (embedK k * b)⁻¹ ∈ ZK ↔
        x * (embedK k * b)⁻¹ ∈ ZK := by
      rw [hrel]
      exact ⟨fun h => by
          have hk := ZK.mul_mem h (ZK.inv_mem hkzk)
          rwa [mul_inv_cancel_right] at hk,
        fun h => ZK.mul_mem h hkzk⟩
    by_cases hx : x * (embedK k * b)⁻¹ ∈ ZK
    · have hx' := hiff.mpr hx
      simp only [indVec, hx, hx', ↓reduceDIte]
      have hsub : (⟨x * (b⁻¹ * embedK q * b) * (embedK k * b)⁻¹, hx'⟩ : ZK) =
          ⟨x * (embedK k * b)⁻¹, hx⟩ *
            ⟨embedK (k * q * k⁻¹), ⟨1, k * q * k⁻¹, by simp⟩⟩ :=
        Subtype.ext hrel
      rw [hsub]
    · have hx' : ¬(x * (b⁻¹ * embedK q * b) * (embedK k * b)⁻¹ ∈ ZK) := fun h => hx (hiff.mp h)
      simp only [indVec, hx, hx', ↓reduceDIte]
  rw [hterm 1, hterm u1, hterm u2, hterm (u1 * u2)]
  by_cases hx : x * (embedK k * b)⁻¹ ∈ ZK
  · simp only [hx, ↓reduceDIte]
    have hS0 := sigma_four_sum_zero ((sigma (redK1 k⁻¹)).val.mulVec v) hcomm hsq1 hsq2 hnofix
    have hfac : ∀ q : GL (Fin 3) ℤ_[2],
        (sigmaZK (⟨x * (embedK k * b)⁻¹, hx⟩ *
          ⟨embedK (k * q * k⁻¹), ⟨1, k * q * k⁻¹, by simp⟩⟩)).val.mulVec v =
        ((sigmaZK ⟨x * (embedK k * b)⁻¹, hx⟩).val * (sigma (redK1 k)).val).mulVec
          ((sigma (redK1 q)).val.mulVec ((sigma (redK1 k⁻¹)).val.mulVec v)) := fun q => by
      rw [map_mul, sigmaZK_embedK, map_mul, map_mul, sigma_mul, sigma_mul,
        Units.val_mul, Units.val_mul, Units.val_mul]
      generalize (sigmaZK ⟨x * (embedK k * b)⁻¹, hx⟩).val = M0
      generalize (sigma (redK1 k)).val = M1
      generalize (sigma (redK1 q)).val = M2
      generalize (sigma (redK1 k⁻¹)).val = M3
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hfac 1, hfac u1, hfac u2, hfac (u1 * u2),
      ← Matrix.mulVec_add, ← Matrix.mulVec_add, ← Matrix.mulVec_add,
      map_one, map_mul, hS0, Matrix.mulVec_zero]
  · simp only [hx, ↓reduceDIte, add_zero]

private lemma jacquet_four_term (r : ℕ) (k : GL (Fin 3) ℤ_[2]) (b : GL (Fin 3) ℚ_[2])
    (hb : ∀ i j : Fin 3, j < i → b.val i j = 0) (v : Fin 3 → ℂ)
    (u1 u2 : GL (Fin 3) ℤ_[2])
    (hu1 : embedK u1 ∈ OMA.S_mo_133615.parabolicUnipotentSet ℚ_[2] 3 r)
    (hu2 : embedK u2 ∈ OMA.S_mo_133615.parabolicUnipotentSet ℚ_[2] 3 r)
    (hcomm : redK1 u1 * redK1 u2 = redK1 u2 * redK1 u1)
    (hsq1 : redK1 u1 * redK1 u1 = 1) (hsq2 : redK1 u2 * redK1 u2 = 1)
    (hnofix : ∀ w : Fin 3 → ℂ, (sigma (redK1 u1)).val.mulVec w = w →
      (sigma (redK1 u2)).val.mulVec w = w → w = 0) :
    indVec (embedK k * b) v ∈
      Submodule.span ℂ {w | ∃ u ∈ OMA.S_mo_133615.parabolicUnipotentSet ℚ_[2] 3 r,
        ∃ f : CInd, w = piRep u f - f} := by
  let f := indVec (embedK k * b) v
  let W := Submodule.span ℂ {w : CInd | ∃ u ∈ OMA.S_mo_133615.parabolicUnipotentSet ℚ_[2] 3 r,
    ∃ f' : CInd, w = piRep u f' - f'}
  have hN0 : b⁻¹ * embedK 1 * b ∈ OMA.S_mo_133615.parabolicUnipotentSet ℚ_[2] 3 r :=
    conj_parabolicUnipotent b hb r _
      ⟨fun i => by simp, fun i j hij _ => by simp [Matrix.one_apply_ne hij]⟩
  have hN1 := conj_parabolicUnipotent b hb r _ hu1
  have hN2 := conj_parabolicUnipotent b hb r _ hu2
  have hN3 : b⁻¹ * embedK (u1 * u2) * b ∈ OMA.S_mo_133615.parabolicUnipotentSet ℚ_[2] 3 r :=
    conj_parabolicUnipotent b hb r _ (by rw [map_mul]; exact parabolicUnipotent_mul hu1 hu2)
  have hsum0 := jacquet_four_sum_zero k b v u1 u2 hcomm hsq1 hsq2 hnofix
  have hsum_mem : (piRep (b⁻¹ * embedK 1 * b) f - f) + (piRep (b⁻¹ * embedK u1 * b) f - f) +
      (piRep (b⁻¹ * embedK u2 * b) f - f) + (piRep (b⁻¹ * embedK (u1 * u2) * b) f - f) ∈ W :=
    W.add_mem (W.add_mem (W.add_mem
      (Submodule.subset_span ⟨_, hN0, f, rfl⟩)
      (Submodule.subset_span ⟨_, hN1, f, rfl⟩))
      (Submodule.subset_span ⟨_, hN2, f, rfl⟩))
      (Submodule.subset_span ⟨_, hN3, f, rfl⟩)
  have h4eq : (4 : ℂ) • f = f + f + f + f := by
    rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
  have h4f : -((4 : ℂ) • f) ∈ W := by
    rw [h4eq, four_sub_eq _ _ _ _ f hsum0]; exact hsum_mem
  have hres := W.smul_mem (-(1 / 4 : ℂ)) h4f
  have hsimp : (-(1 / 4 : ℂ)) • (-((4 : ℂ) • f)) = f := by
    rw [smul_neg, smul_smul, show (-(1 / 4 : ℂ)) * 4 = -1 by norm_num, neg_one_smul, neg_neg]
  rwa [hsimp] at hres

private lemma transvZ_mem_parabolicUnipotent (r : ℕ) (a c : Fin 3) (hac : a ≠ c)
    (ha : a.val < r) (hc : r ≤ c.val) :
    embedK (transvZ a c hac 1) ∈ OMA.S_mo_133615.parabolicUnipotentSet ℚ_[2] 3 r :=
  ⟨fun i => by
      change algebraMap ℤ_[2] ℚ_[2]
        (((1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) + Matrix.single a c (1 : ℤ_[2])) i i) = 1
      rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
      have hne : ¬(a = i ∧ c = i) := fun ⟨h1, h2⟩ => hac (h1.trans h2.symm)
      simp [hne],
   fun i j hij hn => by
      change algebraMap ℤ_[2] ℚ_[2]
        (((1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) + Matrix.single a c (1 : ℤ_[2])) i j) = 0
      rw [Matrix.add_apply, Matrix.one_apply_ne hij, Matrix.single_apply]
      have hne : ¬(a = i ∧ c = j) := by rintro ⟨rfl, rfl⟩; exact hn ⟨ha, hc⟩
      simp [hne]⟩

private lemma transvF2_comm {a b c d : Fin 3} (hab : a ≠ b) (hcd : c ≠ d)
    (hbc : b ≠ c) (hda : d ≠ a) :
    redK1 (transvZ a b hab 1) * redK1 (transvZ c d hcd 1) =
      redK1 (transvZ c d hcd 1) * redK1 (transvZ a b hab 1) := by
  have hmul0 : ∀ {x y z w : Fin 3}, y ≠ z →
      Matrix.single x y (1 : ZMod 2) * Matrix.single z w (1 : ZMod 2) = 0 := by
    intro x y z w hyz
    ext r s; rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero; intro k _
    rw [Matrix.single_apply, Matrix.single_apply]
    by_cases hy : y = k
    · subst hy; simp [hyz.symm]
    · simp [hy]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, redK1_transvZ_eq, redK1_transvZ_eq]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hmul0 hbc, hmul0 hda,
    add_zero]
  abel

private lemma transvF2_sq {a b : Fin 3} (hab : a ≠ b) :
    redK1 (transvZ a b hab 1) * redK1 (transvZ a b hab 1) = 1 := by
  conv_lhs => arg 1; rw [← uF2_inv_eq a b hab]
  exact inv_mul_cancel _

private lemma piRep_hasZeroJacquetModules :
    OMA.S_mo_133615.HasZeroJacquetModules piRep := by
  intro r hr0 hr3
  apply cind_span_indVec
  intro g v
  obtain ⟨k, b, hb, rfl⟩ := iwasawa_decomp g
  have hr_cases : r = 1 ∨ r = 2 := by omega
  rcases hr_cases with rfl | rfl
  · refine jacquet_four_term 1 k b hb v
      (transvZ 0 1 (by intro h; cases h) 1) (transvZ 0 2 (by intro h; cases h) 1)
      (transvZ_mem_parabolicUnipotent 1 0 1 (by intro h; cases h) (by omega) (by omega))
      (transvZ_mem_parabolicUnipotent 1 0 2 (by intro h; cases h) (by omega) (by omega))
      (transvF2_comm _ _ (by intro h; cases h) (by intro h; cases h))
      (transvF2_sq _) (transvF2_sq _) ?_
    intro w h1 h2; rw [redK1_transvZ_12] at h1; rw [redK1_transvZ_13] at h2
    exact sigma_no_fix_N12 h1 h2
  · refine jacquet_four_term 2 k b hb v
      (transvZ 1 2 (by intro h; cases h) 1) (transvZ 0 2 (by intro h; cases h) 1)
      (transvZ_mem_parabolicUnipotent 2 1 2 (by intro h; cases h) (by omega) (by omega))
      (transvZ_mem_parabolicUnipotent 2 0 2 (by intro h; cases h) (by omega) (by omega))
      (transvF2_comm _ _ (by intro h; cases h) (by intro h; cases h))
      (transvF2_sq _) (transvF2_sq _) ?_
    intro w h1 h2; rw [redK1_transvZ_23] at h1; rw [redK1_transvZ_13] at h2
    exact sigma_no_fix_N21 h1 h2

/-! #### Genericity of `piRep` (Whittaker functional `whitFun`) -/

private noncomputable def chiU (u : GL (Fin 3) ℚ_[2]) : ℂ :=
  psi0 (u.val 0 1) * psi0 (u.val 1 2)

private lemma chiU_ne_zero (u : GL (Fin 3) ℚ_[2]) : chiU u ≠ 0 :=
  mul_ne_zero (psi0_ne_zero _) (psi0_ne_zero _)

private lemma upperUnipotent_mul {u1 u2 : GL (Fin 3) ℚ_[2]}
    (h1 : u1 ∈ OMA.S_mo_133615.upperUnipotentSet ℚ_[2] 3)
    (h2 : u2 ∈ OMA.S_mo_133615.upperUnipotentSet ℚ_[2] 3) :
    u1 * u2 ∈ OMA.S_mo_133615.upperUnipotentSet ℚ_[2] 3 := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · change (u1.val * u2.val) i i = 1
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    match i with
    | 0 => rw [h1.1 0, h2.1 0, h2.2 1 0 (by omega), h2.2 2 0 (by omega)]; ring
    | 1 => rw [h1.1 1, h2.1 1, h1.2 1 0 (by omega), h2.2 2 1 (by omega)]; ring
    | 2 => rw [h1.1 2, h2.1 2, h1.2 2 0 (by omega), h1.2 2 1 (by omega)]; ring
  · change (u1.val * u2.val) i j = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero; intro k _
    by_cases hki : k < i
    · rw [h1.2 i k hki, zero_mul]
    · rw [h2.2 k j (lt_of_lt_of_le hij (le_of_not_gt hki)), mul_zero]

private lemma upperUnipotent_inv {u : GL (Fin 3) ℚ_[2]}
    (hu : u ∈ OMA.S_mo_133615.upperUnipotentSet ℚ_[2] 3) :
    u⁻¹ ∈ OMA.S_mo_133615.upperUnipotentSet ℚ_[2] 3 := by
  have hut := upper_tri_inv u hu.2
  refine ⟨fun i => ?_, hut⟩
  have hmul : (u.val * (u⁻¹).val) i i = 1 := by
    have h := congrFun (congrFun u.mul_inv i) i
    exact h.trans (Matrix.one_apply_eq i)
  rw [Matrix.mul_apply, Fin.sum_univ_three] at hmul
  match i with
  | 0 => rw [hu.1 0, hut 1 0 (by omega), hut 2 0 (by omega)] at hmul; linear_combination hmul
  | 1 => rw [hu.1 1, hu.2 1 0 (by omega), hut 2 1 (by omega)] at hmul; linear_combination hmul
  | 2 => rw [hu.1 2, hu.2 2 0 (by omega), hu.2 2 1 (by omega)] at hmul; linear_combination hmul

private lemma upperUnipotent_det {u : GL (Fin 3) ℚ_[2]}
    (hu : u ∈ OMA.S_mo_133615.upperUnipotentSet ℚ_[2] 3) : u.val.det = 1 := by
  rw [Matrix.det_fin_three, hu.1 0, hu.1 1, hu.1 2,
    hu.2 1 0 (by omega), hu.2 2 0 (by omega), hu.2 2 1 (by omega)]; ring

private lemma chiU_mul {u1 u2 : GL (Fin 3) ℚ_[2]}
    (h1 : u1 ∈ OMA.S_mo_133615.upperUnipotentSet ℚ_[2] 3)
    (h2 : u2 ∈ OMA.S_mo_133615.upperUnipotentSet ℚ_[2] 3) :
    chiU (u1 * u2) = chiU u1 * chiU u2 := by
  unfold chiU
  have e01 : (u1 * u2).val 0 1 = u1.val 0 1 + u2.val 0 1 := by
    change (u1.val * u2.val) 0 1 = _; rw [Matrix.mul_apply, Fin.sum_univ_three]
    rw [h1.1 0, h2.1 1, h2.2 2 1 (by omega)]; ring
  have e12 : (u1 * u2).val 1 2 = u1.val 1 2 + u2.val 1 2 := by
    change (u1.val * u2.val) 1 2 = _; rw [Matrix.mul_apply, Fin.sum_univ_three]
    rw [h1.1 1, h2.1 2, h1.2 1 0 (by omega)]; ring
  rw [e01, e12, psi0_add, psi0_add]; ring

private lemma sigma_vecW_upper (A : GL (Fin 3) (ZMod 2))
    (h00 : A.val 0 0 = 1) (h10 : A.val 1 0 = 0) (h20 : A.val 2 0 = 0)
    (h11 : A.val 1 1 = 1) (h21 : A.val 2 1 = 0) (h22 : A.val 2 2 = 1) :
    (sigma A).val.mulVec vecW =
      ((if A.val 0 1 = 0 then (1 : ℂ) else -1) *
        (if A.val 1 2 = 0 then (1 : ℂ) else -1)) • vecW := by
  have hM : ∀ B : GL (Fin 3) (ZMod 2),
      A.val 0 1 = B.val 0 1 → A.val 0 2 = B.val 0 2 → A.val 1 2 = B.val 1 2 →
      B.val 0 0 = 1 → B.val 1 0 = 0 → B.val 2 0 = 0 →
      B.val 1 1 = 1 → B.val 2 1 = 0 → B.val 2 2 = 1 → A = B := by
    intro B e01 e02 e12 b00 b10 b20 b11 b21 b22
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j
    · exact h00.trans b00.symm
    · exact e01
    · exact e02
    · exact h10.trans b10.symm
    · exact h11.trans b11.symm
    · exact e12
    · exact h20.trans b20.symm
    · exact h21.trans b21.symm
    · exact h22.trans b22.symm
  rcases zmod2_cases (A.val 0 1) with h01 | h01 <;>
    rcases zmod2_cases (A.val 0 2) with h02 | h02 <;>
    rcases zmod2_cases (A.val 1 2) with h12 | h12
  · rw [h01, h12, hM 1 h01 h02 h12 rfl rfl rfl rfl rfl rfl, sigma_one]; simp
  · rw [h01, h12, hM fE23 h01 h02 h12 rfl rfl rfl rfl rfl rfl]
    simp [sigma_fE23_vecW]
  · rw [h01, h12, hM fE13 h01 h02 h12 rfl rfl rfl rfl rfl rfl]
    simp [sigma_fE13_vecW]
  · rw [h01, h12, hM (fE13 * fE23) h01 h02 h12 rfl rfl rfl rfl rfl rfl, sigma_mul]
    rw [show (sigma fE13 * sigma fE23).val = (sigma fE13).val * (sigma fE23).val from rfl,
      ← Matrix.mulVec_mulVec, sigma_fE23_vecW, Matrix.mulVec_neg, sigma_fE13_vecW]; simp
  · rw [h01, h12, hM fE12 h01 h02 h12 rfl rfl rfl rfl rfl rfl]
    simp [sigma_fE12_vecW]
  · rw [h01, h12, hM (fE23 * fE12) h01 h02 h12 rfl rfl rfl rfl rfl rfl, sigma_mul]
    rw [show (sigma fE23 * sigma fE12).val = (sigma fE23).val * (sigma fE12).val from rfl,
      ← Matrix.mulVec_mulVec, sigma_fE12_vecW, Matrix.mulVec_neg, sigma_fE23_vecW, neg_neg]; simp
  · rw [h01, h12, hM (fE13 * fE12) h01 h02 h12 rfl rfl rfl rfl rfl rfl, sigma_mul]
    rw [show (sigma fE13 * sigma fE12).val = (sigma fE13).val * (sigma fE12).val from rfl,
      ← Matrix.mulVec_mulVec, sigma_fE12_vecW, Matrix.mulVec_neg, sigma_fE13_vecW]; simp
  · rw [h01, h12, hM (fE12 * fE23) h01 h02 h12 rfl rfl rfl rfl rfl rfl, sigma_mul]
    rw [show (sigma fE12 * sigma fE23).val = (sigma fE12).val * (sigma fE23).val from rfl,
      ← Matrix.mulVec_mulVec, sigma_fE23_vecW, Matrix.mulVec_neg, sigma_fE12_vecW, neg_neg]; simp

private lemma ipC_vecW_sigma_upper {k : GL (Fin 3) ℤ_[2]}
    (hk : embedK k ∈ OMA.S_mo_133615.upperUnipotentSet ℚ_[2] 3) (v : Fin 3 → ℂ) :
    ipC vecW ((sigma (redK1 k)).val.mulVec v) = chiU (embedK k) * ipC vecW v := by
  have he : ∀ i j : Fin 3, ((k.val i j : ℚ_[2])) = (embedK k).val i j := fun _ _ => rfl
  have hk_diag : ∀ i : Fin 3, (redK1 k).val i i = 1 := fun i => by
    change PadicInt.toZMod (k.val i i) = 1
    have : k.val i i = 1 := Subtype.ext (hk.1 i)
    rw [this, map_one]
  have hk_low : ∀ i j : Fin 3, j < i → (redK1 k).val i j = 0 := fun i j hij => by
    change PadicInt.toZMod (k.val i j) = 0
    have : k.val i j = 0 := Subtype.ext (hk.2 i j hij)
    rw [this, map_zero]
  have hki := upperUnipotent_inv hk
  have hki' : embedK k⁻¹ ∈ OMA.S_mo_133615.upperUnipotentSet ℚ_[2] 3 := by rwa [map_inv]
  have hki_diag : ∀ i : Fin 3, (redK1 k⁻¹).val i i = 1 := fun i => by
    change PadicInt.toZMod ((k⁻¹).val i i) = 1
    have : (k⁻¹).val i i = 1 := Subtype.ext (hki'.1 i)
    rw [this, map_one]
  have hki_low : ∀ i j : Fin 3, j < i → (redK1 k⁻¹).val i j = 0 := fun i j hij => by
    change PadicInt.toZMod ((k⁻¹).val i j) = 0
    have : (k⁻¹).val i j = 0 := Subtype.ext (hki'.2 i j hij)
    rw [this, map_zero]
  have hchi_eq : chiU (embedK k) =
      (if PadicInt.toZMod (k.val 0 1) = 0 then (1 : ℂ) else -1) *
      (if PadicInt.toZMod (k.val 1 2) = 0 then (1 : ℂ) else -1) := by
    unfold chiU; rw [← he 0 1, ← he 1 2, psi0_on_int, psi0_on_int]
  have hinv_eq : (redK1 k⁻¹).val 0 1 = (redK1 k).val 0 1 ∧
      (redK1 k⁻¹).val 1 2 = (redK1 k).val 1 2 := by
    have hm01 : (redK1 k * redK1 k⁻¹).val 0 1 = 0 := by rw [← map_mul, mul_inv_cancel, map_one]; rfl
    have hm12 : (redK1 k * redK1 k⁻¹).val 1 2 = 0 := by rw [← map_mul, mul_inv_cancel, map_one]; rfl
    change ((redK1 k).val * (redK1 k⁻¹).val) 0 1 = 0 at hm01
    change ((redK1 k).val * (redK1 k⁻¹).val) 1 2 = 0 at hm12
    rw [Matrix.mul_apply, Fin.sum_univ_three, hk_diag 0, hki_diag 1, hki_low 2 1 (by omega)] at hm01
    rw [Matrix.mul_apply, Fin.sum_univ_three, hk_diag 1, hki_diag 2, hk_low 1 0 (by omega)] at hm12
    constructor
    · rcases zmod2_cases ((redK1 k).val 0 1) with h1 | h1 <;>
        rcases zmod2_cases ((redK1 k⁻¹).val 0 1) with h2 | h2 <;> simp_all
    · rcases zmod2_cases ((redK1 k).val 1 2) with h1 | h1 <;>
        rcases zmod2_cases ((redK1 k⁻¹).val 1 2) with h2 | h2 <;> simp_all
  have hshift : ipC vecW ((sigma (redK1 k)).val.mulVec v) =
      ipC ((sigma (redK1 k⁻¹)).val.mulVec vecW) v := by
    rw [← sigma_unitary (redK1 k) ((sigma (redK1 k⁻¹)).val.mulVec vecW) v, Matrix.mulVec_mulVec]
    have h1 : (sigma (redK1 k)).val * (sigma (redK1 k⁻¹)).val = 1 := by
      have hg : sigma (redK1 k) * sigma (redK1 k⁻¹) = 1 := by
        rw [← sigma_mul, ← map_mul, mul_inv_cancel, map_one, sigma_one]
      exact congrArg Units.val hg
    rw [h1, Matrix.one_mulVec]
  rw [hshift, sigma_vecW_upper (redK1 k⁻¹) (hki_diag 0) (hki_low 1 0 (by omega))
    (hki_low 2 0 (by omega)) (hki_diag 1) (hki_low 2 1 (by omega)) (hki_diag 2),
    hinv_eq.1, hinv_eq.2, ipC_smul_left, hchi_eq]
  congr 1
  change starRingEnd ℂ ((if PadicInt.toZMod (k.val 0 1) = 0 then (1 : ℂ) else -1) *
    (if PadicInt.toZMod (k.val 1 2) = 0 then (1 : ℂ) else -1)) = _
  split_ifs <;> simp

private lemma whitTerm_indep (f : CInd) {u1 u2 : GL (Fin 3) ℚ_[2]}
    (h1 : u1 ∈ OMA.S_mo_133615.upperUnipotentSet ℚ_[2] 3)
    (h2 : u2 ∈ OMA.S_mo_133615.upperUnipotentSet ℚ_[2] 3)
    (hq : Quotient.mk zkSetoid u1 = Quotient.mk zkSetoid u2) :
    (chiU u1)⁻¹ * ipC vecW (f.toFun u1) = (chiU u2)⁻¹ * ipC vecW (f.toFun u2) := by
  have hzk : u1 * u2⁻¹ ∈ ZK := Quotient.exact hq
  have hu12 : u1 * u2⁻¹ ∈ OMA.S_mo_133615.upperUnipotentSet ℚ_[2] 3 :=
    upperUnipotent_mul h1 (upperUnipotent_inv h2)
  have hdet1 : ‖(u1 * u2⁻¹).val.det‖ = 1 := by rw [upperUnipotent_det hu12, norm_one]
  obtain ⟨k, hk⟩ := mem_K_of_zk_det_one hzk hdet1
  have hu1_eq : u1 = embedK k * u2 := by rw [hk]; group
  have hk_u : embedK k ∈ OMA.S_mo_133615.upperUnipotentSet ℚ_[2] 3 := by rwa [hk]
  have hfeq : f.toFun u1 = (sigma (redK1 k)).val.mulVec (f.toFun u2) := by
    conv_lhs => rw [hu1_eq]
    have := f.equiv ⟨embedK k, ⟨1, k, by simp⟩⟩ u2
    rwa [sigmaZK_embedK] at this
  have hchi : chiU u1 = chiU (embedK k) * chiU u2 := by rw [hu1_eq, chiU_mul hk_u h2]
  rw [hfeq, ipC_vecW_sigma_upper hk_u, hchi, mul_inv]
  have hne : chiU (embedK k) ≠ 0 := chiU_ne_zero _
  field_simp

open Classical in
private noncomputable def whitTerm (f : CInd) (c : ZKCoset) : ℂ :=
  if hc : ∃ u ∈ OMA.S_mo_133615.upperUnipotentSet ℚ_[2] 3, Quotient.mk zkSetoid u = c then
    (chiU hc.choose)⁻¹ * ipC vecW (f.toFun hc.choose)
  else 0

private lemma whitTerm_eq (f : CInd) {u : GL (Fin 3) ℚ_[2]}
    (hu : u ∈ OMA.S_mo_133615.upperUnipotentSet ℚ_[2] 3) :
    whitTerm f (Quotient.mk zkSetoid u) = (chiU u)⁻¹ * ipC vecW (f.toFun u) := by
  have hex : ∃ u' ∈ OMA.S_mo_133615.upperUnipotentSet ℚ_[2] 3,
      Quotient.mk zkSetoid u' = Quotient.mk zkSetoid u := ⟨u, hu, rfl⟩
  unfold whitTerm; rw [dif_pos hex]
  exact whitTerm_indep f hex.choose_spec.1 hu hex.choose_spec.2

private lemma whitTerm_of_not_supp {f : CInd} {c : ZKCoset} (hc : c ∉ f.finSupp.toFinset) :
    whitTerm f c = 0 := by
  unfold whitTerm; split_ifs with hex
  · have h0 : f.toFun hex.choose = 0 := by
      by_contra hne
      apply hc; rw [Set.Finite.mem_toFinset]
      exact ⟨hex.choose, hex.choose_spec.2, hne⟩
    rw [h0, ipC_zero_right, mul_zero]
  · rfl

private lemma whitFun_eq_sum {f : CInd} {S : Finset ZKCoset} (hS : f.finSupp.toFinset ⊆ S) :
    ∑ c ∈ f.finSupp.toFinset, whitTerm f c = ∑ c ∈ S, whitTerm f c :=
  Finset.sum_subset hS fun _ _ hc => whitTerm_of_not_supp hc

private lemma piRep_isGeneric : OMA.S_mo_133615.IsGeneric ℤ_[2] piRep := by
  classical
  refine ⟨psi0, ⟨psi0_zero, psi0_add, ⟨1, by rw [psi0_one]; norm_num⟩,
    ⟨1, psi0_trivial_on_maxIdeal⟩⟩, ?_⟩
  let Λ : CInd →ₗ[ℂ] ℂ := {
    toFun := fun f => ∑ c ∈ f.finSupp.toFinset, whitTerm f c
    map_add' := fun f1 f2 => by
      let S := (f1 + f2).finSupp.toFinset ∪ f1.finSupp.toFinset ∪ f2.finSupp.toFinset
      rw [whitFun_eq_sum (S := S) (by intro c hc; simp [S, hc]),
          whitFun_eq_sum (S := S) (by intro c hc; simp [S, hc]),
          whitFun_eq_sum (S := S) (by intro c hc; simp [S, hc]),
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold whitTerm; split_ifs with hex
      · rw [cind_add_apply, ipC_add_right, mul_add]
      · simp
    map_smul' := fun a f => by
      let S := (a • f).finSupp.toFinset ∪ f.finSupp.toFinset
      change ∑ c ∈ (a • f).finSupp.toFinset, whitTerm (a • f) c =
        a * ∑ c ∈ f.finSupp.toFinset, whitTerm f c
      rw [whitFun_eq_sum (S := S) (by intro c hc; simp [S, hc]),
          whitFun_eq_sum (S := S) (by intro c hc; simp [S, hc]),
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold whitTerm; split_ifs with hex
      · rw [cind_smul_apply, ipC_smul_right]; ring
      · simp
  }
  refine ⟨Λ, ?_, ?_⟩
  · intro h0
    have heval := congrArg (fun L : CInd →ₗ[ℂ] ℂ => L (indVec 1 vecW)) h0
    have hsub : (indVec 1 vecW).finSupp.toFinset ⊆ {Quotient.mk zkSetoid 1} := by
      intro c hc; rw [Set.Finite.mem_toFinset] at hc
      rcases hc with ⟨x, rfl, hne⟩
      rw [Finset.mem_singleton]
      by_contra hq
      exact hne (indVec_of_not_mem _ _ _ (fun hx => hq (Quotient.sound hx)))
    have hval : Λ (indVec 1 vecW) = ipC vecW vecW := by
      change ∑ c ∈ (indVec 1 vecW).finSupp.toFinset, whitTerm _ c = _
      rw [whitFun_eq_sum hsub, Finset.sum_singleton]
      have h1U : (1 : GL (Fin 3) ℚ_[2]) ∈ OMA.S_mo_133615.upperUnipotentSet ℚ_[2] 3 :=
        ⟨fun i => Matrix.one_apply_eq i, fun i j hij => Matrix.one_apply_ne (ne_of_gt hij)⟩
      rw [whitTerm_eq _ h1U, indVec_self]
      have hc1 : chiU 1 = 1 := by unfold chiU; simp [psi0_zero]
      rw [hc1, inv_one, one_mul]
    rw [hval, LinearMap.zero_apply] at heval
    exact vecW_ne_zero (ipC_self_eq_zero heval)
  · intro u hu f
    have hprod : (∏ i : Fin (3 - 1), psi0 (u.val ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le 3 1)⟩
        ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)) = chiU u := by
      rw [Fin.prod_univ_two]; rfl
    rw [hprod]
    change ∑ c ∈ (piRep u f).finSupp.toFinset, whitTerm (piRep u f) c =
      chiU u * ∑ c ∈ f.finSupp.toFinset, whitTerm f c
    rw [Finset.mul_sum]
    refine Finset.sum_equiv (rightMulCoset u) ?_ ?_
    · intro c; simp only [Set.Finite.mem_toFinset]
      induction c using Quotient.ind with
      | _ x =>
        change Quotient.mk zkSetoid x ∈ cosetSupport (piRep u f).toFun ↔
          Quotient.mk zkSetoid (x * u) ∈ cosetSupport f.toFun
        rw [mem_cosetSupport_mk (piRep u f).equiv, mem_cosetSupport_mk f.equiv]; rfl
    · intro c _
      by_cases hex : ∃ u' ∈ OMA.S_mo_133615.upperUnipotentSet ℚ_[2] 3, Quotient.mk zkSetoid u' = c
      · rcases hex with ⟨u', hu', rfl⟩
        have hru : rightMulCoset u (Quotient.mk zkSetoid u') = Quotient.mk zkSetoid (u' * u) := rfl
        rw [hru, whitTerm_eq (piRep u f) hu', whitTerm_eq f (upperUnipotent_mul hu' hu),
          piRep_apply, chiU_mul hu' hu, mul_inv]
        have hne : chiU u ≠ 0 := chiU_ne_zero u
        field_simp
      · have hex2 : ¬∃ v' ∈ OMA.S_mo_133615.upperUnipotentSet ℚ_[2] 3,
            Quotient.mk zkSetoid v' = rightMulCoset u c := by
          rintro ⟨v', hv', hvq⟩
          apply hex
          refine ⟨v' * u⁻¹, upperUnipotent_mul hv' (upperUnipotent_inv hu), ?_⟩
          have : rightMulCoset u (Quotient.mk zkSetoid (v' * u⁻¹)) = rightMulCoset u c := by
            rw [← hvq]; apply Quotient.sound
            change (v' * u⁻¹ * u) * v'⁻¹ ∈ ZK; simp [ZK.one_mem]
          exact (rightMulCoset u).injective this
        unfold whitTerm
        rw [dif_neg hex, dif_neg hex2, mul_zero]

/-! #### Vanishing of `V^{P_{3,1}}` and `V^{P_{3,0}}`, and `dim V^{P_{3,2}} ≥ 2` -/

private lemma conj_swapZ_transvZ (w : Equiv.Perm (Fin 3)) (a b : Fin 3) (hab : a ≠ b) (c : ℤ_[2]) :
    (swapZ w)⁻¹ * transvZ a b hab c * swapZ w =
      transvZ (w.symm a) (w.symm b) (fun h => hab (w.symm.injective h)) c := by
  apply Units.ext; ext r s
  change ((swapZ w)⁻¹.val * (transvZ a b hab c).val * (swapZ w).val) r s = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (w s)]
  · simp only [swapZ, Matrix.of_apply, ↓reduceIte, mul_one]
    rw [Matrix.mul_apply, Finset.sum_eq_single (w r)]
    · simp only [transvZ, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      change (if w r = w r then (1 : ℤ_[2]) else 0) * _ = _
      rw [if_pos rfl, one_mul]
      by_cases hrs : r = s
      · subst hrs
        have hne1 : ¬(a = w r ∧ b = w r) := fun ⟨h1, h2⟩ => hab (h1.trans h2.symm)
        have hne2 : ¬(w.symm a = r ∧ w.symm b = r) :=
          fun ⟨h1, h2⟩ => hab (w.symm.injective (h1.trans h2.symm))
        simp [hne1, hne2]
      · have hwrs : w r ≠ w s := fun h => hrs (w.injective h)
        have hiff : (a = w r ∧ b = w s) ↔ (w.symm a = r ∧ w.symm b = s) := by
          constructor
          · rintro ⟨rfl, rfl⟩; simp
          · rintro ⟨rfl, rfl⟩; simp
        simp [hrs, hwrs, hiff]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk; simp [swapZ, Ne.symm hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma exists_sort_perm (e : Fin 3 → ℤ) (w : Equiv.Perm (Fin 3)) :
    ∃ tau : Equiv.Perm (Fin 3), ∀ i j : Fin 3, i < j →
      e (tau i) < e (tau j) ∨ (e (tau i) = e (tau j) ∧ w.symm (tau i) < w.symm (tau j)) := by
  let ltRel (a b : Fin 3) : Prop :=
    e a < e b ∨ (e a = e b ∧ w.symm a < w.symm b)
  have htot : ∀ a b : Fin 3, a ≠ b → ltRel a b ∨ ltRel b a := by
    intro a b hab
    rcases lt_trichotomy (e a) (e b) with h | h | h
    · exact Or.inl (Or.inl h)
    · have hne : w.symm a ≠ w.symm b := fun he => hab (w.symm.injective he)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (Or.inr ⟨h, hlt⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hgt⟩)
    · exact Or.inr (Or.inl h)
  have htr : ∀ a b c : Fin 3, ltRel a b → ltRel b c → ltRel a c := by
    intro a b c h1 h2
    rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, lt_trans l1 l2⟩
  -- Pick minimum, middle, maximum among {0, 1, 2}
  let p (a b c : Fin 3) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : Equiv.Perm (Fin 3) :=
    Equiv.ofBijective ![a, b, c] (Finite.injective_iff_bijective.mp fun x y hxy => by
      fin_cases x <;> fin_cases y <;> simp [h1, h1.symm, h2, h2.symm, h3, h3.symm] at hxy ⊢)
  have hmk : ∀ a b c : Fin 3, ltRel a b → ltRel b c →
      ∃ tau : Equiv.Perm (Fin 3), ∀ i j : Fin 3, i < j → ltRel (tau i) (tau j) := by
    intro a b c hab hbc
    have hac := htr a b c hab hbc
    have hirr : ∀ x, ¬ltRel x x := fun x hx => by
      rcases hx with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
    have h1 : a ≠ b := fun h => hirr a (h ▸ hab)
    have h2 : a ≠ c := fun h => hirr a (h ▸ hac)
    have h3 : b ≠ c := fun h => hirr b (h ▸ hbc)
    refine ⟨p a b c h1 h2 h3, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact hab
    · exact hac
    · exact hbc
  rcases htot 0 1 (by intro h; cases h) with h01 | h10
  · rcases htot 1 2 (by intro h; cases h) with h12 | h21
    · exact hmk 0 1 2 h01 h12
    · rcases htot 0 2 (by intro h; cases h) with h02 | h20
      · exact hmk 0 2 1 h02 h21
      · exact hmk 2 0 1 h20 h01
  · rcases htot 0 2 (by intro h; cases h) with h02 | h20
    · exact hmk 1 0 2 h10 h02
    · rcases htot 1 2 (by intro h; cases h) with h12 | h21
      · exact hmk 1 2 0 h12 h20
      · exact hmk 2 1 0 h21 h10

private lemma fixed_P31_eq_bot :
    OMA.S_mo_133615.fixedSubspace piRep
      (OMA.S_mo_133615.borelCongruenceSet ℚ_[2] ℤ_[2] 3 1) = ⊥ := by
  ext f; simp only [Submodule.mem_bot]
  refine ⟨fun hf => ?_, fun h => h ▸ Submodule.zero_mem _⟩
  apply cind_ext; intro g
  obtain ⟨k, e, w, iw, _, _, hiw, rfl⟩ := iwahori_cartan_decomp g
  have hiw_mem : embedK iw ∈ OMA.S_mo_133615.borelCongruenceSet ℚ_[2] ℤ_[2] 3 1 :=
    (mem_borelCongruence_iff 1 _).mpr ⟨iw, rfl, fun i j hij =>
      (redKm_one_eq_zero_iff _).mpr (hiw i j hij)⟩
  have hstep1 : f.toFun (embedK k * diagPow e * embedK (swapZ w) * embedK iw) =
      (sigma (redK1 k)).val.mulVec (f.toFun (diagPow e * embedK (swapZ w))) := by
    have hact := congrArg (fun x : CInd => x.toFun (embedK k * diagPow e * embedK (swapZ w)))
      (hf _ hiw_mem)
    rw [piRep_apply] at hact
    rw [hact, mul_assoc (embedK k)]
    have heq := f.equiv ⟨embedK k, ⟨1, k, by simp⟩⟩ (diagPow e * embedK (swapZ w))
    rwa [sigmaZK_embedK] at heq
  rw [hstep1]
  set v0 := f.toFun (diagPow e * embedK (swapZ w))
  obtain ⟨tau, htau⟩ := exists_sort_perm e w
  have hfix_ab : ∀ a b : Fin 3, (hab : a ≠ b) →
      (e a < e b ∨ (e a = e b ∧ w.symm a < w.symm b)) →
      (sigma (redK1 (transvZ a b hab 1))).val.mulVec v0 = v0 := by
    intro a b hab hord
    have hge : 0 ≤ e b - e a := by rcases hord with h | ⟨h, _⟩ <;> omega
    have hc1 := diagPow_conj_transvZ e a b hab 1 hge
    set c' : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ (e b - e a) * ((1 : ℤ_[2]) : ℚ_[2]), _⟩
    let i_elem := (swapZ w)⁻¹ * transvZ a b hab c' * swapZ w
    have hi_eq := conj_swapZ_transvZ w a b hab c'
    have hi_mem : embedK i_elem ∈ OMA.S_mo_133615.borelCongruenceSet ℚ_[2] ℤ_[2] 3 1 := by
      refine (mem_borelCongruence_iff 1 _).mpr ⟨i_elem, rfl, fun r s hrs => ?_⟩
      change PadicInt.toZModPow 1 (i_elem.val r s) = 0
      rw [redKm_one_eq_zero_iff]
      dsimp only [i_elem]
      rw [hi_eq]
      change PadicInt.toZMod ((1 + Matrix.single (w.symm a) (w.symm b) c') r s) = 0
      rw [Matrix.add_apply, map_add, Matrix.one_apply_ne (ne_of_gt hrs), map_zero, zero_add,
        Matrix.single_apply]
      by_cases hmatch : w.symm a = r ∧ w.symm b = s
      · rcases hmatch with ⟨h1, h2⟩
        rw [if_pos ⟨h1, h2⟩, ← redKm_one_eq_zero_iff, padic2_norm_le_of_toZModPow_eq_zero]
        have hstrict : e a < e b := by
          rcases hord with h | ⟨_, hlt⟩
          · exact h
          · rw [h1, h2] at hlt; exact absurd (lt_trans hlt hrs) (lt_irrefl _)
        change ‖(2 : ℚ_[2]) ^ (e b - e a) * 1‖ ≤ (2 : ℝ) ^ (-(1 : ℤ))
        rw [mul_one, padic2_norm_two_zpow, zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
        omega
      · rw [if_neg hmatch, map_zero]
    have hact := congrArg (fun x : CInd => x.toFun (diagPow e * embedK (swapZ w))) (hf _ hi_mem)
    rw [piRep_apply] at hact
    have hmul : diagPow e * embedK (swapZ w) * embedK i_elem =
        embedK (transvZ a b hab 1) * (diagPow e * embedK (swapZ w)) := by
      dsimp only [i_elem]; rw [map_mul, map_mul, map_inv]
      have h' : diagPow e * embedK (transvZ a b hab c') =
          embedK (transvZ a b hab 1) * diagPow e := by
        have := congrArg (diagPow e * ·) hc1
        simpa [mul_assoc] using this.symm
      calc diagPow e * embedK (swapZ w) *
            ((embedK (swapZ w))⁻¹ * embedK (transvZ a b hab c') * embedK (swapZ w))
          = (diagPow e * embedK (transvZ a b hab c')) * embedK (swapZ w) := by group
        _ = embedK (transvZ a b hab 1) * (diagPow e * embedK (swapZ w)) := by rw [h', mul_assoc]
    rw [hmul] at hact
    have heq := f.equiv ⟨embedK (transvZ a b hab 1), ⟨1, transvZ a b hab 1, by simp⟩⟩
      (diagPow e * embedK (swapZ w))
    rw [sigmaZK_embedK] at heq
    exact heq.symm.trans hact
  set v1 := (sigma (redK1 (swapZ tau)⁻¹)).val.mulVec v0
  have hv1_fix : ∀ i j : Fin 3, (hij : i ≠ j) → i < j →
      (sigma (redK1 (transvZ i j hij 1))).val.mulVec v1 = v1 := by
    intro i j hij hlt
    have hconj := conj_swapZ_transvZ tau (tau i) (tau j) (fun h => hij (tau.injective h)) 1
    have hred : redK1 (transvZ i j hij 1) =
        redK1 ((swapZ tau)⁻¹ * transvZ (tau i) (tau j) (fun h => hij (tau.injective h)) 1 *
          swapZ tau) := by
      rw [hconj]; congr 1; apply Units.ext; ext r s
      simp [transvZ, Equiv.symm_apply_apply]
    have hgrp : sigma (redK1 (transvZ i j hij 1)) * sigma (redK1 (swapZ tau)⁻¹) =
        sigma (redK1 (swapZ tau)⁻¹) *
          sigma (redK1 (transvZ (tau i) (tau j) (fun h => hij (tau.injective h)) 1)) := by
      rw [hred, ← sigma_mul, ← sigma_mul, ← map_mul, ← map_mul, mul_assoc, mul_inv_cancel, mul_one]
    dsimp only [v1]
    rw [Matrix.mulVec_mulVec,
      show (sigma (redK1 (transvZ i j hij 1))).val * (sigma (redK1 (swapZ tau)⁻¹)).val =
        (sigma (redK1 (swapZ tau)⁻¹)).val *
          (sigma (redK1 (transvZ (tau i) (tau j) (fun h => hij (tau.injective h)) 1))).val from
        congrArg Units.val hgrp,
      ← Matrix.mulVec_mulVec, hfix_ab (tau i) (tau j) _ (htau i j hlt)]
  have hv1_0 : v1 = 0 := sigma_no_fix_N12
    (by rw [← redK1_transvZ_12]; exact hv1_fix 0 1 (by intro h; cases h) (by omega))
    (by rw [← redK1_transvZ_13]; exact hv1_fix 0 2 (by intro h; cases h) (by omega))
  have hv0_0 : v0 = 0 := by
    have h := congrArg (sigma (redK1 (swapZ tau))).val.mulVec hv1_0
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec] at h
    have h1 : (sigma (redK1 (swapZ tau))).val * (sigma (redK1 (swapZ tau)⁻¹)).val = 1 := by
      have hg : sigma (redK1 (swapZ tau)) * sigma (redK1 (swapZ tau)⁻¹) = 1 := by
        rw [← sigma_mul, ← map_mul, mul_inv_cancel, map_one, sigma_one]
      exact congrArg Units.val hg
    rw [h1, Matrix.one_mulVec] at h
    exact h
  rw [hv0_0, Matrix.mulVec_zero]; rfl

private lemma fixed_P30_eq_bot :
    OMA.S_mo_133615.fixedSubspace piRep
      (OMA.S_mo_133615.borelCongruenceSet ℚ_[2] ℤ_[2] 3 0) = ⊥ := by
  apply eq_bot_iff.mpr
  rw [← fixed_P31_eq_bot]
  intro f hf x hx
  rcases (mem_borelCongruence_iff 1 x).mp hx with ⟨A, rfl, _⟩
  exact hf _ ((mem_borelCongruence_iff 0 _).mpr
    ⟨A, rfl, fun i j _ => @Subsingleton.elim (ZMod 1) _ ((redKm 0 A).val i j) 0⟩)

private lemma diag_conj_P32 (e : Fin 3 → ℤ)
    (he_up : ∀ i j : Fin 3, i ≤ j → 0 ≤ e i - e j)
    (he_lo : ∀ i j : Fin 3, j < i → 0 ≤ 2 + e i - e j)
    {A : GL (Fin 3) ℤ_[2]}
    (hA : ∀ i j : Fin 3, j < i → (redKm 2 A).val i j = 0) :
    ∃ B : GL (Fin 3) ℤ_[2], embedK B = diagPow e * embedK A * (diagPow e)⁻¹ ∧
      ∀ i j : Fin 3, (B.val i j : ℚ_[2]) = (2 : ℚ_[2]) ^ (e i - e j) * (A.val i j : ℚ_[2]) := by
  have hAi : ∀ i j : Fin 3, j < i → (redKm 2 A⁻¹).val i j = 0 := by
    have hprod : (redKm 2 A).val * (redKm 2 A⁻¹).val = 1 :=
      congrArg Units.val (by rw [← map_mul, mul_inv_cancel, map_one] : redKm 2 A * redKm 2 A⁻¹ = 1)
    have hmul : ∀ r s, ((redKm 2 A).val * (redKm 2 A⁻¹).val) r s =
        (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ 2))) r s := fun r s =>
      congrFun (congrFun hprod r) s
    have hdu : ∀ i : Fin 3, IsUnit ((redKm 2 A).val i i) := by
      have hdetU : IsUnit (redKm 2 A).val.det :=
        ⟨⟨(redKm 2 A).val.det, (redKm 2 A⁻¹).val.det,
          by rw [← Matrix.det_mul, hprod, Matrix.det_one],
          by rw [← Matrix.det_mul]
             have h2 : (redKm 2 A⁻¹).val * (redKm 2 A).val = 1 :=
               congrArg Units.val
                 (by rw [← map_mul, inv_mul_cancel, map_one] : redKm 2 A⁻¹ * redKm 2 A = 1)
             rw [h2, Matrix.det_one]⟩, rfl⟩
      rw [Matrix.det_fin_three, hA 1 0 (by omega), hA 2 0 (by omega), hA 2 1 (by omega)] at hdetU
      have hu : IsUnit ((redKm 2 A).val 0 0 * (redKm 2 A).val 1 1 * (redKm 2 A).val 2 2) := by
        convert hdetU using 1; ring
      intro i; fin_cases i
      · exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu)
      · exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
      · exact isUnit_of_mul_isUnit_right hu
    have h20 : (redKm 2 A⁻¹).val 2 0 = 0 := by
      have := hmul 2 0
      rw [Matrix.mul_apply, Fin.sum_univ_three, hA 2 0 (by omega), hA 2 1 (by omega)] at this
      have : (redKm 2 A).val 2 2 * (redKm 2 A⁻¹).val 2 0 = 0 := by simpa using this
      exact (hdu 2).mul_right_eq_zero.mp this
    have h21 : (redKm 2 A⁻¹).val 2 1 = 0 := by
      have := hmul 2 1
      rw [Matrix.mul_apply, Fin.sum_univ_three, hA 2 0 (by omega), hA 2 1 (by omega)] at this
      have : (redKm 2 A).val 2 2 * (redKm 2 A⁻¹).val 2 1 = 0 := by simpa using this
      exact (hdu 2).mul_right_eq_zero.mp this
    have h10 : (redKm 2 A⁻¹).val 1 0 = 0 := by
      have := hmul 1 0
      rw [Matrix.mul_apply, Fin.sum_univ_three, hA 1 0 (by omega), h20] at this
      have : (redKm 2 A).val 1 1 * (redKm 2 A⁻¹).val 1 0 = 0 := by simpa using this
      exact (hdu 1).mul_right_eq_zero.mp this
    intro i j hij
    match i, j with
    | 1, 0 => exact h10
    | 2, 0 => exact h20
    | 2, 1 => exact h21
    | 0, 0 | 0, 1 | 0, 2 | 1, 1 | 1, 2 | 2, 2 => exact absurd hij (by omega)
  have hentry : ∀ X : GL (Fin 3) ℤ_[2], ∀ i j : Fin 3,
      (diagPow e * embedK X * (diagPow e)⁻¹).val i j =
        (2 : ℚ_[2]) ^ (e i - e j) * (X.val i j : ℚ_[2]) := by
    intro X i j
    let M : Matrix (Fin 3) (Fin 3) ℚ_[2] := X.val.map (algebraMap ℤ_[2] ℚ_[2])
    change (Matrix.diagonal (fun a => (2 : ℚ_[2]) ^ e a) * M *
      Matrix.diagonal (fun a => (2 : ℚ_[2]) ^ (-e a))) i j = _
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change (2 : ℚ_[2]) ^ e i * (X.val i j : ℚ_[2]) * (2 : ℚ_[2]) ^ (-e j) = _
    rw [mul_right_comm, ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0), sub_eq_add_neg]
  have hnorm : ∀ X : GL (Fin 3) ℤ_[2], (∀ i j : Fin 3, j < i → (redKm 2 X).val i j = 0) →
      ∀ i j : Fin 3, ‖(diagPow e * embedK X * (diagPow e)⁻¹).val i j‖ ≤ 1 := by
    intro X hX i j
    rw [hentry X i j, norm_mul, padic2_norm_two_zpow]
    by_cases hlt : j < i
    · have hx : ‖(X.val i j : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(2 : ℤ)) :=
        (padic2_norm_le_of_toZModPow_eq_zero _ 2).mp (hX i j hlt)
      have hlo := he_lo i j hlt
      calc (2 : ℝ) ^ (-(e i - e j)) * ‖(X.val i j : ℚ_[2])‖
          ≤ (2 : ℝ) ^ (-(e i - e j)) * (2 : ℝ) ^ (-(2 : ℤ)) := by gcongr
        _ = (2 : ℝ) ^ (-(2 + e i - e j)) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
        _ ≤ (2 : ℝ) ^ (0 : ℤ) := by
            rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]; omega
        _ = 1 := by simp
    · have hup := he_up i j (le_of_not_gt hlt)
      have hz1 : (2 : ℝ) ^ (-(e i - e j)) ≤ (2 : ℝ) ^ (0 : ℤ) := by
        rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]; omega
      calc (2 : ℝ) ^ (-(e i - e j)) * ‖(X.val i j : ℚ_[2])‖
          ≤ (2 : ℝ) ^ (0 : ℤ) * 1 :=
            mul_le_mul hz1 (PadicInt.norm_le_one _) (norm_nonneg _) (by positivity)
        _ = 1 := by simp
  let Bm : Matrix (Fin 3) (Fin 3) ℤ_[2] :=
    Matrix.of fun i j => ⟨(diagPow e * embedK A * (diagPow e)⁻¹).val i j, hnorm A hA i j⟩
  let Bi : Matrix (Fin 3) (Fin 3) ℤ_[2] :=
    Matrix.of fun i j => ⟨(diagPow e * embedK A⁻¹ * (diagPow e)⁻¹).val i j, hnorm A⁻¹ hAi i j⟩
  refine ⟨⟨Bm, Bi,
    by ext i j; apply Subtype.ext
       change algebraMap ℤ_[2] ℚ_[2] ((Bm * Bi) i j) =
         algebraMap ℤ_[2] ℚ_[2] ((1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) i j)
       rw [Matrix.mul_apply, map_sum]
       have hp : (diagPow e * embedK A * (diagPow e)⁻¹) *
           (diagPow e * embedK A⁻¹ * (diagPow e)⁻¹) = 1 := by rw [map_inv]; group
       have h2 := congrArg (fun Y : GL (Fin 3) ℚ_[2] => Y.val i j) hp
       change ∑ k : Fin 3, (diagPow e * embedK A * (diagPow e)⁻¹).val i k *
           (diagPow e * embedK A⁻¹ * (diagPow e)⁻¹).val k j =
         (1 : Matrix (Fin 3) (Fin 3) ℚ_[2]) i j at h2
       rw [show (∑ k : Fin 3, algebraMap ℤ_[2] ℚ_[2] (Bm i k * Bi k j)) =
           ∑ k : Fin 3, (diagPow e * embedK A * (diagPow e)⁻¹).val i k *
             (diagPow e * embedK A⁻¹ * (diagPow e)⁻¹).val k j from
         Finset.sum_congr rfl fun k _ => by rw [map_mul]; rfl, h2]
       rw [Matrix.one_apply, Matrix.one_apply]; by_cases hij : i = j <;> simp [hij],
    by ext i j; apply Subtype.ext
       change algebraMap ℤ_[2] ℚ_[2] ((Bi * Bm) i j) =
         algebraMap ℤ_[2] ℚ_[2] ((1 : Matrix (Fin 3) (Fin 3) ℤ_[2]) i j)
       rw [Matrix.mul_apply, map_sum]
       have hp : (diagPow e * embedK A⁻¹ * (diagPow e)⁻¹) *
           (diagPow e * embedK A * (diagPow e)⁻¹) = 1 := by rw [map_inv]; group
       have h2 := congrArg (fun Y : GL (Fin 3) ℚ_[2] => Y.val i j) hp
       change ∑ k : Fin 3, (diagPow e * embedK A⁻¹ * (diagPow e)⁻¹).val i k *
           (diagPow e * embedK A * (diagPow e)⁻¹).val k j =
         (1 : Matrix (Fin 3) (Fin 3) ℚ_[2]) i j at h2
       rw [show (∑ k : Fin 3, algebraMap ℤ_[2] ℚ_[2] (Bi i k * Bm k j)) =
           ∑ k : Fin 3, (diagPow e * embedK A⁻¹ * (diagPow e)⁻¹).val i k *
             (diagPow e * embedK A * (diagPow e)⁻¹).val k j from
         Finset.sum_congr rfl fun k _ => by rw [map_mul]; rfl, h2]
       rw [Matrix.one_apply, Matrix.one_apply]; by_cases hij : i = j <;> simp [hij]⟩,
    by apply Units.ext; ext i j; rfl,
    fun i j => hentry A i j⟩

private lemma fixed_P32_two_indep :
    ∃ (f1 f2 : OMA.S_mo_133615.fixedSubspace piRep
      (OMA.S_mo_133615.borelCongruenceSet ℚ_[2] ℤ_[2] 3 2)),
      LinearIndependent ℂ ![f1, f2] := by
  let g1 : GL (Fin 3) ℚ_[2] := diagPow ![1, 1, 0]
  let g2 : GL (Fin 3) ℚ_[2] := diagPow ![1, 0, 0]
  have hred_zero_of_val : ∀ (a : ℤ_[2]) (m : ℤ), 1 ≤ m →
      ‖(a : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-m) → PadicInt.toZMod a = 0 := by
    intro a m hm hle
    rw [← redKm_one_eq_zero_iff, padic2_norm_le_of_toZModPow_eq_zero]
    exact le_trans hle (by rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]; omega)
  have hf1_fix : ∀ x ∈ OMA.S_mo_133615.borelCongruenceSet ℚ_[2] ℤ_[2] 3 2,
      piRep x (indVec g1 vecV1) = indVec g1 vecV1 := by
    intro x hx
    rcases (mem_borelCongruence_iff 2 x).mp hx with ⟨A, rfl, hA⟩
    obtain ⟨B, hB, hBe⟩ := diag_conj_P32 ![1, 1, 0]
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢) hA
    have hB_off : ∀ i j : Fin 3, i ≠ j → ¬(i = 0 ∧ j = 1) → (redK1 B).val i j = 0 := by
      intro i j hij hnot
      change PadicInt.toZMod (B.val i j) = 0
      by_cases hlt : j < i
      · have hxA : ‖(A.val i j : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(2 : ℤ)) :=
          (padic2_norm_le_of_toZModPow_eq_zero _ 2).mp (hA i j hlt)
        refine hred_zero_of_val (B.val i j) 1 le_rfl ?_
        rw [hBe i j, norm_mul, padic2_norm_two_zpow]
        have hgap : (1 : ℤ) ≤ 2 + (![(1 : ℤ), 1, 0] i - ![1, 1, 0] j) := by
          fin_cases i <;> fin_cases j <;> simp at hlt ⊢
        calc (2 : ℝ) ^ (-(![(1 : ℤ), 1, 0] i - ![1, 1, 0] j)) * ‖(A.val i j : ℚ_[2])‖
            ≤ (2 : ℝ) ^ (-(![(1 : ℤ), 1, 0] i - ![1, 1, 0] j)) * (2 : ℝ) ^ (-(2 : ℤ)) := by gcongr
          _ = (2 : ℝ) ^ (-(2 + (![(1 : ℤ), 1, 0] i - ![1, 1, 0] j))) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (-(1 : ℤ)) := by
              rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]; omega
      · refine hred_zero_of_val (B.val i j) 1 le_rfl ?_
        rw [hBe i j, norm_mul, padic2_norm_two_zpow]
        have hgap : (1 : ℤ) ≤ ![(1 : ℤ), 1, 0] i - ![1, 1, 0] j := by
          fin_cases i <;> fin_cases j <;> simp at hij hlt hnot ⊢
        have hz1 : (2 : ℝ) ^ (-(![(1 : ℤ), 1, 0] i - ![1, 1, 0] j)) ≤ (2 : ℝ) ^ (-(1 : ℤ)) := by
          rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]; omega
        calc (2 : ℝ) ^ (-(![(1 : ℤ), 1, 0] i - ![1, 1, 0] j)) * ‖(A.val i j : ℚ_[2])‖
            ≤ (2 : ℝ) ^ (-(1 : ℤ)) * 1 :=
              mul_le_mul hz1 (PadicInt.norm_le_one _) (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (-(1 : ℤ)) := mul_one _
    have hB_diag : ∀ i : Fin 3, (redK1 B).val i i = 1 := by
      have hd : (redK1 B).val.det ≠ 0 := by
        intro hz
        have h1 : (redK1 B).val.det * ((redK1 B)⁻¹).val.det = 1 := by
          rw [← Matrix.det_mul]; exact (congrArg Matrix.det (redK1 B).mul_inv).trans Matrix.det_one
        rw [hz, zero_mul] at h1; exact zero_ne_one h1
      rw [Matrix.det_fin_three, hB_off 1 0 (by intro h; cases h) (by simp),
        hB_off 2 0 (by intro h; cases h) (by simp),
        hB_off 2 1 (by intro h; cases h) (by simp)] at hd
      intro i; rcases zmod2_cases ((redK1 B).val i i) with hz | ho
      · exfalso; apply hd
        match i with
        | 0 => rw [hz]; ring
        | 1 => rw [hz]; ring
        | 2 => rw [hz]; ring
      · exact ho
    have hBv1 : (sigma (redK1 B)).val.mulVec vecV1 = vecV1 := by
      rcases zmod2_cases ((redK1 B).val 0 1) with h01 | h01
      · have h1 : redK1 B = 1 := by
          apply Units.ext; ext i j; fin_cases i <;> fin_cases j
          · exact hB_diag 0
          · exact h01
          · exact hB_off 0 2 (by intro h; cases h) (by simp)
          · exact hB_off 1 0 (by intro h; cases h) (by simp)
          · exact hB_diag 1
          · exact hB_off 1 2 (by intro h; cases h) (by simp)
          · exact hB_off 2 0 (by intro h; cases h) (by simp)
          · exact hB_off 2 1 (by intro h; cases h) (by simp)
          · exact hB_diag 2
        rw [h1, sigma_one]; simp
      · have h12 : redK1 B = fE12 := by
          apply Units.ext; ext i j; fin_cases i <;> fin_cases j
          · exact hB_diag 0
          · exact h01
          · exact hB_off 0 2 (by intro h; cases h) (by simp)
          · exact hB_off 1 0 (by intro h; cases h) (by simp)
          · exact hB_diag 1
          · exact hB_off 1 2 (by intro h; cases h) (by simp)
          · exact hB_off 2 0 (by intro h; cases h) (by simp)
          · exact hB_off 2 1 (by intro h; cases h) (by simp)
          · exact hB_diag 2
        rw [h12]; exact sigma_fE12_vecV1
    apply cind_ext; intro y; rw [piRep_apply]
    have hrel : y * embedK A * g1⁻¹ = (y * g1⁻¹) * embedK B := by
      dsimp only [g1]; rw [hB]; group
    have hBzk : embedK B ∈ ZK := ⟨1, B, by simp⟩
    have hiff : y * embedK A * g1⁻¹ ∈ ZK ↔ y * g1⁻¹ ∈ ZK := by
      rw [hrel]
      exact ⟨fun h => by have := ZK.mul_mem h (ZK.inv_mem hBzk); rwa [mul_inv_cancel_right] at this,
        fun h => ZK.mul_mem h hBzk⟩
    by_cases hy : y * g1⁻¹ ∈ ZK
    · have hya := hiff.mpr hy
      simp only [indVec, hy, hya, ↓reduceDIte]
      have heq : (⟨y * embedK A * g1⁻¹, hya⟩ : ZK) = ⟨y * g1⁻¹, hy⟩ * ⟨embedK B, hBzk⟩ :=
        Subtype.ext hrel
      rw [heq, map_mul, sigmaZK_embedK]
      rw [show (sigmaZK ⟨y * g1⁻¹, hy⟩ * sigma (redK1 B)).val =
        (sigmaZK ⟨y * g1⁻¹, hy⟩).val * (sigma (redK1 B)).val from rfl,
        ← Matrix.mulVec_mulVec, hBv1]
    · have hya : y * embedK A * g1⁻¹ ∉ ZK := fun h => hy (hiff.mp h)
      simp only [indVec, hy, hya, ↓reduceDIte]
  have hf2_fix : ∀ x ∈ OMA.S_mo_133615.borelCongruenceSet ℚ_[2] ℤ_[2] 3 2,
      piRep x (indVec g2 vecV2) = indVec g2 vecV2 := by
    intro x hx
    rcases (mem_borelCongruence_iff 2 x).mp hx with ⟨A, rfl, hA⟩
    obtain ⟨B, hB, hBe⟩ := diag_conj_P32 ![1, 0, 0]
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢) hA
    have hB_off : ∀ i j : Fin 3, i ≠ j → ¬(i = 1 ∧ j = 2) → (redK1 B).val i j = 0 := by
      intro i j hij hnot
      change PadicInt.toZMod (B.val i j) = 0
      by_cases hlt : j < i
      · have hxA : ‖(A.val i j : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(2 : ℤ)) :=
          (padic2_norm_le_of_toZModPow_eq_zero _ 2).mp (hA i j hlt)
        refine hred_zero_of_val (B.val i j) 1 le_rfl ?_
        rw [hBe i j, norm_mul, padic2_norm_two_zpow]
        have hgap : (1 : ℤ) ≤ 2 + (![(1 : ℤ), 0, 0] i - ![1, 0, 0] j) := by
          fin_cases i <;> fin_cases j <;> simp at hlt ⊢
        calc (2 : ℝ) ^ (-(![(1 : ℤ), 0, 0] i - ![1, 0, 0] j)) * ‖(A.val i j : ℚ_[2])‖
            ≤ (2 : ℝ) ^ (-(![(1 : ℤ), 0, 0] i - ![1, 0, 0] j)) * (2 : ℝ) ^ (-(2 : ℤ)) := by gcongr
          _ = (2 : ℝ) ^ (-(2 + (![(1 : ℤ), 0, 0] i - ![1, 0, 0] j))) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (-(1 : ℤ)) := by
              rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]; omega
      · refine hred_zero_of_val (B.val i j) 1 le_rfl ?_
        rw [hBe i j, norm_mul, padic2_norm_two_zpow]
        have hgap : (1 : ℤ) ≤ ![(1 : ℤ), 0, 0] i - ![1, 0, 0] j := by
          fin_cases i <;> fin_cases j <;> simp at hij hlt hnot ⊢
        have hz1 : (2 : ℝ) ^ (-(![(1 : ℤ), 0, 0] i - ![1, 0, 0] j)) ≤ (2 : ℝ) ^ (-(1 : ℤ)) := by
          rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]; omega
        calc (2 : ℝ) ^ (-(![(1 : ℤ), 0, 0] i - ![1, 0, 0] j)) * ‖(A.val i j : ℚ_[2])‖
            ≤ (2 : ℝ) ^ (-(1 : ℤ)) * 1 :=
              mul_le_mul hz1 (PadicInt.norm_le_one _) (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (-(1 : ℤ)) := mul_one _
    have hB_diag : ∀ i : Fin 3, (redK1 B).val i i = 1 := by
      have hd : (redK1 B).val.det ≠ 0 := by
        intro hz
        have h1 : (redK1 B).val.det * ((redK1 B)⁻¹).val.det = 1 := by
          rw [← Matrix.det_mul]; exact (congrArg Matrix.det (redK1 B).mul_inv).trans Matrix.det_one
        rw [hz, zero_mul] at h1; exact zero_ne_one h1
      rw [Matrix.det_fin_three, hB_off 1 0 (by intro h; cases h) (by simp),
        hB_off 2 0 (by intro h; cases h) (by simp),
        hB_off 2 1 (by intro h; cases h) (by simp)] at hd
      intro i; rcases zmod2_cases ((redK1 B).val i i) with hz | ho
      · exfalso; apply hd
        match i with
        | 0 => rw [hz]; ring
        | 1 => rw [hz]; ring
        | 2 => rw [hz]; ring
      · exact ho
    have hBv2 : (sigma (redK1 B)).val.mulVec vecV2 = vecV2 := by
      rcases zmod2_cases ((redK1 B).val 1 2) with h12 | h12
      · have h1 : redK1 B = 1 := by
          apply Units.ext; ext i j; fin_cases i <;> fin_cases j
          · exact hB_diag 0
          · exact hB_off 0 1 (by intro h; cases h) (by simp)
          · exact hB_off 0 2 (by intro h; cases h) (by simp)
          · exact hB_off 1 0 (by intro h; cases h) (by simp)
          · exact hB_diag 1
          · exact h12
          · exact hB_off 2 0 (by intro h; cases h) (by simp)
          · exact hB_off 2 1 (by intro h; cases h) (by simp)
          · exact hB_diag 2
        rw [h1, sigma_one]; simp
      · have h23 : redK1 B = fE23 := by
          apply Units.ext; ext i j; fin_cases i <;> fin_cases j
          · exact hB_diag 0
          · exact hB_off 0 1 (by intro h; cases h) (by simp)
          · exact hB_off 0 2 (by intro h; cases h) (by simp)
          · exact hB_off 1 0 (by intro h; cases h) (by simp)
          · exact hB_diag 1
          · exact h12
          · exact hB_off 2 0 (by intro h; cases h) (by simp)
          · exact hB_off 2 1 (by intro h; cases h) (by simp)
          · exact hB_diag 2
        rw [h23]; exact sigma_fE23_vecV2
    apply cind_ext; intro y; rw [piRep_apply]
    have hrel : y * embedK A * g2⁻¹ = (y * g2⁻¹) * embedK B := by
      dsimp only [g2]; rw [hB]; group
    have hBzk : embedK B ∈ ZK := ⟨1, B, by simp⟩
    have hiff : y * embedK A * g2⁻¹ ∈ ZK ↔ y * g2⁻¹ ∈ ZK := by
      rw [hrel]
      exact ⟨fun h => by have := ZK.mul_mem h (ZK.inv_mem hBzk); rwa [mul_inv_cancel_right] at this,
        fun h => ZK.mul_mem h hBzk⟩
    by_cases hy : y * g2⁻¹ ∈ ZK
    · have hya := hiff.mpr hy
      simp only [indVec, hy, hya, ↓reduceDIte]
      have heq : (⟨y * embedK A * g2⁻¹, hya⟩ : ZK) = ⟨y * g2⁻¹, hy⟩ * ⟨embedK B, hBzk⟩ :=
        Subtype.ext hrel
      rw [heq, map_mul, sigmaZK_embedK]
      rw [show (sigmaZK ⟨y * g2⁻¹, hy⟩ * sigma (redK1 B)).val =
        (sigmaZK ⟨y * g2⁻¹, hy⟩).val * (sigma (redK1 B)).val from rfl,
        ← Matrix.mulVec_mulVec, hBv2]
    · have hya : y * embedK A * g2⁻¹ ∉ ZK := fun h => hy (hiff.mp h)
      simp only [indVec, hy, hya, ↓reduceDIte]
  have hdisj : g1 * g2⁻¹ ∉ ZK := by
    rintro ⟨z, k, hzk⟩
    have hdet : ‖(g1 * g2⁻¹).val.det‖ = ‖(scalarQ z * embedK k).val.det‖ :=
      congrArg (fun X : GL (Fin 3) ℚ_[2] => ‖X.val.det‖) hzk
    have hL : ‖(g1 * g2⁻¹).val.det‖ = (2 : ℝ) ^ (-(1 : ℤ)) := by
      change ‖(g1.val * (g2⁻¹).val).det‖ = _
      rw [Matrix.det_mul]
      have hd1 : g1.val.det = 4 := by
        change (Matrix.diagonal (fun i : Fin 3 => (2 : ℚ_[2]) ^ ![(1 : ℤ), 1, 0] i)).det = 4
        rw [Matrix.det_diagonal, Fin.prod_univ_three]
        change (2 : ℚ_[2]) ^ (1 : ℤ) * (2 : ℚ_[2]) ^ (1 : ℤ) * (2 : ℚ_[2]) ^ (0 : ℤ) = 4
        norm_num
      have hd2 : (g2⁻¹).val.det = (2 : ℚ_[2])⁻¹ := by
        change (Matrix.diagonal (fun i : Fin 3 => (2 : ℚ_[2]) ^ (- ![(1 : ℤ), 0, 0] i))).det = _
        rw [Matrix.det_diagonal, Fin.prod_univ_three]
        change (2 : ℚ_[2]) ^ (-(1 : ℤ)) * (2 : ℚ_[2]) ^ (-(0 : ℤ)) * (2 : ℚ_[2]) ^ (-(0 : ℤ)) = _
        norm_num
      rw [hd1, hd2, show (4 : ℚ_[2]) * (2 : ℚ_[2])⁻¹ = (2 : ℚ_[2]) ^ (1 : ℤ) by norm_num]
      exact padic2_norm_two_zpow 1
    have hR : ‖(scalarQ z * embedK k).val.det‖ = (2 : ℝ) ^ (-3 * Padic.valuation z.val) := by
      change ‖((scalarQ z).val * (embedK k).val).det‖ = _
      rw [Matrix.det_mul, norm_mul, embedK_det_norm_one, mul_one, scalarQ_det, norm_pow,
        padic2_norm_eq_of_ne_zero z.ne_zero, ← zpow_natCast, ← zpow_mul]
      congr 1; push_cast; ring
    rw [hL, hR] at hdet
    have heq := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hdet
    omega
  have hdisj2 : g2 * g1⁻¹ ∉ ZK := fun h => hdisj (by
    have := ZK.inv_mem h; rwa [mul_inv_rev, inv_inv] at this)
  refine ⟨⟨indVec g1 vecV1, hf1_fix⟩, ⟨indVec g2 vecV2, hf2_fix⟩, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hval : c 0 • indVec g1 vecV1 + c 1 • indVec g2 vecV2 = 0 := by
    have := congrArg Subtype.val hc
    simpa [Fin.sum_univ_two] using this
  have h0 : c 0 = 0 := by
    have e := congrArg (fun f : CInd => f.toFun g1) hval
    rw [cind_add_apply, cind_smul_apply, cind_smul_apply, indVec_self,
      indVec_of_not_mem _ _ _ hdisj, smul_zero, add_zero, cind_zero_apply] at e
    exact (smul_eq_zero.mp e).resolve_right vecV1_ne_zero
  have h1 : c 1 = 0 := by
    have e := congrArg (fun f : CInd => f.toFun g2) hval
    rw [cind_add_apply, cind_smul_apply, cind_smul_apply, indVec_self,
      indVec_of_not_mem _ _ _ hdisj2, smul_zero, zero_add, cind_zero_apply] at e
    exact (smul_eq_zero.mp e).resolve_right vecV2_ne_zero
  intro i; fin_cases i
  · exact h0
  · exact h1

private lemma piRep_not_unique : ¬ OMA.S_mo_133615.HasUniqueMinimalBorelFixed ℤ_[2] piRep := by
  intro hu
  obtain ⟨f1, f2, hind⟩ := fixed_P32_two_indep
  have hne : OMA.S_mo_133615.fixedSubspace piRep
      (OMA.S_mo_133615.borelCongruenceSet ℚ_[2] ℤ_[2] 3 2) ≠ ⊥ := by
    intro hbot
    have hf10 : f1 = 0 := by
      apply Subtype.ext
      have hm : f1.1 ∈ (⊥ : Submodule ℂ CInd) := hbot ▸ f1.2
      exact (Submodule.mem_bot ℂ).mp hm
    exact hind.ne_zero 0 hf10
  have hmin : ∀ k : ℕ, k < 2 →
      OMA.S_mo_133615.fixedSubspace piRep
        (OMA.S_mo_133615.borelCongruenceSet ℚ_[2] ℤ_[2] 3 k) = ⊥ := by
    intro k hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · exact fixed_P30_eq_bot
    · exact fixed_P31_eq_bot
  have hdim1 := hu 2 hne hmin
  have hleK2 : OMA.S_mo_133615.fixedSubspace piRep
      (OMA.S_mo_133615.borelCongruenceSet ℚ_[2] ℤ_[2] 3 2) ≤
      OMA.S_mo_133615.fixedSubspace piRep
        (OMA.S_mo_133615.principalCongruenceSet ℚ_[2] ℤ_[2] 3 2) := by
    intro f hf x hx
    rcases (mem_principalCongruence_iff 2 x).mp hx with ⟨A, rfl, hA⟩
    refine hf _ ((mem_borelCongruence_iff 2 _).mpr ⟨A, rfl, fun i j hij => ?_⟩)
    rw [hA]; exact Matrix.one_apply_ne (ne_of_gt hij)
  have hfin : Module.Finite ℂ (OMA.S_mo_133615.fixedSubspace piRep
      (OMA.S_mo_133615.borelCongruenceSet ℚ_[2] ℤ_[2] 3 2)) := by
    have := piRep_isAdmissible 2
    exact Module.Finite.of_injective
      (Submodule.inclusion hleK2) (Submodule.inclusion_injective hleK2)
  have hge2 : 2 ≤ Module.finrank ℂ (OMA.S_mo_133615.fixedSubspace piRep
      (OMA.S_mo_133615.borelCongruenceSet ℚ_[2] ℤ_[2] 3 2)) := by
    have hcard := hind.fintype_card_le_finrank
    simpa [Fintype.card_fin] using hcard
  omega

private lemma piRep_exists_fixed :
    ∃ k : ℕ, OMA.S_mo_133615.fixedSubspace piRep
      (OMA.S_mo_133615.borelCongruenceSet ℚ_[2] ℤ_[2] 3 k) ≠ ⊥ := by
  refine ⟨2, ?_⟩
  obtain ⟨f1, _, hind⟩ := fixed_P32_two_indep
  intro hbot
  have hf10 : f1 = 0 := by
    apply Subtype.ext
    have hm : f1.1 ∈ (⊥ : Submodule ℂ CInd) := hbot ▸ f1.2
    exact (Submodule.mem_bot ℂ).mp hm
  exact hind.ne_zero 0 hf10

private lemma not_question2 : ¬ OMA.S_mo_133615.Question2 := by
  intro hq2
  have hpair : @OMA.S_mo_133615.IsNonarchLocalFieldPair ℚ_[2] ℤ_[2] _ _ _ _ _
      nonarchAddGroup_padic2 _ _ _ _ _ :=
    ⟨padicInt_isCompact_range, padicInt_isOpen_range, padicInt_finite_residue,
      padic2_nhds_zero_basis⟩
  exact piRep_not_unique
    (@hq2 ℚ_[2] ℤ_[2] _ _ _ _ _ nonarchAddGroup_padic2 _ _ _ _ _ hpair 3 (by omega)
      CInd _ _ piRep piRep_isSmooth piRep_isAdmissible piRep_isIrreducible
      piRep_isGeneric ⟨piRep_hasCompactSupportModCenter, piRep_hasZeroJacquetModules⟩
      piRep_exists_fixed)

private lemma not_question1 : ¬ OMA.S_mo_133615.Question1 := by
  intro hq1
  apply not_question2
  intro F O _ _ _ _ _ _ _ _ _ _ _ hpair n hn V _ _ π hsm had hir hgen _ hex
  exact hq1 F O hpair n hn V π hsm had hir hgen hex

end Mo133615Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_133615.main) := by
  intro h
  rcases h with h1 | h2
  · exact Mo133615Proof.not_question1 h1
  · exact Mo133615Proof.not_question2 h2
