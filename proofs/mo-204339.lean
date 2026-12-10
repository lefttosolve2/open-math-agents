import OMAStatements.S_mo_204339

open OMA.S_mo_204339
open scoped TensorProduct Matrix

namespace OMA.P_mo_204339

noncomputable section

instance : LieRing (Matrix (Fin 3) (Fin 3) ℂ) :=
  LieRing.ofAssociativeRing

instance : LieAlgebra ℝ (Matrix (Fin 3) (Fin 3) ℂ) :=
  LieAlgebra.ofAssociativeAlgebra

instance : LieAlgebra ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
  LieAlgebra.ofAssociativeAlgebra

def J : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, -1, 1]

lemma J_mul_J : J * J = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_three]

lemma J_conjTranspose : Jᴴ = J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.conjTranspose_apply]

def su21 : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {X | X.trace = 0 ∧ Xᴴ * J + J * X = 0}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    refine ⟨by simp [hX.1, hY.1], ?_⟩
    rw [Matrix.conjTranspose_add, add_mul, mul_add]
    calc
      Xᴴ * J + Yᴴ * J + (J * X + J * Y)
          = (Xᴴ * J + J * X) + (Yᴴ * J + J * Y) := by abel
      _ = 0 := by rw [hX.2, hY.2, add_zero]
  smul_mem' r {X} hX := by
    refine ⟨by simp [hX.1], ?_⟩
    have hsmul : (r • X)ᴴ = r • Xᴴ := by
      ext i j
      simp [Matrix.conjTranspose_apply, Complex.real_smul]
    rw [hsmul, smul_mul_assoc, mul_smul_comm, ← smul_add, hX.2, smul_zero]
  lie_mem' {X Y} hX hY := by
    change (X * Y - Y * X).trace = 0 ∧ (X * Y - Y * X)ᴴ * J + J * (X * Y - Y * X) = 0
    refine ⟨by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self], ?_⟩
    have hX' : Xᴴ * J = -(J * X) := eq_neg_of_add_eq_zero_left hX.2
    have hY' : Yᴴ * J = -(J * Y) := eq_neg_of_add_eq_zero_left hY.2
    have hXY : (X * Y)ᴴ * J = J * Y * X := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, hX', mul_neg, ← Matrix.mul_assoc, hY',
        neg_mul, neg_neg]
    have hYX : (Y * X)ᴴ * J = J * X * Y := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, hY', mul_neg, ← Matrix.mul_assoc, hX',
        neg_mul, neg_neg]
    rw [Matrix.conjTranspose_sub, sub_mul, hXY, hYX, mul_sub]
    simp only [Matrix.mul_assoc]
    abel

def mkSu21Mat (v : Fin 8 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![⟨0, v 0⟩, ⟨v 4, v 5⟩, ⟨v 2, v 3⟩;
     ⟨v 4, -v 5⟩, ⟨0, v 1⟩, ⟨v 6, v 7⟩;
     ⟨-v 2, v 3⟩, ⟨v 6, -v 7⟩, ⟨0, -(v 0 + v 1)⟩]

lemma mkSu21Mat_mem (v : Fin 8 → ℝ) : mkSu21Mat v ∈ su21 := by
  refine ⟨?_, ?_⟩
  · simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, mkSu21Mat]
    apply Complex.ext <;> simp [Matrix.of_apply] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, mkSu21Mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        Complex.ext_iff] <;> ring

def mkSu21 (v : Fin 8 → ℝ) : su21 :=
  ⟨mkSu21Mat v, mkSu21Mat_mem v⟩

def coordSu21 (X : su21) : Fin 8 → ℝ :=
  ![(X.1 0 0).im, (X.1 1 1).im, (X.1 0 2).re, (X.1 0 2).im,
    (X.1 0 1).re, (X.1 0 1).im, (X.1 1 2).re, (X.1 1 2).im]

lemma su21_entries (X : su21) : mkSu21Mat (coordSu21 X) = X.1 := by
  have htr := X.2.1
  have hJ := X.2.2
  have htr' : X.1 0 0 + X.1 1 1 + X.1 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using htr
  have h00 : (X.1 0 0).re = 0 := by
    have := congr_arg (fun M => (M 0 0).re) hJ
    simp [J, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] at this
    linarith
  have h11 : (X.1 1 1).re = 0 := by
    have := congr_arg (fun M => (M 1 1).re) hJ
    simp [J, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] at this
    linarith
  have h22 : X.1 2 2 = ⟨0, -((X.1 0 0).im + (X.1 1 1).im)⟩ := by
    apply Complex.ext
    · have := congr_arg Complex.re htr'
      simp [h00, h11] at this
      linarith
    · have := congr_arg Complex.im htr'
      simp at this
      linarith
  have h10 : X.1 1 0 = ⟨(X.1 0 1).re, -(X.1 0 1).im⟩ := by
    have hre := congr_arg (fun M => (M 1 0).re) hJ
    have him := congr_arg (fun M => (M 1 0).im) hJ
    simp [J, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] at hre him
    apply Complex.ext <;> simp <;> linarith
  have h20 : X.1 2 0 = ⟨-(X.1 0 2).re, (X.1 0 2).im⟩ := by
    have hre := congr_arg (fun M => (M 2 0).re) hJ
    have him := congr_arg (fun M => (M 2 0).im) hJ
    simp [J, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] at hre him
    apply Complex.ext <;> simp <;> linarith
  have h21 : X.1 2 1 = ⟨(X.1 1 2).re, -(X.1 1 2).im⟩ := by
    have hre := congr_arg (fun M => (M 2 1).re) hJ
    have him := congr_arg (fun M => (M 2 1).im) hJ
    simp [J, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] at hre him
    apply Complex.ext <;> simp <;> linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mkSu21Mat, coordSu21, h22, h10, h20, h21] <;>
    first | rfl | exact Complex.ext h00.symm rfl | exact Complex.ext h11.symm rfl

def coordEquiv : su21 ≃ₗ[ℝ] (Fin 8 → ℝ) where
  toFun := coordSu21
  map_add' X Y := by
    ext k
    fin_cases k <;> simp [coordSu21]
  map_smul' r X := by
    ext k
    fin_cases k <;> simp [coordSu21, Complex.real_smul]
  invFun := mkSu21
  left_inv X := Subtype.ext (su21_entries X)
  right_inv v := by
    ext k
    fin_cases k <;> simp [coordSu21, mkSu21, mkSu21Mat]

def su21Basis : Module.Basis (Fin 8) ℝ su21 :=
  Module.Basis.ofEquivFun coordEquiv

instance : FiniteDimensional ℝ su21 :=
  Module.Finite.equiv coordEquiv.symm

lemma cartanInv_mem (X : su21) : J * X.1 * J ∈ su21 := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace_mul_cycle, J_mul_J, Matrix.one_mul]
    exact X.2.1
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, J_conjTranspose]
    calc
      J * (X.1ᴴ * J) * J + J * (J * X.1 * J)
          = J * (X.1ᴴ * J) * J + J * (J * X.1) * J := by simp only [Matrix.mul_assoc]
      _ = J * (X.1ᴴ * J + J * X.1) * J := by rw [mul_add, add_mul]
      _ = 0 := by rw [X.2.2, Matrix.mul_zero, Matrix.zero_mul]

def cartanInv : su21 ≃ₗ⁅ℝ⁆ su21 where
  toFun X := ⟨J * X.1 * J, cartanInv_mem X⟩
  map_add' X Y := by
    apply Subtype.ext
    simp [mul_add, add_mul]
  map_smul' r X := by
    apply Subtype.ext
    simp [smul_mul_assoc, mul_smul_comm]
  map_lie' {X Y} := by
    apply Subtype.ext
    change J * (X.1 * Y.1 - Y.1 * X.1) * J =
      (J * X.1 * J) * (J * Y.1 * J) - (J * Y.1 * J) * (J * X.1 * J)
    have h1 : (J * X.1 * J) * (J * Y.1 * J) = J * (X.1 * Y.1) * J := by
      calc
        (J * X.1 * J) * (J * Y.1 * J) = J * X.1 * (J * J) * Y.1 * J := by
          simp only [Matrix.mul_assoc]
        _ = J * (X.1 * Y.1) * J := by rw [J_mul_J, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h2 : (J * Y.1 * J) * (J * X.1 * J) = J * (Y.1 * X.1) * J := by
      calc
        (J * Y.1 * J) * (J * X.1 * J) = J * Y.1 * (J * J) * X.1 * J := by
          simp only [Matrix.mul_assoc]
        _ = J * (Y.1 * X.1) * J := by rw [J_mul_J, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, h2, mul_sub, sub_mul]
  invFun X := ⟨J * X.1 * J, cartanInv_mem X⟩
  left_inv X := by
    apply Subtype.ext
    change J * (J * X.1 * J) * J = X.1
    calc
      J * (J * X.1 * J) * J = (J * J) * X.1 * (J * J) := by simp only [Matrix.mul_assoc]
      _ = X.1 := by rw [J_mul_J, Matrix.one_mul, Matrix.mul_one]
  right_inv X := by
    apply Subtype.ext
    change J * (J * X.1 * J) * J = X.1
    calc
      J * (J * X.1 * J) * J = (J * J) * X.1 * (J * J) := by simp only [Matrix.mul_assoc]
      _ = X.1 := by rw [J_mul_J, Matrix.one_mul, Matrix.mul_one]

lemma cartanInv_involutive : Function.Involutive cartanInv :=
  cartanInv.left_inv

lemma coordSu21_cartanInv (X : su21) :
    coordSu21 (cartanInv X) =
      ![coordSu21 X 0, coordSu21 X 1, coordSu21 X 2, coordSu21 X 3,
        -coordSu21 X 4, -coordSu21 X 5, -coordSu21 X 6, -coordSu21 X 7] := by
  change coordSu21 ⟨J * X.1 * J, cartanInv_mem X⟩ = _
  ext k
  fin_cases k <;>
    simp [coordSu21, J, Matrix.mul_apply, Fin.sum_univ_three]

set_option maxHeartbeats 600000 in
lemma killingForm_cartanInv (X : su21) :
    -killingForm ℝ su21 X (cartanInv X) =
      6 * (coordSu21 X 0 ^ 2 + coordSu21 X 1 ^ 2 + (coordSu21 X 0 + coordSu21 X 1) ^ 2 +
        2 * (coordSu21 X 2 ^ 2 + coordSu21 X 3 ^ 2 + coordSu21 X 4 ^ 2 +
          coordSu21 X 5 ^ 2 + coordSu21 X 6 ^ 2 + coordSu21 X 7 ^ 2)) := by
  have htr : killingForm ℝ su21 X (cartanInv X) =
      Matrix.trace (LinearMap.toMatrix su21Basis su21Basis
        ((LieAlgebra.ad ℝ su21 X).comp (LieAlgebra.ad ℝ su21 (cartanInv X)))) :=
    LinearMap.trace_eq_matrix_trace ℝ su21Basis _
  rw [htr]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    LieAlgebra.ad_apply, su21Basis, Module.Basis.coe_ofEquivFun, Module.Basis.ofEquivFun_repr_apply,
    coordEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_symm_mk]
  have hX : X = mkSu21 (coordSu21 X) := (coordEquiv.left_inv X).symm
  set v := coordSu21 X
  set w : Fin 8 → ℝ := ![v 0, v 1, v 2, v 3, -v 4, -v 5, -v 6, -v 7]
  have hY : cartanInv X = mkSu21 w := by
    rw [← coordEquiv.left_inv (cartanInv X)]
    exact congrArg mkSu21 (coordSu21_cartanInv X)
  rw [hY, hX, Fin.sum_univ_eight]
  have hp0 : Pi.single (0 : Fin 8) (1 : ℝ) = ![1, 0, 0, 0, 0, 0, 0, 0] := by ext i; fin_cases i <;> simp
  have hp1 : Pi.single (1 : Fin 8) (1 : ℝ) = ![0, 1, 0, 0, 0, 0, 0, 0] := by ext i; fin_cases i <;> simp
  have hp2 : Pi.single (2 : Fin 8) (1 : ℝ) = ![0, 0, 1, 0, 0, 0, 0, 0] := by ext i; fin_cases i <;> simp
  have hp3 : Pi.single (3 : Fin 8) (1 : ℝ) = ![0, 0, 0, 1, 0, 0, 0, 0] := by ext i; fin_cases i <;> simp
  have hp4 : Pi.single (4 : Fin 8) (1 : ℝ) = ![0, 0, 0, 0, 1, 0, 0, 0] := by ext i; fin_cases i <;> simp
  have hp5 : Pi.single (5 : Fin 8) (1 : ℝ) = ![0, 0, 0, 0, 0, 1, 0, 0] := by ext i; fin_cases i <;> simp
  have hp6 : Pi.single (6 : Fin 8) (1 : ℝ) = ![0, 0, 0, 0, 0, 0, 1, 0] := by ext i; fin_cases i <;> simp
  have hp7 : Pi.single (7 : Fin 8) (1 : ℝ) = ![0, 0, 0, 0, 0, 0, 0, 1] := by ext i; fin_cases i <;> simp
  rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7]
  have h0 : coordSu21 ⁅mkSu21 v, ⁅mkSu21 w, mkSu21 ![1, 0, 0, 0, 0, 0, 0, 0]⁆⁆ 0 =
      -4 * v 2 ^ 2 - 4 * v 3 ^ 2 - 2 * v 4 ^ 2 - 2 * v 5 ^ 2 := by
    simp [coordSu21, mkSu21, mkSu21Mat, w, LieSubalgebra.coe_bracket, Ring.lie_def,
      Matrix.mul_apply, Fin.sum_univ_three]; ring
  have h1 : coordSu21 ⁅mkSu21 v, ⁅mkSu21 w, mkSu21 ![0, 1, 0, 0, 0, 0, 0, 0]⁆⁆ 1 =
      -2 * v 4 ^ 2 - 2 * v 5 ^ 2 - 4 * v 6 ^ 2 - 4 * v 7 ^ 2 := by
    simp [coordSu21, mkSu21, mkSu21Mat, w, LieSubalgebra.coe_bracket, Ring.lie_def,
      Matrix.mul_apply, Fin.sum_univ_three]; ring
  have h2 : coordSu21 ⁅mkSu21 v, ⁅mkSu21 w, mkSu21 ![0, 0, 1, 0, 0, 0, 0, 0]⁆⁆ 2 =
      -4 * v 0 ^ 2 - 4 * v 0 * v 1 - v 1 ^ 2 - 4 * v 3 ^ 2 -
        v 4 ^ 2 - v 5 ^ 2 - v 6 ^ 2 - v 7 ^ 2 := by
    simp [coordSu21, mkSu21, mkSu21Mat, w, LieSubalgebra.coe_bracket, Ring.lie_def,
      Matrix.mul_apply, Fin.sum_univ_three]; ring
  have h3 : coordSu21 ⁅mkSu21 v, ⁅mkSu21 w, mkSu21 ![0, 0, 0, 1, 0, 0, 0, 0]⁆⁆ 3 =
      -4 * v 0 ^ 2 - 4 * v 0 * v 1 - v 1 ^ 2 - 4 * v 2 ^ 2 -
        v 4 ^ 2 - v 5 ^ 2 - v 6 ^ 2 - v 7 ^ 2 := by
    simp [coordSu21, mkSu21, mkSu21Mat, w, LieSubalgebra.coe_bracket, Ring.lie_def,
      Matrix.mul_apply, Fin.sum_univ_three]; ring
  have h4 : coordSu21 ⁅mkSu21 v, ⁅mkSu21 w, mkSu21 ![0, 0, 0, 0, 1, 0, 0, 0]⁆⁆ 4 =
      -v 0 ^ 2 + 2 * v 0 * v 1 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 -
        4 * v 5 ^ 2 - v 6 ^ 2 - v 7 ^ 2 := by
    simp [coordSu21, mkSu21, mkSu21Mat, w, LieSubalgebra.coe_bracket, Ring.lie_def,
      Matrix.mul_apply, Fin.sum_univ_three]; ring
  have h5 : coordSu21 ⁅mkSu21 v, ⁅mkSu21 w, mkSu21 ![0, 0, 0, 0, 0, 1, 0, 0]⁆⁆ 5 =
      -v 0 ^ 2 + 2 * v 0 * v 1 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 -
        4 * v 4 ^ 2 - v 6 ^ 2 - v 7 ^ 2 := by
    simp [coordSu21, mkSu21, mkSu21Mat, w, LieSubalgebra.coe_bracket, Ring.lie_def,
      Matrix.mul_apply, Fin.sum_univ_three]; ring
  have h6 : coordSu21 ⁅mkSu21 v, ⁅mkSu21 w, mkSu21 ![0, 0, 0, 0, 0, 0, 1, 0]⁆⁆ 6 =
      -v 0 ^ 2 - 4 * v 0 * v 1 - 4 * v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 -
        v 4 ^ 2 - v 5 ^ 2 - 4 * v 7 ^ 2 := by
    simp [coordSu21, mkSu21, mkSu21Mat, w, LieSubalgebra.coe_bracket, Ring.lie_def,
      Matrix.mul_apply, Fin.sum_univ_three]; ring
  have h7 : coordSu21 ⁅mkSu21 v, ⁅mkSu21 w, mkSu21 ![0, 0, 0, 0, 0, 0, 0, 1]⁆⁆ 7 =
      -v 0 ^ 2 - 4 * v 0 * v 1 - 4 * v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 -
        v 4 ^ 2 - v 5 ^ 2 - 4 * v 6 ^ 2 := by
    simp [coordSu21, mkSu21, mkSu21Mat, w, LieSubalgebra.coe_bracket, Ring.lie_def,
      Matrix.mul_apply, Fin.sum_univ_three]; ring
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  ring

lemma cartanPositive : ∀ X : su21, X ≠ 0 → 0 < -killingForm ℝ su21 X (cartanInv X) := by
  intro X hX
  rw [killingForm_cartanInv]
  have hv : coordSu21 X ≠ 0 := by
    intro h0
    apply hX
    have h0' : coordEquiv X = 0 := h0
    rw [← coordEquiv.symm_apply_apply X, h0', map_zero]
  have hex : ∃ i : Fin 8, coordSu21 X i ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hv (funext hall)
  obtain ⟨i, hi⟩ := hex
  fin_cases i <;> dsimp at hi <;> nlinarith [sq_pos_of_ne_zero hi]

def D : CartanDecomposition su21 where
  involution := cartanInv
  involutive := cartanInv_involutive
  positive := cartanPositive

instance : LieAlgebra.IsKilling ℝ su21 where
  killingCompl_top_eq_bot := by
    rw [eq_bot_iff]
    intro X hX
    rw [LieSubmodule.mem_bot]
    by_contra hne
    have hpos := D.positive X hne
    have hzero : killingForm ℝ su21 X (D.involution X) = 0 := by
      rw [LieModule.traceForm_comm]
      exact (LieIdeal.mem_killingCompl ℝ su21 ⊤).mp hX (D.involution X) trivial
    linarith

universe u

abbrev su21U : Type u := ULift.{u} ↥su21

instance : Bracket su21U.{u} su21U.{u} where
  bracket x y := ULift.up ⁅x.down, y.down⁆

instance : LieRing su21U.{u} where
  add_lie x y z := congrArg ULift.up (add_lie x.down y.down z.down)
  lie_add x y z := congrArg ULift.up (lie_add x.down y.down z.down)
  lie_self x := congrArg ULift.up (lie_self x.down)
  leibniz_lie x y z := congrArg ULift.up (leibniz_lie x.down y.down z.down)

instance : LieAlgebra ℝ su21U.{u} where
  lie_smul r x y := congrArg ULift.up (lie_smul r x.down y.down)

def su21UEquiv : su21U.{u} ≃ₗ⁅ℝ⁆ ↥su21 where
  toFun := ULift.down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl

instance : FiniteDimensional ℝ su21U.{u} :=
  Module.Finite.equiv su21UEquiv.toLinearEquiv.symm

instance : LieAlgebra.IsKilling ℝ su21U.{u} :=
  LieAlgebra.isKilling_of_equiv su21UEquiv.symm

def DU : CartanDecomposition su21U.{u} where
  involution := su21UEquiv.trans (cartanInv.trans su21UEquiv.symm)
  involutive x := congrArg ULift.up (cartanInv_involutive x.down)
  positive x hx := by
    have hxd : x.down ≠ 0 := fun h => hx (by cases x; congr)
    have hkf : killingForm ℝ su21U.{u} x
        ((su21UEquiv.trans (cartanInv.trans su21UEquiv.symm)) x) =
        killingForm ℝ su21 x.down (cartanInv x.down) := by
      have := LieAlgebra.killingForm_of_equiv_apply su21UEquiv.{u} x
        ((su21UEquiv.trans (cartanInv.trans su21UEquiv.symm)) x)
      exact this.symm
    rw [hkf]
    exact cartanPositive x.down hxd

def hCompact : LieSubalgebra ℝ DU.{u}.compact where
  carrier := {X | ∀ i j : Fin 3, i ≠ j → (X.1.down.1 : Matrix (Fin 3) (Fin 3) ℂ) i j = 0}
  zero_mem' := by simp
  add_mem' {X Y} hX hY i j hij := by
    simp [hX i j hij, hY i j hij]
  smul_mem' r {X} hX i j hij := by
    simp [hX i j hij]
  lie_mem' {X Y} hX hY i j hij := by
    change (X.1.down.1 * Y.1.down.1 - Y.1.down.1 * X.1.down.1) i j = 0
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp_all

def hDiag0 : su21 := mkSu21 ![1, -1, 0, 0, 0, 0, 0, 0]

lemma hDiag0_mem_compact : ULift.up.{u} hDiag0 ∈ DU.{u}.compact := by
  change ULift.up (cartanInv hDiag0) = ULift.up hDiag0
  apply congrArg ULift.up
  apply coordEquiv.injective
  change coordSu21 (cartanInv hDiag0) = coordSu21 hDiag0
  rw [coordSu21_cartanInv]
  ext k
  fin_cases k <;> simp [hDiag0, coordSu21, mkSu21, mkSu21Mat]

lemma hDiag0_mem_hCompact :
    (⟨ULift.up.{u} hDiag0, hDiag0_mem_compact.{u}⟩ : DU.{u}.compact) ∈ hCompact.{u} := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [hDiag0, mkSu21, mkSu21Mat, Complex.ext_iff]

lemma diag_of_bracket_hDiag0_diag (X : su21)
    (hbr : ∀ i j : Fin 3, i ≠ j → (⁅X, hDiag0⁆.1 : Matrix (Fin 3) (Fin 3) ℂ) i j = 0) :
    ∀ i j : Fin 3, i ≠ j → X.1 i j = 0 := by
  intro i j hij
  have h1 := hbr i j hij
  change (X.1 * hDiag0.1 - hDiag0.1 * X.1) i j = 0 at h1
  have hre := congr_arg Complex.re h1
  have him := congr_arg Complex.im h1
  fin_cases i <;> fin_cases j <;> dsimp at hij hre him
  · exact absurd rfl hij
  · simp [hDiag0, mkSu21, mkSu21Mat, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three] at hre him
    apply Complex.ext <;> simp <;> linarith
  · simp [hDiag0, mkSu21, mkSu21Mat, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three] at hre him
    apply Complex.ext <;> simp <;> linarith
  · simp [hDiag0, mkSu21, mkSu21Mat, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three] at hre him
    apply Complex.ext <;> simp <;> linarith
  · exact absurd rfl hij
  · simp [hDiag0, mkSu21, mkSu21Mat, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three] at hre him
    apply Complex.ext <;> simp <;> linarith
  · simp [hDiag0, mkSu21, mkSu21Mat, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three] at hre him
    apply Complex.ext <;> simp <;> linarith
  · simp [hDiag0, mkSu21, mkSu21Mat, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three] at hre him
    apply Complex.ext <;> simp <;> linarith
  · exact absurd rfl hij

instance : IsLieAbelian hCompact.{u} := by
  refine ⟨fun X Y => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply ULift.ext
  apply Subtype.ext
  change X.1.1.down.1 * Y.1.1.down.1 - Y.1.1.down.1 * X.1.1.down.1 = 0
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_three]
  have hX : ∀ i j : Fin 3, i ≠ j → X.1.1.down.1 i j = 0 := X.2
  have hY : ∀ i j : Fin 3, i ≠ j → Y.1.1.down.1 i j = 0 := Y.2
  fin_cases i <;> fin_cases j <;> simp [hX, hY] <;> ring

instance : hCompact.{u}.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    apply le_antisymm
    · intro X hX
      have hbr : ⁅X, ⟨ULift.up hDiag0, hDiag0_mem_compact.{u}⟩⁆ ∈ hCompact.{u} := by
        rw [LieSubalgebra.mem_normalizer_iff] at hX
        exact hX ⟨ULift.up hDiag0, hDiag0_mem_compact.{u}⟩ hDiag0_mem_hCompact.{u}
      exact diag_of_bracket_hDiag0_diag X.1.down hbr
    · intro X hX
      rw [LieSubalgebra.mem_normalizer_iff]
      intro Y hY
      exact hCompact.{u}.lie_mem hX hY

lemma mem_hMap_iff (X : su21U.{u}) :
    X ∈ hCompact.{u}.map DU.{u}.compact.incl ↔ ∀ i j : Fin 3, i ≠ j → X.down.1 i j = 0 := by
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact hY
  · intro hdiag
    have hcomp : X ∈ DU.{u}.compact := by
      change ULift.up (cartanInv X.down) = X
      apply ULift.ext
      apply Subtype.ext
      change J * X.down.1 * J = X.down.1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J, Matrix.mul_apply, Fin.sum_univ_three, hdiag]
    exact ⟨⟨X, hcomp⟩, hdiag, rfl⟩

instance : IsLieAbelian (hCompact.{u}.map DU.{u}.compact.incl) := by
  refine ⟨fun X Y => ?_⟩
  apply Subtype.ext
  apply ULift.ext
  apply Subtype.ext
  change X.1.down.1 * Y.1.down.1 - Y.1.down.1 * X.1.down.1 = 0
  have hX := (mem_hMap_iff X.1).mp X.2
  have hY := (mem_hMap_iff Y.1).mp Y.2
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [hX, hY] <;> ring

instance : (hCompact.{u}.map DU.{u}.compact.incl).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    apply le_antisymm
    · intro X hX
      rw [mem_hMap_iff]
      rw [LieSubalgebra.mem_normalizer_iff] at hX
      have h0 : ULift.up.{u} hDiag0 ∈ hCompact.{u}.map DU.{u}.compact.incl :=
        ⟨⟨ULift.up hDiag0, hDiag0_mem_compact.{u}⟩, hDiag0_mem_hCompact.{u}, rfl⟩
      have hbr := (mem_hMap_iff ⁅X, ULift.up hDiag0⁆).mp (hX (ULift.up hDiag0) h0)
      exact diag_of_bracket_hDiag0_diag X.down hbr
    · intro X hX
      rw [LieSubalgebra.mem_normalizer_iff]
      intro Y hY
      exact (hCompact.{u}.map DU.{u}.compact.incl).lie_mem hX hY

def toMatLin : Complexification su21U.{u} →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  LinearMap.liftBaseChange ℂ (su21.incl.toLinearMap.comp su21UEquiv.toLinearEquiv.toLinearMap)

@[simp] lemma toMatLin_tmul (z : ℂ) (X : su21U.{u}) :
    toMatLin (z ⊗ₜ[ℝ] X) = z • X.down.1 := by
  simp [toMatLin, su21UEquiv]

lemma toMatLin_lie (x y : Complexification su21U.{u}) :
    toMatLin ⁅x, y⁆ = ⁅toMatLin x, toMatLin y⁆ := by
  induction x using TensorProduct.induction_on with
  | zero => rw [zero_lie, map_zero, zero_lie]
  | tmul z₁ X₁ =>
    induction y using TensorProduct.induction_on with
    | zero =>
      rw [← lie_skew, zero_lie, neg_zero, map_zero, lie_zero]
    | tmul z₂ X₂ =>
      have hbr : ⁅(z₁ ⊗ₜ[ℝ] X₁ : Complexification su21U.{u}), (z₂ ⊗ₜ[ℝ] X₂ : Complexification su21U.{u})⁆ =
          (z₁ * z₂) ⊗ₜ[ℝ] ⁅X₁, X₂⁆ := rfl
      rw [hbr, toMatLin_tmul, toMatLin_tmul, toMatLin_tmul]
      change (z₁ * z₂) • (X₁.down.1 * X₂.down.1 - X₂.down.1 * X₁.down.1) =
        (z₁ • X₁.down.1) * (z₂ • X₂.down.1) - (z₂ • X₂.down.1) * (z₁ • X₁.down.1)
      rw [smul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        ← mul_smul, ← mul_smul, mul_comm z₂ z₁]
    | add y₁ y₂ h₁ h₂ =>
      rw [← lie_skew, add_lie, neg_add, lie_skew, lie_skew, map_add, h₁, h₂, map_add, lie_add]
  | add x₁ x₂ h₁ h₂ =>
    rw [add_lie, map_add, h₁, h₂, map_add, add_lie]

def toMat : Complexification su21U.{u} →ₗ⁅ℂ⁆ Matrix (Fin 3) (Fin 3) ℂ :=
  { toMatLin with
    map_lie' := fun {x y} => toMatLin_lie x y }

@[simp] lemma toMat_tmul (z : ℂ) (X : su21U.{u}) :
    toMat (z ⊗ₜ[ℝ] X) = z • X.down.1 :=
  toMatLin_tmul z X

lemma toMat_trace (x : Complexification su21U.{u}) : (toMat x).trace = 0 := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp
  · intro z X
    rw [toMat_tmul, Matrix.trace_smul, X.down.2.1, smul_zero]
  · intro x y hx hy
    rw [map_add, Matrix.trace_add, hx, hy, add_zero]

def bVec (k : Fin 8) : su21U.{u} := ULift.up (su21Basis k)

def fromMat : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Complexification su21U.{u} where
  toFun M :=
    (M 0 0 * (-Complex.I)) ⊗ₜ[ℝ] bVec 0 +
    (M 1 1 * (-Complex.I)) ⊗ₜ[ℝ] bVec 1 +
    ((M 0 2 - M 2 0) / 2) ⊗ₜ[ℝ] bVec 2 +
    (-(M 0 2 + M 2 0) * Complex.I / 2) ⊗ₜ[ℝ] bVec 3 +
    ((M 0 1 + M 1 0) / 2) ⊗ₜ[ℝ] bVec 4 +
    ((M 1 0 - M 0 1) * Complex.I / 2) ⊗ₜ[ℝ] bVec 5 +
    ((M 1 2 + M 2 1) / 2) ⊗ₜ[ℝ] bVec 6 +
    ((M 2 1 - M 1 2) * Complex.I / 2) ⊗ₜ[ℝ] bVec 7
  map_add' M N := by
    simp only [Matrix.add_apply]
    have h0 : (M 0 0 + N 0 0) * -Complex.I = M 0 0 * -Complex.I + N 0 0 * -Complex.I := by ring
    have h1 : (M 1 1 + N 1 1) * -Complex.I = M 1 1 * -Complex.I + N 1 1 * -Complex.I := by ring
    have h2 : (M 0 2 + N 0 2 - (M 2 0 + N 2 0)) / 2 =
        (M 0 2 - M 2 0) / 2 + (N 0 2 - N 2 0) / 2 := by ring
    have h3 : -(M 0 2 + N 0 2 + (M 2 0 + N 2 0)) * Complex.I / 2 =
        -(M 0 2 + M 2 0) * Complex.I / 2 + -(N 0 2 + N 2 0) * Complex.I / 2 := by ring
    have h4 : (M 0 1 + N 0 1 + (M 1 0 + N 1 0)) / 2 =
        (M 0 1 + M 1 0) / 2 + (N 0 1 + N 1 0) / 2 := by ring
    have h5 : (M 1 0 + N 1 0 - (M 0 1 + N 0 1)) * Complex.I / 2 =
        (M 1 0 - M 0 1) * Complex.I / 2 + (N 1 0 - N 0 1) * Complex.I / 2 := by ring
    have h6 : (M 1 2 + N 1 2 + (M 2 1 + N 2 1)) / 2 =
        (M 1 2 + M 2 1) / 2 + (N 1 2 + N 2 1) / 2 := by ring
    have h7 : (M 2 1 + N 2 1 - (M 1 2 + N 1 2)) * Complex.I / 2 =
        (M 2 1 - M 1 2) * Complex.I / 2 + (N 2 1 - N 1 2) * Complex.I / 2 := by ring
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    simp only [TensorProduct.add_tmul]
    abel
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp only [smul_add, TensorProduct.smul_tmul', smul_eq_mul]
    congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring

lemma fromMat_bVec (k : Fin 8) : fromMat.{u} (bVec.{u} k).down.1 = (1 : ℂ) ⊗ₜ[ℝ] bVec.{u} k := by
  have h0 : (⟨0, 0⟩ : ℂ) = 0 := by apply Complex.ext <;> simp
  have hI0 : (⟨0, 1⟩ : ℂ) + ⟨0, -1⟩ = 0 := by apply Complex.ext <;> simp
  have hI1 : (⟨0, 1⟩ : ℂ) * (-Complex.I) = 1 := by apply Complex.ext <;> simp
  have hI2 : (⟨0, 1⟩ : ℂ) * Complex.I = -1 := by apply Complex.ext <;> simp
  have hI3 : (⟨0, -1⟩ : ℂ) * Complex.I = 1 := by apply Complex.ext <;> simp
  have hI4a : (-(⟨0, 1⟩ : ℂ) + -(⟨0, 1⟩ : ℂ)) * Complex.I / 2 = 1 := by
    apply Complex.ext <;> simp <;> norm_num
  have hI4b : -((⟨0, 1⟩ : ℂ) + (⟨0, 1⟩ : ℂ)) * Complex.I / 2 = 1 := by
    apply Complex.ext <;> simp <;> norm_num
  have hI5 : ((⟨0, -1⟩ : ℂ) - (⟨0, 1⟩ : ℂ)) * Complex.I / 2 = 1 := by
    apply Complex.ext <;> simp <;> norm_num
  have h1 : (⟨1, 0⟩ : ℂ) = 1 := by apply Complex.ext <;> simp
  have hm1 : (⟨-1, 0⟩ : ℂ) = -1 := by apply Complex.ext <;> simp
  fin_cases k <;>
    simp [fromMat, bVec, su21Basis, coordEquiv, mkSu21, mkSu21Mat, Pi.single_apply,
      h0, hI0, hI1, hI2, hI3, hI4a, hI4b, hI5, h1, hm1] <;>
    norm_num

lemma fromMat_toMat (x : Complexification su21U.{u}) : fromMat (toMat x) = x := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp
  · intro z X
    rw [toMat_tmul, map_smul]
    have hXd : X.down = ∑ k : Fin 8, (coordSu21 X.down k) • su21Basis k := by
      simpa [su21Basis, coordEquiv] using (su21Basis.sum_repr X.down).symm
    have hX : X = ∑ k : Fin 8, (coordSu21 X.down k) • bVec.{u} k := by
      apply su21UEquiv.{u}.injective
      change X.down = su21UEquiv.{u}.toLinearEquiv (∑ k : Fin 8, (coordSu21 X.down k) • bVec.{u} k)
      rw [map_sum]
      exact hXd
    have hXval : X.down.1 = ∑ k : Fin 8, (coordSu21 X.down k : ℂ) • (bVec.{u} k).down.1 := by
      have h1 := congr_arg (fun Y : su21 => (Y : Matrix (Fin 3) (Fin 3) ℂ)) hXd
      rw [h1, AddSubmonoidClass.coe_finset_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ext i j
      simp [bVec, Complex.real_smul]
    rw [hXval, map_sum, Finset.smul_sum]
    conv_rhs => rw [hX, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, fromMat_bVec, smul_smul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    congr 1
    rw [Complex.real_smul, mul_comm]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

lemma toMat_injective : Function.Injective toMat.{u} :=
  Function.LeftInverse.injective fromMat_toMat

lemma toMat_fromMat (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : M.trace = 0) :
    toMat (fromMat.{u} M) = M := by
  have htr : M 2 2 = -(M 0 0 + M 1 1) := by
    have : M 0 0 + M 1 1 + M 2 2 = 0 := by
      simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using hM
    linear_combination this
  ext i j
  simp only [fromMat, LinearMap.coe_mk, AddHom.coe_mk, map_add, toMat_tmul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, bVec, su21Basis, Module.Basis.coe_ofEquivFun, coordEquiv,
    LinearEquiv.coe_symm_mk, mkSu21, mkSu21Mat, Pi.single_apply]
  fin_cases i <;> fin_cases j <;>
    simp [htr] <;>
    apply Complex.ext <;> simp <;> ring

lemma toMat_baseChange_involution (x : Complexification su21U.{u}) :
    toMat (DU.{u}.involution.toLinearEquiv.toLinearMap.baseChange ℂ x) = J * toMat x * J := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp
  · intro z X
    simp only [LinearMap.baseChange_tmul, toMat_tmul, DU, LieEquiv.coe_toLinearEquiv,
      LinearEquiv.coe_coe]
    change z • (J * X.down.1 * J) = J * (z • X.down.1) * J
    simp [mul_smul_comm, smul_mul_assoc]
  · intro x y hx hy
    simp only [map_add, hx, hy, mul_add, add_mul]

abbrev H : LieSubalgebra ℂ (Complexification su21U.{u}) :=
  complexCartan (hCompact.{u}.map DU.{u}.compact.incl)

lemma mem_H_iff (x : Complexification su21U.{u}) :
    x ∈ H.{u} ↔ ∀ i j : Fin 3, i ≠ j → toMat x i j = 0 := by
  constructor
  · intro hx
    let S : LieSubalgebra ℂ (Complexification su21U.{u}) :=
      { carrier := {y | ∀ i j : Fin 3, i ≠ j → toMat y i j = 0}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb i j hij => by simp [ha i j hij, hb i j hij]
        smul_mem' := fun c {a} ha i j hij => by simp [ha i j hij]
        lie_mem' := fun {a b} ha hb i j hij => by
          rw [toMat.map_lie]
          change (toMat a * toMat b - toMat b * toMat a) i j = 0
          simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
          fin_cases i <;> fin_cases j <;> simp_all }
    have hle : H.{u} ≤ S := by
      rw [H, complexCartan, LieSubalgebra.lieSpan_le]
      rintro _ ⟨y, rfl⟩ i j hij
      simp only [toMat_tmul, one_smul]
      exact (mem_hMap_iff y.1).mp y.2 i j hij
    exact hle hx
  · intro hdiag
    have hb0 : bVec.{u} 0 ∈ hCompact.{u}.map DU.{u}.compact.incl := by
      rw [mem_hMap_iff]
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [bVec, su21Basis, coordEquiv, mkSu21, mkSu21Mat, Pi.single_apply, Complex.ext_iff]
    have hb1 : bVec.{u} 1 ∈ hCompact.{u}.map DU.{u}.compact.incl := by
      rw [mem_hMap_iff]
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [bVec, su21Basis, coordEquiv, mkSu21, mkSu21Mat, Pi.single_apply, Complex.ext_iff]
    have h10 : ((1 : ℂ) ⊗ₜ[ℝ] bVec.{u} 0) ∈ H.{u} :=
      LieSubalgebra.subset_lieSpan ⟨⟨bVec.{u} 0, hb0⟩, rfl⟩
    have h11 : ((1 : ℂ) ⊗ₜ[ℝ] bVec.{u} 1) ∈ H.{u} :=
      LieSubalgebra.subset_lieSpan ⟨⟨bVec.{u} 1, hb1⟩, rfl⟩
    have hx : x = (toMat x 0 0 * (-Complex.I)) • ((1 : ℂ) ⊗ₜ[ℝ] bVec.{u} 0) +
        (toMat x 1 1 * (-Complex.I)) • ((1 : ℂ) ⊗ₜ[ℝ] bVec.{u} 1) := by
      conv_lhs => rw [← fromMat_toMat x]
      simp only [fromMat, LinearMap.coe_mk, AddHom.coe_mk,
        hdiag 0 2 (by decide), hdiag 2 0 (by decide), hdiag 0 1 (by decide),
        hdiag 1 0 (by decide), hdiag 1 2 (by decide), hdiag 2 1 (by decide)]
      simp only [sub_self, zero_div, add_zero, neg_zero, zero_mul, TensorProduct.zero_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hx]
    exact H.add_mem (H.smul_mem _ h10) (H.smul_mem _ h11)

def dirMat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, 0, -1]

lemma dirMat_trace : dirMat.trace = 0 := by
  simp [dirMat, Matrix.trace, Fin.sum_univ_three]

def direction : H.{u} :=
  ⟨fromMat dirMat, by
    rw [mem_H_iff, toMat_fromMat dirMat dirMat_trace]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [dirMat]⟩

@[simp] lemma toMat_direction : toMat direction.{u}.1 = dirMat :=
  toMat_fromMat dirMat dirMat_trace

@[simp] lemma toMat_neg_direction : toMat (-direction.{u}).1 = -dirMat := by
  change toMat (-direction.{u}.1) = -dirMat
  rw [map_neg, toMat_direction]

lemma root_eq_entry_diff {α : Module.Dual ℂ H.{u}} {x : Complexification su21U.{u}}
    (hx : InRootSpace H.{u} α x) {i j : Fin 3} (hij : toMat x i j ≠ 0) (h : H.{u}) :
    α h = toMat h.1 i i - toMat h.1 j j := by
  have hbr := congr_arg (fun y => toMat y i j) (hx h)
  rw [toMat.map_lie, map_smul] at hbr
  have hdiag := (mem_H_iff h.1).mp h.2
  have hmat : (toMat h.1 * toMat x - toMat x * toMat h.1) i j =
      (toMat h.1 i i - toMat h.1 j j) * toMat x i j := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [hdiag] <;> ring
  change (toMat h.1 * toMat x - toMat x * toMat h.1) i j = α h * toMat x i j at hbr
  rw [hmat] at hbr
  exact (mul_right_cancel₀ hij hbr).symm

lemma direction_regular : IsRegular H.{u} direction.{u} := by
  intro α hα ⟨x, hx0, hroot⟩
  have hM0 : toMat x ≠ 0 := fun h => hx0 (toMat_injective (by simpa using h))
  have hex : ∃ i j : Fin 3, i ≠ j ∧ toMat x i j ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hdiag : ∀ i j : Fin 3, i ≠ j → toMat x i j = 0 := hno
    apply hα
    ext h
    have hbr := congr_arg toMat (hroot h)
    rw [toMat.map_lie, map_smul] at hbr
    have hcomm : toMat h.1 * toMat x - toMat x * toMat h.1 = 0 := by
      have hh := (mem_H_iff h.1).mp h.2
      ext i j
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [hh, hdiag] <;> ring
    change toMat h.1 * toMat x - toMat x * toMat h.1 = α h • toMat x at hbr
    rw [hcomm] at hbr
    have : α h • toMat x = 0 := hbr.symm
    rcases smul_eq_zero.mp this with h0 | h0
    · exact h0
    · exact absurd h0 hM0
  obtain ⟨i, j, hij, hxij⟩ := hex
  rw [root_eq_entry_diff hroot hxij direction, toMat_direction]
  fin_cases i <;> fin_cases j <;> simp_all [dirMat] <;> norm_num

def weight : Module.Dual ℂ H.{u} where
  toFun h := toMat h.1 0 0
  map_add' h₁ h₂ := by simp
  map_smul' c h := by simp

def Uρ : Enveloping (Complexification su21U.{u}) →ₐ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  UniversalEnvelopingAlgebra.lift ℂ toMat

@[simp] lemma Uρ_ι (x : Complexification su21U.{u}) :
    Uρ (UniversalEnvelopingAlgebra.ι ℂ x) = toMat x :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ toMat x

structure StdRep where
  val : Fin 3 → ℂ

lemma StdRep.ext {u v : StdRep} (h : u.val = v.val) : u = v := by
  cases u; cases v; congr

instance : AddCommGroup StdRep where
  add u v := ⟨u.val + v.val⟩
  zero := ⟨0⟩
  neg u := ⟨-u.val⟩
  nsmul n u := ⟨n • u.val⟩
  zsmul n u := ⟨n • u.val⟩
  add_assoc u v w := StdRep.ext (add_assoc _ _ _)
  zero_add u := StdRep.ext (zero_add _)
  add_zero u := StdRep.ext (add_zero _)
  neg_add_cancel u := StdRep.ext (neg_add_cancel _)
  add_comm u v := StdRep.ext (add_comm _ _)
  nsmul_zero u := StdRep.ext (zero_nsmul _)
  nsmul_succ n u := StdRep.ext (succ_nsmul _ _)
  zsmul_zero' u := StdRep.ext (zero_zsmul _)
  zsmul_succ' n u := StdRep.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' n u := StdRep.ext (SubNegMonoid.zsmul_neg' _ _)

instance : Module ℂ StdRep where
  smul c u := ⟨c • u.val⟩
  one_smul u := StdRep.ext (one_smul _ _)
  mul_smul c d u := StdRep.ext (mul_smul _ _ _)
  smul_zero c := StdRep.ext (smul_zero _)
  smul_add c u v := StdRep.ext (smul_add _ _ _)
  add_smul c d u := StdRep.ext (add_smul _ _ _)
  zero_smul u := StdRep.ext (zero_smul _ _)

instance : Module (Enveloping (Complexification su21U.{u})) StdRep where
  smul a u := ⟨(Uρ a).mulVec u.val⟩
  one_smul u := StdRep.ext (by change (Uρ 1).mulVec u.val = u.val; simp)
  mul_smul a b u := StdRep.ext (by
    change (Uρ (a * b)).mulVec u.val = (Uρ a).mulVec ((Uρ b).mulVec u.val)
    simp [Matrix.mulVec_mulVec])
  smul_zero a := StdRep.ext (by change (Uρ a).mulVec 0 = 0; simp)
  smul_add a u v := StdRep.ext (by
    change (Uρ a).mulVec (u.val + v.val) = (Uρ a).mulVec u.val + (Uρ a).mulVec v.val
    simp [Matrix.mulVec_add])
  add_smul a b u := StdRep.ext (by
    change (Uρ (a + b)).mulVec u.val = (Uρ a).mulVec u.val + (Uρ b).mulVec u.val
    simp [Matrix.add_mulVec])
  zero_smul u := StdRep.ext (by change (Uρ 0).mulVec u.val = 0; simp)

instance : IsScalarTower ℂ (Enveloping (Complexification su21U.{u})) StdRep where
  smul_assoc c a u := StdRep.ext (by
    change (Uρ (c • a)).mulVec u.val = c • (Uρ a).mulVec u.val
    rw [map_smul, Matrix.smul_mulVec])

@[simp] lemma StdRep.val_zero : (0 : StdRep).val = 0 := rfl
@[simp] lemma StdRep.val_add (u v : StdRep) : (u + v).val = u.val + v.val := rfl
@[simp] lemma StdRep.val_neg (u : StdRep) : (-u).val = -u.val := rfl
@[simp] lemma StdRep.val_smul (c : ℂ) (u : StdRep) : (c • u).val = c • u.val := rfl

def stdRepEquiv : StdRep ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun := StdRep.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := StdRep.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : FiniteDimensional ℂ StdRep :=
  Module.Finite.equiv stdRepEquiv.symm

def v0 : StdRep := ⟨![1, 0, 0]⟩

def evMap :
    Enveloping (Complexification su21U.{u}) →ₗ[Enveloping (Complexification su21U.{u})] StdRep where
  toFun u := u • v0
  map_add' u v := add_smul u v v0
  map_smul' a u := mul_smul a u v0

lemma posRoot_kills_v0 {x : Complexification su21U.{u}}
    (hx : x ∈ positiveRootVectors H.{u} direction.{u}) :
    (toMat x).mulVec ![1, 0, 0] = 0 := by
  obtain ⟨α, hpos, hroot⟩ := hx
  ext i
  have hcol0 : toMat x i 0 = 0 := by
    by_contra hne
    have hα := root_eq_entry_diff hroot hne direction
    rw [toMat_direction] at hα
    rw [hα] at hpos
    fin_cases i <;> simp [dirMat] at hpos <;> linarith
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hcol0]

lemma vermaRelations_le_ker_evMap :
    vermaRelations H.{u} direction.{u} weight.{u} ≤ LinearMap.ker evMap.{u} := by
  rw [vermaRelations, Submodule.span_le]
  rintro u (⟨x, hx, rfl⟩ | ⟨h, rfl⟩)
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, evMap, LinearMap.coe_mk, AddHom.coe_mk]
    apply StdRep.ext
    change (Uρ (UniversalEnvelopingAlgebra.ι ℂ x)).mulVec ![1, 0, 0] = 0
    rw [Uρ_ι]
    exact posRoot_kills_v0 hx
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, evMap, LinearMap.coe_mk, AddHom.coe_mk]
    apply StdRep.ext
    change (Uρ (UniversalEnvelopingAlgebra.ι ℂ (h : Complexification su21U.{u}) -
      algebraMap ℂ _ (weight h))).mulVec ![1, 0, 0] = 0
    rw [map_sub, Uρ_ι, AlgHom.commutes]
    have hdiag := (mem_H_iff h.1).mp h.2
    ext i
    fin_cases i <;>
      simp [weight, Matrix.sub_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Algebra.algebraMap_eq_smul_one, hdiag]

def Φ : Verma H.{u} direction.{u} weight.{u} →ₗ[Enveloping (Complexification su21U.{u})] StdRep :=
  Submodule.liftQ (vermaRelations H.{u} direction.{u} weight.{u}) evMap.{u}
    vermaRelations_le_ker_evMap

@[simp] lemma Φ_mk (u : Enveloping (Complexification su21U.{u})) :
    Φ.{u} (Submodule.Quotient.mk u) = u • v0 := rfl

lemma Φ_smul_complex (a : ℂ) (x : Verma H.{u} direction.{u} weight.{u}) :
    Φ.{u} (a • x) = a • Φ.{u} x :=
  (Φ.{u}.restrictScalars ℂ).map_smul a x

def N : Submodule (Enveloping (Complexification su21U.{u}))
    (Verma H.{u} direction.{u} weight.{u}) :=
  LinearMap.ker Φ.{u}

def E (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun r c => if r = i ∧ c = j then 1 else 0

lemma E_trace {i j : Fin 3} (hij : i ≠ j) : (E i j).trace = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [E, Matrix.trace, Fin.sum_univ_three]

lemma toMat_fromMat_E {i j : Fin 3} (hij : i ≠ j) :
    toMat (fromMat.{u} (E i j)) = E i j :=
  toMat_fromMat (E i j) (E_trace hij)

lemma E_mulVec_apply (i j : Fin 3) (v : Fin 3 → ℂ) (r : Fin 3) :
    (E i j).mulVec v r = if r = i then v j else 0 := by
  simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases r <;> simp

lemma stdRep_simple (S : Submodule (Enveloping (Complexification su21U.{u})) StdRep)
    (hS : S ≠ ⊥) : S = ⊤ := by
  have hsmul : ∀ (c : ℂ) (x : StdRep), x ∈ S → c • x ∈ S := fun c x hx => by
    have h1 : (algebraMap ℂ (Enveloping (Complexification su21U.{u})) c) • x ∈ S :=
      S.smul_mem _ hx
    have h2 : (algebraMap ℂ (Enveloping (Complexification su21U.{u})) c) • x = c • x := by
      apply StdRep.ext
      change (Uρ (algebraMap ℂ _ c)).mulVec x.val = c • x.val
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    rwa [h2] at h1
  rw [eq_top_iff]
  have ⟨w, hwS, hw0⟩ : ∃ w ∈ S, w ≠ 0 := by
    by_contra h
    push_neg at h
    apply hS
    rw [eq_bot_iff]
    intro w hw
    exact h w hw
  have ⟨j, hj⟩ : ∃ j : Fin 3, w.val j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hw0 (StdRep.ext (funext h))
  have hbasis : ∀ i : Fin 3, StdRep.mk (Pi.single i (1 : ℂ)) ∈ S := by
    intro i
    by_cases hij : i = j
    · subst hij
      have ⟨k, hki⟩ : ∃ k : Fin 3, k ≠ i := by
        fin_cases i
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      have h1 : (UniversalEnvelopingAlgebra.ι ℂ (fromMat.{u} (E k i))) • w ∈ S :=
        S.smul_mem _ hwS
      have h2 : (UniversalEnvelopingAlgebra.ι ℂ (fromMat.{u} (E i k))) •
          ((UniversalEnvelopingAlgebra.ι ℂ (fromMat.{u} (E k i))) • w) ∈ S :=
        S.smul_mem _ h1
      have h3 : (w.val i)⁻¹ • ((UniversalEnvelopingAlgebra.ι ℂ (fromMat.{u} (E i k))) •
          ((UniversalEnvelopingAlgebra.ι ℂ (fromMat.{u} (E k i))) • w)) ∈ S :=
        hsmul _ _ h2
      have heq : (w.val i)⁻¹ • ((UniversalEnvelopingAlgebra.ι ℂ (fromMat.{u} (E i k))) •
          ((UniversalEnvelopingAlgebra.ι ℂ (fromMat.{u} (E k i))) • w)) =
          StdRep.mk (Pi.single i 1) := by
        apply StdRep.ext
        ext r
        change (w.val i)⁻¹ * ((Uρ (UniversalEnvelopingAlgebra.ι ℂ (fromMat.{u} (E i k)))).mulVec
          ((Uρ (UniversalEnvelopingAlgebra.ι ℂ (fromMat.{u} (E k i)))).mulVec w.val) r) =
          (Pi.single i (1 : ℂ) : Fin 3 → ℂ) r
        rw [Uρ_ι, Uρ_ι, toMat_fromMat_E hki.symm, toMat_fromMat_E hki,
          E_mulVec_apply, E_mulVec_apply]
        by_cases hri : r = i
        · subst hri; simp [hj]
        · simp [hri, Pi.single_eq_of_ne]
      rw [← heq]
      exact h3
    · have h1 : (UniversalEnvelopingAlgebra.ι ℂ (fromMat.{u} (E i j))) • w ∈ S :=
        S.smul_mem _ hwS
      have h2 : (w.val j)⁻¹ • ((UniversalEnvelopingAlgebra.ι ℂ (fromMat.{u} (E i j))) • w) ∈ S :=
        hsmul _ _ h1
      have heq : (w.val j)⁻¹ • ((UniversalEnvelopingAlgebra.ι ℂ (fromMat.{u} (E i j))) • w) =
          StdRep.mk (Pi.single i 1) := by
        apply StdRep.ext
        ext r
        change (w.val j)⁻¹ * ((Uρ (UniversalEnvelopingAlgebra.ι ℂ (fromMat.{u} (E i j)))).mulVec
          w.val r) = (Pi.single i (1 : ℂ) : Fin 3 → ℂ) r
        rw [Uρ_ι, toMat_fromMat_E hij, E_mulVec_apply]
        by_cases hri : r = i
        · subst hri; simp [hj]
        · simp [hri, Pi.single_eq_of_ne]
      rw [← heq]
      exact h2
  intro u _
  have hu : u = u.val 0 • StdRep.mk (Pi.single 0 1) +
      u.val 1 • StdRep.mk (Pi.single 1 1) +
      u.val 2 • StdRep.mk (Pi.single 2 1) := by
    apply StdRep.ext
    ext r
    fin_cases r <;> simp
  rw [hu]
  exact S.add_mem (S.add_mem (hsmul _ _ (hbasis 0)) (hsmul _ _ (hbasis 1)))
    (hsmul _ _ (hbasis 2))

lemma Φ_surjective : Function.Surjective Φ.{u} := by
  have hne : LinearMap.range Φ.{u} ≠ ⊥ := by
    intro hbot
    have h0 : Φ.{u} (Submodule.Quotient.mk 1) = 0 := by
      have : Φ.{u} (Submodule.Quotient.mk 1) ∈ LinearMap.range Φ.{u} := ⟨_, rfl⟩
      rw [hbot, Submodule.mem_bot] at this
      exact this
    have : v0 = 0 := by simpa [Φ_mk] using h0
    have := congr_arg (fun u : StdRep => u.val 0) this
    simp [v0] at this
  have htop := stdRep_simple (LinearMap.range Φ.{u}) hne
  intro u
  have : u ∈ LinearMap.range Φ.{u} := by rw [htop]; trivial
  exact this

lemma N_isCoatom : IsCoatom N.{u} := by
  refine ⟨?_, ?_⟩
  · intro htop
    have : Φ.{u} (Submodule.Quotient.mk 1) = 0 := by
      have : (Submodule.Quotient.mk 1 : Verma H.{u} direction.{u} weight.{u}) ∈ N.{u} := by
        rw [htop]; trivial
      exact this
    have : v0 = 0 := by simpa [Φ_mk] using this
    have := congr_arg (fun u : StdRep => u.val 0) this
    simp [v0] at this
  · intro M hNM
    have hne : M.map Φ.{u} ≠ ⊥ := by
      intro hbot
      apply hNM.not_ge
      intro x hx
      have : Φ.{u} x ∈ M.map Φ.{u} := ⟨x, hx, rfl⟩
      rw [hbot, Submodule.mem_bot] at this
      exact this
    have htop := stdRep_simple (M.map Φ.{u}) hne
    rw [eq_top_iff]
    intro x _
    have hx : Φ.{u} x ∈ M.map Φ.{u} := by rw [htop]; trivial
    obtain ⟨y, hyM, hyx⟩ := hx
    have hdiff : x - y ∈ N.{u} := by
      change Φ.{u} (x - y) = 0
      rw [map_sub, hyx, sub_self]
    have : x = (x - y) + y := by abel
    rw [this]
    exact M.add_mem (hNM.le hdiff) hyM

instance : FiniteDimensional ℂ (Verma H.{u} direction.{u} weight.{u} ⧸ N.{u}) := by
  let e1 : (Verma H.{u} direction.{u} weight.{u} ⧸ N.{u}) ≃ₗ[Enveloping (Complexification su21U.{u})] StdRep :=
    LinearMap.quotKerEquivOfSurjective Φ.{u} Φ_surjective
  let e2 : (Verma H.{u} direction.{u} weight.{u} ⧸ N.{u}) ≃ₗ[ℂ] StdRep :=
    e1.restrictScalars ℂ
  exact Module.Finite.equiv e2.symm

def negBasis : Fin 3 → Complexification su21U.{u} :=
  ![fromMat (E 2 1), fromMat (E 1 0), fromMat (E 2 0)]

lemma negBasis_linearIndependent : LinearIndependent ℂ negBasis.{u} := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hM := congr_arg toMat hg
  have h0 : toMat (negBasis.{u} 0) = E 2 1 := toMat_fromMat_E (by decide)
  have h1 : toMat (negBasis.{u} 1) = E 1 0 := toMat_fromMat_E (by decide)
  have h2 : toMat (negBasis.{u} 2) = E 2 0 := toMat_fromMat_E (by decide)
  simp only [map_sum, map_smul, map_zero, Fin.sum_univ_three] at hM
  fin_cases i
  · have := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 2 1) hM
    simpa [E, h0, h1, h2] using this
  · have := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 1 0) hM
    simpa [E, h0, h1, h2] using this
  · have := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 2 0) hM
    simpa [E, h0, h1, h2] using this

def rootFunctional (i j : Fin 3) : Module.Dual ℂ H.{u} where
  toFun h := toMat h.1 i i - toMat h.1 j j
  map_add' h₁ h₂ := by simp; ring
  map_smul' c h := by simp; ring

lemma E_inRootSpace {i j : Fin 3} (hij : i ≠ j) :
    InRootSpace H.{u} (rootFunctional i j) (fromMat.{u} (E i j)) := by
  intro h
  apply toMat_injective
  rw [toMat.map_lie, map_smul, toMat_fromMat_E hij]
  have hdiag := (mem_H_iff h.1).mp h.2
  ext r c
  change (toMat h.1 * E i j - E i j * toMat h.1) r c =
    (toMat h.1 i i - toMat h.1 j j) * E i j r c
  simp only [Matrix.sub_apply, Matrix.mul_apply, E, Matrix.of_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;> simp [hdiag] <;> ring

lemma negBasis_root_vectors (i : Fin 3) :
    negBasis.{u} i ∈ positiveRootVectors H.{u} (-direction.{u}) := by
  fin_cases i
  · refine ⟨rootFunctional 2 1, ?_, E_inRootSpace (by decide)⟩
    simp [rootFunctional, dirMat]
  · refine ⟨rootFunctional 1 0, ?_, E_inRootSpace (by decide)⟩
    simp [rootFunctional, dirMat]
  · refine ⟨rootFunctional 2 0, ?_, E_inRootSpace (by decide)⟩
    simp [rootFunctional, dirMat]

lemma negBasis_span_eq :
    Submodule.span ℂ (Set.range negBasis.{u}) =
      Submodule.span ℂ (positiveRootVectors H.{u} (-direction.{u})) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span (negBasis_root_vectors i)
  · rw [Submodule.span_le]
    intro x ⟨α, hpos, hroot⟩
    have hzero : ∀ i j : Fin 3, ¬((i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0)) →
        toMat x i j = 0 := by
      intro i j hnot
      by_contra hne
      have hα := root_eq_entry_diff hroot hne (-direction)
      rw [toMat_neg_direction] at hα
      rw [hα] at hpos
      fin_cases i <;> fin_cases j <;> simp_all [dirMat] <;> linarith
    have hx : x = toMat x 2 1 • negBasis.{u} 0 + toMat x 1 0 • negBasis.{u} 1 +
        toMat x 2 0 • negBasis.{u} 2 := by
      apply toMat_injective
      have h0 : toMat (negBasis.{u} 0) = E 2 1 := toMat_fromMat_E (by decide)
      have h1 : toMat (negBasis.{u} 1) = E 1 0 := toMat_fromMat_E (by decide)
      have h2 : toMat (negBasis.{u} 2) = E 2 0 := toMat_fromMat_E (by decide)
      simp only [map_add, map_smul, h0, h1, h2]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E, hzero]
    rw [hx]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)

lemma inv_negBasis_0 :
    DU.{u}.involution.toLinearEquiv.toLinearMap.baseChange ℂ (negBasis.{u} 0) = -negBasis.{u} 0 := by
  apply toMat_injective
  rw [toMat_baseChange_involution, map_neg]
  simp only [negBasis, Matrix.cons_val_zero, toMat_fromMat_E (by decide : (2 : Fin 3) ≠ 1)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, E, Matrix.mul_apply, Fin.sum_univ_three]

lemma inv_negBasis_1 :
    DU.{u}.involution.toLinearEquiv.toLinearMap.baseChange ℂ (negBasis.{u} 1) = -negBasis.{u} 1 := by
  apply toMat_injective
  rw [toMat_baseChange_involution, map_neg]
  have h1 : toMat (negBasis.{u} 1) = E 1 0 := toMat_fromMat_E (by decide)
  rw [h1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, E, Matrix.mul_apply, Fin.sum_univ_three]

lemma inv_negBasis_2 :
    DU.{u}.involution.toLinearEquiv.toLinearMap.baseChange ℂ (negBasis.{u} 2) ≠ -negBasis.{u} 2 := by
  intro h
  have hM := congr_arg (fun y => toMat y 2 0) h
  rw [toMat_baseChange_involution, map_neg] at hM
  have h2 : toMat (negBasis.{u} 2) = E 2 0 := toMat_fromMat_E (by decide)
  rw [h2] at hM
  simp [J, E, Matrix.mul_apply, Fin.sum_univ_three] at hM
  norm_num at hM

def m1 : Fin 3 → ℕ := ![1, 1, 0]
def m2 : Fin 3 → ℕ := ![0, 0, 1]

lemma m1_ne_m2 : m1 ≠ m2 := by
  intro h
  have := congr_fun h 0
  simp [m1, m2] at this

lemma noncompactDegree_m1 : noncompactDegree DU.{u} negBasis.{u} m1 = 2 := by
  simp [noncompactDegree, Fin.sum_univ_three, inv_negBasis_0, inv_negBasis_1, inv_negBasis_2, m1]

lemma noncompactDegree_m2 : noncompactDegree DU.{u} negBasis.{u} m2 = 0 := by
  simp [noncompactDegree, Fin.sum_univ_three, inv_negBasis_0, inv_negBasis_1, inv_negBasis_2, m2]

lemma Φ_pbw_m1 :
    Φ.{u} (Submodule.Quotient.mk (pbwMonomial negBasis.{u} m1)) = ⟨![0, 0, 1]⟩ := by
  rw [Φ_mk]
  apply StdRep.ext
  change (Uρ (pbwMonomial negBasis.{u} m1)).mulVec ![1, 0, 0] = ![0, 0, 1]
  have hpbw : pbwMonomial negBasis.{u} m1 =
      UniversalEnvelopingAlgebra.ι ℂ (negBasis.{u} 0) *
        UniversalEnvelopingAlgebra.ι ℂ (negBasis.{u} 1) := by
    simp [pbwMonomial, m1, List.ofFn_succ]
  rw [hpbw, map_mul, Uρ_ι, Uρ_ι]
  have h0 : toMat (negBasis.{u} 0) = E 2 1 := toMat_fromMat_E (by decide)
  have h1 : toMat (negBasis.{u} 1) = E 1 0 := toMat_fromMat_E (by decide)
  rw [h0, h1]
  ext i
  fin_cases i <;> simp [E, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]

lemma Φ_pbw_m2 :
    Φ.{u} (Submodule.Quotient.mk (pbwMonomial negBasis.{u} m2)) = ⟨![0, 0, 1]⟩ := by
  rw [Φ_mk]
  apply StdRep.ext
  change (Uρ (pbwMonomial negBasis.{u} m2)).mulVec ![1, 0, 0] = ![0, 0, 1]
  have hpbw : pbwMonomial negBasis.{u} m2 = UniversalEnvelopingAlgebra.ι ℂ (negBasis.{u} 2) := by
    simp [pbwMonomial, m2, List.ofFn_succ]
  rw [hpbw, Uρ_ι]
  have h2 : toMat (negBasis.{u} 2) = E 2 0 := toMat_fromMat_E (by decide)
  rw [h2]
  ext i
  fin_cases i <;> simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

def cEx : (Fin 3 → ℕ) →₀ ℂ :=
  Finsupp.single m1 1 - Finsupp.single m2 1

lemma cEx_sum {M : Type*} [AddCommGroup M] [Module ℂ M] (f : (Fin 3 → ℕ) → ℂ → M)
    (hf0 : ∀ m, f m 0 = 0)
    (hfadd : ∀ m a b, f m (a + b) = f m a + f m b) :
    cEx.sum f = f m1 1 + f m2 (-1) := by
  have hc : cEx = Finsupp.single m1 1 + Finsupp.single m2 (-1) := by
    rw [cEx, sub_eq_add_neg, Finsupp.single_neg]
  rw [hc, Finsupp.sum_add_index' hf0 hfadd]
  rw [Finsupp.sum_single_index (hf0 m1), Finsupp.sum_single_index (hf0 m2)]

end

end OMA.P_mo_204339

open OMA.P_mo_204339

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204339.main) := by
  intro hmain
  have hres := hmain (G := su21U) DU hCompact direction direction_regular weight N N_isCoatom
    inferInstance 3 negBasis negBasis_linearIndependent negBasis_span_eq negBasis_root_vectors
    (2 : ℝ) (by norm_num) cEx
  have hmem : cEx.sum (fun m a => (a • Submodule.Quotient.mk (pbwMonomial negBasis m) :
      Verma H direction weight)) ∈ N := by
    rw [cEx_sum (f := fun m a => (a • Submodule.Quotient.mk (pbwMonomial negBasis m) :
      Verma H direction weight)) (fun _ => zero_smul _ _) (fun _ a b => add_smul a b _)]
    change Φ ((1 : ℂ) • Submodule.Quotient.mk (pbwMonomial negBasis m1) +
      (-1 : ℂ) • Submodule.Quotient.mk (pbwMonomial negBasis m2)) = 0
    rw [map_add, Φ_smul_complex, Φ_smul_complex, Φ_pbw_m1, Φ_pbw_m2]
    apply StdRep.ext
    ext i
    fin_cases i <;> simp
  have hnot : cEx.sum (fun m a => ((a * ((2 : ℝ) : ℂ) ^ noncompactDegree DU negBasis m) •
      Submodule.Quotient.mk (pbwMonomial negBasis m) : Verma H direction weight)) ∈ N :=
    hres hmem
  rw [cEx_sum (f := fun m a => ((a * ((2 : ℝ) : ℂ) ^ noncompactDegree DU negBasis m) •
      Submodule.Quotient.mk (pbwMonomial negBasis m) : Verma H direction weight))
    (fun _ => by simp) (fun _ a b => by rw [add_mul, add_smul])] at hnot
  have h0 : Φ (((1 : ℂ) * ((2 : ℝ) : ℂ) ^ noncompactDegree DU negBasis m1) •
      Submodule.Quotient.mk (pbwMonomial negBasis m1) +
      ((-1 : ℂ) * ((2 : ℝ) : ℂ) ^ noncompactDegree DU negBasis m2) •
      Submodule.Quotient.mk (pbwMonomial negBasis m2)) = 0 := hnot
  rw [map_add, Φ_smul_complex, Φ_smul_complex, Φ_pbw_m1, Φ_pbw_m2,
    noncompactDegree_m1, noncompactDegree_m2] at h0
  have h2 := congr_arg (fun u : StdRep => u.val 2) h0
  simp at h2
  norm_num at h2
