import OMAStatements.S_mo_495981
import Mathlib

open OMA.S_mo_495981

/-!
Counterexample: over the field `ZMod 5` (characteristic 5), the 5-dimensional Lie algebra
`sl₂ ⋉ K²` (basis `h, e, f, v₁, v₂`; `K²` the standard representation of `sl₂`) is perfect,
hence not solvable, while its Killing form is `5 · (2 h*h* + e*f* + f*e*) = 0`.
-/

namespace OMA.P_mo_495981


instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

def L5 : Type := Fin 5 → ZMod 5

instance : AddCommGroup L5 := inferInstanceAs (AddCommGroup (Fin 5 → ZMod 5))
instance : Module (ZMod 5) L5 := inferInstanceAs (Module (ZMod 5) (Fin 5 → ZMod 5))
instance : FiniteDimensional (ZMod 5) L5 :=
  inferInstanceAs (FiniteDimensional (ZMod 5) (Fin 5 → ZMod 5))

def br (x y : L5) : L5 :=
  ![x 1 * y 2 - x 2 * y 1, 2 * (x 0 * y 1 - x 1 * y 0), -2 * (x 0 * y 2 - x 2 * y 0),
    (x 0 * y 3 - x 3 * y 0) + (x 1 * y 4 - x 4 * y 1),
    -(x 0 * y 4 - x 4 * y 0) + (x 2 * y 3 - x 3 * y 2)]

instance : Bracket L5 L5 := ⟨br⟩

lemma l5_add_apply (x y : L5) (i : Fin 5) : (x + y) i = x i + y i := rfl
lemma l5_smul_apply (c : ZMod 5) (x : L5) (i : Fin 5) : (c • x) i = c * x i := rfl
lemma l5_zero_apply (i : Fin 5) : (0 : L5) i = 0 := rfl
lemma br_def (x y : L5) : ⁅x, y⁆ = br x y := rfl

instance : LieRing L5 where
  add_lie x y z := by
    funext i; rw [br_def, br_def, br_def, l5_add_apply]; fin_cases i <;> simp [br, l5_add_apply] <;> ring
  lie_add x y z := by
    funext i; rw [br_def, br_def, br_def, l5_add_apply]; fin_cases i <;> simp [br, l5_add_apply] <;> ring
  lie_self x := by
    funext i; rw [br_def, l5_zero_apply]; fin_cases i <;> simp [br, mul_comm]
  leibniz_lie x y z := by
    funext i; simp only [br_def, l5_add_apply]; fin_cases i <;> simp [br] <;> ring

instance : LieAlgebra (ZMod 5) L5 where
  lie_smul c x y := by
    funext i; simp only [br_def, l5_smul_apply]; fin_cases i <;> simp [br, l5_smul_apply] <;> ring


lemma l5_smul_apply2 (c : ZMod 5) (x : L5) (i : Fin 5) : (c • x) i = c * x i := rfl

instance : Nontrivial L5 := inferInstanceAs (Nontrivial (Fin 5 → ZMod 5))

noncomputable def b5 : Module.Basis (Fin 5) (ZMod 5) L5 := Pi.basisFun (ZMod 5) (Fin 5)

lemma b5_apply (i : Fin 5) : b5 i = Pi.single i 1 :=
  Pi.basisFun_apply (ZMod 5) (Fin 5) i

lemma b5_repr (x : L5) (i : Fin 5) : b5.repr x i = x i :=
  Pi.basisFun_repr (ZMod 5) (Fin 5) x i

lemma ad_ad (x y z : L5) :
    (LieAlgebra.ad (ZMod 5) L5 x ∘ₗ LieAlgebra.ad (ZMod 5) L5 y) z = br x (br y z) := rfl

lemma tm (x y : L5) (i j : Fin 5) :
    LinearMap.toMatrix b5 b5 (LieAlgebra.ad (ZMod 5) L5 x ∘ₗ LieAlgebra.ad (ZMod 5) L5 y) i j =
      br x (br y (Pi.single j 1)) i := by
  rw [LinearMap.toMatrix_apply, b5_repr, b5_apply]; rfl

lemma h5 : (5 : ZMod 5) = 0 := by decide

lemma kill_zero : killingForm (ZMod 5) L5 = 0 := by
  ext x y
  rw [LinearMap.zero_apply, LinearMap.zero_apply, killingForm_apply_apply, LinearMap.trace_eq_matrix_trace (ZMod 5) b5]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_five, tm]
  simp [br]
  linear_combination (2 * x 0 * y 0 + x 1 * y 2 + x 2 * y 1) * h5

def vec5 (a b c d e : ZMod 5) : L5 := ![a, b, c, d, e]

def eh : L5 := ![1, 0, 0, 0, 0]
def ee : L5 := ![0, 1, 0, 0, 0]
def ef : L5 := ![0, 0, 1, 0, 0]
def ev1 : L5 := ![0, 0, 0, 1, 0]
def ev2 : L5 := ![0, 0, 0, 0, 1]

lemma perfect : LieAlgebra.derivedSeries (ZMod 5) L5 1 = ⊤ := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero, eq_top_iff]
  intro x _
  have hx : x = ⁅ee, vec5 0 0 (x 0) 0 0⁆ + ⁅eh, vec5 0 (3 * x 1) 0 0 0⁆ +
      ⁅eh, vec5 0 0 (-3 * x 2) 0 0⁆ + ⁅eh, vec5 0 0 0 (x 3) 0⁆ +
      ⁅eh, vec5 0 0 0 0 (-x 4)⁆ := by
    funext i
    simp only [br_def, l5_add_apply]
    fin_cases i <;> simp [br, vec5, eh, ee] <;>
      first | ring1 | linear_combination (-x 1) * h5 | linear_combination (-x 2) * h5
  rw [hx]
  refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_ <;>
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

lemma not_solv : ¬ LieAlgebra.IsSolvable L5 := by
  intro hs
  obtain ⟨k, hk⟩ := (LieAlgebra.isSolvable_iff (ZMod 5) L5).mp hs
  rw [LieIdeal.derivedSeries_eq_top k perfect] at hk
  exact top_ne_bot hk

end OMA.P_mo_495981

open OMA.P_mo_495981 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495981.main) := by
  intro h
  exact not_solv (h (ZMod 5) (by rw [ZMod.ringChar_zmod_n]; norm_num)
    (by rw [ZMod.ringChar_zmod_n]; norm_num) (by rw [ZMod.ringChar_zmod_n]; norm_num) L5 kill_zero)
