import OMAStatements.S_mo_495981
import Mathlib

namespace OMA.P_mo_495981

instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The Witt algebra W(1) over the field with 5 elements, basis e_{-1}, ..., e_3 at indices
0, ..., 4, with bracket [e_i, e_j] = (j - i) e_{i+j}. -/
def W5 : Type := Fin 5 → ZMod 5

instance : AddCommGroup W5 := inferInstanceAs (AddCommGroup (Fin 5 → ZMod 5))

instance : Module (ZMod 5) W5 := inferInstanceAs (Module (ZMod 5) (Fin 5 → ZMod 5))

instance : FiniteDimensional (ZMod 5) W5 :=
  inferInstanceAs (FiniteDimensional (ZMod 5) (Fin 5 → ZMod 5))

/-- The bracket in coordinates. -/
def br (x y : Fin 5 → ZMod 5) : Fin 5 → ZMod 5 :=
  ![x 0 * y 1 - x 1 * y 0,
    2 * (x 0 * y 2 - x 2 * y 0),
    3 * (x 0 * y 3 - x 3 * y 0) + (x 1 * y 2 - x 2 * y 1),
    4 * (x 0 * y 4 - x 4 * y 0) + 2 * (x 1 * y 3 - x 3 * y 1),
    3 * (x 1 * y 4 - x 4 * y 1) + (x 2 * y 3 - x 3 * y 2)]

lemma h5 : (5 : ZMod 5) = 0 := by decide

lemma br_add_left (x y z : Fin 5 → ZMod 5) : br (x + y) z = br x z + br y z := by
  funext i; fin_cases i <;> simp [br] <;> ring

lemma br_add_right (x y z : Fin 5 → ZMod 5) : br x (y + z) = br x y + br x z := by
  funext i; fin_cases i <;> simp [br] <;> ring

lemma br_self (x : Fin 5 → ZMod 5) : br x x = 0 := by
  funext i; fin_cases i <;> simp [br, mul_comm]

lemma br_leibniz (x y z : Fin 5 → ZMod 5) :
    br x (br y z) = br (br x y) z + br y (br x z) := by
  funext i
  fin_cases i
  · simp [br]; ring
  · simp [br]; ring
  · simp [br]; ring
  · simp [br]; ring
  · simp [br]
    linear_combination ((-2) * x 4 * y 0 * z 2 + 2 * x 4 * y 2 * z 0 + 2 * x 2 * y 0 * z 4
      + (-2) * x 2 * y 4 * z 0 + (-2) * x 0 * y 2 * z 4 + 2 * x 0 * y 4 * z 2) * h5

lemma br_smul (t : ZMod 5) (x y : Fin 5 → ZMod 5) : br x (t • y) = t • br x y := by
  funext i; fin_cases i <;> simp [br] <;> ring

instance : LieRing W5 where
  bracket := br
  add_lie x y z := br_add_left x y z
  lie_add x y z := br_add_right x y z
  lie_self x := br_self x
  leibniz_lie x y z := br_leibniz x y z

instance : LieAlgebra (ZMod 5) W5 where
  lie_smul t x y := br_smul t x y

lemma bracket_eq (x y : W5) : ⁅x, y⁆ = br x y := rfl

/-- The standard basis of `W5`. -/
noncomputable def b5 : Module.Basis (Fin 5) (ZMod 5) W5 := Pi.basisFun (ZMod 5) (Fin 5)

lemma diag_eq (x y : W5) (i : Fin 5) :
    LinearMap.toMatrix b5 b5 (LieModule.toEnd (ZMod 5) W5 W5 x ∘ₗ LieModule.toEnd (ZMod 5) W5 W5 y) i i
      = br x (br y (Pi.single i 1)) i := by
  rw [LinearMap.toMatrix_apply]
  change (Pi.basisFun (ZMod 5) (Fin 5)).repr
    (br x (br y ((Pi.basisFun (ZMod 5) (Fin 5)) i))) i = _
  rw [Pi.basisFun_repr, Pi.basisFun_apply]

lemma killing_zero : killingForm (ZMod 5) W5 = 0 := by
  ext x y
  rw [LieModule.traceForm_apply_apply, LinearMap.trace_eq_matrix_trace (ZMod 5) b5]
  rw [Matrix.trace]
  simp only [Matrix.diag, diag_eq]
  rw [Fin.sum_univ_five]
  simp [br]
  linear_combination (3 * x 1 * y 1) * h5

/-- View a coordinate vector as an element of `W5`. -/
def mk (v : Fin 5 → ZMod 5) : W5 := v

lemma decomp (x : Fin 5 → ZMod 5) :
    x = br (Pi.single 0 1) ![0, x 0, 3 * x 1, 2 * x 2, 4 * x 3]
      + br (Pi.single 1 1) ![0, 0, 0, 0, 2 * x 4] := by
  funext i
  fin_cases i
  · simp [br]
  · simp [br]; linear_combination (-x 1) * h5
  · simp [br]; linear_combination (-x 2) * h5
  · simp [br]; linear_combination (-3 * x 3) * h5
  · simp [br]; linear_combination (-x 4) * h5

/-- The Witt algebra is perfect. -/
lemma top_le : (⊤ : LieIdeal (ZMod 5) W5) ≤ ⁅(⊤ : LieIdeal (ZMod 5) W5), ⊤⁆ := by
  intro x _
  have hx : x = ⁅mk (Pi.single 0 1), mk ![0, x 0, 3 * x 1, 2 * x 2, 4 * x 3]⁆
      + ⁅mk (Pi.single 1 1), mk ![0, 0, 0, 0, 2 * x 4]⁆ := decomp x
  rw [hx]
  exact add_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))
    (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))

lemma e0_ne : mk (Pi.single 0 1) ≠ 0 := by
  intro h
  have : (Pi.single 0 1 : Fin 5 → ZMod 5) 0 = (0 : Fin 5 → ZMod 5) 0 := congrFun h 0
  simp at this

lemma ds_top (k : ℕ) : LieAlgebra.derivedSeries (ZMod 5) W5 k = ⊤ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      ← LieAlgebra.derivedSeries_def, ih]
    exact le_antisymm le_top top_le

end OMA.P_mo_495981

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495981.main) := by
  intro h
  have hs := h 5 (by norm_num) (by norm_num) (by norm_num) (ZMod 5) OMA.P_mo_495981.W5
    OMA.P_mo_495981.killing_zero
  obtain ⟨k, hk⟩ := (LieAlgebra.isSolvable_iff (ZMod 5) OMA.P_mo_495981.W5).mp hs
  rw [OMA.P_mo_495981.ds_top] at hk
  have hmem : OMA.P_mo_495981.mk (Pi.single 0 1) ∈ (⊤ : LieIdeal (ZMod 5) OMA.P_mo_495981.W5) :=
    LieSubmodule.mem_top _
  rw [hk, LieSubmodule.mem_bot] at hmem
  exact OMA.P_mo_495981.e0_ne hmem
