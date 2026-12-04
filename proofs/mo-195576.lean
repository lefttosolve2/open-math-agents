import OMAStatements.S_mo_195576
import Mathlib

-- The determinant GL2(F3) -> F3^x is trivial on the centre (central matrices are scalar and
-- a^2 = 1 for nonzero a in F3), so it descends to the quotient; its kernel contains the
-- commutator subgroup, but diag(-1, 1) has determinant -1.

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_195576.main := by
  let A : GL (Fin 2) (ZMod 3) := GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by decide)
  let B : GL (Fin 2) (ZMod 3) := GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by decide)
  let D : GL (Fin 2) (ZMod 3) := GeneralLinearGroup.mkOfDetNeZero !![-1, 0; 0, 1] (by decide)
  have hc : ∀ z ∈ Subgroup.center (GL (Fin 2) (ZMod 3)), GeneralLinearGroup.det z = 1 := by
    intro z hz
    have hA := congrArg Units.val (Subgroup.mem_center_iff.mp hz A)
    have hB := congrArg Units.val (Subgroup.mem_center_iff.mp hz B)
    rw [Units.val_mul, Units.val_mul] at hA hB
    have a00 := congrFun (congrFun hA 0) 0
    have a01 := congrFun (congrFun hA 0) 1
    have b00 := congrFun (congrFun hB 0) 0
    simp [A, B, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two] at a00 a01 b00
    have hdet : (GeneralLinearGroup.det z : ZMod 3) = (z : Matrix (Fin 2) (Fin 2) (ZMod 3)).det := rfl
    have hu : IsUnit ((z : Matrix (Fin 2) (Fin 2) (ZMod 3)).det) := by
      rw [← hdet]; exact Units.isUnit _
    rw [Matrix.det_fin_two] at hu hdet
    have sq1 : ∀ a : ZMod 3, a ≠ 0 → a * a = 1 := by decide
    have h11 : (z : Matrix (Fin 2) (Fin 2) (ZMod 3)) 1 1 = (z : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0 := by
      rw [b00] at a01
      simpa using a01
    rw [a00, b00, h11] at hdet hu
    simp only [mul_zero, sub_zero] at hdet hu
    have hne : (z : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hu
      exact not_isUnit_zero hu
    apply Units.ext
    rw [hdet, sq1 _ hne]
    rfl
  intro htop
  let f := QuotientGroup.lift (Subgroup.center (GL (Fin 2) (ZMod 3))) GeneralLinearGroup.det
    (fun z hz => MonoidHom.mem_ker.mpr (hc z hz))
  have hk : commutator (GL (Fin 2) (ZMod 3) ⧸ Subgroup.center (GL (Fin 2) (ZMod 3))) ≤ f.ker :=
    Abelianization.commutator_subset_ker f
  rw [htop] at hk
  have h1 : f (QuotientGroup.mk D) = 1 := MonoidHom.mem_ker.mp (hk (Subgroup.mem_top _))
  have h2 : GeneralLinearGroup.det D = 1 := h1
  have h3 : (GeneralLinearGroup.det D : ZMod 3) = 1 := by rw [h2]; rfl
  have h4 : (GeneralLinearGroup.det D : ZMod 3) = (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)).det := rfl
  rw [h4, Matrix.det_fin_two] at h3
  revert h3
  simp
  decide
