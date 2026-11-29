import OMAStatements.S_mo_503640
import Mathlib

open OMA.S_mo_503640 CliffordAlgebra

namespace OMA.P_mo_503640

def unitOf {k V : Type} [Field k] [AddCommGroup V] [Module k V] (q : QuadraticForm k V)
    (v : V) (h : q v ≠ 0) : (CliffordAlgebra q)ˣ where
  val := ι q v
  inv := ι q ((q v)⁻¹ • v)
  val_inv := by
    rw [map_smul, mul_smul_comm, ι_sq_scalar, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ h, map_one]
  inv_val := by
    rw [map_smul, smul_mul_assoc, ι_sq_scalar, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ h, map_one]

theorem part1 (k V : Type) [Field k] [AddCommGroup V] [Module k V] (q : QuadraticForm k V)
    (hv : ∃ v : V, q v ≠ 0) : kZero q = Set.univ := by
  obtain ⟨v, hv⟩ := hv
  ext a
  simp only [Set.mem_univ, iff_true]
  set c : k := (a : k) * (q v)⁻¹ with hc
  have hc0 : c ≠ 0 := mul_ne_zero a.ne_zero (inv_ne_zero hv)
  have hw : q (c • v) ≠ 0 := by
    rw [QuadraticMap.map_smul]; exact mul_ne_zero (mul_ne_zero hc0 hc0) hv
  have key : scalarUnit q a = unitOf q (c • v) hw * unitOf q v hv := by
    ext
    simp only [scalarUnit, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      Units.val_mul, unitOf]
    rw [map_smul, smul_mul_assoc, ι_sq_scalar, Algebra.smul_def, ← map_mul, hc,
      mul_assoc, inv_mul_cancel₀ hv, mul_one]
  show scalarUnit q a ∈ P q
  rw [key]
  exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨c • v, hw, rfl⟩)
    (Subgroup.subset_closure ⟨v, hv, rfl⟩)

theorem units3 (a : (ZMod 3)ˣ) : a = 1 ∨ a = -1 := by
  have h := a.ne_zero
  have key : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = -1 := by decide
  rcases key _ h with h1 | h1
  · left; ext; simpa using h1
  · right; ext; simpa using h1

theorem part2 : ∃ (k V : Type) (_ : Field k) (_ : AddCommGroup V) (_ : Module k V)
      (q : QuadraticForm k V), IsSpinField k ∧
      (∀ a : kˣ, a ∈ kZero q ∨ -a ∈ kZero q) ∧ kZero q ≠ Set.univ := by
  refine ⟨ZMod 3, ZMod 3, inferInstance, inferInstance, inferInstance, 0, ?_, ?_, ?_⟩
  · refine ⟨by rw [ZMod.ringChar_zmod_n]; norm_num, fun a => ?_⟩
    rcases units3 a with rfl | rfl
    · left; exact ⟨1, by simp⟩
    · right; exact ⟨1, by simp⟩
  · have hP : P (0 : QuadraticForm (ZMod 3) (ZMod 3)) = ⊥ := by
      unfold P
      convert Subgroup.closure_empty
      ext u; simp
    intro a
    rcases units3 a with rfl | rfl
    · left; simp [kZero, scalarUnit]
    · right; simp [kZero, scalarUnit]
  · intro h
    have hP : P (0 : QuadraticForm (ZMod 3) (ZMod 3)) = ⊥ := by
      unfold P
      convert Subgroup.closure_empty
      ext u; simp
    have hm : (-1 : (ZMod 3)ˣ) ∈ kZero (0 : QuadraticForm (ZMod 3) (ZMod 3)) := h ▸ Set.mem_univ _
    simp only [kZero, Set.mem_ofPred_eq] at hm
    rw [hP, Subgroup.mem_bot] at hm
    have := congrArg (fun u : (CliffordAlgebra (0 : QuadraticForm (ZMod 3) (ZMod 3)))ˣ => (u : CliffordAlgebra (0 : QuadraticForm (ZMod 3) (ZMod 3)))) hm
    simp only [scalarUnit, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Units.val_one] at this
    have h2 := (ExteriorAlgebra.algebraMap_inj (R := ZMod 3) (ZMod 3) ((-1 : (ZMod 3)ˣ) : ZMod 3) 1).1 (by simpa using this)
    rw [Units.val_neg, Units.val_one] at h2
    exact absurd h2 (by decide)

end OMA.P_mo_503640

theorem OMA.solution : type_of% @OMA.S_mo_503640.main :=
  ⟨fun k V _ _ _ q hv => OMA.P_mo_503640.part1 k V q hv, OMA.P_mo_503640.part2⟩
