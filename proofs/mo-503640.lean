import OMAStatements.S_mo_503640
import Mathlib
open OMA.S_mo_503640

namespace OMAsol

theorem part1 (k V : Type) [Field k] [AddCommGroup V] [Module k V] (q : QuadraticForm k V)
    (h : ∃ v : V, q v ≠ 0) : kZero q = Set.univ := by
  obtain ⟨v, hv⟩ := h
  ext a
  simp only [Set.mem_univ, iff_true]
  have hsq : ∀ w : V, CliffordAlgebra.ι q w * CliffordAlgebra.ι q w
      = algebraMap k _ (q w) := fun w => CliffordAlgebra.ι_sq_scalar q w
  have hU : ∀ w : V, q w ≠ 0 → IsUnit (CliffordAlgebra.ι q w) := by
    intro w hw
    have h1 : CliffordAlgebra.ι q w * ((q w)⁻¹ • CliffordAlgebra.ι q w) = 1 := by
      rw [mul_smul_comm, hsq, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hw, map_one]
    have h2 : ((q w)⁻¹ • CliffordAlgebra.ι q w) * CliffordAlgebra.ι q w = 1 := by
      rw [smul_mul_assoc, hsq, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hw, map_one]
    exact ⟨⟨_, _, h1, h2⟩, rfl⟩
  set c : k := (a : k) * (q v)⁻¹ with hc
  have hqw : q (c • v) ≠ 0 := by
    rw [QuadraticMap.map_smul]
    have : c ≠ 0 := mul_ne_zero a.ne_zero (inv_ne_zero hv)
    exact mul_ne_zero (mul_ne_zero this this) hv |> fun h => by simpa [smul_eq_mul] using h
  have e : scalarUnit q a = (hU _ hqw).unit * (hU v hv).unit := by
    ext
    simp only [scalarUnit, Units.coe_map, Units.val_mul, IsUnit.unit_spec]
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_smul, smul_mul_assoc, hsq]
    rw [Algebra.smul_def, ← map_mul]
    congr 1
    rw [hc]
    field_simp
  show scalarUnit q a ∈ P q
  rw [e]
  exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨_, hqw, rfl⟩)
    (Subgroup.subset_closure ⟨_, hv, rfl⟩)

end OMAsol

theorem OMA.solution : type_of% @OMA.S_mo_503640.main := by
  refine ⟨OMAsol.part1, ZMod 3, Unit, inferInstance, inferInstance, inferInstance, (0 : QuadraticForm (ZMod 3) Unit), ?_, ?_, ?_⟩
  · refine ⟨by rw [ZMod.ringChar_zmod_n]; decide, ?_⟩
    intro a
    have h : ∀ a : (ZMod 3)ˣ, a = 1 ∨ a = -1 := by decide
    rcases h a with rfl | rfl
    · exact Or.inl ⟨1, by simp⟩
    · exact Or.inr ⟨1, by simp⟩
  · intro a
    have h : ∀ a : (ZMod 3)ˣ, a = 1 ∨ a = -1 := by decide
    rcases h a with rfl | rfl
    · left
      show scalarUnit (0 : QuadraticForm (ZMod 3) Unit) 1 ∈ P (0 : QuadraticForm (ZMod 3) Unit)
      have : scalarUnit (0 : QuadraticForm (ZMod 3) Unit) 1 = 1 := by simp [scalarUnit]
      rw [this]; exact Subgroup.one_mem _
    · right
      show scalarUnit (0 : QuadraticForm (ZMod 3) Unit) (- -1) ∈ P (0 : QuadraticForm (ZMod 3) Unit)
      have : scalarUnit (0 : QuadraticForm (ZMod 3) Unit) (- -1) = 1 := by simp [scalarUnit]
      rw [this]; exact Subgroup.one_mem _
  · have hP : P (0 : QuadraticForm (ZMod 3) Unit) = ⊥ := by
      have : {u : (CliffordAlgebra (0 : QuadraticForm (ZMod 3) Unit))ˣ | ∃ v : Unit,
          (0 : QuadraticForm (ZMod 3) Unit) v ≠ 0 ∧
          (u : CliffordAlgebra (0 : QuadraticForm (ZMod 3) Unit)) = CliffordAlgebra.ι 0 v} = ∅ := by
        ext u; simp
      unfold P; rw [this]; exact Subgroup.closure_empty
    have hall : ∀ a : (ZMod 3)ˣ, a ∈ kZero (0 : QuadraticForm (ZMod 3) Unit) ↔ scalarUnit (0 : QuadraticForm (ZMod 3) Unit) a = 1 := by
      intro a; unfold kZero; rw [hP]; simp
    intro hu
    have h1 : (-1 : (ZMod 3)ˣ) ∈ kZero (0 : QuadraticForm (ZMod 3) Unit) := by rw [hu]; trivial
    rw [hall] at h1
    let f : CliffordAlgebra (0 : QuadraticForm (ZMod 3) Unit) →ₐ[ZMod 3] ZMod 3 :=
      CliffordAlgebra.lift _ ⟨0, by intro m; simp⟩
    have := congrArg (fun u : (CliffordAlgebra (0 : QuadraticForm (ZMod 3) Unit))ˣ => f (u : _)) h1
    simp [scalarUnit] at this
    revert this; decide
