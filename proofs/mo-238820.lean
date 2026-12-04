import OMAStatements.S_mo_238820
import Mathlib


open Function in
theorem OMA.vanish (M : Type) [AddCommGroup M]
    (htor : ∀ x : M, ∃ k : ℕ, 0 < k ∧ k • x = 0)
    (hdiv : ∀ x : M, ∀ k : ℕ, 0 < k → ∃ y : M, k • y = x)
    (n : ℕ) (hn : 2 ≤ n) (f : Fin n → M) :
    PiTensorProduct.tprod ℤ f = 0 := by
  classical
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  obtain ⟨k, hk, hkx⟩ := htor (f i0)
  obtain ⟨y, hy⟩ := hdiv (f i1) k hk
  have h1 : f = update f i1 ((k:ℤ) • y) := by
    rw [natCast_zsmul, hy]; simp
  set g := update f i1 y with hg
  have hg0 : g i0 = f i0 := by simp [g, update_of_ne hne]
  have h2 : g = update g i0 (g i0) := by simp
  rw [h1, MultilinearMap.map_update_smul, ← hg, h2, ← MultilinearMap.map_update_smul, hg0, natCast_zsmul, hkx, MultilinearMap.map_update_zero]


theorem OMA.torsion (a : (AlgebraicClosure (ZMod 2))ˣ) : ∃ k : ℕ, 0 < k ∧ a ^ k = 1 := by
  have hi : IsIntegral (ZMod 2) (a : AlgebraicClosure (ZMod 2)) := Algebra.IsIntegral.isIntegral _
  have : FiniteDimensional (ZMod 2) (IntermediateField.adjoin (ZMod 2) {(a : AlgebraicClosure (ZMod 2))}) :=
    IntermediateField.adjoin.finiteDimensional hi
  have : Finite (IntermediateField.adjoin (ZMod 2) {(a : AlgebraicClosure (ZMod 2))}) :=
    Module.finite_of_finite (ZMod 2)
  set b : IntermediateField.adjoin (ZMod 2) {(a : AlgebraicClosure (ZMod 2))} :=
    ⟨a, IntermediateField.mem_adjoin_simple_self _ _⟩
  have hb : b ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    simp [b] at this
  obtain ⟨k, hk, hk1⟩ := (isOfFinOrder_of_finite (Units.mk0 b hb)).exists_pow_eq_one
  refine ⟨k, hk, ?_⟩
  ext
  have h2 := congrArg Units.val hk1
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h2
  have := congrArg Subtype.val h2
  simpa [b] using this

theorem OMA.divis (a : (AlgebraicClosure (ZMod 2))ˣ) (k : ℕ) (hk : 0 < k) :
    ∃ b : (AlgebraicClosure (ZMod 2))ˣ, b ^ k = a := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : AlgebraicClosure (ZMod 2)) hk
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hz
    exact a.ne_zero hz.symm
  refine ⟨Units.mk0 z hz0, ?_⟩
  ext
  simpa using hz

theorem OMA.solution : type_of% @OMA.S_mo_238820.main := by
  refine ⟨AlgebraicClosure (ZMod 2), inferInstance, inferInstance, ?_⟩
  intro n hn
  have hT : Subsingleton (OMA.S_mo_238820.TensorPower (AlgebraicClosure (ZMod 2)) n) := by
    refine ⟨fun x y => ?_⟩
    have hz : ∀ t : OMA.S_mo_238820.TensorPower (AlgebraicClosure (ZMod 2)) n, t = 0 := by
      intro t
      induction t using PiTensorProduct.induction_on with
      | smul_tprod r f =>
        rw [OMA.vanish (Additive (AlgebraicClosure (ZMod 2))ˣ) ?_ ?_ n hn f, smul_zero]
        · intro x
          obtain ⟨k, hk, hk1⟩ := OMA.torsion x.toMul
          refine ⟨k, hk, ?_⟩
          change Additive.ofMul (x.toMul ^ k) = 0
          rw [hk1]; rfl
        · intro x k hk
          obtain ⟨b, hb⟩ := OMA.divis x.toMul k hk
          refine ⟨Additive.ofMul b, ?_⟩
          change Additive.ofMul (b ^ k) = x
          rw [hb]; rfl
      | add a b ha hb => rw [ha, hb, add_zero]
    rw [hz x, hz y]
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [Subsingleton.elim x y]
