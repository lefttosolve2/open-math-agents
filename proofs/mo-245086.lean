import OMAStatements.S_mo_245086

open scoped nonZeroDivisors

theorem OMA.solution : type_of% @OMA.S_mo_245086.main := by
  intro A K L _ _ _ _ _ _ _ _ _ _ _ _
  classical
  let B := integralClosure A L
  let f : B →ₗ[A] L := B.val.toLinearMap
  have hi : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  letI : Module.IsTorsionFree A B := Module.IsTorsionFree.of_smul_eq_zero (by
    intro a b h
    have hh : algebraMap A L a * (b : L) = 0 := by
      have h' := congrArg (fun x : B => (x : L)) h
      rw [← Algebra.smul_def]
      simpa only [Subalgebra.coe_smul, Subalgebra.coe_zero] using h'
    exact (mul_eq_zero.mp hh).imp (fun h => hi (h.trans (map_zero _).symm))
      (fun h => Subtype.ext h))
  letI : IsLocalizedModule A⁰ f := {
    map_units := by
      intro a
      rw [Module.End.isUnit_iff]
      change Function.Bijective (fun x : L => (a : A) • x)
      simp_rw [Algebra.smul_def]
      have hne : algebraMap A L (a : A) ≠ 0 :=
        fun h => (mem_nonZeroDivisors_iff_ne_zero.mp a.property) (hi (h.trans (map_zero _).symm))
      exact ⟨fun x y h => mul_left_cancel₀ hne h, fun x => ⟨_, by
        show algebraMap A L (a : A) * ((algebraMap A L (a : A))⁻¹*x) = x
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]⟩⟩
    surj := by
      intro y
      obtain ⟨a,ha,hy⟩ := exists_integral_multiples A K ({y} : Finset L)
      exact ⟨(⟨a • y,hy y (Finset.mem_singleton_self y)⟩,⟨a,mem_nonZeroDivisors_iff_ne_zero.mpr ha⟩),rfl⟩
    exists_of_eq := by
      intro b c h
      exact ⟨1, by simpa using (Subtype.ext h : b = c)⟩ }
  let b := Module.finBasis A B
  let b' := b.ofIsLocalizedModule K (nonZeroDivisors A) f
  have he : Module.finrank K L = Module.finrank A B := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b'
  exact ⟨b.reindex (finCongr he.symm)⟩
