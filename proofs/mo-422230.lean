import OMAStatements.S_mo_422230

namespace OMA.X_mo_422230

open scoped RingTheory

private theorem fitting_dichotomy {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Nontrivial M] [IsArtinian R M] [IsNoetherian R M]
    (hind : ∀ S T : Submodule R M, IsCompl S T → S = ⊥ ∨ T = ⊥)
    (f : Module.End R M) : IsUnit f ∨ IsNilpotent f := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp f.eventually_isCompl_ker_pow_range_pow
  have hcomp := hn (n+1) (Nat.le_succ _)
  rcases hind _ _ hcomp with hker | hrange
  · have htop : LinearMap.range (f^(n+1)) = ⊤ := by simpa [hker] using hcomp.sup_eq_top
    have hu : IsUnit (f^(n+1)) := (Module.End.isUnit_iff _).mpr
      ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp htop⟩
    exact Or.inl (isUnit_pow_succ_iff.mp hu)
  · exact Or.inr ⟨n+1, LinearMap.range_eq_bot.mp hrange⟩

private theorem mem_radical_iff {K R M : Type*} [Field K] [Ring R] [Algebra K R]
    [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
    [FiniteDimensional K M] [Nontrivial M]
    (hind : ∀ S T : Submodule R M, IsCompl S T → S = ⊥ ∨ T = ⊥)
    (f : Module.End R M) : f ∈ Ring.jacobson (Module.End R M) ↔ IsNilpotent f := by
  let : IsNoetherian R M := isNoetherian_of_tower K inferInstance
  let : IsArtinian R M := isArtinian_of_tower K inferInstance
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  constructor
  · intro h
    rcases fitting_dichotomy hind f with ⟨v, hv⟩ | hf
    · obtain ⟨g, hg⟩ := h (-↑v⁻¹)
      have hzero : g * -↑v⁻¹ * f + g - 1 = -1 := by
        rw [← hv, mul_neg, neg_mul, mul_assoc, Units.inv_mul, mul_one, neg_add_cancel, zero_sub]
      rw [hzero, Submodule.mem_bot _] at hg
      exact (neg_ne_zero.mpr one_ne_zero hg).elim
    · exact hf
  · intro hf y
    have hy : IsNilpotent (y * f) := by
      rcases fitting_dichotomy hind (y*f) with hy | hy
      · have hi := (Module.End.isUnit_iff _).mp hy |>.1
        have hfi : Function.Injective f := fun x z he => hi (congrArg y he)
        have hfs : Function.Surjective f :=
          LinearMap.injective_iff_surjective.mp (show Function.Injective (f.restrictScalars K) from hfi)
        have hu := (Module.End.isUnit_iff _).mpr ⟨hfi, hfs⟩
        obtain ⟨n, hn⟩ := hf
        have hunit : IsUnit (f^n) := hu.pow n
        exact (not_isUnit_zero (hn ▸ hunit)).elim
      · exact hy
    obtain ⟨v, hv⟩ := hy.isUnit_add_one
    refine ⟨↑v⁻¹, (Submodule.mem_bot _).mpr ?_⟩
    rw [mul_assoc, ← mul_add_one, ← hv, Units.inv_mul, sub_self]

end OMA.X_mo_422230

theorem OMA.solution : type_of% @OMA.S_mo_422230.main := by
  classical
  intro K A M _ _ _ _ _ _ _ _ _ _ _ hind r s rad soc
  have hnil (f : Module.End Aᵐᵒᵖ M) := OMA.X_mo_422230.mem_radical_iff (K := K) hind f
  constructor
  · intro h i j
    exact h _ ((hnil _).mp (rad i).property) (soc j).property
  · intro h f hf x hx
    let g : ((Ring.jacobson (Module.End Aᵐᵒᵖ M)).restrictScalars K) := ⟨f, (hnil f).mpr hf⟩
    let z : ((OMA.S_mo_422230.moduleSocle Aᵐᵒᵖ M).restrictScalars K) := ⟨x, hx⟩
    let ev (p : M) : ((Ring.jacobson (Module.End Aᵐᵒᵖ M)).restrictScalars K) →ₗ[K] M :=
      { toFun := fun a => (a : Module.End Aᵐᵒᵖ M) p
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have he (j : Fin s) : ev (soc j : M) = 0 := by
      apply rad.ext
      intro i
      exact h i j
    let F : ((OMA.S_mo_422230.moduleSocle Aᵐᵒᵖ M).restrictScalars K) →ₗ[K] M :=
      (f.restrictScalars K).comp (Submodule.subtype _)
    have hz : F = 0 := by
      apply soc.ext
      intro j
      exact congrArg (fun E => (E : _ →ₗ[K] M) g) (he j)
    exact LinearMap.mem_ker.mpr (show F z = 0 by rw [hz]; rfl)
