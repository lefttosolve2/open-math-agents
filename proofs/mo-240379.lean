import OMAStatements.S_mo_240379
import Mathlib

/-!
The sequence 0 → J/I → R/I → R/J → 0 is short exact in `ModuleCat R`; the three bounds are the
standard projective dimension inequalities for a short exact sequence.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_240379.main := by
  intro R _ I J hIJ n
  let f : (J.map (Ideal.Quotient.mk I)) →ₗ[R] R ⧸ I :=
    { toFun := fun x => x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g : (R ⧸ I) →ₗ[R] R ⧸ J := (Ideal.Quotient.factorₐ R hIJ).toLinearMap
  have hg : ∀ r : R, g (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J r := fun _ => rfl
  have hfg : g.comp f = 0 := by
    ext x
    obtain ⟨y, hy⟩ := x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    change g (Ideal.Quotient.mk I r) = 0
    rw [hg, Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.mem_quotient_iff_mem hIJ).mp hy
  let S : ShortComplex (ModuleCat R) :=
    ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
      ext1
      exact hfg)
  have hS : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.moduleCat_exact_iff]
      intro y hy
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (y : R ⧸ I)
      have h0 : g (Ideal.Quotient.mk I r) = 0 := hy
      rw [hg, Ideal.Quotient.eq_zero_iff_mem] at h0
      exact ⟨⟨Ideal.Quotient.mk I r, (Ideal.mem_quotient_iff_mem hIJ).mpr h0⟩, rfl⟩
    · exact (ModuleCat.mono_iff_injective _).mpr (fun a b h => Subtype.ext h)
    · refine (ModuleCat.epi_iff_surjective _).mpr ?_
      intro z
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨Ideal.Quotient.mk I r, rfl⟩
  refine ⟨fun h2 h3 => ?_, fun h1 h2 => ?_, fun h1 h3 => ?_⟩
  · exact hS.hasProjectiveDimensionLT_X₁ (n + 1) h2 h3
  · exact hS.hasProjectiveDimensionLT_X₃ (n + 1) h2 h1
  · exact hS.hasProjectiveDimensionLT_X₂ (n + 1) h1 h3
