import OMAStatements.S_mo_133378

open CategoryTheory CategoryTheory.Abelian

theorem OMA.solution : type_of% @OMA.S_mo_133378.main := by
  intro k _
  refine ⟨k, inferInstance, Algebra.id k, inferInstance, inferInstance, ?_⟩
  intro M N hM hN
  have : Module.Free k M := Module.Free.of_divisionRing k M
  have : Projective M := inferInstance
  have hfin : Module.Finite k (M →ₗ[k] N) := inferInstance
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := k) (M := M →ₗ[k] N)
  let L := S.toList
  refine ⟨L.length, fun _ => 0, fun i => Ext.mk₀ (ModuleCat.ofHom (L[i.val])), ?_⟩
  intro U hU hcomp n
  cases n with
  | zero =>
      rw [eq_top_iff]
      intro x _
      obtain ⟨f0, hf0⟩ := (Ext.mk₀_bijective M N).surjective x
      let f : M →ₗ[k] N := f0.hom
      have hf : f ∈ Submodule.span k (S : Set (M →ₗ[k] N)) := by
        rw [hS]; trivial
      have hLset : (S : Set (M →ₗ[k] N)) = Set.range (fun i : Fin L.length => L[i.val]) := by
        ext y
        simp only [Finset.mem_coe, Set.mem_range, L]
        constructor
        · intro hy
          have hmem : y ∈ S.toList := Finset.mem_toList.mpr hy
          obtain ⟨i, hi, hy'⟩ := List.mem_iff_getElem.mp hmem
          exact ⟨⟨i, hi⟩, hy'⟩
        · rintro ⟨i, rfl⟩
          exact Finset.mem_toList.mp (List.getElem_mem _)
      rw [hLset, Submodule.mem_span_range_iff_exists_fun] at hf
      obtain ⟨c, hc⟩ := hf
      have hsum_hom : (∑ i : Fin L.length,
          ModuleCat.ofHom (c i • LinearMap.id) ≫ ModuleCat.ofHom L[i.val]) = f0 := by
        ext m
        change (∑ i : Fin L.length,
          ModuleCat.ofHom (c i • LinearMap.id) ≫ ModuleCat.ofHom L[i.val]).hom m = f m
        rw [ModuleCat.hom_sum]
        simp only [LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
          ModuleCat.hom_ofHom, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
        have hcm : (∑ i : Fin L.length, c i • L[i.val]) m = f m := congrArg (fun φ => φ m) hc
        simpa only [LinearMap.sum_apply, LinearMap.smul_apply] using hcm
      have hx_eq : x = ∑ i : Fin L.length,
          (Ext.mk₀ (ModuleCat.ofHom (c i • LinearMap.id))).comp
            (Ext.mk₀ (ModuleCat.ofHom L[i.val])) rfl := by
        rw [← hf0, ← hsum_hom, Ext.mk₀_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (Ext.mk₀_comp_mk₀ _ _).symm
      rw [hx_eq]
      refine U 0 |>.sum_mem fun i _ => ?_
      exact hcomp 0 0 _ _ (hU i)
  | succ n =>
      rw [eq_top_iff]
      intro x _
      have hsub : Subsingleton (Ext M N (n + 1)) := Ext.subsingleton_of_projective M N n
      rw [hsub.elim x 0]
      exact (U (n + 1)).zero_mem
