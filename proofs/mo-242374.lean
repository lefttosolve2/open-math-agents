import OMAStatements.S_mo_242374
import Mathlib

lemma OMA.aux_mo_242374 {𝕜 V W : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W]
    [Module 𝕜 W] (d : V →ₗ[𝕜] W) (hd : Function.Surjective d) (P : Submodule 𝕜 V) :
    IsCompl (LinearMap.ker d) P ↔
      ∃! s : W →ₗ[𝕜] V, d.comp s = LinearMap.id ∧ LinearMap.range s = P := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := d.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hd)
    have hg' : ∀ y, d (g y) = y := fun y => LinearMap.congr_fun hg y
    have hπ : ∀ v, d (P.projection (LinearMap.ker d) h.symm v) = d v := by
      intro v
      have := Submodule.sub_projection_mem h.symm v
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
      exact this.symm
    refine ⟨(P.projection (LinearMap.ker d) h.symm).comp g, ⟨?_, ?_⟩, ?_⟩
    · ext y
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [hπ, hg']
    · apply le_antisymm
      · rintro x ⟨y, rfl⟩
        exact Submodule.projection_apply_mem h.symm _
      · intro x hx
        refine ⟨d x, ?_⟩
        simp only [LinearMap.comp_apply]
        have h1 : g (d x) - x ∈ LinearMap.ker d := by
          rw [LinearMap.mem_ker, map_sub, hg', sub_self]
        have h2 := Submodule.projection_apply_of_mem_right h.symm h1
        rw [map_sub, sub_eq_zero, Submodule.projection_apply_of_mem_left h.symm hx] at h2
        exact h2
    · rintro s' ⟨hs', hr'⟩
      have hs'' : ∀ y, d (s' y) = y := fun y => LinearMap.congr_fun hs' y
      ext y
      have hP1 : s' y ∈ P := hr' ▸ LinearMap.mem_range_self s' y
      have hP2 : ((P.projection (LinearMap.ker d) h.symm).comp g) y ∈ P :=
        Submodule.projection_apply_mem h.symm _
      have hk : s' y - ((P.projection (LinearMap.ker d) h.symm).comp g) y ∈ LinearMap.ker d := by
        rw [LinearMap.mem_ker, map_sub, hs'', LinearMap.comp_apply, hπ, hg', sub_self]
      have := (Submodule.disjoint_def.1 h.disjoint) _ hk (P.sub_mem hP1 hP2)
      exact sub_eq_zero.1 this
  · rintro ⟨s, ⟨hs, hr⟩, -⟩
    subst hr
    have hs' : ∀ y, d (s y) = y := fun y => LinearMap.congr_fun hs y
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro x hx ⟨y, rfl⟩
      rw [LinearMap.mem_ker, hs'] at hx
      rw [hx, map_zero]
    · rw [Submodule.codisjoint_iff_exists_add_eq]
      intro x
      refine ⟨x - s (d x), s (d x), ?_, LinearMap.mem_range_self s _, sub_add_cancel _ _⟩
      rw [LinearMap.mem_ker, map_sub, hs', sub_self]

theorem OMA.solution : type_of% @OMA.S_mo_242374.main := by
  intro E F _ _ _ _ _ _ H K _ _ I J G M _ _ _ _ _ _ _ _ _ p _ d hd P
  exact OMA.aux_mo_242374 d hd P
