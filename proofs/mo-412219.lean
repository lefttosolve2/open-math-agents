import OMAStatements.S_mo_412219
import Mathlib

open OMA.S_mo_412219

theorem OMA.solution : type_of% @OMA.S_mo_412219.main := by
  intro G _
  let c : G →* (G → G) :=
    { toFun := fun g _ => g, map_one' := rfl, map_mul' := fun _ _ => rfl }
  refine ⟨?_, ?_, ?_⟩
  · intro hG
    infer_instance
  · intro hfg
    obtain ⟨S, hS⟩ := hfg.out
    rw [Group.fg_iff_subgroup_fg]
    classical
    refine ⟨S.image c ∪ {fun x : G => x}, ?_⟩
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro f hf
      simp only [Finset.coe_union, Finset.coe_image, Finset.coe_singleton] at hf
      apply Subgroup.subset_closure
      rcases hf with ⟨g, -, rfl⟩ | hf
      · exact Or.inl ⟨g, rfl⟩
      · exact Or.inr hf
    · rw [E, Subgroup.closure_le]
      rintro f (⟨g, rfl⟩ | hf)
      · have hmem : c g ∈ (Subgroup.closure (S : Set G)).map c := by
          rw [hS]
          exact ⟨g, Subgroup.mem_top g, rfl⟩
        rw [MonoidHom.map_closure] at hmem
        refine Subgroup.closure_mono ?_ hmem
        intro h hh
        simp only [Finset.coe_union, Finset.coe_image, Finset.coe_singleton]
        exact Or.inl hh
      · apply Subgroup.subset_closure
        simp only [Finset.coe_union, Finset.coe_image, Finset.coe_singleton]
        exact Or.inr hf
  · intro hRF f hf
    have hx : ∃ x, (f : G → G) x ≠ 1 := by
      by_contra h
      push Not at h
      apply hf
      apply Subtype.ext
      funext x
      exact h x
    obtain ⟨x, hx⟩ := hx
    obtain ⟨N, hNn, hNf, hNx⟩ := hRF _ hx
    let ev : E G →* G := (Pi.evalMonoidHom (fun _ : G => G) x).comp (E G).subtype
    refine ⟨N.comap ev, hNn.comap ev, ?_, ?_⟩
    · have hker : N.comap ev = ((QuotientGroup.mk' N).comp ev).ker := by
        ext y
        simp [QuotientGroup.eq_one_iff]
      refine ⟨?_⟩
      rw [hker, Subgroup.index_ker]
      exact Nat.card_pos.ne'
    · intro hmem
      exact hNx hmem
