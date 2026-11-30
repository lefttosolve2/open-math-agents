import OMAStatements.S_mo_412219

-- Problem: finiteness properties of E(G) (MathOverflow 412219)
-- Upstream: formal-conjectures statements/mo-412219.lean (declaration OMA.S_mo_412219.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Finite: E(G) ⊆ G → G. Finitely generated: g ↦ c_g is a homomorphism, so for a finite
-- generating set S the set c(S) ∪ {id} generates E(G). Residually finite: for f ≠ 1 pick x
-- with f x ≠ 1 and a finite-index normal N with f x ∉ N; the kernel of
-- E(G) → G → G/N, f ↦ f x N, has finite index and misses f.

namespace OMA.P412219

open OMA.S_mo_412219

def cHom (G : Type) [Group G] : G →* (G → G) where
  toFun g := fun _ => g
  map_one' := rfl
  map_mul' _ _ := rfl

theorem E_eq (G : Type) [Group G] (S : Set G) (hS : Subgroup.closure S = ⊤) :
    E G = Subgroup.closure (cHom G '' S ∪ {fun x : G => x}) := by
  apply le_antisymm
  · rw [E, Subgroup.closure_le]
    rintro f (⟨g, rfl⟩ | hf)
    · have hg : (fun _ : G => g) ∈ (cHom G).range := ⟨g, rfl⟩
      rw [MonoidHom.range_eq_map, ← hS, MonoidHom.map_closure] at hg
      exact Subgroup.closure_mono Set.subset_union_left hg
    · exact Subgroup.subset_closure (Or.inr hf)
  · apply Subgroup.closure_mono
    rintro f (⟨g, -, rfl⟩ | hf)
    · exact Or.inl ⟨g, rfl⟩
    · exact Or.inr hf

end OMA.P412219

open OMA.S_mo_412219 OMA.P412219 in
theorem OMA.solution : type_of% @OMA.S_mo_412219.main := by
  intro G _
  refine ⟨fun _ => inferInstance, fun hG => ?_, fun hR => ?_⟩
  · obtain ⟨S, hS, hSf⟩ := Group.fg_iff.1 hG
    rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff]
    exact ⟨_, (E_eq G S hS).symm, (hSf.image _).union (Set.finite_singleton _)⟩
  · intro f hf
    have hx : ∃ x, (f : G → G) x ≠ 1 := by
      by_contra h
      push Not at h
      apply hf
      ext x
      exact h x
    obtain ⟨x, hx⟩ := hx
    obtain ⟨N, hN, hNi, hfN⟩ := hR _ hx
    let φ : E G →* G ⧸ N :=
      (QuotientGroup.mk' N).comp ((Pi.evalMonoidHom (fun _ : G => G) x).comp (E G).subtype)
    refine ⟨φ.ker, inferInstance, inferInstance, ?_⟩
    rw [MonoidHom.mem_ker]
    intro h
    apply hfN
    rw [← QuotientGroup.eq_one_iff]
    exact h
