import OMAStatements.S_mo_199911
open OMA.S_mo_199911
namespace OMAAux_S_mo_199911

theorem main_aux :     (∃ U : Submodule ℂ (ℂ × ℂ), U ≠ ⊥ ∧ U ≠ ⊤ ∧
      ∀ g : Subgroup.zpowers shear, ∀ x ∈ U, g.val x ∈ U) ∧
    (∀ U V : Submodule ℂ (ℂ × ℂ), U ≠ ⊥ → V ≠ ⊥ →
      stableUnderShear U → stableUnderShear V → ¬ Disjoint U V)  := by
  have e0 : ((1 : ℂ), (0 : ℂ)) ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg Prod.fst h)
  constructor
  · refine ⟨Submodule.span ℂ {((1 : ℂ), (0 : ℂ))}, ?_, ?_, ?_⟩
    · rw [Ne, Submodule.span_singleton_eq_bot]
      exact e0
    · intro h
      have : ((0 : ℂ), (1 : ℂ)) ∈ Submodule.span ℂ {((1 : ℂ), (0 : ℂ))} := h ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
      have := congrArg Prod.snd hc
      simp at this
    · rintro ⟨g, hg⟩ x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have fix : OMA.S_mo_199911.shear (c • ((1 : ℂ), (0 : ℂ))) = c • ((1 : ℂ), (0 : ℂ)) := by
        show (c • (1 : ℂ) + c • (0 : ℂ), c • (0 : ℂ)) = (c • (1 : ℂ), c • (0 : ℂ))
        rw [smul_zero, add_zero]
      have : Subgroup.zpowers OMA.S_mo_199911.shear ≤ MulAction.stabilizer ((ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (c • ((1 : ℂ), (0 : ℂ))) :=
        Subgroup.zpowers_le.mpr fix
      have h2 : g (c • ((1 : ℂ), (0 : ℂ))) = c • ((1 : ℂ), (0 : ℂ)) := this hg
      show g (c • ((1 : ℂ), (0 : ℂ))) ∈ _
      rw [h2]
      exact hx
  · intro U V hU hV sU sV d
    have key : ∀ W : Submodule ℂ (ℂ × ℂ), W ≠ ⊥ → OMA.S_mo_199911.stableUnderShear W → ((1 : ℂ), (0 : ℂ)) ∈ W := by
      intro W hW sW
      obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff W).mp hW
      have scale : ∀ a : ℂ, a ≠ 0 → (a, (0 : ℂ)) ∈ W → ((1 : ℂ), (0 : ℂ)) ∈ W := by
        intro a a0 ha
        have := W.smul_mem a⁻¹ ha
        simpa [Prod.smul_mk, a0] using this
      by_cases h2 : u.2 = 0
      · refine scale u.1 (fun h1 => u0 (Prod.ext h1 h2)) ?_
        rwa [← h2]
      · refine scale u.2 h2 ?_
        have := sub_mem (sW u hu) hu
        have e : OMA.S_mo_199911.shear u - u = (u.2, 0) := by
          refine Prod.ext ?_ ?_
          · show u.1 + u.2 - u.1 = u.2
            ring
          · show u.2 - u.2 = 0
            ring
        rwa [e] at this
    exact e0 ((Submodule.disjoint_def.mp d) _ (key U hU sU) (key V hV sV))
end OMAAux_S_mo_199911

theorem OMA.solution : type_of% @OMA.S_mo_199911.main := by exact @OMAAux_S_mo_199911.main_aux
