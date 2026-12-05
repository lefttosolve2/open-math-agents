import OMAStatements.S_mo_232650

/-!
# Non-local-closedness and non-local-compactness of S = {(x, y) : x ≠ 0 ∨ y = 0} (proof of OMA.S_mo_232650.main)
-/

namespace OMA.Proof_mo_232650

open scoped Topology

private lemma no_open_closed_sandwich (U V : Set (ℂ × ℂ))
    (hU : IsOpen U) (h00 : ((0 : ℂ), (0 : ℂ)) ∈ U)
    (hV : IsClosed V) (hUV : U ∩ OMA.S_mo_232650.S ⊆ V)
    (hVS : U ∩ V ⊆ OMA.S_mo_232650.S) : False := by
  have hmemU : U ∈ 𝓝 ((0 : ℂ), (0 : ℂ)) := hU.mem_nhds h00
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmemU
  obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := hmemU
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.1 hU₂
  let y₀ : ℂ := ((δ / 2 : ℝ) : ℂ)
  have hy₀_ne : y₀ ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hy₀_ball : y₀ ∈ Metric.ball (0 : ℂ) δ := by
    simp only [y₀, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < δ / 2)]
    linarith
  have h0y0_U : ((0 : ℂ), y₀) ∈ U :=
    hU₁₂ (Set.mk_mem_prod (mem_of_mem_nhds hU₁) (hδ_sub hy₀_ball))
  have h0y0_V : ((0 : ℂ), y₀) ∈ V := by
    by_contra hnotV
    have hmemUV : U ∩ Vᶜ ∈ 𝓝 ((0 : ℂ), y₀) :=
      (hU.inter hV.isOpen_compl).mem_nhds ⟨h0y0_U, hnotV⟩
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmemUV
    obtain ⟨W₁, hW₁, W₂, hW₂, hW₁₂⟩ := hmemUV
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.1 hW₁
    let x₀ : ℂ := ((ε / 2 : ℝ) : ℂ)
    have hx₀_ne : x₀ ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    have hx₀_ball : x₀ ∈ Metric.ball (0 : ℂ) ε := by
      simp only [x₀, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < ε / 2)]
      linarith
    have hx₀y₀_UV : (x₀, y₀) ∈ U ∩ Vᶜ :=
      hW₁₂ (Set.mk_mem_prod (hε_sub hx₀_ball) (mem_of_mem_nhds hW₂))
    exact hx₀y₀_UV.2 (hUV ⟨hx₀y₀_UV.1, Or.inl hx₀_ne⟩)
  have h0y0_S : ((0 : ℂ), y₀) ∈ OMA.S_mo_232650.S := hVS ⟨h0y0_U, h0y0_V⟩
  rcases h0y0_S with h | h
  · exact h rfl
  · exact hy₀_ne h

lemma main_proof : type_of% @OMA.S_mo_232650.main := by
  refine ⟨?_, ?_⟩
  · intro hloc
    obtain ⟨U, V, hU, hV, hUV⟩ := hloc
    have h00 : ((0 : ℂ), (0 : ℂ)) ∈ OMA.S_mo_232650.S := Or.inr rfl
    have h00UV : ((0 : ℂ), (0 : ℂ)) ∈ U ∩ V := hUV ▸ h00
    have hsub : U ∩ OMA.S_mo_232650.S ⊆ V := fun p hp => (hUV ▸ hp.2).2
    have hsup : U ∩ V ⊆ OMA.S_mo_232650.S := fun p hp => hUV ▸ hp
    exact no_open_closed_sandwich U V hU h00UV.1 hV hsub hsup
  · intro hlc
    let : LocallyCompactSpace OMA.S_mo_232650.S := hlc
    let x₀ : OMA.S_mo_232650.S := ⟨((0 : ℂ), (0 : ℂ)), Or.inr rfl⟩
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x₀
    rw [mem_nhds_subtype] at hK_nhds
    obtain ⟨U0, hU0_nhds, hUK⟩ := hK_nhds
    obtain ⟨U, hU_sub, hU_open, h00U⟩ := mem_nhds_iff.1 hU0_nhds
    let V : Set (ℂ × ℂ) := Subtype.val '' K
    have hV_closed : IsClosed V := (hK_comp.image continuous_subtype_val).isClosed
    have hsub : U ∩ OMA.S_mo_232650.S ⊆ V := by
      rintro p ⟨hpU, hpS⟩
      exact ⟨⟨p, hpS⟩, hUK (hU_sub hpU), rfl⟩
    have hsup : U ∩ V ⊆ OMA.S_mo_232650.S := by
      rintro p ⟨_, ⟨q, _, rfl⟩⟩
      exact q.2
    exact no_open_closed_sandwich U V hU_open h00U hV_closed hsub hsup

end OMA.Proof_mo_232650

theorem OMA.solution : type_of% @OMA.S_mo_232650.main :=
  OMA.Proof_mo_232650.main_proof
