import OMAStatements.S_mo_336160
import Mathlib

-- Problem: mo-336160
-- Upstream: https://mathoverflow.net/questions/336160
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_336160

open OMA.S_mo_336160

private theorem nonzero_endpoints {x y z : Rat} (h : x * z = y * y)
    (hne : (x, y, z) ≠ (0, 0, 0)) : x ≠ 0 ∨ z ≠ 0 := by
  by_cases hx : x = 0
  · right
    intro hz
    have hy : y = 0 := mul_self_eq_zero.mp (by simpa [hx, hz] using h.symm)
    exact hne (by simp [hx, hy, hz])
  · exact Or.inl hx

private theorem outside_pair (v₁ v₂ : Rat × Rat × Rat) :
    ∃ w : Rat × Rat × Rat, ∀ c₁ c₂ : Rat,
      (c₁ * v₁.1 + c₂ * v₂.1,
        c₁ * v₁.2.1 + c₂ * v₂.2.1,
        c₁ * v₁.2.2 + c₂ * v₂.2.2) ≠ w := by
  classical
  let f : (Rat × Rat) →ₗ[Rat] (Rat × Rat × Rat) :=
    { toFun := fun c =>
        (c.1 * v₁.1 + c.2 * v₂.1,
          c.1 * v₁.2.1 + c.2 * v₂.2.1,
          c.1 * v₁.2.2 + c.2 * v₂.2.2)
      map_add' := by
        intro a b
        simp [Prod.add_def]
        exact ⟨by ring, by ring, by ring⟩
      map_smul' := by
        intro a b
        simp [Prod.smul_def]
        exact ⟨by ring, by ring, by ring⟩ }
  by_contra h
  push Not at h
  have hs : Function.Surjective f := by
    intro w
    obtain ⟨c₁, c₂, hw⟩ := h w
    exact ⟨(c₁, c₂), hw⟩
  have hdim := f.finrank_le_finrank_of_surjective hs
  simp [Module.finrank_prod] at hdim

end OMA.Aux_mo_336160

theorem OMA.solution : type_of% @OMA.S_mo_336160.main := by
  open OMA.S_mo_336160 OMA.Aux_mo_336160 in
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, outside_pair, ?_⟩, ?_⟩
  · intro u s
    unfold onCone chart0
    dsimp
    ring
  · intro r w
    unfold onCone chart1
    dsimp
    ring
  · intro u s hs
    simp [glue01, glue10, chart0, chart1]
    (repeat' apply And.intro) <;> field_simp
  · intro r w hr
    simp [glue01, glue10, chart0, chart1]
    (repeat' apply And.intro) <;> field_simp
  · rintro ⟨x, y, z⟩ hp hne
    change x * z = y * y at hp
    rcases nonzero_endpoints hp hne with hx | hz
    · left
      refine ⟨hx, ?_⟩
      intro u s
      simp only [chart0, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, hy, _⟩
        exact ⟨rfl, (eq_div_iff hx).2 (by rw [mul_comm, hy])⟩
      · rintro ⟨hu, hs⟩
        subst u
        subst s
        have hy : x * (y / x) = y := by field_simp
        have hz : y * (y / x) = z := by
          rw [← mul_div_assoc]
          exact (div_eq_iff hx).2 (by rw [← hp, mul_comm])
        exact ⟨rfl, hy, by rw [hy, hz]⟩
    · right
      refine ⟨hz, ?_⟩
      intro r w
      simp only [chart1, Prod.mk.injEq]
      constructor
      · rintro ⟨_, hy, rfl⟩
        exact ⟨(eq_div_iff hz).2 hy, rfl⟩
      · rintro ⟨hr, hw⟩
        subst r
        subst w
        have hy : y / z * z = y := by field_simp
        have hx : y / z * y = x := by
          rw [mul_comm, ← mul_div_assoc]
          exact (div_eq_iff hz).2 hp.symm
        exact ⟨by rw [mul_assoc, hy, hx], hy, rfl⟩
  · intro u s
    simp [chart0, and_iff_left_iff_imp]
    intro hu
    simp [hu]
  · intro r w
    simp [chart1, and_iff_right_iff_imp]
    intro hw
    simp [hw]
  · refine ⟨by simp [chart0], by simp [chart0], ?_⟩
    intro t ht u s h
    simp only [chart0, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hs, _⟩
    exact ⟨rfl, (mul_eq_zero.mp hs).resolve_left ht⟩
  · intro v
    simp [isTangent, coneGrad]
  · rintro ⟨x, y, z⟩ hp hne
    change x * z = y * y at hp
    rcases nonzero_endpoints hp hne with hx | hz
    · exact ⟨(0, 0, 1), by simpa [isTangent, coneGrad] using hx⟩
    · exact ⟨(1, 0, 0), by simpa [isTangent, coneGrad] using hz⟩
  · intros
    omega
