import OMAStatements.S_mo_483877
import Mathlib

-- Problem: mo-483877
-- Upstream: https://mathoverflow.net/questions/483877
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_483877
open OMA.S_mo_483877

theorem p1 {Γ M P : Type} [Group Γ] [Group M] [Group P]
    [MulDistribMulAction Γ M] [MulDistribMulAction Γ P]
    (j : M →* P) (r : P →* M) (hr : IsEquivariant Γ r) (hrj : ∀ m : M, r (j m) = m)
    (a b : Γ → M) (h : Cohomologous (j ∘ a) (j ∘ b)) : Cohomologous a b := by
  obtain ⟨g, hg⟩ := h
  refine ⟨r g, fun σ => ?_⟩
  have h1 := congrArg r (hg σ)
  simp only [Function.comp_apply, map_mul, map_inv, hrj, hr σ g] at h1
  exact h1

theorem p2 {Γ P G : Type} [Group Γ] [Group P] [Group G]
    [MulDistribMulAction Γ P] [MulDistribMulAction Γ G]
    (ι : P →* G) (hinj : Function.Injective ι) (he : IsEquivariant Γ ι)
    (a b : Γ → P) (hl : HasBruhatLifting ι a)
    (h : Cohomologous (ι ∘ a) (ι ∘ b)) : Cohomologous a b := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨p0, hp0⟩ := hl g (fun σ => ⟨b σ * (a σ)⁻¹, by
    have := hg σ
    simp only [Function.comp_apply] at this
    simp only [twistedAct, Function.comp_apply, map_mul, map_inv, this]
    group⟩)
  refine ⟨p0⁻¹, fun σ => ?_⟩
  apply hinj
  have h1 := hp0 σ
  have h2 := hg σ
  simp only [twistedAct, Function.comp_apply, smul_mul', ← he σ p0] at h1 h2
  have h3 : σ • g = (ι (a σ))⁻¹ * (g * ι p0) * ι (a σ) * (ι (σ • p0))⁻¹ := by
    rw [← h1]; group
  rw [h2, h3]
  simp only [map_mul, map_inv, inv_inv, smul_inv']
  group

end OMA.Aux_mo_483877

theorem OMA.solution : type_of% @OMA.S_mo_483877.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Γ M P _ _ _ _ _ j r _ hr hrj a b _ _ h
    exact OMA.Aux_mo_483877.p1 j r hr hrj a b h
  · intro Γ P G _ _ _ _ _ ι hinj he a b _ _ hl h
    exact OMA.Aux_mo_483877.p2 ι hinj he a b hl h
  · intro Γ M P G _ _ _ _ _ _ _ j r ι hinj _ hr he hrj a b _ _ hl h
    exact OMA.Aux_mo_483877.p1 j r hr hrj a b
      (OMA.Aux_mo_483877.p2 ι hinj he (j ∘ a) (j ∘ b) hl h)
  · intro K _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro X Y ⟨hXc, hXa, hXd⟩ ⟨hYc, hYa, hYd⟩
      refine ⟨?_, ⟨rfl, rfl, hXa, hXd⟩, ?_⟩
      · simp [OMA.S_mo_483877.IsGL2, OMA.S_mo_483877.mat2Det, hXc, hXa, hXd]
      · simp [OMA.S_mo_483877.borelProj, OMA.S_mo_483877.mat2Mul, hXc, hYc]
    · rintro ⟨a, b, c, d⟩ ⟨hb, hc, ha, hd⟩
      simp only at hb hc ha hd
      subst hb hc
      exact ⟨⟨rfl, ha, hd⟩, rfl⟩
    · rintro ⟨a, b, c, d⟩ ⟨hc, ha, hd⟩
      simp only at hc ha hd
      subst hc
      refine ⟨⟨a, 0, 0, d⟩, ⟨1, b / a, 0, 1⟩, ⟨rfl, rfl, ha, hd⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
      simp only [OMA.S_mo_483877.mat2Mul, OMA.S_mo_483877.Mat2.mk.injEq]
      refine ⟨by ring, by field_simp; ring, by ring, by ring⟩
    · intro x y h
      by_cases hx : x = 0
      · have hy : y ≠ 0 := by tauto
        exact ⟨⟨x, 1, y, 0⟩, by simp [OMA.S_mo_483877.IsGL2, OMA.S_mo_483877.mat2Det, hy], rfl, rfl⟩
      · exact ⟨⟨x, 0, y, 1⟩, by simp [OMA.S_mo_483877.IsGL2, OMA.S_mo_483877.mat2Det, hx], rfl, rfl⟩
  · intro K _ σ h2 hadd hmul h1 _ u hu
    have hs2 : σ 2 = 2 := by
      have : (2 : K) = 1 + 1 := by norm_num
      rw [this, hadd, h1]
    have hi : σ (2⁻¹) = 2⁻¹ := by
      have h3 : σ (2⁻¹) * 2 = 1 := by
        have h4 := hmul (2⁻¹) 2
        rw [inv_mul_cancel₀ h2, h1, hs2] at h4
        exact h4.symm
      exact eq_inv_of_mul_eq_one_left h3
    refine ⟨u * 2⁻¹, ?_⟩
    rw [hmul, hi]
    have : σ u = -u := by linear_combination hu
    rw [this]
    field_simp
    ring
