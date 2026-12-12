import OMAStatements.S_mo_336160
import Mathlib
open OMA.S_mo_336160 in
/-- Explicit rational-chart computations; two vectors cannot span ℚ³ by a finrank bound;
the gradient is a non-tangent vector away from the vertex; part 4 is linear arithmetic. -/
theorem OMA.solution : type_of% @OMA.S_mo_336160.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u s; simp only [onCone, chart0]; ring
  · intro r w; simp only [onCone, chart1]; ring
  · intro u s hs
    simp only [glue10, glue01, chart1, chart0, Prod.mk.injEq]
    refine ⟨⟨by field_simp, inv_inv s⟩, by field_simp, by field_simp, trivial⟩
  · intro r w hr
    simp only [glue10, glue01, chart1, chart0, Prod.mk.injEq]
    refine ⟨⟨inv_inv r, by field_simp⟩, trivial, by field_simp, by field_simp⟩
  · rintro ⟨x, y, z⟩ hp hne
    simp only [onCone] at hp
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := by
        have : y * y = 0 := by linarith
        exact mul_self_eq_zero.mp this
      subst hy
      have hz : z ≠ 0 := by intro hz; subst hz; exact hne rfl
      right
      refine ⟨hz, fun r w => ?_⟩
      simp only [chart1, Prod.mk.injEq, zero_div]
      constructor
      · rintro ⟨_, h2, h3⟩
        subst h3
        exact ⟨(mul_eq_zero.mp h2).resolve_right hz, rfl⟩
      · rintro ⟨rfl, rfl⟩; simp
    · left
      refine ⟨hx, fun u s => ?_⟩
      simp only [chart0, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, h2, _⟩
        exact ⟨rfl, by field_simp; linarith⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨rfl, by field_simp, ?_⟩
        field_simp; linarith
  · intro u s; simp only [chart0, Prod.mk.injEq]
    constructor
    · rintro ⟨h, _, _⟩; exact h
    · rintro rfl; simp
  · intro r w; simp only [chart1, Prod.mk.injEq]
    constructor
    · rintro ⟨_, _, h⟩; exact h
    · rintro rfl; simp
  · refine ⟨by simp [chart0], by simp [chart0], ?_⟩
    intro t ht u s h
    simp only [chart0, Prod.mk.injEq] at h
    obtain ⟨rfl, h2, _⟩ := h
    exact ⟨rfl, (mul_eq_zero.mp h2).resolve_left ht⟩
  · intro v; simp [isTangent, coneGrad]
  · intro v1 v2
    by_contra hcon
    push Not at hcon
    have htop : Submodule.span ℚ (Set.range ![v1, v2]) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      obtain ⟨c1, c2, hc⟩ := hcon w
      rw [← hc]
      have : (c1 * v1.1 + c2 * v2.1, c1 * v1.2.1 + c2 * v2.2.1, c1 * v1.2.2 + c2 * v2.2.2)
          = c1 • v1 + c2 • v2 := by
        rfl
      rw [this]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have h1 := finrank_range_le_card (R := ℚ) (b := ![v1, v2])
    unfold Set.finrank at h1
    rw [htop, finrank_top] at h1
    simp [Module.finrank_prod] at h1
  · rintro ⟨x, y, z⟩ _ hne
    refine ⟨coneGrad (x, y, z), ?_⟩
    simp only [isTangent, coneGrad]
    intro h
    have hx : x * x = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
    have hy : y * y = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
    have hz : z * z = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
    rw [mul_self_eq_zero.mp hx, mul_self_eq_zero.mp hy, mul_self_eq_zero.mp hz] at hne
    exact hne rfl
  · intros; omega
