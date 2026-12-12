-- Upstream: statements/mo-336160.lean (declaration OMA.S_mo_336160.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_336160
import Mathlib

open OMA.S_mo_336160

namespace SB336160

theorem span_ne (v1 v2 : ℚ × ℚ × ℚ) : ∃ w : ℚ × ℚ × ℚ, ∀ c1 c2 : ℚ,
    (c1 * v1.1 + c2 * v2.1, c1 * v1.2.1 + c2 * v2.2.1, c1 * v1.2.2 + c2 * v2.2.2) ≠ w := by
  by_contra h
  push Not at h
  let L : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ × ℚ :=
    (LinearMap.fst ℚ ℚ ℚ).smulRight v1 + (LinearMap.snd ℚ ℚ ℚ).smulRight v2
  have hs : Function.Surjective L := by
    intro w
    obtain ⟨c1, c2, hc⟩ := h w
    refine ⟨(c1, c2), ?_⟩
    rw [← hc]
    ext <;> simp [L]
  have h1 := LinearMap.finrank_range_le L
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h1
  norm_num [Module.finrank_prod] at h1

end SB336160

theorem OMA.solution : type_of% @OMA.S_mo_336160.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, SB336160.span_ne, ?_⟩, ?_⟩
  · intro u s; simp only [onCone, chart0]; ring
  · intro r w; simp only [onCone, chart1]; ring
  · intro u s hs
    simp only [glue10, glue01, chart1, chart0, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> first | (simp; done) | (field_simp; done) | (field_simp; ring)
  · intro r w hr
    simp only [glue10, glue01, chart1, chart0, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> first | (simp; done) | (field_simp; done) | (field_simp; ring)
  · rintro ⟨a, b, c⟩ hp hne
    simp only [onCone] at hp
    by_cases ha : a = 0
    · subst ha
      have hb : b = 0 := by nlinarith [sq_nonneg b]
      subst hb
      have hc : c ≠ 0 := fun hc => hne (by simp [hc])
      right
      refine ⟨hc, fun r w => ?_⟩
      simp only [chart1, Prod.mk.injEq, zero_div]
      constructor
      · rintro ⟨-, h2, h3⟩
        subst h3
        exact ⟨(mul_eq_zero.mp h2).resolve_right hc, rfl⟩
      · rintro ⟨rfl, rfl⟩
        simp
    · left
      refine ⟨ha, fun u s => ?_⟩
      simp only [chart0, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, h2, -⟩
        refine ⟨rfl, ?_⟩
        rw [eq_div_iff ha]
        linarith [h2]
      · rintro ⟨rfl, rfl⟩
        refine ⟨rfl, ?_, ?_⟩
        · field_simp
        · field_simp
          linear_combination -hp
  · intro u s
    simp only [chart0, Prod.mk.injEq]
    constructor
    · rintro ⟨h, -, -⟩; exact h
    · rintro rfl; simp
  · intro r w
    simp only [chart1, Prod.mk.injEq]
    constructor
    · rintro ⟨-, -, h⟩; exact h
    · rintro rfl; simp
  · refine ⟨by simp [chart0], by simp [chart0], fun t ht u s h => ?_⟩
    simp only [chart0, Prod.mk.injEq] at h
    obtain ⟨rfl, h2, -⟩ := h
    exact ⟨rfl, (mul_eq_zero.mp h2).resolve_left ht⟩
  · intro v; simp [isTangent, coneGrad]
  · rintro ⟨a, b, c⟩ hp hne
    refine ⟨coneGrad (a, b, c), ?_⟩
    simp only [isTangent, coneGrad]
    intro h
    apply hne
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    simp [ha, hb, hc]
  · intros; omega
