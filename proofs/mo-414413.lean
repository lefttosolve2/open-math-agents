import OMAStatements.S_mo_414413
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_414413.main := by
  intro G _ H
  have mk_eq : ∀ a b : G, ((a : G ⧸ H) = (b : G ⧸ H)) ↔ a⁻¹ * b ∈ H := fun a b => QuotientGroup.eq
  have smul_mk : ∀ a b : G, a • (b : G ⧸ H) = ((a * b : G) : G ⧸ H) := by
    intro a b
    rw [MulAction.Quotient.smul_mk, smul_eq_mul]
  constructor
  · intro h2t g hg x
    by_cases hx : x ∈ H
    · exact Or.inl hx
    right
    have hab : ((1 : G) : G ⧸ H) ≠ (g : G ⧸ H) := by
      rw [Ne, mk_eq]
      simpa using hg
    have hcd : ((1 : G) : G ⧸ H) ≠ (x : G ⧸ H) := by
      rw [Ne, mk_eq]
      simpa using hx
    obtain ⟨k, hk1, hk2⟩ := h2t _ _ _ _ hab hcd
    rw [smul_mk, mk_eq] at hk1 hk2
    have hk : k ∈ H := by simpa using hk1
    refine ⟨k, hk, (k * g)⁻¹ * x, hk2, ?_⟩
    group
  · intro hdc a b c d hab hcd
    obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
    obtain ⟨c', rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨d', rfl⟩ := QuotientGroup.mk_surjective d
    have hu : a'⁻¹ * b' ∉ H := fun h => hab ((mk_eq a' b').mpr h)
    have hv : c'⁻¹ * d' ∉ H := fun h => hcd ((mk_eq c' d').mpr h)
    rcases hdc _ hu (c'⁻¹ * d') with h | ⟨h1, hh1, h2, hh2, he⟩
    · exact absurd h hv
    refine ⟨c' * h1 * a'⁻¹, ?_, ?_⟩
    · rw [smul_mk, mk_eq]
      have : (c' * h1 * a'⁻¹ * a')⁻¹ * c' = h1⁻¹ := by group
      rw [this]
      exact H.inv_mem hh1
    · rw [smul_mk, mk_eq]
      have hd : d' = c' * (h1 * (a'⁻¹ * b') * h2) := by
        rw [← he]
        group
      have : (c' * h1 * a'⁻¹ * b')⁻¹ * d' = h2 := by
        rw [hd]
        group
      rw [this]
      exact hh2
