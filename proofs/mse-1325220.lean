import OMAStatements.S_mse_1325220
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1325220.main := by
  intro a b c hab hbc hac h1 h2 h3
  obtain ⟨S1, hS1⟩ : ∃ S, S = a + b + c := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S, S = a ^ 2 + b ^ 2 + c ^ 2 := ⟨_, rfl⟩
  obtain ⟨S3, hS3⟩ : ∃ S, S = a ^ 3 + b ^ 3 + c ^ 3 := ⟨_, rfl⟩
  rw [← hS1] at h1
  rw [← hS2] at h2
  rw [← hS3] at h3
  have c1 : starRingEnd ℂ S1 = S1 := Complex.conj_eq_iff_im.mpr h1
  have c2 : starRingEnd ℂ S2 = S2 := Complex.conj_eq_iff_im.mpr h2
  have c3 : starRingEnd ℂ S3 = S3 := Complex.conj_eq_iff_im.mpr h3
  have key : ∀ x : ℂ, (x - a) * (x - b) * (x - c) = x ^ 3 - S1 * x ^ 2 + (S1 ^ 2 - S2) / 2 * x - (S1 ^ 3 - 3 * S1 * S2 + 2 * S3) / 6 := by
    intro x
    rw [hS1, hS2, hS3]
    ring
  have hconj : ∀ r : ℂ, (r - a) * (r - b) * (r - c) = 0 → (starRingEnd ℂ r - a) * (starRingEnd ℂ r - b) * (starRingEnd ℂ r - c) = 0 := by
    intro r hr
    rw [key] at hr ⊢
    have := congrArg (starRingEnd ℂ) hr
    simp only [map_sub, map_add, map_mul, map_div₀, map_pow, map_ofNat, map_zero, c1, c2, c3] at this
    exact this
  have mem : ∀ r s : ℂ, (r = a ∨ r = b ∨ r = c) → (s = a ∨ s = b ∨ s = c) → ‖r‖ = ‖s‖ → r = s := by
    intro r s hr hs he
    rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> first | rfl | exact absurd he hab | exact absurd he.symm hab | exact absurd he hbc | exact absurd he.symm hbc | exact absurd he hac | exact absurd he.symm hac
  have real : ∀ r : ℂ, (r = a ∨ r = b ∨ r = c) → r.im = 0 := by
    intro r hr
    have h0 : (r - a) * (r - b) * (r - c) = 0 := by
      rcases hr with rfl | rfl | rfl <;> ring
    have hc := hconj r h0
    have hs : starRingEnd ℂ r = a ∨ starRingEnd ℂ r = b ∨ starRingEnd ℂ r = c := by
      rcases mul_eq_zero.mp hc with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (Or.inl (sub_eq_zero.mp h))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h))
    exact Complex.conj_eq_iff_im.mp (mem _ _ hs hr (Complex.norm_conj r))
  exact ⟨real a (Or.inl rfl), real b (Or.inr (Or.inl rfl)), real c (Or.inr (Or.inr rfl))⟩
