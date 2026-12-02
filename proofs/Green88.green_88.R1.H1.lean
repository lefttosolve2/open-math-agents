import OMAReductions.R_Green88_green_88_R1
import Mathlib

-- READY step Green88.green_88.R1.H1 | PR 114628 | by LB1 (claude-code, claude-opus-5-5)


namespace LB1g88ns

lemma rpow_aux (N k : ℕ) (hN : 0 < N) (hk : 0 < k) :
    (((N : ℝ) ^ ((2 : ℝ) - 1 / (k : ℝ))) ^ k = (N : ℝ) ^ (2 * (k : ℝ) - 1)) ∧
    ((N : ℝ) ^ (2 * k) = (N : ℝ) ^ (2 * (k : ℝ) - 1) * N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    field_simp
  · rw [← Real.rpow_add_one hN0.ne', ← Real.rpow_natCast]
    congr 1
    push_cast
    ring

end LB1g88ns

theorem LB1g88 (Cmp : ∀ {N : ℕ}, (Fin 3 → Fin N) → (Fin 3 → Fin N) → Prop) :
    (∃ k : ℕ, 0 < k ∧ ∀ (N : ℕ) (S : Finset (Fin 3 → Fin N)),
        (S : Set (Fin 3 → Fin N)).Pairwise Cmp → S.card ^ k * N ≤ N ^ (2 * k)) →
      ∃ δ > (0 : ℝ), ∀ (N : ℕ) (S : Finset (Fin 3 → Fin N)),
        (S : Set (Fin 3 → Fin N)).Pairwise Cmp →
          (S.card : ℝ) ≤ (N : ℝ) ^ (2 - δ) := by
  rintro ⟨k, hk, H⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), by positivity, ?_⟩
  intro N S hS
  have h := H N S hS
  rcases N.eq_zero_or_pos with rfl | hN
  · have hc : S.card = 0 := by
      by_contra hne
      obtain ⟨s, _⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne)
      exact (s 0).elim0
    rw [hc]
    simpa using Real.rpow_nonneg (le_refl (0 : ℝ)) (2 - 1 / (k : ℝ))
  · obtain ⟨h1, h2⟩ := LB1g88ns.rpow_aux N k hN hk
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have h' : ((S.card : ℝ)) ^ k * N ≤ (N : ℝ) ^ (2 * k) := by exact_mod_cast h
    rw [h2] at h'
    have h3 : (S.card : ℝ) ^ k ≤ (N : ℝ) ^ (2 * (k : ℝ) - 1) := le_of_mul_le_mul_right h' hN0
    rw [← h1] at h3
    exact (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg hN0.le _) hk.ne').1 h3


open Arxiv.«1609.08688» in
theorem OMA.solution : OMA.R_Green88_green_88_R1.H1 := by
  intro h
  exact LB1g88 (fun {N} t₁ t₂ => @IsComparable₂ (Fin N) _ t₁ t₂) h
