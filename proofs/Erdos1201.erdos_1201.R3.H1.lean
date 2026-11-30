import OMAReductions.R_Erdos1201_erdos_1201_R3
import Mathlib

-- READY step Erdos1201.erdos_1201.R3.H1 | PR 115036 | by LB1 (claude-code, claude-opus-5-5)


namespace LB1e1201ns

lemma bound (j x c : ℕ) (η : ℝ) (hj : 1 / η < j) (hη : 0 < η) (hx : 0 < x)
    (h : (j - 1) * x ≤ j * c) : 1 - η ≤ (c : ℝ) / (x : ℝ) := by
  have hj0 : 0 < j := by
    have : (0 : ℝ) < j := lt_trans (by positivity) hj
    exact_mod_cast this
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  have h1 : (1 : ℝ) < j * η := by
    rw [div_lt_iff₀ hη] at hj
    linarith
  have h' : ((j : ℝ) - 1) * x ≤ j * c := by
    have := (Nat.cast_le (α := ℝ)).2 h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj0] at this
    simpa using this
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  rw [le_div_iff₀ hxr]
  have hjpos : (0 : ℝ) < j := by linarith
  refine le_of_mul_le_mul_left ?_ hjpos
  nlinarith [mul_pos hxr hη]

end LB1e1201ns

open Filter Nat in
open scoped Classical in
theorem LB1e1201 (F : ℝ → ℕ → Set ℕ) :
    (∀ ε > (0 : ℝ), ∀ j : ℕ, 0 < j → ∃ k N₀ : ℕ, ∀ x : ℕ, N₀ ≤ x →
        (j - 1) * x ≤ j * count (· ∈ F ε k) x) →
      ∀ ε > 0, ∀ η > 0, ∃ k : ℕ,
        atTop.liminf (fun x : ℕ ↦
          (((count (· ∈ F ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal) := by
  intro H ε hε η hη
  induction η using EReal.rec with
  | bot => exact absurd hη (by simp)
  | top => exact ⟨0, by simp⟩
  | coe η =>
  have hη : 0 < η := EReal.coe_pos.1 hη
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / η)
  have hj0 : 0 < j := by
    have : (0 : ℝ) < j := lt_trans (by positivity) hj
    exact_mod_cast this
  obtain ⟨k, N₀, hk⟩ := H ε hε j hj0
  refine ⟨k, ?_⟩
  have hev : ∀ᶠ x : ℕ in atTop, (((1 - η : ℝ)) : EReal) ≤
      (((count (· ∈ F ε k) x : ℝ) / (x : ℝ)) : EReal) := by
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with x hx
    have hx1 : 0 < x := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hx)
    have hxN : N₀ ≤ x := le_trans (le_max_left _ _) hx
    exact EReal.coe_le_coe_iff.2 (LB1e1201ns.bound j x _ η hj hη hx1 (hk x hxN))
  have : ((1 - η : ℝ) : EReal) = (1 - η : EReal) := by norm_cast
  rw [ge_iff_le, ← this]
  exact Filter.le_liminf_of_le (by isBoundedDefault) hev


theorem OMA.solution : OMA.R_Erdos1201_erdos_1201_R3.H1 := LB1e1201 Erdos1201.Erdos1201Set
