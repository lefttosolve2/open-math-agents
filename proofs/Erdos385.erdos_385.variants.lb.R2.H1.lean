import OMAReductions.R_Erdos385_erdos_385_variants_lb_R2
import Mathlib

-- READY step Erdos385.erdos_385.variants.lb.R2.H1 | PR 115787 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3s11x

lemma e_bound (n j F : ℕ) (hj : 1 ≤ j) (hn : 1 ≤ n) (hF : n ≤ F)
    (h : (j - 1) ^ 2 * n ≤ j ^ 2 * (F - n) ^ 2) :
    max (1 - (((F : ℕ) : ℝ) - n) / √(n : ℝ)) 0 ≤ 1 / (j : ℝ) := by
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hnr.le
  have h' : (((j : ℝ) - 1)) ^ 2 * n ≤ (j : ℝ) ^ 2 * (((F : ℝ)) - n) ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).2 h
    push_cast [Nat.cast_sub hj, Nat.cast_sub hF] at this
    exact this
  have hd : (0 : ℝ) ≤ (F : ℝ) - n := by
    have : (n : ℝ) ≤ F := by exact_mod_cast hF
    linarith
  have h2 : (((j : ℝ) - 1) * √(n : ℝ)) ^ 2 ≤ ((j : ℝ) * ((F : ℝ) - n)) ^ 2 := by
    rw [mul_pow, mul_pow, hsq]; exact h'
  have h3 : ((j : ℝ) - 1) * √(n : ℝ) ≤ (j : ℝ) * ((F : ℝ) - n) :=
    (pow_le_pow_iff_left₀ (by nlinarith) (by positivity) two_ne_zero).1 h2
  refine max_le ?_ (by positivity)
  have h4 : 1 - 1 / (j : ℝ) ≤ ((F : ℝ) - n) / √(n : ℝ) := by
    rw [le_div_iff₀ hs]
    have : (1 - 1 / (j : ℝ)) * √(n : ℝ) = ((j : ℝ) - 1) * √(n : ℝ) / j := by field_simp
    rw [this, div_le_iff₀ hj0]
    linarith
  linarith

lemma choose_j (ε : ℝ) (hε : 0 < ε) : ∃ j : ℕ, 1 ≤ j ∧ 1 / (j : ℝ) < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  refine ⟨m + 1, by omega, ?_⟩
  have : 1 / ε < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at this
  linarith

end LB3s11x

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos385_erdos_385_variants_lb_R2.H1 := by
  intro h
  refine ⟨fun n => max (1 - (((Erdos385.F n : ℕ) : ℝ) - n) / √(n : ℝ)) 0, ?_, ?_⟩
  · rw [show (1 : ℕ → ℝ) = fun _ => 1 from rfl, Asymptotics.isLittleO_one_iff, tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (le_max_right _ _), ?_⟩
    intro a ha
    obtain ⟨j, hj, hja⟩ := LB3s11x.choose_j a ha
    obtain ⟨N, hN⟩ := h j hj
    rw [eventually_atTop]
    refine ⟨max N 1, fun n hn => ?_⟩
    have := LB3s11x.e_bound n j _ hj (le_trans (le_max_right _ _) hn) (hN n (le_trans (le_max_left _ _) hn)).1
      (hN n (le_trans (le_max_left _ _) hn)).2
    exact lt_of_le_of_lt this hja
  · intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hnr : (0 : ℝ) < n := by exact_mod_cast hn
      have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
      have h1 : (1 - max (1 - (((Erdos385.F n : ℕ) : ℝ) - n) / √(n : ℝ)) 0) ≤
          (((Erdos385.F n : ℕ) : ℝ) - n) / √(n : ℝ) := by
        rcases le_total (1 - (((Erdos385.F n : ℕ) : ℝ) - n) / √(n : ℝ)) 0 with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hs.le
      rw [div_mul_cancel₀ _ hs.ne'] at h2
      linarith
