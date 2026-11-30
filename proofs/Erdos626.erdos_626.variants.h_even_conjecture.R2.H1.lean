import OMAReductions.R_Erdos626_erdos_626_variants_h_even_conjecture_R2
import Mathlib

-- READY step Erdos626.erdos_626.variants.h_even_conjecture.R2.H1 | PR 116895 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3s12x

lemma lo_aux (x h : ℝ) (hx : 1 ≤ x) (h0 : 0 ≤ h) (m j : ℕ) (hj : 0 < j)
    (H : x ^ (2 * j) ≤ h ^ (j * (m + 2)) * x ^ (m + 2)) :
    x ^ (2 / ((m : ℝ) + 2) - 1 / (j : ℝ)) ≤ h := by
  have hx0 : 0 < x := by linarith
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  set a := x ^ (2 / ((m : ℝ) + 2) - 1 / (j : ℝ)) with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg hx0.le _
  have e : a ^ (j * (m + 2)) * x ^ (m + 2) = x ^ (2 * j) := by
    have e1 : a ^ (j * (m + 2)) = x ^ (((2 * j : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ)) := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      congr 1
      push_cast
      field_simp
    rw [e1, ← Real.rpow_natCast x (m + 2), ← Real.rpow_add hx0, ← Real.rpow_natCast x (2 * j)]
    congr 1
    ring
  have hxp : 0 < x ^ (m + 2) := by positivity
  have h2 : a ^ (j * (m + 2)) ≤ h ^ (j * (m + 2)) := by
    refine le_of_mul_le_mul_right ?_ hxp
    rw [e]; exact H
  exact (pow_le_pow_iff_left₀ ha0 h0 (by positivity)).1 h2

lemma hi_aux (x h : ℝ) (hx : 1 ≤ x) (h0 : 0 ≤ h) (m j : ℕ) (hm : 0 < m) (hj : 0 < j)
    (H : h ^ (j * m) ≤ x ^ (2 * j + m)) :
    h ≤ x ^ (2 / (m : ℝ) + 1 / (j : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set b := x ^ (2 / (m : ℝ) + 1 / (j : ℝ)) with hb
  have hb0 : 0 ≤ b := Real.rpow_nonneg hx0.le _
  have e : b ^ (j * m) = x ^ (2 * j + m) := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast x (2 * j + m)]
    congr 1
    push_cast
    field_simp
  have h2 : h ^ (j * m) ≤ b ^ (j * m) := by rw [e]; exact H
  exact (pow_le_pow_iff_left₀ h0 hb0 (by positivity)).1 h2

lemma choose_j (ε : ℝ) (hε : 0 < ε) : ∃ j : ℕ, 0 < j ∧ 1 / (j : ℝ) ≤ ε := by
  refine ⟨⌈1 / ε⌉₊ + 1, Nat.succ_pos _, ?_⟩
  have h1 : 1 / ε ≤ ⌈1 / ε⌉₊ := Nat.le_ceil _
  have hpos : (0 : ℝ) < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  push_cast
  have : 1 ≤ ε * (⌈1 / ε⌉₊ : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1 hε.le
    rwa [mul_one_div_cancel hε.ne'] at this
  nlinarith

end LB3s12x

open Filter in
theorem OMA.solution : OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R2.H1 := by
  intro H m hm hm2 ε hε
  obtain ⟨j, hj, hjε⟩ := LB3s12x.choose_j ε hε
  have hmpos : 0 < m := by omega
  refine ((H m hm hm2 j hj).and (eventually_ge_atTop 1)).mono ?_
  rintro n ⟨⟨h1, h2⟩, hn⟩
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1' : (n : ℝ) ^ (2 * j) ≤ (Erdos626.h m n : ℝ) ^ (j * (m + 2)) * (n : ℝ) ^ (m + 2) := by
    exact_mod_cast h1
  have h2' : (Erdos626.h m n : ℝ) ^ (j * m) ≤ (n : ℝ) ^ (2 * j + m) := by exact_mod_cast h2
  have hh : (0 : ℝ) ≤ Erdos626.h m n := Nat.cast_nonneg _
  constructor
  · refine le_trans (Real.rpow_le_rpow_of_exponent_le hx (show 2 / ((m : ℝ) + 2) - ε ≤ 2 / ((m : ℝ) + 2) - 1 / (j : ℝ) by linarith)) ?_
    exact LB3s12x.lo_aux _ _ hx hh m j hj h1'
  · refine le_trans (LB3s12x.hi_aux _ _ hx hh m j hmpos hj h2') ?_
    exact Real.rpow_le_rpow_of_exponent_le hx (show 2 / (m : ℝ) + 1 / (j : ℝ) ≤ 2 / (m : ℝ) + ε by linarith)
