import OMAReductions.R_Erdos1073_erdos_1073_R2
import Mathlib

-- READY step Erdos1073.erdos_1073.R2.H1 | PR 115385 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3s7x

open Nat Filter Asymptotics in
open scoped Classical in
theorem A_eq (x : ℕ) : Erdos1073.A x = (((Finset.range x).filter
    (fun u => u.Composite ∧ ∃ n, n ! + 1 ≡ 0 [MOD u])).card : ℝ) := by
  unfold Erdos1073.A
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext u
  simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_range]
  constructor
  · rintro ⟨hc, n, hn, hu⟩
    exact ⟨hu, hc, n, hn⟩
  · rintro ⟨hu, hc, n, hn⟩
    exact ⟨hc, n, hn, hu⟩

theorem rpow_eq (x a : ℕ) (hx : 2 ≤ x) :
    (a : ℝ) ≤ (x : ℝ) ^ (Real.log a / Real.log x) := by
  have hx1 : (1 : ℝ) < x := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hl : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
  rw [Real.rpow_def_of_pos hxpos, mul_div_cancel₀ _ hl]
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h; simp [(Real.exp_pos _).le]
  · rw [Real.exp_log (by exact_mod_cast h)]

end LB3s7x

open Nat Filter Asymptotics in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos1073_erdos_1073_R2.H1 := by
  intro h
  set a : ℕ → ℕ := fun x => ((Finset.range x).filter
    (fun u => u.Composite ∧ ∃ n, n ! + 1 ≡ 0 [MOD u])).card with ha
  have hA : ∀ x, Erdos1073.A x = (a x : ℝ) := fun x => LB3s7x.A_eq x
  have hale : ∀ x, a x ≤ x := fun x => by
    simp only [ha]
    calc _ ≤ (Finset.range x).card := Finset.card_filter_le _ _
      _ = x := Finset.card_range x
  refine ⟨fun x => if 2 ≤ x then Real.log (a x) / Real.log x else 0, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := h (⌈1 / ε⌉₊ + 1) (by omega)
    rw [Filter.eventually_atTop]
    refine ⟨max N 2, fun x hx => ?_⟩
    have hxN : N ≤ x := le_trans (le_max_left _ _) hx
    have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
    have hb : (a x) ^ (⌈1 / ε⌉₊ + 1) ≤ x := hN x hxN
    have hx1 : (1 : ℝ) < x := by exact_mod_cast hx2
    have hlx : 0 < Real.log x := Real.log_pos hx1
    simp only [hx2, if_true, Pi.one_apply, norm_one, mul_one]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_natCast_nonneg _) hlx.le),
      div_le_iff₀ hlx]
    rcases Nat.eq_zero_or_pos (a x) with h0 | h0
    · rw [h0]; simp; positivity
    · have h1 : ((a x : ℝ)) ^ (⌈1 / ε⌉₊ + 1) ≤ x := by exact_mod_cast hb
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      have h3 : 1 / ε ≤ ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.le_ceil (1 / ε)]
      have h4 := Real.log_natCast_nonneg (a x)
      have h5 : (1 / ε) * Real.log (a x) ≤ Real.log x :=
        le_trans (mul_le_mul_of_nonneg_right h3 h4) (by exact_mod_cast h2)
      have h6 : Real.log (a x) = ε * ((1 / ε) * Real.log (a x)) := by field_simp
      rw [h6]
      nlinarith [h5, hε]
  · intro x
    rw [hA]
    by_cases hx : 2 ≤ x
    · simp only [hx, if_true]
      exact LB3s7x.rpow_eq x (a x) hx
    · simp only [hx, if_false, Real.rpow_zero]
      have := hale x
      have : a x ≤ 1 := by omega
      exact_mod_cast this
