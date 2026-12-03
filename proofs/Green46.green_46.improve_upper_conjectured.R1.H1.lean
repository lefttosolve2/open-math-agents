import OMAReductions.R_Green46_green_46_improve_upper_conjectured_R1
import Mathlib

-- READY step Green46.green_46.improve_upper_conjectured.R1.H1 | PR 116785 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3s12x

lemma choose_k (c : ℝ) (hc : 0 < c) : ∃ k : ℕ, 1 / ((k : ℝ) + 1) < c := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
  refine ⟨m, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hc] at hm
  nlinarith

end LB3s12x

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Green46_green_46_improve_upper_conjectured_R1.H1 := by
  intro H
  choose N hN using H
  let K : ℕ → ℕ := fun x => Nat.findGreatest (fun k => N k ≤ x) x
  have hK1 : ∀ x, N 0 ≤ x → N (K x) ≤ x := fun x hx =>
    Nat.findGreatest_spec (P := fun k => N k ≤ x) (Nat.zero_le x) hx
  have hK2 : ∀ x k, k ≤ x → N k ≤ x → k ≤ K x := fun x k hk hNk =>
    Nat.le_findGreatest hk hNk
  refine ⟨fun x => 1 / ((K x : ℝ) + 1), ?_, ?_⟩
  · rw [Asymptotics.isLittleO_one_iff, tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (by positivity), ?_⟩
    intro a ha
    obtain ⟨k, hk⟩ := LB3s12x.choose_k a ha
    rw [eventually_atTop]
    refine ⟨max k (N k), fun x hx => ?_⟩
    have hkx : k ≤ x := le_trans (le_max_left _ _) hx
    have hNx : N k ≤ x := le_trans (le_max_right _ _) hx
    have := hK2 x k hkx hNx
    refine lt_of_le_of_lt ?_ hk
    have : (k : ℝ) ≤ K x := by exact_mod_cast this
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · rw [isBigO_iff]
    refine ⟨1, ?_⟩
    rw [eventually_atTop]
    refine ⟨N 0, fun x hx => ?_⟩
    have h := hN (K x) x (hK1 x hx)
    have h0 : (0 : ℝ) ≤ Green46.maxY x := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), one_mul]
    exact h
