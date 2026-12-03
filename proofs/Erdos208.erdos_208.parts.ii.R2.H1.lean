import OMAReductions.R_Erdos208_erdos_208_parts_ii_R2
import Mathlib

-- READY step Erdos208.erdos_208.parts.ii.R2.H1 | PR 117709 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3e208b

lemma choose_k (c : ℝ) (hc : 0 < c) : ∃ k : ℕ, 1 / ((k : ℝ) + 1) < c := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
  refine ⟨m, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hc] at hm
  nlinarith

end LB3e208b

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_ii_R2.H1 := by
  intro H
  choose N hN using H
  let K : ℕ → ℕ := fun x => Nat.findGreatest (fun k => N k ≤ x) x
  have hK1 : ∀ x, N 0 ≤ x → N (K x) ≤ x := fun x hx =>
    Nat.findGreatest_spec (P := fun k => N k ≤ x) (Nat.zero_le x) hx
  have hK2 : ∀ x k, k ≤ x → N k ≤ x → k ≤ K x := fun x k hk hNk =>
    Nat.le_findGreatest hk hNk
  refine ⟨fun x => 1 / ((K x : ℝ) + 1), ?_, ?_⟩
  · show (fun x => 1 / ((K x : ℝ) + 1)) =o[atTop] (fun _ => (1 : ℝ))
    rw [Asymptotics.isLittleO_one_iff, tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (by positivity), ?_⟩
    intro a ha
    obtain ⟨k, hk⟩ := LB3e208b.choose_k a ha
    rw [eventually_atTop]
    refine ⟨max k (N k), fun x hx => ?_⟩
    have hkx : k ≤ x := le_trans (le_max_left _ _) hx
    have hNx : N k ≤ x := le_trans (le_max_right _ _) hx
    have := hK2 x k hkx hNx
    refine lt_of_le_of_lt ?_ hk
    have : (k : ℝ) ≤ K x := by exact_mod_cast this
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact hN (K n) n (hK1 n hn)
