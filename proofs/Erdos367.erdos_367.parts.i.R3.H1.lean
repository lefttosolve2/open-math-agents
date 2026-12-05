import OMAReductions.R_Erdos367_erdos_367_parts_i_R3
import Mathlib

-- READY step Erdos367.erdos_367.parts.i.R3.H1 | PR 117511 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3s16x

lemma choose_k (c : ℝ) (hc : 0 < c) : ∃ k : ℕ, 1 / ((k : ℝ) + 1) < c := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
  refine ⟨m, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hc] at hm
  nlinarith

lemma key (P n K : ℕ) (h : P ^ (K + 1) ≤ n ^ (2 * (K + 1) + 1)) :
    (P : ℝ) ≤ (n : ℝ) ^ (2 + 1 / ((K : ℝ) + 1)) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hy : 0 ≤ (n : ℝ) ^ (2 + 1 / ((K : ℝ) + 1)) := Real.rpow_nonneg hn0 _
  rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg P) hy (Nat.succ_ne_zero K)]
  have h2 : ((n : ℝ) ^ (2 + 1 / ((K : ℝ) + 1))) ^ (K + 1) = (n : ℝ) ^ (2 * (K + 1) + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
    have h3 : (2 + 1 / ((K : ℝ) + 1)) * ((K + 1 : ℕ) : ℝ) = ((2 * (K + 1) + 1 : ℕ) : ℝ) := by
      push_cast; field_simp
    rw [h3, Real.rpow_natCast]
  rw [h2]
  exact_mod_cast h

end LB3s16x

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos367_erdos_367_parts_i_R3.H1 := by
  intro H k hk
  choose N hN using H k hk
  let K : ℕ → ℕ := fun x => Nat.findGreatest (fun j => N j ≤ x) x
  have hK1 : ∀ x, N 0 ≤ x → N (K x) ≤ x := fun x hx =>
    Nat.findGreatest_spec (P := fun j => N j ≤ x) (Nat.zero_le x) hx
  have hK2 : ∀ x j, j ≤ x → N j ≤ x → j ≤ K x := fun x j hj hNj =>
    Nat.le_findGreatest hj hNj
  refine ⟨fun x => 1 / ((K x : ℝ) + 1), ?_, ?_⟩
  · show (fun x => 1 / ((K x : ℝ) + 1)) =o[atTop] (fun _ : ℕ => (1 : ℝ))
    rw [Asymptotics.isLittleO_one_iff, tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (by positivity), ?_⟩
    intro a ha
    obtain ⟨j, hj⟩ := LB3s16x.choose_k a ha
    rw [eventually_atTop]
    refine ⟨max j (N j), fun x hx => ?_⟩
    have hjx : j ≤ x := le_trans (le_max_left _ _) hx
    have hNx : N j ≤ x := le_trans (le_max_right _ _) hx
    have := hK2 x j hjx hNx
    refine lt_of_le_of_lt ?_ hj
    have : (j : ℝ) ≤ K x := by exact_mod_cast this
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · rw [eventually_atTop]
    refine ⟨N 0, fun x hx => ?_⟩
    exact LB3s16x.key _ _ _ (hN (K x) x (hK1 x hx)).2
