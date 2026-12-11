import OMAReductions.R_Erdos456_erdos_456_parts_i_R2

-- Reduction by @dogaozden. Density argument by @muhuuh in #125721.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/125721 (via LTS Wiki)
open Filter

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_i_R2.H1 := by
  intro h
  let P := fun n ↦ Erdos456.m n < Erdos456.p n
  have b := @Nat.count_le P _
  generalize Nat.count P = c at *
  apply tendsto_order.2
  constructor <;> intro a ha
  · obtain ⟨M, hm⟩ := exists_nat_gt (1 / (1-a))
    rw [div_lt_iff₀ (by linarith)] at hm
    obtain ⟨K, hk⟩ := h M
    filter_upwards [eventually_ge_atTop K, eventually_gt_atTop 0] with n hn hp
    have e : (M:ℝ)*n ≤ M*c n+n := by exact_mod_cast hk n hn
    have pos : (0:ℝ)<n := by positivity
    rw [lt_div_iff₀ pos]
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact ((div_le_one (by positivity)).2 (by exact_mod_cast b (n := n))).trans_lt ha
