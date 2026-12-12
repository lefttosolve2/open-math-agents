import OMAReductions.R_Erdos145_erdos_145_R1

open Filter Erdos145
open scoped Topology

namespace OMA.R_Erdos145_erdos_145_R1_H2_R1

-- A finite linear combination of fixed-gap frequencies.
def H1 : Prop :=
  ∀ a : ℝ, 11 / 3 ≤ a → ∀ K : ℝ, 1 ≤ K →
    ∃ b : ℝ, Tendsto (fun x : ℝ => 1 / x * ∑ n ∈ A x,
      let d := (s (n + 1) : ℝ) - s n
      if K < d then 0 else d ^ a) atTop (𝓝 b)

-- Only upper bounds, with constants allowed to depend on the integer order.
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, 1 / x * ∑ n ∈ A x, ((s (n + 1) : ℝ) - s n) ^ m ≤ C

theorem main : H1 → H2 → OMA.R_Erdos145_erdos_145_R1.H2 := by
  let gap (n : ℕ) : ℝ := (s (n + 1) : ℝ) - s n

  let avg (w : ℝ → ℝ) (x : ℝ) : ℝ :=
    1 / x * ∑ n ∈ A x, w (gap n)

  intro hfin hb a ha
  change ∃ b : ℝ, Tendsto (avg (fun d => d ^ a)) atTop (𝓝 b)
  obtain ⟨m, hm⟩ := exists_nat_gt (a + 1)
  obtain ⟨C, hC⟩ := hb m (by exact_mod_cast (show (4 : ℝ) ≤ m by linarith))
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε he
  obtain ⟨K, hK, hbig⟩ := exists_gt (max 1 (C / (ε / 4))) |>.imp
    (fun k hk => max_lt_iff.mp hk)
  have hk : 0 < K := by linarith
  let w : ℝ → ℝ := fun d => if K < d then 0 else d ^ a
  obtain ⟨b, h⟩ := hfin a ha K hK.le
  refine ⟨Metric.ball b (ε / 2), ?_, fun x hx y hy => ?_⟩
  · change ∀ᶠ x : ℝ in atTop, dist (avg (fun d => d ^ a) x) b < ε / 2
    filter_upwards [hC, eventually_gt_atTop (0 : ℝ),
      Metric.tendsto_nhds.mp h (ε / 4) (by positivity)] with x hc hx hw
    change avg (fun d => d ^ m) x ≤ C at hc
    change dist (avg w x) b < ε / 4 at hw
    have bound : K * (avg (fun d => d ^ a) x - avg w x) ≤ avg (fun d => d ^ m) x := by
      unfold avg
      rw [← mul_sub, mul_left_comm, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro n _
      have hd : 0 ≤ gap n := by
        unfold gap
        exact sub_nonneg.mpr (by exact_mod_cast
          (Nat.nth_strictMono Nat.squarefree_infinite).monotone (Nat.le_succ n))
      dsimp [w]
      split
      · rename_i hn
        rw [sub_zero]
        calc
          _ ≤ gap n * gap n ^ a := mul_le_mul_of_nonneg_right hn.le (by positivity)
          _ = gap n ^ (a + 1) := by rw [Real.rpow_add_one (by linarith : gap n ≠ 0), mul_comm]
          _ ≤ gap n ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hm.le
          _ = _ := Real.rpow_natCast _ _
      · rw [sub_self, mul_zero]
        positivity
    have low : avg w x ≤ avg (fun d => d ^ a) x := by
      unfold avg
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro n _
      dsimp [w]
      split
      · rename_i hn
        exact Real.rpow_nonneg (by linarith) _
      · exact le_rfl
    have up := (div_lt_iff₀ (by positivity : 0 < ε / 4)).mp hbig
    have small := lt_of_mul_lt_mul_left (bound.trans_lt (hc.trans_lt up)) hk.le
    rw [Real.dist_eq, abs_lt] at hw ⊢
    constructor <;> linarith
  · have hxy := dist_triangle_right x y b
    rw [Metric.mem_ball] at hx hy
    linarith

end OMA.R_Erdos145_erdos_145_R1_H2_R1
