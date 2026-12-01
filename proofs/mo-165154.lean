import OMAStatements.S_mo_165154
import Mathlib

open OMA.S_mo_165154 Set Filter
open scoped Topology

private lemma mixCost {n m : ℕ} {K : ConvexCone ℝ (Coord n)}
    {A : Coord n →ₗ[ℝ] Coord m} {c : Coord n →ₗ[ℝ] ℝ}
    {y z : Coord m} {u v a d : ℝ} (hu : u ∈ costs K A c y)
    (hv : v ∈ costs K A c z) (ha : 0 ≤ a) (hd : 0 ≤ d) (hs : a + d = 1) :
    a * u + d * v ∈ costs K A c (a • y + d • z) := by
  obtain ⟨x, hx, rfl, rfl⟩ := hu
  obtain ⟨w, hw, rfl, rfl⟩ := hv
  refine ⟨a • x + d • w, K.convex hx hw ha hd hs, ?_, ?_⟩ <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_165154.main := by
  intro n m K _ A c b _ hbound
  rw [mem_interior_iff_mem_nhds]
  constructor
  · intro h
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h
    have feas {y} (hy : y ∈ Metric.ball b r) : (costs K A c y).Nonempty := by
      obtain ⟨x, hx, rfl⟩ := hball hy
      exact ⟨c x, x, hx, rfl, rfl⟩
    obtain ⟨L, hL⟩ := hbound
    have bd {y} (hy : y ∈ Metric.ball b r) : BddBelow (costs K A c y) := by
      let z := b + b - y
      have hz : z ∈ Metric.ball b r := by
        rw [Metric.mem_ball, dist_eq_norm_sub, show z - b = b - y by dsimp [z]; abel, norm_sub_rev]
        exact (dist_eq_norm_sub y b) ▸ (Metric.mem_ball.mp hy)
      obtain ⟨v, hv⟩ := feas hz
      refine ⟨2 * L - v, ?_⟩
      intro u hu
      have hmix := mixCost hu hv (a := (1/2 : ℝ)) (d := (1/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      have he : (1/2 : ℝ) • y + (1/2 : ℝ) • z = b := by dsimp [z]; module
      rw [he] at hmix
      linarith [hL hmix]
    have hn := Metric.ball_mem_nhds b hr
    refine ⟨?_, ?_⟩
    · filter_upwards [hn] with y hy using ⟨feas hy, bd hy⟩
    have hc : ConvexOn ℝ (Metric.ball b r) (fun y => sInf (costs K A c y)) := by
      refine ⟨convex_ball b r, ?_⟩
      intro y hy z hz a d ha hd hs
      dsimp only
      simp only [smul_eq_mul]
      apply le_of_forall_pos_le_add
      intro e he
      obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt (feas hy) (lt_add_of_pos_right _ he)
      obtain ⟨v, hv, hvt⟩ := exists_lt_of_csInf_lt (feas hz) (lt_add_of_pos_right _ he)
      have hm := csInf_le (bd (convex_ball b r hy hz ha hd hs)) (mixCost hu hv ha hd hs)
      nlinarith [mul_le_mul_of_nonneg_left hut.le ha, mul_le_mul_of_nonneg_left hvt.le hd, congrArg (· * e) hs]
    exact (hc.continuousOn Metric.isOpen_ball).continuousAt hn
  · rintro ⟨h, _⟩
    filter_upwards [h] with y hy
    obtain ⟨v, x, hx, he, _⟩ := hy.1
    exact ⟨x, hx, he⟩
