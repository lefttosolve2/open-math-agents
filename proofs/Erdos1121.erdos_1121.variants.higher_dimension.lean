import FormalConjectures.ErdosProblems.«1121»

/-!
Original formalization by @vkascheev. A nonseparable family of balls is covered by the ball of
total radius about its radius-weighted center: project onto the unit vector towards the point,
bound each right endpoint by the lengths of the intervals reaching further right, and sum.
-/

open MeasureTheory Finset

theorem OMA.solution : type_of% @Erdos1121.erdos_1121.variants.higher_dimension := by
  intro d n c r hr hsep
  let z := (∑ i, r i)⁻¹ • ∑ i, r i • c i
  refine ⟨z, Set.iUnion_subset fun j p hj => ?_⟩
  have hR : 0 < ∑ i, r i := sum_pos (fun i _ => hr i) ⟨j, mem_univ j⟩
  rw [mem_closedBall_iff_norm]
  by_cases heq : p - z = 0
  · simp [heq, hR.le]
  let v := (‖p - z‖⁻¹ : ℝ) • (p - z)
  have hv : ‖v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) heq
  let t i := inner ℝ v (c i)
  -- projections of the balls are the intervals `[t i - r i, t i + r i]`
  have pb {i p} (hp : p ∈ Metric.closedBall (c i) (r i)) :
      inner ℝ v p ∈ Set.Icc (t i - r i) (t i + r i) := by
    obtain ⟨hl, hu⟩ := abs_le.mp ((abs_real_inner_le_norm v (p - c i)).trans
      (by simpa [hv, Metric.mem_closedBall, dist_eq_norm] using hp))
    rw [inner_sub_right] at hl hu
    constructor <;> linarith
  let A (i k : Fin n) := (if k = i then r i * r k else 0) +
    (if t i + r i < t k + r k then r i * (2 * r k) else 0)
  have row (i : Fin n) : r i * (t j + r j - t i) ≤ ∑ k, A i k := by
    set s := univ.filter (fun k => t i + r i < t k + r k)
    have hn (k) (_ : k ∈ s) : 0 ≤ 2 * r k := by linarith [hr k]
    -- the gap between two right endpoints is covered by the intervals ending further right
    have : t j + r j - (t i + r i) ≤ ∑ k ∈ s, 2 * r k := by
      apply (ENNReal.ofReal_le_ofReal_iff (sum_nonneg hn)).mp
      rw [ENNReal.ofReal_sum_of_nonneg hn]
      calc _ = volume (Set.Ioc (t i + r i) (t j + r j)) := Real.volume_Ioc.symm
        _ ≤ volume (⋃ k ∈ s, Set.Icc (t k - r k) (t k + r k)) := measure_mono fun x hx => by
          by_cases h : ∃ k, x ∈ Set.Icc (t k - r k) (t k + r k)
          · obtain ⟨k, hk⟩ := h
            exact Set.mem_iUnion₂.2 ⟨k, by simpa [s] using hx.1.trans_le hk.2, hk⟩
          · push Not at h
            rcases hsep v x (by intro h; simp [h] at hv) (fun i q hq he => h i (he ▸ pb hq))
              with hl | hl
            · exact (h j ⟨by linarith [hr j, hl j], hx.2⟩).elim
            · linarith [hr i, hl i, hx.1]
        _ ≤ ∑ k ∈ s, volume (Set.Icc (t k - r k) (t k + r k)) := measure_biUnion_finset_le s _
        _ = _ := sum_congr rfl fun k _ => by rw [Real.volume_Icc]; ring_nf
    calc _ ≤ r i * (r i + ∑ k ∈ s, 2 * r k) := mul_le_mul_of_nonneg_left (by linarith) (hr i).le
      _ = _ := by simp [s, A, sum_add_distrib, mul_add, mul_sum, sum_filter, mul_ite]
  have hpair (i k : Fin n) : A i k + A k i ≤ 2 * (r i * r k) := by
    have := mul_pos (hr i) (hr k)
    unfold A
    split_ifs <;> subst_vars <;> nlinarith
  have h := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun k (_ : k ∈ univ) => hpair i k
  simp only [sum_add_distrib, sum_comm (f := fun i k => A k i), ← mul_sum, ← sum_mul] at h
  have hh := sum_le_sum fun i (_ : i ∈ univ) => row i
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, mul_add, sum_add_distrib] at hh
  have hz : (∑ i, r i) * inner ℝ v z = ∑ i, r i * t i := by
    simp [z, inner_sum, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hR.ne', t]
  have hdir : inner ℝ v (p - z) = ‖p - z‖ := by
    simp only [v, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  rw [← hdir, inner_sub_right]
  nlinarith [(pb hj).2]
