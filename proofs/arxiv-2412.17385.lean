import OMAStatements.S_arxiv_2412_17385
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_17385.main := by
  intro L _ _ K _ x y a b himm hx hy hdist
  have hne : (K : Set L).Nonempty := ⟨0, K.zero_mem⟩
  have hcl : IsClosed (K : Set L) :=
    (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace K)).isClosed
  -- non-attainment
  have hna : ∀ z : L, z ∉ K → ∀ k ∈ K, Metric.infDist z K < dist z k := by
    intro z hz k hk
    have hw : z - k ≠ 0 := by
      intro h; apply hz; rw [sub_eq_zero.mp h]; exact hk
    obtain ⟨k', hk'⟩ := himm (z - k) hw
    have hmem : k + (k' : L) ∈ (K : Set L) := K.add_mem hk k'.2
    calc Metric.infDist z K ≤ dist z (k + k') := Metric.infDist_le_dist_of_mem hmem
      _ = ‖z - k - k'‖ := by rw [dist_eq_norm]; ring_nf
      _ < ‖z - k‖ := hk'
      _ = dist z k := (dist_eq_norm z k).symm
  set dy := Metric.infDist y K with hdy
  set z := (a : L) * x + b with hz
  -- infDist z K = dy
  have hzlow : dy ≤ Metric.infDist z K := by
    rw [Metric.le_infDist hne]
    intro k hk
    by_contra hc
    push Not at hc
    have h1 : dist y k ≤ max (dist y z) (dist z k) := IsUltrametricDist.dist_triangle_max _ _ _
    have h2 := hna y hy k hk
    have : max (dist y z) (dist z k) ≤ dy := max_le hdist hc.le
    linarith
  have hzup : Metric.infDist z K ≤ dy := by
    by_contra hc
    push Not at hc
    obtain ⟨k, hk, hk2⟩ := (Metric.infDist_lt_iff hne).mp hc
    have h1 : dist z k ≤ max (dist z y) (dist y k) := IsUltrametricDist.dist_triangle_max _ _ _
    have h3 := Metric.infDist_le_dist_of_mem (x := z) hk
    rw [dist_comm z y] at h1
    have : max (dist y z) (dist y k) < Metric.infDist z K := max_lt (by linarith) hk2
    linarith
  have hzeq : Metric.infDist z K = dy := le_antisymm hzup hzlow
  -- a ≠ 0
  have ha : (a : L) ≠ 0 := by
    intro h0
    have hb := hna y hy b b.2
    rw [hz, h0, zero_mul, zero_add] at hdist
    linarith
  have hna0 : 0 < ‖(a : L)‖ := norm_pos_iff.mpr ha
  have hdx : 0 < Metric.infDist x K := (hcl.notMem_iff_infDist_pos hne).mp hx
  -- scaling
  have hsc : ∀ k : L, dist z ((a : L) * k + b) = ‖(a : L)‖ * dist x k := by
    intro k
    rw [hz, dist_eq_norm, dist_eq_norm, ← norm_mul]; ring_nf
  have hzs : Metric.infDist z K = ‖(a : L)‖ * Metric.infDist x K := by
    apply le_antisymm
    · by_contra hc
      push Not at hc
      have hlt : Metric.infDist x K < Metric.infDist z K / ‖(a : L)‖ := by
        rw [lt_div_iff₀ hna0]; linarith
      obtain ⟨k, hk, hk2⟩ := (Metric.infDist_lt_iff hne).mp hlt
      have hmem : (a : L) * k + b ∈ (K : Set L) := K.add_mem (K.mul_mem a.2 hk) b.2
      have h3 := Metric.infDist_le_dist_of_mem (x := z) hmem
      rw [hsc, ← lt_div_iff₀' hna0] at *
      have : ‖(a : L)‖ * dist x k < Metric.infDist z K := by
        rw [mul_comm, ← lt_div_iff₀ hna0]; exact hk2
      linarith
    · rw [Metric.le_infDist hne]
      intro k' hk'
      have hk : ((k' - b) / a : L) ∈ (K : Set L) := K.div_mem (K.sub_mem hk' b.2) a.2
      have e : (a : L) * ((k' - b) / a) + b = k' := by field_simp; ring
      have := hsc ((k' - b) / a)
      rw [e] at this
      rw [this]
      exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hk) (norm_nonneg _)
  rw [eq_div_iff (ne_of_gt hdx), ← hzeq, hzs]
