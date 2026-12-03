import OMAStatements.S_arxiv_2412_17385

namespace OMA.P_arxiv_2412_17385
open OMA.S_arxiv_2412_17385

theorem solution : ∀ (L : Type) [NormedField L] [IsUltrametricDist L] (K : Subfield L)
    [CompleteSpace K] (x y : L) (a b : K),
    (∀ w : L, w ≠ 0 → ∃ k : K, ‖w - (k : L)‖ < ‖w‖) →
    x ∉ K → y ∉ K →
    dist y ((a : L) * x + b) ≤ Metric.infDist y K →
    ‖(a : L)‖ = Metric.infDist y K / Metric.infDist x K := by
  intro L _ _ K _ x y a b himm hx hy hdist
  have hK_closed : IsClosed (K : Set L) :=
    IsComplete.isClosed (completeSpace_coe_iff_isComplete.mp inferInstance)
  have hK_ne : (K : Set L).Nonempty := ⟨0, K.zero_mem⟩
  have hinf_pos : ∀ z : L, z ∉ K → 0 < Metric.infDist z K := by
    intro z hz
    rw [lt_iff_le_and_ne]
    refine ⟨Metric.infDist_nonneg, fun h0 => hz ?_⟩
    exact (hK_closed.mem_iff_infDist_zero hK_ne).mpr h0.symm
  have hinf_x : 0 < Metric.infDist x K := hinf_pos x hx
  have hinf_y : 0 < Metric.infDist y K := hinf_pos y hy
  have hstrict : ∀ k : K, Metric.infDist y K < dist y (k : L) := by
    intro k
    have hne : y - (k : L) ≠ 0 := fun h => hy (by rw [sub_eq_zero.mp h]; exact k.2)
    obtain ⟨c, hc⟩ := himm (y - (k : L)) hne
    have hle : Metric.infDist y K ≤ dist y ((k + c : K) : L) :=
      Metric.infDist_le_dist_of_mem (k + c).2
    have hrew : dist y ((k + c : K) : L) = ‖(y - (k : L)) - (c : L)‖ := by
      rw [dist_eq_norm, Subring.coe_add, sub_add_eq_sub_sub]
    rw [hrew] at hle
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hle hc
  have ha0 : (a : L) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hdist
    exact not_lt_of_ge hdist (hstrict b)
  have hdist_eq : ∀ k : K, dist ((a : L) * x + b) (k : L) = dist y (k : L) := by
    intro k
    have hlt : dist ((a : L) * x + b) y < dist y (k : L) := by
      rw [dist_comm]
      exact lt_of_le_of_lt hdist (hstrict k)
    refine le_antisymm ?_ ?_
    · exact (IsUltrametricDist.dist_triangle_max ((a : L) * x + b) y (k : L)).trans
        (max_le hlt.le le_rfl)
    · have htri := IsUltrametricDist.dist_triangle_max y ((a : L) * x + b) (k : L)
      rw [dist_comm y ((a : L) * x + b)] at htri
      rcases le_max_iff.mp htri with hbad | hgood
      · exact absurd hbad (not_le_of_gt hlt)
      · exact hgood
  have hinf_eq : Metric.infDist ((a : L) * x + b) K = Metric.infDist y K := by
    unfold Metric.infDist
    congr 1
    refine iInf_congr fun k => ?_
    by_cases hk : k ∈ (K : Set L)
    · simp only [hk, iInf_pos, edist_dist]
      rw [hdist_eq ⟨k, hk⟩]
    · simp [hk]
  have hinf_scale : Metric.infDist ((a : L) * x + b) K = ‖(a : L)‖ * Metric.infDist x K := by
    have hnorm_pos : 0 < ‖(a : L)‖ := norm_pos_iff.mpr ha0
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' hnorm_pos]
      refine (Metric.le_infDist hK_ne).mpr fun k hk => ?_
      rw [div_le_iff₀' hnorm_pos]
      have hmem : (a : L) * k + (b : L) ∈ (K : Set L) := K.add_mem (K.mul_mem a.2 hk) b.2
      calc Metric.infDist ((a : L) * x + b) K
          ≤ dist ((a : L) * x + b) ((a : L) * k + b) := Metric.infDist_le_dist_of_mem hmem
        _ = ‖(a : L) * (x - k)‖ := by rw [dist_eq_norm]; congr 1; ring
        _ = ‖(a : L)‖ * dist x k := by rw [norm_mul, dist_eq_norm]
    · refine (Metric.le_infDist hK_ne).mpr fun k hk => ?_
      have hmem : (a : L)⁻¹ * (k - (b : L)) ∈ (K : Set L) :=
        K.mul_mem (K.inv_mem a.2) (K.sub_mem hk b.2)
      have hle := Metric.infDist_le_dist_of_mem (x := x) hmem
      calc ‖(a : L)‖ * Metric.infDist x K
          ≤ ‖(a : L)‖ * dist x ((a : L)⁻¹ * (k - b)) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
        _ = ‖(a : L) * (x - (a : L)⁻¹ * (k - b))‖ := by rw [dist_eq_norm, norm_mul]
        _ = dist ((a : L) * x + b) k := by
            rw [dist_eq_norm]
            congr 1
            field_simp [ha0]
            ring
  rw [hinf_scale] at hinf_eq
  rw [eq_div_iff (ne_of_gt hinf_x)]
  exact hinf_eq

end OMA.P_arxiv_2412_17385

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_17385.main := OMA.P_arxiv_2412_17385.solution
