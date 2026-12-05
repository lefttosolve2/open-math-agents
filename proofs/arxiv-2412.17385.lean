import OMAStatements.S_arxiv_2412_17385
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_17385.main := by
  intro L _ _ K hK x y a b H hx hy hd
  have hne : (K : Set L).Nonempty := ⟨0, K.zero_mem⟩
  have hclosed : IsClosed (K : Set L) :=
    (completeSpace_coe_iff_isComplete.1 hK).isClosed
  have hA : ∀ w : L, w ∉ K → ∀ k : L, k ∈ K → Metric.infDist w (K : Set L) < dist w k := by
    intro w hw k hk
    have hwk : w - k ≠ 0 := by
      intro h
      apply hw
      rw [sub_eq_zero.1 h]
      exact hk
    obtain ⟨k', hk'⟩ := H (w - k) hwk
    have hmem : k + (k' : L) ∈ (K : Set L) := K.add_mem hk k'.2
    calc Metric.infDist w (K : Set L) ≤ dist w (k + (k' : L)) :=
          Metric.infDist_le_dist_of_mem hmem
      _ = ‖w - k - (k' : L)‖ := by rw [dist_eq_norm]; congr 1; ring
      _ < ‖w - k‖ := hk'
      _ = dist w k := (dist_eq_norm _ _).symm
  have ha : (a : L) ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_add] at hd
    exact absurd hd (not_le.2 (hA y hy b b.2))
  have hC : ∀ k : L, k ∈ K → dist ((a : L) * x + b) k = dist y k := by
    intro k hk
    have h1 := hA y hy k hk
    have hzy : dist ((a : L) * x + b) y < dist y k := by
      rw [dist_comm]; exact lt_of_le_of_lt hd h1
    apply le_antisymm
    · calc dist ((a : L) * x + b) k
          ≤ max (dist ((a : L) * x + b) y) (dist y k) := dist_triangle_max _ _ _
        _ = dist y k := max_eq_right hzy.le
    · by_contra hlt
      have hlt' : dist ((a : L) * x + b) k < dist y k := not_le.1 hlt
      have h3 := dist_triangle_max y ((a : L) * x + b) k
      have h2 : max (dist y ((a : L) * x + b)) (dist ((a : L) * x + b) k) < dist y k :=
        max_lt (lt_of_le_of_lt hd h1) hlt'
      exact absurd h3 (not_le.2 h2)
  have hD : Metric.infDist ((a : L) * x + b) (K : Set L) = Metric.infDist y (K : Set L) := by
    apply le_antisymm
    · exact (Metric.le_infDist hne).2 (fun k hk => by
        rw [← hC k hk]; exact Metric.infDist_le_dist_of_mem hk)
    · exact (Metric.le_infDist hne).2 (fun k hk => by
        rw [hC k hk]; exact Metric.infDist_le_dist_of_mem hk)
  have hnorm : 0 < ‖(a : L)‖ := norm_pos_iff.2 ha
  have hE : Metric.infDist ((a : L) * x + b) (K : Set L) =
      ‖(a : L)‖ * Metric.infDist x (K : Set L) := by
    apply le_antisymm
    · rw [← div_le_iff₀' hnorm]
      refine (Metric.le_infDist hne).2 (fun k hk => ?_)
      rw [div_le_iff₀' hnorm]
      have hmem : (a : L) * k + b ∈ (K : Set L) := K.add_mem (K.mul_mem a.2 hk) b.2
      calc Metric.infDist ((a : L) * x + b) (K : Set L)
          ≤ dist ((a : L) * x + b) ((a : L) * k + b) := Metric.infDist_le_dist_of_mem hmem
        _ = ‖(a : L)‖ * dist x k := by
            rw [dist_eq_norm, dist_eq_norm, ← norm_mul]; congr 1; ring
    · refine (Metric.le_infDist hne).2 (fun k hk => ?_)
      have hmem : (k - b) / (a : L) ∈ (K : Set L) := K.div_mem (K.sub_mem hk b.2) a.2
      have e : (a : L) * (x - (k - b) / (a : L)) = (a : L) * x + b - k := by
        rw [mul_sub, mul_div_cancel₀ _ ha]; ring
      calc ‖(a : L)‖ * Metric.infDist x (K : Set L)
          ≤ ‖(a : L)‖ * dist x ((k - b) / (a : L)) :=
            mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hmem) hnorm.le
        _ = dist ((a : L) * x + b) k := by
            rw [dist_eq_norm, dist_eq_norm, ← norm_mul, e]
  have hx0 : 0 < Metric.infDist x (K : Set L) := (hclosed.notMem_iff_infDist_pos hne).1 hx
  rw [eq_div_iff hx0.ne', ← hE, hD]
