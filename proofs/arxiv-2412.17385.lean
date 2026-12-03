import OMAStatements.S_arxiv_2412_17385
import Mathlib

namespace OMA.X_arxiv_2412_17385

open Metric
variable {L : Type} [NormedField L] [IsUltrametricDist L]

lemma strict_dist (K : Subfield L)
    (h : ∀ w : L, w ≠ 0 → ∃ k : K, ‖w - (k : L)‖ < ‖w‖)
    {y : L} (hy : y ∉ K) (k : L) (hk : k ∈ K) :
    infDist y (K : Set L) < dist y k := by
  have hn : y - k ≠ 0 := sub_ne_zero.mpr (fun e => hy (e.symm ▸ hk))
  obtain ⟨j, hj⟩ := h (y - k) hn
  apply (infDist_le_dist_of_mem (x := y) (K.add_mem hk j.property)).trans_lt
  simpa only [dist_eq_norm, sub_sub] using hj

lemma dist_eq_of_close (K : Subfield L)
    (h : ∀ w : L, w ≠ 0 → ∃ k : K, ‖w - (k : L)‖ < ‖w‖)
    {y z : L} (hy : y ∉ K) (hz : dist y z ≤ infDist y (K : Set L)) :
    infDist z (K : Set L) = infDist y (K : Set L) := by
  have hne : (K : Set L).Nonempty := ⟨0, K.zero_mem⟩
  apply le_antisymm
  · apply (le_infDist hne).mpr
    intro k hk
    apply (infDist_le_dist_of_mem hk).trans
    calc
      dist z k ≤ max (dist z y) (dist y k) := dist_triangle_max _ _ _
      _ = dist y k := max_eq_right (by rw [dist_comm z y]; exact hz.trans (infDist_le_dist_of_mem hk))
  · apply (le_infDist hne).mpr
    intro k hk
    by_contra! hh
    exact (strict_dist K h hy k hk).not_ge
      ((dist_triangle_max y z k).trans ((max_le_iff).mpr ⟨hz, hh.le⟩))

lemma infDist_affine (K : Subfield L) (a b : K) (ha : (a : L) ≠ 0) (x : L) :
    infDist ((a : L) * x + b) (K : Set L) = ‖(a : L)‖ * infDist x (K : Set L) := by
  have hne : (K : Set L).Nonempty := ⟨0, K.zero_mem⟩
  have hp : 0 < ‖(a : L)‖ := norm_pos_iff.mpr ha
  have he (j : L) : dist ((a : L) * x + b) ((a : L) * j + b) = ‖(a : L)‖ * dist x j := by
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul]
  apply le_antisymm
  · rw [mul_comm ‖(a : L)‖ (infDist x (K : Set L)), ← div_le_iff₀ hp]
    apply (le_infDist hne).mpr
    intro j hj
    rw [div_le_iff₀ hp, mul_comm (dist x j), ← he]
    exact infDist_le_dist_of_mem (K.add_mem (K.mul_mem a.property hj) b.property)
  · apply (le_infDist hne).mpr
    intro j hj
    let u := (j - (b : L)) / (a : L)
    have hu : u ∈ K := K.div_mem (K.sub_mem hj b.property) a.property
    have hu' : (a : L) * u + b = j := by
      dsimp only [u]
      field_simp
      ring
    rw [← hu', he]
    exact mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem hu) hp.le

end OMA.X_arxiv_2412_17385

open OMA.X_arxiv_2412_17385 Metric

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_17385.main := by
  intro L _ _ K _ x y a b h hx hy hz
  have hne : (K : Set L).Nonempty := ⟨0, K.zero_mem⟩
  have hc : IsClosed (K : Set L) := by
    have hi : Isometry ((↑) : K → L) := fun _ _ => rfl
    convert hi.isUniformInducing.isComplete_range.isClosed using 1
    exact Set.ext fun j => ⟨fun hj => ⟨⟨j, hj⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.property⟩
  have hp : 0 < infDist x (K : Set L) := (hc.notMem_iff_infDist_pos hne).mp hx
  have ha : (a : L) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hz
    exact (strict_dist K h hy b b.property).not_ge hz
  apply (eq_div_iff hp.ne').mpr
  rw [← infDist_affine K a b ha x, dist_eq_of_close K h hy hz]
