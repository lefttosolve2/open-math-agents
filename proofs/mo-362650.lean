import OMAStatements.S_mo_362650
import Mathlib

open Set MeasureTheory Filter
open OMA.S_mo_362650

namespace OMA.X_mo_362650

private theorem no_bound {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (c : ℝ) (k : ℕ) (hk : 0 < k) :
    ¬ ∀ᵐ x ∂(volume.restrict Ω), 1 ≤ c * u Ω x ^ k := by
  intro h
  let A := {x | c * u Ω x ^ k < 1}
  have hu : Continuous (u Ω) := Metric.continuous_infDist_pt _
  have hA : IsOpen A :=
    isOpen_lt (continuous_const.mul (hu.pow k)) continuous_const
  have hAB : (Ω ∩ A).Nonempty := by
    by_cases hfr : (frontier Ω).Nonempty
    · obtain ⟨x, hx⟩ := hfr
      have hxA : x ∈ A := by
        change c * u Ω x ^ k < 1
        rw [u, Metric.infDist_zero_of_mem hx, zero_pow hk.ne', mul_zero]
        exact zero_lt_one
      obtain ⟨y, hyA, hyΩ⟩ := mem_closure_iff.mp (frontier_subset_closure hx) A hA hxA
      exact ⟨y, hyΩ, hyA⟩
    · obtain ⟨x, hx⟩ := hne
      refine ⟨x, hx, ?_⟩
      change c * u Ω x ^ k < 1
      rw [u, Set.not_nonempty_iff_eq_empty.mp hfr, Metric.infDist_empty,
        zero_pow hk.ne', mul_zero]
      exact zero_lt_one
  have hz : volume.restrict Ω A = 0 := by
    have h' := ae_iff.mp h
    simpa only [A, not_le] using h'
  rw [Measure.restrict_apply hA.measurableSet, inter_comm] at hz
  exact (ne_of_gt ((hΩ.inter hA).measure_pos volume hAB)) hz

end OMA.X_mo_362650

open OMA.X_mo_362650 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362650.main) := by
  rintro ⟨n, Ω, hΩ, _, hne, h | h⟩
  · obtain ⟨p, _, _, hp⟩ := h
    have h1 := (hp (fun _ => 1)).mpr (memLp_top_const (1 : ℝ))
    obtain ⟨_, c, _, hc⟩ := h1
    apply no_bound hΩ hne c 2 (by decide)
    simpa using hc
  · obtain ⟨f, _, _, ⟨c, _, hc⟩, heq⟩ :=
      (h (fun _ => 1)).mp (memLp_top_const (1 : ℝ))
    apply no_bound hΩ hne c 1 (by decide)
    filter_upwards [heq, ae_restrict_mem hΩ.measurableSet] with x hx hmem
    change (1 : ℝ) = f x at hx
    simpa [← hx] using hc x hmem
