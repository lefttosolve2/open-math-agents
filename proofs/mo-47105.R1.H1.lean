import OMAReductions.R_mo_47105_R1
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

namespace ApproximateFixed47105

open Filter Metric Set
open scoped Topology

/-- Scaling about an anchor turns the search for close graph pairs into a geometric bound. -/
theorem approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {T : E → Set E} (hne : C.Nonempty) (hb : Bornology.IsBounded C) (hconv : Convex ℝ C)
    (hvalues : ∀ x ∈ C, (T x).Nonempty ∧ T x ⊆ C)
    (hT : ∀ x ∈ C, ∀ y ∈ C, hausdorffEDist (T x) (T y) ≤ edist x y)
    (ε : ℝ) (hε : 0 < ε) : ∃ x ∈ C, ∃ y ∈ T x, dist x y < ε := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨B, hB⟩ := Metric.isBounded_iff.mp hb
  let D := max 1 (B+1)
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBD : B < D := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let δ := min (1/2 : ℝ) (ε/(2*D))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδu : δ ≤ 1/2 := min_le_left _ _
  let r := 1-δ
  let q := 1-δ/2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have hrq : r ≤ q := by dsimp [r,q]; linarith
  have hq : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  let G (x : E) := (1-r) • a + r • x
  have hG {x : E} (hx : x ∈ C) : G x ∈ C :=
    hconv ha hx (sub_nonneg.mpr hr1) hr (by ring)
  have hdist (x y : E) : dist (G x) (G y) = r * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    have h : G x - G y = r • (x-y) := by dsimp [G]; module
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  have hg (n : ℕ) : ∃ u ∈ C, ∃ v ∈ T (G u), dist u v < q^n * D := by
    induction n with
    | zero =>
      obtain ⟨v, hv⟩ := (hvalues (G a) (hG ha)).1
      exact ⟨a, ha, v, hv, by simpa only [pow_zero, one_mul] using
        (hB ha ((hvalues (G a) (hG ha)).2 hv)).trans_lt hBD⟩
    | succ n ih =>
      obtain ⟨u, hu, v, hv, huv⟩ := ih
      have hvC := (hvalues (G u) (hG hu)).2 hv
      have hlt : dist (G u) (G v) < q^(n+1)*D := by
        rw [hdist, pow_succ]
        calc
          _ ≤ q * dist u v := mul_le_mul_of_nonneg_right hrq dist_nonneg
          _ < q * (q^n*D) := mul_lt_mul_of_pos_left huv hq
          _ = _ := by ring
      have hPos : 0 < q^(n+1)*D := by positivity
      have hHaus : hausdorffEDist (T (G u)) (T (G v)) < ENNReal.ofReal (q^(n+1)*D) := by
        refine (hT (G u) (hG hu) (G v) (hG hvC)).trans_lt ?_
        rw [edist_dist]
        exact (ENNReal.ofReal_lt_ofReal_iff hPos).2 hlt
      obtain ⟨w, hw, hvw⟩ := exists_edist_lt_of_hausdorffEDist_lt hv hHaus
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hPos] at hvw
      exact ⟨v, hvC, w, hw, hvw⟩
  have hlim : Tendsto (fun n : ℕ => q^n * D) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).mul_const D
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨u, hu, v, hv, huv⟩ := hg n
  have hshift : dist (G u) u ≤ ε/2 := by
    have hdiff : G u - u = δ • (a-u) := by dsimp [G,r]; module
    have hδD : δ * D ≤ ε / 2 := by
      have h : δ ≤ (ε/2)/D := by
        simpa only [div_div] using (min_le_right (1/2 : ℝ) (ε/(2*D)))
      exact (le_div_iff₀ hD).mp h
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hδ, ← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left ((hB ha hu).trans hBD.le) hδ.le).trans hδD
  refine ⟨G u, hG hu, v, hv, ?_⟩
  have hclose : dist u v < ε/2 := huv.trans hn
  exact (dist_triangle (G u) u v).trans_lt (by linarith)

end ApproximateFixed47105

theorem OMA.solution : OMA.R_mo_47105_R1.H1 := by
  intro C T hne hb hconv hvalues hT ε hε
  exact ApproximateFixed47105.approx hne hb hconv hvalues hT ε hε
