import OMAStatements.S_mo_504132
import Mathlib

namespace OMA.P_mo_504132

open Set Filter Metric
open scoped Topology ENNReal

lemma part1 {X : Type*} {Y : Type*} {ι : Type*} [MetricSpace X] [MetricSpace Y] (l : Filter ι)
    (A : ι → Set X) (S : Set X) (f : X → Y) (hS : IsClosed S) (hf : Continuous f)
    (hK : ∀ (z : Y) (r : ℝ≥0∞), r ≠ ∞ → IsCompact (f ⁻¹' Metric.closedEBall z r))
    (hW : ∀ x : X, Tendsto (fun i => infEDist x (A i)) l (𝓝 (infEDist x S))) (y : Y) :
    Tendsto (fun i => infEDist y (closure (f '' A i))) l
      (𝓝 (infEDist y (closure (f '' S)))) := by
  simp only [infEDist_closure]
  refine tendsto_order.2 ⟨?_, ?_⟩
  · -- lower bound, by compactness of the preimage of a closed ball
    intro c hc
    by_contra h
    rw [Filter.not_eventually] at h
    simp only [not_lt] at h
    obtain ⟨c', hcc', hc'⟩ := exists_between hc
    have hc'top : c' ≠ ∞ := ne_top_of_lt hc'
    have hKc : IsCompact (f ⁻¹' Metric.closedEBall y c') := hK y c' hc'top
    have hdisj : ∀ x ∈ f ⁻¹' Metric.closedEBall y c', x ∉ S := by
      intro x hx hxS
      have h1 : edist y (f x) ≤ c' := mem_closedEBall'.1 hx
      have h2 : infEDist y (f '' S) ≤ edist y (f x) :=
        infEDist_le_edist_of_mem (mem_image_of_mem f hxS)
      exact absurd (lt_of_lt_of_le hc' (h2.trans h1)) (lt_irrefl _)
    have hex : ∀ x ∈ f ⁻¹' Metric.closedEBall y c',
        ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ᶠ i in l, ε < infEDist x (A i) := by
      intro x hx
      have hpos : 0 < infEDist x S := by
        rw [infEDist_pos_iff_notMem_closure, hS.closure_eq]
        exact hdisj x hx
      obtain ⟨ε, hε0, hε⟩ := exists_between hpos
      exact ⟨ε, hε0, (tendsto_order.1 (hW x)).1 ε hε⟩
    choose! ε hε0 hε using hex
    obtain ⟨t, ht, htcov⟩ := hKc.elim_nhds_subcover (fun x => eball x (ε x))
      (fun x hx => isOpen_eball.mem_nhds (mem_eball_self (hε0 x hx)))
    have hev : ∀ᶠ i in l, ∀ x ∈ t, ε x < infEDist x (A i) :=
      (Filter.eventually_all_finset t).2 fun x hx => hε x (ht x hx)
    obtain ⟨i, hi, hit⟩ := (h.and_eventually hev).exists
    have hlt : infEDist y (f '' A i) < c' := lt_of_le_of_lt hi hcc'
    obtain ⟨z, ⟨a, ha, rfl⟩, hz⟩ := infEDist_lt_iff.1 hlt
    have haK : a ∈ f ⁻¹' Metric.closedEBall y c' := mem_closedEBall'.2 hz.le
    obtain ⟨x, hxt, hax⟩ := Set.mem_iUnion₂.1 (htcov haK)
    have h1 : edist a x < ε x := mem_eball.1 hax
    have h2 : infEDist x (A i) ≤ edist x a := infEDist_le_edist_of_mem ha
    rw [edist_comm] at h2
    exact lt_irrefl _ (lt_of_le_of_lt h2 (h1.trans (hit x hxt)))
  · -- upper bound, by continuity of f at a near-optimal point of S
    intro c hc
    obtain ⟨z, ⟨s, hs, rfl⟩, hz⟩ := infEDist_lt_iff.1 hc
    have hU : IsOpen {x : X | edist y (f x) < c} :=
      isOpen_lt (continuous_const.edist hf) continuous_const
    obtain ⟨ε, hε0, hεU⟩ := EMetric.isOpen_iff.1 hU s hz
    have h0 : infEDist s S = 0 := infEDist_zero_of_mem hs
    have hev : ∀ᶠ i in l, infEDist s (A i) < ε :=
      (tendsto_order.1 (hW s)).2 ε (by rw [h0]; exact hε0)
    filter_upwards [hev] with i hi
    obtain ⟨a, ha, hsa⟩ := infEDist_lt_iff.1 hi
    have haU : a ∈ {x : X | edist y (f x) < c} := hεU (mem_eball'.2 hsa)
    exact lt_of_le_of_lt (infEDist_le_edist_of_mem (mem_image_of_mem f ha)) haU

lemma part2 : ∃ (f : ℝ → ℝ) (A : ℕ → Set ℝ) (S : Set ℝ),
    Continuous f ∧ (∀ n, IsClosed (A n)) ∧ IsClosed S ∧
    (∀ x : ℝ, Tendsto (fun n => infEDist x (A n)) atTop (𝓝 (infEDist x S))) ∧
    ¬ ∀ y : ℝ, Tendsto (fun n => infEDist y (closure (f '' A n))) atTop
      (𝓝 (infEDist y (closure (f '' S)))) := by
  refine ⟨fun _ => 0, fun n => {(n : ℝ)}, ∅, continuous_const, fun n => isClosed_singleton,
    isClosed_empty, ?_, ?_⟩
  · intro x
    simp only [infEDist_singleton, infEDist_empty, edist_dist, Real.dist_eq]
    rw [ENNReal.tendsto_ofReal_nhds_top]
    refine Filter.tendsto_atTop_mono
      (fun n => (show (n : ℝ) - x ≤ |x - n| from by rw [abs_sub_comm]; exact le_abs_self _)) ?_
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-x) (tendsto_natCast_atTop_atTop (R := ℝ))
  · intro h
    have h0 := h 0
    simp only [Set.image_singleton, closure_singleton, infEDist_singleton, edist_self,
      Set.image_empty, closure_empty, infEDist_empty] at h0
    exact ENNReal.zero_ne_top (tendsto_const_nhds_iff.1 h0)

end OMA.P_mo_504132

theorem OMA.solution : type_of% @OMA.S_mo_504132.main := by
  exact ⟨fun X Y ι _ _ l A S f hS hf hK hW y =>
    OMA.P_mo_504132.part1 l A S f hS hf hK hW y, OMA.P_mo_504132.part2⟩
