import OMAStatements.S_mo_321065
import Mathlib

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_321065.main := by
  classical
  intro H _ _ _ M _ _ n L hL hloc
  choose p v hp hn hd hv using hloc
  let U : M → Set M := fun x => interior (p x '' Metric.ball 0 (1/16 : ℝ))
  have ho : ∀ x, IsOpen (U x) := fun _ => isOpen_interior
  have hc : (univ : Set M) ⊆ ⋃ x, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hn x)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  let V := Submodule.span ℂ ((fun x : M => v x 0) '' (s : Set M))
  haveI hV : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image _)
  haveI : IsClosed (V : Set H) := V.closed_of_finiteDimensional
  let q : H →L[ℂ] H ⧸ V := V.mkQL
  have hq (w : H) : ‖q w‖ ≤ ‖w‖ := Submodule.Quotient.norm_mk_le V w
  have hker (w : H) : q w = 0 ↔ w ∈ V := Submodule.Quotient.mk_eq_zero V
  let A : Set ℝ := {r | ∃ x z, z ∈ Metric.ball 0 (1 : ℝ) ∧ r = ‖q (v x z)‖}
  let B := sSup A
  have hb : BddAbove A := ⟨2, by
    rintro r ⟨x, z, hz, rfl⟩
    exact (hq _).trans (hv x z hz).2.2⟩
  have hbound (x : M) (z : Fin n → ℂ) (hz : z ∈ Metric.ball 0 1) : ‖q (v x z)‖ ≤ B :=
    le_csSup hb ⟨x, z, hz, rfl⟩
  have hzero : (0 : Fin n → ℂ) ∈ Metric.ball 0 (1 : ℝ) := by simp
  have hsmall (i : M) (hi : i ∈ s) (z : Fin n → ℂ)
      (hz : z ∈ Metric.ball 0 (1/16 : ℝ)) : ‖q (v i z)‖ ≤ B / 16 := by
    have hcenter : q (v i 0) = 0 := (hker _).2 (Submodule.subset_span ⟨i, hi, rfl⟩)
    have hm : MapsTo (q ∘ v i) (Metric.ball 0 1) (Metric.closedBall ((q ∘ v i) 0) B) := by
      intro w hw
      simpa [Function.comp_apply, hcenter, dist_zero_right] using hbound i w hw
    have hz' : ‖z‖ < (1/16 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hz1 : z ∈ Metric.ball 0 (1 : ℝ) := Metric.ball_subset_ball (by norm_num) hz
    have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball
      (q.differentiable.comp_differentiableOn (hd i)) hm hz1
    have hB : 0 ≤ B := (norm_nonneg _).trans (hbound i 0 hzero)
    simp only [Function.comp_apply, hcenter, dist_zero_right, div_one] at hh
    exact hh.trans (by nlinarith)
  have hgen (x : M) (z : Fin n → ℂ) (hz : z ∈ Metric.ball 0 1) :
      Submodule.span ℂ {v x z} = L (p x z) := by
    haveI := (hL (p x z)).2
    have hne : v x z ≠ 0 := by
      intro he
      have hh := (hv x z hz).2.1
      rw [he, norm_zero] at hh
      norm_num at hh
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 (hv x z hz).1)
    rw [(hL (p x z)).1, finrank_span_singleton hne]
  have hcontract (x : M) (z : Fin n → ℂ) (hz : z ∈ Metric.ball 0 1) : ‖q (v x z)‖ ≤ B / 4 := by
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp (hs (mem_univ (p x z)))
    obtain ⟨w, hw, he⟩ := interior_subset hpi
    have hw1 : w ∈ Metric.ball 0 (1 : ℝ) := Metric.ball_subset_ball (by norm_num) hw
    have hvspan : v x z ∈ Submodule.span ℂ {v i w} := by
      rw [hgen i w hw1, he]
      exact (hv x z hz).1
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hvspan
    have hal : ‖a‖ ≤ 4 := by
      have hmul : ‖a‖ * ‖v i w‖ ≤ 2 := by rw [← norm_smul, ha]; exact (hv x z hz).2.2
      have hle := mul_le_mul_of_nonneg_left (hv i w hw1).2.1 (norm_nonneg a)
      linarith
    have hqle := hsmall i hi w hw
    rw [← ha, map_smul, norm_smul]
    calc
      ‖a‖ * ‖q (v i w)‖ ≤ 4 * ‖q (v i w)‖ := mul_le_mul_of_nonneg_right hal (norm_nonneg _)
      _ ≤ B / 4 := by linarith
  refine ⟨V, hV, ?_⟩
  intro x
  have hBx : B ≤ B / 4 := csSup_le ⟨_, x, 0, hzero, rfl⟩ (by
    rintro r ⟨y, z, hz, rfl⟩
    exact hcontract y z hz)
  have hzq : q (v x 0) = 0 := norm_eq_zero.mp (le_antisymm (by have hh := hbound x 0 hzero; linarith) (norm_nonneg _))
  rw [← hp x, ← hgen x 0 hzero]
  exact (Submodule.span_singleton_le_iff_mem _ _).2 ((hker _).1 hzq)
