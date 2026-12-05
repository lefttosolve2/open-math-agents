import OMAStatements.S_mo_506763
import Mathlib

/-!
Existence: take φ = √(∑ |η_j|) + dist(·, Ωᶜ). For any admissible φ, the bound
|η_j/φ| ≤ φ on Ω and φ → 0 at the frontier give continuity of the extension by zero.
-/

open Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_506763.main := by
  intro X _ Ω hΩ hne J η hη hη0
  classical
  unfold OMA.S_mo_506763.Admissible
  have hfr : ∀ x ∈ frontier Ω, x ∉ Ω := fun x hx => by
    rw [hΩ.frontier_eq] at hx
    exact hx.2
  refine ⟨⟨fun x => Real.sqrt (∑ j, |η j x|) + Metric.infDist x Ωᶜ, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_finsetSum _ fun j _ => (hη j).abs)).add
      (Metric.continuous_infDist_pt _).continuousOn
  · intro x hx
    exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
      ((hΩ.isClosed_compl.notMem_iff_infDist_pos hne).mp (fun h => h hx))
  · intro x hx
    have h1 : ∑ j, |η j x| = 0 := Finset.sum_eq_zero fun j _ => by rw [hη0 j x hx, abs_zero]
    have h2 : Metric.infDist x Ωᶜ = 0 := Metric.infDist_zero_of_mem (hfr x hx)
    show √(∑ j, |η j x|) + Metric.infDist x Ωᶜ = 0
    rw [h1, h2, Real.sqrt_zero, add_zero]
  · intro j x _
    have hS : 0 ≤ ∑ i, |η i x| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have h1 : |η j x| ≤ ∑ i, |η i x| :=
      Finset.single_le_sum (f := fun i => |η i x|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 := Real.sq_sqrt hS
    have hd : 0 ≤ Metric.infDist x Ωᶜ := Metric.infDist_nonneg
    nlinarith [Real.sqrt_nonneg (∑ i, |η i x|)]
  intro φ hφ j
  obtain ⟨hφc, hφpos, hφ0, hφη⟩ := hφ
  have hb : ∀ y ∈ Ω, |η j y / φ y| ≤ φ y := fun y hy => by
    rw [abs_div, abs_of_pos (hφpos y hy), div_le_iff₀ (hφpos y hy)]
    have := hφη j y hy
    nlinarith
  have hφt : ∀ x ∈ frontier Ω, Tendsto φ (𝓝[closure Ω] x) (𝓝 0) := fun x hx => by
    have := hφc x (frontier_subset_closure hx)
    rw [ContinuousWithinAt, hφ0 x hx] at this
    exact this
  refine ⟨fun x => if x ∈ Ω then η j x / φ x else 0, ?_, fun x hx => if_pos hx,
    fun x hx => ⟨if_neg (hfr x hx), ?_⟩⟩
  · intro x hx
    by_cases hxΩ : x ∈ Ω
    · have hq : ContinuousWithinAt (fun y => η j y / φ y) (closure Ω) x :=
        (hη j x hx).div (hφc x hx) (ne_of_gt (hφpos x hxΩ))
      refine hq.congr_of_eventuallyEq ?_ (if_pos hxΩ)
      exact mem_nhdsWithin_of_mem_nhds
        (Filter.mem_of_superset (hΩ.mem_nhds hxΩ) fun y hy => if_pos hy)
    · have hxf : x ∈ frontier Ω := by
        rw [hΩ.frontier_eq]
        exact ⟨hx, hxΩ⟩
      show Tendsto _ (𝓝[closure Ω] x) (𝓝 (if x ∈ Ω then η j x / φ x else 0))
      rw [if_neg hxΩ]
      refine squeeze_zero_norm' ?_ (hφt x hxf)
      refine eventually_mem_nhdsWithin.mono fun y hy => ?_
      rw [Real.norm_eq_abs]
      by_cases hyΩ : y ∈ Ω
      · rw [if_pos hyΩ]
        exact hb y hyΩ
      · have hyf : y ∈ frontier Ω := by
          rw [hΩ.frontier_eq]
          exact ⟨hy, hyΩ⟩
        rw [if_neg hyΩ, hφ0 y hyf, abs_zero]
  · show Tendsto _ (𝓝[Ω] x) (𝓝 (if x ∈ Ω then η j x / φ x else 0))
    rw [if_neg (hfr x hx)]
    refine squeeze_zero_norm' ?_ ((hφt x hx).mono_left (nhdsWithin_mono x subset_closure))
    refine eventually_mem_nhdsWithin.mono fun y hy => ?_
    rw [Real.norm_eq_abs]
    exact hb y hy
