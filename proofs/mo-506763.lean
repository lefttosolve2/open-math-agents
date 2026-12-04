import OMAStatements.S_mo_506763
open OMA.S_mo_506763
open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_506763.main := by
  classical
  intro X _ Ω hΩ hne J η hη hηzero
  have hfront (x : X) (hx : x ∈ closure Ω) (hxo : x ∉ Ω) : x ∈ frontier Ω := by
    rw [frontier, hΩ.interior_eq]
    exact ⟨hx, hxo⟩
  constructor
  · let S : X → ℝ := fun x => ∑ j : Fin J, |η j x|
    have hS : ContinuousOn S (closure Ω) := by
      exact continuousOn_finsetSum _ (fun j _ => (hη j).abs)
    have hSnonneg (x : X) : 0 ≤ S x := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    let φ : X → ℝ := fun x => Real.sqrt (S x) + Metric.infDist x Ωᶜ
    have hdist (x : X) (hx : x ∈ Ω) : 0 < Metric.infDist x Ωᶜ := by
      have hn : Metric.infDist x Ωᶜ ≠ 0 := by
        intro hz
        have hc : x ∈ closure Ωᶜ := (Metric.mem_closure_iff_infDist_zero hne).2 hz
        rw [hΩ.isClosed_compl.closure_eq] at hc
        exact hc hx
      exact lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hn)
    have hdc : Continuous (fun x : X => Metric.infDist x Ωᶜ) := by
      first
      | exact Metric.continuous_infDist_pt
      | exact Metric.continuous_infDist
      | exact (Metric.lipschitz_infDist_pt Ωᶜ).continuous
      | exact?
    refine ⟨φ, ?_, ?_, ?_, ?_⟩
    · exact (Real.continuous_sqrt.comp_continuousOn hS).add
        hdc.continuousOn
    · intro x hx
      exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (hdist x hx)
    · intro x hx
      have hxc : x ∈ Ωᶜ := by
        rw [frontier, hΩ.interior_eq] at hx
        exact hx.2
      have hz : S x = 0 := by
        simp [S, hηzero _ x hx]
      simp [φ, hz, Metric.infDist_zero_of_mem hxc]
    · intro j x hx
      have hj : |η j x| ≤ S x :=
        Finset.single_le_sum (fun i _ => abs_nonneg (η i x)) (Finset.mem_univ j)
      have hd : 0 ≤ Metric.infDist x Ωᶜ := (hdist x hx).le
      have hr := Real.sqrt_nonneg (S x)
      have hs := Real.sq_sqrt (hSnonneg x)
      dsimp [φ]
      nlinarith
  · intro φ hφ j
    let f : X → ℝ := fun x => η j x / φ x
    have hzero (x : X) (hx : x ∈ frontier Ω) : f x = 0 := by
      simp [f, hφ.2.2.1 x hx]
    have hbound (x : X) (hx : x ∈ closure Ω) : |f x| ≤ φ x := by
      by_cases hxo : x ∈ Ω
      · have hp := hφ.2.1 x hxo
        dsimp [f]
        rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
        simpa [pow_two] using hφ.2.2.2 j x hxo
      · have hxf := hfront x hx hxo
        simp [hzero x hxf, hφ.2.2.1 x hxf]
    have hlim (x : X) (hx : x ∈ frontier Ω) :
        Tendsto f (𝓝[closure Ω] x) (𝓝 (f x)) := by
      have hxc : x ∈ closure Ω := frontier_subset_closure hx
      have hz : φ x = 0 := hφ.2.2.1 x hx
      have hlimφ : Tendsto φ (𝓝[closure Ω] x) (𝓝 (0 : ℝ)) := by
        rw [← hz]
        exact hφ.1 x hxc
      rw [hzero x hx]
      apply Metric.tendsto_nhds.2
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.1 hlimφ ε hε, self_mem_nhdsWithin] with y hy hyc
      rw [dist_zero_right, Real.norm_eq_abs] at hy ⊢
      exact (hbound y hyc).trans_lt ((le_abs_self (φ y)).trans_lt hy)
    refine ⟨f, ?_, fun _ _ => rfl, ?_⟩
    · intro x hx
      by_cases hxo : x ∈ Ω
      · exact (hη j x hx).div (hφ.1 x hx) (ne_of_gt (hφ.2.1 x hxo))
      · exact hlim x (hfront x hx hxo)
    · intro x hx
      exact ⟨hzero x hx, (hlim x hx).mono_left (nhdsWithin_mono _ subset_closure)⟩
