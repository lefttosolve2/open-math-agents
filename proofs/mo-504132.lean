import OMAStatements.S_mo_504132

open Set Filter Metric
open scoped Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_504132.main := by
  constructor
  · intro X Y ι _ _ l A S f hS hf hCompact hA y
    simp only [infEDist_closure]
    apply tendsto_order.2
    constructor
    · intro r hr
      obtain ⟨s, hrs, hs⟩ := exists_between hr
      let K := f ⁻¹' Metric.closedEBall y s
      have hk : IsCompact K := hCompact y s hs.ne_top
      have hpos (x : K) : 0 < infEDist (x : X) S := by
        apply (infEDist_pos_iff_notMem_closure).2
        rw [hS.closure_eq]
        intro hx
        exact not_lt_of_ge
          ((infEDist_le_edist_of_mem (mem_image_of_mem f hx)).trans (by
            have hb : edist (f (x : X)) y ≤ s := x.2
            rwa [edist_comm] at hb)) hs
      choose ρ hρ hρS using fun x : K => exists_between (hpos x)
      obtain ⟨T, hT⟩ := hk.elim_finite_subcover (fun x : K => Metric.eball (x : X) (ρ x))
        (fun _ => Metric.isOpen_eball) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, by
          simp [Metric.mem_eball, hρ]⟩)
      have hEv : ∀ᶠ i in l, ∀ x ∈ T, ρ x < infEDist (x : X) (A i) :=
        (eventually_all_finset T).2 fun x _ => (hA x).eventually (lt_mem_nhds (hρS x))
      filter_upwards [hEv] with i hi
      apply hrs.trans_le
      apply le_infEDist.2
      rintro _ ⟨x, hx, rfl⟩
      by_contra! hh
      have hKx : x ∈ K := by simpa [K, Metric.mem_closedEBall, edist_comm] using hh.le
      obtain ⟨a, ha, hxB⟩ := mem_iUnion₂.1 (hT hKx)
      have hb : edist (a : X) x < ρ a := by
        simpa [Metric.mem_eball, edist_comm] using hxB
      exact not_lt_of_ge (infEDist_le_edist_of_mem hx) (hb.trans (hi a ha))
    · intro r hr
      obtain ⟨_, ⟨x, hx, rfl⟩, hxDist⟩ := infEDist_lt_iff.mp hr
      have hpre : IsOpen (f ⁻¹' Metric.eball y r) := Metric.isOpen_eball.preimage hf
      have hmem : x ∈ f ⁻¹' Metric.eball y r := by
        simpa [Metric.mem_eball, edist_comm] using hxDist
      obtain ⟨ε, hε, hBall⟩ := EMetric.isOpen_iff.1 hpre x hmem
      have hEv := (hA x).eventually (gt_mem_nhds (by
        simpa [infEDist_zero_of_mem hx] using hε))
      filter_upwards [hEv] with i hi
      obtain ⟨a, ha, hoa⟩ := infEDist_lt_iff.mp hi
      have hfa : f a ∈ Metric.eball y r := hBall (by
        simpa [Metric.mem_eball, edist_comm] using hoa)
      exact infEDist_lt_iff.mpr ⟨f a, mem_image_of_mem f ha, by
        simpa [Metric.mem_eball, edist_comm] using hfa⟩
  · let f : ℝ → ℝ := fun x => max (1 - |x|) 0
    let A : ℕ → Set ℝ := fun n => {0, (n : ℝ) + 2}
    let S : Set ℝ := {0}
    have hf : Continuous f := (continuous_const.sub continuous_abs).max continuous_const
    have hClosed (n : ℕ) : IsClosed (A n) := by
      simpa only [A, singleton_union] using
        (isClosed_singleton : IsClosed ({0} : Set ℝ)).union
          (isClosed_singleton : IsClosed ({(n : ℝ) + 2} : Set ℝ))
    refine ⟨f, A, S, hf, hClosed, isClosed_singleton, ?_, ?_⟩
    · intro z
      apply tendsto_const_nhds.congr'
      obtain ⟨N, hN⟩ := exists_nat_gt (z + dist z 0)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hz : dist z 0 ≤ dist z ((n : ℝ) + 2) := by
        have hc : (N : ℝ) ≤ n := by exact_mod_cast hn
        rw [Real.dist_eq z ((n : ℝ) + 2), abs_of_nonpos (by linarith [dist_nonneg (x := z) (y := (0 : ℝ))])]
        linarith
      have he : edist z 0 ≤ edist z ((n : ℝ) + 2) := by
        simpa only [edist_dist, ENNReal.ofReal_le_ofReal_iff (dist_nonneg : 0 ≤ dist z ((n : ℝ) + 2))]
          using hz
      rw [show infEDist z S = edist z 0 from infEDist_singleton]
      symm
      apply le_antisymm (infEDist_le_edist_of_mem (by simp [A])) (le_infEDist.2 ?_)
      intro x hx
      rcases (show x = 0 ∨ x = (n : ℝ) + 2 by simpa [A] using hx) with rfl | rfl
      · exact le_rfl
      · exact he
    · intro H
      have h := H 0
      have hn (n : ℕ) : f ((n : ℝ) + 2) = 0 := by
        have hpos : 0 ≤ (n : ℝ) + 2 := by positivity
        have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        simp only [f, abs_of_nonneg hpos, max_eq_right (show 1 - ((n : ℝ) + 2) ≤ 0 by linarith)]
      have f0 : f 0 = 1 := by norm_num [f]
      simp only [infEDist_closure] at h
      have ev (n : ℕ) : infEDist 0 (f '' A n) = 0 :=
        infEDist_zero_of_mem ⟨(n : ℝ) + 2, by simp [A], hn n⟩
      simp only [ev, S, image_singleton, f0, infEDist_singleton] at h
      have eq : (0 : ℝ≥0∞) = edist (0 : ℝ) 1 := tendsto_nhds_unique tendsto_const_nhds h
      exact zero_ne_one (edist_eq_zero.1 eq.symm)
