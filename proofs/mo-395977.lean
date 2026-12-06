import OMAStatements.S_mo_395977

namespace OMA.X_mo_395977

open Set Filter Topology

lemma sequentialSpace_of_cofinal_closure_compact {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    (K : ℕ → Set X) (hK : ∀ n, IsCompact (K n))
    (hcofinal : ∀ L : Set X, IsCompact L → ∃ n, L ⊆ closure (K n)) :
    SequentialSpace C(X, Y) := by
  let K' : ℕ → Set X := fun n => ⋃ i ∈ Finset.range (n + 1), K i
  have hK'_mono : Monotone K' := fun m n hmn =>
    Set.biUnion_subset_biUnion_left fun i hi =>
      Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.add_le_add_right hmn 1))
  have hK'_comp : ∀ n, IsCompact (K' n) := fun n =>
    (Finset.range (n + 1)).isCompact_biUnion fun i _ => hK i
  have hK'_cofinal : ∀ L : Set X, IsCompact L → ∃ n, L ⊆ closure (K' n) := by
    intro L hL
    obtain ⟨n, hn⟩ := hcofinal L hL
    refine ⟨n, hn.trans (closure_mono ?_)⟩
    exact Set.subset_biUnion_of_mem (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have : FirstCountableTopology C(X, Y) := by
    refine ⟨fun f => ?_⟩
    let B : ℕ → Set C(X, Y) :=
      fun n => {g : C(X, Y) | ∀ x ∈ K' n, dist (f x) (g x) < (1 : ℝ) / (n + 1)}
    have hB_anti : Antitone B := by
      intro m n hmn g hg x hx
      have h1 := hg x (hK'_mono hmn hx)
      have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((m : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hmn 1
      exact lt_of_lt_of_le h1 h2
    have hB_mem : ∀ n, B n ∈ 𝓝 f := by
      intro n
      set ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hfc : IsCompact (f '' K' n) := (hK'_comp n).image f.continuous
      have hcov : f '' K' n ⊆ ⋃ y ∈ f '' K' n, Metric.ball y (ε / 4) := fun y hy =>
        Set.mem_biUnion hy (Metric.mem_ball_self (by linarith))
      obtain ⟨s, _, hs_fin, hs_cov⟩ := hfc.elim_finite_subcover_image
        (fun y _ => Metric.isOpen_ball) hcov
      let C : Y → Set X := fun y => K' n ∩ f ⁻¹' Metric.closedBall y (ε / 4)
      have hC_comp : ∀ y, IsCompact (C y) := fun y =>
        (hK'_comp n).inter_right (Metric.isClosed_closedBall.preimage f.continuous)
      let W : Set C(X, Y) := ⋂ y ∈ s, {g : C(X, Y) | MapsTo g (C y) (Metric.ball y (ε / 2))}
      have hW_open : IsOpen W :=
        hs_fin.isOpen_biInter fun y _ =>
          ContinuousMap.isOpen_setOfPred_mapsTo (hC_comp y) Metric.isOpen_ball
      have hfW : f ∈ W := by
        simp only [W, Set.mem_iInter, Set.mem_setOf_eq, MapsTo]
        intro y _ x hx
        have hdist : dist (f x) y ≤ ε / 4 := Metric.mem_closedBall.mp hx.2
        exact Metric.mem_ball.mpr (by linarith)
      have hWB : W ⊆ B n := by
        intro g hg x hx
        have hfx : f x ∈ ⋃ y ∈ s, Metric.ball y (ε / 4) := hs_cov ⟨x, hx, rfl⟩
        rw [Set.mem_iUnion₂] at hfx
        obtain ⟨y, hys, hy⟩ := hfx
        have hxC : x ∈ C y := ⟨hx, Metric.ball_subset_closedBall hy⟩
        have hgW : MapsTo g (C y) (Metric.ball y (ε / 2)) :=
          Set.mem_iInter₂.mp hg y hys
        have hgx : g x ∈ Metric.ball y (ε / 2) := hgW hxC
        have h1 : dist (f x) y < ε / 4 := Metric.mem_ball.mp hy
        have h2 : dist (g x) y < ε / 2 := Metric.mem_ball.mp hgx
        have htri : dist (f x) (g x) ≤ dist (f x) y + dist y (g x) := dist_triangle _ _ _
        rw [dist_comm y (g x)] at htri
        linarith
      exact Filter.mem_of_superset (hW_open.mem_nhds hfW) hWB
    have hsub_in : ∀ (L : Set X) (V : Set Y), IsCompact L → IsOpen V →
        MapsTo f L V → ∃ n, B n ⊆ {g : C(X, Y) | MapsTo g L V} := by
      intro L V hL hV hfLV
      have hfL : IsCompact (f '' L) := hL.image f.continuous
      have hsubV : f '' L ⊆ V := by
        rintro _ ⟨x, hx, rfl⟩; exact hfLV hx
      obtain ⟨δ, hδ_pos, hthick⟩ := hfL.exists_thickening_subset_open hV hsubV
      obtain ⟨n₁, hn₁⟩ := hK'_cofinal L hL
      obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / 2 by linarith)
      refine ⟨max n₁ n₂, fun g hg x hx => ?_⟩
      have hclosed : IsClosed {z : X | dist (f z) (g z) ≤ δ / 2} :=
        isClosed_le (f.continuous.dist g.continuous) continuous_const
      have hK_sub : K' (max n₁ n₂) ⊆ {z : X | dist (f z) (g z) ≤ δ / 2} := by
        intro z hz
        have h1 : dist (f z) (g z) < (1 : ℝ) / ((max n₁ n₂ : ℕ) + 1) := hg z hz
        have h2 : (1 : ℝ) / ((max n₁ n₂ : ℕ) + 1) ≤ (1 : ℝ) / ((n₂ : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast Nat.add_le_add_right (le_max_right n₁ n₂) 1
        exact le_of_lt ((h1.trans_le h2).trans hn₂)
      have hcl_sub : closure (K' (max n₁ n₂)) ⊆ {z : X | dist (f z) (g z) ≤ δ / 2} :=
        closure_minimal hK_sub hclosed
      have hx_cl : x ∈ closure (K' (max n₁ n₂)) :=
        (closure_mono (hK'_mono (le_max_left n₁ n₂))) (hn₁ hx)
      have hdist : dist (f x) (g x) ≤ δ / 2 := hcl_sub hx_cl
      have hmem_thick : g x ∈ Metric.thickening δ (f '' L) := by
        rw [Metric.mem_thickening_iff]
        exact ⟨f x, ⟨x, hx, rfl⟩, by rw [dist_comm]; linarith⟩
      exact hthick hmem_thick
    have hbasis : (𝓝 f).HasBasis (fun _ : ℕ => True) B := by
      refine ⟨fun S => ⟨fun hS => ?_, ?_⟩⟩
      · classical
        obtain ⟨U, hUS, hUopen, hfU⟩ := mem_nhds_iff.mp hS
        have htb := TopologicalSpace.isTopologicalBasis_of_subbasis
          (ContinuousMap.compactOpen_eq (X := X) (Y := Y))
        obtain ⟨W, hW_mem, hfW, hWU⟩ := htb.isOpen_iff.mp hUopen f hfU
        obtain ⟨F, ⟨hF_fin, hF_sub⟩, rfl⟩ := hW_mem
        have hF_idx : ∀ T ∈ F, ∃ n, B n ⊆ T := by
          intro T hTF
          obtain ⟨L, hL, V, hV, rfl⟩ := hF_sub hTF
          exact hsub_in L V hL hV (Set.mem_sInter.mp hfW _ hTF)
        choose idx hidx using hF_idx
        let N : ℕ := hF_fin.toFinset.sup (fun T => if h : T ∈ F then idx T h else 0)
        refine ⟨N, trivial, fun g hg => hUS (hWU (Set.mem_sInter.mpr fun T hTF => ?_))⟩
        have hle : idx T hTF ≤ N := by
          have hmem : T ∈ hF_fin.toFinset := hF_fin.mem_toFinset.mpr hTF
          have hsup := Finset.le_sup (f := fun T => if h : T ∈ F then idx T h else 0) hmem
          simpa [hTF] using hsup
        exact hidx T hTF (hB_anti hle hg)
      · rintro ⟨n, _, hBS⟩
        exact Filter.mem_of_superset (hB_mem n) hBS
    exact hbasis.isCountablyGenerated
  infer_instance

end OMA.X_mo_395977

theorem OMA.solution : type_of% @OMA.S_mo_395977.main := by
  intro X Y _ _ ⟨K, hK, hcofinal⟩
  exact OMA.X_mo_395977.sequentialSpace_of_cofinal_closure_compact K hK hcofinal
