import OMAStatements.S_arxiv_2408_09910

namespace OMA.P_arxiv_2408_09910

open OMA.S_arxiv_2408_09910

theorem solution : type_of% @OMA.S_arxiv_2408_09910.main := by
  intro a ha e τ hτ
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  -- Step 1: Uniform continuity of e on compact Circle gives δ > 0.
  have he_uc : UniformContinuous e := CompactSpace.uniformContinuous_of_continuous e.continuous
  rw [Metric.uniformContinuous_iff] at he_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := he_uc τ hτ
  -- Step 2: Positive multiples {k • (a : Circle) | k ≥ 1} are dense!
  have hdense_z : DenseRange (fun z : ℤ => z • (a : S_arxiv_2408_09910.Circle)) := by
    have h1 := AddCircle.denseRange_zsmul_coe_iff (a := a) (p := 2 * Real.pi) |>.mpr ha
    refine h1.mono ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨z, by simp⟩
  have hsmall_pos : ∀ (K : ℕ) (ε : ℝ), 0 < K → 0 < ε →
      ∃ M : ℕ, K ≤ M ∧ dist (M • (a : S_arxiv_2408_09910.Circle)) 0 < ε := by
    intro K ε hK hε
    obtain ⟨F, hF_fin, hF⟩ := Metric.totallyBounded_iff.mp
      (isCompact_univ (X := S_arxiv_2408_09910.Circle)).totallyBounded (ε / 2) (half_pos hε)
    let C := hF_fin.toFinset
    have hcover : ∀ x : S_arxiv_2408_09910.Circle, ∃ c ∈ C, dist x c < ε / 2 := by
      intro x
      have hx : x ∈ ⋃ c ∈ F, Metric.ball c (ε / 2) := hF (Set.mem_univ x)
      rcases Set.mem_iUnion₂.mp hx with ⟨c, hcF, hxc⟩
      exact ⟨c, hF_fin.mem_toFinset.mpr hcF, Metric.mem_ball.mp hxc⟩
    let pick : Fin (C.card + 1) → C := fun n =>
      ⟨(hcover ((n.val * K) • (a : S_arxiv_2408_09910.Circle))).choose,
        (hcover ((n.val * K) • (a : S_arxiv_2408_09910.Circle))).choose_spec.1⟩
    have hnot_inj : ¬ Function.Injective pick := by
      intro hinj
      have hcard := Fintype.card_le_of_injective pick hinj
      simp only [Fintype.card_fin, Fintype.card_coe] at hcard
      omega
    rw [Function.not_injective_iff] at hnot_inj
    obtain ⟨i, j, hpick_eq, hij⟩ := hnot_inj
    have hdist_ij : dist ((i.val * K) • (a : S_arxiv_2408_09910.Circle))
        ((j.val * K) • (a : S_arxiv_2408_09910.Circle)) < ε := by
      have hi := (hcover ((i.val * K) • (a : S_arxiv_2408_09910.Circle))).choose_spec.2
      have hj := (hcover ((j.val * K) • (a : S_arxiv_2408_09910.Circle))).choose_spec.2
      have hc_eq : (pick i).1 = (pick j).1 := congrArg Subtype.val hpick_eq
      dsimp only [pick] at hc_eq
      rw [hc_eq] at hi
      calc dist ((i.val * K) • (a : S_arxiv_2408_09910.Circle))
              ((j.val * K) • (a : S_arxiv_2408_09910.Circle))
          ≤ dist ((i.val * K) • (a : S_arxiv_2408_09910.Circle)) (pick j).1 +
            dist (pick j).1 ((j.val * K) • (a : S_arxiv_2408_09910.Circle)) := dist_triangle _ _ _
        _ = dist ((i.val * K) • (a : S_arxiv_2408_09910.Circle)) (pick j).1 +
            dist ((j.val * K) • (a : S_arxiv_2408_09910.Circle)) (pick j).1 := by
            rw [dist_comm (pick j).1]
        _ < ε / 2 + ε / 2 := add_lt_add hi hj
        _ = ε := add_halves ε
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(j.val - i.val) * K, Nat.le_mul_of_pos_left K (Nat.sub_pos_of_lt hlt), ?_⟩
      have hsub : ((j.val - i.val) * K) • (a : S_arxiv_2408_09910.Circle) =
          (j.val * K) • (a : S_arxiv_2408_09910.Circle) -
          (i.val * K) • (a : S_arxiv_2408_09910.Circle) := by
        rw [eq_sub_iff_add_eq, ← add_nsmul, ← Nat.add_mul, Nat.sub_add_cancel hlt.le]
      rw [hsub, dist_eq_norm, sub_zero, ← dist_eq_norm, dist_comm]
      exact hdist_ij
    · refine ⟨(i.val - j.val) * K, Nat.le_mul_of_pos_left K (Nat.sub_pos_of_lt hgt), ?_⟩
      have hsub : ((i.val - j.val) * K) • (a : S_arxiv_2408_09910.Circle) =
          (i.val * K) • (a : S_arxiv_2408_09910.Circle) -
          (j.val * K) • (a : S_arxiv_2408_09910.Circle) := by
        rw [eq_sub_iff_add_eq, ← add_nsmul, ← Nat.add_mul, Nat.sub_add_cancel hgt.le]
      rw [hsub, dist_eq_norm, sub_zero, ← dist_eq_norm]
      exact hdist_ij
  have hdense_pos : ∀ (y : S_arxiv_2408_09910.Circle) (ε : ℝ), 0 < ε →
      ∃ k : ℕ, 0 < k ∧ dist (k • (a : S_arxiv_2408_09910.Circle)) y < ε := by
    intro y ε hε
    obtain ⟨z, hz⟩ := Metric.denseRange_iff.mp hdense_z y (ε / 2) (half_pos hε)
    obtain ⟨M, hM_ge, hM_dist⟩ := hsmall_pos (z.natAbs + 1) (ε / 2) (by omega) (half_pos hε)
    let k : ℕ := ((M : ℤ) + z).toNat
    have hk_pos : 0 < k := by dsimp only [k]; omega
    have hk_eq : (k : ℤ) = (M : ℤ) + z := by dsimp only [k]; omega
    refine ⟨k, hk_pos, ?_⟩
    have hsmul : k • (a : S_arxiv_2408_09910.Circle) =
        M • (a : S_arxiv_2408_09910.Circle) + z • (a : S_arxiv_2408_09910.Circle) := by
      rw [← natCast_zsmul, hk_eq, add_zsmul, natCast_zsmul]
    rw [hsmul]
    calc dist (M • (a : S_arxiv_2408_09910.Circle) + z • (a : S_arxiv_2408_09910.Circle)) y
        ≤ dist (M • (a : S_arxiv_2408_09910.Circle) + z • (a : S_arxiv_2408_09910.Circle))
            (0 + z • (a : S_arxiv_2408_09910.Circle)) +
          dist (0 + z • (a : S_arxiv_2408_09910.Circle)) y := dist_triangle _ _ _
      _ = dist (M • (a : S_arxiv_2408_09910.Circle)) 0 +
          dist (z • (a : S_arxiv_2408_09910.Circle)) y := by
          rw [dist_add_right, zero_add]
      _ < ε / 2 + ε / 2 := add_lt_add hM_dist (dist_comm y _ ▸ hz)
      _ = ε := add_halves ε
  -- Step 3: Compactness gives uniform N such that ∀ u, ∃ 1 ≤ k < N, dist (k • a) u < δ!
  obtain ⟨F, hF_fin, hF⟩ := Metric.totallyBounded_iff.mp
    (isCompact_univ (X := S_arxiv_2408_09910.Circle)).totallyBounded (δ / 2) (half_pos hδ_pos)
  let C := hF_fin.toFinset
  let kOf : S_arxiv_2408_09910.Circle → ℕ := fun c => (hdense_pos c (δ / 2) (half_pos hδ_pos)).choose
  let N : ℕ := C.sup kOf + 1
  have hstep : ∀ u : S_arxiv_2408_09910.Circle,
      ∃ k : ℕ, 0 < k ∧ k < N ∧ dist (k • (a : S_arxiv_2408_09910.Circle)) u < δ := by
    intro u
    have hu : u ∈ ⋃ c ∈ F, Metric.ball c (δ / 2) := hF (Set.mem_univ u)
    rcases Set.mem_iUnion₂.mp hu with ⟨c, hcF, huc⟩
    have hcC : c ∈ C := hF_fin.mem_toFinset.mpr hcF
    have hspec := (hdense_pos c (δ / 2) (half_pos hδ_pos)).choose_spec
    refine ⟨kOf c, hspec.1, Nat.lt_succ_of_le (Finset.le_sup (f := kOf) hcC), ?_⟩
    calc dist (kOf c • (a : S_arxiv_2408_09910.Circle)) u
        ≤ dist (kOf c • (a : S_arxiv_2408_09910.Circle)) c + dist c u := dist_triangle _ _ _
      _ = dist (kOf c • (a : S_arxiv_2408_09910.Circle)) c + dist u c := by rw [dist_comm c u]
      _ < δ / 2 + δ / 2 := add_lt_add hspec.2 (Metric.mem_ball.mp huc)
      _ = δ := add_halves δ
  -- Step 4: Recursively build visits!
  refine ⟨N, fun r s => ?_⟩
  let nextGap : ℕ → ℕ := fun t => (hstep (e.symm s - (r + t • (a : S_arxiv_2408_09910.Circle)))).choose
  let visits : ℕ → ℕ := Nat.rec (nextGap 0) (fun _ prev => prev + nextGap prev)
  have hgap_spec : ∀ t : ℕ, 0 < nextGap t ∧ nextGap t < N ∧
      dist (e (r + (t + nextGap t) • (a : S_arxiv_2408_09910.Circle))) s < τ := by
    intro t
    have hs := (hstep (e.symm s - (r + t • (a : S_arxiv_2408_09910.Circle)))).choose_spec
    refine ⟨hs.1, hs.2.1, ?_⟩
    have hdist_pre : dist (r + (t + nextGap t) • (a : S_arxiv_2408_09910.Circle)) (e.symm s) < δ := by
      have h1 : (r + (t + nextGap t) • (a : S_arxiv_2408_09910.Circle)) - e.symm s =
          nextGap t • (a : S_arxiv_2408_09910.Circle) -
          (e.symm s - (r + t • (a : S_arxiv_2408_09910.Circle))) := by
        rw [add_nsmul]
        abel
      rw [dist_eq_norm, h1, ← dist_eq_norm]
      exact hs.2.2
    simpa [e.apply_symm_apply] using hδ hdist_pre
  have hvis0 : visits 0 = nextGap 0 := rfl
  have hvis_succ : ∀ j : ℕ, visits (j + 1) = visits j + nextGap (visits j) := fun _ => rfl
  refine ⟨visits, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hvis0]; exact (hgap_spec 0).1
  · rw [hvis0]; exact (hgap_spec 0).2.1
  · refine strictMono_nat_of_lt_succ fun j => ?_
    rw [hvis_succ]
    have := (hgap_spec (visits j)).1
    omega
  · intro j
    rw [hvis_succ, Nat.add_sub_cancel_left]
    exact (hgap_spec (visits j)).2.1
  · intro j
    cases j with
    | zero =>
      rw [hvis0]
      simpa using (hgap_spec 0).2.2
    | succ j =>
      rw [hvis_succ]
      exact (hgap_spec (visits j)).2.2

end OMA.P_arxiv_2408_09910

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09910.main :=
  OMA.P_arxiv_2408_09910.solution
