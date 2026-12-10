import OMAStatements.S_mo_269913
import Mathlib

-- Problem: mo-269913
-- Upstream: https://mathoverflow.net/questions/269913
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_269913

open OMA.S_mo_269913

abbrev E := lp (fun _ : ℕ => ℝ) 2

lemma exists_maxSep {Z : Type} [MetricSpace Z] (ρ : ℝ) : ∃ V : Set Z, IsMaxSep ρ V := by
  obtain ⟨m, hm⟩ := zorn_subset {V : Set Z | ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ρ ≤ dist x y} (by
    intro c hc hch
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro x hx y hy hxy
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨t, ht, hyt⟩ := hy
    rcases hch.total hs ht with h | h
    · exact hc ht x (h hxs) y hyt hxy
    · exact hc hs x hxs y (h hyt) hxy)
  exact ⟨m, hm.1, fun W hW hWs => Set.Subset.antisymm (hm.2 hWs hW) hW⟩

lemma near {Z : Type} [MetricSpace Z] (V : Set Z) (hV : IsMaxSep 1 V) (z : Z) :
    ∃ v ∈ V, dist z v < 1 := by
  by_contra h
  push Not at h
  by_cases hz : z ∈ V
  · have := h z hz
    rw [dist_self] at this
    linarith
  · have := hV.2 (insert z V) (Set.subset_insert _ _) (by
      intro x hx y hy hxy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact h y hy
      · rw [dist_comm]; exact h x hx
      · exact hV.1 x hx y hy hxy)
    exact hz (this ▸ Set.mem_insert z V)

end OMA.Aux_mo_269913

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269913.main) := by
  open OMA.S_mo_269913 OMA.Aux_mo_269913 in
  intro H
  choose V hV using fun k : ℤ => exists_maxSep (Z := E) ((1 / 6 : ℝ) ^ k)
  have hV0 : IsMaxSep 1 (V 0) := by simpa using hV 0
  let b : HilbertBasis ℕ ℝ E := default
  have hb := b.orthonormal
  let w : ℕ → E := fun i => (3 / 2 : ℝ) • b i
  obtain ⟨v0, hv0, hv0d⟩ := near (V 0) hV0 0
  choose u hu hud using fun i => near (V 0) hV0 (w i)
  have hnw : ∀ i, ‖w i‖ = 3 / 2 := by
    intro i
    simp only [w, norm_smul, hb.1 i]
    norm_num
  have hww : ∀ i j, i ≠ j → 2 < dist (w i) (w j) := by
    intro i j hij
    have h1 : ‖b i - b j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq_real, hb.1 i, hb.1 j, hb.2 hij]
      norm_num
    have h2 : dist (w i) (w j) = 3 / 2 * ‖b i - b j‖ := by
      rw [dist_eq_norm]
      simp only [w, ← smul_sub, norm_smul]
      norm_num
    have h3 := norm_nonneg (b i - b j)
    rw [h2]
    nlinarith
  have hinj : Function.Injective u := by
    intro i j hij
    by_contra hne
    have := hww i j hne
    have t1 := hud i
    have t2 := hud j
    rw [hij] at t1
    have := dist_triangle_right (w i) (w j) (u j)
    linarith
  have hclose : ∀ i, dist v0 (u i) ≤ 4 := by
    intro i
    have a1 := dist_triangle v0 0 (w i)
    have a2 := dist_triangle v0 (w i) (u i)
    have a3 : dist v0 0 < 1 := by rw [dist_comm]; exact hv0d
    have a4 : dist (0 : E) (w i) = 3 / 2 := by rw [dist_comm, dist_zero_right, hnw]
    linarith [hud i]
  let x₀ : Vert V := ⟨0, ⟨v0, hv0⟩⟩
  let q : ℕ → Vert V := fun i => ⟨0, ⟨u i, hu i⟩⟩
  have hqinj : Function.Injective q := by
    intro i j hij
    apply hinj
    have := congrArg (fun p : Vert V => (p.2 : E)) hij
    exact this
  have hmem : ∀ R : ℝ, 1 ≤ R → ∀ i, q i ∈ {p : Vert V | (hypGraph (1 / 6) V).Reachable x₀ p ∧
      ((hypGraph (1 / 6) V).dist x₀ p : ℝ) ≤ R} := by
    intro R hR i
    by_cases e : x₀ = q i
    · rw [← e]
      refine ⟨SimpleGraph.Reachable.refl _, ?_⟩
      simp only [SimpleGraph.dist_self, Nat.cast_zero]
      linarith
    · have hadj : (hypGraph (1 / 6) V).Adj x₀ (q i) := by
        rw [hypGraph, SimpleGraph.fromRel_adj]
        refine ⟨e, Or.inl (Or.inl ⟨rfl, ⟨midpoint ℝ v0 (u i), ?_, ?_⟩⟩)⟩
        · rw [Metric.mem_closedBall, dist_comm, dist_left_midpoint]
          simp only [x₀, zpow_zero, mul_one, Real.norm_eq_abs]
          have := hclose i
          rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
          linarith
        · rw [Metric.mem_closedBall, dist_comm, dist_right_midpoint]
          simp only [q, zpow_zero, mul_one, Real.norm_eq_abs]
          have := hclose i
          rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
          linarith
      refine ⟨hadj.reachable, ?_⟩
      rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj]
      simpa using hR
  have hT := H E (1 / 6) (by norm_num) (by norm_num) V hV x₀
  have h0 : Filter.Tendsto (fun R : ℝ => ENNReal.ofReal ((1 / R) *
      Real.logb (1 / (1 / 6)) (vol (1 / 6) V x₀ R))) Filter.atTop (nhds 0) := by
    apply tendsto_const_nhds.congr'
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨1, fun R hR => ?_⟩
    have hinf := Set.infinite_of_injective_forall_mem hqinj (hmem R hR)
    simp only [vol, hinf.ncard, Nat.cast_zero, Real.logb_zero, mul_zero, ENNReal.ofReal_zero]
  have hd := tendsto_nhds_unique hT h0
  let L : ℝ → E := fun t => t • b 0
  have hL : Isometry L := Isometry.of_dist_eq fun s t => by
    rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, hb.1 0, mul_one]
  have h1 := hL.dimH_image Set.univ
  rw [Real.dimH_univ] at h1
  have h2 := dimH_mono (Set.subset_univ (L '' Set.univ))
  rw [h1, hd] at h2
  simp at h2
