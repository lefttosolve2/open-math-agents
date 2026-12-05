import OMAStatements.S_mo_317134
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_317134.main := by
  intro n A B hA hB neA neB R hR
  dsimp only
  let dA := fun x => Metric.infDist x A
  let dB := fun x => Metric.infDist x B
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × ℝ :=
    fun x => (x, R * (dA x / (dA x + dB x)))
  change Disjoint A B ↔ Topology.IsEmbedding F ∧ _
  constructor
  · intro hd
    have hden : ∀ x, dA x + dB x ≠ 0 := by
      intro x hz
      have ha : 0 ≤ dA x := Metric.infDist_nonneg
      have hb : 0 ≤ dB x := Metric.infDist_nonneg
      have ha0 : dA x = 0 := by linarith
      have hb0 : dB x = 0 := by linarith
      exact Set.disjoint_left.mp hd ((hA.isClosed.mem_iff_infDist_zero neA).mpr ha0)
        ((hB.isClosed.mem_iff_infDist_zero neB).mpr hb0)
    have ca : Continuous dA := by
      dsimp [dA]
      fun_prop
    have cb : Continuous dB := by
      dsimp [dB]
      fun_prop
    have cf : Continuous F := continuous_id.prodMk (continuous_const.mul (ca.div (ca.add cb) hden))
    have emb : Topology.IsEmbedding F :=
      Topology.IsEmbedding.of_comp cf continuous_fst Topology.IsEmbedding.id
    have va : ∀ x ∈ A, (F x).2 = 0 := by
      intro x hx
      simp [F, dA, Metric.infDist_zero_of_mem hx]
    have vb : ∀ y ∈ B, (F y).2 = R := by
      intro y hy
      have hz : dB y = 0 := Metric.infDist_zero_of_mem hy
      have hn : dA y ≠ 0 := by simpa [hz] using hden y
      simp [F, hz, hn]
    refine ⟨emb, va, vb, ?_⟩
    intro x hx y hy
    have hdist : dist (F x).2 (F y).2 = R := by
      rw [va x hx, vb y hy, Real.dist_eq]
      simp [abs_of_pos hR]
    rw [Prod.dist_eq, hdist]
    exact le_max_right _ _
  · rintro ⟨_, _, _, hgap⟩
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h := hgap x hx x hy
    simp only [dist_self] at h
    linarith
