import OMAStatements.S_mo_317134
open OMA.S_mo_317134
namespace OMAAux_S_mo_317134

theorem main_aux : ∀ (n : ℕ) (A B : Set (EuclideanSpace ℝ (Fin n))),
    IsCompact A → IsCompact B → A.Nonempty → B.Nonempty →
    ∀ R : ℝ, 0 < R →
    (Disjoint A B ↔
      let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × ℝ :=
        fun x => (x, R * (Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B)))
      Topology.IsEmbedding F ∧
      (∀ x ∈ A, (F x).2 = 0) ∧
      (∀ y ∈ B, (F y).2 = R) ∧
      (∀ x ∈ A, ∀ y ∈ B, R ≤ dist (F x) (F y)))  := by
  intro n A B hA hB neA neB R hR
  constructor
  · intro disj F
    have pos : ∀ x, 0 < Metric.infDist x A + Metric.infDist x B := by
      intro x
      have a := Metric.infDist_nonneg (x := x) (s := A)
      have b := Metric.infDist_nonneg (x := x) (s := B)
      rcases (add_nonneg a b).lt_or_eq with h | h
      · exact h
      · have a0 : Metric.infDist x A = 0 := by linarith
        have b0 : Metric.infDist x B = 0 := by linarith
        have xa : x ∈ A := (hA.isClosed.mem_iff_infDist_zero neA).mpr a0
        have xb : x ∈ B := (hB.isClosed.mem_iff_infDist_zero neB).mpr b0
        exact absurd xb (Set.disjoint_left.mp disj xa)
    have cont : Continuous (fun x => R * (Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B))) :=
      continuous_const.mul ((Metric.continuous_infDist_pt A).div
        ((Metric.continuous_infDist_pt A).add (Metric.continuous_infDist_pt B)) (fun x => (pos x).ne'))
    have emb : Topology.IsEmbedding F := isEmbedding_graph cont
    have onA : ∀ x ∈ A, (F x).2 = 0 := by
      intro x hx
      show R * (Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B)) = 0
      rw [Metric.infDist_zero_of_mem hx, zero_div, mul_zero]
    have onB : ∀ y ∈ B, (F y).2 = R := by
      intro y hy
      show R * (Metric.infDist y A / (Metric.infDist y A + Metric.infDist y B)) = R
      have p := pos y
      rw [Metric.infDist_zero_of_mem hy, add_zero] at p
      rw [Metric.infDist_zero_of_mem hy, add_zero, div_self p.ne', mul_one]
    refine ⟨emb, onA, onB, fun x hx y hy => ?_⟩
    have : dist (F x).2 (F y).2 ≤ dist (F x) (F y) := le_max_right _ _
    rw [onA x hx, onB y hy, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hR] at this
    exact this
  · intro h
    obtain ⟨_, onA, onB, _⟩ := h
    rw [Set.disjoint_left]
    intro x xa xb
    have a := onA x xa
    have b := onB x xb
    rw [a] at b
    exact hR.ne b
end OMAAux_S_mo_317134

theorem OMA.solution : type_of% @OMA.S_mo_317134.main := by exact @OMAAux_S_mo_317134.main_aux
