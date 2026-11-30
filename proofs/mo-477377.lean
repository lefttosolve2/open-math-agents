import OMAStatements.S_mo_477377

-- Problem: approximating smooth functions by "nice" ones (MathOverflow 477377)
-- Proof: take h = 1 and ε = 1/2. Any h' with |1 - h'| ≤ δ < 1/2 has no zeros, but a nice h'
-- needs a map k from the (nonempty) unit sphere into its zero set.

open OMA.S_mo_477377 in
theorem OMA.solution : type_of% @OMA.S_mo_477377.main := by
  intro n hn H
  obtain ⟨h', -, hnice, δ, hδ, hclose⟩ :=
    H (fun _ => 1) contDiff_const (1 / 2) (by norm_num)
  obtain ⟨-, k, -, hk, -⟩ := hnice
  let p : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simp [p]
  have hz : h' (k p) = 0 := hk hp
  have := hclose (k p)
  rw [hz] at this
  norm_num at this
  linarith
