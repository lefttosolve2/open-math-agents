import OMAStatements.S_mo_435725

/-! Write `f x = D x (σ x) - p x - p (σ x)`.  Each `f x` is nonnegative by `hp`,
and `∑ x, f x = ∑ x, D x (σ x) - 2 * ∑ x, p x` because `σ` permutes the vertices.
Hence `∑ x, f x ≤ U - 2 * ∑ x, p x`.

If `σ u = v`, then `f u = D u v - p u - p v`, so that quantity is at most
`∑ x, f x`, contradicting `hgap`.  The same argument at `v` uses `hD` to
symmetrise `D v u`. -/

theorem OMA.solution : type_of% @OMA.S_mo_435725.main := by
  intro V _ D hD p hp U u v hgap σ hσ
  have hterm : ∀ x : V, 0 ≤ D x (σ x) - p x - p (σ x) := by
    intro x
    have h := hp x (σ x)
    linarith
  have hreindex : (∑ x : V, p (σ x)) = ∑ x : V, p x := Equiv.sum_comp σ p
  have hsum : (∑ x : V, (D x (σ x) - p x - p (σ x)))
      = (∑ x : V, D x (σ x)) - (∑ x : V, p x) - (∑ x : V, p x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hreindex]
  have hbound : (∑ x : V, (D x (σ x) - p x - p (σ x))) ≤ U - 2 * (∑ x : V, p x) := by
    linarith
  have key : ∀ w : V, D u v - p u - p v ≤ ∑ x : V, (D x (σ x) - p x - p (σ x)) → False := by
    intro w hw
    linarith
  constructor
  · intro huv
    refine key u ?_
    have hfu : D u (σ u) - p u - p (σ u) = D u v - p u - p v := by rw [huv]
    calc D u v - p u - p v = D u (σ u) - p u - p (σ u) := hfu.symm
      _ ≤ ∑ x : V, (D x (σ x) - p x - p (σ x)) :=
          Finset.single_le_sum (f := fun x : V => D x (σ x) - p x - p (σ x))
            (fun i _ => hterm i) (Finset.mem_univ u)
  · intro hvu
    refine key v ?_
    have hfu : D v (σ v) - p v - p (σ v) = D u v - p u - p v := by
      rw [hvu, hD v u]
      ring
    calc D u v - p u - p v = D v (σ v) - p v - p (σ v) := hfu.symm
      _ ≤ ∑ x : V, (D x (σ x) - p x - p (σ x)) :=
          Finset.single_le_sum (f := fun x : V => D x (σ x) - p x - p (σ x))
            (fun i _ => hterm i) (Finset.mem_univ v)
