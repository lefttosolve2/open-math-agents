import OMAStatements.S_mo_255281

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_255281.main := by
  intro V _ _ G _
  classical
  have hsum (a : Sym2 V → ℝ) (ha : ∀ v ∉ G.edgeSet, a v = 0) (i : V) :
      (G.incMatrix ℝ *ᵥ a) i = ∑ j, a s(i, j) := by
    calc
      _ = ∑ e : G.incidenceSet i, a e := by
        simp only [Matrix.mulVec, dotProduct, SimpleGraph.incMatrix_apply', ite_mul,
          one_mul, zero_mul]
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype _ (by simp) a
      _ = ∑ j : G.neighborSet i, a s(i, j.1) := by
        exact (Equiv.sum_comp (G.incidenceSetEquivNeighborSet i).symm
          (fun e : G.incidenceSet i => a e)).symm
      _ = ∑ j, a s(i, j) := by
        rw [← Finset.sum_subtype (Finset.univ.filter (G.Adj i))
          (p := fun j => j ∈ G.neighborSet i) (by simp) (fun j => a s(i, j))]
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j _ hj
        apply ha
        simpa using hj
  let f (a : {a : Sym2 V → ℝ // (∀ v ∉ G.edgeSet, a v = 0) ∧ G.incMatrix ℝ *ᵥ a = 0}) :
      {b : V → V → ℝ // (∀ i j, b i j = b j i) ∧
        (∀ i j, ¬ G.Adj i j → b i j = 0) ∧
        (∀ i, ∑ j, b i j = 0) ∧ (∀ j, ∑ i, b i j = 0)} := by
    refine ⟨fun i j => a.1 s(i, j), ?_, ?_, ?_, ?_⟩
    · intro i j
      exact congrArg a.1 Sym2.eq_swap
    · intro i j hij
      exact a.2.1 _ (by simpa using hij)
    · intro i
      rw [← hsum a.1 a.2.1 i, a.2.2]
      rfl
    · intro j
      change (∑ i, a.1 s(i, j)) = 0
      simp_rw [fun i : V => (Sym2.eq_swap : s(i, j) = s(j, i))]
      rw [← hsum a.1 a.2.1 j, a.2.2]
      rfl
  let g (b : {b : V → V → ℝ // (∀ i j, b i j = b j i) ∧
      (∀ i j, ¬ G.Adj i j → b i j = 0) ∧
      (∀ i, ∑ j, b i j = 0) ∧ (∀ j, ∑ i, b i j = 0)}) :
      {a : Sym2 V → ℝ // (∀ v ∉ G.edgeSet, a v = 0) ∧ G.incMatrix ℝ *ᵥ a = 0} := by
    let a := Sym2.lift ⟨b.1, b.2.1⟩
    have h : ∀ v ∉ G.edgeSet, a v = 0 := by
      rw [Sym2.forall]
      exact fun i j hj => b.2.2.1 i j (by simpa using hj)
    refine ⟨a, h, funext fun i => ?_⟩
    rw [hsum a h i]
    exact b.2.2.2.1 i
  refine ⟨⟨f, g, ?_, ?_⟩, ?_⟩
  · intro a
    apply Subtype.ext
    funext e
    induction e using Sym2.inductionOn with
    | _ i j => rfl
  · intro b
    apply Subtype.ext
    rfl
  · intros
    rfl
