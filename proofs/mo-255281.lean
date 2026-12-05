import OMAStatements.S_mo_255281

-- Problem: incidence matrix
-- Upstream: formal-conjectures statements/mo-255281.lean:0 (declaration OMA.S_mo_255281.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open Finset in
theorem OMA.incKey {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : Sym2 V → ℝ) (ha : ∀ e ∉ G.edgeSet, a e = 0) (i : V) :
    ∑ j, a s(i, j) = (Matrix.mulVec (G.incMatrix ℝ) a) i := by
  have h1 : ∑ j ∈ G.neighborFinset i, a s(i, j) = ∑ j, a s(i, j) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    apply ha
    simpa using hj
  rw [← h1]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_of_injOn (fun j => s(i, j))
  · intro x _ y _ h
    exact Sym2.congr_right.mp h
  · intro _ _
    simp
  · intro e _ he
    by_cases hmem : e ∈ G.incidenceSet i
    · exfalso
      apply he
      obtain ⟨hE, hi⟩ := hmem
      obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.mp hi
      refine ⟨j, ?_, rfl⟩
      simpa using hE
    · rw [G.incMatrix_of_notMem_incidenceSet hmem, zero_mul]
  · intro j hj
    have hadj : G.Adj i j := by simpa using hj
    have hmem : s(i, j) ∈ G.incidenceSet i := by
      refine ⟨?_, ?_⟩
      · simpa using hadj
      · simp
    rw [G.incMatrix_of_mem_incidenceSet hmem, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_255281.main := by
  intro V _ _ G _
  refine ⟨{
    toFun := fun a => ⟨fun i j => a.1 s(i, j), ?_, ?_, ?_, ?_⟩
    invFun := fun b => ⟨Sym2.lift ⟨b.1, fun i j => b.2.1 i j⟩, ?_, ?_⟩
    left_inv := ?_
    right_inv := ?_ }, fun a i j => rfl⟩
  · intro i j
    change a.1 s(i, j) = a.1 s(j, i)
    rw [Sym2.eq_swap]
  · intro i j h
    apply a.2.1
    simpa using h
  · intro i
    change ∑ j, a.1 s(i, j) = 0
    rw [OMA.incKey G a.1 a.2.1 i, a.2.2]
    rfl
  · intro j
    change ∑ i, a.1 s(i, j) = 0
    have h : ∑ i, a.1 s(i, j) = ∑ i, a.1 s(j, i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Sym2.eq_swap]
    rw [h, OMA.incKey G a.1 a.2.1 j, a.2.2]
    rfl
  · intro e
    induction e using Sym2.ind with
    | _ i j =>
      intro h
      have h2 : ¬ G.Adj i j := by simpa using h
      simpa using b.2.2.1 i j h2
  · funext i
    rw [← OMA.incKey G _ ?_ i]
    · simpa using b.2.2.2.1 i
    · intro e
      induction e using Sym2.ind with
      | _ i j =>
        intro h
        have h2 : ¬ G.Adj i j := by simpa using h
        simpa using b.2.2.1 i j h2
  · intro a
    apply Subtype.ext
    funext e
    induction e using Sym2.ind with
    | _ i j => rfl
  · intro b
    apply Subtype.ext
    funext i j
    rfl
