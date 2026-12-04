import OMAStatements.S_arxiv_2203_15079

open OMA.S_arxiv_2203_15079

theorem sum_swap_15079 {V : Type} [DecidableEq V] (l : List (V × V)) :
    ((l.map Prod.swap).map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum =
      -(l.map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
    simp only [Prod.fst_swap, Prod.snd_swap]
    abel

def edgeGroup {V : Type} [DecidableEq V] (G : SimpleGraph V) : AddSubgroup (V → ℤ) where
  carrier := {x | ∃ edges : List (V × V), (∀ e ∈ edges, G.Adj e.1 e.2) ∧
      (edges.map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum = x}
  zero_mem' := ⟨[], by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨l1, h1, s1⟩ ⟨l2, h2, s2⟩
    refine ⟨l1 ++ l2, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with h | h
      · exact h1 e h
      · exact h2 e h
    · rw [List.map_append, List.sum_append, s1, s2]
  neg_mem' := by
    rintro x ⟨l, h, s⟩
    refine ⟨l.map Prod.swap, ?_, ?_⟩
    · intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact (h e' he').symm
    · rw [← s]
      exact sum_swap_15079 l

theorem reach_mem {V : Type} [DecidableEq V] (G : SimpleGraph V) (a b : V) (p : G.Walk a b) :
    vertexDivisor a - vertexDivisor b ∈ edgeGroup G := by
  induction p with
  | nil => simp
  | @cons a c b hac p ih =>
    have h1 : vertexDivisor a - vertexDivisor c ∈ edgeGroup G :=
      ⟨[(a, c)], by simpa using hac, by simp⟩
    have := (edgeGroup G).add_mem h1 ih
    simpa using this

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_15079.main := by
  intro V _ _ G hG D hD
  obtain ⟨r⟩ := hG.nonempty
  have hmem : D ∈ edgeGroup G := by
    have hsum : D = ∑ v, D v • (vertexDivisor v - vertexDivisor r) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hD, zero_smul, sub_zero]
      funext w
      simp [vertexDivisor, Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    refine AddSubgroup.sum_mem _ (fun v _ => AddSubgroup.zsmul_mem _ ?_ _)
    exact reach_mem G v r (hG.preconnected v r).some
  exact hmem
