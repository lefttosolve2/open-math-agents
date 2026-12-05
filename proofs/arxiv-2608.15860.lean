import OMAStatements.S_arxiv_2608_15860

open OMA.S_arxiv_2608_15860 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15860.main := by
  intro f ⟨k, hk⟩
  have hE : ∀ a b c d : Vertex, [a, b, c, d].Nodup → edgeChange a b c d ∈ realizable :=
    fun a b c d h => AddSubgroup.subset_closure ⟨a, b, c, d, h, rfl⟩
  have g0 : (![2, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Split → ℤ) ∈ realizable := by
    have e : (![2, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Split → ℤ) = (1 : ℤ) • edgeChange 0 1 3 4 + (1 : ℤ) • edgeChange 0 2 3 5 + (1 : ℤ) • edgeChange 1 5 2 4 := by decide
    rw [e]; exact (AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ (hE 0 1 3 4 (by decide)) _) (AddSubgroup.zsmul_mem _ (hE 0 2 3 5 (by decide)) _)) (AddSubgroup.zsmul_mem _ (hE 1 5 2 4 (by decide)) _))
  have g1 : (![1, 1, 0, 0, 0, 0, 0, 0, 0, 0] : Split → ℤ) ∈ realizable := by
    have e : (![1, 1, 0, 0, 0, 0, 0, 0, 0, 0] : Split → ℤ) = (1 : ℤ) • edgeChange 0 1 4 5 := by decide
    rw [e]; exact (AddSubgroup.zsmul_mem _ (hE 0 1 4 5 (by decide)) _)
  have g2 : (![1, 0, 1, 0, 0, 0, 0, 0, 0, 0] : Split → ℤ) ∈ realizable := by
    have e : (![1, 0, 1, 0, 0, 0, 0, 0, 0, 0] : Split → ℤ) = (-1 : ℤ) • edgeChange 0 2 3 4 + (-1 : ℤ) • edgeChange 1 4 2 5 := by decide
    rw [e]; exact (AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ (hE 0 2 3 4 (by decide)) _) (AddSubgroup.zsmul_mem _ (hE 1 4 2 5 (by decide)) _))
  have g3 : (![1, 0, 0, 1, 0, 0, 0, 0, 0, 0] : Split → ℤ) ∈ realizable := by
    have e : (![1, 0, 0, 1, 0, 0, 0, 0, 0, 0] : Split → ℤ) = (1 : ℤ) • edgeChange 0 1 3 4 := by decide
    rw [e]; exact (AddSubgroup.zsmul_mem _ (hE 0 1 3 4 (by decide)) _)
  have g4 : (![1, 0, 0, 0, 1, 0, 0, 0, 0, 0] : Split → ℤ) ∈ realizable := by
    have e : (![1, 0, 0, 0, 1, 0, 0, 0, 0, 0] : Split → ℤ) = (1 : ℤ) • edgeChange 0 1 3 4 + (-1 : ℤ) • edgeChange 1 5 2 3 := by decide
    rw [e]; exact (AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ (hE 0 1 3 4 (by decide)) _) (AddSubgroup.zsmul_mem _ (hE 1 5 2 3 (by decide)) _))
  have g5 : (![1, 0, 0, 0, 0, 1, 0, 0, 0, 0] : Split → ℤ) ∈ realizable := by
    have e : (![1, 0, 0, 0, 0, 1, 0, 0, 0, 0] : Split → ℤ) = (1 : ℤ) • edgeChange 0 2 3 5 := by decide
    rw [e]; exact (AddSubgroup.zsmul_mem _ (hE 0 2 3 5 (by decide)) _)
  have g6 : (![1, 0, 0, 0, 0, 0, 1, 0, 0, 0] : Split → ℤ) ∈ realizable := by
    have e : (![1, 0, 0, 0, 0, 0, 1, 0, 0, 0] : Split → ℤ) = (-1 : ℤ) • edgeChange 0 1 3 5 + (-1 : ℤ) • edgeChange 1 4 2 5 := by decide
    rw [e]; exact (AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ (hE 0 1 3 5 (by decide)) _) (AddSubgroup.zsmul_mem _ (hE 1 4 2 5 (by decide)) _))
  have g7 : (![1, 0, 0, 0, 0, 0, 0, 1, 0, 0] : Split → ℤ) ∈ realizable := by
    have e : (![1, 0, 0, 0, 0, 0, 0, 1, 0, 0] : Split → ℤ) = (1 : ℤ) • edgeChange 1 2 3 4 := by decide
    rw [e]; exact (AddSubgroup.zsmul_mem _ (hE 1 2 3 4 (by decide)) _)
  have g8 : (![1, 0, 0, 0, 0, 0, 0, 0, 1, 0] : Split → ℤ) ∈ realizable := by
    have e : (![1, 0, 0, 0, 0, 0, 0, 0, 1, 0] : Split → ℤ) = (1 : ℤ) • edgeChange 0 1 3 4 + (-1 : ℤ) • edgeChange 0 5 2 4 := by decide
    rw [e]; exact (AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ (hE 0 1 3 4 (by decide)) _) (AddSubgroup.zsmul_mem _ (hE 0 5 2 4 (by decide)) _))
  have g9 : (![1, 0, 0, 0, 0, 0, 0, 0, 0, 1] : Split → ℤ) ∈ realizable := by
    have e : (![1, 0, 0, 0, 0, 0, 0, 0, 0, 1] : Split → ℤ) = (1 : ℤ) • edgeChange 1 2 4 5 := by decide
    rw [e]; exact (AddSubgroup.zsmul_mem _ (hE 1 2 4 5 (by decide)) _)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, f 0 - (f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9) = 2 * m := ⟨k - (f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9), by simp only [Fin.univ_succ, Finset.sum_cons, Finset.sum_map, Function.Embedding.coeFn_mk] at hk; simp at hk; omega⟩
  have hf : f = f 1 • (![1, 1, 0, 0, 0, 0, 0, 0, 0, 0] : Split → ℤ) + f 2 • (![1, 0, 1, 0, 0, 0, 0, 0, 0, 0] : Split → ℤ) + f 3 • (![1, 0, 0, 1, 0, 0, 0, 0, 0, 0] : Split → ℤ) + f 4 • (![1, 0, 0, 0, 1, 0, 0, 0, 0, 0] : Split → ℤ) + f 5 • (![1, 0, 0, 0, 0, 1, 0, 0, 0, 0] : Split → ℤ) + f 6 • (![1, 0, 0, 0, 0, 0, 1, 0, 0, 0] : Split → ℤ) + f 7 • (![1, 0, 0, 0, 0, 0, 0, 1, 0, 0] : Split → ℤ) + f 8 • (![1, 0, 0, 0, 0, 0, 0, 0, 1, 0] : Split → ℤ) + f 9 • (![1, 0, 0, 0, 0, 0, 0, 0, 0, 1] : Split → ℤ) + m • (![2, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Split → ℤ) := by
    funext s; fin_cases s <;> simp <;> omega
  rw [hf]; exact (AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ g1 _) (AddSubgroup.zsmul_mem _ g2 _)) (AddSubgroup.zsmul_mem _ g3 _)) (AddSubgroup.zsmul_mem _ g4 _)) (AddSubgroup.zsmul_mem _ g5 _)) (AddSubgroup.zsmul_mem _ g6 _)) (AddSubgroup.zsmul_mem _ g7 _)) (AddSubgroup.zsmul_mem _ g8 _)) (AddSubgroup.zsmul_mem _ g9 _)) (AddSubgroup.zsmul_mem _ g0 _))
