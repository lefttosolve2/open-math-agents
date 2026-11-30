import OMAReductions.R_RingelConjecture_ringel_conjecture_R1_H1_R1

-- Credit: @Oceanswave
/-!
# Path graphs are graceful

Proves `RingelConjecture.ringel_conjecture.R1.H1.R1.H1`: for a path on `m + 1` vertices
(where `m = T.edgeFinset.card` by `SimpleGraph.IsTree.card_edgeFinset`), the alternating
labeling `k ↦ k / 2` (for even `k`) and `k ↦ m - k / 2` (for odd `k`) is injective into
`{0, …, m}` and assigns edge `{k, k + 1}` the difference `m - k`, covering `1, …, m`.
-/

theorem OMA.solution : OMA.R_RingelConjecture_ringel_conjecture_R1_H1_R1.H1 := by
  intro V _ _ T _ hT ⟨e, he⟩
  let m : ℕ := T.edgeFinset.card
  have hm : m + 1 = Fintype.card V := hT.card_edgeFinset
  let g : ℕ → ℕ := fun k ↦ if k % 2 = 0 then k / 2 else m - k / 2
  have hg_le : ∀ k ≤ m, g k ≤ m := fun k hk ↦ by dsimp [g]; split_ifs <;> omega
  have hg_inj : ∀ j ≤ m, ∀ k ≤ m, g j = g k → j = k := fun j hj k hk hjk ↦ by
    dsimp [g] at hjk; split_ifs at hjk <;> omega
  have hg_diff : ∀ k < m, Int.natAbs ((g k : ℤ) - (g (k + 1) : ℤ)) = m - k := by
    intro k hk
    by_cases hpar : k % 2 = 0
    · have hle : g k ≤ g (k + 1) := by dsimp [g]; split_ifs <;> omega
      rw [Int.natAbs_natCast_sub_natCast_of_le hle]
      dsimp [g]; split_ifs <;> omega
    · have hge : g (k + 1) ≤ g k := by dsimp [g]; split_ifs <;> omega
      rw [Int.natAbs_natCast_sub_natCast_of_ge hge]
      dsimp [g]; split_ifs <;> omega
  refine ⟨fun v ↦ g (e v).val, ?_, ?_, ?_⟩
  · intro u v huv
    have := (e u).isLt
    have := (e v).isLt
    exact e.injective (Fin.ext (hg_inj (e u).val (by omega) (e v).val (by omega) huv))
  · intro v
    have := (e v).isLt
    exact hg_le (e v).val (by omega)
  · ext d
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      induction x using Sym2.ind with
      | h u v =>
        have hadj : T.Adj u v := T.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hx)
        have := (e u).isLt
        have := (e v).isLt
        change 1 ≤ Int.natAbs ((g (e u).val : ℤ) - (g (e v).val : ℤ)) ∧
          Int.natAbs ((g (e u).val : ℤ) - (g (e v).val : ℤ)) ≤ m
        rcases (he u v).mp hadj with huv | hvu
        · rw [← huv, hg_diff (e u).val (by omega)]; omega
        · rw [← Int.natAbs_neg, neg_sub, ← hvu, hg_diff (e v).val (by omega)]; omega
    · rintro ⟨hd1, hdm⟩
      let k : ℕ := m - d
      let u : V := e.symm ⟨k, by omega⟩
      let v : V := e.symm ⟨k + 1, by omega⟩
      have hu : (e u).val = k := congrArg Fin.val (e.apply_symm_apply ⟨k, by omega⟩)
      have hv : (e v).val = k + 1 := congrArg Fin.val (e.apply_symm_apply ⟨k + 1, by omega⟩)
      refine ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr (T.mem_edgeSet.mpr ?_), ?_⟩
      · exact (he u v).mpr (Or.inl (by omega))
      · change Int.natAbs ((g (e u).val : ℤ) - (g (e v).val : ℤ)) = d
        rw [hu, hv, hg_diff k (by omega)]
        omega
