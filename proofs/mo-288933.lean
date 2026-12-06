import OMAStatements.S_mo_288933

namespace OMA.S_mo_288933

private def g (i : ℕ) : Formula := .all i (.eq (.var i) (.var i))

private lemma g_length (i : ℕ) : (g i).length = 5 := by
  simp [g, Formula.length, Term.length]

private lemma g_free (i : ℕ) : (g i).free = ∅ := by
  simp [g, Formula.free, Term.free]

private lemma g_inj : Function.Injective g := by
  intro i j h
  simp only [g, Formula.all.injEq] at h
  exact h.1

private lemma g_mem (n : ℕ) (hn : 5 ≤ n) (i : ℕ) : g i ∈ S n := by
  simp only [S, Set.mem_setOf_eq]
  exact ⟨g_free i, by rw [g_length]; exact hn⟩

private lemma infinite_S (n : ℕ) (hn : 5 ≤ n) : (S n).Infinite := by
  have h : (Set.range g).Infinite := Set.infinite_range_of_injective g_inj
  apply h.mono
  rintro _ ⟨i, rfl⟩
  exact g_mem n hn i

private lemma counts_fin (s : Set Formula) (k : ℕ) (h : Counts s k) : s.Finite := by
  obtain ⟨e⟩ := h
  exact Finite.of_equiv (Fin k) e.symm

private lemma not_counts (n : ℕ) (hn : 5 ≤ n) (d : ℕ) : ¬ Counts (S n) d := by
  intro h
  exact (infinite_S n hn) (counts_fin _ _ h)

end OMA.S_mo_288933

theorem OMA.solution : type_of% @OMA.S_mo_288933.main := by
  intro I E n hn
  constructor
  · rintro ⟨x, a, d, _, hd, _, _⟩
    exact OMA.S_mo_288933.not_counts n hn d hd
  · rintro ⟨x, a, b, d, _, _, hd, _, _⟩
    exact OMA.S_mo_288933.not_counts n hn d hd
