import OMAStatements.S_arxiv_2007_08869

namespace OMA.P2007

open MvPolynomial OMA.S_arxiv_2007_08869

theorem two_le {V : Type*} (i j : V) (hij : i ≠ j) (m : V →₀ ℕ) :
    Finsupp.single i 1 + Finsupp.single j 1 ≤ m ↔ 1 ≤ m i ∧ 1 ≤ m j := by
  classical
  constructor
  · intro h
    have hi := Finsupp.le_def.mp h i
    have hj := Finsupp.le_def.mp h j
    simp [Finsupp.single_apply, hij, hij.symm] at hi hj
    exact ⟨hi, hj⟩
  · rintro ⟨hi, hj⟩
    rw [Finsupp.le_def]
    intro k
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases hki : i = k
    · subst hki; simp [Ne.symm hij]; exact hi
    · by_cases hkj : j = k
      · subst hkj; simp [hki]; exact hj
      · simp [hki, hkj]

theorem edge_eq {V : Type*} (K : Type*) [Field K] (G : SimpleGraph V) (U : Set V) :
    edgeIdeal K G U = Ideal.span ((fun s => monomial s (1 : K)) ''
      {s | ∃ i j, (G.Adj i j ∧ i ∈ U ∧ j ∈ U) ∧ s = Finsupp.single i 1 + Finsupp.single j 1}) := by
  unfold edgeIdeal
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨i, j, h, rfl⟩
    exact ⟨_, ⟨i, j, h, rfl⟩, by rw [X, X, monomial_mul, one_mul]⟩
  · rintro ⟨s, ⟨i, j, h, rfl⟩, rfl⟩
    exact ⟨i, j, h, by rw [X, X, monomial_mul, one_mul]⟩

theorem X_eq {V : Type*} (K : Type*) [Field K] (N : Set V) :
    (X '' N : Set (MvPolynomial V K)) =
      (fun s => monomial s (1 : K)) '' ((fun y => Finsupp.single y 1) '' N) := by
  rw [Set.image_image]; rfl

end OMA.P2007

open MvPolynomial OMA.S_arxiv_2007_08869 OMA.P2007 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_08869.main := by
  classical
  intro V K _ G x b
  rw [edge_eq, edge_eq, X_eq, ← Ideal.span_union, ← Set.image_union,
    mem_ideal_span_monomial_image, mem_ideal_span_monomial_image, support_mul_X]
  simp only [Finset.mem_map, addRightEmbedding_apply, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun m _ => ?_
  simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_image, Set.mem_univ, and_true,
    Set.mem_compl_iff, Set.mem_insert_iff, SimpleGraph.mem_neighborSet, not_or]
  constructor
  · rintro ⟨s, ⟨i, j, hij, rfl⟩, hle⟩
    have hne : i ≠ j := hij.ne
    rw [two_le i j hne] at hle
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hle
    by_cases hix : x = i
    · subst hix
      refine ⟨Finsupp.single j 1, Or.inr ⟨j, hij, rfl⟩, ?_⟩
      rw [Finsupp.single_le_iff]
      have := hle.2; simp [hne] at this; exact this
    · by_cases hjx : x = j
      · subst hjx
        refine ⟨Finsupp.single i 1, Or.inr ⟨i, hij.symm, rfl⟩, ?_⟩
        rw [Finsupp.single_le_iff]
        have := hle.1; simp [hix] at this; exact this
      · have h1 : 1 ≤ m i := by have := hle.1; simp [hix] at this; exact this
        have h2 : 1 ≤ m j := by have := hle.2; simp [hjx] at this; exact this
        by_cases hai : G.Adj x i
        · exact ⟨Finsupp.single i 1, Or.inr ⟨i, hai, rfl⟩, Finsupp.single_le_iff.mpr h1⟩
        · by_cases haj : G.Adj x j
          · exact ⟨Finsupp.single j 1, Or.inr ⟨j, haj, rfl⟩, Finsupp.single_le_iff.mpr h2⟩
          · refine ⟨Finsupp.single i 1 + Finsupp.single j 1,
              Or.inl ⟨i, j, ⟨hij, ⟨Ne.symm hix, hai⟩, ⟨Ne.symm hjx, haj⟩⟩, rfl⟩, ?_⟩
            exact (two_le i j hne m).mpr ⟨h1, h2⟩
  · rintro ⟨s, hs, hle⟩
    rcases hs with ⟨i, j, ⟨hij, -, -⟩, rfl⟩ | ⟨y, hy, rfl⟩
    · exact ⟨_, ⟨i, j, hij, rfl⟩, hle.trans le_self_add⟩
    · refine ⟨Finsupp.single x 1 + Finsupp.single y 1, ⟨x, y, hy, rfl⟩, ?_⟩
      rw [add_comm m]
      exact add_le_add le_rfl hle
