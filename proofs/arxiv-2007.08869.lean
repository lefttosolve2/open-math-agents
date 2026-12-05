import OMAStatements.S_arxiv_2007_08869
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_08869.main := by
  classical
  intro V K _ G x b
  have hE : ∀ U : Set V, OMA.S_arxiv_2007_08869.edgeIdeal K G U =
      Ideal.span ((fun s => MvPolynomial.monomial s (1 : K)) ''
        {s : V →₀ ℕ | ∃ i j, (G.Adj i j ∧ i ∈ U ∧ j ∈ U) ∧
          s = Finsupp.single i 1 + Finsupp.single j 1}) := by
    intro U
    unfold OMA.S_arxiv_2007_08869.edgeIdeal
    congr 1
    ext p
    constructor
    · rintro ⟨i, j, h, rfl⟩
      exact ⟨_, ⟨i, j, h, rfl⟩, by simp [MvPolynomial.X, MvPolynomial.monomial_mul]⟩
    · rintro ⟨s, ⟨i, j, h, rfl⟩, rfl⟩
      exact ⟨i, j, h, by simp [MvPolynomial.X, MvPolynomial.monomial_mul]⟩
  have hN : Ideal.span ((MvPolynomial.X : V → MvPolynomial V K) '' G.neighborSet x) =
      Ideal.span ((fun s => MvPolynomial.monomial s (1 : K)) ''
        {s : V →₀ ℕ | ∃ y ∈ G.neighborSet x, s = Finsupp.single y 1}) := by
    congr 1
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨s, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, rfl⟩
  rw [hE, hE, hN, ← Ideal.span_union, ← Set.image_union,
    MvPolynomial.mem_ideal_span_monomial_image, MvPolynomial.mem_ideal_span_monomial_image,
    MvPolynomial.support_mul_X]
  have key : ∀ (i j : V) (m : V →₀ ℕ), i ≠ j →
      (Finsupp.single i 1 + Finsupp.single j 1 ≤ m ↔ 1 ≤ m i ∧ 1 ≤ m j) := by
    intro i j m hij
    constructor
    · intro h
      have hi := h i
      have hj := h j
      simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg hij,
        if_neg hij.symm, ↓reduceIte] at hi hj
      exact ⟨by omega, by omega⟩
    · rintro ⟨hi, hj⟩ k
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      by_cases hki : i = k
      · subst hki
        rw [if_pos rfl, if_neg hij.symm]
        omega
      · by_cases hkj : j = k
        · subst hkj
          rw [if_neg hki, if_pos rfl]
          omega
        · rw [if_neg hki, if_neg hkj]
          omega
  constructor
  · intro h m hm
    obtain ⟨s, ⟨i, j, ⟨hadj, -, -⟩, rfl⟩, hs⟩ := h _ (Finset.mem_map_of_mem _ hm)
    have hij : i ≠ j := hadj.ne
    have hs' : 1 ≤ (m + Finsupp.single x 1 : V →₀ ℕ) i ∧
        1 ≤ (m + Finsupp.single x 1 : V →₀ ℕ) j :=
      (key i j _ hij).1 hs
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hs'
    by_cases hix : x = i
    · subst hix
      have h2 := hs'.2
      rw [if_neg hij] at h2
      exact ⟨Finsupp.single j 1, Or.inr ⟨j, hadj, rfl⟩, Finsupp.single_le_iff.2 (by omega)⟩
    · by_cases hjx : x = j
      · subst hjx
        have h1 := hs'.1
        rw [if_neg hix] at h1
        exact ⟨Finsupp.single i 1, Or.inr ⟨i, hadj.symm, rfl⟩, Finsupp.single_le_iff.2 (by omega)⟩
      · rw [if_neg hix, if_neg hjx] at hs'
        by_cases hai : G.Adj x i
        · exact ⟨Finsupp.single i 1, Or.inr ⟨i, hai, rfl⟩, Finsupp.single_le_iff.2 (by omega)⟩
        · by_cases haj : G.Adj x j
          · exact ⟨Finsupp.single j 1, Or.inr ⟨j, haj, rfl⟩, Finsupp.single_le_iff.2 (by omega)⟩
          · refine ⟨_, Or.inl ⟨i, j, ⟨hadj, ?_, ?_⟩, rfl⟩, (key i j m hij).2 ⟨by omega, by omega⟩⟩
            · rintro (h1 | h1)
              · exact hix h1.symm
              · exact hai h1
            · rintro (h1 | h1)
              · exact hjx h1.symm
              · exact haj h1
  · intro h m' hm'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hm'
    obtain ⟨s, hsU, hs⟩ := h m hm
    have hle : m ≤ m + Finsupp.single x 1 := le_self_add
    rcases hsU with ⟨i, j, ⟨hadj, -, -⟩, rfl⟩ | ⟨y, hy, rfl⟩
    · exact ⟨_, ⟨i, j, ⟨hadj, trivial, trivial⟩, rfl⟩, le_trans hs hle⟩
    · refine ⟨_, ⟨x, y, ⟨hy, trivial, trivial⟩, rfl⟩, ?_⟩
      show Finsupp.single x 1 + Finsupp.single y 1 ≤ m + Finsupp.single x 1
      rw [add_comm]
      exact add_le_add hs le_rfl
