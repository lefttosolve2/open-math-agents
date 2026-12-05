import OMAStatements.S_arxiv_2007_08869
import Mathlib

/-!
All ideals involved are monomial ideals. We write both edge ideals and the ideal of the neighbour
variables as spans of monomials, use the membership criterion `mem_ideal_span_monomial_image`
(every monomial of the support is divisible by a generator) and `support_mul_X`, and compare the
two conditions monomial by monomial: an edge `ij` dividing `m * x` either contains `x` (then its
other end is a neighbour dividing `m`), or has an end in `Nb(x)`, or avoids `Nb[x]` and divides `m`.
-/

open OMA.S_arxiv_2007_08869 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_08869.main := by
  classical
  intro V K _ G x b
  let S : Set V → Set (V →₀ ℕ) := fun U =>
    {m | ∃ i j, (G.Adj i j ∧ i ∈ U ∧ j ∈ U) ∧ m = Finsupp.single i 1 + Finsupp.single j 1}
  have hS : ∀ U, OMA.S_arxiv_2007_08869.edgeIdeal K G U =
      Ideal.span ((fun s => monomial s (1 : K)) '' S U) := by
    intro U
    unfold OMA.S_arxiv_2007_08869.edgeIdeal
    congr 1
    ext p
    constructor
    · rintro ⟨i, j, h, rfl⟩
      exact ⟨_, ⟨i, j, h, rfl⟩, by simp only [X, monomial_mul, one_mul]⟩
    · rintro ⟨_, ⟨i, j, h, rfl⟩, rfl⟩
      exact ⟨i, j, h, by simp only [X, monomial_mul, one_mul]⟩
  have hT : (X '' G.neighborSet x : Set (MvPolynomial V K)) =
      (fun s => monomial s (1 : K)) '' ((fun y : V => Finsupp.single y (1 : ℕ)) '' G.neighborSet x) :=
    (Set.image_image (fun s => monomial s (1 : K)) (fun y : V => Finsupp.single y (1 : ℕ)) _).symm
  have key : ∀ m : V →₀ ℕ, (∃ s ∈ S Set.univ, s ≤ m + Finsupp.single x 1) ↔
      ∃ s ∈ S (insert x (G.neighborSet x))ᶜ ∪
        (fun y : V => Finsupp.single y (1 : ℕ)) '' G.neighborSet x, s ≤ m := by
    intro m
    constructor
    · rintro ⟨s, ⟨i, j, ⟨hij, -, -⟩, rfl⟩, hle⟩
      rw [Finsupp.le_def] at hle
      have hne : i ≠ j := G.ne_of_adj hij
      have one : ∀ k, k ≠ x → (Finsupp.single i 1 + Finsupp.single j 1 : V →₀ ℕ) k ≤ m k := by
        intro k hk
        have := hle k
        rw [Finsupp.add_apply m (Finsupp.single x 1), Finsupp.single_eq_of_ne hk, add_zero] at this
        exact this
      by_cases hix : i = x
      · have hjx : j ≠ x := fun h => hne (hix.trans h.symm)
        refine ⟨Finsupp.single j 1, Or.inr ⟨j, ?_, rfl⟩, ?_⟩
        · show G.Adj x j
          rw [← hix]
          exact hij
        · rw [Finsupp.single_le_iff]
          have := one j hjx
          rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
          omega
      by_cases hjx : j = x
      · refine ⟨Finsupp.single i 1, Or.inr ⟨i, ?_, rfl⟩, ?_⟩
        · show G.Adj x i
          rw [← hjx]
          exact hij.symm
        · rw [Finsupp.single_le_iff]
          have := one i hix
          rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
          omega
      by_cases hiN : G.Adj x i
      · refine ⟨Finsupp.single i 1, Or.inr ⟨i, hiN, rfl⟩, ?_⟩
        rw [Finsupp.single_le_iff]
        have := one i hix
        rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
        omega
      by_cases hjN : G.Adj x j
      · refine ⟨Finsupp.single j 1, Or.inr ⟨j, hjN, rfl⟩, ?_⟩
        rw [Finsupp.single_le_iff]
        have := one j hjx
        rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
        omega
      refine ⟨_, Or.inl ⟨i, j, ⟨hij, ?_, ?_⟩, rfl⟩, ?_⟩
      · rintro (h | h)
        exacts [hix h, hiN h]
      · rintro (h | h)
        exacts [hjx h, hjN h]
      · rw [Finsupp.le_def]
        intro k
        by_cases hk : k = x
        · rw [hk, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hix),
            Finsupp.single_eq_of_ne (Ne.symm hjx)]
          omega
        · exact one k hk
    · rintro ⟨s, (⟨i, j, ⟨hij, -, -⟩, rfl⟩ | ⟨y, hy, rfl⟩), hle⟩
      · exact ⟨_, ⟨i, j, ⟨hij, Set.mem_univ _, Set.mem_univ _⟩, rfl⟩, hle.trans le_self_add⟩
      · refine ⟨Finsupp.single x 1 + Finsupp.single y 1,
          ⟨x, y, ⟨hy, Set.mem_univ _, Set.mem_univ _⟩, rfl⟩, ?_⟩
        rw [add_comm (Finsupp.single x 1)]
        exact add_le_add hle le_rfl
  rw [hS, hS, hT, ← Ideal.span_union, ← Set.image_union, mem_ideal_span_monomial_image,
    mem_ideal_span_monomial_image, support_mul_X]
  constructor
  · intro h m hm
    exact (key m).1 (h _ (Finset.mem_map_of_mem _ hm))
  · intro h m' hm'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hm'
    exact (key m).2 (h m hm)
