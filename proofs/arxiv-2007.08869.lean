import OMAStatements.S_arxiv_2007_08869
import Mathlib

open OMA.S_arxiv_2007_08869
open MvPolynomial

namespace OMA.P_arxiv_2007_08869

def edgeGens {V : Type*} (K : Type*) [Field K] (A : V → V → Prop) : Set (MvPolynomial V K) :=
  {p | ∃ i j, A i j ∧ p = X i * X j}

theorem le_iff {V : Type*} [DecidableEq V] {i j : V} (hij : i ≠ j) (m : V →₀ ℕ) :
    Finsupp.single i 1 + Finsupp.single j 1 ≤ m ↔ 1 ≤ m i ∧ 1 ≤ m j := by
  rw [Finsupp.le_def]
  constructor
  · intro h
    have h1 := h i
    have h2 := h j
    simp [hij, hij.symm] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ k
    by_cases hi : k = i
    · subst hi; simp [hij.symm]; exact h1
    · by_cases hj : k = j
      · subst hj; simp [hij]; exact h2
      · simp [Ne.symm hi, Ne.symm hj]

theorem gens_eq {V : Type*} (K : Type*) [Field K] (A : V → V → Prop) :
    edgeGens K A = (fun s => monomial s (1 : K)) ''
      {s | ∃ i j, A i j ∧ s = Finsupp.single i 1 + Finsupp.single j 1} := by
  ext p
  simp only [edgeGens, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨i, j, h, rfl⟩
    exact ⟨_, ⟨i, j, h, rfl⟩, by simp [X, monomial_mul]⟩
  · rintro ⟨s, ⟨i, j, h, rfl⟩, rfl⟩
    exact ⟨i, j, h, by simp [X, monomial_mul]⟩

end OMA.P_arxiv_2007_08869

open OMA.P_arxiv_2007_08869 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_08869.main := by
  intro V K _ G x b
  classical
  have hX : (X '' G.neighborSet x : Set (MvPolynomial V K)) =
      (fun s => monomial s (1 : K)) '' ((fun y => Finsupp.single y 1) '' G.neighborSet x) := by
    rw [Set.image_image]; rfl
  have e1 : edgeIdeal K G Set.univ =
      Ideal.span (edgeGens K (fun i j => G.Adj i j ∧ i ∈ Set.univ ∧ j ∈ Set.univ)) := rfl
  have e2 : edgeIdeal K G (insert x (G.neighborSet x))ᶜ =
      Ideal.span (edgeGens K (fun i j => G.Adj i j ∧ i ∈ (insert x (G.neighborSet x))ᶜ ∧
        j ∈ (insert x (G.neighborSet x))ᶜ)) := rfl
  rw [e1, e2, ← Ideal.span_union, gens_eq, gens_eq, hX, ← Set.image_union,
    mem_ideal_span_monomial_image, mem_ideal_span_monomial_image, support_mul_X]
  simp only [Finset.mem_map, addRightEmbedding_apply, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image]
  refine forall₂_congr (fun m _ => ?_)
  constructor
  · rintro ⟨s, ⟨i, j, ⟨hij, -, -⟩, rfl⟩, hle⟩
    rw [le_iff hij.ne] at hle
    obtain ⟨h1, h2⟩ := hle
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h1 h2
    by_cases hix : x = i
    · subst hix
      have hj : ¬ x = j := hij.ne
      rw [if_neg hj] at h2
      exact ⟨_, Or.inr ⟨j, hij, rfl⟩, by simpa using h2⟩
    · by_cases hjx : x = j
      · subst hjx
        rw [if_neg hix] at h1
        exact ⟨_, Or.inr ⟨i, hij.symm, rfl⟩, by simpa using h1⟩
      · rw [if_neg hix] at h1; rw [if_neg hjx] at h2
        by_cases a1 : G.Adj x i
        · exact ⟨_, Or.inr ⟨i, a1, rfl⟩, by simpa using h1⟩
        · by_cases a2 : G.Adj x j
          · exact ⟨_, Or.inr ⟨j, a2, rfl⟩, by simpa using h2⟩
          · refine ⟨_, Or.inl ⟨i, j, ⟨hij, ?_, ?_⟩, rfl⟩,
              (le_iff hij.ne m).2 ⟨by simpa using h1, by simpa using h2⟩⟩
            · simp [Ne.symm hix, a1]
            · simp [Ne.symm hjx, a2]
  · rintro ⟨s, hs | hs, hle⟩
    · obtain ⟨i, j, ⟨hij, -, -⟩, rfl⟩ := hs
      exact ⟨_, ⟨i, j, ⟨hij, Set.mem_univ _, Set.mem_univ _⟩, rfl⟩, hle.trans (by simp)⟩
    · obtain ⟨y, hy, rfl⟩ := hs
      refine ⟨_, ⟨x, y, ⟨hy, Set.mem_univ _, Set.mem_univ _⟩, rfl⟩, ?_⟩
      rw [add_comm]
      exact add_le_add hle le_rfl
