import OMAStatements.S_arxiv_2007_08869
import Mathlib

namespace P14arxiv200708869
open OMA.S_arxiv_2007_08869 MvPolynomial

def Eset {V : Type*} (G : SimpleGraph V) (U : Set V) : Set (V →₀ ℕ) :=
  {s | ∃ i j, (G.Adj i j ∧ i ∈ U ∧ j ∈ U) ∧ s = Finsupp.single i 1 + Finsupp.single j 1}

theorem edge_eq {V : Type*} (K : Type*) [Field K] (G : SimpleGraph V) (U : Set V) :
    edgeIdeal K G U = Ideal.span ((fun s => monomial s (1 : K)) '' Eset G U) := by
  unfold edgeIdeal
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_image, Eset]
  constructor
  · rintro ⟨i, j, h, rfl⟩
    exact ⟨_, ⟨i, j, h, rfl⟩, by simp [X, monomial_mul]⟩
  · rintro ⟨s, ⟨i, j, h, rfl⟩, rfl⟩
    exact ⟨i, j, h, by simp [X, monomial_mul]⟩

theorem nbr_eq {V : Type*} (K : Type*) [Field K] (N : Set V) :
    Ideal.span ((X : V → MvPolynomial V K) '' N) =
      Ideal.span ((fun s => monomial s (1 : K)) '' ((fun y => Finsupp.single y 1) '' N)) := by
  rw [Set.image_image]
  rfl

theorem pair_le {V : Type*} {i j : V} (hij : i ≠ j) (t : V →₀ ℕ) :
    Finsupp.single i 1 + Finsupp.single j 1 ≤ t ↔ 1 ≤ t i ∧ 1 ≤ t j := by
  classical
  rw [Finsupp.le_def]
  constructor
  · intro h
    have hi := h i
    have hj := h j
    simp [Finsupp.single_apply, hij, hij.symm] at hi hj
    exact ⟨hi, hj⟩
  · rintro ⟨hi, hj⟩ v
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases hvi : i = v
    · subst hvi
      simpa [hij.symm] using hi
    · by_cases hvj : j = v
      · subst hvj
        simpa [hvi] using hj
      · simp [hvi, hvj]

theorem add_single_apply_ne {V : Type*} (m : V →₀ ℕ) {x v : V} (h : v ≠ x) :
    (m + Finsupp.single x 1 : V →₀ ℕ) v = m v := by
  classical
  simp [Finsupp.single_apply, Ne.symm h]

theorem key {V : Type*} (G : SimpleGraph V) (x : V) (m : V →₀ ℕ) :
    (∃ s ∈ Eset G Set.univ, s ≤ m + Finsupp.single x 1) ↔
      (∃ s ∈ Eset G (insert x (G.neighborSet x))ᶜ ∪ (fun y => Finsupp.single y 1) '' G.neighborSet x,
        s ≤ m) := by
  classical
  constructor
  · rintro ⟨s, ⟨i, j, ⟨hadj, -, -⟩, rfl⟩, hle⟩
    have hij : i ≠ j := hadj.ne
    obtain ⟨hi, hj⟩ := (pair_le hij _).mp hle
    by_cases hix : i = x
    · subst hix
      have hjx : j ≠ i := hij.symm
      rw [add_single_apply_ne m hjx] at hj
      exact ⟨_, Or.inr ⟨j, hadj, rfl⟩, Finsupp.single_le_iff.mpr hj⟩
    by_cases hjx : j = x
    · subst hjx
      rw [add_single_apply_ne m hix] at hi
      exact ⟨_, Or.inr ⟨i, hadj.symm, rfl⟩, Finsupp.single_le_iff.mpr hi⟩
    rw [add_single_apply_ne m hix] at hi
    rw [add_single_apply_ne m hjx] at hj
    by_cases hxi : G.Adj x i
    · exact ⟨_, Or.inr ⟨i, hxi, rfl⟩, Finsupp.single_le_iff.mpr hi⟩
    by_cases hxj : G.Adj x j
    · exact ⟨_, Or.inr ⟨j, hxj, rfl⟩, Finsupp.single_le_iff.mpr hj⟩
    refine ⟨_, Or.inl ⟨i, j, ⟨hadj, ?_, ?_⟩, rfl⟩, (pair_le hij _).mpr ⟨hi, hj⟩⟩
    · simp only [Set.mem_compl_iff, Set.mem_insert_iff, SimpleGraph.mem_neighborSet, not_or]
      exact ⟨hix, hxi⟩
    · simp only [Set.mem_compl_iff, Set.mem_insert_iff, SimpleGraph.mem_neighborSet, not_or]
      exact ⟨hjx, hxj⟩
  · rintro ⟨s, hs | hs, hle⟩
    · obtain ⟨i, j, ⟨hadj, -, -⟩, rfl⟩ := hs
      exact ⟨_, ⟨i, j, ⟨hadj, trivial, trivial⟩, rfl⟩, hle.trans le_self_add⟩
    · obtain ⟨y, hy, rfl⟩ := hs
      have hxy : x ≠ y := (G.mem_neighborSet x y).mp hy |>.ne
      refine ⟨_, ⟨x, y, ⟨hy, trivial, trivial⟩, rfl⟩, (pair_le hxy _).mpr ⟨?_, ?_⟩⟩
      · simp
      · rw [add_single_apply_ne m hxy.symm]
        exact Finsupp.single_le_iff.mp hle

end P14arxiv200708869

open P14arxiv200708869 OMA.S_arxiv_2007_08869 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_08869.main := by
  intro V K _ G x b
  classical
  rw [edge_eq, edge_eq, nbr_eq, ← Ideal.span_union, ← Set.image_union,
    mem_ideal_span_monomial_image, mem_ideal_span_monomial_image, support_mul_X]
  constructor
  · intro h m hm
    exact (key G x m).mp (h (m + Finsupp.single x 1) (Finset.mem_map_of_mem _ hm))
  · intro h xi hxi
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hxi
    exact (key G x m).mpr (h m hm)
