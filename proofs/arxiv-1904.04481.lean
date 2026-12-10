import OMAStatements.S_arxiv_1904_04481
import Mathlib

open Finset OMA.S_arxiv_1904_04481

lemma OMA.P1904.bnd (n : ℕ) :
    ((compositionAsSetEquiv n).symm (univ : Finset (Fin (n - 1)))).boundaries = univ := by
  ext ⟨i, hi⟩
  simp only [compositionAsSetEquiv, Equiv.coe_fn_symm_mk, Set.mem_toFinset, Set.mem_setOf_eq,
    mem_univ, iff_true, exists_prop, true_and]
  by_cases h0 : i = 0
  · left
    exact Fin.ext h0
  · by_cases hl : i = n
    · right; left
      exact Fin.ext hl
    · right; right
      exact ⟨⟨i - 1, by omega⟩, by simp; omega⟩

lemma OMA.P1904.ones (n : ℕ) : ofCuts n univ = Composition.ones n := by
  rw [Composition.eq_ones_iff_length]
  change ((compositionAsSetEquiv n).symm univ).toComposition.length = n
  rw [CompositionAsSet.toComposition_length]
  unfold CompositionAsSet.length
  rw [OMA.P1904.bnd]
  simp

lemma OMA.P1904.inner {R : Type*} [CommRing R] (m : ℕ) (b : Finset (Fin m)) :
    ∑ a ∈ univ.filter (b ⊆ ·), (-1 : R) ^ (a.card - b.card) = if b = univ then 1 else 0 := by
  have h1 : ∑ a ∈ univ.filter (b ⊆ ·), (-1 : R) ^ (a.card - b.card) =
      ∑ c ∈ (univ \ b).powerset, (-1 : R) ^ c.card := by
    apply sum_nbij' (fun a => a \ b) (fun c => c ∪ b)
    · intro a _
      rw [mem_powerset]
      exact sdiff_subset_sdiff (subset_univ a) le_rfl
    · intro c _
      simp
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      exact sdiff_union_of_subset ha
    · intro c hc
      rw [mem_powerset] at hc
      apply union_sdiff_cancel_right
      exact disjoint_of_subset_left hc sdiff_disjoint
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      rw [card_sdiff_of_subset ha]
  rw [h1]
  have h2 : ∑ c ∈ (univ \ b).powerset, (-1 : R) ^ c.card =
      ((∑ c ∈ (univ \ b).powerset, (-1 : ℤ) ^ c.card : ℤ) : R) := by
    push_cast
    rfl
  rw [h2, sum_powerset_neg_one_pow_card]
  by_cases hb : b = univ
  · subst hb
    simp
  · have : univ \ b ≠ ∅ := by
      intro h
      apply hb
      rw [sdiff_eq_empty_iff_subset] at h
      exact univ_subset_iff.mp h
    simp [this, hb]

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_04481.main := by
  intro R _ n h
  unfold ribbon
  rw [sum_comm' (t' := univ) (s' := fun b => univ.filter (b ⊆ ·))]
  · simp_rw [← sum_mul, OMA.P1904.inner, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq' univ univ, if_pos (mem_univ _), OMA.P1904.ones, Composition.ones_blocks]
    simp
  · intro a b
    simp
