import OMAStatements.S_mo_204320
import Mathlib

open OMA.S_mo_204320

theorem OMA.mem_cut204320 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (x y : V) :
    s(x, y) ∈ cut G S ↔ s(x, y) ∈ G.edgeFinset ∧ ((x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S)) := by
  unfold cut
  rw [Finset.mem_filter]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨a, ha, b, hb, he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · exact ⟨x, hx, y, hy, rfl⟩
    · exact ⟨y, hy, x, hx, Sym2.eq_swap⟩

theorem OMA.cut_symmDiff204320 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset V) :
    cut G (symmDiff S T) = symmDiff (cut G S) (cut G T) := by
  ext e
  induction e using Sym2.ind with
  | h x y =>
    rw [Finset.mem_symmDiff, OMA.mem_cut204320, OMA.mem_cut204320, OMA.mem_cut204320,
      Finset.mem_symmDiff, Finset.mem_symmDiff]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hx' : x ∈ T <;>
      by_cases hy' : y ∈ T <;> by_cases hE : s(x, y) ∈ G.edgeFinset <;>
      simp only [hx, hy, hx', hy', hE, true_and, and_true, not_true, not_false_iff, true_or, or_true,
        false_and, and_false, false_or, or_false, not_and, and_self, iff_self, true_iff, iff_true,
        not_false_eq_true, imp_false, not_not]

theorem OMA.card_parts204320 {α : Type} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card = (A \ B).card + (B \ A).card ∧
      A.card = (A \ B).card + (A ∩ B).card ∧ B.card = (B \ A).card + (A ∩ B).card ∧
      (A ∩ symmDiff A B).card = (A \ B).card := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [symmDiff_def, Finset.sup_eq_union]
    exact Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  · exact (Finset.card_sdiff_add_card_inter A B).symm
  · rw [Finset.inter_comm]
    exact (Finset.card_sdiff_add_card_inter B A).symm
  · congr 1
    ext x
    simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_sdiff]
    tauto

theorem OMA.solution : type_of% @OMA.S_mo_204320.main := by
  intro V _ _ G _ S
  constructor
  · intro hmax T
    have h := hmax (symmDiff S T)
    rw [OMA.cut_symmDiff204320] at h
    obtain ⟨h1, h2, h3, -⟩ := OMA.card_parts204320 (cut G S) (cut G T)
    omega
  · intro hyp S'
    have h := hyp (symmDiff S S')
    rw [OMA.cut_symmDiff204320] at h
    obtain ⟨h1, h2, h3, h4⟩ := OMA.card_parts204320 (cut G S) (cut G S')
    omega
