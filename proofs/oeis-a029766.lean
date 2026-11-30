import OMAStatements.S_oeis_a029766
import Mathlib

namespace OMAa029766

open OMA.S_oeis_a029766

abbrev EdgeSets : Type :=
  {s : Finset (Sym2 (Fin 3)) // s.card = 2 ∧ ∀ e ∈ s, ¬ e.IsDiag}

lemma edgeSets_card : Fintype.card EdgeSets = 3 := by decide

lemma card_le : Nat.card (UnaryBinary 3) ≤ 9 := by
  classical
  let f : UnaryBinary 3 → EdgeSets × Fin 3 := fun t =>
    (⟨t.1.1.edgeFinset, by
        have := t.2.1.card_edgeFinset
        simp only [Fintype.card_fin] at this
        omega,
      fun e he => t.1.1.not_isDiag_of_mem_edgeSet (by simpa using he)⟩, t.1.2)
  have hf : Function.Injective f := by
    intro a b hab
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at hab
    obtain ⟨h1, h2⟩ := hab
    apply Subtype.ext
    exact Prod.ext (SimpleGraph.edgeFinset_inj.mp h1) h2
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := EdgeSets), edgeSets_card,
    Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin] at this
  exact this

lemma bp1 : binaryPartitions 1 = 1 := by rw [binaryPartitions]; simp

lemma bp2 : binaryPartitions 2 = 2 := by rw [binaryPartitions]; simp [bp1]

end OMAa029766

open OMAa029766 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a029766.main) := by
  intro h
  have h3 := h 3 (by norm_num)
  have hR : (3 : ℕ).factorial * OMA.S_oeis_a029766.a040039 (3 - 1) = 12 := by
    simp [OMA.S_oeis_a029766.a040039, bp2, Nat.factorial]
  have := card_le
  omega
