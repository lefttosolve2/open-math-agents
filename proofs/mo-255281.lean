import OMAStatements.S_mo_255281
import Mathlib

namespace Mo255281

open scoped Matrix

theorem key (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Sym2 V → ℝ) (ha : ∀ v ∉ G.edgeSet, a v = 0) (i : V) :
    (G.incMatrix ℝ *ᵥ a) i = ∑ j, a s(i, j) := by
  show ∑ e : Sym2 V, G.incMatrix ℝ i e * a e = _
  symm
  apply Finset.sum_of_injOn (fun j => s(i, j))
  · intro j _ j' _ h
    exact Sym2.congr_right.mp h
  · intro j _
    exact Finset.mem_coe.mpr (Finset.mem_univ _)
  · intro e _ he
    have hie : i ∉ e := by
      intro hmem
      apply he
      obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.mp hmem
      exact ⟨j, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    rw [G.incMatrix_of_notMem_incidenceSet (fun h => hie h.2), zero_mul]
  · intro j _
    by_cases hadj : G.Adj i j
    · rw [G.incMatrix_of_mem_incidenceSet (G.mk'_mem_incidenceSet_left_iff.mpr hadj), one_mul]
    · rw [ha s(i, j) (fun h => hadj ((G.mem_edgeSet).mp h)), mul_zero]

theorem main' (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ e :
      {a : Sym2 V → ℝ // (∀ v ∉ G.edgeSet, a v = 0) ∧ G.incMatrix ℝ *ᵥ a = 0} ≃
      {b : V → V → ℝ // (∀ i j, b i j = b j i) ∧
        (∀ i j, ¬ G.Adj i j → b i j = 0) ∧
        (∀ i, ∑ j, b i j = 0) ∧ (∀ j, ∑ i, b i j = 0)},
      ∀ a i j, (e a).1 i j = a.1 s(i, j) := by
  have h1 : ∀ a : Sym2 V → ℝ, ∀ i j, a s(i, j) = a s(j, i) := by
    intro a i j
    rw [Sym2.eq_swap]
  have h2 : ∀ a : Sym2 V → ℝ, (∀ v ∉ G.edgeSet, a v = 0) →
      ∀ i j, ¬ G.Adj i j → a s(i, j) = 0 := by
    intro a ha i j hadj
    exact ha _ (fun h => hadj ((G.mem_edgeSet).mp h))
  have h3 : ∀ a : Sym2 V → ℝ, (∀ v ∉ G.edgeSet, a v = 0) → G.incMatrix ℝ *ᵥ a = 0 →
      ∀ i, ∑ j, a s(i, j) = 0 := by
    intro a ha h0 i
    rw [← key V G a ha i, h0]
    rfl
  have h4 : ∀ a : Sym2 V → ℝ, (∀ v ∉ G.edgeSet, a v = 0) → G.incMatrix ℝ *ᵥ a = 0 →
      ∀ j, ∑ i, a s(i, j) = 0 := by
    intro a ha h0 j
    have h5 := h3 a ha h0 j
    have e : (fun i => a s(i, j)) = fun i => a s(j, i) := by
      funext i
      exact h1 a i j
    rw [e]
    exact h5
  have g1 : ∀ (b : V → V → ℝ) (hs : ∀ i j, b i j = b j i), (∀ i j, ¬ G.Adj i j → b i j = 0) →
      ∀ v ∉ G.edgeSet, Sym2.lift ⟨b, hs⟩ v = 0 := by
    intro b hs hz v
    induction v using Sym2.ind with
    | _ i j =>
      intro hv
      rw [Sym2.lift_mk]
      exact hz i j (fun h => hv ((G.mem_edgeSet).mpr h))
  have g2 : ∀ (b : V → V → ℝ) (hs : ∀ i j, b i j = b j i), (∀ i j, ¬ G.Adj i j → b i j = 0) →
      (∀ i, ∑ j, b i j = 0) → G.incMatrix ℝ *ᵥ (Sym2.lift ⟨b, hs⟩) = 0 := by
    intro b hs hz hrow
    funext i
    rw [key V G _ (g1 b hs hz) i]
    simp only [Sym2.lift_mk]
    exact hrow i
  refine ⟨{ toFun := fun a => ⟨fun i j => a.1 s(i, j), h1 a.1, h2 a.1 a.2.1,
              h3 a.1 a.2.1 a.2.2, h4 a.1 a.2.1 a.2.2⟩
            invFun := fun b => ⟨Sym2.lift ⟨b.1, b.2.1⟩, g1 b.1 b.2.1 b.2.2.1,
              g2 b.1 b.2.1 b.2.2.1 b.2.2.2.1⟩
            left_inv := ?_
            right_inv := ?_ }, fun a i j => rfl⟩
  · intro a
    apply Subtype.ext
    funext v
    induction v using Sym2.ind with
    | _ i j => rfl
  · intro b
    apply Subtype.ext
    funext i j
    rfl

end Mo255281

theorem OMA.solution : type_of% @OMA.S_mo_255281.main := fun V _ _ G _ => Mo255281.main' V G
