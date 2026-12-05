import OMAStatements.S_mo_255281
import Mathlib

/-!
# Proof of MathOverflow 255281

Equivalence between edge-supported vectors in `ker (G.incMatrix ℝ)` and symmetric
edge-supported matrices with zero row and column sums (`OMA.S_mo_255281.main`).
-/

namespace OMA.P_mo_255281

open scoped Matrix

private lemma incMatrix_mulVec_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ)
    (hc : ∀ e ∉ G.edgeSet, c e = 0) (i : V) :
    (G.incMatrix ℝ *ᵥ c) i = ∑ j : V, c s(i, j) := by
  classical
  rw [Matrix.mulVec, dotProduct]
  have hL : (∑ e : Sym2 V, G.incMatrix ℝ i e * c e) =
      ∑ e ∈ (Finset.univ.filter fun e : Sym2 V => e ∈ G.incidenceSet i), c e := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [SimpleGraph.incMatrix_apply, Set.indicator_apply]
  have hR : (∑ j : V, c s(i, j)) =
      ∑ j ∈ (Finset.univ.filter fun j : V => G.Adj i j), c s(i, j) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hadj : G.Adj i j
    · simp [hadj]
    · have hnot : s(i, j) ∉ G.edgeSet := by
        simpa [G.mem_edgeSet] using hadj
      simp [hadj, hc _ hnot]
  rw [hL, hR]
  refine (Finset.sum_bij (fun j _ => s(i, j)) ?_ ?_ ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    exact ⟨by simpa [G.mem_edgeSet] using hj.2, Sym2.mem_mk_left i j⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_filter] at hj₁ hj₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨_, hij⟩
    · rfl
    · exfalso
      exact (G.ne_of_adj hj₁.2) hij.symm
  · intro e he
    rw [Finset.mem_filter] at he
    rcases he.2 with ⟨he_edge, hi_mem⟩
    rcases e with ⟨a, b⟩
    have hadj : G.Adj a b := by simpa [G.mem_edgeSet] using he_edge
    rw [Sym2.mem_iff] at hi_mem
    rcases hi_mem with rfl | rfl
    · exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    · exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj.symm⟩, Sym2.eq_swap⟩
  · intro j _
    rfl

private lemma main_proof :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∃ e :
        {a : Sym2 V → ℝ // (∀ v ∉ G.edgeSet, a v = 0) ∧ G.incMatrix ℝ *ᵥ a = 0} ≃
        {b : V → V → ℝ // (∀ i j, b i j = b j i) ∧
          (∀ i j, ¬ G.Adj i j → b i j = 0) ∧
          (∀ i, ∑ j, b i j = 0) ∧ (∀ j, ∑ i, b i j = 0)},
        ∀ a i j, (e a).1 i j = a.1 s(i, j) := by
  intro V _ _ G _
  refine ⟨
    { toFun := fun a => ⟨fun i j => a.1 s(i, j), ?_⟩
      invFun := fun b => ⟨Sym2.lift ⟨b.1, b.2.1⟩, ?_⟩
      left_inv := fun a => ?_
      right_inv := fun b => ?_ },
    fun a i j => rfl⟩
  · refine ⟨fun i j => congrArg a.1 Sym2.eq_swap, ?_, ?_, ?_⟩
    · intro i j hadj
      exact a.2.1 s(i, j) (by simpa [G.mem_edgeSet] using hadj)
    · intro i
      have h0 := congrFun a.2.2 i
      dsimp at h0
      rw [incMatrix_mulVec_eq G a.1 a.2.1 i] at h0
      exact h0
    · intro j
      have h0 := congrFun a.2.2 j
      dsimp at h0
      rw [incMatrix_mulVec_eq G a.1 a.2.1 j] at h0
      simpa only [Sym2.eq_swap] using h0
  · refine ⟨?_, ?_⟩
    · intro e he
      rcases e with ⟨i, j⟩
      exact b.2.2.1 i j (by simpa [G.mem_edgeSet] using he)
    · ext i
      have h0 : ∀ v ∉ G.edgeSet, (Sym2.lift ⟨b.1, b.2.1⟩) v = 0 := by
        intro v hv
        rcases v with ⟨x, y⟩
        exact b.2.2.1 x y (by simpa [G.mem_edgeSet] using hv)
      rw [incMatrix_mulVec_eq G _ h0 i]
      exact b.2.2.2.1 i
  · ext e
    rcases e with ⟨i, j⟩
    rfl
  · ext i j
    rfl

end OMA.P_mo_255281

/-- Affirmative proof of `OMA.S_mo_255281.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_255281.main := OMA.P_mo_255281.main_proof
