import OMAStatements.S_arxiv_2606_12271

/-!
Reduction of `arxiv-2606.12271` (average degree of edge-Δ-critical loopless multigraphs):
1. Unconditionally discharges `n = 0`, `n = 1` (contradicts `2 ≤ maxDegree ends`), and `n = 2`
   (every edge joins `0` and `1`, so `maxDegree ends = m`, contradicting `¬ Colorable _ univ m`).
2. Splits `3 ≤ n` into `maxDegree ends = 2` (`H1`, odd-cycle critical graphs) and
   `3 ≤ maxDegree ends` (`H2`, general critical multigraphs).
-/

namespace OMA.R_arxiv_2606_12271_R3

open OMA.S_arxiv_2606_12271

/-- Edge-2-critical loopless multigraphs on `3 ≤ n` vertices. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (ends : Ends n m), 3 ≤ n →
    (∀ e : Fin m, (ends e).1 ≠ (ends e).2) →
    maxDegree ends = 2 → EdgeCritical ends →
      6 * n ≤ 6 * m

/-- Edge-Δ-critical loopless multigraphs on `3 ≤ n` vertices with `3 ≤ Δ`. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (ends : Ends n m), 3 ≤ n →
    (∀ e : Fin m, (ends e).1 ≠ (ends e).2) →
    3 ≤ maxDegree ends → EdgeCritical ends →
      (2 * maxDegree ends + 2) * n ≤ 6 * m

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2606_12271.main := by
  intro h1 h2 n m ends hloop hΔ hcrit
  classical
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn3
  · simp
  · have hm0 : m = 0 := by
      by_contra hne
      let e0 : Fin m := ⟨0, Nat.pos_of_ne_zero hne⟩
      exact hloop e0 (Subsingleton.elim _ _)
    subst hm0
    have hdeg0 : maxDegree ends = 0 := by
      unfold maxDegree
      simp
    omega
  · have hdeg_eq : maxDegree ends = m := by
      have hall : ∀ e : Fin m, Incident ends e 0 := by
        intro e
        unfold Incident
        have hne := hloop e
        have h1 := (ends e).1.isLt
        have h2 := (ends e).2.isLt
        by_cases h0 : (ends e).1 = 0
        · exact Or.inl h0
        · refine Or.inr (Fin.ext ?_)
          have h1ne : (ends e).1.1 ≠ 0 := fun h => h0 (Fin.ext h)
          have hne_val : (ends e).1.1 ≠ (ends e).2.1 := fun h => hne (Fin.ext h)
          omega
      have hge : m ≤ maxDegree ends := by
        have hmem : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) := Finset.mem_univ 0
        have hle := Finset.le_sup (f := fun v : Fin 2 =>
          ((Finset.univ : Finset (Fin m)).filter fun e => Incident ends e v).card) hmem
        have hfilt : ((Finset.univ : Finset (Fin m)).filter fun e => Incident ends e 0) = Finset.univ := by
          ext e; simp [hall e]
        have hcard : ((Finset.univ : Finset (Fin m)).filter fun e => Incident ends e 0).card = m := by
          rw [hfilt, Finset.card_univ, Fintype.card_fin]
        unfold maxDegree
        exact hcard.symm.le.trans hle
      have hle : maxDegree ends ≤ m := by
        unfold maxDegree
        refine Finset.sup_le fun v _ => ?_
        calc
          ((Finset.univ : Finset (Fin m)).filter fun e => Incident ends e v).card
              ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
          _ = m := by simp
      omega
    have hcol : Colorable ends Finset.univ (maxDegree ends) := by
      rw [hdeg_eq]
      refine ⟨fun e => e.1, fun e f _ hef _ _ h => hef (Subtype.ext h)⟩
    exact (hcrit.2.1 hcol).elim
  · by_cases hΔ2 : maxDegree ends = 2
    · simpa [hΔ2] using h1 n m ends hn3 hloop hΔ2 hcrit
    · exact h2 n m ends hn3 hloop (by omega) hcrit

end OMA.R_arxiv_2606_12271_R3
