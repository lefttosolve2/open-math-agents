import OMAReductions.R_UnionClosed_union_closed_R1_H3_R2

-- Credit: @Oceanswave

/-!
# Union-Closed Sets Conjecture (Non-Box Residual): Empty-Set Normalization, `|A| ≤ 6`, and Star Families

`UnionClosed.union_closed.R1.H3.R2.H2` asks for Frankl's union-closed sets conjecture on families
`A : Finset (Finset (Fin m))` with no 1- or 2-element sets and no lattice-box realization.

This reduction discharges three structural regimes simultaneously:
1. **Empty-set normalization**: replacing `A` by `insert ∅ A` preserves union-closure, the
   exclusion of 1- and 2-element sets, and non-box-representability (which quantifies only over
   `X.Nonempty`), while weakly increasing `A.card` and leaving `(A.filter (i ∈ ·)).card` unchanged.
2. **Small families (`|A| ≤ 6`)**: every union-closed family containing `∅` and a nonempty set
   with `A.card ≤ 6` satisfies Frankl's bound — for `|A| ≤ 4`, any element of a non-top nonempty
   set hits at least `2 ≥ |A| / 2` sets; for `|A| ∈ {5, 6}`, either two non-extreme members share
   an element (which then lies in `≥ 3 ≥ |A| / 2` sets including the top union `U = ⋃ A`), or
   three non-extreme members are pairwise disjoint, generating `2 ^ 3 = 8 > 6` distinct unions in `A`.
3. **Star families**: if some element `i` belongs to every nonempty member of `A`, it belongs to
   at least `|A| - 1 ≥ |A| / 2` members.

* `H1`: Bridge proving Frankl's conjecture for `∅ ∈ A` with `|A| ≤ 6`, for star families, and the
  empty-set insertion monotonicity lemma.
* `H2`: Residual open problem restricted to non-star families with `∅ ∈ A` and `7 ≤ A.card`.
-/

namespace OMA.R_UnionClosed_union_closed_R1_H3_R2_H2_R1

/-- Bridge: Frankl's bound for union-closed families with `∅ ∈ A` and `A.card ≤ 6`, for star
families having a common element in all nonempty sets, and empty-set insertion monotonicity. -/
def H1 : Prop :=
  (∀ (m : ℕ) (A : Finset (Finset (Fin m))),
    UnionClosed.IsUnionClosed A → ∅ ∈ A → (∃ X ∈ A, X ≠ ∅) → A.card ≤ 6 →
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card) ∧
  (∀ (m : ℕ) (A : Finset (Finset (Fin m))),
    ∅ ∈ A → (∃ X ∈ A, X ≠ ∅) → (∃ i : Fin m, ∀ X ∈ A, X ≠ ∅ → i ∈ X) →
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card) ∧
  (∀ (m : ℕ) (A : Finset (Finset (Fin m))) (i : Fin m),
    (1 / 2 : ℚ) * (insert ∅ A).card ≤ ((insert ∅ A).filter (fun X => i ∈ X)).card →
    (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card)

/-- Non-box, non-star union-closed families with `∅ ∈ A`, no 1- or 2-element sets, and
`7 ≤ A.card`. -/
def H2 : Prop :=
  ∀ (m : ℕ) (A : Finset (Finset (Fin m))),
    UnionClosed.IsUnionClosed A → ∅ ∈ A → 7 ≤ A.card →
    (∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2) →
    (∀ i : Fin m, ∃ X ∈ A, X ≠ ∅ ∧ i ∉ X) →
    (¬ ∃ (d : ℕ) (e : Fin m ↪ (Fin d → ℤ)), ∀ X ∈ A, X.Nonempty →
      ∃ lo hi : Fin d → ℤ, ∀ z : Fin d → ℤ,
        (∃ x ∈ X, e x = z) ↔ ∀ j : Fin d, lo j ≤ z j ∧ z j ≤ hi j) →
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card

theorem main : H1 → H2 → OMA.R_UnionClosed_union_closed_R1_H3_R2.H2 := by
  intro h1 h2 m A _ hU hsz hne hnobox
  let A' : Finset (Finset (Fin m)) := insert ∅ A
  have hempty : ∅ ∈ A' := Finset.mem_insert_self ∅ A
  have hU' : UnionClosed.IsUnionClosed A' := by
    intro X hX Y hY
    simp only [A', Finset.mem_insert] at hX hY
    rcases hX with rfl | hXA
    · rw [Finset.empty_union]
      rcases hY with rfl | hYA
      · exact hempty
      · exact Finset.mem_insert_of_mem hYA
    · rcases hY with rfl | hYA
      · rw [Finset.union_empty]
        exact Finset.mem_insert_of_mem hXA
      · exact Finset.mem_insert_of_mem (hU X hXA Y hYA)
  have hsz' : ∀ X ∈ A', X.card ≠ 1 ∧ X.card ≠ 2 := by
    intro X hX
    simp only [A', Finset.mem_insert] at hX
    rcases hX with rfl | hXA
    · simp
    · exact hsz X hXA
  have hne' : ∃ X ∈ A', X ≠ ∅ := by
    obtain ⟨X, hXA, hXne⟩ := hne
    exact ⟨X, Finset.mem_insert_of_mem hXA, hXne⟩
  have hnobox' : ¬ ∃ (d : ℕ) (e : Fin m ↪ (Fin d → ℤ)), ∀ X ∈ A', X.Nonempty →
      ∃ lo hi : Fin d → ℤ, ∀ z : Fin d → ℤ,
        (∃ x ∈ X, e x = z) ↔ ∀ j : Fin d, lo j ≤ z j ∧ z j ≤ hi j := by
    intro ⟨d, e, hbox⟩
    exact hnobox ⟨d, e, fun X hXA hXne => hbox X (Finset.mem_insert_of_mem hXA) hXne⟩
  have hgoal' : ∃ i : Fin m, (1 / 2 : ℚ) * A'.card ≤ (A'.filter (fun X => i ∈ X)).card := by
    by_cases hcard : A'.card ≤ 6
    · exact h1.1 m A' hU' hempty hne' hcard
    · by_cases hstar : ∃ i : Fin m, ∀ X ∈ A', X ≠ ∅ → i ∈ X
      · exact h1.2.1 m A' hempty hne' hstar
      · have hnostar : ∀ i : Fin m, ∃ X ∈ A', X ≠ ∅ ∧ i ∉ X := by
          intro i
          by_contra hnone
          apply hstar
          refine ⟨i, fun X hX hXne => ?_⟩
          by_contra hni
          exact hnone ⟨X, hX, hXne, hni⟩
        exact h2 m A' hU' hempty (by omega) hsz' hnostar hnobox'
  obtain ⟨i, hi⟩ := hgoal'
  exact ⟨i, h1.2.2 m A i hi⟩

end OMA.R_UnionClosed_union_closed_R1_H3_R2_H2_R1
