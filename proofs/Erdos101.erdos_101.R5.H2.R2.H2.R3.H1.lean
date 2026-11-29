import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H2_R3

/-!
# Iterative complete-4-line minimum-degree core peeling on dense configurations

Let `L0` be the finite set of all four-point lines of `S` (`|L0| ≥ c |S|^2`). Repeatedly deleting
any vertex `p ∈ A` incident to fewer than `T = (c / 2) |S|` lines in `L` and discarding those lines
preserves the four-point property of every surviving line on `A.erase p` and loses strictly fewer
than `T` lines per vertex deletion (`≤ T |S| = (c / 2) |S|^2` in total). Hence the surviving core
`(S', L')` satisfies `(c / 2) |S|^2 ≤ |L'|`, minimum degree at least `(c / 2) |S|` on `S'`, and
`four_line_pair_packing` yields `(6 * c) |S|^2 ≤ 12 |L'| ≤ |S'|^2`.
-/

namespace CurveCorePeeling

open EuclideanGeometry Finset
open scoped Classical BigOperators

lemma filter_split_card {α : Type*} (S : Finset α) (P N : α → Prop)
    [DecidablePred P] [DecidablePred N] (hPN : ∀ x, N x ↔ ¬ P x) :
    (S.filter N).card + (S.filter P).card = S.card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  calc ∑ x ∈ S, ((if N x then 1 else 0) + if P x then 1 else 0)
      = ∑ _x ∈ S, 1 := Finset.sum_congr rfl fun x _ => by
          have := hPN x
          split_ifs <;> tauto
    _ = S.card := by simp

lemma peel_step_ineq {α : Type*} (L0 L : Finset α) (P N : α → Prop)
    [DecidablePred P] [DecidablePred N] (hPN : ∀ x, N x ↔ ¬ P x)
    (T : ℝ) (k n : ℕ) (hk : 0 < k)
    (hdrop : ((L.filter P).card : ℝ) < T)
    (hinv : (L0.card : ℝ) + T * (k : ℝ) ≤ (L.card : ℝ) + T * (n : ℝ)) :
    (L0.card : ℝ) + T * ((k - 1 : ℕ) : ℝ) ≤
      ((L.filter N).card : ℝ) + T * (n : ℝ) := by
  have hsplit : ((L.filter N).card : ℝ) + ((L.filter P).card : ℝ) = (L.card : ℝ) := by
    exact_mod_cast filter_split_card L P N hPN
  have hkcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    have : (k - 1 : ℕ) + 1 = k := by omega
    exact_mod_cast this
  nlinarith

lemma peel_core (S : Finset ℝ²) (L0 : Finset (AffineSubspace ℝ ℝ²)) (T : ℝ) (k : ℕ) :
    ∀ (A : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      A.card = k →
      A ⊆ S →
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (A : Set ℝ²)) →
      (L0.card : ℝ) + T * (A.card : ℝ) ≤ (L.card : ℝ) + T * (S.card : ℝ) →
      ∃ (S' : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)),
        S' ⊆ S ∧
        (∀ l ∈ L', l ∈ linesWithPointsFor 4 (S' : Set ℝ²)) ∧
        (L0.card : ℝ) + T * (S'.card : ℝ) ≤ (L'.card : ℝ) + T * (S.card : ℝ) ∧
        (∀ p ∈ S', T ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A L hk hAS hL hinv
    by_cases hdeg : ∀ p ∈ A, T ≤ ((L.filter (fun l => p ∈ l)).card : ℝ)
    · exact ⟨A, L, hAS, hL, hinv, hdeg⟩
    · push Not at hdeg
      obtain ⟨p, hpA, hlt⟩ := hdeg
      have hcard_er : (A.erase p).card + 1 = A.card := Finset.card_erase_add_one hpA
      have hk' : (A.erase p).card = k - 1 := by omega
      let L' : Finset (AffineSubspace ℝ ℝ²) := L.filter (fun l => p ∉ l)
      have hL' : ∀ l ∈ L', l ∈ linesWithPointsFor 4 ((A.erase p : Finset ℝ²) : Set ℝ²) := by
        intro l hl'
        obtain ⟨hlL, hpnot⟩ := Finset.mem_filter.mp hl'
        refine OMA.R_Erdos101_erdos_101_R5.line_mem_four_of_subset
          (Finset.erase_subset p A) (hL l hlL) ?_
        intro q hq
        obtain ⟨hqA, hql⟩ := Finset.mem_filter.mp hq
        have hqp : q ≠ p := fun heq => hpnot (heq ▸ hql)
        exact Finset.mem_erase.mpr ⟨hqp, hqA⟩
      have hinv' : (L0.card : ℝ) + T * ((A.erase p).card : ℝ) ≤ (L'.card : ℝ) + T * (S.card : ℝ) := by
        rw [hk']
        exact peel_step_ineq L0 L (fun l => p ∈ l) (fun l => p ∉ l)
          (fun _ => Iff.rfl) T k S.card (by omega) hlt (hk ▸ hinv)
      exact ih (k - 1) (by omega) (A.erase p) L' hk'
        ((Finset.erase_subset p A).trans hAS) hL' hinv'

end CurveCorePeeling

open EuclideanGeometry Finset CurveCorePeeling
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R3.H1 := by
  intro c hc _ S _ hDense
  let L0 : Finset (AffineSubspace ℝ ℝ²) := (OMA.R_Erdos101_erdos_101_R5.four_lines_finite S).toFinset
  have hL0 : ∀ l ∈ L0, l ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun l hl =>
    (Set.Finite.mem_toFinset _).mp hl
  have hL0_card : L0.card = (linesWithPointsFor 4 (S : Set ℝ²)).ncard :=
    (Set.ncard_eq_toFinset_card _ (OMA.R_Erdos101_erdos_101_R5.four_lines_finite S)).symm
  have hL0_dense : c * (S.card : ℝ) ^ 2 ≤ (L0.card : ℝ) := by
    rw [hL0_card]
    exact hDense
  let T : ℝ := (c / 2) * (S.card : ℝ)
  obtain ⟨S', L', hS'S, hL', hinv, hdegS'⟩ :=
    peel_core S L0 T S.card S L0 rfl Subset.rfl hL0 le_rfl
  have hT_nonneg : 0 ≤ T := by dsimp [T]; positivity
  have hL'_dense : (c / 2) * (S.card : ℝ) ^ 2 ≤ (L'.card : ℝ) := by
    have hTS' : 0 ≤ T * (S'.card : ℝ) := mul_nonneg hT_nonneg (Nat.cast_nonneg _)
    have hTS : T * (S.card : ℝ) = (c / 2) * (S.card : ℝ) ^ 2 := by dsimp [T]; ring
    nlinarith
  have hS'_dense : (6 * c) * (S.card : ℝ) ^ 2 ≤ (S'.card : ℝ) ^ 2 := by
    have hpack : 12 * L'.card ≤ S'.card * (S'.card - 1) :=
      OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R3.four_line_pair_packing hL'
    have hsq : S'.card * (S'.card - 1) ≤ S'.card ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_left S'.card (Nat.sub_le S'.card 1)
    have hcast : ((12 * L'.card : ℕ) : ℝ) ≤ ((S'.card ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hpack.trans hsq
    push_cast at hcast
    linarith
  exact ⟨S', L', hS'S, hL', hL'_dense, hS'_dense, hdegS'⟩
