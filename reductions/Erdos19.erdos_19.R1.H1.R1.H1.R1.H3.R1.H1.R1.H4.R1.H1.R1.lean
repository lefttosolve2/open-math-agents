import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1

-- Reduction Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H1.R1 of Erdos Problem 19

/-!
# Reduction of `Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H1` (`n = 13`, `χ'(L₃) = 4`, `12 ≤ |⋃ L₃|`)

Unconditionally closes inside `main` (zero `sorry`, standard axioms only):
1. **Exact Pair-Weight Budget & Color-Class Weight Lower Bounds** (`weight_budget_le_23`,
   `sum_card_L3_le_34`, `color_class_weight_bounds`): proves
   `∑ b ∈ L₃, (b.card.choose 2 - 1) ≤ 23` and `∑ b ∈ L₃, b.card ≤ 34` from `55 ≤ L.card`
   and `C(13, 2) = 78`, together with sharp color-class weight lower bounds from span size
   (`3 * W(c) ≥ 2 * |V c|`, and `3 * W(c) ≥ 2 * |V c| + 7` whenever `|V c| % 3 ≠ 0`).
2. **Complete Analytic Closure of `|⋃ L₃| = 13` (`color_of_four_coloring_w13`)**:
   maximizes `4000 * totCov N + (2000 - sumSqResDeg N)` over valid 4-matchings `N : Fin 4 → ...`
   avoiding the four color spans `V c = colSpan c3 c`:
   - Proves `∀ v : Fin 13, resDeg N v ≤ 9` via 1-edge pivot swaps, the exact per-color weight
     lower bounds (`W(c) ≥ 6, 8, 9`), and 3-colorability elimination on the tight `6 + 6 + 9 + 2 = 23`
     boundary case.
   - Proves `{v | resDeg N v = 9}` induces a forest in the residual 2-block graph via a 4-vertex
     complementary-free-color analysis and length-3 augmenting paths forcing `|V c| ≥ 9` on all
     four colors (`36 ≤ ∑ |V c| ≤ 34`, contradiction).
   - Completes a 13-coloring via `E19H4Core.color_of_match_absorb_fournier`, closing 100% of
     the `|⋃ L₃| = 13` branch unconditionally.

Splits the remaining `|⋃ L₃| = 12` (`χ'(L₃) = 4`, `NoMAF`, weight `≤ 23`) core into two clean
subgoals according to the number of non-full color classes for the unique cone vertex:
- `H1`: at least three colors `c₁, c₂, c₃ : Fin 4` have `2 ≤ (W \ colSpan c3 c_i).card`;
- `H2`: at least two colors `c₀, c₁ : Fin 4` have `(W \ colSpan c3 c_i).card ≤ 1`.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1

open Finset
open scoped Classical

/-- H1: Remaining `|⋃ L₃| = 12`, `χ'(L₃) = 4`, `NoMAF` core with at least three non-full color
classes (`2 ≤ (W \ V c).card`). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 13)),
          e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v : Fin 13,
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B : Finset (Fin 13),
          B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
    55 ≤ L.card →
    6 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 11 →
    (∀ b ∈ L, b.card ≤ 5) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card.choose 2 - 1)) ≤ 23 →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 3,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      ∃ c₁ c₂ c₃ : Fin 4, c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧
        ∀ c : Fin 4, (c = c₁ ∨ c = c₂ ∨ c = c₃) →
          2 ≤ (((L.filter fun b => 3 ≤ b.card).biUnion id) \
            (((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).biUnion Subtype.val)).card) →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Remaining `|⋃ L₃| = 12`, `χ'(L₃) = 4`, `NoMAF` core with at least two near-full color
classes (`(W \ V c).card ≤ 1`). -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 13)),
          e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v : Fin 13,
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B : Finset (Fin 13),
          B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
    55 ≤ L.card →
    6 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 11 →
    (∀ b ∈ L, b.card ≤ 5) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card.choose 2 - 1)) ≤ 23 →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 3,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      ∃ c₀ c₁ : Fin 4, c₀ ≠ c₁ ∧
        ∀ c : Fin 4, (c = c₀ ∨ c = c₁) →
          (((L.filter fun b => 3 ≤ b.card).biUnion id) \
            (((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).biUnion Subtype.val)).card ≤ 1) →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

section Helpers

/- ## Part 1: Pair-Weight Budget & Color-Class Weight Lower Bounds -/

private def colSpan4 {L3 : Finset (Finset (Fin 13))} (c3 : ↑L3 → Fin 4) (c : Fin 4) : Finset (Fin 13) :=
  Finset.univ.filter fun x : Fin 13 => ∃ A : ↑L3, c3 A = c ∧ x ∈ A.1

private def colBlocks4 {L3 : Finset (Finset (Fin 13))} (c3 : ↑L3 → Fin 4) (c : Fin 4) :
    Finset (Finset (Fin 13)) :=
  (L3.attach.filter fun A => c3 A = c).image Subtype.val

private def colWeight4 {L3 : Finset (Finset (Fin 13))} (c3 : ↑L3 → Fin 4) (c : Fin 4) : ℕ :=
  ∑ b ∈ colBlocks4 c3 c, (b.card.choose 2 - 1)

private lemma weight_budget_le_23 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) :
    (∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card.choose 2 - 1)) ≤ 23 := by
  let P := (Finset.univ : Finset (Fin 13)).powersetCard 2
  have hP_card : P.card = 78 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hP_eq : P = L.biUnion (fun b => b.powersetCard 2) := by
    ext p
    simp only [P, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hp2
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hp2
      obtain ⟨e, heL, hie, hje⟩ := hcov i j hij
      refine ⟨e, heL, ?_, Finset.card_pair hij⟩
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · rintro ⟨_, _, _, hp2⟩; exact hp2
  have hP_disj : Set.PairwiseDisjoint (L : Set (Finset (Fin 13))) (fun b => b.powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hpa hpb
    obtain ⟨hpa_sub, hp2⟩ := Finset.mem_powersetCard.mp hpa
    obtain ⟨hpb_sub, _⟩ := Finset.mem_powersetCard.mp hpb
    have hsub : p ⊆ a ∩ b := Finset.subset_inter hpa_sub hpb_sub
    have hle := Finset.card_le_card hsub
    have h1 := hlin a ha b hb hab
    omega

  have hsum_all : ∑ b ∈ L, b.card.choose 2 = 78 := by
    rw [← hP_card, hP_eq, Finset.card_biUnion hP_disj]
    exact Finset.sum_congr rfl fun b _ => (Finset.card_powersetCard 2 b).symm
  have hge1 : ∀ b ∈ L, 1 ≤ b.card.choose 2 := fun b hb => by
    have h2 := hsize b hb
    have : 2 * b.card.choose 2 = b.card * (b.card - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel']
      exact Nat.even_mul_pred_self b.card |>.two_dvd
    have : 2 ≤ b.card * (b.card - 1) := by
      calc 2 = 2 * 1 := by norm_num
        _ ≤ b.card * (b.card - 1) := Nat.mul_le_mul h2 (by omega)
    omega

  have hsum_sub : ∑ b ∈ L, (b.card.choose 2 - 1) + L.card = 78 := by
    rw [← hsum_all]
    have h1 : ∀ b ∈ L, (b.card.choose 2 - 1) + 1 = b.card.choose 2 := fun b hb => by
      have := hge1 b hb; omega
    calc ∑ b ∈ L, (b.card.choose 2 - 1) + L.card
        = ∑ b ∈ L, ((b.card.choose 2 - 1) + 1) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ b ∈ L, b.card.choose 2 := Finset.sum_congr rfl h1
  have hfilt_eq : ∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card.choose 2 - 1) =
      ∑ b ∈ L, (b.card.choose 2 - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not L (fun b => 3 ≤ b.card)]
    have hzero : ∑ b ∈ L.filter (fun b => ¬ 3 ≤ b.card), (b.card.choose 2 - 1) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      obtain ⟨hbL, hlt⟩ := Finset.mem_filter.mp hb
      have h2 := hsize b hbL
      have hbe2 : b.card = 2 := by omega
      rw [hbe2]; decide
    omega

  omega

private lemma sum_card_L3_le_34 (L : Finset (Finset (Fin 13)))
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hw23 : (∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card.choose 2 - 1)) ≤ 23) :
    (∑ b ∈ L.filter (fun b => 3 ≤ b.card), b.card) ≤ 34 := by
  have hpt : ∀ b ∈ L.filter (fun b => 3 ≤ b.card), 2 * b.card ≤ 3 * (b.card.choose 2 - 1) := by
    intro b hb
    obtain ⟨hbL, h3⟩ := Finset.mem_filter.mp hb
    have h5 := hle5 b hbL
    have hcase : b.card = 3 ∨ b.card = 4 ∨ b.card = 5 := by omega
    rcases hcase with h | h | h <;> rw [h] <;> decide
  have hsum : 2 * (∑ b ∈ L.filter (fun b => 3 ≤ b.card), b.card) ≤
      3 * (∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card.choose 2 - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hpt
  omega

private lemma colSpan4_card_eq_sum {L : Finset (Finset (Fin 13))}
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 4) :
    (colSpan4 c3 c).card = ∑ b ∈ colBlocks4 c3 c, b.card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  have hEq : colSpan4 c3 c = (colBlocks4 c3 c).biUnion id := by
    ext x
    simp only [colSpan4, colBlocks4, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, id]
    constructor
    · rintro ⟨A, hAc, hxA⟩
      exact ⟨A.1, ⟨A, hAc, rfl⟩, hxA⟩
    · rintro ⟨b, ⟨A, hAc, rfl⟩, hxb⟩
      exact ⟨A, hAc, hxb⟩
  have hdisj : Set.PairwiseDisjoint (colBlocks4 c3 c : Set (Finset (Fin 13))) id := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, colBlocks4, Finset.mem_image, Finset.mem_filter,
      Finset.mem_attach, true_and] at ha hb
    obtain ⟨A, hAc, rfl⟩ := ha
    obtain ⟨B, hBc, rfl⟩ := hb
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have hAB : A ≠ B := fun h => hab (congrArg Subtype.val h)
    exact hc3 A B hAB ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩ (hAc.trans hBc.symm)
  rw [hEq, Finset.card_biUnion hdisj]
  rfl

private lemma sum_colSpan4_eq {L : Finset (Finset (Fin 13))}
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∑ c : Fin 4, (colSpan4 c3 c).card = ∑ b ∈ L.filter (fun b => 3 ≤ b.card), b.card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  have hpart : L3 = Finset.univ.biUnion (fun c : Fin 4 => colBlocks4 c3 c) := by
    ext b
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, colBlocks4, Finset.mem_image,
      Finset.mem_filter, Finset.mem_attach]
    constructor
    · intro hb; exact ⟨c3 ⟨b, hb⟩, ⟨b, hb⟩, rfl, rfl⟩
    · rintro ⟨_, A, _, rfl⟩; exact A.2
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)) (fun c => colBlocks4 c3 c) := by
    intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro b h1 h2
    simp only [colBlocks4, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at h1 h2
    obtain ⟨A, hA, rfl⟩ := h1
    obtain ⟨B, hB, hAB⟩ := h2
    have hEq : A = B := Subtype.ext hAB.symm
    exact hne (hA.symm.trans ((congrArg c3 hEq).trans hB))
  calc ∑ c : Fin 4, (colSpan4 c3 c).card
      = ∑ c : Fin 4, ∑ b ∈ colBlocks4 c3 c, b.card :=
          Finset.sum_congr rfl fun c _ => colSpan4_card_eq_sum c3 hc3 c
    _ = ∑ b ∈ Finset.univ.biUnion (fun c : Fin 4 => colBlocks4 c3 c), b.card :=
          (Finset.sum_biUnion hdisj).symm
    _ = ∑ b ∈ L3, b.card := by rw [← hpart]

private lemma sum_colWeight4_eq {L : Finset (Finset (Fin 13))}
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4) :
    ∑ c : Fin 4, colWeight4 c3 c = ∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card.choose 2 - 1) := by
  let L3 := L.filter fun b => 3 ≤ b.card
  have hpart : L3 = Finset.univ.biUnion (fun c : Fin 4 => colBlocks4 c3 c) := by
    ext b
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, colBlocks4, Finset.mem_image,
      Finset.mem_filter, Finset.mem_attach]
    constructor
    · intro hb; exact ⟨c3 ⟨b, hb⟩, ⟨b, hb⟩, rfl, rfl⟩
    · rintro ⟨_, A, _, rfl⟩; exact A.2
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)) (fun c => colBlocks4 c3 c) := by
    intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro b h1 h2
    simp only [colBlocks4, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at h1 h2
    obtain ⟨A, hA, rfl⟩ := h1
    obtain ⟨B, hB, hAB⟩ := h2
    have hEq : A = B := Subtype.ext hAB.symm
    exact hne (hA.symm.trans ((congrArg c3 hEq).trans hB))
  calc ∑ c : Fin 4, colWeight4 c3 c
      = ∑ b ∈ Finset.univ.biUnion (fun c : Fin 4 => colBlocks4 c3 c), (b.card.choose 2 - 1) :=
          (Finset.sum_biUnion hdisj).symm
    _ = ∑ b ∈ L3, (b.card.choose 2 - 1) := by rw [← hpart]

private lemma color_class_weight_bounds {L : Finset (Finset (Fin 13))}
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 4) :
    2 * (colSpan4 c3 c).card ≤ 3 * colWeight4 c3 c ∧
    ((colSpan4 c3 c).card % 3 ≠ 0 → 2 * (colSpan4 c3 c).card + 7 ≤ 3 * colWeight4 c3 c) := by
  let S := colBlocks4 c3 c
  have hmem : ∀ b ∈ S, b.card = 3 ∨ b.card = 4 ∨ b.card = 5 := by
    intro b hb
    simp only [S, colBlocks4, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at hb
    obtain ⟨A, _, rfl⟩ := hb
    have h3 := (Finset.mem_filter.mp A.2).2
    have h5 := hle5 A.1 (Finset.mem_filter.mp A.2).1
    omega

  have hcard : (colSpan4 c3 c).card = ∑ b ∈ S, b.card := colSpan4_card_eq_sum c3 hc3 c
  have hwt : colWeight4 c3 c = ∑ b ∈ S, (b.card.choose 2 - 1) := rfl
  constructor
  · rw [hcard, hwt, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    rcases hmem b hb with h | h | h <;> rw [h] <;> decide
  · intro hmod
    have hex45 : ∃ b ∈ S, b.card = 4 ∨ b.card = 5 := by
      by_contra hno
      push Not at hno
      have hall3 : ∀ b ∈ S, b.card = 3 := fun b hb => by
        rcases hmem b hb with h | h | h
        · exact h
        · exact ((hno b hb).1 h).elim
        · exact ((hno b hb).2 h).elim
      have hdiv : (colSpan4 c3 c).card = 3 * S.card := by
        rw [hcard, Finset.sum_congr rfl hall3, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hdiv] at hmod
      exact hmod (Nat.mul_mod_right 3 S.card)
    obtain ⟨b₀, hb₀S, hb₀45⟩ := hex45
    rw [hcard, hwt, Finset.mul_sum, Finset.mul_sum,
      ← Finset.add_sum_erase S (fun b => 2 * b.card) hb₀S,
      ← Finset.add_sum_erase S (fun b => 3 * (b.card.choose 2 - 1)) hb₀S]
    have hrest : ∑ b ∈ S.erase b₀, 2 * b.card ≤ ∑ b ∈ S.erase b₀, 3 * (b.card.choose 2 - 1) := by
      refine Finset.sum_le_sum fun b hb => ?_
      rcases hmem b (Finset.mem_of_mem_erase hb) with h | h | h <;> rw [h] <;> decide
    have h0 : 2 * b₀.card + 7 ≤ 3 * (b₀.card.choose 2 - 1) := by
      rcases hb₀45 with h | h <;> rw [h] <;> decide
    omega


private lemma colWeight4_ge_of_card {L : Finset (Finset (Fin 13))}
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 4) :
    (8 ≤ (colSpan4 c3 c).card → 6 ≤ colWeight4 c3 c) ∧
    (10 ≤ (colSpan4 c3 c).card → 8 ≤ colWeight4 c3 c) ∧
    (((colSpan4 c3 c).card = 10 ∨ (colSpan4 c3 c).card = 11) → 9 ≤ colWeight4 c3 c) := by
  have ⟨h1, h2⟩ := color_class_weight_bounds hle5 c3 hc3 c
  refine ⟨fun h => by omega, fun h => by omega, fun h => ?_⟩
  rcases h with heq | heq <;> { have := h2 (by omega); omega }

/- ## Part 2: Analytic Optimal 4-Matching Closure of `|⋃ L₃| = 13` -/

private lemma deg_L2_eq_ten_iff (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 13} (hvW : v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hdeg10 : 10 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card) :
    ∃ b₀ ∈ L.filter (fun b => 3 ≤ b.card), v ∈ b₀ ∧ b₀.card = 3 ∧
      (∀ b ∈ L.filter (fun b => 3 ≤ b.card), v ∈ b → b = b₀) ∧
      (∀ w : Fin 13, w ∉ b₀ → ({v, w} : Finset (Fin 13)) ∈ L.filter (fun e => e.card = 2)) := by
  obtain ⟨b₀, hb₀L3, hvb₀⟩ := Finset.mem_biUnion.mp hvW
  have hsum := E19H4Analytic.deg_L2_add_sum_L3 L hsize hlin hcov v
  rw [← E19H4Analytic.deg_L2_eq] at hsum
  have hb₀3 : 3 ≤ b₀.card := (Finset.mem_filter.mp hb₀L3).2
  have hsingle : b₀.card - 1 ≤ ∑ A ∈ (L.filter fun b => 3 ≤ b.card).filter (fun b => v ∈ b), (A.card - 1) :=
    Finset.single_le_sum (f := fun A : Finset (Fin 13) => A.card - 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hb₀L3, hvb₀⟩)
  have hb₀_eq3 : b₀.card = 3 := by omega
  have huniq : ∀ b ∈ L.filter (fun b => 3 ≤ b.card), v ∈ b → b = b₀ := by
    intro b hbL3 hvb
    by_contra hne
    have h8 := E19H4Analytic.deg_L2_le_of_two_L3 L hsize hlin hcov hbL3 hb₀L3 hne hvb hvb₀
    omega

  refine ⟨b₀, hb₀L3, hvb₀, hb₀_eq3, huniq, ?_⟩
  intro w hwb₀
  have hvw : v ≠ w := fun h => hwb₀ (h ▸ hvb₀)
  obtain ⟨e, heL, hve, hwe⟩ := hcov v w hvw
  have he2 : e.card = 2 := by
    have hge := hsize e heL
    by_contra hne2
    have heL3 : e ∈ L.filter (fun b => 3 ≤ b.card) := Finset.mem_filter.mpr ⟨heL, by omega⟩
    have := huniq e heL3 hve
    exact hwb₀ (this ▸ hwe)
  have he_eq : e = {v, w} := by
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [he2, Finset.card_pair hvw])).symm
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  exact Finset.mem_filter.mpr ⟨he_eq ▸ heL, he_eq ▸ he2⟩

private lemma deg_L2_eq_nine_unique (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 13} (hvW : v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hdeg9 : 9 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card) :
    ∃ b₀ ∈ L.filter (fun b => 3 ≤ b.card), v ∈ b₀ ∧
      ∀ b ∈ L.filter (fun b => 3 ≤ b.card), v ∈ b → b = b₀ := by
  obtain ⟨b₀, hb₀L3, hvb₀⟩ := Finset.mem_biUnion.mp hvW
  refine ⟨b₀, hb₀L3, hvb₀, fun b hbL3 hvb => ?_⟩
  by_contra hne
  have h8 := E19H4Analytic.deg_L2_le_of_two_L3 L hsize hlin hcov hbL3 hb₀L3 hne hvb hvb₀
  omega

set_option maxHeartbeats 1600000 in
/-- Complete analytic closure of `|⋃ L₃| = 13` for `χ'(L₃) = 4` (`55 ≤ L.card`, `max|b| ≤ 5`,
`¬ 3-colorable`). -/
private theorem color_of_four_coloring_w13 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hw23 : (∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card.choose 2 - 1)) ≤ 23)
    (hW13 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 13)
    (hnot3 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 3,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let W := L3.biUnion id
  have hWuniv : W = Finset.univ := Finset.eq_univ_of_card W (by rw [Fintype.card_fin]; exact hW13)
  have hmemW : ∀ v : Fin 13, v ∈ W := fun v => by rw [hWuniv]; exact Finset.mem_univ v
  let V : Fin 4 → Finset (Fin 13) := colSpan4 c3
  let Valid (N : Fin 4 → Finset (Finset (Fin 13))) : Prop :=
    (∀ c, ∀ e ∈ N c, e ∈ L ∧ e.card = 2 ∧ Disjoint e (V c)) ∧
    (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂))
  let resDeg (N : Fin 4 → Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
    ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card
  let totCov (N : Fin 4 → Finset (Finset (Fin 13))) : ℕ := ∑ c : Fin 4, (N c).card
  let sumSq (N : Fin 4 → Finset (Finset (Fin 13))) : ℕ := ∑ v : Fin 13, resDeg N v * resDeg N v
  let score (N : Fin 4 → Finset (Finset (Fin 13))) : ℕ := 4000 * totCov N + (2000 - sumSq N)
  have hres_le10 : ∀ N v, resDeg N v ≤ 10 := fun N v =>
    (E19H4Analytic.card_sdiff_le_self _ _).trans (E19H4Analytic.deg_L2_le_of_mem_L3 L hsize hlin hcov (hmemW v))
  have hsumSq_lt : ∀ N, sumSq N ≤ 1300 := fun N => by
    calc sumSq N = ∑ v : Fin 13, resDeg N v * resDeg N v := rfl
      _ ≤ ∑ _v : Fin 13, 100 := Finset.sum_le_sum fun v _ => Nat.mul_le_mul (hres_le10 N v) (hres_le10 N v)
      _ = 1300 := by simp
  have hvalid0 : Valid (fun _ => ∅) := ⟨by intro _ _ h; simp at h, by intro _ _ h; simp at h, by intro _ _ _; simp⟩
  have hbd : ∀ N, Valid N → score N ≤ 4000 * (4 * L.card) + 2000 := by
    intro N hN
    have ht : totCov N ≤ 4 * L.card := by
      calc totCov N = ∑ c : Fin 4, (N c).card := rfl
        _ ≤ ∑ _c : Fin 4, L.card := Finset.sum_le_sum fun c _ => Finset.card_le_card (fun e he => (hN.1 c e he).1)
        _ = 4 * L.card := by simp
    dsimp only [score]; omega
  obtain ⟨N, hN, hNmax⟩ := E19H4Analytic.exists_max_nat Valid score (4000 * (4 * L.card) + 2000)
    ⟨fun _ => ∅, hvalid0⟩ hbd
  have hNsub : ∀ c, ∀ e ∈ N c, e ∈ L ∧ e.card = 2 := fun c e he => ⟨(hN.1 c e he).1, (hN.1 c e he).2.1⟩
  have hNmatch := hN.2.1
  have hNdisj := hN.2.2
  have hNL3 : ∀ (A : ↑L3) (e : Finset (Fin 13)), e ∈ N (c3 A) → Disjoint A.1 e := by
    intro A e he
    have hdisj := (hN.1 (c3 A) e he).2.2
    rw [Finset.disjoint_left]; intro z hzA hze
    exact Finset.disjoint_left.mp hdisj hze (Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, rfl, hzA⟩)
  -- Helper: N maximizes totCov strictly
  have htot_le : ∀ N', Valid N' → totCov N' ≤ totCov N := by
    intro N' hV'
    have h1 := hNmax N' hV'
    have h2 := hsumSq_lt N
    have h3 := hsumSq_lt N'
    dsimp only [score] at h1; omega
  -- Helper: among equal-totCov matchings, N minimizes sumSq
  have hsq_le : ∀ N', Valid N' → totCov N' = totCov N → sumSq N ≤ sumSq N' := by
    intro N' hV' htot
    have h1 := hNmax N' hV'
    have h2 := hsumSq_lt N
    have h3 := hsumSq_lt N'
    dsimp only [score] at h1; omega
  -- Move 1: Cannot add any unused 2-block {x, y} to a color c where both x, y are free
  have hno_add : ∀ (c : Fin 4) (e : Finset (Fin 13)),
      e ∈ L → e.card = 2 → Disjoint e (V c) → e ∉ Finset.univ.biUnion N →
      (∀ a ∈ N c, Disjoint e a) → False := by
    intro c e heL he2 heV heU heM
    let N' : Fin 4 → Finset (Finset (Fin 13)) := fun c' => if c' = c then insert e (N c) else N c'
    have he_notNc : e ∉ N c := fun h => heU (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, h⟩)
    have hV' : Valid N' := by
      refine ⟨?_, ?_, ?_⟩
      · intro c' a ha; dsimp only [N'] at ha
        split_ifs at ha with hcc
        · subst hcc; rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact ⟨heL, he2, heV⟩
          · exact hN.1 c' a ha'
        · exact hN.1 c' a ha
      · intro c' e₁ h₁ e₂ h₂ hne; dsimp only [N'] at h₁ h₂
        split_ifs at h₁ h₂ with hcc
        · subst hcc
          rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂'
          · exact (hne rfl).elim
          · exact heM e₂ h₂'
          · exact (heM e₁ h₁').symm
          · exact hNmatch c' e₁ h₁' e₂ h₂' hne
        · exact hNmatch c' e₁ h₁ e₂ h₂ hne
      · intro c₁ c₂ hne; dsimp only [N']
        by_cases h1 : c₁ = c <;> by_cases h2 : c₂ = c
        · exact (hne (h1.trans h2.symm)).elim
        · subst h1; simp only [↓reduceIte, if_neg h2]; rw [Finset.disjoint_insert_left]
          exact ⟨fun h => heU (Finset.mem_biUnion.mpr ⟨c₂, Finset.mem_univ _, h⟩), hNdisj c₁ c₂ hne⟩
        · subst h2; simp only [if_neg h1, ↓reduceIte]; rw [Finset.disjoint_insert_right]
          exact ⟨fun h => heU (Finset.mem_biUnion.mpr ⟨c₁, Finset.mem_univ _, h⟩), hNdisj c₁ c₂ hne⟩
        · simp only [if_neg h1, if_neg h2]; exact hNdisj c₁ c₂ hne
    have htot' : totCov N' = totCov N + 1 := by
      dsimp only [totCov]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
        ← Finset.add_sum_erase Finset.univ (fun x => (N x).card) (Finset.mem_univ c)]
      have hrest : ∑ x ∈ Finset.univ.erase c, (N' x).card = ∑ x ∈ Finset.univ.erase c, (N x).card :=
        Finset.sum_congr rfl fun x hx => by simp [N', (Finset.mem_erase.mp hx).1]
      rw [hrest]; simp only [N', if_pos rfl, Finset.card_insert_of_notMem he_notNc]; omega
    have := htot_le N' hV'; omega
  -- Move 2: 1-edge pivot swap in color c: replacing {w, p} ∈ N c with {w, v} (v free in c) forces resDeg v ≤ resDeg p + 1
  have hpivot_ge : ∀ (c : Fin 4) (w p v : Fin 13),
      ({w, p} : Finset (Fin 13)) ∈ N c →
      ({w, v} : Finset (Fin 13)) ∈ L → w ≠ v →
      v ∉ V c → (∀ a ∈ N c, v ∉ a) →
      ({w, v} : Finset (Fin 13)) ∉ Finset.univ.biUnion N →
      resDeg N v ≤ resDeg N p + 1 := by
    intro c w p v hwp hlv hwv hvV hv_unm hwv_notU
    have hw_notV : w ∉ V c := Finset.disjoint_left.mp (hN.1 c _ hwp).2.2 (Finset.mem_insert_self _ _)
    have hp_notV : p ∉ V c := Finset.disjoint_left.mp (hN.1 c _ hwp).2.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hvp : v ≠ p := fun h => hv_unm {w, p} hwp (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hwp_ne : w ≠ p := by
      have h2 := (hN.1 c _ hwp).2.1
      intro h; subst h; simp at h2
    let N' : Fin 4 → Finset (Finset (Fin 13)) :=
      fun c' => if c' = c then insert {w, v} ((N c).erase {w, p}) else N c'
    have hdisj_wv_V : Disjoint ({w, v} : Finset (Fin 13)) (V c) := by
      rw [Finset.disjoint_left]; intro z hz hzV
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact hw_notV hzV; exact hvV hzV
    have hdisj_wv_er : ∀ a ∈ (N c).erase {w, p}, Disjoint ({w, v} : Finset (Fin 13)) a := by
      intro a ha
      obtain ⟨hane, haNc⟩ := Finset.mem_erase.mp ha
      rw [Finset.disjoint_left]; intro z hz hza
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.disjoint_left.mp (hNmatch c _ hwp a haNc hane.symm) (Finset.mem_insert_self _ _) hza
      · exact hv_unm a haNc hza
    have hV' : Valid N' := by
      refine ⟨?_, ?_, ?_⟩
      · intro c' a ha; dsimp only [N'] at ha
        split_ifs at ha with hcc
        · subst hcc; rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact ⟨hlv, Finset.card_pair hwv, hdisj_wv_V⟩
          · exact hN.1 c' a (Finset.mem_of_mem_erase ha')
        · exact hN.1 c' a ha
      · intro c' e₁ h₁ e₂ h₂ hne; dsimp only [N'] at h₁ h₂
        split_ifs at h₁ h₂ with hcc
        · subst hcc
          rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂'
          · exact (hne rfl).elim
          · exact hdisj_wv_er e₂ h₂'
          · exact (hdisj_wv_er e₁ h₁').symm
          · exact hNmatch c' e₁ (Finset.mem_of_mem_erase h₁') e₂ (Finset.mem_of_mem_erase h₂') hne
        · exact hNmatch c' e₁ h₁ e₂ h₂ hne
      · intro c₁ c₂ hne; dsimp only [N']
        by_cases h1 : c₁ = c <;> by_cases h2 : c₂ = c
        · exact (hne (h1.trans h2.symm)).elim
        · subst h1; simp only [↓reduceIte, if_neg h2]; rw [Finset.disjoint_insert_left]
          exact ⟨fun h => hwv_notU (Finset.mem_biUnion.mpr ⟨c₂, Finset.mem_univ _, h⟩),
            Disjoint.mono_left (Finset.erase_subset _ _) (hNdisj c₁ c₂ hne)⟩
        · subst h2; simp only [if_neg h1, ↓reduceIte]; rw [Finset.disjoint_insert_right]
          exact ⟨fun h => hwv_notU (Finset.mem_biUnion.mpr ⟨c₁, Finset.mem_univ _, h⟩),
            Disjoint.mono_right (Finset.erase_subset _ _) (hNdisj c₁ c₂ hne)⟩
        · simp only [if_neg h1, if_neg h2]; exact hNdisj c₁ c₂ hne
    have hwv_notEr : ({w, v} : Finset (Fin 13)) ∉ (N c).erase {w, p} :=
      fun h => hwv_notU (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_of_mem_erase h⟩)
    have htot' : totCov N' = totCov N := by
      dsimp only [totCov]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
        ← Finset.add_sum_erase Finset.univ (fun x => (N x).card) (Finset.mem_univ c)]
      have hrest : ∑ x ∈ Finset.univ.erase c, (N' x).card = ∑ x ∈ Finset.univ.erase c, (N x).card :=
        Finset.sum_congr rfl fun x hx => by simp [N', (Finset.mem_erase.mp hx).1]
      rw [hrest]; simp only [N', if_pos rfl, Finset.card_insert_of_notMem hwv_notEr,
        Finset.card_erase_add_one hwp]
    -- Compute resDeg N' x for every vertex x
    have hN'sub : ∀ c', ∀ e ∈ N' c', e ∈ L ∧ e.card = 2 := fun c' e he => ⟨(hV'.1 c' e he).1, (hV'.1 c' e he).2.1⟩
    have hcov_diff : ∀ x : Fin 13,
        (Finset.univ.filter fun c' : Fin 4 => ∃ e ∈ N' c', x ∈ e).card =
          if x = v then (Finset.univ.filter fun c' : Fin 4 => ∃ e ∈ N c', x ∈ e).card + 1
          else if x = p then (Finset.univ.filter fun c' : Fin 4 => ∃ e ∈ N c', x ∈ e).card - 1
          else (Finset.univ.filter fun c' : Fin 4 => ∃ e ∈ N c', x ∈ e).card := by
      intro x
      have hiff_other : ∀ c' : Fin 4, c' ≠ c → ((∃ e ∈ N' c', x ∈ e) ↔ (∃ e ∈ N c', x ∈ e)) :=
        fun c' hne => by simp [N', hne]
      by_cases hxv : x = v
      · subst hxv
        have hEq : (Finset.univ.filter fun c' : Fin 4 => ∃ e ∈ N' c', x ∈ e) =
            insert c (Finset.univ.filter fun c' : Fin 4 => ∃ e ∈ N c', x ∈ e) := by
          ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hcc : c' = c
          · subst hcc; simp only [true_or, iff_true, N', if_pos rfl]
            exact ⟨{w, x}, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          · simp [hcc, hiff_other c' hcc]
        have hc_not : c ∉ Finset.univ.filter (fun c' : Fin 4 => ∃ e ∈ N c', x ∈ e) := fun h => by
          obtain ⟨_, a, ha, hxa⟩ := Finset.mem_filter.mp h; exact hv_unm a ha hxa
        simp only [↓reduceIte, hEq, Finset.card_insert_of_notMem hc_not]
      · by_cases hxp : x = p
        · subst hxp
          have hEq : (Finset.univ.filter fun c' : Fin 4 => ∃ e ∈ N' c', x ∈ e) =
              (Finset.univ.filter fun c' : Fin 4 => ∃ e ∈ N c', x ∈ e).erase c := by
            ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            by_cases hcc : c' = c
            · subst hcc; simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_exists, not_and, N', if_pos rfl]
              intro a ha hxa
              rcases Finset.mem_insert.mp ha with rfl | ha'
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hxa
                rcases hxa with h | h; exact hwp_ne h.symm; exact hvp h.symm
              · obtain ⟨hane, haNc⟩ := Finset.mem_erase.mp ha'
                exact Finset.disjoint_left.mp (hNmatch c' _ hwp a haNc hane.symm)
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hxa
            · simp [hcc, hiff_other c' hcc]
          have hc_in : c ∈ Finset.univ.filter (fun c' : Fin 4 => ∃ e ∈ N c', x ∈ e) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, {w, x}, hwp, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          simp only [if_neg hxv, ↓reduceIte, hEq, Finset.card_erase_of_mem hc_in]
        · have hEq : (Finset.univ.filter fun c' : Fin 4 => ∃ e ∈ N' c', x ∈ e) =
              (Finset.univ.filter fun c' : Fin 4 => ∃ e ∈ N c', x ∈ e) := by
            ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hcc : c' = c
            · subst hcc; simp only [N', if_pos rfl]
              constructor
              · rintro ⟨a, ha, hxa⟩
                rcases Finset.mem_insert.mp ha with rfl | ha'
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hxa
                  rcases hxa with rfl | h
                  · exact ⟨{x, p}, hwp, Finset.mem_insert_self _ _⟩
                  · exact (hxv h).elim
                · exact ⟨a, Finset.mem_of_mem_erase ha', hxa⟩
              · rintro ⟨a, ha, hxa⟩
                by_cases hap : a = {w, p}
                · subst hap; simp only [Finset.mem_insert, Finset.mem_singleton] at hxa
                  rcases hxa with rfl | h
                  · exact ⟨{x, v}, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
                  · exact (hxp h).elim
                · exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hap, ha⟩), hxa⟩
            · exact hiff_other c' hcc
          simp only [if_neg hxv, if_neg hxp, hEq]
    have hdeg_v_pos : 1 ≤ resDeg N v := by
      refine Finset.card_pos.mpr ⟨{w, v}, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨hlv, Finset.card_pair hwv, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, hwv_notU⟩⟩
    have hcov_p_pos : 1 ≤ (Finset.univ.filter fun c' : Fin 4 => ∃ e ∈ N c', p ∈ e).card :=
      Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, {w, p}, hwp,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
    have hcov_p_le : (Finset.univ.filter fun c' : Fin 4 => ∃ e ∈ N c', p ∈ e).card ≤
        (L.filter fun e => e.card = 2 ∧ p ∈ e).card := by
      have hsub : (Finset.univ.filter fun c' : Fin 4 => ∃ e ∈ N c', p ∈ e).card ≤
          ((L.filter fun e => e.card = 2 ∧ p ∈ e) ∩ Finset.univ.biUnion N).card := by
        refine Finset.card_le_card_of_injOn
          (fun c' => if h : ∃ e ∈ N c', p ∈ e then Classical.choose h else ∅) ?_ ?_
        · intro c' hc'
          have h := (Finset.mem_filter.mp hc').2
          simp only [dif_pos h]
          have hs := Classical.choose_spec h
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(hNsub c' _ hs.1).1, (hNsub c' _ hs.1).2, hs.2⟩,
            Finset.mem_biUnion.mpr ⟨c', Finset.mem_univ _, hs.1⟩⟩
        · intro c₁ h1 c₂ h2 heq
          have he1 := (Finset.mem_filter.mp h1).2
          have he2 := (Finset.mem_filter.mp h2).2
          simp only [dif_pos he1, dif_pos he2] at heq
          by_contra hne
          exact Finset.disjoint_left.mp (hNdisj c₁ c₂ hne) (Classical.choose_spec he1).1
            (heq ▸ (Classical.choose_spec he2).1)
      exact hsub.trans (Finset.card_le_card Finset.inter_subset_left)
    have hres_v : resDeg N' v = resDeg N v - 1 := by
      dsimp only [resDeg]
      rw [E19H4Analytic.card_removed_eq N' v hN'sub hV'.2.1 hV'.2.2,
        E19H4Analytic.card_removed_eq N v hNsub hNmatch hNdisj, hcov_diff v, if_pos rfl]
      omega

    have hres_p : resDeg N' p = resDeg N p + 1 := by
      dsimp only [resDeg]
      rw [E19H4Analytic.card_removed_eq N' p hN'sub hV'.2.1 hV'.2.2,
        E19H4Analytic.card_removed_eq N p hNsub hNmatch hNdisj, hcov_diff p, if_neg hvp.symm, if_pos rfl]
      omega

    have hres_other : ∀ x : Fin 13, x ≠ v → x ≠ p → resDeg N' x = resDeg N x := by
      intro x hxv hxp
      dsimp only [resDeg]
      rw [E19H4Analytic.card_removed_eq N' x hN'sub hV'.2.1 hV'.2.2,
        E19H4Analytic.card_removed_eq N x hNsub hNmatch hNdisj, hcov_diff x, if_neg hxv, if_neg hxp]
    have hsq := hsq_le N' hV' htot'
    have hsum_split : ∀ f : Fin 13 → ℕ, ∑ x : Fin 13, f x =
        f v + f p + ∑ x ∈ (Finset.univ.erase v).erase p, f x := fun f => by
      rw [← Finset.add_sum_erase _ f (Finset.mem_univ v),
        ← Finset.add_sum_erase (Finset.univ.erase v) f (Finset.mem_erase.mpr ⟨hvp.symm, Finset.mem_univ p⟩)]
      ring
    dsimp only [sumSq] at hsq
    rw [hsum_split (fun x => resDeg N x * resDeg N x),
      hsum_split (fun x => resDeg N' x * resDeg N' x)] at hsq
    have hrest_eq : ∑ x ∈ (Finset.univ.erase v).erase p, resDeg N' x * resDeg N' x =
        ∑ x ∈ (Finset.univ.erase v).erase p, resDeg N x * resDeg N x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxp : x ≠ p := (Finset.mem_erase.mp hx).1
      have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      rw [hres_other x hxv hxp]
    rw [hrest_eq, hres_v, hres_p] at hsq
    have hv10 := hres_le10 N v
    have hp10 := hres_le10 N p
    zify [hdeg_v_pos] at hsq
    nlinarith
  -- Move 3: Length-3 augmenting path in color c (replacing 1 edge {w₁, w₂} ∈ N c with {a₁, w₁}, {a₂, w₂})
  have hno_aug3 : ∀ (c : Fin 4) (a₁ a₂ w₁ w₂ : Fin 13),
      a₁ ≠ a₂ → w₁ ≠ w₂ → a₁ ≠ w₁ → a₁ ≠ w₂ → a₂ ≠ w₁ → a₂ ≠ w₂ →
      ({w₁, w₂} : Finset (Fin 13)) ∈ N c →
      a₁ ∉ V c → a₂ ∉ V c →
      (∀ e ∈ N c, a₁ ∉ e) → (∀ e ∈ N c, a₂ ∉ e) →
      ({a₁, w₁} : Finset (Fin 13)) ∈ L → ({a₂, w₂} : Finset (Fin 13)) ∈ L →
      ({a₁, w₁} : Finset (Fin 13)) ∉ Finset.univ.biUnion N →
      ({a₂, w₂} : Finset (Fin 13)) ∉ Finset.univ.biUnion N → False := by
    intro c a₁ a₂ w₁ w₂ ha12 hw12 ha1w1 ha1w2 ha2w1 ha2w2 hw12Nc ha1V ha2V ha1_unm ha2_unm
      hL1 hL2 hnotU1 hnotU2
    have hw1V : w₁ ∉ V c := Finset.disjoint_left.mp (hN.1 c _ hw12Nc).2.2 (Finset.mem_insert_self _ _)
    have hw2V : w₂ ∉ V c := Finset.disjoint_left.mp (hN.1 c _ hw12Nc).2.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    let e₁ : Finset (Fin 13) := {a₁, w₁}
    let e₂ : Finset (Fin 13) := {a₂, w₂}
    have he12_disj : Disjoint e₁ e₂ := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [e₁, e₂, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
      · exact ha12 h
      · exact ha1w2 h
      · exact ha2w1 h.symm
      · exact hw12 h
    have he12_ne : e₁ ≠ e₂ := fun h =>
      Finset.disjoint_left.mp he12_disj (Finset.mem_insert_self a₁ _) (h ▸ Finset.mem_insert_self a₁ _)
    have hdisj_e1_er : ∀ a ∈ (N c).erase {w₁, w₂}, Disjoint e₁ a := by
      intro a ha
      obtain ⟨hane, haNc⟩ := Finset.mem_erase.mp ha
      rw [Finset.disjoint_left]; intro z hz hza
      simp only [e₁, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ha1_unm a haNc hza
      · exact Finset.disjoint_left.mp (hNmatch c _ hw12Nc a haNc hane.symm) (Finset.mem_insert_self _ _) hza
    have hdisj_e2_er : ∀ a ∈ (N c).erase {w₁, w₂}, Disjoint e₂ a := by
      intro a ha
      obtain ⟨hane, haNc⟩ := Finset.mem_erase.mp ha
      rw [Finset.disjoint_left]; intro z hz hza
      simp only [e₂, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ha2_unm a haNc hza
      · exact Finset.disjoint_left.mp (hNmatch c _ hw12Nc a haNc hane.symm)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hza
    let N' : Fin 4 → Finset (Finset (Fin 13)) :=
      fun c' => if c' = c then insert e₁ (insert e₂ ((N c).erase {w₁, w₂})) else N c'
    have hV' : Valid N' := by
      refine ⟨?_, ?_, ?_⟩
      · intro c' a ha; dsimp only [N'] at ha
        split_ifs at ha with hcc
        · subst hcc
          rcases Finset.mem_insert.mp ha with rfl | ha1
          · refine ⟨hL1, Finset.card_pair ha1w1, ?_⟩
            rw [Finset.disjoint_left]; intro z hz hzV
            simp only [e₁, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact ha1V hzV; exact hw1V hzV
          · rcases Finset.mem_insert.mp ha1 with rfl | ha2
            · refine ⟨hL2, Finset.card_pair ha2w2, ?_⟩
              rw [Finset.disjoint_left]; intro z hz hzV
              simp only [e₂, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl; exact ha2V hzV; exact hw2V hzV
            · exact hN.1 c' a (Finset.mem_of_mem_erase ha2)
        · exact hN.1 c' a ha
      · intro c' x hx y hy hne; dsimp only [N'] at hx hy
        split_ifs at hx hy with hcc
        · subst hcc
          rcases Finset.mem_insert.mp hx with rfl | hx1 <;> rcases Finset.mem_insert.mp hy with rfl | hy1
          · exact (hne rfl).elim
          · rcases Finset.mem_insert.mp hy1 with rfl | hy2
            · exact he12_disj
            · exact hdisj_e1_er y hy2
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact he12_disj.symm
            · exact (hdisj_e1_er x hx2).symm
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2 <;> rcases Finset.mem_insert.mp hy1 with rfl | hy2
            · exact (hne rfl).elim
            · exact hdisj_e2_er y hy2
            · exact (hdisj_e2_er x hx2).symm
            · exact hNmatch c' x (Finset.mem_of_mem_erase hx2) y (Finset.mem_of_mem_erase hy2) hne
        · exact hNmatch c' x hx y hy hne
      · intro c₁ c₂ hne; dsimp only [N']
        by_cases h1 : c₁ = c <;> by_cases h2 : c₂ = c
        · exact (hne (h1.trans h2.symm)).elim
        · subst h1; simp only [↓reduceIte, if_neg h2]
          rw [Finset.disjoint_insert_left, Finset.disjoint_insert_left]
          exact ⟨fun h => hnotU1 (Finset.mem_biUnion.mpr ⟨c₂, Finset.mem_univ _, h⟩),
            fun h => hnotU2 (Finset.mem_biUnion.mpr ⟨c₂, Finset.mem_univ _, h⟩),
            Disjoint.mono_left (Finset.erase_subset _ _) (hNdisj c₁ c₂ hne)⟩
        · subst h2; simp only [if_neg h1, ↓reduceIte]
          rw [Finset.disjoint_insert_right, Finset.disjoint_insert_right]
          exact ⟨fun h => hnotU1 (Finset.mem_biUnion.mpr ⟨c₁, Finset.mem_univ _, h⟩),
            fun h => hnotU2 (Finset.mem_biUnion.mpr ⟨c₁, Finset.mem_univ _, h⟩),
            Disjoint.mono_right (Finset.erase_subset _ _) (hNdisj c₁ c₂ hne)⟩
        · simp only [if_neg h1, if_neg h2]; exact hNdisj c₁ c₂ hne
    have he2_notEr : e₂ ∉ (N c).erase {w₁, w₂} :=
      fun h => hnotU2 (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_of_mem_erase h⟩)
    have he1_notIns : e₁ ∉ insert e₂ ((N c).erase {w₁, w₂}) := by
      rw [Finset.mem_insert]; push Not
      exact ⟨he12_ne, fun h => hnotU1 (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_of_mem_erase h⟩)⟩
    have htot' : totCov N' = totCov N + 1 := by
      dsimp only [totCov]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
        ← Finset.add_sum_erase Finset.univ (fun x => (N x).card) (Finset.mem_univ c)]
      have hrest : ∑ x ∈ Finset.univ.erase c, (N' x).card = ∑ x ∈ Finset.univ.erase c, (N x).card :=
        Finset.sum_congr rfl fun x hx => by simp [N', (Finset.mem_erase.mp hx).1]
      rw [hrest]; simp only [N', if_pos rfl, Finset.card_insert_of_notMem he1_notIns,
        Finset.card_insert_of_notMem he2_notEr, Finset.card_erase_add_one hw12Nc]; omega
    have := htot_le N' hV'; omega
  -- =========================================================================
  -- STEP A: Prove ∀ v : Fin 13, resDeg N v ≤ 9
  -- =========================================================================
  have hdeg_le9 : ∀ v : Fin 13, resDeg N v ≤ 9 := by
    intro v₀
    by_contra hgt9
    have hv₀_eq10 : resDeg N v₀ = 10 := by have := hres_le10 N v₀; omega
    have hv₀_L2_ge10 : 10 ≤ (L.filter fun e => e.card = 2 ∧ v₀ ∈ e).card := by
      have := E19H4Analytic.card_sdiff_le_self (L.filter fun e => e.card = 2 ∧ v₀ ∈ e) (Finset.univ.biUnion N)
      dsimp only [resDeg] at hv₀_eq10; omega
    have hv₀_unm : ∀ c : Fin 4, ∀ a ∈ N c, v₀ ∉ a := by
      intro c a ha hv₀a
      have hrem := E19H4Analytic.card_removed_eq N v₀ hNsub hNmatch hNdisj
      have h10 := E19H4Analytic.deg_L2_le_of_mem_L3 L hsize hlin hcov (hmemW v₀)
      have hpos : 1 ≤ (Finset.univ.filter fun c' : Fin 4 => ∃ e ∈ N c', v₀ ∈ e).card :=
        Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, hv₀a⟩⟩
      dsimp only [resDeg] at hv₀_eq10; omega
    obtain ⟨b₀, hb₀L3, hv₀b₀, hb₀3, hb₀_uniq, hv₀_L2⟩ :=
      deg_L2_eq_ten_iff L hsize hlin hcov (hmemW v₀) hv₀_L2_ge10
    let c₀ : Fin 4 := c3 ⟨b₀, hb₀L3⟩
    have hv₀_notV : ∀ c : Fin 4, c ≠ c₀ → v₀ ∉ V c := by
      intro c hc hv₀Vc
      obtain ⟨_, A, hAc, hv₀A⟩ := Finset.mem_filter.mp hv₀Vc
      have hEq := hb₀_uniq A.1 A.2 hv₀A
      have hsub : A = ⟨b₀, hb₀L3⟩ := Subtype.ext hEq
      exact hc (hAc.symm.trans (congrArg c3 hsub))
    -- Extract the other two points {y₁, y₂} = b₀.erase v₀
    have her_card : (b₀.erase v₀).card = 2 := by rw [Finset.card_erase_of_mem hv₀b₀, hb₀3]
    obtain ⟨y₁, y₂, hy12, hb₀_er⟩ := Finset.card_eq_two.mp her_card
    have hy1_b₀ : y₁ ∈ b₀ := (Finset.mem_erase.mp (hb₀_er ▸ Finset.mem_insert_self y₁ {y₂})).2
    have hy2_b₀ : y₂ ∈ b₀ := (Finset.mem_erase.mp (hb₀_er ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂))).2
    have hy1_ne : y₁ ≠ v₀ := (Finset.mem_erase.mp (hb₀_er ▸ Finset.mem_insert_self y₁ {y₂})).1
    have hy2_ne : y₂ ≠ v₀ := (Finset.mem_erase.mp (hb₀_er ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂))).1
    have hb₀_eq : b₀ = {v₀, y₁, y₂} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hzv : z = v₀
      · subst hzv; simp [hv₀b₀]
      · have : z ∈ b₀ ↔ z ∈ b₀.erase v₀ := (Finset.mem_erase.trans (and_iff_right hzv)).symm
        rw [this, hb₀_er, Finset.mem_insert, Finset.mem_singleton]; simp [hzv]
    -- Key lemma: for any c ≠ c₀ and any w ∈ (Finset.univ \ V c) \ b₀, w is matched in N c to p ∈ {y₁, y₂}
    have hmatch_into_b₀ : ∀ c : Fin 4, c ≠ c₀ → ∀ w : Fin 13, w ∉ V c → w ∉ b₀ →
        ∃ p ∈ ({y₁, y₂} : Finset (Fin 13)), ({w, p} : Finset (Fin 13)) ∈ N c ∧ resDeg N p = 9 := by
      intro c hc w hwV hwb₀
      have hv₀w_L2 := hv₀_L2 w hwb₀
      have hv₀w_ne : v₀ ≠ w := fun h => hwb₀ (h ▸ hv₀b₀)
      have hv₀w_notU : ({v₀, w} : Finset (Fin 13)) ∉ Finset.univ.biUnion N := by
        intro hU
        obtain ⟨c', _, hc'⟩ := Finset.mem_biUnion.mp hU
        exact hv₀_unm c' {v₀, w} hc' (Finset.mem_insert_self _ _)
      -- w MUST be matched in N c
      have hw_m : ∃ a ∈ N c, w ∈ a := by
        by_contra hw_unm; push Not at hw_unm
        refine hno_add c {v₀, w} (Finset.mem_filter.mp hv₀w_L2).1 (Finset.mem_filter.mp hv₀w_L2).2 ?_ hv₀w_notU ?_
        · rw [Finset.disjoint_left]; intro z hz hzV
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl; exact hv₀_notV c hc hzV; exact hwV hzV
        · intro a ha; rw [Finset.disjoint_left]; intro z hz hza
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl; exact hv₀_unm c a ha hza; exact hw_unm a ha hza
      obtain ⟨a, haNc, hwa⟩ := hw_m
      obtain ⟨u₁, u₂, hu12, rfl⟩ := Finset.card_eq_two.mp (hN.1 c a haNc).2.1
      have ha_pair : ∃ p : Fin 13, ({u₁, u₂} : Finset (Fin 13)) = {w, p} := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwa
        rcases hwa with rfl | rfl
        · exact ⟨u₂, rfl⟩
        · exact ⟨u₁, Finset.pair_comm u₁ w⟩
      obtain ⟨p, hpeq⟩ := ha_pair
      rw [hpeq] at haNc
      have hwp_ne : w ≠ p := by
        have h2 := (hN.1 c {w, p} haNc).2.1
        intro h; subst h; simp at h2
      have hv₀w_comm : ({w, v₀} : Finset (Fin 13)) = {v₀, w} := Finset.pair_comm w v₀
      have hp_ge9 : 9 ≤ resDeg N p := by
        have hpiv := hpivot_ge c w p v₀ haNc (hv₀w_comm ▸ (Finset.mem_filter.mp hv₀w_L2).1)
          hv₀w_ne.symm (hv₀_notV c hc) (hv₀_unm c) (hv₀w_comm ▸ hv₀w_notU)
        omega

      -- Since p is matched in N c, deg_L2(p) ≤ 10 and m(p) ≥ 1 forces deg_L2(p) = 10, m(p) = 1, resDeg N p = 9!
      have hp_rem := E19H4Analytic.card_removed_eq N p hNsub hNmatch hNdisj
      have hp_m1 : 1 ≤ (Finset.univ.filter fun c' : Fin 4 => ∃ e ∈ N c', p ∈ e).card :=
        Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, {w, p}, haNc,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
      have hp_L2_le10 := E19H4Analytic.deg_L2_le_of_mem_L3 L hsize hlin hcov (hmemW p)
      have hp_eq9 : resDeg N p = 9 := by dsimp only [resDeg] at hp_ge9 ⊢; omega
      have hp_L2_ge10 : 10 ≤ (L.filter fun e => e.card = 2 ∧ p ∈ e).card := by dsimp only [resDeg] at hp_ge9; omega
      have hp_m_eq1 : (Finset.univ.filter fun c' : Fin 4 => ∃ e ∈ N c', p ∈ e).card = 1 := by
        dsimp only [resDeg] at hp_ge9; omega
      -- If p ∉ b₀, then {v₀, p} ∈ L₂ \ ⋃ N and p is free in some color c* ≠ c₀, contradicting hno_add!
      have hp_in_b₀ : p ∈ b₀ := by
        by_contra hpb₀
        obtain ⟨bp, hbpL3, hpbp, _, hbp_uniq, _⟩ := deg_L2_eq_ten_iff L hsize hlin hcov (hmemW p) hp_L2_ge10
        let cp : Fin 4 := c3 ⟨bp, hbpL3⟩
        have hlt4 : ({c₀, c, cp} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
          have h3 : ({c₀, c, cp} : Finset (Fin 4)).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (by have := Finset.card_le_two (a := c) (b := cp); omega)
          rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨cstar, _, hcstar_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt4
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hcstar_not
        obtain ⟨hcs0, hcsc, hcsp⟩ := hcstar_not
        have hp_notVcstar : p ∉ V cstar := by
          intro hpV
          obtain ⟨_, A, hAc, hpA⟩ := Finset.mem_filter.mp hpV
          have hEq := hbp_uniq A.1 A.2 hpA
          exact hcsp (hAc.symm.trans (congrArg c3 (Subtype.ext hEq)))
        have hp_unm_cstar : ∀ e ∈ N cstar, p ∉ e := by
          intro e he hpe
          have h2 : ({c, cstar} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun c' : Fin 4 => ∃ a ∈ N c', p ∈ a) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {w, p}, haNc, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hpe⟩
          have hc2 := Finset.card_le_card h2
          rw [Finset.card_pair hcsc.symm, hp_m_eq1] at hc2; omega
        have hv₀p_L2 := hv₀_L2 p hpb₀
        have hv₀p_notU : ({v₀, p} : Finset (Fin 13)) ∉ Finset.univ.biUnion N := by
          intro hU
          obtain ⟨c', _, hc'⟩ := Finset.mem_biUnion.mp hU
          exact hv₀_unm c' {v₀, p} hc' (Finset.mem_insert_self _ _)
        refine hno_add cstar {v₀, p} (Finset.mem_filter.mp hv₀p_L2).1 (Finset.mem_filter.mp hv₀p_L2).2 ?_ hv₀p_notU ?_
        · rw [Finset.disjoint_left]; intro z hz hzV
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl; exact hv₀_notV cstar hcs0 hzV; exact hp_notVcstar hzV
        · intro e he; rw [Finset.disjoint_left]; intro z hz hze
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl; exact hv₀_unm cstar e he hze; exact hp_unm_cstar e he hze
      have hp_ne_v₀ : p ≠ v₀ := fun h => hv₀_unm c {w, p} haNc (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hp_in_y : p ∈ ({y₁, y₂} : Finset (Fin 13)) := by
        rw [← hb₀_er]; exact Finset.mem_erase.mpr ⟨hp_ne_v₀, hp_in_b₀⟩
      exact ⟨p, hp_in_y, haNc, hp_eq9⟩
    -- Define k_c = #{p ∈ {y₁, y₂} | p matched in N c} and bound |(univ \ V c) \ b₀| ≤ k_c
    let Kset (c : Fin 4) : Finset (Fin 13) := ({y₁, y₂} : Finset (Fin 13)).filter fun p => ∃ e ∈ N c, p ∈ e
    have hUc_le_K : ∀ c : Fin 4, c ≠ c₀ → ((Finset.univ \ V c) \ b₀).card ≤ (Kset c).card := by
      intro c hc
      refine Finset.card_le_card_of_injOn
        (fun w => if h : w ∉ V c ∧ w ∉ b₀ then Classical.choose (hmatch_into_b₀ c hc w h.1 h.2) else y₁) ?_ ?_
      · intro w hw
        have h1 : w ∉ V c := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2
        have h2 : w ∉ b₀ := (Finset.mem_sdiff.mp hw).2
        simp only [dif_pos (And.intro h1 h2)]
        have hs := Classical.choose_spec (hmatch_into_b₀ c hc w h1 h2)
        exact Finset.mem_filter.mpr ⟨hs.1, {w, _}, hs.2.1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have h11 : w₁ ∉ V c := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw₁).1).2
        have h12 : w₁ ∉ b₀ := (Finset.mem_sdiff.mp hw₁).2
        have h21 : w₂ ∉ V c := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw₂).1).2
        have h22 : w₂ ∉ b₀ := (Finset.mem_sdiff.mp hw₂).2
        simp only [dif_pos (And.intro h11 h12), dif_pos (And.intro h21 h22)] at heq
        set p₁ := Classical.choose (hmatch_into_b₀ c hc w₁ h11 h12)
        set p₂ := Classical.choose (hmatch_into_b₀ c hc w₂ h21 h22)
        have hs1 := Classical.choose_spec (hmatch_into_b₀ c hc w₁ h11 h12)
        have hs2 := Classical.choose_spec (hmatch_into_b₀ c hc w₂ h21 h22)
        have hsame_edge : ({w₁, p₁} : Finset (Fin 13)) = {w₂, p₂} := by
          by_contra hne
          exact Finset.disjoint_left.mp (hNmatch c _ hs1.2.1 _ hs2.2.1 hne)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁))
            (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂))
        have hw1_in : w₁ ∈ ({w₂, p₂} : Finset (Fin 13)) := hsame_edge ▸ Finset.mem_insert_self w₁ {p₁}
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_in
        rcases hw1_in with h | h
        · exact h
        · have hp2_b₀ : p₂ ∈ b₀ := by
            have : p₂ ∈ ({y₁, y₂} : Finset (Fin 13)) := hs2.1
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with hp | hp
            · rw [hp]; exact hy1_b₀
            · rw [hp]; exact hy2_b₀
          exact (h12 (h ▸ hp2_b₀)).elim
    -- If y ∈ {y₁, y₂} is matched in N c (c ≠ c₀) AND has resDeg N y = 9 (actually: whenever (univ \ V c) \ b₀ hits y),
    -- Wait: we only need Kset' c = {p ∈ {y₁, y₂} | ∃ w ∉ V c, w ∉ b₀ ∧ {w, p} ∈ N c}!
    -- Even better: for EVERY p ∈ Kset' c, p has resDeg N p = 9, so p is ONLY in b₀ (hence p ∉ V c' for all c' ≠ c₀)
    -- AND p is matched ONLY in color c!
    let K' (c : Fin 4) : Finset (Fin 13) :=
      ({y₁, y₂} : Finset (Fin 13)).filter fun p => ∃ w : Fin 13, w ∉ V c ∧ w ∉ b₀ ∧ ({w, p} : Finset (Fin 13)) ∈ N c
    have hK'_prop : ∀ c : Fin 4, c ≠ c₀ → ∀ p ∈ K' c,
        (∀ c' : Fin 4, c' ≠ c₀ → p ∉ V c') ∧ (∀ c' : Fin 4, c' ≠ c → p ∉ K' c') := by
      intro c hc p hp
      obtain ⟨hp_y, w, hwV, hwb₀, hwpNc⟩ := Finset.mem_filter.mp hp
      have hp_b₀ : p ∈ b₀ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp_y
        rcases hp_y with rfl | rfl; exact hy1_b₀; exact hy2_b₀
      have hv₀w_L2 := hv₀_L2 w hwb₀
      have hv₀w_ne : v₀ ≠ w := fun h => hwb₀ (h ▸ hv₀b₀)
      have hv₀w_notU : ({v₀, w} : Finset (Fin 13)) ∉ Finset.univ.biUnion N := by
        intro hU; obtain ⟨c', _, hc'⟩ := Finset.mem_biUnion.mp hU
        exact hv₀_unm c' {v₀, w} hc' (Finset.mem_insert_self _ _)
      have hv₀w_comm : ({w, v₀} : Finset (Fin 13)) = {v₀, w} := Finset.pair_comm w v₀
      have hp_ge9 : 9 ≤ resDeg N p := by
        have hpiv := hpivot_ge c w p v₀ hwpNc (hv₀w_comm ▸ (Finset.mem_filter.mp hv₀w_L2).1)
          hv₀w_ne.symm (hv₀_notV c hc) (hv₀_unm c) (hv₀w_comm ▸ hv₀w_notU)
        omega

      have hp_rem := E19H4Analytic.card_removed_eq N p hNsub hNmatch hNdisj
      have hp_m1 : 1 ≤ (Finset.univ.filter fun c' : Fin 4 => ∃ e ∈ N c', p ∈ e).card :=
        Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, {w, p}, hwpNc,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
      have hp_L2_le10 := E19H4Analytic.deg_L2_le_of_mem_L3 L hsize hlin hcov (hmemW p)
      have hp_L2_ge10 : 10 ≤ (L.filter fun e => e.card = 2 ∧ p ∈ e).card := by dsimp only [resDeg] at hp_ge9; omega
      have hp_m_eq1 : (Finset.univ.filter fun c' : Fin 4 => ∃ e ∈ N c', p ∈ e).card = 1 := by
        dsimp only [resDeg] at hp_ge9; omega
      obtain ⟨bp, hbpL3, hpbp, _, hbp_uniq, _⟩ := deg_L2_eq_ten_iff L hsize hlin hcov (hmemW p) hp_L2_ge10
      have hbp_eq : bp = b₀ := (hbp_uniq b₀ hb₀L3 hp_b₀).symm
      constructor
      · intro c' hc' hpVc'
        obtain ⟨_, A, hAc', hpA⟩ := Finset.mem_filter.mp hpVc'
        have hEq := (hbp_uniq A.1 A.2 hpA).trans hbp_eq
        exact hc' (hAc'.symm.trans (congrArg c3 (Subtype.ext hEq)))
      · intro c' hc' hpc'
        obtain ⟨_, w', _, _, hw'pNc'⟩ := Finset.mem_filter.mp hpc'
        have h2 : ({c, c'} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun x : Fin 4 => ∃ e ∈ N x, p ∈ e) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {w, p}, hwpNc, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {w', p}, hw'pNc', Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        have hc2 := Finset.card_le_card h2
        rw [Finset.card_pair hc'.symm, hp_m_eq1] at hc2; omega
    have hUc_le_K' : ∀ c : Fin 4, c ≠ c₀ → ((Finset.univ \ V c) \ b₀).card ≤ (K' c).card := by
      intro c hc
      refine Finset.card_le_card_of_injOn
        (fun w => if h : w ∉ V c ∧ w ∉ b₀ then Classical.choose (hmatch_into_b₀ c hc w h.1 h.2) else y₁) ?_ ?_
      · intro w hw
        have h1 : w ∉ V c := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2
        have h2 : w ∉ b₀ := (Finset.mem_sdiff.mp hw).2
        simp only [dif_pos (And.intro h1 h2)]
        have hs := Classical.choose_spec (hmatch_into_b₀ c hc w h1 h2)
        exact Finset.mem_filter.mpr ⟨hs.1, w, h1, h2, hs.2.1⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have h11 : w₁ ∉ V c := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw₁).1).2
        have h12 : w₁ ∉ b₀ := (Finset.mem_sdiff.mp hw₁).2
        have h21 : w₂ ∉ V c := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw₂).1).2
        have h22 : w₂ ∉ b₀ := (Finset.mem_sdiff.mp hw₂).2
        simp only [dif_pos (And.intro h11 h12), dif_pos (And.intro h21 h22)] at heq
        set p₁ := Classical.choose (hmatch_into_b₀ c hc w₁ h11 h12)
        set p₂ := Classical.choose (hmatch_into_b₀ c hc w₂ h21 h22)
        have hs1 := Classical.choose_spec (hmatch_into_b₀ c hc w₁ h11 h12)
        have hs2 := Classical.choose_spec (hmatch_into_b₀ c hc w₂ h21 h22)
        have hsame : ({w₁, p₁} : Finset (Fin 13)) = {w₂, p₂} := by
          by_contra hne
          exact Finset.disjoint_left.mp (hNmatch c _ hs1.2.1 _ hs2.2.1 hne)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁))
            (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂))
        have hw1_in : w₁ ∈ ({w₂, p₂} : Finset (Fin 13)) := hsame ▸ Finset.mem_insert_self w₁ {p₁}
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_in
        rcases hw1_in with h | h
        · exact h
        · have hp2_b₀ : p₂ ∈ b₀ := by
            have : p₂ ∈ ({y₁, y₂} : Finset (Fin 13)) := hs2.1
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with hp | hp
            · rw [hp]; exact hy1_b₀
            · rw [hp]; exact hy2_b₀
          exact (h12 (h ▸ hp2_b₀)).elim
    -- Enumerate the three other colors Finset.univ.erase c₀ = {c₁, c₂, c₃}
    have her_c₀ : (Finset.univ.erase c₀ : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_fin]
    obtain ⟨c₁, c₂, c₃, h12, h13, h23, hc_er⟩ := Finset.card_eq_three.mp her_c₀
    have hc1_er : c₁ ∈ Finset.univ.erase c₀ := by rw [hc_er]; simp
    have hc2_er : c₂ ∈ Finset.univ.erase c₀ := by rw [hc_er]; simp
    have hc3_er : c₃ ∈ Finset.univ.erase c₀ := by rw [hc_er]; simp
    have hc10 : c₁ ≠ c₀ := (Finset.mem_erase.mp hc1_er).1
    have hc20 : c₂ ≠ c₀ := (Finset.mem_erase.mp hc2_er).1
    have hc30 : c₃ ≠ c₀ := (Finset.mem_erase.mp hc3_er).1
    have hVc_lb : ∀ c : Fin 4, c ≠ c₀ → 10 ≤ (V c).card + (K' c).card := by
      intro c hc
      have h1 := hUc_le_K' c hc
      have hsub : (Finset.univ \ V c) ⊆ ((Finset.univ \ V c) \ b₀) ∪ b₀ := fun z hz => by
        by_cases hzb : z ∈ b₀
        · exact Finset.mem_union_right _ hzb
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzb⟩)
      have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hUc : (Finset.univ \ V c).card = 13 - (V c).card := by
        rw [E19H4Analytic.card_sdiff_eq_sub_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega

    have hsum_wt : colWeight4 c3 c₀ + colWeight4 c3 c₁ + colWeight4 c3 c₂ + colWeight4 c3 c₃ ≤ 23 := by
      have htot := sum_colWeight4_eq c3
      rw [← Finset.add_sum_erase Finset.univ (colWeight4 c3) (Finset.mem_univ c₀), hc_er,
        Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton] at htot
      omega

    have hwc0_ge2 : 2 ≤ colWeight4 c3 c₀ := by
      have hb₀_in : b₀ ∈ colBlocks4 c3 c₀ :=
        Finset.mem_image.mpr ⟨⟨b₀, hb₀L3⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩
      have hle := Finset.single_le_sum (f := fun b : Finset (Fin 13) => b.card.choose 2 - 1)
        (fun _ _ => Nat.zero_le _) hb₀_in
      rw [hb₀3] at hle; exact hle
    -- Disjointness of K' c₁, K' c₂, K' c₃ inside {y₁, y₂} gives |K' c₁| + |K' c₂| + |K' c₃| ≤ 2
    have hK_disj12 : Disjoint (K' c₁) (K' c₂) := Finset.disjoint_left.mpr fun p h1 h2 =>
      (hK'_prop c₁ hc10 p h1).2 c₂ h12.symm h2
    have hK_disj13 : Disjoint (K' c₁) (K' c₃) := Finset.disjoint_left.mpr fun p h1 h3 =>
      (hK'_prop c₁ hc10 p h1).2 c₃ h13.symm h3
    have hK_disj23 : Disjoint (K' c₂) (K' c₃) := Finset.disjoint_left.mpr fun p h2 h3 =>
      (hK'_prop c₂ hc20 p h2).2 c₃ h23.symm h3
    have hK_sum_le2 : (K' c₁).card + (K' c₂).card + (K' c₃).card ≤ 2 := by
      have hsub : K' c₁ ∪ (K' c₂ ∪ K' c₃) ⊆ ({y₁, y₂} : Finset (Fin 13)) := by
        intro p hp
        rcases Finset.mem_union.mp hp with h1 | h23'
        · exact (Finset.mem_filter.mp h1).1
        · rcases Finset.mem_union.mp h23' with h2 | h3
          · exact (Finset.mem_filter.mp h2).1
          · exact (Finset.mem_filter.mp h3).1
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hK_disj12, hK_disj13⟩),
        Finset.card_union_of_disjoint hK_disj23, Finset.card_pair hy12] at hc
      omega

    -- Upper bound |V c| when K' c₁ ∪ K' c₂ ∪ K' c₃ is nonempty (1 or 2 points of {y₁, y₂} avoid ALL of V c₁, V c₂, V c₃)
    have hVc_ub : ∀ c : Fin 4, c ≠ c₀ → (V c).card + ((K' c₁).card + (K' c₂).card + (K' c₃).card) ≤ 12 := by
      intro c hc
      let AllK := K' c₁ ∪ (K' c₂ ∪ K' c₃)
      have hAllK_card : AllK.card = (K' c₁).card + (K' c₂).card + (K' c₃).card := by
        dsimp only [AllK]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hK_disj12, hK_disj13⟩),
          Finset.card_union_of_disjoint hK_disj23]; omega
      have hdisj_All : Disjoint (V c) (insert v₀ AllK) := by
        rw [Finset.disjoint_right]; intro z hz hzV
        rcases Finset.mem_insert.mp hz with rfl | hzK
        · exact hv₀_notV c hc hzV
        · rcases Finset.mem_union.mp hzK with h1 | h23'
          · exact (hK'_prop c₁ hc10 z h1).1 c hc hzV
          · rcases Finset.mem_union.mp h23' with h2 | h3
            · exact (hK'_prop c₂ hc20 z h2).1 c hc hzV
            · exact (hK'_prop c₃ hc30 z h3).1 c hc hzV
      have hv₀_notAllK : v₀ ∉ AllK := by
        intro h
        have hy : v₀ ∈ ({y₁, y₂} : Finset (Fin 13)) := by
          rcases Finset.mem_union.mp h with h1 | h23'
          · exact (Finset.mem_filter.mp h1).1
          · rcases Finset.mem_union.mp h23' with h2 | h3
            · exact (Finset.mem_filter.mp h2).1
            · exact (Finset.mem_filter.mp h3).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with h' | h'; exact hy1_ne h'.symm; exact hy2_ne h'.symm
      have htot := (Finset.card_le_univ (V c ∪ insert v₀ AllK))
      rw [Finset.card_union_of_disjoint hdisj_All, Finset.card_insert_of_notMem hv₀_notAllK,
        hAllK_card, Fintype.card_fin] at htot
      omega

    -- Weight lower bounds from colWeight4_ge_of_card
    have hwb1 := colWeight4_ge_of_card hle5 c3 hc3 c₁
    have hwb2 := colWeight4_ge_of_card hle5 c3 hc3 c₂
    have hwb3 := colWeight4_ge_of_card hle5 c3 hc3 c₃
    have hlb1 := hVc_lb c₁ hc10
    have hlb2 := hVc_lb c₂ hc20
    have hlb3 := hVc_lb c₃ hc30
    have hub1 := hVc_ub c₁ hc10
    have hub2 := hVc_ub c₂ hc20
    have hub3 := hVc_ub c₃ hc30
    dsimp only [V] at hlb1 hlb2 hlb3 hub1 hub2 hub3
    -- Helper: if colWeight4 c3 c₀ = 2 and b₀ is disjoint from V c_target (c_target ≠ c₀), we get a 3-coloring!
    have hrecolor3 : ∀ c_t : Fin 4, c_t ≠ c₀ → colWeight4 c3 c₀ = 2 → Disjoint b₀ (V c_t) → False := by
      intro c_t hct0 hwt0 hdisj_t
      have honly_b₀ : ∀ A : ↑L3, c3 A = c₀ → A.1 = b₀ := by
        intro A hAc₀
        by_contra hne
        have hb₀_in : b₀ ∈ colBlocks4 c3 c₀ :=
          Finset.mem_image.mpr ⟨⟨b₀, hb₀L3⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩
        have hA_in : A.1 ∈ colBlocks4 c3 c₀ :=
          Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hAc₀⟩, rfl⟩
        have hsub : ({b₀, A.1} : Finset (Finset (Fin 13))) ⊆ colBlocks4 c3 c₀ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact hb₀_in; exact hA_in
        have hsum2 := Finset.sum_le_sum_of_subset hsub (f := fun b : Finset (Fin 13) => b.card.choose 2 - 1)
        rw [Finset.sum_pair (Ne.symm hne)] at hsum2
        have hA3 : 3 ≤ A.1.card := (Finset.mem_filter.mp A.2).2
        have hA5 : A.1.card ≤ 5 := hle5 A.1 (Finset.mem_filter.mp A.2).1
        have hAw : 2 ≤ A.1.card.choose 2 - 1 := by
          have : A.1.card = 3 ∨ A.1.card = 4 ∨ A.1.card = 5 := by omega
          rcases this with h | h | h <;> rw [h] <;> decide
        change _ ≤ colWeight4 c3 c₀ at hsum2
        have h32 : Nat.choose 3 2 = 3 := by decide
        rw [hb₀3, h32] at hsum2; omega
      let c3' : ↑L3 → Fin 4 := fun A => if c3 A = c₀ then c_t else c3 A
      have hc3'_ne : ∀ A : ↑L3, c3' A ≠ c₀ := by
        intro A; dsimp only [c3']; split_ifs with h
        · exact hct0
        · exact h
      have hc3'_prop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B := by
        intro A B hAB hne hEq
        dsimp only [c3'] at hEq
        by_cases hA : c3 A = c₀
        · by_cases hB : c3 B = c₀
          · exact hAB (Subtype.ext ((honly_b₀ A hA).trans (honly_b₀ B hB).symm))
          · rw [if_pos hA, if_neg hB] at hEq
            obtain ⟨z, hz⟩ := hne
            rw [honly_b₀ A hA] at hz
            exact Finset.disjoint_left.mp hdisj_t (Finset.mem_inter.mp hz).1
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, B, hEq.symm, (Finset.mem_inter.mp hz).2⟩)
        · by_cases hB : c3 B = c₀
          · rw [if_neg hA, if_pos hB] at hEq
            obtain ⟨z, hz⟩ := hne
            rw [honly_b₀ B hB] at hz
            exact Finset.disjoint_left.mp hdisj_t (Finset.mem_inter.mp hz).2
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hEq, (Finset.mem_inter.mp hz).1⟩)
          · rw [if_neg hA, if_neg hB] at hEq
            exact hc3 A B hAB hne hEq
      let to3 : Fin 4 → Fin 3 := fun x => if x = c₁ then 0 else if x = c₂ then 1 else 2
      have hto3_inj : ∀ x y : Fin 4, x ≠ c₀ → y ≠ c₀ → to3 x = to3 y → x = y := by
        intro x y hx0 hy0 hxy
        have hx : x = c₁ ∨ x = c₂ ∨ x = c₃ := by
          have : x ∈ Finset.univ.erase c₀ := Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩
          rw [hc_er] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
        have hy : y = c₁ ∨ y = c₂ ∨ y = c₃ := by
          have : y ∈ Finset.univ.erase c₀ := Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ y⟩
          rw [hc_er] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          simp [to3, h12.symm, h13.symm, h23.symm] at hxy ⊢
      exact hnot3 ⟨fun A => to3 (c3' A), fun A B hAB hne hEq =>
        hc3'_prop A B hAB hne (hto3_inj _ _ (hc3'_ne A) (hc3'_ne B) hEq)⟩
    -- Check all cases of (|K' c₁|, |K' c₂|, |K' c₃|) with sum ≤ 2:
    -- The only non-contradictory weight case is when two of K' c_i have card 1 and the third has card 0,
    -- which forces colWeight4 c3 c₀ = 2 and the third color avoids all of b₀!
    have hdisj_b₀_of_K2 : ∀ c : Fin 4, c ≠ c₀ → (K' c₁).card + (K' c₂).card + (K' c₃).card = 2 → Disjoint b₀ (V c) := by
      intro c hc hsum2
      let AllK := K' c₁ ∪ (K' c₂ ∪ K' c₃)
      have hAllK_eq : AllK = {y₁, y₂} := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro p hp
          rcases Finset.mem_union.mp hp with h1 | h23'
          · exact (Finset.mem_filter.mp h1).1
          · rcases Finset.mem_union.mp h23' with h2 | h3
            · exact (Finset.mem_filter.mp h2).1
            · exact (Finset.mem_filter.mp h3).1
        · dsimp only [AllK]
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hK_disj12, hK_disj13⟩),
            Finset.card_union_of_disjoint hK_disj23, Finset.card_pair hy12]; omega
      rw [hb₀_eq, Finset.disjoint_left]; intro z hz hzV
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | hz1 | hz2
      · exact hv₀_notV c hc hzV
      · rw [hz1] at hzV
        have hy1_in : y₁ ∈ AllK := hAllK_eq ▸ Finset.mem_insert_self y₁ {y₂}
        rcases Finset.mem_union.mp hy1_in with h1 | h23'
        · exact (hK'_prop c₁ hc10 y₁ h1).1 c hc hzV
        · rcases Finset.mem_union.mp h23' with h2 | h3
          · exact (hK'_prop c₂ hc20 y₁ h2).1 c hc hzV
          · exact (hK'_prop c₃ hc30 y₁ h3).1 c hc hzV
      · rw [hz2] at hzV
        have hy2_in : y₂ ∈ AllK := hAllK_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂)
        rcases Finset.mem_union.mp hy2_in with h1 | h23'
        · exact (hK'_prop c₁ hc10 y₂ h1).1 c hc hzV
        · rcases Finset.mem_union.mp h23' with h2 | h3
          · exact (hK'_prop c₂ hc20 y₂ h2).1 c hc hzV
          · exact (hK'_prop c₃ hc30 y₂ h3).1 c hc hzV
    by_cases hsum2 : (K' c₁).card + (K' c₂).card + (K' c₃).card = 2
    · by_cases hwt0 : colWeight4 c3 c₀ = 2
      · exact hrecolor3 c₁ hc10 hwt0 (hdisj_b₀_of_K2 c₁ hc10 hsum2)
      · have h1ge : 6 ≤ colWeight4 c3 c₁ := hwb1.1 (by omega)
        have h2ge : 6 ≤ colWeight4 c3 c₂ := hwb2.1 (by omega)
        have h3ge : 6 ≤ colWeight4 c3 c₃ := hwb3.1 (by omega)
        by_cases hk1 : (K' c₁).card = 0
        · have := hwb1.2.2 (Or.inl (by omega)); omega
        · by_cases hk2 : (K' c₂).card = 0
          · have := hwb2.2.2 (Or.inl (by omega)); omega
          · have := hwb3.2.2 (Or.inl (by omega)); omega
    · by_cases hsum0 : (K' c₁).card + (K' c₂).card + (K' c₃).card = 0
      · have := hwb1.2.1 (by omega); have := hwb2.2.1 (by omega); have := hwb3.2.1 (by omega); omega
      · have hsum1 : (K' c₁).card + (K' c₂).card + (K' c₃).card = 1 := by omega
        have h1ge : 6 ≤ colWeight4 c3 c₁ := hwb1.1 (by omega)
        have h2ge : 6 ≤ colWeight4 c3 c₂ := hwb2.1 (by omega)
        have h3ge : 6 ≤ colWeight4 c3 c₃ := hwb3.1 (by omega)
        by_cases hk1 : (K' c₁).card = 1
        · have := hwb2.2.1 (by omega); have := hwb3.2.1 (by omega); omega
        · by_cases hk2 : (K' c₂).card = 1
          · have := hwb1.2.1 (by omega); have := hwb3.2.1 (by omega); omega
          · have := hwb1.2.1 (by omega); have := hwb2.2.1 (by omega); omega
  -- =========================================================================
  -- STEP B: Prove Top9 = {v | resDeg N v = 9} induces a forest in R!
  -- =========================================================================
  have hforest9 : ∀ B : Finset (Fin 13),
      B ⊆ Finset.univ.filter (fun v => 4 + resDeg N v = 13) →
      B.Nonempty →
      ∃ x ∈ B, (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
        fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
    intro B hBsub hBne
    by_contra hno_leaf
    push Not at hno_leaf
    let R := (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N
    have hdegB_ge2 : ∀ x ∈ B, 2 ≤ (B.filter fun y => y ≠ x ∧ ({x, y} : Finset (Fin 13)) ∈ R).card := by
      intro x hxB
      have hge := hno_leaf x hxB
      let E_x := R.filter fun e => x ∈ e ∧ e ⊆ B
      have hother_ex : ∀ e ∈ E_x, ∃ y : Fin 13, e = {x, y} ∧ y ≠ x ∧ y ∈ B := by
        intro e he
        obtain ⟨heR, hxe, heB⟩ := Finset.mem_filter.mp he
        have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp heR).1).2
        have her1 : (e.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxe, he2]
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp her1
        have hy_er : y ∈ e.erase x := hy_eq ▸ Finset.mem_singleton_self y
        obtain ⟨hyx, hye⟩ := Finset.mem_erase.mp hy_er
        refine ⟨y, ?_, hyx, heB hye⟩
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hzx : z = x
        · subst hzx; simp [hxe]
        · have : z ∈ e ↔ z ∈ e.erase x := (Finset.mem_erase.trans (and_iff_right hzx)).symm
          rw [this, hy_eq, Finset.mem_singleton]; simp [hzx]
      have hge2 : 2 ≤ E_x.card := by dsimp only [E_x, R]; omega
      refine le_trans hge2 (Finset.card_le_card_of_injOn
        (fun e => if h : e ∈ E_x then Classical.choose (hother_ex e h) else x) ?_ ?_)
      · intro e he
        have he' : e ∈ E_x := Finset.mem_coe.mp he
        dsimp only
        rw [dif_pos he']
        have hs := Classical.choose_spec (hother_ex e he')
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hs.2.2, hs.2.1, hs.1 ▸ (Finset.mem_filter.mp he').1⟩)
      · intro e₁ h1 e₂ h2 heq
        have h1' : e₁ ∈ E_x := Finset.mem_coe.mp h1
        have h2' : e₂ ∈ E_x := Finset.mem_coe.mp h2
        dsimp only at heq
        rw [dif_pos h1', dif_pos h2'] at heq
        have hs1 := Classical.choose_spec (hother_ex e₁ h1')
        have hs2 := Classical.choose_spec (hother_ex e₂ h2')
        rw [hs1.1, hs2.1, heq]
    -- Free colors of any vertex v
    let Free (v : Fin 13) : Finset (Fin 4) := Finset.univ.filter fun c => v ∉ V c ∧ ∀ e ∈ N c, v ∉ e
    have hB_res9 : ∀ v ∈ B, resDeg N v = 9 := fun v hv => by
      have := (Finset.mem_filter.mp (hBsub hv)).2; omega
    -- Every v ∈ B has |Free v| ≥ 2 (if deg_L2=9 & m=0 then 3; if deg_L2=10 & m=1 then 2)
    have hFree_ge2 : ∀ v ∈ B, 2 ≤ (Free v).card := by
      intro v hvB
      have hres9 := hB_res9 v hvB
      have hrem := E19H4Analytic.card_removed_eq N v hNsub hNmatch hNdisj
      have h10 := E19H4Analytic.deg_L2_le_of_mem_L3 L hsize hlin hcov (hmemW v)
      have hv_L2_ge9 : 9 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by dsimp only [resDeg] at hres9; omega
      have hv_m_le1 : (Finset.univ.filter fun c : Fin 4 => ∃ e ∈ N c, v ∈ e).card ≤ 1 := by
        dsimp only [resDeg] at hres9; omega
      obtain ⟨bv, hbvL3, hvbv, hbv_uniq⟩ := deg_L2_eq_nine_unique L hsize hlin hcov (hmemW v) hv_L2_ge9
      let cv : Fin 4 := c3 ⟨bv, hbvL3⟩
      let Used := insert cv (Finset.univ.filter fun c : Fin 4 => ∃ e ∈ N c, v ∈ e)
      have hUsed_le2 : Used.card ≤ 2 := (Finset.card_insert_le _ _).trans (by omega)
      have hcompl_sub : Finset.univ \ Used ⊆ Free v := by
        intro c hc
        have hc_not := (Finset.mem_sdiff.mp hc).2
        simp only [Used, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists, not_and] at hc_not
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hc_not.2⟩
        intro hvVc
        obtain ⟨_, A, hAc, hvA⟩ := Finset.mem_filter.mp hvVc
        exact hc_not.1 (hAc.symm.trans (congrArg c3 (Subtype.ext (hbv_uniq A.1 A.2 hvA))))
      have h1 := Finset.card_le_card hcompl_sub
      rw [E19H4Analytic.card_sdiff_eq_sub_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at h1
      omega
    -- Any R-edge {x, y} inside B forces Disjoint (Free x) (Free y), hence |Free x| = |Free y| = 2 and Free y = (Free x)ᶜ
    have hedge_free : ∀ x ∈ B, ∀ y ∈ B, y ≠ x → ({x, y} : Finset (Fin 13)) ∈ R →
        Disjoint (Free x) (Free y) ∧ (Free x).card = 2 ∧ (Free y).card = 2 ∧ Free y = (Free x)ᶜ := by
      intro x hxB y hyB hyx hxyR
      have hdisj : Disjoint (Free x) (Free y) := by
        rw [Finset.disjoint_left]; intro c hcx hcy
        have hxF := (Finset.mem_filter.mp hcx).2
        have hyF := (Finset.mem_filter.mp hcy).2
        obtain ⟨hL2, hnotU⟩ := Finset.mem_sdiff.mp hxyR
        obtain ⟨hL, h2⟩ := Finset.mem_filter.mp hL2
        refine hno_add c {x, y} hL h2 ?_ hnotU ?_
        · rw [Finset.disjoint_left]; intro z hz hzV
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl; exact hxF.1 hzV; exact hyF.1 hzV
        · intro a ha; rw [Finset.disjoint_left]; intro z hz hza
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl; exact hxF.2 a ha hza; exact hyF.2 a ha hza
      have hx2 := hFree_ge2 x hxB
      have hy2 := hFree_ge2 y hyB
      have hu4 : (Free x ∪ Free y).card ≤ 4 := (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
      rw [Finset.card_union_of_disjoint hdisj] at hu4
      have hxeq2 : (Free x).card = 2 := by omega
      have hyeq2 : (Free y).card = 2 := by omega
      have hcompl : Free y = (Free x)ᶜ := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro c hc; exact Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj hc)
        · rw [Finset.card_compl, Fintype.card_fin, hxeq2, hyeq2]
      exact ⟨hdisj, hxeq2, hyeq2, hcompl⟩
    -- Every v ∈ B has a neighbor in B, so |Free v| = 2, deg_L2(v) = 10, m(v) = 1!
    have hB_struct : ∀ v ∈ B, (Free v).card = 2 ∧
        ∃ (b : Finset (Fin 13)) (hbL3 : b ∈ L3), v ∈ b ∧ b.card = 3 ∧ (∀ a ∈ L3, v ∈ a → a = b) ∧
          (∀ w : Fin 13, w ∉ b → ({v, w} : Finset (Fin 13)) ∈ L.filter (fun e => e.card = 2)) ∧
          ∃ (m : Fin 4) (p : Fin 13), m ≠ c3 ⟨b, hbL3⟩ ∧ ({v, p} : Finset (Fin 13)) ∈ N m ∧
            (∀ c : Fin 4, ∀ e ∈ N c, v ∈ e → c = m ∧ e = {v, p}) ∧
            (Free v)ᶜ = {c3 ⟨b, hbL3⟩, m} := by
      intro v hvB
      have hpos_v : 0 < (B.filter fun y => y ≠ v ∧ ({v, y} : Finset (Fin 13)) ∈ R).card := by
        have := hdegB_ge2 v hvB; omega
      obtain ⟨y, hyf⟩ := Finset.card_pos.mp hpos_v
      obtain ⟨hyB, hyv, hvyR⟩ := Finset.mem_filter.mp hyf
      have hfeq2 : (Free v).card = 2 := (hedge_free v hvB y hyB hyv hvyR).2.1
      have hres9 := hB_res9 v hvB
      have hrem := E19H4Analytic.card_removed_eq N v hNsub hNmatch hNdisj
      have h10 := E19H4Analytic.deg_L2_le_of_mem_L3 L hsize hlin hcov (hmemW v)
      have hv_L2_ge9 : 9 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by dsimp only [resDeg] at hres9; omega
      obtain ⟨bv, hbvL3, hvbv, hbv_uniq⟩ := deg_L2_eq_nine_unique L hsize hlin hcov (hmemW v) hv_L2_ge9
      -- Must have m(v) = 1 (if m(v) = 0 then |Free v| = 3 > 2!)
      have hm1 : (Finset.univ.filter fun c : Fin 4 => ∃ e ∈ N c, v ∈ e).card = 1 := by
        by_contra hne1
        have hm0 : (Finset.univ.filter fun c : Fin 4 => ∃ e ∈ N c, v ∈ e).card = 0 := by
          dsimp only [resDeg] at hres9; omega
        have hunm : ∀ c : Fin 4, ∀ e ∈ N c, v ∉ e := fun c e he hve => by
          have : 1 ≤ (Finset.univ.filter fun c' : Fin 4 => ∃ e ∈ N c', v ∈ e).card :=
            Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hve⟩⟩
          omega
        have hsub : Finset.univ.erase (c3 ⟨bv, hbvL3⟩) ⊆ Free v := by
          intro c hc
          have hne : c ≠ c3 ⟨bv, hbvL3⟩ := (Finset.mem_erase.mp hc).1
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hunm c⟩
          intro hvV; obtain ⟨_, A, hAc, hvA⟩ := Finset.mem_filter.mp hvV
          exact hne (hAc.symm.trans (congrArg c3 (Subtype.ext (hbv_uniq A.1 A.2 hvA))))
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
        omega
      have hv_L2_ge10 : 10 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by dsimp only [resDeg] at hres9; omega
      obtain ⟨b₀, hb₀L3, hvb₀, hb₀3, hb₀_uniq, hv_L2⟩ := deg_L2_eq_ten_iff L hsize hlin hcov (hmemW v) hv_L2_ge10
      obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hm1
      have hm_in : m ∈ Finset.univ.filter (fun c : Fin 4 => ∃ e ∈ N c, v ∈ e) :=
        hm_eq ▸ Finset.mem_singleton_self m
      obtain ⟨e₀, he₀Nm, hve₀⟩ := (Finset.mem_filter.mp hm_in).2
      obtain ⟨u₁, u₂, _, rfl⟩ := Finset.card_eq_two.mp (hN.1 m e₀ he₀Nm).2.1
      have he₀_pair : ∃ p : Fin 13, ({u₁, u₂} : Finset (Fin 13)) = {v, p} := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hve₀
        rcases hve₀ with h | h
        · exact ⟨u₂, h ▸ rfl⟩
        · exact ⟨u₁, h ▸ Finset.pair_comm u₁ u₂⟩
      obtain ⟨p, hpeq⟩ := he₀_pair
      rw [hpeq] at he₀Nm
      have hm_ne_cb : m ≠ c3 ⟨b₀, hb₀L3⟩ := by
        intro hEq
        exact Finset.disjoint_left.mp (hN.1 m _ he₀Nm).2.2 (Finset.mem_insert_self v {p})
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b₀, hb₀L3⟩, hEq.symm, hvb₀⟩)
      have hm_uniq : ∀ c : Fin 4, ∀ e ∈ N c, v ∈ e → c = m ∧ e = {v, p} := by
        intro c e he hve
        have hc_in : c ∈ Finset.univ.filter (fun c' : Fin 4 => ∃ a ∈ N c', v ∈ a) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hve⟩
        rw [hm_eq, Finset.mem_singleton] at hc_in
        subst hc_in
        refine ⟨rfl, ?_⟩
        by_contra hne
        exact Finset.disjoint_left.mp (hNmatch c e he {v, p} he₀Nm hne) hve (Finset.mem_insert_self v {p})
      have hcompl_eq : (Free v)ᶜ = {c3 ⟨b₀, hb₀L3⟩, m} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rw [Finset.mem_compl]; intro hfree
          have hf := (Finset.mem_filter.mp hfree).2
          rcases hc with rfl | rfl
          · exact hf.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b₀, hb₀L3⟩, rfl, hvb₀⟩)
          · exact hf.2 {v, p} he₀Nm (Finset.mem_insert_self v {p})
        · rw [Finset.card_compl, Fintype.card_fin, hfeq2, Finset.card_pair hm_ne_cb.symm]
      exact ⟨hfeq2, b₀, hb₀L3, hvb₀, hb₀3, hb₀_uniq, hv_L2, m, p, hm_ne_cb, he₀Nm, hm_uniq, hcompl_eq⟩
    -- Pair collapse + color-span lower bound: any two distinct a₁, a₂ ∈ B with Free a₁ = Free a₂
    -- force 9 ≤ (V c).card for EVERY c ∈ Free a₁!
    have hVc_ge9_of_same_free : ∀ a₁ ∈ B, ∀ a₂ ∈ B, a₁ ≠ a₂ → Free a₁ = Free a₂ →
        ∀ c ∈ Free a₁, 9 ≤ (V c).card := by
      intro a₁ ha1B a₂ ha2B ha12 hfree12 c hcF
      obtain ⟨_, b₁, hb1L3, ha1b1, hb13, hb1_uniq, ha1_L2, m₁, p₁, hm1c, ha1p1, hm1_uniq, hcomp1⟩ := hB_struct a₁ ha1B
      obtain ⟨_, b₂, hb2L3, ha2b2, hb23, hb2_uniq, ha2_L2, m₂, p₂, hm2c, ha2p2, hm2_uniq, hcomp2⟩ := hB_struct a₂ ha2B
      -- Step 1: Prove a₁ and a₂ lie in the SAME triple (b₁ = b₂)
      have ha2_in_b1 : a₂ ∈ b₁ := by
        by_contra ha2_not_b1
        have ha12_L2 := ha1_L2 a₂ ha2_not_b1
        -- {a₁, a₂} cannot be in R (else add to N c)
        have ha12_inU : ({a₁, a₂} : Finset (Fin 13)) ∈ Finset.univ.biUnion N := by
          by_contra hnotU
          have hf1 := (Finset.mem_filter.mp hcF).2
          have hf2 := (Finset.mem_filter.mp (hfree12 ▸ hcF)).2
          refine hno_add c {a₁, a₂} (Finset.mem_filter.mp ha12_L2).1 (Finset.mem_filter.mp ha12_L2).2 ?_ hnotU ?_
          · rw [Finset.disjoint_left]; intro z hz hzV
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact hf1.1 hzV; exact hf2.1 hzV
          · intro e he; rw [Finset.disjoint_left]; intro z hz hze
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact hf1.2 e he hze; exact hf2.2 e he hze
        -- So {a₁, a₂} ∈ N m₁! Get distinct neighbors y₁ of a₁ and y₂ of a₂ in B -> length-3 augmenting path in N m₁!
        obtain ⟨c', _, hc'⟩ := Finset.mem_biUnion.mp ha12_inU
        have hcm1 := (hm1_uniq c' {a₁, a₂} hc' (Finset.mem_insert_self a₁ {a₂})).1
        rw [hcm1] at hc'
        have hpos_a1 : 0 < (B.filter fun y => y ≠ a₁ ∧ ({a₁, y} : Finset (Fin 13)) ∈ R).card := by
          have := hdegB_ge2 a₁ ha1B; omega
        obtain ⟨y₁, hy1f⟩ := Finset.card_pos.mp hpos_a1
        obtain ⟨hy1B, hy1a1, ha1y1R⟩ := Finset.mem_filter.mp hy1f
        have hdeg_a2 := hdegB_ge2 a₂ ha2B
        have hex_y2 : ∃ y₂ ∈ B, y₂ ≠ a₂ ∧ ({a₂, y₂} : Finset (Fin 13)) ∈ R ∧ y₂ ≠ y₁ := by
          let S2 := B.filter fun y => y ≠ a₂ ∧ ({a₂, y} : Finset (Fin 13)) ∈ R
          have hS2_ge2 : 2 ≤ S2.card := hdeg_a2
          have hpos : 0 < (S2.erase y₁).card := by
            have hle : S2.card - 1 ≤ (S2.erase y₁).card := by
              by_cases h : y₁ ∈ S2
              · rw [Finset.card_erase_of_mem h]
              · rw [Finset.erase_eq_of_notMem h]; omega
            omega
          obtain ⟨y₂, hy2⟩ := Finset.card_pos.mp hpos
          obtain ⟨hy21, hy2S⟩ := Finset.mem_erase.mp hy2
          obtain ⟨hy2B, hy2a2, ha2y2R⟩ := Finset.mem_filter.mp hy2S
          exact ⟨y₂, hy2B, hy2a2, ha2y2R, hy21⟩
        obtain ⟨y₂, hy2B, hy2a2, ha2y2R, hy21⟩ := hex_y2
        have hFy1 : Free y₁ = (Free a₁)ᶜ := (hedge_free a₁ ha1B y₁ hy1B hy1a1 ha1y1R).2.2.2
        have hFy2 : Free y₂ = (Free a₁)ᶜ := by
          rw [hfree12]; exact (hedge_free a₂ ha2B y₂ hy2B hy2a2 ha2y2R).2.2.2
        have hm1_in_comp : m₁ ∈ (Free a₁)ᶜ := hcomp1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self m₁)
        have hy1_in_F : m₁ ∈ Free y₁ := hFy1.symm ▸ hm1_in_comp
        have hy1_free : y₁ ∉ V m₁ ∧ ∀ e ∈ N m₁, y₁ ∉ e := by
          dsimp only [Free] at hy1_in_F; exact (Finset.mem_filter.mp hy1_in_F).2
        have hy2_in_F : m₁ ∈ Free y₂ := hFy2.symm ▸ hm1_in_comp
        have hy2_free : y₂ ∉ V m₁ ∧ ∀ e ∈ N m₁, y₂ ∉ e := by
          dsimp only [Free] at hy2_in_F; exact (Finset.mem_filter.mp hy2_in_F).2
        have hne_cross : ∀ x ∈ ({a₁, a₂} : Finset (Fin 13)), ∀ y ∈ ({y₁, y₂} : Finset (Fin 13)), y ≠ x := by
          intro x hx y hy hEq; subst hEq
          have hFx : Free y = Free a₁ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; rfl; exact hfree12.symm
          have hFy : Free y = (Free a₁)ᶜ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl; exact hFy1; exact hFy2
          have : m₁ ∈ Free a₁ := hFx ▸ hFy.symm ▸ hm1_in_comp
          exact (Finset.mem_compl.mp hm1_in_comp) this
        have hy1a2 : y₁ ≠ a₂ := hne_cross a₂ (by simp) y₁ (by simp)
        have hy2a1 : y₂ ≠ a₁ := hne_cross a₁ (by simp) y₂ (by simp)
        have hcomm1 : ({y₁, a₁} : Finset (Fin 13)) = {a₁, y₁} := Finset.pair_comm y₁ a₁
        have hcomm2 : ({y₂, a₂} : Finset (Fin 13)) = {a₂, y₂} := Finset.pair_comm y₂ a₂
        exact hno_aug3 m₁ y₁ y₂ a₁ a₂ hy21.symm ha12 hy1a1 hy1a2 hy2a1 hy2a2 hc'
          hy1_free.1 hy2_free.1 hy1_free.2 hy2_free.2
          (hcomm1 ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha1y1R).1).1)
          (hcomm2 ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha2y2R).1).1)
          (hcomm1 ▸ (Finset.mem_sdiff.mp ha1y1R).2)
          (hcomm2 ▸ (Finset.mem_sdiff.mp ha2y2R).2)
      have hb_eq : b₂ = b₁ := (hb2_uniq b₁ hb1L3 ha2_in_b1).symm
      -- Since b₁ = b₂ and (Free a₁)ᶜ = (Free a₂)ᶜ, we have m₁ = m₂, hence p₁ ≠ p₂!
      have hm_eq : m₁ = m₂ := by
        have hcb : c3 ⟨b₁, hb1L3⟩ = c3 ⟨b₂, hb2L3⟩ := congrArg c3 (Subtype.ext hb_eq.symm)
        have hset : ({c3 ⟨b₁, hb1L3⟩, m₁} : Finset (Fin 4)) = {c3 ⟨b₂, hb2L3⟩, m₂} := by
          rw [← hcomp1, ← hcomp2, hfree12]
        rw [← hcb] at hset
        have hm1_in : m₁ ∈ ({c3 ⟨b₁, hb1L3⟩, m₂} : Finset (Fin 4)) :=
          hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self m₁)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1_in
        exact hm1_in.resolve_left hm1c
      subst hm_eq
      have hp12 : p₁ ≠ p₂ := by
        intro hEq; subst hEq
        have heq_edges : ({a₁, p₁} : Finset (Fin 13)) = {a₂, p₁} := by
          by_contra hne
          exact Finset.disjoint_left.mp (hNmatch m₁ _ ha1p1 _ ha2p2 hne)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁))
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁))
        have ha1_in : a₁ ∈ ({a₂, p₁} : Finset (Fin 13)) := heq_edges ▸ Finset.mem_insert_self a₁ {p₁}
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha1_in
        rcases ha1_in with h | rfl
        · exact ha12 h
        · have h2 := (hN.1 m₁ {a₁, a₁} ha1p1).2.1; simp at h2
      -- Step 2: Every w ∈ (univ \ V c) \ b₁ must be matched in N c to the unique third point of b₁ \ {a₁, a₂}!
      have hf1 := (Finset.mem_filter.mp hcF).2
      have hf2 := (Finset.mem_filter.mp (hfree12 ▸ hcF)).2
      have hnotU_a1 : ∀ w : Fin 13, w ∉ b₁ → w ≠ p₁ → ({a₁, w} : Finset (Fin 13)) ∉ Finset.univ.biUnion N := by
        intro w _ hwp hU
        obtain ⟨c', _, hc'⟩ := Finset.mem_biUnion.mp hU
        have heq := (hm1_uniq c' {a₁, w} hc' (Finset.mem_insert_self a₁ {w})).2
        have hw_in : w ∈ ({a₁, p₁} : Finset (Fin 13)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with rfl | h
        · exact ‹w ∉ b₁› ha1b1
        · exact hwp h
      have hnotU_a2 : ∀ w : Fin 13, w ∉ b₁ → w ≠ p₂ → ({a₂, w} : Finset (Fin 13)) ∉ Finset.univ.biUnion N := by
        intro w hwb hwp hU
        obtain ⟨c', _, hc'⟩ := Finset.mem_biUnion.mp hU
        have heq := (hm2_uniq c' {a₂, w} hc' (Finset.mem_insert_self a₂ {w})).2
        have hw_in : w ∈ ({a₂, p₂} : Finset (Fin 13)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with rfl | h
        · exact hwb ha2_in_b1
        · exact hwp h
      let B3 := (b₁.erase a₁).erase a₂
      have hB3_card : B3.card = 1 := by
        dsimp only [B3]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha12.symm, ha2_in_b1⟩),
          Finset.card_erase_of_mem ha1b1, hb13]
      have hw_to_B3 : ∀ w : Fin 13, w ∉ V c → w ∉ b₁ →
          ∃ z ∈ B3, ({w, z} : Finset (Fin 13)) ∈ N c := by
        intro w hwV hwb1
        -- w must be matched in N c
        have hw_m : ∃ e ∈ N c, w ∈ e := by
          by_contra hw_unm; push Not at hw_unm
          by_cases hwp1 : w ≠ p₁
          · have hL2 := ha1_L2 w hwb1
            refine hno_add c {a₁, w} (Finset.mem_filter.mp hL2).1 (Finset.mem_filter.mp hL2).2 ?_ (hnotU_a1 w hwb1 hwp1) ?_
            · rw [Finset.disjoint_left]; intro z hz hzV
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl; exact hf1.1 hzV; exact hwV hzV
            · intro e he; rw [Finset.disjoint_left]; intro z hz hze
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl; exact hf1.2 e he hze; exact hw_unm e he hze
          · push Not at hwp1
            have hwp2 : w ≠ p₂ := fun h => hp12 (hwp1.symm.trans h)
            have hL2 := ha2_L2 w (hb_eq.symm ▸ hwb1)
            refine hno_add c {a₂, w} (Finset.mem_filter.mp hL2).1 (Finset.mem_filter.mp hL2).2 ?_ (hnotU_a2 w hwb1 hwp2) ?_
            · rw [Finset.disjoint_left]; intro z hz hzV
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl; exact hf2.1 hzV; exact hwV hzV
            · intro e he; rw [Finset.disjoint_left]; intro z hz hze
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl; exact hf2.2 e he hze; exact hw_unm e he hze
        obtain ⟨e, heNc, hwe⟩ := hw_m
        obtain ⟨u₁, u₂, _, rfl⟩ := Finset.card_eq_two.mp (hN.1 c e heNc).2.1
        have he_pair : ∃ z : Fin 13, ({u₁, u₂} : Finset (Fin 13)) = {w, z} := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwe
          rcases hwe with h | h; exact ⟨u₂, h ▸ rfl⟩; exact ⟨u₁, h ▸ Finset.pair_comm u₁ u₂⟩
        obtain ⟨z, hzeq⟩ := he_pair
        rw [hzeq] at heNc
        have hwz_ne : w ≠ z := by
          have h2 := (hN.1 c {w, z} heNc).2.1
          intro h; subst h; simp at h2
        -- z MUST be in b₁ (otherwise length-3 augmenting path with a₁, a₂ in N c!)
        have hz_in_b1 : z ∈ b₁ := by
          by_contra hzb1
          have ha1w : a₁ ≠ w := fun h => hwb1 (h ▸ ha1b1)
          have ha1z : a₁ ≠ z := fun h => hzb1 (h ▸ ha1b1)
          have ha2w : a₂ ≠ w := fun h => hwb1 (h ▸ ha2_in_b1)
          have ha2z : a₂ ≠ z := fun h => hzb1 (h ▸ ha2_in_b1)
          by_cases hcase1 : w ≠ p₁ ∧ z ≠ p₂
          · exact hno_aug3 c a₁ a₂ w z ha12 hwz_ne ha1w ha1z ha2w ha2z heNc
              hf1.1 hf2.1 hf1.2 hf2.2
              (Finset.mem_filter.mp (ha1_L2 w hwb1)).1
              (Finset.mem_filter.mp (ha2_L2 z (hb_eq.symm ▸ hzb1))).1
              (hnotU_a1 w hwb1 hcase1.1) (hnotU_a2 z hzb1 hcase1.2)
          · have hcase2 : w ≠ p₂ ∧ z ≠ p₁ := by
              by_cases hwp1 : w = p₁
              · exact ⟨fun h => hp12 (hwp1.symm.trans h), fun h => hwz_ne (hwp1.trans h.symm)⟩
              · have hzp2 : z = p₂ := by by_contra h; exact hcase1 ⟨hwp1, h⟩
                exact ⟨fun h => hwz_ne (h.trans hzp2.symm), fun h => hp12 (h.symm.trans hzp2)⟩
            have hcomm : ({z, w} : Finset (Fin 13)) = {w, z} := Finset.pair_comm z w
            exact hno_aug3 c a₁ a₂ z w ha12 hwz_ne.symm ha1z ha1w ha2z ha2w (hcomm.symm ▸ heNc)
              hf1.1 hf2.1 hf1.2 hf2.2
              (Finset.mem_filter.mp (ha1_L2 z hzb1)).1
              (Finset.mem_filter.mp (ha2_L2 w (hb_eq.symm ▸ hwb1))).1
              (hnotU_a1 z hzb1 hcase2.2) (hnotU_a2 w hwb1 hcase2.1)
        have hza1 : z ≠ a₁ := fun h => hf1.2 {w, z} heNc (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hza2 : z ≠ a₂ := fun h => hf2.2 {w, z} heNc (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        exact ⟨z, Finset.mem_erase.mpr ⟨hza2, Finset.mem_erase.mpr ⟨hza1, hz_in_b1⟩⟩, heNc⟩
      -- Inject ((univ \ V c) \ b₁) into B3 (card 1) -> |(univ \ V c) \ b₁| ≤ 1 -> 9 ≤ |V c|!
      have hcard_le1 : ((Finset.univ \ V c) \ b₁).card ≤ B3.card := by
        refine Finset.card_le_card_of_injOn
          (fun w => if h : w ∉ V c ∧ w ∉ b₁ then Classical.choose (hw_to_B3 w h.1 h.2) else a₁) ?_ ?_
        · intro w hw
          have h1 : w ∉ V c := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2
          have h2 : w ∉ b₁ := (Finset.mem_sdiff.mp hw).2
          simp only [dif_pos (And.intro h1 h2)]
          exact (Classical.choose_spec (hw_to_B3 w h1 h2)).1
        · intro w₁ hw₁ w₂ hw₂ heq
          have h11 : w₁ ∉ V c := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw₁).1).2
          have h12 : w₁ ∉ b₁ := (Finset.mem_sdiff.mp hw₁).2
          have h21 : w₂ ∉ V c := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw₂).1).2
          have h22 : w₂ ∉ b₁ := (Finset.mem_sdiff.mp hw₂).2
          simp only [dif_pos (And.intro h11 h12), dif_pos (And.intro h21 h22)] at heq
          set z₁ := Classical.choose (hw_to_B3 w₁ h11 h12)
          set z₂ := Classical.choose (hw_to_B3 w₂ h21 h22)
          have hs1 := Classical.choose_spec (hw_to_B3 w₁ h11 h12)
          have hs2 := Classical.choose_spec (hw_to_B3 w₂ h21 h22)
          have hsame : ({w₁, z₁} : Finset (Fin 13)) = {w₂, z₂} := by
            by_contra hne
            exact Finset.disjoint_left.mp (hNmatch c _ hs1.2 _ hs2.2 hne)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self z₁))
              (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂))
          have hw1_in : w₁ ∈ ({w₂, z₂} : Finset (Fin 13)) := hsame ▸ Finset.mem_insert_self w₁ {z₁}
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_in
          rcases hw1_in with h | h
          · exact h
          · exact (h12 (h ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp hs2.1).2).2)).elim
      have hsub : (Finset.univ \ V c) ⊆ ((Finset.univ \ V c) \ b₁) ∪ b₁ := fun z hz => by
        by_cases hzb : z ∈ b₁
        · exact Finset.mem_union_right _ hzb
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzb⟩)
      have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hUc : (Finset.univ \ V c).card = 13 - (V c).card := by
        rw [E19H4Analytic.card_sdiff_eq_sub_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    -- Pick x₁ ∈ B, two neighbors y₁ ≠ y₂ of x₁ in B, and a neighbor x₂ ≠ x₁ of y₁ in B -> all 4 colors have |V c| ≥ 9!
    obtain ⟨x₁, hx1B⟩ := hBne
    have hgt1_x1 : 1 < (B.filter fun y => y ≠ x₁ ∧ ({x₁, y} : Finset (Fin 13)) ∈ R).card := by
      have := hdegB_ge2 x₁ hx1B; omega
    obtain ⟨y₁, hy1f, y₂, hy2f, hy12⟩ := Finset.one_lt_card.mp hgt1_x1
    obtain ⟨hy1B, hy1x1, hx1y1R⟩ := Finset.mem_filter.mp hy1f
    obtain ⟨hy2B, hy2x1, hx1y2R⟩ := Finset.mem_filter.mp hy2f
    have hex_x2 : ∃ x₂ ∈ B, x₂ ≠ y₁ ∧ ({y₁, x₂} : Finset (Fin 13)) ∈ R ∧ x₂ ≠ x₁ := by
      let S1 := B.filter fun x => x ≠ y₁ ∧ ({y₁, x} : Finset (Fin 13)) ∈ R
      have hS1_ge2 : 2 ≤ S1.card := hdegB_ge2 y₁ hy1B
      have hpos : 0 < (S1.erase x₁).card := by
        have hle : S1.card - 1 ≤ (S1.erase x₁).card := by
          by_cases h : x₁ ∈ S1
          · rw [Finset.card_erase_of_mem h]
          · rw [Finset.erase_eq_of_notMem h]; omega
        omega
      obtain ⟨x₂, hx2⟩ := Finset.card_pos.mp hpos
      obtain ⟨hx21, hx2S⟩ := Finset.mem_erase.mp hx2
      obtain ⟨hx2B, hx2y1, hy1x2R⟩ := Finset.mem_filter.mp hx2S
      exact ⟨x₂, hx2B, hx2y1, hy1x2R, hx21⟩
    obtain ⟨x₂, hx2B, hx2y1, hy1x2R, hx21⟩ := hex_x2
    have hFy1 : Free y₁ = (Free x₁)ᶜ := (hedge_free x₁ hx1B y₁ hy1B hy1x1 hx1y1R).2.2.2
    have hFy2 : Free y₂ = (Free x₁)ᶜ := (hedge_free x₁ hx1B y₂ hy2B hy2x1 hx1y2R).2.2.2
    have hFx2 : Free x₂ = (Free y₁)ᶜ := (hedge_free y₁ hy1B x₂ hx2B hx2y1 hy1x2R).2.2.2
    have hFx12 : Free x₁ = Free x₂ := by rw [hFx2, hFy1, compl_compl]
    have hFy12 : Free y₁ = Free y₂ := hFy1.trans hFy2.symm
    have hall9 : ∀ c : Fin 4, 9 ≤ (V c).card := by
      intro c
      by_cases hc : c ∈ Free x₁
      · exact hVc_ge9_of_same_free x₁ hx1B x₂ hx2B hx21.symm hFx12 c hc
      · exact hVc_ge9_of_same_free y₁ hy1B y₂ hy2B hy12 hFy12 c (hFy1.symm ▸ Finset.mem_compl.mpr hc)
    have h36 : 36 ≤ ∑ c : Fin 4, (V c).card := by
      calc 36 = ∑ _c : Fin 4, 9 := by simp
        _ ≤ ∑ c : Fin 4, (V c).card := Finset.sum_le_sum fun c _ => hall9 c
    have h34 := sum_card_L3_le_34 L hle5 hw23
    have hEq := sum_colSpan4_eq c3 hc3
    dsimp only [V] at h36
    omega
  refine E19H4Core.color_of_match_absorb_fournier L L Subset.rfl hsize 4 c3 N hc3 hNmatch hNL3 ?_ ?_
  · intro v; have := hdeg_le9 v; dsimp only [resDeg] at this; omega
  · exact hforest9

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 L hsize hlin hcov hcore h55 hL3_6 hL3_11 hle5 hW12 hnot3 hc4
  obtain ⟨c3, hc3⟩ := hc4
  have hw23 := weight_budget_le_23 L hsize hlin hcov h55
  let L3 := L.filter fun b => 3 ≤ b.card
  let W := L3.biUnion id
  have hW_le : W.card ≤ 13 := (Finset.card_le_univ W).trans (by rw [Fintype.card_fin])
  by_cases hW13 : W.card = 13
  · exact color_of_four_coloring_w13 L hsize hlin hcov hle5 hw23 hW13 hnot3 c3 hc3
  have hW12eq : W.card = 12 := by dsimp only [W, L3] at hW13 hW_le ⊢; omega
  let Small := Finset.univ.filter fun c : Fin 4 =>
    2 ≤ (W \ ((L3.attach.filter fun A => c3 A = c).biUnion Subtype.val)).card
  let Big := Finset.univ.filter fun c : Fin 4 =>
    (W \ ((L3.attach.filter fun A => c3 A = c).biUnion Subtype.val)).card ≤ 1
  have hpart : Small ∪ Big = Finset.univ := by
    ext c; simp only [Small, Big, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (by omega)
  have hdisj : Disjoint Small Big := by
    rw [Finset.disjoint_left]; intro c h1' h2'
    have := (Finset.mem_filter.mp h1').2; have := (Finset.mem_filter.mp h2').2; omega
  have hsum4 : Small.card + Big.card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ, Fintype.card_fin]
  by_cases h3s : 3 ≤ Small.card
  · obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq h3s
    obtain ⟨c₁, c₂, c₃, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hT3
    refine h1 L hsize hlin hcov hcore h55 hL3_6 hL3_11 hle5 hW12eq hw23 hnot3
      ⟨c3, hc3, c₁, c₂, c₃, h12, h13, h23, fun c hc => ?_⟩
    have hcT : c ∈ T := by rw [hTeq]; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hc
    exact (Finset.mem_filter.mp (hTS hcT)).2
  · have h2b : 1 < Big.card := by omega
    obtain ⟨c₀, hc0B, c₁, hc1B, h01⟩ := Finset.one_lt_card.mp h2b
    refine h2 L hsize hlin hcov hcore h55 hL3_6 hL3_11 hle5 hW12eq hw23 hnot3
      ⟨c3, hc3, c₀, c₁, h01, fun c hc => ?_⟩
    rcases hc with rfl | rfl
    · exact (Finset.mem_filter.mp hc0B).2
    · exact (Finset.mem_filter.mp hc1B).2

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
