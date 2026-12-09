import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H2.R1` (`n = 13`, `χ'(L₃) = 5`)

Analytically proves and closes inside `main`:
1. Exact pair-weight budget `∑_{b ∈ L₃} (C(|b|, 2) - 1) ≤ 23` and sharp color-class weight lower bounds
   (`|V c| ≥ 8 → w(c) ≥ 6`, `|V c| ≥ 10 → w(c) ≥ 8`).
2. Sharp vertex-degree bound `deg_{L₃}(v) ≤ 5` unconditionally for every `v : Fin 13` (on both
   `|⋃ L₃| = 12` and `|⋃ L₃| = 13`, since any `6` blocks through `v` cannot be `5`-colored).
3. Nonempty `4`-core extraction `C ⊆ L₃` (`5 ≤ |C|`, every `b ∈ C` meets at least `4` other
   blocks of `C`) from `¬ 4-colorable`.
4. Complete analytic closure (`color_of_five_coloring_at_most_one_deg9`) of every `|⋃ L₃| = 13`
   space with `χ'(L₃) = 5` having at most one vertex of `L₂`-degree at least `9` (covering all
   `min deg_{L₃} ≥ 2` spaces and all spaces with at most one isolated triple/quad vertex):
   constructs a weight-budget seed matching `N₀` reducing the unique high-degree vertex `u₀` to
   residual degree at most `8`, maximizes `totCov N` among extensions of `N₀`, proves via
   `3 + 3 > 5` free-color pigeonhole that `Top8 \ {u₀}` is an independent set, and closes via
   `E19H4Analytic.forest_of_indep_plus_center` and `E19H4Core.color_of_match_absorb_fournier`.

Splits the remaining `χ'(L₃) = 5`, `max deg_{L₃} ≤ 5`, `4`-core, `NoMAF` core into:
- `H1`: `|⋃ L₃| = 12`;
- `H2`: `|⋃ L₃| = 13` with at least two vertices of `L₂`-degree at least `9`.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1

open Finset
open scoped Classical

/-- H1: `χ'(L₃) = 5`, `|⋃ L₃| = 12`, `max deg_{L₃} ≤ 5`, `4`-core, `55 ≤ |L|`, `6 ≤ |L₃| ≤ 11`, `max|b| ≤ 5`, `NoMAF`. -/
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
    (∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ C ⊆ L.filter fun b => 3 ≤ b.card, 5 ≤ C.card ∧
      ∀ b ∈ C, 4 ≤ ((C.erase b).filter fun a => (b ∩ a).Nonempty).card) →
    (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `χ'(L₃) = 5`, `|⋃ L₃| = 13`, at least two vertices with `9 ≤ deg_{L₂}`, `max deg_{L₃} ≤ 5`, `4`-core, `NoMAF`. -/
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
    (∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 13 →
    2 ≤ (Finset.univ.filter fun v : Fin 13 => 9 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ C ⊆ L.filter fun b => 3 ≤ b.card, 5 ≤ C.card ∧
      ∀ b ∈ C, 4 ≤ ((C.erase b).filter fun a => (b ∩ a).Nonempty).card) →
    (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

section Helpers

/- ## Part 1: Pair-Weight Budget, Color-Class Bounds, Degree Bound, and 4-Core -/

private def colSpan5 {L3 : Finset (Finset (Fin 13))} (c3 : ↑L3 → Fin 5) (c : Fin 5) : Finset (Fin 13) :=
  Finset.univ.filter fun x : Fin 13 => ∃ A : ↑L3, c3 A = c ∧ x ∈ A.1

private def colBlocks5 {L3 : Finset (Finset (Fin 13))} (c3 : ↑L3 → Fin 5) (c : Fin 5) :
    Finset (Finset (Fin 13)) :=
  (L3.attach.filter fun A => c3 A = c).image Subtype.val

private def colWeight5 {L3 : Finset (Finset (Fin 13))} (c3 : ↑L3 → Fin 5) (c : Fin 5) : ℕ :=
  ∑ b ∈ colBlocks5 c3 c, (b.card.choose 2 - 1)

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
    have hle := Finset.card_le_card (Finset.subset_inter hpa_sub hpb_sub)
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
    calc ∑ b ∈ L, (b.card.choose 2 - 1) + L.card
        = ∑ b ∈ L, ((b.card.choose 2 - 1) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ b ∈ L, b.card.choose 2 := Finset.sum_congr rfl fun b hb => by
            have := hge1 b hb; omega
  have hfilt_eq : ∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card.choose 2 - 1) =
      ∑ b ∈ L, (b.card.choose 2 - 1) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hnot => ?_
    have h2 := hsize b hb
    have hlt : b.card < 3 := by
      by_contra h; exact hnot (Finset.mem_filter.mpr ⟨hb, by omega⟩)
    have heq2 : b.card = 2 := by omega
    rw [heq2]; decide
  omega

private lemma sum_colWeight5_eq {L3 : Finset (Finset (Fin 13))} (c3 : ↑L3 → Fin 5) :
    ∑ c : Fin 5, colWeight5 c3 c = ∑ b ∈ L3, (b.card.choose 2 - 1) := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5))
      (fun c => colBlocks5 c3 c) := by
    intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨A₂, hA₂, hEq⟩ := Finset.mem_image.mp hb₂
    have hsub : A₁ = A₂ := Subtype.ext hEq.symm
    exact hne ((Finset.mem_filter.mp hA₁).2.symm.trans (hsub ▸ (Finset.mem_filter.mp hA₂).2))
  have hunion : (Finset.univ : Finset (Fin 5)).biUnion (fun c => colBlocks5 c3 c) = L3 := by
    ext b
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, colBlocks5, Finset.mem_image,
      Finset.mem_filter, Finset.mem_attach]
    constructor
    · rintro ⟨_, A, _, rfl⟩; exact A.2
    · intro hb; exact ⟨c3 ⟨b, hb⟩, ⟨b, hb⟩, rfl, rfl⟩
  calc ∑ c : Fin 5, colWeight5 c3 c
      = ∑ b ∈ (Finset.univ : Finset (Fin 5)).biUnion (fun c => colBlocks5 c3 c),
          (b.card.choose 2 - 1) := (Finset.sum_biUnion hdisj).symm
    _ = ∑ b ∈ L3, (b.card.choose 2 - 1) := by rw [hunion]

private lemma colSpan5_card_eq_sum {L3 : Finset (Finset (Fin 13))}
    (c3 : ↑L3 → Fin 5) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 5) :
    (colSpan5 c3 c).card = ∑ b ∈ colBlocks5 c3 c, b.card := by
  have hdisj : Set.PairwiseDisjoint (colBlocks5 c3 c : Set (Finset (Fin 13))) id := by
    intro a ha b hb hab
    change Disjoint a b
    rw [Finset.disjoint_left]
    intro z hza hzb
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hb
    have hAB : A ≠ B := fun h => hab (congrArg Subtype.val h)
    exact hc3 A B hAB ⟨z, Finset.mem_inter.mpr ⟨hza, hzb⟩⟩
      ((Finset.mem_filter.mp hA).2.trans (Finset.mem_filter.mp hB).2.symm)
  have heq : colSpan5 c3 c = (colBlocks5 c3 c).biUnion id := by
    ext x
    simp only [colSpan5, colBlocks5, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, id_eq]
    constructor
    · rintro ⟨A, hAc, hxA⟩; exact ⟨A.1, ⟨A, hAc, rfl⟩, hxA⟩
    · rintro ⟨_, ⟨A, hAc, rfl⟩, hxA⟩; exact ⟨A, hAc, hxA⟩
  rw [heq, Finset.card_biUnion hdisj]
  rfl

private lemma colWeight5_ge_of_card {L : Finset (Finset (Fin 13))}
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 5) :
    (8 ≤ (colSpan5 c3 c).card → 6 ≤ colWeight5 c3 c) ∧
    (10 ≤ (colSpan5 c3 c).card → 8 ≤ colWeight5 c3 c) := by
  let S := colBlocks5 c3 c
  have hcard : (colSpan5 c3 c).card = ∑ b ∈ S, b.card := colSpan5_card_eq_sum c3 hc3 c
  have hwt : colWeight5 c3 c = ∑ b ∈ S, (b.card.choose 2 - 1) := rfl
  have hbound : 2 * (colSpan5 c3 c).card ≤ 3 * colWeight5 c3 c := by
    rw [hcard, hwt, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hb
    have h3 := (Finset.mem_filter.mp A.2).2
    have h5 := hle5 A.1 (Finset.mem_filter.mp A.2).1
    have : A.1.card = 3 ∨ A.1.card = 4 ∨ A.1.card = 5 := by omega
    rcases this with h | h | h <;> rw [h] <;> decide
  have hmod : (colSpan5 c3 c).card % 3 ≠ 0 → 2 * (colSpan5 c3 c).card + 7 ≤ 3 * colWeight5 c3 c := by
    intro hmod
    have hex45 : ∃ b ∈ S, b.card = 4 ∨ b.card = 5 := by
      by_contra hno; push Not at hno
      have hall3 : ∀ b ∈ S, b.card = 3 := fun b hb => by
        obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hb
        have h3 := (Finset.mem_filter.mp A.2).2
        have h5 := hle5 A.1 (Finset.mem_filter.mp A.2).1
        have hne := hno A.1 hb
        omega
      have hdiv : (colSpan5 c3 c).card = 3 * S.card := by
        rw [hcard, Finset.sum_congr rfl hall3, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hdiv] at hmod
      exact hmod (Nat.mul_mod_right 3 S.card)
    obtain ⟨b₀, hb₀S, hb₀45⟩ := hex45
    rw [hcard, hwt, Finset.mul_sum, Finset.mul_sum,
      ← Finset.add_sum_erase S (fun b => 2 * b.card) hb₀S,
      ← Finset.add_sum_erase S (fun b => 3 * (b.card.choose 2 - 1)) hb₀S]
    have hrest : ∑ b ∈ S.erase b₀, 2 * b.card ≤ ∑ b ∈ S.erase b₀, 3 * (b.card.choose 2 - 1) := by
      refine Finset.sum_le_sum fun b hb => ?_
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hb)
      have h3 := (Finset.mem_filter.mp A.2).2
      have h5 := hle5 A.1 (Finset.mem_filter.mp A.2).1
      have : A.1.card = 3 ∨ A.1.card = 4 ∨ A.1.card = 5 := by omega
      rcases this with h | h | h <;> rw [h] <;> decide
    have h0 : 2 * b₀.card + 7 ≤ 3 * (b₀.card.choose 2 - 1) := by
      rcases hb₀45 with h | h <;> rw [h] <;> decide
    omega
  refine ⟨fun h => by omega, fun h => ?_⟩
  by_cases h12 : 12 ≤ (colSpan5 c3 c).card
  · omega
  · have hne0 : (colSpan5 c3 c).card % 3 ≠ 0 := by omega
    have := hmod hne0
    omega

private lemma deg_L3_le_five_of_five_col {L : Finset (Finset (Fin 13))}
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (v : Fin 13) :
    ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5 := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let Sv := L3.filter fun b => v ∈ b
  have hinj : Set.InjOn (fun b => if h : b ∈ L3 then c3 ⟨b, h⟩ else 0) (Sv : Set (Finset (Fin 13))) := by
    intro a ha b hb hEq
    have haL3 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
    have hbL3 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
    have hva := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hvb := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    dsimp only at hEq
    rw [dif_pos haL3, dif_pos hbL3] at hEq
    by_contra hne
    exact hc3 ⟨a, haL3⟩ ⟨b, hbL3⟩ (fun h => hne (congrArg Subtype.val h))
      ⟨v, Finset.mem_inter.mpr ⟨hva, hvb⟩⟩ hEq
  have hle := Finset.card_le_card_of_injOn (fun b => if h : b ∈ L3 then c3 ⟨b, h⟩ else 0)
    (fun _ _ => Finset.mem_univ _) hinj
  rw [Finset.card_univ, Fintype.card_fin] at hle
  exact hle

private lemma exists_four_core (L3 : Finset (Finset (Fin 13)))
    (hnot4 : ¬ ∃ c3 : ↑L3 → Fin 4, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ C ⊆ L3, 5 ≤ C.card ∧
      ∀ b ∈ C, 4 ≤ ((C.erase b).filter fun a => (b ∩ a).Nonempty).card := by
  by_contra hno
  push Not at hno
  have hdeg3 : ∀ S ⊆ L3, S.Nonempty →
      ∃ b ∈ S, ((S.erase b).filter fun a => (b ∩ a).Nonempty).card ≤ 3 := by
    intro S hSL hSne
    by_cases h5 : 5 ≤ S.card
    · obtain ⟨b, hbS, hlt⟩ := hno S hSL h5
      exact ⟨b, hbS, by omega⟩
    · obtain ⟨b, hbS⟩ := hSne
      refine ⟨b, hbS, ?_⟩
      have h1 : ((S.erase b).filter fun a => (b ∩ a).Nonempty).card ≤ (S.erase b).card :=
        Finset.card_filter_le _ _
      rw [Finset.card_erase_of_mem hbS] at h1
      omega
  have hcol : ∀ n : ℕ, ∀ S ⊆ L3, S.card = n →
      ∃ f : ↑S → Fin 4, ∀ A B : ↑S, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B := by
    intro n
    induction n with
    | zero =>
      intro S _ h0
      have hemp : ∀ A : ↑S, False := fun A =>
        Finset.notMem_empty A.1 (Finset.card_eq_zero.mp h0 ▸ A.2)
      exact ⟨fun A => (hemp A).elim, fun A => (hemp A).elim⟩
    | succ k ih =>
      intro S hSL hcard
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨b, hbS, hble3⟩ := hdeg3 S hSL hSne
      have hS'sub : S.erase b ⊆ L3 := (Finset.erase_subset b S).trans hSL
      have hS'card : (S.erase b).card = k := by rw [Finset.card_erase_of_mem hbS]; omega
      obtain ⟨f', hf'⟩ := ih (S.erase b) hS'sub hS'card
      let Nbr := (S.erase b).filter fun a => (b ∩ a).Nonempty
      let used : Finset (Fin 4) := Nbr.attach.image fun A =>
        f' ⟨A.1, (Finset.mem_filter.mp A.2).1⟩
      have hused_le3 : used.card ≤ 3 := by
        calc used.card ≤ Nbr.attach.card := Finset.card_image_le
          _ = Nbr.card := Finset.card_attach
          _ ≤ 3 := hble3
      have hfree_pos : 0 < (Finset.univ \ used).card := by
        rw [E19H4Analytic.card_sdiff_eq_sub_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨cb, hcb⟩ := Finset.card_pos.mp hfree_pos
      have hcb_not : cb ∉ used := (Finset.mem_sdiff.mp hcb).2
      refine ⟨fun A => if h : A.1 = b then cb else f' ⟨A.1, Finset.mem_erase.mpr ⟨h, A.2⟩⟩, ?_⟩
      intro A B hAB hne
      dsimp only
      by_cases hA : A.1 = b
      · by_cases hB : B.1 = b
        · exact (hAB (Subtype.ext (hA.trans hB.symm))).elim
        · rw [dif_pos hA, dif_neg hB]
          intro hEq
          have hB_nbr : B.1 ∈ Nbr := Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hB, B.2⟩, hA ▸ hne⟩
          exact hcb_not (Finset.mem_image.mpr ⟨⟨B.1, hB_nbr⟩, Finset.mem_attach _ _, hEq.symm⟩)
      · by_cases hB : B.1 = b
        · rw [dif_neg hA, dif_pos hB]
          intro hEq
          have hA_nbr : A.1 ∈ Nbr := Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hA, A.2⟩, by
              rw [Finset.inter_comm]; exact hB ▸ hne⟩
          exact hcb_not (Finset.mem_image.mpr ⟨⟨A.1, hA_nbr⟩, Finset.mem_attach _ _, hEq⟩)
        · rw [dif_neg hA, dif_neg hB]
          exact hf' ⟨A.1, Finset.mem_erase.mpr ⟨hA, A.2⟩⟩ ⟨B.1, Finset.mem_erase.mpr ⟨hB, B.2⟩⟩
            (fun h => hAB (Subtype.ext (congrArg (fun x : ↑(S.erase b) => x.1) h))) hne
  exact hnot4 (hcol L3.card L3 Subset.rfl rfl)

/- ## Part 2: Complete Analytic Closure of `|⋃ L₃| = 13` with at Most One Vertex of `deg_{L₂} ≥ 9` -/

private lemma deg_L2_ge9_unique_block (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 13} (hvW : v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hge9 : 9 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card) :
    ∃ b ∈ L.filter (fun b => 3 ≤ b.card), v ∈ b ∧
      (∀ a ∈ L.filter (fun b => 3 ≤ b.card), v ∈ a → a = b) ∧
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).card + b.card = 13) ∧
      (∀ w : Fin 13, w ∉ b → ({v, w} : Finset (Fin 13)) ∈ L ∧ ({v, w} : Finset (Fin 13)).card = 2) := by
  let L3 := L.filter fun b => 3 ≤ b.card
  obtain ⟨b, hbL3, hvb⟩ := Finset.mem_biUnion.mp hvW
  have huniq : ∀ a ∈ L3, v ∈ a → a = b := by
    intro a ha hva
    by_contra hne
    have hle8 := E19H4Analytic.deg_L2_le_of_two_L3 L hsize hlin hcov ha hbL3 hne hva hvb
    omega
  have hS3_eq : L3.filter (fun a => v ∈ a) = {b} := by
    ext a; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨ha, hva⟩ => huniq a ha hva, fun h => h ▸ ⟨hbL3, hvb⟩⟩
  have hsum := E19H4Analytic.deg_L2_add_sum_L3 L hsize hlin hcov v
  rw [← E19H4Analytic.deg_L2_eq] at hsum
  have hsum' : (L.filter fun e => e.card = 2 ∧ v ∈ e).card + (b.card - 1) = 12 := by
    change (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) = 12 at hsum
    rw [hS3_eq, Finset.sum_singleton] at hsum
    exact hsum
  have hb3 := (Finset.mem_filter.mp hbL3).2
  refine ⟨b, hbL3, hvb, huniq, by omega, ?_⟩
  intro w hwb
  have hwv : w ≠ v := fun h => hwb (h ▸ hvb)
  obtain ⟨e, heL, hve, hwe⟩ := hcov v w hwv.symm
  have he2 : e.card = 2 := by
    by_contra hne2
    have hge3 : 3 ≤ e.card := by have := hsize e heL; omega
    have heb : e = b := huniq e (Finset.mem_filter.mpr ⟨heL, hge3⟩) hve
    exact hwb (heb ▸ hwe)
  have he_eq : e = {v, w} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · rw [he2, Finset.card_pair hwv.symm]
  exact ⟨he_eq ▸ heL, Finset.card_pair hwv.symm⟩

private lemma color_of_five_coloring_at_most_one_deg9 {L : Finset (Finset (Fin 13))}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (h55 : 55 ≤ L.card)
    (hw13 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 13)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hhi_le1 : (Finset.univ.filter fun v : Fin 13 =>
      9 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card ≤ 1) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let W := L3.biUnion id
  have hmemW : ∀ v : Fin 13, v ∈ W := by
    have hW_univ : W = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ, Fintype.card_fin]; exact hw13.ge)
    intro v; rw [hW_univ]; exact Finset.mem_univ v
  have hw23 := weight_budget_le_23 L hsize hlin hcov h55
  let V := colSpan5 c3
  let S9 := Finset.univ.filter fun v : Fin 13 => 9 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  -- Pick the unique possible high-degree vertex u₀
  obtain ⟨u₀, hu₀_other⟩ : ∃ u₀ : Fin 13,
      ∀ v : Fin 13, v ≠ u₀ → (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 8 := by
    by_cases hne : S9.Nonempty
    · obtain ⟨u, hu⟩ := hne
      have hS9_eq : S9 = {u} :=
        Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hu) (by simp; exact hhi_le1) |>.symm
      refine ⟨u, fun v hvu => ?_⟩
      by_contra hgt
      have hvS9 : v ∈ S9 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      rw [hS9_eq, Finset.mem_singleton] at hvS9
      exact hvu hvS9
    · refine ⟨0, fun v _ => ?_⟩
      by_contra hgt
      exact hne ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  let Valid (N : Fin 5 → Finset (Finset (Fin 13))) : Prop :=
    (∀ c : Fin 5, ∀ e ∈ N c, e ∈ L ∧ e.card = 2 ∧ Disjoint e (V c)) ∧
    (∀ c : Fin 5, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ c₁ c₂ : Fin 5, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂))
  let resDeg (N : Fin 5 → Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
    ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card
  -- Step 1: Build a valid seed matching N₀ with resDeg N₀ u₀ ≤ 8!
  have hseed : ∃ N₀ : Fin 5 → Finset (Finset (Fin 13)), Valid N₀ ∧ resDeg N₀ u₀ ≤ 8 := by
    by_cases hle8 : (L.filter fun e => e.card = 2 ∧ u₀ ∈ e).card ≤ 8
    · refine ⟨fun _ => ∅, ⟨fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ _ => Finset.disjoint_empty_left _⟩, ?_⟩
      exact (E19H4Analytic.card_sdiff_le_self _ _).trans hle8
    · have hge9 : 9 ≤ (L.filter fun e => e.card = 2 ∧ u₀ ∈ e).card := by omega
      have hle10 := E19H4Analytic.deg_L2_le_of_mem_L3 L hsize hlin hcov (hmemW u₀)
      obtain ⟨b₀, hb₀L3, hu₀b₀, hb₀_uniq, hdeg_add, hpair_out⟩ :=
        deg_L2_ge9_unique_block L hsize hlin hcov (hmemW u₀) hge9
      let c₀ : Fin 5 := c3 ⟨b₀, hb₀L3⟩
      have hu₀_notV : ∀ c : Fin 5, c ≠ c₀ → u₀ ∉ V c := by
        intro c hc huV
        obtain ⟨_, A, hAc, huA⟩ := Finset.mem_filter.mp huV
        exact hc (hAc.symm.trans (congrArg c3 (Subtype.ext (hb₀_uniq A.1 A.2 huA))))
      have hb₀_in_col : b₀ ∈ colBlocks5 c3 c₀ :=
        Finset.mem_image.mpr ⟨⟨b₀, hb₀L3⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩
      have hwt_c₀ : b₀.card.choose 2 - 1 ≤ colWeight5 c3 c₀ :=
        Finset.single_le_sum (f := fun b : Finset (Fin 13) => b.card.choose 2 - 1)
          (fun _ _ => Nat.zero_le _) hb₀_in_col
      have hsum_wt : colWeight5 c3 c₀ + ∑ c ∈ Finset.univ.erase c₀, colWeight5 c3 c ≤ 23 := by
        rw [Finset.add_sum_erase Finset.univ (colWeight5 c3) (Finset.mem_univ c₀), sum_colWeight5_eq]
        exact hw23
      have her4 : (Finset.univ.erase c₀ : Finset (Fin 5)).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_fin]
      -- Helper: bound |V c| from |(univ \ b₀) \ V c|
      have hVc_from_miss : ∀ c : Fin 5,
          13 - b₀.card ≤ (V c).card + ((Finset.univ \ b₀) \ V c).card := by
        intro c
        have hsub : Finset.univ \ b₀ ⊆ ((Finset.univ \ b₀) \ V c) ∪ V c := fun z hz => by
          by_cases hzV : z ∈ V c
          · exact Finset.mem_union_right _ hzV
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzV⟩)
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [E19H4Analytic.card_sdiff_eq_sub_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin] at hc
        omega
      by_cases hdeg9 : (L.filter fun e => e.card = 2 ∧ u₀ ∈ e).card = 9
      · -- b₀.card = 4, w(c₀) ≥ 5 -> ∃ c₁ ≠ c₀ and w₁ ∉ b₀, w₁ ∉ V c₁
        have hb₀4 : b₀.card = 4 := by omega
        have hwc0_ge5 : 5 ≤ colWeight5 c3 c₀ := by
          have h42 : Nat.choose 4 2 = 6 := by decide
          rw [hb₀4, h42] at hwt_c₀; exact hwt_c₀
        have hex_c1 : ∃ c₁ ∈ Finset.univ.erase c₀, ((Finset.univ \ b₀) \ V c₁).Nonempty := by
          by_contra hno; push Not at hno
          have hall6 : ∀ c ∈ Finset.univ.erase c₀, 6 ≤ colWeight5 c3 c := fun c hc => by
            have h0 : ((Finset.univ \ b₀) \ V c).card = 0 := Finset.card_eq_zero.mpr (hno c hc)
            have h9 := hVc_from_miss c
            exact (colWeight5_ge_of_card hle5 c3 hc3 c).1 (by change 8 ≤ (V c).card; omega)
          have h24 : 24 ≤ ∑ c ∈ Finset.univ.erase c₀, colWeight5 c3 c := by
            calc 24 = ∑ _c ∈ Finset.univ.erase c₀, 6 := by
                    rw [Finset.sum_const, smul_eq_mul, her4]
              _ ≤ ∑ c ∈ Finset.univ.erase c₀, colWeight5 c3 c := Finset.sum_le_sum hall6
          omega
        obtain ⟨c₁, hc1_er, w₁, hw₁⟩ := hex_c1
        have hc10 : c₁ ≠ c₀ := (Finset.mem_erase.mp hc1_er).1
        have hw1_notb₀ : w₁ ∉ b₀ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw₁).1).2
        have hw1_notVc1 : w₁ ∉ V c₁ := (Finset.mem_sdiff.mp hw₁).2
        have hp1 := hpair_out w₁ hw1_notb₀
        let N₀ : Fin 5 → Finset (Finset (Fin 13)) := fun c => if c = c₁ then {{u₀, w₁}} else ∅
        have hV0 : Valid N₀ := by
          refine ⟨?_, ?_, ?_⟩
          · intro c e he; dsimp only [N₀] at he
            split_ifs at he with hcc
            · subst hcc; rw [Finset.mem_singleton] at he; subst he
              refine ⟨hp1.1, hp1.2, Finset.disjoint_left.mpr fun z hz hzV => ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact hu₀_notV c hc10 hzV
              · exact hw1_notVc1 hzV
            · exact (Finset.notMem_empty _ he).elim
          · intro c e₁ h₁ e₂ h₂ hne; dsimp only [N₀] at h₁ h₂
            split_ifs at h₁ h₂ with hcc
            · rw [Finset.mem_singleton] at h₁ h₂; exact (hne (h₁.trans h₂.symm)).elim
            · exact (Finset.notMem_empty _ h₁).elim
          · intro c₁' c₂' hne; rw [Finset.disjoint_left]; intro e h₁ h₂
            dsimp only [N₀] at h₁ h₂
            split_ifs at h₁ with h1
            · split_ifs at h₂ with h2
              · exact hne (h1.trans h2.symm)
              · exact Finset.notMem_empty _ h₂
            · exact Finset.notMem_empty _ h₁
        have hrem := E19H4Analytic.card_removed_eq N₀ u₀
          (fun c e he => ⟨(hV0.1 c e he).1, (hV0.1 c e he).2.1⟩) hV0.2.1 hV0.2.2
        have hm1 : 1 ≤ (Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N₀ c, u₀ ∈ e).card :=
          Finset.card_pos.mpr ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            {u₀, w₁}, by simp [N₀], Finset.mem_insert_self _ _⟩⟩
        refine ⟨N₀, hV0, ?_⟩
        dsimp only [resDeg]; omega
      · -- deg = 10, b₀.card = 3, w(c₀) ≥ 2 -> ∃ c₁ ≠ c₂ (≠ c₀) and w₁ ≠ w₂ (∉ b₀) with wᵢ ∉ V cᵢ
        have hdeg10 : (L.filter fun e => e.card = 2 ∧ u₀ ∈ e).card = 10 := by omega
        have hb₀3 : b₀.card = 3 := by omega
        have hwc0_ge2 : 2 ≤ colWeight5 c3 c₀ := by
          have h32 : Nat.choose 3 2 = 3 := by decide
          rw [hb₀3, h32] at hwt_c₀; exact hwt_c₀
        -- At least one c₁ ≠ c₀ has ≥ 2 misses in univ \ b₀ (else all 4 have |V c| ≥ 9 -> w ≥ 6 -> 2+24=26 > 23)
        have hex_c1 : ∃ c₁ ∈ Finset.univ.erase c₀, 2 ≤ ((Finset.univ \ b₀) \ V c₁).card := by
          by_contra hno; push Not at hno
          have hall6 : ∀ c ∈ Finset.univ.erase c₀, 6 ≤ colWeight5 c3 c := fun c hc => by
            have hle1 := hno c hc
            have h10 := hVc_from_miss c
            exact (colWeight5_ge_of_card hle5 c3 hc3 c).1 (by change 8 ≤ (V c).card; omega)
          have h24 : 24 ≤ ∑ c ∈ Finset.univ.erase c₀, colWeight5 c3 c := by
            calc 24 = ∑ _c ∈ Finset.univ.erase c₀, 6 := by
                    rw [Finset.sum_const, smul_eq_mul, her4]
              _ ≤ ∑ c ∈ Finset.univ.erase c₀, colWeight5 c3 c := Finset.sum_le_sum hall6
          omega
        obtain ⟨c₁, hc1_er, hc1_ge2⟩ := hex_c1
        have hc10 : c₁ ≠ c₀ := (Finset.mem_erase.mp hc1_er).1
        -- At least one c₂ ∈ (univ.erase c₀).erase c₁ has ≥ 1 miss (else 3 colors have |V c| ≥ 10 -> w ≥ 8 -> 2+24=26 > 23)
        have hex_c2 : ∃ c₂ ∈ (Finset.univ.erase c₀).erase c₁,
            ((Finset.univ \ b₀) \ V c₂).Nonempty := by
          by_contra hno; push Not at hno
          have hall8 : ∀ c ∈ (Finset.univ.erase c₀).erase c₁, 8 ≤ colWeight5 c3 c := fun c hc => by
            have h0 : ((Finset.univ \ b₀) \ V c).card = 0 := Finset.card_eq_zero.mpr (hno c hc)
            have h10 := hVc_from_miss c
            exact (colWeight5_ge_of_card hle5 c3 hc3 c).2 (by change 10 ≤ (V c).card; omega)
          have her3 : ((Finset.univ.erase c₀).erase c₁).card = 3 := by
            rw [Finset.card_erase_of_mem hc1_er, her4]
          have h24 : 24 ≤ ∑ c ∈ (Finset.univ.erase c₀).erase c₁, colWeight5 c3 c := by
            calc 24 = ∑ _c ∈ (Finset.univ.erase c₀).erase c₁, 8 := by
                    rw [Finset.sum_const, smul_eq_mul, her3]
              _ ≤ ∑ c ∈ (Finset.univ.erase c₀).erase c₁, colWeight5 c3 c := Finset.sum_le_sum hall8
          have hsub_sum := Finset.sum_le_sum_of_subset (f := colWeight5 c3)
            (Finset.erase_subset c₁ (Finset.univ.erase c₀))
          omega
        obtain ⟨c₂, hc2_er, w₂, hw₂⟩ := hex_c2
        have hc21 : c₂ ≠ c₁ := (Finset.mem_erase.mp hc2_er).1
        have hc20 : c₂ ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc2_er)).1
        have hw2_notb₀ : w₂ ∉ b₀ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw₂).1).2
        have hw2_notVc2 : w₂ ∉ V c₂ := (Finset.mem_sdiff.mp hw₂).2
        -- Pick w₁ ∈ ((univ \ b₀) \ V c₁).erase w₂
        have hpos_w1 : 0 < (((Finset.univ \ b₀) \ V c₁).erase w₂).card := by
          have hle : ((Finset.univ \ b₀) \ V c₁).card - 1 ≤
              (((Finset.univ \ b₀) \ V c₁).erase w₂).card := by
            by_cases h : w₂ ∈ (Finset.univ \ b₀) \ V c₁
            · rw [Finset.card_erase_of_mem h]
            · rw [Finset.erase_eq_of_notMem h]; omega
          omega
        obtain ⟨w₁, hw1_er⟩ := Finset.card_pos.mp hpos_w1
        obtain ⟨hw12, hw₁⟩ := Finset.mem_erase.mp hw1_er
        have hw1_notb₀ : w₁ ∉ b₀ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw₁).1).2
        have hw1_notVc1 : w₁ ∉ V c₁ := (Finset.mem_sdiff.mp hw₁).2
        have hp1 := hpair_out w₁ hw1_notb₀
        have hp2 := hpair_out w₂ hw2_notb₀
        have he12_ne : ({u₀, w₁} : Finset (Fin 13)) ≠ {u₀, w₂} := by
          intro hEq
          have hmem : w₁ ∈ ({u₀, w₂} : Finset (Fin 13)) :=
            hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact hw1_notb₀ (h ▸ hu₀b₀)
          · exact hw12 h
        let N₀ : Fin 5 → Finset (Finset (Fin 13)) := fun c =>
          if c = c₁ then {{u₀, w₁}} else if c = c₂ then {{u₀, w₂}} else ∅
        have hV0 : Valid N₀ := by
          refine ⟨?_, ?_, ?_⟩
          · intro c e he; dsimp only [N₀] at he
            by_cases h1 : c = c₁
            · rw [if_pos h1] at he; subst h1; rw [Finset.mem_singleton] at he; subst he
              refine ⟨hp1.1, hp1.2, Finset.disjoint_left.mpr fun z hz hzV => ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact hu₀_notV c hc10 hzV
              · exact hw1_notVc1 hzV
            · rw [if_neg h1] at he
              by_cases h2 : c = c₂
              · rw [if_pos h2] at he; subst h2; rw [Finset.mem_singleton] at he; subst he
                refine ⟨hp2.1, hp2.2, Finset.disjoint_left.mpr fun z hz hzV => ?_⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact hu₀_notV c hc20 hzV
                · exact hw2_notVc2 hzV
              · rw [if_neg h2] at he; exact (Finset.notMem_empty _ he).elim
          · intro c e₁ h₁ e₂ h₂ hne; dsimp only [N₀] at h₁ h₂
            by_cases hc1 : c = c₁
            · rw [if_pos hc1] at h₁ h₂; rw [Finset.mem_singleton] at h₁ h₂
              exact (hne (h₁.trans h₂.symm)).elim
            · rw [if_neg hc1] at h₁ h₂
              by_cases hc2 : c = c₂
              · rw [if_pos hc2] at h₁ h₂; rw [Finset.mem_singleton] at h₁ h₂
                exact (hne (h₁.trans h₂.symm)).elim
              · rw [if_neg hc2] at h₁; exact (Finset.notMem_empty _ h₁).elim
          · intro ca cb hne; rw [Finset.disjoint_left]; intro e ha hb
            dsimp only [N₀] at ha hb
            by_cases ha1 : ca = c₁
            · rw [if_pos ha1, Finset.mem_singleton] at ha
              by_cases hb1 : cb = c₁
              · exact hne (ha1.trans hb1.symm)
              · rw [if_neg hb1] at hb
                by_cases hb2 : cb = c₂
                · rw [if_pos hb2, Finset.mem_singleton] at hb
                  exact he12_ne (ha.symm.trans hb)
                · rw [if_neg hb2] at hb; exact Finset.notMem_empty _ hb
            · rw [if_neg ha1] at ha
              by_cases ha2 : ca = c₂
              · rw [if_pos ha2, Finset.mem_singleton] at ha
                by_cases hb1 : cb = c₁
                · rw [if_pos hb1, Finset.mem_singleton] at hb
                  exact he12_ne (hb.symm.trans ha)
                · rw [if_neg hb1] at hb
                  by_cases hb2 : cb = c₂
                  · exact hne (ha2.trans hb2.symm)
                  · rw [if_neg hb2] at hb; exact Finset.notMem_empty _ hb
              · rw [if_neg ha2] at ha; exact Finset.notMem_empty _ ha
        have hrem := E19H4Analytic.card_removed_eq N₀ u₀
          (fun c e he => ⟨(hV0.1 c e he).1, (hV0.1 c e he).2.1⟩) hV0.2.1 hV0.2.2
        have hsub2 : ({c₁, c₂} : Finset (Fin 5)) ⊆
            Finset.univ.filter (fun c : Fin 5 => ∃ e ∈ N₀ c, u₀ ∈ e) := by
          intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u₀, w₁}, by simp [N₀], Finset.mem_insert_self _ _⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u₀, w₂}, by simp [N₀, hc21], Finset.mem_insert_self _ _⟩
        have hm2 : 2 ≤ (Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N₀ c, u₀ ∈ e).card := by
          have := Finset.card_le_card hsub2
          rw [Finset.card_pair hc21.symm] at this; exact this
        refine ⟨N₀, hV0, ?_⟩
        dsimp only [resDeg]; omega
  obtain ⟨N₀, hV0, hu₀_le8⟩ := hseed
  -- Step 2: Maximize totCov N over all Valid N extending N₀!
  let Ext (N : Fin 5 → Finset (Finset (Fin 13))) : Prop := Valid N ∧ ∀ c : Fin 5, N₀ c ⊆ N c
  let totCov (N : Fin 5 → Finset (Finset (Fin 13))) : ℕ := ∑ c : Fin 5, (N c).card
  have hbd : ∀ N, Ext N → totCov N ≤ 5 * L.card := fun N hE => by
    calc totCov N = ∑ c : Fin 5, (N c).card := rfl
      _ ≤ ∑ _c : Fin 5, L.card := Finset.sum_le_sum fun c _ =>
            Finset.card_le_card fun e he => (hE.1.1 c e he).1
      _ = 5 * L.card := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
  obtain ⟨N, hExtN, hNmax⟩ := E19H4Analytic.exists_max_nat Ext totCov (5 * L.card)
    ⟨N₀, hV0, fun _ => Subset.rfl⟩ hbd
  have hNsub : ∀ c : Fin 5, ∀ e ∈ N c, e ∈ L ∧ e.card = 2 :=
    fun c e he => ⟨(hExtN.1.1 c e he).1, (hExtN.1.1 c e he).2.1⟩
  have hNmatch := hExtN.1.2.1
  have hNdisj := hExtN.1.2.2
  have hNL3 : ∀ (A : ↑L3) (e : Finset (Fin 13)), e ∈ N (c3 A) → Disjoint A.1 e := by
    intro A e he
    have hdisj := (hExtN.1.1 (c3 A) e he).2.2
    rw [Finset.disjoint_left]; intro z hzA hze
    exact Finset.disjoint_left.mp hdisj hze (Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, rfl, hzA⟩)
  -- Every vertex has resDeg N v ≤ 8!
  have hdeg_le8 : ∀ v : Fin 13, resDeg N v ≤ 8 := by
    intro v
    by_cases hvu : v = u₀
    · subst hvu
      have hsubU : Finset.univ.biUnion N₀ ⊆ Finset.univ.biUnion N := by
        intro e he
        obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp he
        exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hExtN.2 c hec⟩
      exact (Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl hsubU)).trans hu₀_le8
    · exact (E19H4Analytic.card_sdiff_le_self _ _).trans (hu₀_other v hvu)
  -- Maximality: cannot add any unused 2-edge {x, y} to a color c where both x, y are free
  have hno_add : ∀ (c : Fin 5) (e : Finset (Fin 13)),
      e ∈ L → e.card = 2 → Disjoint e (V c) → e ∉ Finset.univ.biUnion N →
      (∀ a ∈ N c, Disjoint e a) → False := by
    intro c e heL he2 heV heU heM
    let N' : Fin 5 → Finset (Finset (Fin 13)) := fun c' => if c' = c then insert e (N c) else N c'
    have he_notNc : e ∉ N c := fun h => heU (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, h⟩)
    have hExt' : Ext N' := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro c' a ha; dsimp only [N'] at ha
        split_ifs at ha with hcc
        · subst hcc; rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact ⟨heL, he2, heV⟩
          · exact hExtN.1.1 c' a ha'
        · exact hExtN.1.1 c' a ha
      · intro c' e₁ h₁ e₂ h₂ hne; dsimp only [N'] at h₁ h₂
        split_ifs at h₁ h₂ with hcc
        · subst hcc
          rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
            rcases Finset.mem_insert.mp h₂ with rfl | h₂'
          · exact (hne rfl).elim
          · exact heM e₂ h₂'
          · exact (heM e₁ h₁').symm
          · exact hNmatch c' e₁ h₁' e₂ h₂' hne
        · exact hNmatch c' e₁ h₁ e₂ h₂ hne
      · intro c₁ c₂ hne; rw [Finset.disjoint_left]; intro a h₁ h₂
        dsimp only [N'] at h₁ h₂
        by_cases hc1 : c₁ = c
        · subst hc1; rw [if_pos rfl] at h₁; rw [if_neg hne.symm] at h₂
          rcases Finset.mem_insert.mp h₁ with rfl | h₁'
          · exact heU (Finset.mem_biUnion.mpr ⟨c₂, Finset.mem_univ _, h₂⟩)
          · exact Finset.disjoint_left.mp (hNdisj c₁ c₂ hne) h₁' h₂
        · rw [if_neg hc1] at h₁
          by_cases hc2 : c₂ = c
          · subst hc2; rw [if_pos rfl] at h₂
            rcases Finset.mem_insert.mp h₂ with rfl | h₂'
            · exact heU (Finset.mem_biUnion.mpr ⟨c₁, Finset.mem_univ _, h₁⟩)
            · exact Finset.disjoint_left.mp (hNdisj c₁ c₂ hne) h₁ h₂'
          · rw [if_neg hc2] at h₂
            exact Finset.disjoint_left.mp (hNdisj c₁ c₂ hne) h₁ h₂
      · intro c'; dsimp only [N']
        split_ifs with hcc
        · subst hcc; exact (hExtN.2 c').trans (Finset.subset_insert _ _)
        · exact hExtN.2 c'
    have hgt : totCov N < totCov N' := by
      dsimp only [totCov]
      rw [← Finset.add_sum_erase Finset.univ (fun c' => (N c').card) (Finset.mem_univ c),
        ← Finset.add_sum_erase Finset.univ (fun c' => (N' c').card) (Finset.mem_univ c)]
      have hrest : ∑ c' ∈ Finset.univ.erase c, (N' c').card =
          ∑ c' ∈ Finset.univ.erase c, (N c').card :=
        Finset.sum_congr rfl fun c' hc' => by dsimp only [N']; rw [if_neg (Finset.mem_erase.mp hc').1]
      rw [hrest]; dsimp only [N']; rw [if_pos rfl, Finset.card_insert_of_notMem he_notNc]
      omega
    have hle := hNmax N' hExt'
    omega
  -- Step 3: Prove I = Top8.erase u₀ is an independent set in R = L₂ \ ⋃ N!
  let R := (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N
  let Top8 := Finset.univ.filter fun v : Fin 13 => 5 + resDeg N v = 13
  let I := Top8.erase u₀
  have hI_indep : ∀ e ∈ R, ¬ e ⊆ I := by
    intro e heR heI
    obtain ⟨heL2, he_notU⟩ := Finset.mem_sdiff.mp heR
    obtain ⟨heL, he2⟩ := Finset.mem_filter.mp heL2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he2
    have hxI : x ∈ I := heI (Finset.mem_insert_self x {y})
    have hyI : y ∈ I := heI (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    -- Every v ∈ I has deg_L2 = 8, m(v) = 0, and lies in ≤ 2 blocks of L₃ -> ≥ 3 free colors!
    have hFree_ge3 : ∀ v ∈ I, 3 ≤ (Finset.univ.filter fun c : Fin 5 => v ∉ V c ∧ ∀ a ∈ N c, v ∉ a).card := by
      intro v hvI
      obtain ⟨hvu, hvTop⟩ := Finset.mem_erase.mp hvI
      have hres8 : resDeg N v = 8 := by have := (Finset.mem_filter.mp hvTop).2; omega
      have hdeg_le := hu₀_other v hvu
      have hrem := E19H4Analytic.card_removed_eq N v hNsub hNmatch hNdisj
      have hdeg8 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 8 := by
        dsimp only [resDeg] at hres8; omega
      have hm0 : (Finset.univ.filter fun c : Fin 5 => ∃ a ∈ N c, v ∈ a).card = 0 := by
        dsimp only [resDeg] at hres8; omega
      have hunm : ∀ c : Fin 5, ∀ a ∈ N c, v ∉ a := fun c a ha hva => by
        have hpos : 0 < (Finset.univ.filter fun c' : Fin 5 => ∃ e' ∈ N c', v ∈ e').card :=
          Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, hva⟩⟩
        omega
      -- v lies in at most 2 blocks of L₃ (else deg_L2(v) ≤ 6!)
      have hSv_le2 : (L3.filter fun b => v ∈ b).card ≤ 2 := by
        by_contra hgt
        have hge3 : 3 ≤ (L3.filter fun b => v ∈ b).card := by omega
        obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < (L3.filter fun b => v ∈ b).card)
        have her1 : 2 ≤ ((L3.filter fun b => v ∈ b).erase A).card := by
          rw [Finset.card_erase_of_mem hA]; omega
        obtain ⟨B, hB⟩ := Finset.card_pos.mp (by omega : 0 < ((L3.filter fun b => v ∈ b).erase A).card)
        have her2 : 1 ≤ (((L3.filter fun b => v ∈ b).erase A).erase B).card := by
          rw [Finset.card_erase_of_mem hB]; omega
        obtain ⟨C, hC⟩ := Finset.card_pos.mp (by omega : 0 < (((L3.filter fun b => v ∈ b).erase A).erase B).card)
        have hBA : B ≠ A := (Finset.mem_erase.mp hB).1
        have hCB : C ≠ B := (Finset.mem_erase.mp hC).1
        have hCA : C ≠ A := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hC)).1
        have hA' := Finset.mem_filter.mp hA
        have hB' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hB)
        have hC' := Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC))
        have hle6 := E19H4Analytic.deg_L2_le_of_three_L3 L hsize hlin hcov
          hA'.1 hB'.1 hC'.1 hBA.symm hCA.symm hCB.symm hA'.2 hB'.2 hC'.2
        omega
      let UsedV := Finset.univ.filter fun c : Fin 5 => v ∈ V c
      have hUsed_le2 : UsedV.card ≤ 2 := by
        have hexB : ∀ c ∈ UsedV, ∃ b ∈ L3.filter (fun b => v ∈ b), ∃ h : b ∈ L3, c3 ⟨b, h⟩ = c := by
          intro c hc
          obtain ⟨_, A, hAc, hvA⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hc).2
          exact ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hvA⟩, A.2, hAc⟩
        refine le_trans (Finset.card_le_card_of_injOn
          (fun c => if h : c ∈ UsedV then Classical.choose (hexB c h) else ∅) ?_ ?_) hSv_le2
        · intro c hc
          have hc' : c ∈ UsedV := Finset.mem_coe.mp hc
          dsimp only; rw [dif_pos hc']
          exact Finset.mem_coe.mpr (Classical.choose_spec (hexB c hc')).1
        · intro c₁ h1 c₂ h2 hEq
          have h1' : c₁ ∈ UsedV := Finset.mem_coe.mp h1
          have h2' : c₂ ∈ UsedV := Finset.mem_coe.mp h2
          dsimp only at hEq; rw [dif_pos h1', dif_pos h2'] at hEq
          obtain ⟨_, hb1, hc1⟩ := Classical.choose_spec (hexB c₁ h1')
          obtain ⟨_, hb2, hc2⟩ := Classical.choose_spec (hexB c₂ h2')
          rw [← hc1, ← hc2]
          exact congrArg c3 (Subtype.ext hEq)
      have hsubF : Finset.univ \ UsedV ⊆ Finset.univ.filter (fun c : Fin 5 => v ∉ V c ∧ ∀ a ∈ N c, v ∉ a) := by
        intro c hc
        have hnot := (Finset.mem_sdiff.mp hc).2
        simp only [UsedV, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, hunm c⟩
      have hcard_le := Finset.card_le_card hsubF
      rw [E19H4Analytic.card_sdiff_eq_sub_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin] at hcard_le
      omega
    let Fx := Finset.univ.filter fun c : Fin 5 => x ∉ V c ∧ ∀ a ∈ N c, x ∉ a
    let Fy := Finset.univ.filter fun c : Fin 5 => y ∉ V c ∧ ∀ a ∈ N c, y ∉ a
    have hx3 : 3 ≤ Fx.card := hFree_ge3 x hxI
    have hy3 : 3 ≤ Fy.card := hFree_ge3 y hyI
    have hinter_pos : 0 < (Fx ∩ Fy).card := by
      have hu := Finset.card_union_add_card_inter Fx Fy
      have hle5' : (Fx ∪ Fy).card ≤ 5 := (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hinter_pos
    obtain ⟨hcx, hcy⟩ := Finset.mem_inter.mp hc
    have hfx := (Finset.mem_filter.mp hcx).2
    have hfy := (Finset.mem_filter.mp hcy).2
    refine hno_add c {x, y} heL (Finset.card_pair hxy) ?_ he_notU ?_
    · rw [Finset.disjoint_left]; intro z hz hzV
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact hfx.1 hzV; exact hfy.1 hzV
    · intro a ha; rw [Finset.disjoint_left]; intro z hz hza
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact hfx.2 a ha hza; exact hfy.2 a ha hza
  -- Step 4: Apply forest_of_indep_plus_center + color_of_match_absorb_fournier!
  refine E19H4Core.color_of_match_absorb_fournier L L Subset.rfl hsize 5 c3 N hc3 hNmatch hNL3 ?_ ?_
  · intro v; have := hdeg_le8 v; dsimp only [resDeg] at this; omega
  · intro B hBsub hBne
    have hR2 : ∀ e ∈ R, e.card = 2 := fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
    have hBsub' : B ⊆ insert u₀ I := hBsub.trans (by
      intro v hv
      by_cases hvu : v = u₀
      · exact hvu ▸ Finset.mem_insert_self u₀ I
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvu, hv⟩))
    exact E19H4Analytic.forest_of_indep_plus_center hR2 I hI_indep u₀ hBsub' hBne

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 L hsize hlin hcov hcore h55 hL3_6 hL3_11 hle5 hW12 hnot4 h5col
  obtain ⟨c3, hc3⟩ := h5col
  have hdeg5 := deg_L3_le_five_of_five_col c3 hc3
  have h4core := exists_four_core (L.filter fun b => 3 ≤ b.card) hnot4
  have hW_le13 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 13 :=
    (Finset.card_le_card (Finset.subset_univ _)).trans (by decide)
  by_cases hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12
  · exact h1 L hsize hlin hcov hcore h55 hL3_6 hL3_11 hle5 hdeg5 hw12 hnot4 h4core ⟨c3, hc3⟩
  · have hw13 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 13 := by omega
    by_cases hhi : (Finset.univ.filter fun v : Fin 13 =>
        9 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card ≤ 1
    · exact color_of_five_coloring_at_most_one_deg9 hsize hlin hcov hle5 h55 hw13 c3 hc3 hhi
    · have hhi2 : 2 ≤ (Finset.univ.filter fun v : Fin 13 =>
          9 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card := by omega
      exact h2 L hsize hlin hcov hcore h55 hL3_6 hL3_11 hle5 hdeg5 hw13 hhi2 hnot4 h4core ⟨c3, hc3⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
