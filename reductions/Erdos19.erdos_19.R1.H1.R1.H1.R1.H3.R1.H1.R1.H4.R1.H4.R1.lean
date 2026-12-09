import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1` (`n = 13`, `χ'(L₃) ≥ 6`, `|⋃ L₃| = 13`)

Analytically proves and closes inside `main`:
1. Exact pair-weight budget `∑_{b ∈ L₃} (C(|b|, 2) - 1) ≤ 23` and at most one `5`-block.
2. Sharp vertex-degree bound `deg_{L₃}(v) ≤ 6` for every `v : Fin 13`, with equality forcing
   all `6` blocks through `v` to be triples partitioning `Fin 13 \ {v}`.
3. Nonempty `5`-core extraction `C ⊆ L₃` (`6 ≤ |C|`, every `b ∈ C` meets at least `5` other
   blocks of `C`) from `¬ 5-colorable`.
4. Complete analytic closure of `100%` of `|L₃| = 6` on `|⋃ L₃| = 13` with `χ'(L₃) ≥ 6`:
   eliminates `max deg ≤ 3` (`30 ≤ 24`), `max deg = 4` (excess `11 > 8`), and `max deg = 5`
   (excess `9 > 8`), classifies the unique `6`-star of `6` triples on `13` points, and closes it
   explicitly via a `4`-regular `6`-matching family (`6 + resDeg(v) ≤ 12 < 13`) and
   `E19H4Core.color_of_match_absorb_fournier`.

Splits the remaining `7 ≤ |L₃| ≤ 11`, `|⋃ L₃| = 13`, `χ'(L₃) ≥ 6`, `NoMAF` core into:
- `H1`: A `6`-star of triples is present (`∃ v, deg_{L₃}(v) = 6`, with all `6` blocks through `v` triples);
- `H2`: Every vertex has `deg_{L₃}(v) ≤ 5`.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1

open Finset

section Canon

private def canonB4 : Fin 6 → Finset (Fin 13)
  | 0 => {0, 1, 7}
  | 1 => {0, 2, 8}
  | 2 => {0, 3, 9}
  | 3 => {0, 4, 10}
  | 4 => {0, 5, 11}
  | 5 => {0, 6, 12}

private def canonM4 : Fin 6 → Finset (Finset (Fin 13))
  | 0 => {{2, 9}, {3, 11}, {4, 8}, {5, 10}}
  | 1 => {{3, 10}, {4, 12}, {5, 9}, {6, 11}}
  | 2 => {{4, 11}, {5, 7}, {6, 10}, {1, 12}}
  | 3 => {{5, 12}, {6, 8}, {1, 11}, {2, 7}}
  | 4 => {{6, 7}, {1, 9}, {2, 12}, {3, 8}}
  | 5 => {{1, 8}, {2, 10}, {3, 7}, {4, 9}}

private lemma canonM4_card_two : ∀ c : Fin 6, ∀ e ∈ canonM4 c, e.card = 2 := by
  intro c e he
  fin_cases c <;> simp only [canonM4, Finset.mem_insert, Finset.mem_singleton] at he <;>
    rcases he with rfl | rfl | rfl | rfl <;> decide

private lemma canonM4_not_sub_B4 :
    ∀ c : Fin 6, ∀ e ∈ canonM4 c, ∀ i : Fin 6, ¬ e ⊆ canonB4 i := by
  intro c e he
  fin_cases c <;> simp only [canonM4, Finset.mem_insert, Finset.mem_singleton] at he <;>
    rcases he with rfl | rfl | rfl | rfl <;> decide

private lemma canonM4_disj_own :
    ∀ c : Fin 6, ∀ e ∈ canonM4 c, Disjoint (canonB4 c) e := by
  intro c e he
  fin_cases c <;> simp only [canonM4, Finset.mem_insert, Finset.mem_singleton] at he <;>
    rcases he with rfl | rfl | rfl | rfl <;> decide

private lemma canonM4_match :
    ∀ c : Fin 6, ∀ e₁ ∈ canonM4 c, ∀ e₂ ∈ canonM4 c, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
  intro c e₁ h₁ e₂ h₂ hne
  fin_cases c <;> simp only [canonM4, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂ <;>
    rcases h₁ with rfl | rfl | rfl | rfl <;>
    rcases h₂ with rfl | rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | decide

private lemma canonM4_disj_colors :
    ∀ c₁ c₂ : Fin 6, c₁ ≠ c₂ → Disjoint (canonM4 c₁) (canonM4 c₂) := by decide

private lemma canonM4_deg_le12 :
    ∀ v : Fin 13,
      6 + ((Finset.univ.filter fun w : Fin 13 =>
            w ≠ v ∧ ∀ i : Fin 6, ¬ (v ∈ canonB4 i ∧ w ∈ canonB4 i)).card -
          (Finset.univ.filter fun c : Fin 6 => ∃ e ∈ canonM4 c, v ∈ e).card) ≤ 12 := by
  decide

private lemma canonB4_inj : Function.Injective canonB4 := by decide

private lemma canonB4_sep : ∀ a b : Fin 13, (∀ i : Fin 6, a ∈ canonB4 i ↔ b ∈ canonB4 i) →
    a = b ∨
    (a = 1 ∧ b = 7) ∨ (a = 7 ∧ b = 1) ∨
    (a = 2 ∧ b = 8) ∨ (a = 8 ∧ b = 2) ∨
    (a = 3 ∧ b = 9) ∨ (a = 9 ∧ b = 3) ∨
    (a = 4 ∧ b = 10) ∨ (a = 10 ∧ b = 4) ∨
    (a = 5 ∧ b = 11) ∨ (a = 11 ∧ b = 5) ∨
    (a = 6 ∧ b = 12) ∨ (a = 12 ∧ b = 6) := by decide

end Canon

open scoped Classical

/-- H1: `χ'(L₃) ≥ 6`, `|⋃ L₃| = 13`, `7 ≤ |L₃| ≤ 11`, `6`-star of triples present, `5`-core, `NoMAF`. -/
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
    7 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 11 →
    (∀ b ∈ L, b.card ≤ 5) →
    (∃ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 6 ∧
      ∀ b ∈ L.filter (fun b => 3 ≤ b.card), v ∈ b → b.card = 3) →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ C ⊆ L.filter fun b => 3 ≤ b.card, 6 ≤ C.card ∧
      ∀ b ∈ C, 5 ≤ ((C.erase b).filter fun a => (b ∩ a).Nonempty).card) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 13 →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `χ'(L₃) ≥ 6`, `|⋃ L₃| = 13`, `7 ≤ |L₃| ≤ 11`, `max deg_{L₃} ≤ 5`, `5`-core, `NoMAF`. -/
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
    7 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 11 →
    (∀ b ∈ L, b.card ≤ 5) →
    (∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5) →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ C ⊆ L.filter fun b => 3 ≤ b.card, 6 ≤ C.card ∧
      ∀ b ∈ C, 5 ≤ ((C.erase b).filter fun a => (b ∩ a).Nonempty).card) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 13 →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

section Helpers

/- ## Part 1: Pair-Weight Budget, Degree-6 Star Rigidity, and 5-Core Extraction -/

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

private lemma block_weight_ge_two {b : Finset (Fin 13)} (h3 : 3 ≤ b.card) (h5 : b.card ≤ 5) :
    2 ≤ b.card.choose 2 - 1 := by
  have : b.card = 3 ∨ b.card = 4 ∨ b.card = 5 := by omega
  rcases this with h | h | h <;> rw [h] <;> decide

private lemma card_five_blocks_le_one {L : Finset (Finset (Fin 13))}
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hL3_6 : 6 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hw23 : (∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card.choose 2 - 1)) ≤ 23) :
    (L.filter fun b => b.card = 5).card ≤ 1 := by
  by_contra hgt
  have h2 : 1 < (L.filter fun b => b.card = 5).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
  let L3 := L.filter fun b => 3 ≤ b.card
  have ha3 : a ∈ L3 := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, by
    have := (Finset.mem_filter.mp ha).2; omega⟩
  have hb3 : b ∈ L3 := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, by
    have := (Finset.mem_filter.mp hb).2; omega⟩
  let R := (L3.erase a).erase b
  have hL3_6' : 6 ≤ L3.card := hL3_6
  have hw23' : (∑ x ∈ L3, (x.card.choose 2 - 1)) ≤ 23 := hw23
  have hR_card : 4 ≤ R.card := by
    have hba : b ∈ L3.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb3⟩
    dsimp only [R]
    rw [Finset.card_erase_of_mem hba, Finset.card_erase_of_mem ha3]
    omega
  have hsum_split : ∑ x ∈ L3, (x.card.choose 2 - 1) =
      (a.card.choose 2 - 1) + ((b.card.choose 2 - 1) + ∑ x ∈ R, (x.card.choose 2 - 1)) := by
    have hba : b ∈ L3.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb3⟩
    rw [← Finset.add_sum_erase L3 _ ha3, ← Finset.add_sum_erase (L3.erase a) _ hba]
  have hR_ge : 2 * R.card ≤ ∑ x ∈ R, (x.card.choose 2 - 1) := by
    calc 2 * R.card = ∑ _x ∈ R, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ R, (x.card.choose 2 - 1) := Finset.sum_le_sum fun x hx => by
          have hx3 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
          exact block_weight_ge_two (Finset.mem_filter.mp hx3).2
            (hle5 x (Finset.mem_filter.mp hx3).1)
  have ha5 : a.card = 5 := (Finset.mem_filter.mp ha).2
  have hb5 : b.card = 5 := (Finset.mem_filter.mp hb).2
  have h52 : Nat.choose 5 2 = 10 := by decide
  rw [ha5, hb5, h52] at hsum_split
  omega

private lemma deg_L3_le_six_and_triples {L : Finset (Finset (Fin 13))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 13) :
    ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 6 ∧
    (((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 6 →
      ∀ b ∈ L.filter (fun b => 3 ≤ b.card), v ∈ b → b.card = 3) := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let Sv := L3.filter fun b => v ∈ b
  have hdisj : Set.PairwiseDisjoint (Sv : Set (Finset (Fin 13))) (fun b => b.erase v) := by
    intro a ha b hb hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hza hzb
    obtain ⟨hzv, hza'⟩ := Finset.mem_erase.mp hza
    obtain ⟨_, hzb'⟩ := Finset.mem_erase.mp hzb
    have haL := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
    have hbL := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
    have hva := (Finset.mem_filter.mp ha).2
    have hvb := (Finset.mem_filter.mp hb).2
    have hsub : ({v, z} : Finset (Fin 13)) ⊆ a ∩ b := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hva, hvb⟩
      · exact Finset.mem_inter.mpr ⟨hza', hzb'⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair hzv.symm] at h2
    have h1 := hlin a haL b hbL hab
    omega
  have hsubU : Sv.biUnion (fun b => b.erase v) ⊆ Finset.univ.erase v := by
    intro z hz
    obtain ⟨_, _, hzb⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzb).1, Finset.mem_univ _⟩
  have hsum_le12 : ∑ b ∈ Sv, (b.erase v).card ≤ 12 := by
    have hc := Finset.card_le_card hsubU
    rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hge2 : ∀ b ∈ Sv, 2 ≤ (b.erase v).card := fun b hb => by
    have hb3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    have hvb := (Finset.mem_filter.mp hb).2
    rw [Finset.card_erase_of_mem hvb]; omega
  have h2Sv : 2 * Sv.card ≤ ∑ b ∈ Sv, (b.erase v).card := by
    calc 2 * Sv.card = ∑ _b ∈ Sv, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ Sv, (b.erase v).card := Finset.sum_le_sum hge2
  refine ⟨by change Sv.card ≤ 6; omega, fun h6 b hbL3 hvb => ?_⟩
  have hbSv : b ∈ Sv := Finset.mem_filter.mpr ⟨hbL3, hvb⟩
  have hSv6 : Sv.card = 6 := h6
  have hsplit : ∑ x ∈ Sv, (x.erase v).card =
      (b.erase v).card + ∑ x ∈ Sv.erase b, (x.erase v).card :=
    (Finset.add_sum_erase Sv _ hbSv).symm
  have hrest : 2 * (Sv.erase b).card ≤ ∑ x ∈ Sv.erase b, (x.erase v).card := by
    calc 2 * (Sv.erase b).card = ∑ _x ∈ Sv.erase b, 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ Sv.erase b, (x.erase v).card :=
            Finset.sum_le_sum fun x hx => hge2 x (Finset.mem_of_mem_erase hx)
  have her5 : (Sv.erase b).card = 5 := by rw [Finset.card_erase_of_mem hbSv, hSv6]
  have hb3 := (Finset.mem_filter.mp hbL3).2
  have hber : (b.erase v).card = b.card - 1 := Finset.card_erase_of_mem hvb
  omega

private lemma exists_five_core (L3 : Finset (Finset (Fin 13)))
    (hnot5 : ¬ ∃ c3 : ↑L3 → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ C ⊆ L3, 6 ≤ C.card ∧
      ∀ b ∈ C, 5 ≤ ((C.erase b).filter fun a => (b ∩ a).Nonempty).card := by
  by_contra hno
  push Not at hno
  have hdeg4 : ∀ S ⊆ L3, S.Nonempty →
      ∃ b ∈ S, ((S.erase b).filter fun a => (b ∩ a).Nonempty).card ≤ 4 := by
    intro S hSL hSne
    by_cases h6 : 6 ≤ S.card
    · obtain ⟨b, hbS, hlt⟩ := hno S hSL h6
      exact ⟨b, hbS, by omega⟩
    · obtain ⟨b, hbS⟩ := hSne
      refine ⟨b, hbS, ?_⟩
      have h1 : ((S.erase b).filter fun a => (b ∩ a).Nonempty).card ≤ (S.erase b).card :=
        Finset.card_filter_le _ _
      rw [Finset.card_erase_of_mem hbS] at h1
      omega
  have hcol : ∀ n : ℕ, ∀ S ⊆ L3, S.card = n →
      ∃ f : ↑S → Fin 5, ∀ A B : ↑S, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B := by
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
      obtain ⟨b, hbS, hble4⟩ := hdeg4 S hSL hSne
      have hS'sub : S.erase b ⊆ L3 := (Finset.erase_subset b S).trans hSL
      have hS'card : (S.erase b).card = k := by rw [Finset.card_erase_of_mem hbS]; omega
      obtain ⟨f', hf'⟩ := ih (S.erase b) hS'sub hS'card
      let Nbr := (S.erase b).filter fun a => (b ∩ a).Nonempty
      let used : Finset (Fin 5) := Nbr.attach.image fun A =>
        f' ⟨A.1, (Finset.mem_filter.mp A.2).1⟩
      have hused_le4 : used.card ≤ 4 := by
        calc used.card ≤ Nbr.attach.card := Finset.card_image_le
          _ = Nbr.card := Finset.card_attach
          _ ≤ 4 := hble4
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
  exact hnot5 (hcol L3.card L3 Subset.rfl rfl)

/- ## Part 2: Canonical 6-Star of Triples Model & Explicit 6-Matching Closure -/

private lemma color_of_canon_6star {L : Finset (Finset (Fin 13))}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (f : Fin 13 ≃ Fin 13)
    (hL3_eq : L.filter (fun b => 3 ≤ b.card) =
      Finset.univ.image (fun i : Fin 6 => (canonB4 i).image f)) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let imgB : Fin 6 → Finset (Fin 13) := fun i => (canonB4 i).image f
  have hmem_idx : ∀ A : ↑L3, ∃ i : Fin 6, imgB i = A.1 := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ Finset.univ.image imgB := by
      have : x ∈ L3 := hx
      rwa [show L3 = Finset.univ.image imgB from hL3_eq] at this
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx'
    exact ⟨i, hi⟩
  let c3 : ↑L3 → Fin 6 := fun A => Classical.choose (hmem_idx A)
  have hc3_spec : ∀ A : ↑L3, imgB (c3 A) = A.1 := fun A => Classical.choose_spec (hmem_idx A)
  have hc3_prop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    intro A B hAB _ hEq
    exact hAB (Subtype.ext ((hc3_spec A).symm.trans (by rw [hEq]; exact hc3_spec B)))
  let mapE : Finset (Fin 13) → Finset (Fin 13) := fun e => e.image f
  have hmapE_inj : Function.Injective mapE := by
    intro e₁ e₂ hEq
    ext x
    have : f x ∈ mapE e₁ ↔ f x ∈ mapE e₂ := by rw [hEq]
    simpa [mapE, f.injective.eq_iff] using this
  let N : Fin 6 → Finset (Finset (Fin 13)) := fun c => (canonM4 c).image mapE
  have hpair_L2 : ∀ u v : Fin 13, u ≠ v →
      (∀ i : Fin 6, ¬ (u ∈ canonB4 i ∧ v ∈ canonB4 i)) →
      ({f u, f v} : Finset (Fin 13)) ∈ L ∧ ({f u, f v} : Finset (Fin 13)).card = 2 := by
    intro u v huv hnotB
    have hfuv : f u ≠ f v := f.injective.ne huv
    obtain ⟨e, heL, hfu, hfv⟩ := hcov (f u) (f v) hfuv
    have he2 : e.card = 2 := by
      by_contra hne2
      have hge3 : 3 ≤ e.card := by have := hsize e heL; omega
      have heL3 : e ∈ L3 := Finset.mem_filter.mpr ⟨heL, hge3⟩
      rw [show L3 = Finset.univ.image imgB from hL3_eq] at heL3
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp heL3
      obtain ⟨u', hu', hfu'⟩ := Finset.mem_image.mp hfu
      obtain ⟨v', hv', hfv'⟩ := Finset.mem_image.mp hfv
      exact hnotB i ⟨f.injective hfu' ▸ hu', f.injective hfv' ▸ hv'⟩
    have he_eq : e = {f u, f v} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · rw [he2, Finset.card_pair hfuv]
    exact ⟨he_eq ▸ heL, Finset.card_pair hfuv⟩
  have hNsub : ∀ c : Fin 6, ∀ e ∈ N c, e ∈ L ∧ e.card = 2 := by
    intro c e he
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (canonM4_card_two c e0 he0)
    have hnotB : ∀ i : Fin 6, ¬ (u ∈ canonB4 i ∧ v ∈ canonB4 i) := by
      intro i ⟨hu, hv⟩
      refine canonM4_not_sub_B4 c {u, v} he0 i ?_
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hmap : mapE {u, v} = {f u, f v} := by simp [mapE]
    rw [hmap]
    exact hpair_L2 u v huv hnotB
  have hNmatch : ∀ c : Fin 6, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro c e₁ h₁ e₂ h₂ hne
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp h₂
    have ha12 : a₁ ≠ a₂ := fun h => hne (congrArg mapE h)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨x₂, hx₂, hxEq⟩ := Finset.mem_image.mp hz₂
    exact Finset.disjoint_left.mp (canonM4_match c a₁ ha₁ a₂ ha₂ ha12) hx₁ (f.injective hxEq ▸ hx₂)
  have hNdisj : ∀ c₁ c₂ : Fin 6, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨a₂, ha₂, hEq⟩ := Finset.mem_image.mp h₂
    exact Finset.disjoint_left.mp (canonM4_disj_colors c₁ c₂ hne) ha₁ (hmapE_inj hEq ▸ ha₂)
  have hNL3 : ∀ (A : ↑L3) (e : Finset (Fin 13)), e ∈ N (c3 A) → Disjoint A.1 e := by
    intro A e he
    rw [← hc3_spec A]
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.disjoint_left]
    intro z hzA hze
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hzA
    obtain ⟨x₂, hx₂, hxEq⟩ := Finset.mem_image.mp hze
    exact Finset.disjoint_left.mp (canonM4_disj_own (c3 A) e0 he0) hx₁ (f.injective hxEq ▸ hx₂)
  have hdeg_le12 : ∀ x : Fin 13,
      6 + ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N).card ≤ 12 := by
    intro x
    let v := f.symm x
    have hfv : f v = x := f.apply_symm_apply x
    rw [← hfv]
    have hrem := E19H4Analytic.card_removed_eq N (f v) hNsub hNmatch hNdisj
    have hdeg_eq : (L.filter fun e => e.card = 2 ∧ f v ∈ e).card =
        (Finset.univ.filter fun w : Fin 13 =>
          w ≠ v ∧ ∀ i : Fin 6, ¬ (v ∈ canonB4 i ∧ w ∈ canonB4 i)).card := by
      refine (Finset.card_bij (fun w _ => ({f v, f w} : Finset (Fin 13))) ?_ ?_ ?_).symm
      · intro w hw
        obtain ⟨_, hwv, hnotB⟩ := Finset.mem_filter.mp hw
        have hp := hpair_L2 v w hwv.symm hnotB
        exact Finset.mem_filter.mpr ⟨hp.1, hp.2, Finset.mem_insert_self _ _⟩
      · intro w₁ hw₁ w₂ hw₂ hEq
        have hw1v := (Finset.mem_filter.mp hw₁).2.1
        have hmem : f w₁ ∈ ({f v, f w₂} : Finset (Fin 13)) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (f w₁))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact (hw1v (f.injective h)).elim
        · exact f.injective h
      · intro e he
        obtain ⟨heL, he2, hfv_e⟩ := Finset.mem_filter.mp he
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he2
        have hother : ∃ y : Fin 13, ({a, b} : Finset (Fin 13)) = {f v, y} ∧ y ≠ f v := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hfv_e
          rcases hfv_e with rfl | rfl
          · exact ⟨b, rfl, hab.symm⟩
          · exact ⟨a, Finset.pair_comm a (f v), hab⟩
        obtain ⟨y, hy_eq, hyv⟩ := hother
        let w := f.symm y
        have hfw : f w = y := f.apply_symm_apply y
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · intro h; exact hyv (hfw ▸ congrArg f h)
        · intro i ⟨hvi, hwi⟩
          have hiL3 : imgB i ∈ L3 := by
            rw [show L3 = Finset.univ.image imgB from hL3_eq]
            exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          have hiL : imgB i ∈ L := (Finset.mem_filter.mp hiL3).1
          have hi3 : 3 ≤ (imgB i).card := (Finset.mem_filter.mp hiL3).2
          have hne_ei : ({a, b} : Finset (Fin 13)) ≠ imgB i := fun h => by
            have : ({a, b} : Finset (Fin 13)).card = 2 := Finset.card_pair hab
            rw [h] at this; omega
          have hsub : ({a, b} : Finset (Fin 13)) ⊆ {a, b} ∩ imgB i := by
            intro z hz
            refine Finset.mem_inter.mpr ⟨hz, ?_⟩
            rw [hy_eq] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_image.mpr ⟨v, hvi, rfl⟩
            · exact Finset.mem_image.mpr ⟨w, hwi, hfw⟩
          have h2le := Finset.card_le_card hsub
          rw [Finset.card_pair hab] at h2le
          have h1 := hlin {a, b} heL (imgB i) hiL hne_ei
          omega
        · rw [hfw, hy_eq]
    have hcov_eq : (Finset.univ.filter fun c : Fin 6 => ∃ e ∈ N c, f v ∈ e).card =
        (Finset.univ.filter fun c : Fin 6 => ∃ e ∈ canonM4 c, v ∈ e).card := by
      congr 1; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, N, mapE, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨e0, he0, rfl⟩, hfv⟩
        obtain ⟨u, hu, hfu⟩ := Finset.mem_image.mp hfv
        exact ⟨e0, he0, f.injective hfu ▸ hu⟩
      · rintro ⟨e0, he0, hv0⟩
        exact ⟨e0.image f, ⟨e0, he0, rfl⟩, Finset.mem_image.mpr ⟨v, hv0, rfl⟩⟩
    have hcanon := canonM4_deg_le12 v
    omega
  refine E19H4Core.color_of_match_absorb_fournier L L Subset.rfl hsize 6 c3 N hc3_prop hNmatch hNL3 ?_ ?_
  · intro v; have := hdeg_le12 v; omega
  · intro B hBsub hBne
    obtain ⟨x, hxB⟩ := hBne
    have hx13 := (Finset.mem_filter.mp (hBsub hxB)).2
    have hx12 := hdeg_le12 x
    omega

/- ## Part 3: Complete Analytic Closure of `|L₃| = 6` on `|⋃ L₃| = 13` with `χ'(L₃) ≥ 6` -/

private lemma pairwise_inter_of_card_six_not5 {L3 : Finset (Finset (Fin 13))}
    (hcard6 : L3.card = 6)
    (hnot5 : ¬ ∃ c3 : ↑L3 → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).Nonempty := by
  intro a ha b hb hab
  by_contra hdisj
  let R := (L3.erase a).erase b
  have hba : b ∈ L3.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hR4 : R.card = 4 := by
    rw [Finset.card_erase_of_mem hba, Finset.card_erase_of_mem ha, hcard6]
  obtain ⟨r1, r2, r3, r4, h12, h13, h14, h23, h24, h34, hReq⟩ := Finset.card_eq_four.mp hR4
  let col : Finset (Fin 13) → Fin 5 := fun x =>
    if x = a ∨ x = b then 0
    else if x = r1 then 1
    else if x = r2 then 2
    else if x = r3 then 3
    else 4
  have hnot_ab : ∀ r ∈ R, r ≠ a ∧ r ≠ b := fun r hr =>
    ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1, (Finset.mem_erase.mp hr).1⟩
  have hr1ab := hnot_ab r1 (by rw [hReq]; simp)
  have hr2ab := hnot_ab r2 (by rw [hReq]; simp)
  have hr3ab := hnot_ab r3 (by rw [hReq]; simp)
  have hr4ab := hnot_ab r4 (by rw [hReq]; simp)
  have hmem_cases : ∀ x ∈ L3, x = a ∨ x = b ∨ x = r1 ∨ x = r2 ∨ x = r3 ∨ x = r4 := by
    intro x hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · by_cases hxb : x = b
      · exact Or.inr (Or.inl hxb)
      · have hxR : x ∈ R := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
        rw [hReq] at hxR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxR
        tauto
  refine hnot5 ⟨fun A => col A.1, ?_⟩
  intro A B hAB hne hEq
  have hA := hmem_cases A.1 A.2
  have hB := hmem_cases B.1 B.2
  have hAB' : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
  rcases hA with hA | hA | hA | hA | hA | hA <;>
    rcases hB with hB | hB | hB | hB | hB | hB
  all_goals try exact hAB' (hA.trans hB.symm)
  all_goals try (rw [hA, hB] at hne; exact hdisj hne)
  all_goals try (rw [hA, hB, Finset.inter_comm] at hne; exact hdisj hne)
  all_goals
    dsimp only at hEq
    rw [hA, hB] at hEq
    simp [col, hr1ab.1, hr1ab.2, hr2ab.1, hr2ab.2, hr3ab.1, hr3ab.2, hr4ab.1, hr4ab.2,
      h12, h13, h14, h23, h24, h34, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm] at hEq

private lemma color_of_card_L3_eq_six_w13 {L : Finset (Finset (Fin 13))}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (h55 : 55 ≤ L.card)
    (hcard6 : (L.filter fun b => 3 ≤ b.card).card = 6)
    (hnot5 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hw13 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 13) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let W := L3.biUnion id
  have hw23 := weight_budget_le_23 L hsize hlin hcov h55
  have h5le1 := card_five_blocks_le_one hle5 (by omega) hw23
  have hpwi := pairwise_inter_of_card_six_not5 hcard6 hnot5
  have hsum_le21 : ∑ b ∈ L3, b.card ≤ 21 := by
    have hpt : ∀ b ∈ L3, 3 * b.card ≤ (b.card.choose 2 - 1) + 7 := by
      intro b hb
      have h3 := (Finset.mem_filter.mp hb).2
      have h5 := hle5 b (Finset.mem_filter.mp hb).1
      have : b.card = 3 ∨ b.card = 4 ∨ b.card = 5 := by omega
      rcases this with h | h | h <;> rw [h] <;> decide
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard6] at hsum
    change _ ≤ (∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card.choose 2 - 1)) + _ at hsum
    omega
  let deg (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  have hdeg_ge1 : ∀ v ∈ W, 1 ≤ deg v := by
    intro v hv
    obtain ⟨b, hbL3, hvb⟩ := Finset.mem_biUnion.mp hv
    exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbL3, hvb⟩⟩
  have hsum_deg : ∑ v ∈ W, deg v = ∑ b ∈ L3, b.card := by
    calc ∑ v ∈ W, deg v
        = ∑ v ∈ W, ∑ b ∈ L3, if v ∈ b then 1 else 0 :=
            Finset.sum_congr rfl fun v _ => by dsimp only [deg]; rw [Finset.card_filter]
      _ = ∑ b ∈ L3, ∑ v ∈ W, if v ∈ b then 1 else 0 := Finset.sum_comm
      _ = ∑ b ∈ L3, b.card := Finset.sum_congr rfl fun b hb => by
            rw [← Finset.card_filter]
            congr 1; ext v
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun hvb => Finset.mem_biUnion.mpr ⟨b, hb, hvb⟩
  have hsum_excess : ∑ v ∈ W, (deg v - 1) + 13 = ∑ b ∈ L3, b.card := by
    have hW13 : W.card = 13 := hw13
    rw [← hsum_deg]
    calc ∑ v ∈ W, (deg v - 1) + 13
        = ∑ v ∈ W, (deg v - 1) + W.card := by rw [hW13]
      _ = ∑ v ∈ W, ((deg v - 1) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ v ∈ W, deg v := Finset.sum_congr rfl fun v hv => by
            have := hdeg_ge1 v hv; omega
  have hsum_exc_le8 : ∑ v ∈ W, (deg v - 1) ≤ 8 := by omega
  have hsum_choose2 : ∑ v ∈ W, (deg v).choose 2 = 15 := by
    let P := L3.powersetCard 2
    have hP15 : P.card = 15 := by rw [Finset.card_powersetCard, hcard6]; decide
    have hP_eq : P = W.biUnion (fun v => (L3.filter fun b => v ∈ b).powersetCard 2) := by
      ext p
      simp only [P, Finset.mem_powersetCard, Finset.mem_biUnion]
      constructor
      · rintro ⟨hpL3, hp2⟩
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp2
        have haL3 : a ∈ L3 := hpL3 (Finset.mem_insert_self a {b})
        have hbL3 : b ∈ L3 := hpL3 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        obtain ⟨v, hv⟩ := hpwi a haL3 b hbL3 hab
        obtain ⟨hva, hvb⟩ := Finset.mem_inter.mp hv
        refine ⟨v, Finset.mem_biUnion.mpr ⟨a, haL3, hva⟩, ?_, Finset.card_pair hab⟩
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨haL3, hva⟩
        · exact Finset.mem_filter.mpr ⟨hbL3, hvb⟩
      · rintro ⟨_, _, hpsub, hp2⟩
        exact ⟨hpsub.trans (Finset.filter_subset _ _), hp2⟩
    have hP_disj : Set.PairwiseDisjoint (W : Set (Fin 13))
        (fun v => (L3.filter fun b => v ∈ b).powersetCard 2) := by
      intro u _ v _ huv
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hpu hpv
      obtain ⟨hpu_sub, hp2⟩ := Finset.mem_powersetCard.mp hpu
      obtain ⟨hpv_sub, _⟩ := Finset.mem_powersetCard.mp hpv
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp2
      have ha1 := Finset.mem_filter.mp (hpu_sub (Finset.mem_insert_self a {b}))
      have hb1 := Finset.mem_filter.mp (hpu_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      have ha2 := Finset.mem_filter.mp (hpv_sub (Finset.mem_insert_self a {b}))
      have hb2 := Finset.mem_filter.mp (hpv_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      have hsub : ({u, v} : Finset (Fin 13)) ⊆ a ∩ b := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨ha1.2, hb1.2⟩
        · exact Finset.mem_inter.mpr ⟨ha2.2, hb2.2⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair huv] at h2
      have h1 := hlin a (Finset.mem_filter.mp ha1.1).1 b (Finset.mem_filter.mp hb1.1).1 hab
      omega
    rw [← hP15, hP_eq, Finset.card_biUnion hP_disj]
    exact Finset.sum_congr rfl fun v _ => (Finset.card_powersetCard 2 _).symm
  -- Step 1: Eliminate max deg ≤ 3 (30 ≤ 24)
  have hex_ge4 : ∃ v ∈ W, 4 ≤ deg v := by
    by_contra hno; push Not at hno
    have hpt : ∀ v ∈ W, 2 * (deg v).choose 2 ≤ 3 * (deg v - 1) := by
      intro v hv
      have h1 := hdeg_ge1 v hv
      have h3 := hno v hv
      have : deg v = 1 ∨ deg v = 2 ∨ deg v = 3 := by omega
      rcases this with h | h | h <;> rw [h] <;> decide
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_choose2] at hsum
    omega
  have hhit_inj : ∀ (v : Fin 13) (b : Finset (Fin 13)), b ∈ L3 → v ∉ b →
      ∀ a₁ ∈ L3.filter (fun x => v ∈ x), ∀ a₂ ∈ L3.filter (fun x => v ∈ x),
        ∀ z : Fin 13, z ∈ b → z ∈ a₁ → z ∈ a₂ → a₁ = a₂ := by
    intro v b _ hvb a₁ ha₁ a₂ ha₂ z hzb hza₁ hza₂
    by_contra hne
    have hzv : z ≠ v := fun h => hvb (h ▸ hzb)
    have hsub : ({v, z} : Finset (Fin 13)) ⊆ a₁ ∩ a₂ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₁).2, (Finset.mem_filter.mp ha₂).2⟩
      · exact Finset.mem_inter.mpr ⟨hza₁, hza₂⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair hzv.symm] at h2
    have h1 := hlin a₁ (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).1
      a₂ (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).1 hne
    omega
  -- Step 2: Eliminate deg v = 4 (excess ≥ 11 > 8)
  have hno_deg4 : ∀ v ∈ W, deg v ≠ 4 := by
    intro v hvW hv4
    let Sv := L3.filter fun b => v ∈ b
    let Out := L3 \ Sv
    have hOut2 : Out.card = 2 := by
      rw [E19H4Analytic.card_sdiff_eq_sub_of_subset (Finset.filter_subset _ _), hcard6]
      change 6 - deg v = 2; omega
    obtain ⟨b₅', b₆', hb56', hOut_eq⟩ := Finset.card_eq_two.mp hOut2
    have hb5'L3 : b₅' ∈ L3 := (Finset.mem_sdiff.mp (hOut_eq ▸ Finset.mem_insert_self b₅' {b₆'})).1
    have hb6'L3 : b₆' ∈ L3 := (Finset.mem_sdiff.mp
      (hOut_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₆'))).1
    have hnot_both5 : ¬ (b₅'.card = 5 ∧ b₆'.card = 5) := by
      rintro ⟨h5a, h5b⟩
      have hsub : ({b₅', b₆'} : Finset (Finset (Fin 13))) ⊆ L.filter (fun b => b.card = 5) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb5'L3).1, h5a⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb6'L3).1, h5b⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hb56'] at h2
      omega
    obtain ⟨b₅, b₆, hb56, hb5L3, hb6L3, hb5_notv, hb6_notv, hb5_le4⟩ :
        ∃ b₅ b₆ : Finset (Fin 13), b₅ ≠ b₆ ∧ b₅ ∈ L3 ∧ b₆ ∈ L3 ∧
          v ∉ b₅ ∧ v ∉ b₆ ∧ b₅.card ≤ 4 := by
      have hv5' : v ∉ b₅' := fun h =>
        (Finset.mem_sdiff.mp (hOut_eq ▸ Finset.mem_insert_self b₅' {b₆'})).2
          (Finset.mem_filter.mpr ⟨hb5'L3, h⟩)
      have hv6' : v ∉ b₆' := fun h =>
        (Finset.mem_sdiff.mp (hOut_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₆'))).2
          (Finset.mem_filter.mpr ⟨hb6'L3, h⟩)
      by_cases h5 : b₅'.card ≤ 4
      · exact ⟨b₅', b₆', hb56', hb5'L3, hb6'L3, hv5', hv6', h5⟩
      · have h5eq : b₅'.card = 5 := by have := hle5 b₅' (Finset.mem_filter.mp hb5'L3).1; omega
        have h6le4 : b₆'.card ≤ 4 := by
          have := hle5 b₆' (Finset.mem_filter.mp hb6'L3).1
          by_contra h6; exact hnot_both5 ⟨h5eq, by omega⟩
        exact ⟨b₆', b₅', hb56'.symm, hb6'L3, hb5'L3, hv6', hv5', h6le4⟩
    have hhit5 : ∀ a ∈ Sv, ∃ p ∈ b₅, p ∈ a := fun a ha => by
      have haL3 := (Finset.mem_filter.mp ha).1
      have hne : b₅ ≠ a := fun h => hb5_notv (h ▸ (Finset.mem_filter.mp ha).2)
      obtain ⟨p, hp⟩ := hpwi b₅ hb5L3 a haL3 hne
      exact ⟨p, (Finset.mem_inter.mp hp).1, (Finset.mem_inter.mp hp).2⟩
    have hhit6 : ∀ a ∈ Sv, ∃ q ∈ b₆, q ∈ a := fun a ha => by
      have haL3 := (Finset.mem_filter.mp ha).1
      have hne : b₆ ≠ a := fun h => hb6_notv (h ▸ (Finset.mem_filter.mp ha).2)
      obtain ⟨q, hq⟩ := hpwi b₆ hb6L3 a haL3 hne
      exact ⟨q, (Finset.mem_inter.mp hq).1, (Finset.mem_inter.mp hq).2⟩
    let p5 : Finset (Fin 13) → Fin 13 := fun a =>
      if h : a ∈ Sv then Classical.choose (hhit5 a h) else v
    let q6 : Finset (Fin 13) → Fin 13 := fun a =>
      if h : a ∈ Sv then Classical.choose (hhit6 a h) else v
    have hp5_spec : ∀ a ∈ Sv, p5 a ∈ b₅ ∧ p5 a ∈ a := fun a ha => by
      dsimp only [p5]; rw [dif_pos ha]; exact Classical.choose_spec (hhit5 a ha)
    have hq6_spec : ∀ a ∈ Sv, q6 a ∈ b₆ ∧ q6 a ∈ a := fun a ha => by
      dsimp only [q6]; rw [dif_pos ha]; exact Classical.choose_spec (hhit6 a ha)
    have hp5_inj : Set.InjOn p5 Sv := fun a₁ h₁ a₂ h₂ hEq =>
      hhit_inj v b₅ hb5L3 hb5_notv a₁ h₁ a₂ h₂ (p5 a₁) (hp5_spec a₁ h₁).1 (hp5_spec a₁ h₁).2
        (hEq ▸ (hp5_spec a₂ h₂).2)
    have hq6_inj : Set.InjOn q6 Sv := fun a₁ h₁ a₂ h₂ hEq =>
      hhit_inj v b₆ hb6L3 hb6_notv a₁ h₁ a₂ h₂ (q6 a₁) (hq6_spec a₁ h₁).1 (hq6_spec a₁ h₁).2
        (hEq ▸ (hq6_spec a₂ h₂).2)
    have hb5_eq_img : Sv.image p5 = b₅ := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; exact (hp5_spec a ha).1
      · rw [Finset.card_image_of_injOn hp5_inj]; change _ ≤ deg v; omega
    obtain ⟨z, hz⟩ := hpwi b₅ hb5L3 b₆ hb6L3 hb56
    obtain ⟨hz5, hz6⟩ := Finset.mem_inter.mp hz
    obtain ⟨a₀, ha₀Sv, hza₀⟩ := Finset.mem_image.mp (hb5_eq_img ▸ hz5)
    have hz_a₀ : z ∈ a₀ := hza₀ ▸ (hp5_spec a₀ ha₀Sv).2
    have hdeg_z : 3 ≤ deg z := by
      have ha₀5 : a₀ ≠ b₅ := fun h => hb5_notv (h ▸ (Finset.mem_filter.mp ha₀Sv).2)
      have ha₀6 : a₀ ≠ b₆ := fun h => hb6_notv (h ▸ (Finset.mem_filter.mp ha₀Sv).2)
      have hsub : ({a₀, b₅, b₆} : Finset (Finset (Fin 13))) ⊆ L3.filter (fun b => z ∈ b) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha₀Sv).1, hz_a₀⟩
        · exact Finset.mem_filter.mpr ⟨hb5L3, hz5⟩
        · exact Finset.mem_filter.mpr ⟨hb6L3, hz6⟩
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [ha₀5, ha₀6]), Finset.card_pair hb56] at h3
      exact h3
    let S3 := Sv.erase a₀
    have hS3_card : S3.card = 3 := by
      rw [Finset.card_erase_of_mem ha₀Sv]; change deg v - 1 = 3; omega
    let P3 := S3.image p5
    let Q3 := S3.image q6
    have hP3_card : P3.card = 3 := by
      rw [Finset.card_image_of_injOn (hp5_inj.mono (Finset.erase_subset _ _)), hS3_card]
    have hQ3_card : Q3.card = 3 := by
      rw [Finset.card_image_of_injOn (hq6_inj.mono (Finset.erase_subset _ _)), hS3_card]
    have hPQ_disj : Disjoint P3 Q3 := by
      rw [Finset.disjoint_left]; intro x hxP hxQ
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hxP
      obtain ⟨a₂, ha₂, hEq⟩ := Finset.mem_image.mp hxQ
      have hx5 : p5 a₁ ∈ b₅ := (hp5_spec a₁ (Finset.mem_of_mem_erase ha₁)).1
      have hx6 : p5 a₁ ∈ b₆ := hEq ▸ (hq6_spec a₂ (Finset.mem_of_mem_erase ha₂)).1
      have hxz : p5 a₁ = z := by
        by_contra hne
        have hsub : ({p5 a₁, z} : Finset (Fin 13)) ⊆ b₅ ∩ b₆ := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hx5, hx6⟩
          · exact Finset.mem_inter.mpr ⟨hz5, hz6⟩
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at h2
        have h1 := hlin b₅ (Finset.mem_filter.mp hb5L3).1 b₆ (Finset.mem_filter.mp hb6L3).1 hb56
        omega
      exact (Finset.mem_erase.mp ha₁).1
        (hp5_inj (Finset.mem_of_mem_erase ha₁) ha₀Sv (hxz.trans hza₀.symm))
    have hv_notPQ : v ∉ P3 ∪ Q3 := by
      intro hvU
      rcases Finset.mem_union.mp hvU with hP | hQ
      · obtain ⟨a, ha, hEq⟩ := Finset.mem_image.mp hP
        exact hb5_notv (hEq ▸ (hp5_spec a (Finset.mem_of_mem_erase ha)).1)
      · obtain ⟨a, ha, hEq⟩ := Finset.mem_image.mp hQ
        exact hb6_notv (hEq ▸ (hq6_spec a (Finset.mem_of_mem_erase ha)).1)
    have hz_notPQ : z ∉ P3 ∪ Q3 := by
      intro hzU
      rcases Finset.mem_union.mp hzU with hP | hQ
      · obtain ⟨a, ha, hEq⟩ := Finset.mem_image.mp hP
        exact (Finset.mem_erase.mp ha).1
          (hp5_inj (Finset.mem_of_mem_erase ha) ha₀Sv (hEq.trans hza₀.symm))
      · obtain ⟨a, ha, hEq⟩ := Finset.mem_image.mp hQ
        have hza : z ∈ a := hEq ▸ (hq6_spec a (Finset.mem_of_mem_erase ha)).2
        exact (Finset.mem_erase.mp ha).1
          (hhit_inj v b₅ hb5L3 hb5_notv a (Finset.mem_of_mem_erase ha) a₀ ha₀Sv z hz5 hza hz_a₀)
    have hvz : v ≠ z := fun h => hb5_notv (h ▸ hz5)
    let U8 := insert v (insert z (P3 ∪ Q3))
    have hU8_sub : U8 ⊆ W := by
      intro x hx; simp only [U8, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | rfl | hP | hQ
      · exact hvW
      · exact Finset.mem_biUnion.mpr ⟨b₅, hb5L3, hz5⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hP
        exact Finset.mem_biUnion.mpr ⟨b₅, hb5L3, (hp5_spec a (Finset.mem_of_mem_erase ha)).1⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hQ
        exact Finset.mem_biUnion.mpr ⟨b₆, hb6L3, (hq6_spec a (Finset.mem_of_mem_erase ha)).1⟩
    have hPQ_deg2 : ∀ x ∈ P3 ∪ Q3, 2 ≤ deg x := by
      intro x hx
      rcases Finset.mem_union.mp hx with hP | hQ
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hP
        have haSv := Finset.mem_of_mem_erase ha
        have hne : a ≠ b₅ := fun h => hb5_notv (h ▸ (Finset.mem_filter.mp haSv).2)
        have hsub : ({a, b₅} : Finset (Finset (Fin 13))) ⊆ L3.filter (fun b => p5 a ∈ b) := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy1 | hy2
          · rw [hy1]; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haSv).1, (hp5_spec a haSv).2⟩
          · rw [hy2]; exact Finset.mem_filter.mpr ⟨hb5L3, (hp5_spec a haSv).1⟩
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at h2; exact h2
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hQ
        have haSv := Finset.mem_of_mem_erase ha
        have hne : a ≠ b₆ := fun h => hb6_notv (h ▸ (Finset.mem_filter.mp haSv).2)
        have hsub : ({a, b₆} : Finset (Finset (Fin 13))) ⊆ L3.filter (fun b => q6 a ∈ b) := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy1 | hy2
          · rw [hy1]; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haSv).1, (hq6_spec a haSv).2⟩
          · rw [hy2]; exact Finset.mem_filter.mpr ⟨hb6L3, (hq6_spec a haSv).1⟩
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at h2; exact h2
    have hsum_U8 : ∑ x ∈ U8, (deg x - 1) ≤ ∑ x ∈ W, (deg x - 1) :=
      Finset.sum_le_sum_of_subset hU8_sub
    have hU8_ge11 : 11 ≤ ∑ x ∈ U8, (deg x - 1) := by
      dsimp only [U8]
      rw [Finset.sum_insert (by simp [hvz, hv_notPQ]), Finset.sum_insert hz_notPQ]
      have hPQ_sum : 6 ≤ ∑ x ∈ P3 ∪ Q3, (deg x - 1) := by
        calc 6 = (P3 ∪ Q3).card := by
                rw [Finset.card_union_of_disjoint hPQ_disj, hP3_card, hQ3_card]
          _ = ∑ _x ∈ P3 ∪ Q3, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ x ∈ P3 ∪ Q3, (deg x - 1) := Finset.sum_le_sum fun x hx => by
              have := hPQ_deg2 x hx; omega
      omega
    omega
  -- Step 3: Eliminate deg v = 5 (excess ≥ 9 > 8!)
  have hno_deg5 : ∀ v ∈ W, deg v ≠ 5 := by
    intro v hvW hv5
    let Sv := L3.filter fun b => v ∈ b
    have hSv5 : Sv.card = 5 := hv5
    have hOut1 : (L3 \ Sv).card = 1 := by
      rw [E19H4Analytic.card_sdiff_eq_sub_of_subset (Finset.filter_subset _ _), hcard6, hSv5]
    obtain ⟨b₅, hb5_out⟩ := Finset.card_eq_one.mp hOut1
    have hb5L3 : b₅ ∈ L3 := (Finset.mem_sdiff.mp (hb5_out ▸ Finset.mem_singleton_self b₅)).1
    have hb5_notv : v ∉ b₅ := fun h =>
      (Finset.mem_sdiff.mp (hb5_out ▸ Finset.mem_singleton_self b₅)).2
        (Finset.mem_filter.mpr ⟨hb5L3, h⟩)
    have hhit5 : ∀ a ∈ Sv, ∃ p ∈ b₅, p ∈ a := fun a ha => by
      have haL3 := (Finset.mem_filter.mp ha).1
      have hne : b₅ ≠ a := fun h => hb5_notv (h ▸ (Finset.mem_filter.mp ha).2)
      obtain ⟨p, hp⟩ := hpwi b₅ hb5L3 a haL3 hne
      exact ⟨p, (Finset.mem_inter.mp hp).1, (Finset.mem_inter.mp hp).2⟩
    let px : Finset (Fin 13) → Fin 13 := fun a =>
      if h : a ∈ Sv then Classical.choose (hhit5 a h) else v
    have hpx_spec : ∀ a ∈ Sv, px a ∈ b₅ ∧ px a ∈ a := fun a ha => by
      dsimp only [px]; rw [dif_pos ha]; exact Classical.choose_spec (hhit5 a ha)
    have hpx_inj : Set.InjOn px Sv := fun a₁ h₁ a₂ h₂ hEq =>
      hhit_inj v b₅ hb5L3 hb5_notv a₁ h₁ a₂ h₂ (px a₁) (hpx_spec a₁ h₁).1 (hpx_spec a₁ h₁).2
        (hEq ▸ (hpx_spec a₂ h₂).2)
    have hb5_eq_img : Sv.image px = b₅ := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; exact (hpx_spec a ha).1
      · rw [Finset.card_image_of_injOn hpx_inj, hSv5]
        exact hle5 b₅ (Finset.mem_filter.mp hb5L3).1
    have hb5_card5 : b₅.card = 5 := by
      rw [← hb5_eq_img, Finset.card_image_of_injOn hpx_inj, hSv5]
    have hpx_deg2 : ∀ x ∈ b₅, 2 ≤ deg x := by
      intro x hx
      rw [← hb5_eq_img] at hx
      obtain ⟨a, haSv, rfl⟩ := Finset.mem_image.mp hx
      have hne : a ≠ b₅ := fun h => hb5_notv (h ▸ (Finset.mem_filter.mp haSv).2)
      have hsub : ({a, b₅} : Finset (Finset (Fin 13))) ⊆ L3.filter (fun b => px a ∈ b) := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with hy1 | hy2
        · rw [hy1]; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haSv).1, (hpx_spec a haSv).2⟩
        · rw [hy2]; exact Finset.mem_filter.mpr ⟨hb5L3, (hpx_spec a haSv).1⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at h2; exact h2
    have hvb5_sub : insert v b₅ ⊆ W := by
      intro x hx; simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hvW
      · exact Finset.mem_biUnion.mpr ⟨b₅, hb5L3, hx⟩
    have hexc_ge9 : 9 ≤ ∑ x ∈ insert v b₅, (deg x - 1) := by
      rw [Finset.sum_insert hb5_notv, hv5]
      have hb5_ge5 : 5 ≤ ∑ x ∈ b₅, (deg x - 1) := by
        calc 5 = b₅.card := hb5_card5.symm
          _ = ∑ _x ∈ b₅, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ x ∈ b₅, (deg x - 1) := Finset.sum_le_sum fun x hx => by
              have := hpx_deg2 x hx; omega
      omega
    have hle := Finset.sum_le_sum_of_subset (f := fun x => deg x - 1) hvb5_sub
    omega
  -- Step 4: Unique 6-star of triples through v -> close via canon_6star!
  obtain ⟨v, hvW, hv4⟩ := hex_ge4
  have hv6 : deg v = 6 := by
    have hle6 : deg v ≤ 6 := (deg_L3_le_six_and_triples hlin v).1
    have hne4 := hno_deg4 v hvW
    have hne5 := hno_deg5 v hvW
    omega
  have hL3_6 : L3.card = 6 := hcard6
  have hall_v : ∀ b ∈ L3, v ∈ b := by
    intro b hb
    have hsub : L3.filter (fun x => v ∈ x) ⊆ L3 := Finset.filter_subset _ _
    have heq : L3.filter (fun x => v ∈ x) = L3 :=
      Finset.eq_of_subset_of_card_le hsub (by change L3.card ≤ deg v; omega)
    have hbf : b ∈ L3.filter (fun x => v ∈ x) := heq.symm ▸ hb
    exact (Finset.mem_filter.mp hbf).2
  have hall3 : ∀ b ∈ L3, b.card = 3 := fun b hb =>
    (deg_L3_le_six_and_triples hlin v).2 hv6 b hb (hall_v b hb)
  -- Enumerate the 6 blocks of L3
  obtain ⟨b₀, hb0L3⟩ := Finset.card_pos.mp (by omega : 0 < L3.card)
  have her1 : (L3.erase b₀).card = 5 := by rw [Finset.card_erase_of_mem hb0L3, hcard6]
  obtain ⟨b₁, hb1_e1⟩ := Finset.card_pos.mp (by omega : 0 < (L3.erase b₀).card)
  have her2 : ((L3.erase b₀).erase b₁).card = 4 := by rw [Finset.card_erase_of_mem hb1_e1, her1]
  obtain ⟨b₂, b₃, b₄, b₅, h23, h24, h25, h34, h35, h45, her2_eq⟩ := Finset.card_eq_four.mp her2
  have hb2e2 : b₂ ∈ (L3.erase b₀).erase b₁ := by rw [her2_eq]; simp
  have hb3e2 : b₃ ∈ (L3.erase b₀).erase b₁ := by rw [her2_eq]; simp
  have hb4e2 : b₄ ∈ (L3.erase b₀).erase b₁ := by rw [her2_eq]; simp
  have hb5e2 : b₅ ∈ (L3.erase b₀).erase b₁ := by rw [her2_eq]; simp
  have hb1L3 : b₁ ∈ L3 := Finset.mem_of_mem_erase hb1_e1
  have hb2L3 : b₂ ∈ L3 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb2e2)
  have hb3L3 : b₃ ∈ L3 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb3e2)
  have hb4L3 : b₄ ∈ L3 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb4e2)
  have hb5L3 : b₅ ∈ L3 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb5e2)
  have h01 : b₀ ≠ b₁ := (Finset.mem_erase.mp hb1_e1).1.symm
  have h02 : b₀ ≠ b₂ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb2e2)).1.symm
  have h03 : b₀ ≠ b₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb3e2)).1.symm
  have h04 : b₀ ≠ b₄ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb4e2)).1.symm
  have h05 : b₀ ≠ b₅ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb5e2)).1.symm
  have h12 : b₁ ≠ b₂ := (Finset.mem_erase.mp hb2e2).1.symm
  have h13 : b₁ ≠ b₃ := (Finset.mem_erase.mp hb3e2).1.symm
  have h14 : b₁ ≠ b₄ := (Finset.mem_erase.mp hb4e2).1.symm
  have h15 : b₁ ≠ b₅ := (Finset.mem_erase.mp hb5e2).1.symm
  have hL3_enum : L3 = {b₀, b₁, b₂, b₃, b₄, b₅} := by
    rw [← Finset.insert_erase hb0L3, ← Finset.insert_erase hb1_e1, her2_eq]
  have hex_pair : ∀ b ∈ L3, ∃ x y : Fin 13, x ≠ y ∧ x ≠ v ∧ y ≠ v ∧ b = {v, x, y} := by
    intro b hb
    have hvb := hall_v b hb
    have hb3 := hall3 b hb
    have her : (b.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvb, hb3]
    obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp her
    have hxm : x ∈ b.erase v := hEq ▸ Finset.mem_insert_self x {y}
    have hym : y ∈ b.erase v := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    obtain ⟨hxv, hxb⟩ := Finset.mem_erase.mp hxm
    obtain ⟨hyv, hyb⟩ := Finset.mem_erase.mp hym
    refine ⟨x, y, hxy, hxv, hyv, ?_⟩
    rw [← Finset.insert_erase hvb, hEq]
  obtain ⟨x₀, y₀, hxy0, hx0v, hy0v, hb0_eq⟩ := hex_pair b₀ hb0L3
  obtain ⟨x₁, y₁, hxy1, hx1v, hy1v, hb1_eq⟩ := hex_pair b₁ hb1L3
  obtain ⟨x₂, y₂, hxy2, hx2v, hy2v, hb2_eq⟩ := hex_pair b₂ hb2L3
  obtain ⟨x₃, y₃, hxy3, hx3v, hy3v, hb3_eq⟩ := hex_pair b₃ hb3L3
  obtain ⟨x₄, y₄, hxy4, hx4v, hy4v, hb4_eq⟩ := hex_pair b₄ hb4L3
  obtain ⟨x₅, y₅, hxy5, hx5v, hy5v, hb5_eq⟩ := hex_pair b₅ hb5L3
  let fFn : Fin 13 → Fin 13 := fun k =>
    match k with
    | 0 => v
    | 1 => x₀
    | 2 => x₁
    | 3 => x₂
    | 4 => x₃
    | 5 => x₄
    | 6 => x₅
    | 7 => y₀
    | 8 => y₁
    | 9 => y₂
    | 10 => y₃
    | 11 => y₄
    | 12 => y₅
  have hB_map : ∀ i : Fin 6, (canonB4 i).image fFn =
      match i with
      | 0 => b₀
      | 1 => b₁
      | 2 => b₂
      | 3 => b₃
      | 4 => b₄
      | 5 => b₅ := by
    intro i; fin_cases i
    · rw [hb0_eq]; simp [canonB4, fFn]
    · rw [hb1_eq]; simp [canonB4, fFn]
    · rw [hb2_eq]; simp [canonB4, fFn]
    · rw [hb3_eq]; simp [canonB4, fFn]
    · rw [hb4_eq]; simp [canonB4, fFn]
    · rw [hb5_eq]; simp [canonB4, fFn]
  have hnot_other : ∀ a₁ ∈ L3, ∀ a₂ ∈ L3, a₁ ≠ a₂ → ∀ w ∈ a₁, w ≠ v → w ∉ a₂ := by
    intro a₁ ha₁ a₂ ha₂ hne w hwa₁ hwv hwa₂
    have hsub : ({v, w} : Finset (Fin 13)) ⊆ a₁ ∩ a₂ := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hall_v a₁ ha₁, hall_v a₂ ha₂⟩
      · exact Finset.mem_inter.mpr ⟨hwa₁, hwa₂⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair hwv.symm] at h2
    have h1 := hlin a₁ (Finset.mem_filter.mp ha₁).1 a₂ (Finset.mem_filter.mp ha₂).1 hne
    omega
  have hf_mem_block : ∀ (k : Fin 13) (i : Fin 6), fFn k ∈ (canonB4 i).image fFn ↔ k ∈ canonB4 i := by
    intro k i
    constructor
    · intro hmem
      rw [hB_map i] at hmem
      by_contra hk
      have hx0b : x₀ ∈ b₀ := by rw [hb0_eq]; simp
      have hy0b : y₀ ∈ b₀ := by rw [hb0_eq]; simp
      have hx1b : x₁ ∈ b₁ := by rw [hb1_eq]; simp
      have hy1b : y₁ ∈ b₁ := by rw [hb1_eq]; simp
      have hx2b : x₂ ∈ b₂ := by rw [hb2_eq]; simp
      have hy2b : y₂ ∈ b₂ := by rw [hb2_eq]; simp
      have hx3b : x₃ ∈ b₃ := by rw [hb3_eq]; simp
      have hy3b : y₃ ∈ b₃ := by rw [hb3_eq]; simp
      have hx4b : x₄ ∈ b₄ := by rw [hb4_eq]; simp
      have hy4b : y₄ ∈ b₄ := by rw [hb4_eq]; simp
      have hx5b : x₅ ∈ b₅ := by rw [hb5_eq]; simp
      have hy5b : y₅ ∈ b₅ := by rw [hb5_eq]; simp
      fin_cases k <;> fin_cases i <;> simp [canonB4, fFn] at hk hmem ⊢
      · exact hnot_other b₀ hb0L3 b₁ hb1L3 h01 x₀ hx0b hx0v hmem
      · exact hnot_other b₀ hb0L3 b₂ hb2L3 h02 x₀ hx0b hx0v hmem
      · exact hnot_other b₀ hb0L3 b₃ hb3L3 h03 x₀ hx0b hx0v hmem
      · exact hnot_other b₀ hb0L3 b₄ hb4L3 h04 x₀ hx0b hx0v hmem
      · exact hnot_other b₀ hb0L3 b₅ hb5L3 h05 x₀ hx0b hx0v hmem
      · exact hnot_other b₁ hb1L3 b₀ hb0L3 h01.symm x₁ hx1b hx1v hmem
      · exact hnot_other b₁ hb1L3 b₂ hb2L3 h12 x₁ hx1b hx1v hmem
      · exact hnot_other b₁ hb1L3 b₃ hb3L3 h13 x₁ hx1b hx1v hmem
      · exact hnot_other b₁ hb1L3 b₄ hb4L3 h14 x₁ hx1b hx1v hmem
      · exact hnot_other b₁ hb1L3 b₅ hb5L3 h15 x₁ hx1b hx1v hmem
      · exact hnot_other b₂ hb2L3 b₀ hb0L3 h02.symm x₂ hx2b hx2v hmem
      · exact hnot_other b₂ hb2L3 b₁ hb1L3 h12.symm x₂ hx2b hx2v hmem
      · exact hnot_other b₂ hb2L3 b₃ hb3L3 h23 x₂ hx2b hx2v hmem
      · exact hnot_other b₂ hb2L3 b₄ hb4L3 h24 x₂ hx2b hx2v hmem
      · exact hnot_other b₂ hb2L3 b₅ hb5L3 h25 x₂ hx2b hx2v hmem
      · exact hnot_other b₃ hb3L3 b₀ hb0L3 h03.symm x₃ hx3b hx3v hmem
      · exact hnot_other b₃ hb3L3 b₁ hb1L3 h13.symm x₃ hx3b hx3v hmem
      · exact hnot_other b₃ hb3L3 b₂ hb2L3 h23.symm x₃ hx3b hx3v hmem
      · exact hnot_other b₃ hb3L3 b₄ hb4L3 h34 x₃ hx3b hx3v hmem
      · exact hnot_other b₃ hb3L3 b₅ hb5L3 h35 x₃ hx3b hx3v hmem
      · exact hnot_other b₄ hb4L3 b₀ hb0L3 h04.symm x₄ hx4b hx4v hmem
      · exact hnot_other b₄ hb4L3 b₁ hb1L3 h14.symm x₄ hx4b hx4v hmem
      · exact hnot_other b₄ hb4L3 b₂ hb2L3 h24.symm x₄ hx4b hx4v hmem
      · exact hnot_other b₄ hb4L3 b₃ hb3L3 h34.symm x₄ hx4b hx4v hmem
      · exact hnot_other b₄ hb4L3 b₅ hb5L3 h45 x₄ hx4b hx4v hmem
      · exact hnot_other b₅ hb5L3 b₀ hb0L3 h05.symm x₅ hx5b hx5v hmem
      · exact hnot_other b₅ hb5L3 b₁ hb1L3 h15.symm x₅ hx5b hx5v hmem
      · exact hnot_other b₅ hb5L3 b₂ hb2L3 h25.symm x₅ hx5b hx5v hmem
      · exact hnot_other b₅ hb5L3 b₃ hb3L3 h35.symm x₅ hx5b hx5v hmem
      · exact hnot_other b₅ hb5L3 b₄ hb4L3 h45.symm x₅ hx5b hx5v hmem
      · exact hnot_other b₀ hb0L3 b₁ hb1L3 h01 y₀ hy0b hy0v hmem
      · exact hnot_other b₀ hb0L3 b₂ hb2L3 h02 y₀ hy0b hy0v hmem
      · exact hnot_other b₀ hb0L3 b₃ hb3L3 h03 y₀ hy0b hy0v hmem
      · exact hnot_other b₀ hb0L3 b₄ hb4L3 h04 y₀ hy0b hy0v hmem
      · exact hnot_other b₀ hb0L3 b₅ hb5L3 h05 y₀ hy0b hy0v hmem
      · exact hnot_other b₁ hb1L3 b₀ hb0L3 h01.symm y₁ hy1b hy1v hmem
      · exact hnot_other b₁ hb1L3 b₂ hb2L3 h12 y₁ hy1b hy1v hmem
      · exact hnot_other b₁ hb1L3 b₃ hb3L3 h13 y₁ hy1b hy1v hmem
      · exact hnot_other b₁ hb1L3 b₄ hb4L3 h14 y₁ hy1b hy1v hmem
      · exact hnot_other b₁ hb1L3 b₅ hb5L3 h15 y₁ hy1b hy1v hmem
      · exact hnot_other b₂ hb2L3 b₀ hb0L3 h02.symm y₂ hy2b hy2v hmem
      · exact hnot_other b₂ hb2L3 b₁ hb1L3 h12.symm y₂ hy2b hy2v hmem
      · exact hnot_other b₂ hb2L3 b₃ hb3L3 h23 y₂ hy2b hy2v hmem
      · exact hnot_other b₂ hb2L3 b₄ hb4L3 h24 y₂ hy2b hy2v hmem
      · exact hnot_other b₂ hb2L3 b₅ hb5L3 h25 y₂ hy2b hy2v hmem
      · exact hnot_other b₃ hb3L3 b₀ hb0L3 h03.symm y₃ hy3b hy3v hmem
      · exact hnot_other b₃ hb3L3 b₁ hb1L3 h13.symm y₃ hy3b hy3v hmem
      · exact hnot_other b₃ hb3L3 b₂ hb2L3 h23.symm y₃ hy3b hy3v hmem
      · exact hnot_other b₃ hb3L3 b₄ hb4L3 h34 y₃ hy3b hy3v hmem
      · exact hnot_other b₃ hb3L3 b₅ hb5L3 h35 y₃ hy3b hy3v hmem
      · exact hnot_other b₄ hb4L3 b₀ hb0L3 h04.symm y₄ hy4b hy4v hmem
      · exact hnot_other b₄ hb4L3 b₁ hb1L3 h14.symm y₄ hy4b hy4v hmem
      · exact hnot_other b₄ hb4L3 b₂ hb2L3 h24.symm y₄ hy4b hy4v hmem
      · exact hnot_other b₄ hb4L3 b₃ hb3L3 h34.symm y₄ hy4b hy4v hmem
      · exact hnot_other b₄ hb4L3 b₅ hb5L3 h45 y₄ hy4b hy4v hmem
      · exact hnot_other b₅ hb5L3 b₀ hb0L3 h05.symm y₅ hy5b hy5v hmem
      · exact hnot_other b₅ hb5L3 b₁ hb1L3 h15.symm y₅ hy5b hy5v hmem
      · exact hnot_other b₅ hb5L3 b₂ hb2L3 h25.symm y₅ hy5b hy5v hmem
      · exact hnot_other b₅ hb5L3 b₃ hb3L3 h35.symm y₅ hy5b hy5v hmem
      · exact hnot_other b₅ hb5L3 b₄ hb4L3 h45.symm y₅ hy5b hy5v hmem
    · intro hk; exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
  have hf_inj : Function.Injective fFn := by
    intro k₁ k₂ hEq
    have hsig : ∀ i : Fin 6, k₁ ∈ canonB4 i ↔ k₂ ∈ canonB4 i := fun i => by
      rw [← hf_mem_block k₁ i, ← hf_mem_block k₂ i, hEq]
    rcases canonB4_sep k₁ k₂ hsig with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact (hxy0 hEq).elim
    · exact (hxy0 hEq.symm).elim
    · exact (hxy1 hEq).elim
    · exact (hxy1 hEq.symm).elim
    · exact (hxy2 hEq).elim
    · exact (hxy2 hEq.symm).elim
    · exact (hxy3 hEq).elim
    · exact (hxy3 hEq.symm).elim
    · exact (hxy4 hEq).elim
    · exact (hxy4 hEq.symm).elim
    · exact (hxy5 hEq).elim
    · exact (hxy5 hEq.symm).elim
  let f : Fin 13 ≃ Fin 13 := Equiv.ofBijective fFn (Finite.injective_iff_bijective.mp hf_inj)
  have hL3_img : L.filter (fun b => 3 ≤ b.card) =
      Finset.univ.image (fun i : Fin 6 => (canonB4 i).image f) := by
    change L3 = _
    rw [hL3_enum]
    ext b
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, hB_map 0⟩
      · exact ⟨1, hB_map 1⟩
      · exact ⟨2, hB_map 2⟩
      · exact ⟨3, hB_map 3⟩
      · exact ⟨4, hB_map 4⟩
      · exact ⟨5, hB_map 5⟩
    · rintro ⟨i, rfl⟩
      have hf_coe : (f : Fin 13 → Fin 13) = fFn := rfl
      rw [hf_coe]
      fin_cases i
      · exact Or.inl (hB_map 0)
      · exact Or.inr (Or.inl (hB_map 1))
      · exact Or.inr (Or.inr (Or.inl (hB_map 2)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hB_map 3))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hB_map 4)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hB_map 5)))))
  exact color_of_canon_6star hsize hlin hcov f hL3_img

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4 := by
  intro h1 h2 L hsize hlin hcov hcore h55 hL3_6 hL3_11 hle5 hnot5 hw13
  by_cases h6 : (L.filter fun b => 3 ≤ b.card).card = 6
  · exact color_of_card_L3_eq_six_w13 hsize hlin hcov hle5 h55 h6 hnot5 hw13
  have hL3_7 : 7 ≤ (L.filter fun b => 3 ≤ b.card).card := by omega
  have h5core := exists_five_core (L.filter fun b => 3 ≤ b.card) hnot5
  by_cases hstar6 : ∃ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 6
  · obtain ⟨v, hv6⟩ := hstar6
    have htri := (deg_L3_le_six_and_triples hlin v).2 hv6
    exact h1 L hsize hlin hcov hcore h55 hL3_7 hL3_11 hle5 ⟨v, hv6, htri⟩ hnot5 h5core hw13
  · push Not at hstar6
    have hdeg5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5 := by
      intro v
      have hle6 := (deg_L3_le_six_and_triples hlin v).1
      have hne6 := hstar6 v
      omega
    exact h2 L hsize hlin hcov hcore h55 hL3_7 hL3_11 hle5 hdeg5 hnot5 h5core hw13

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
