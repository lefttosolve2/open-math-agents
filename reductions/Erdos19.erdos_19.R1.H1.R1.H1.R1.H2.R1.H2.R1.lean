import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1

-- Reduction Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H2.R1 of Erdos Problem 19 — erdos 19 (step R1.H1.R1.H1.R1.H2.R1.H2)

/-!
# Reduction of `Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H2` (`n = 11` all-triples core)

Closes analytically inside `main` (zero `sorry`, standard axioms only):
1. **Color-Class Matching Absorption + Vizing on the Maximal Peeled Core**
   (`color_of_absorbed_vizing_on_core`): lifts any `k`-coloring of `L_{≥3}` together with
   `k` pairwise-disjoint matchings of 2-blocks absorbed into the `k` color classes whose
   residual 2-block graph satisfies `k + Δ(R) + 1 ≤ 11` to a full 11-coloring of `L`,
   using Vizing's theorem (`E19Agent9.vizing_edge_coloring`) and greedy core lifting
   (`E19H2Core.exists_maximal_peeled_core`).
2. **Exact 4-Class Tutte Absorption + Vizing Theorem on `Fin 11`**
   (`color_of_four_classes_n11`): closes 100% of all `|L_3| = 4` spaces and 100% of all
   `|L_3| = 5` spaces containing two disjoint triples via a 4-step Tutte matching induction
   (`E19Agent9Tutte.tutte_cover_with_deficiency`) with an exact `5 + 4 + 4 = 13 < 15`
   bipartite pair-counting obstruction bound at step `j = 3`, followed by Vizing's theorem.
3. **Complete Classification & Exact 11-Coloring of 5 Pairwise-Intersecting Triples on `Fin 11`**
   (`color_m5_pairwise_intersecting_n11`): proves that 5 pairwise-intersecting triples on
   `Fin 11` are isomorphic either to the 5-star covering all 11 points or to the unique
   7-point Sub-Fano (Pasch + 1) configuration (via the degree-sequence equations
   `∑ d(v) = 15`, `∑ C(d(v), 2) = 10`, `d(v) ≤ 3`), and transports kernel-verified
   11-colorings for both canonical configurations.

Splits the remaining `n = 11` all-triples core (strictly outside peeled-core matching-absorption
Vizing and with `6 ≤ |L_3|`) into two clean subgoals:
- `H1`: low-density non-absorbable `n = 11` all-triples core (`6 ≤ |L_3| ≤ 10`);
- `H2`: high-density non-absorbable `n = 11` all-triples core (`11 ≤ |L_3|`).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- H1: Low-density `n = 11` all-triples core (`6 ≤ |L_3| ≤ 10`), outside peeled-core
matching-absorption Vizing. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 11))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 11, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      (∀ a ∈ S, 11 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (ms : Fin k → Finset (Finset (Fin 11))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ j, ∀ e ∈ ms j, e ∈ S ∧ e.card = 2) ∧
        (∀ j, ∀ e₁ ∈ ms j, ∀ e₂ ∈ ms j, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ j, ∀ e ∈ ms j, ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = j → Disjoint e A.1) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (ms j₁) (ms j₂)) ∧
        ∀ v : Fin 11, k + ((S.filter fun e => e.card = 2 ∧ v ∈ e) \
          (Finset.univ.biUnion ms)).card + 1 ≤ 11) →
    11 < L.card →
    6 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 10 →
    (∀ b ∈ L, b.card ≤ 3) →
    ∃ c : L → Fin 11, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: High-density `n = 11` all-triples core (`11 ≤ |L_3|`), outside peeled-core
matching-absorption Vizing. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 11))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 11, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      (∀ a ∈ S, 11 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (ms : Fin k → Finset (Finset (Fin 11))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ j, ∀ e ∈ ms j, e ∈ S ∧ e.card = 2) ∧
        (∀ j, ∀ e₁ ∈ ms j, ∀ e₂ ∈ ms j, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ j, ∀ e ∈ ms j, ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = j → Disjoint e A.1) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (ms j₁) (ms j₂)) ∧
        ∀ v : Fin 11, k + ((S.filter fun e => e.card = 2 ∧ v ∈ e) \
          (Finset.univ.biUnion ms)).card + 1 ≤ 11) →
    11 < L.card →
    11 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 3) →
    ∃ c : L → Fin 11, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

section Helpers

/- ## Part 1: Color-Class Matching Absorption + Vizing on a Peeled Core -/

private theorem color_of_absorbed_vizing_on_core {n k : ℕ} (hn : 0 < n)
    (L M : Finset (Finset (Fin n))) (hML : M ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (ms : Fin k → Finset (Finset (Fin n)))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hms_sub : ∀ j, ∀ e ∈ ms j, e ∈ M ∧ e.card = 2)
    (hms_disj : ∀ j, ∀ e₁ ∈ ms j, ∀ e₂ ∈ ms j, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hms_avoid : ∀ j, ∀ e ∈ ms j, ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = j → Disjoint e A.1)
    (hms_pair : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (ms j₁) (ms j₂))
    (hviz : ∀ v : Fin n, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \
      (Finset.univ.biUnion ms)).card + 1 ≤ n) :
    ∃ c : M → Fin n, ∀ A B : M, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have hk1 : k + 1 ≤ n := by
    have := hviz ⟨0, hn⟩
    omega
  let D : ℕ := n - 1 - k
  let U : Finset (Finset (Fin n)) := Finset.univ.biUnion ms
  let R : Finset (Finset (Fin n)) := (M.filter fun e => e.card = 2) \ U
  have hR_2 : ∀ e ∈ R, e.card = 2 := fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  have hR_deg : ∀ v : Fin n, (R.filter fun e => v ∈ e).card ≤ D := by
    intro v
    have hfilt : R.filter (fun e => v ∈ e) =
        (M.filter fun e => e.card = 2 ∧ v ∈ e) \ U := by
      ext e; simp only [R, Finset.mem_filter, Finset.mem_sdiff]; tauto
    rw [hfilt]
    have := hviz v
    dsimp only [D, U]
    omega
  obtain ⟨c2, hc2⟩ := E19Agent9.vizing_edge_coloring R D hR_2 hR_deg
  refine ⟨fun A =>
    if h3 : 3 ≤ A.1.card then
      let col := c3 ⟨A.1, Finset.mem_filter.mpr ⟨hML A.2, h3⟩⟩
      ⟨col.val, by have := col.isLt; omega⟩
    else if hU : ∃ j : Fin k, A.1 ∈ ms j then
      let j := Classical.choose hU
      ⟨j.val, by have := j.isLt; omega⟩
    else
      let h2 : A.1.card = 2 := by have := hsize A.1 (hML A.2); omega
      let hR : A.1 ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨A.2, h2⟩, by
        simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact hU⟩
      let col := c2 ⟨A.1, hR⟩
      ⟨k + col.val, by have := col.isLt; dsimp only [D] at *; omega⟩, ?_⟩
  intro A B hne hmeet hceq
  dsimp only at hceq
  by_cases hA3 : 3 ≤ A.1.card
  · rw [dif_pos hA3] at hceq
    by_cases hB3 : 3 ≤ B.1.card
    · rw [dif_pos hB3] at hceq
      have hval := Fin.mk.inj hceq
      exact hc3 ⟨A.1, Finset.mem_filter.mpr ⟨hML A.2, hA3⟩⟩
        ⟨B.1, Finset.mem_filter.mpr ⟨hML B.2, hB3⟩⟩
        (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet (Fin.ext hval)
    · rw [dif_neg hB3] at hceq
      by_cases hBU : ∃ j : Fin k, B.1 ∈ ms j
      · rw [dif_pos hBU] at hceq
        have hjB : B.1 ∈ ms (Classical.choose hBU) := Classical.choose_spec hBU
        have heq : c3 ⟨A.1, Finset.mem_filter.mpr ⟨hML A.2, hA3⟩⟩ = Classical.choose hBU :=
          Fin.ext (Fin.mk.inj hceq)
        have hdisj := hms_avoid (Classical.choose hBU) B.1 hjB
          ⟨A.1, Finset.mem_filter.mpr ⟨hML A.2, hA3⟩⟩ heq
        obtain ⟨x, hx⟩ := hmeet
        exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1
      · rw [dif_neg hBU] at hceq
        have hval := Fin.mk.inj hceq
        have hlt := (c3 ⟨A.1, Finset.mem_filter.mpr ⟨hML A.2, hA3⟩⟩).isLt
        omega
  · rw [dif_neg hA3] at hceq
    by_cases hAU : ∃ j : Fin k, A.1 ∈ ms j
    · rw [dif_pos hAU] at hceq
      have hjA : A.1 ∈ ms (Classical.choose hAU) := Classical.choose_spec hAU
      by_cases hB3 : 3 ≤ B.1.card
      · rw [dif_pos hB3] at hceq
        have heq : c3 ⟨B.1, Finset.mem_filter.mpr ⟨hML B.2, hB3⟩⟩ = Classical.choose hAU :=
          Fin.ext (Fin.mk.inj hceq).symm
        have hdisj := hms_avoid (Classical.choose hAU) A.1 hjA
          ⟨B.1, Finset.mem_filter.mpr ⟨hML B.2, hB3⟩⟩ heq
        obtain ⟨x, hx⟩ := hmeet
        exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
      · rw [dif_neg hB3] at hceq
        by_cases hBU : ∃ j : Fin k, B.1 ∈ ms j
        · rw [dif_pos hBU] at hceq
          have hjB : B.1 ∈ ms (Classical.choose hBU) := Classical.choose_spec hBU
          have heq : Classical.choose hAU = Classical.choose hBU := Fin.ext (Fin.mk.inj hceq)
          rw [← heq] at hjB
          have hdisj := hms_disj (Classical.choose hAU) A.1 hjA B.1 hjB
            (fun h => hne (Subtype.ext h))
          obtain ⟨x, hx⟩ := hmeet
          exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
        · rw [dif_neg hBU] at hceq
          have hval := Fin.mk.inj hceq
          have hlt := (Classical.choose hAU).isLt
          omega
    · rw [dif_neg hAU] at hceq
      by_cases hB3 : 3 ≤ B.1.card
      · rw [dif_pos hB3] at hceq
        have hval := Fin.mk.inj hceq
        have hlt := (c3 ⟨B.1, Finset.mem_filter.mpr ⟨hML B.2, hB3⟩⟩).isLt
        omega
      · rw [dif_neg hB3] at hceq
        by_cases hBU : ∃ j : Fin k, B.1 ∈ ms j
        · rw [dif_pos hBU] at hceq
          have hval := Fin.mk.inj hceq
          have hlt := (Classical.choose hBU).isLt
          omega
        · rw [dif_neg hBU] at hceq
          have hA2 : A.1.card = 2 := by have := hsize A.1 (hML A.2); omega
          have hB2 : B.1.card = 2 := by have := hsize B.1 (hML B.2); omega
          have hAR : A.1 ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨A.2, hA2⟩, by
            simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact hAU⟩
          have hBR : B.1 ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨B.2, hB2⟩, by
            simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact hBU⟩
          have hval := Fin.mk.inj hceq
          have heq2 : (c2 ⟨A.1, hAR⟩).val = (c2 ⟨B.1, hBR⟩).val := by omega
          exact hc2 ⟨A.1, hAR⟩ ⟨B.1, hBR⟩ (fun h => hne (Subtype.ext (Subtype.mk.inj h)))
            hmeet (Fin.ext heq2)

/- ## Part 2: Exact 4-Class Tutte Absorption + Vizing on Fin 11 -/

private lemma linear_space_deg_L2 (L : Finset (Finset (Fin 11)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 11, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3) (v : Fin 11) :
    ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card +
      2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 10 := by
  let L2v := (L.filter fun e => e.card = 2).filter fun e => v ∈ e
  let L3v := (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b
  let Lv := L.filter fun b => v ∈ b
  have hpart : Lv.biUnion (fun b => b.erase v) = Finset.univ.erase v := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, Lv, Finset.mem_filter]
    constructor
    · rintro ⟨b, ⟨_, _⟩, huv, _⟩; exact huv
    · intro huv
      obtain ⟨e, heL, hve, hue⟩ := hcov v u huv.symm
      exact ⟨e, ⟨heL, hve⟩, huv, hue⟩
  have hdisj : Set.PairwiseDisjoint (Lv : Set (Finset (Fin 11))) (fun b => b.erase v) := by
    intro a ha b hb hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hua hub
    have hva : v ∈ a := (Finset.mem_filter.mp ha).2
    have hvb : v ∈ b := (Finset.mem_filter.mp hb).2
    have huv : u ≠ v := (Finset.mem_erase.mp hua).1
    have hsub : ({u, v} : Finset (Fin 11)) ⊆ a ∩ b := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hua).2, (Finset.mem_erase.mp hub).2⟩
      · exact Finset.mem_inter.mpr ⟨hva, hvb⟩
    have hcard2 : 2 ≤ (a ∩ b).card := by
      calc 2 = ({u, v} : Finset (Fin 11)).card := (Finset.card_pair huv).symm
        _ ≤ (a ∩ b).card := Finset.card_le_card hsub
    have := hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
    omega
  have hsum := Finset.card_biUnion hdisj
  rw [hpart, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hsum
  have hLv_split : Lv = L2v ∪ L3v := by
    ext b
    simp only [Lv, L2v, L3v, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hbL, hvb⟩
      have h2 := hsize b hbL
      by_cases h : b.card = 2
      · exact Or.inl ⟨⟨hbL, h⟩, hvb⟩
      · exact Or.inr ⟨⟨hbL, by omega⟩, hvb⟩
    · rintro (⟨⟨hbL, _⟩, hvb⟩ | ⟨⟨hbL, _⟩, hvb⟩) <;> exact ⟨hbL, hvb⟩
  have hLv_disj : Disjoint L2v L3v := by
    rw [Finset.disjoint_left]
    intro b h1 h2
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
    omega
  rw [hLv_split, Finset.sum_union hLv_disj] at hsum
  have hsum2 : ∑ b ∈ L2v, (b.erase v).card = L2v.card := by
    calc ∑ b ∈ L2v, (b.erase v).card
        = ∑ _b ∈ L2v, 1 := Finset.sum_congr rfl fun b hb => by
            have hvb := (Finset.mem_filter.mp hb).2
            have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
            rw [Finset.card_erase_of_mem hvb, h2]
      _ = L2v.card := by simp
  have hsum3 : ∑ b ∈ L3v, (b.erase v).card = 2 * L3v.card := by
    calc ∑ b ∈ L3v, (b.erase v).card
        = ∑ _b ∈ L3v, 2 := Finset.sum_congr rfl fun b hb => by
            have hvb := (Finset.mem_filter.mp hb).2
            have hbL := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
            have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
            have hle := hle3 b hbL
            rw [Finset.card_erase_of_mem hvb]; omega
      _ = 2 * L3v.card := by simp [Nat.mul_comm]
  rw [hsum2, hsum3] at hsum
  dsimp only [L2v, L3v] at hsum
  omega

private def graphOnU {n : ℕ} (E : Finset (Finset (Fin n))) (U : Finset (Fin n)) :
    SimpleGraph {v : Fin n // v ∈ U} where
  Adj := fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (Fin n)) ∈ E
  symm := ⟨fun x y ⟨hne, he⟩ => ⟨hne.symm, by rw [Finset.pair_comm]; exact he⟩⟩
  loopless := ⟨fun x ⟨hne, _⟩ => hne rfl⟩

private lemma matching_from_tutte_cover {n : ℕ}
    (E : Finset (Finset (Fin n))) (U T : Finset (Fin n))
    (_hE2 : ∀ e ∈ E, e.card = 2)
    (hTU : T ⊆ U)
    (htutte : ∀ S : Finset {v : Fin n // v ∈ U},
      let GS := ((⊤ : (graphOnU E U).Subgraph).deleteVerts (S : Set {v : Fin n // v ∈ U})).coe
      ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1.1 ∈ T}).ncard ≤ S.card) :
    ∃ M ⊆ E,
      (∀ e ∈ M, e ⊆ U) ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ v ∈ T, ∃ e ∈ M, v ∈ e) := by
  let V := {v : Fin n // v ∈ U}
  let G : SimpleGraph V := graphOnU E U
  let TV : Finset V := Finset.univ.filter fun x : V => x.1 ∈ T
  have htutte' : ∀ S : Finset V,
      let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
      ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ TV}).ncard ≤ S.card + 0 := by
    intro S
    have h := htutte S
    have hset : ∀ GS : SimpleGraph ↑((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts,
        {c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ TV} =
        {c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1.1 ∈ T} := fun GS => by
      ext c; simp [TV]
    simpa only [Nat.add_zero, hset] using h
  obtain ⟨Msub, hMmatch, hMcov⟩ := E19Agent9Tutte.tutte_cover_with_deficiency G TV 0 htutte'
  have hT_all : ∀ x ∈ TV, x ∈ Msub.verts := by
    intro x hx
    by_contra hxnot
    have hpos : 0 < (TV.filter fun v => v ∉ Msub.verts).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxnot⟩⟩
    omega
  let M : Finset (Finset (Fin n)) :=
    E.filter fun e => ∃ (x y : V), Msub.Adj x y ∧ e = {x.1, y.1}
  refine ⟨M, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨_, x, y, _, rfl⟩ := Finset.mem_filter.mp he
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact x.2
    · exact y.2
  · intro e₁ he₁ e₂ he₂ hne
    obtain ⟨_, x₁, y₁, hA₁, rfl⟩ := Finset.mem_filter.mp he₁
    obtain ⟨_, x₂, y₂, hA₂, rfl⟩ := Finset.mem_filter.mp he₂
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have hM_uniq : ∀ a b c : V, Msub.Adj a b → Msub.Adj a c → b = c := by
      intro a b c hab hac
      have ha : a ∈ Msub.verts := Msub.edge_vert hab
      obtain ⟨w, _, huniq⟩ := hMmatch ha
      exact (huniq b hab).trans (huniq c hac).symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
    · have hx : x₁ = x₂ := Subtype.ext h
      subst hx
      have hy : y₁ = y₂ := hM_uniq x₁ y₁ y₂ hA₁ hA₂
      subst hy; exact hne rfl
    · have hxy : x₁ = y₂ := Subtype.ext h
      subst hxy
      have hy : y₁ = x₂ := hM_uniq x₁ y₁ x₂ hA₁ hA₂.symm
      subst hy; exact hne (Finset.pair_comm _ _)
    · have hyx : y₁ = x₂ := Subtype.ext h
      subst hyx
      have hx : x₁ = y₂ := hM_uniq y₁ x₁ y₂ hA₁.symm hA₂
      subst hx; exact hne (Finset.pair_comm _ _)
    · have hy : y₁ = y₂ := Subtype.ext h
      subst hy
      have hx : x₁ = x₂ := hM_uniq y₁ x₁ x₂ hA₁.symm hA₂.symm
      subst hx; exact hne rfl
  · intro v hvT
    have hvU : v ∈ U := hTU hvT
    have hx : (⟨v, hvU⟩ : V) ∈ Msub.verts :=
      hT_all ⟨v, hvU⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvT⟩)
    obtain ⟨y, hyAdj, _⟩ := hMmatch hx
    have hGadj : G.Adj ⟨v, hvU⟩ y := Msub.adj_sub hyAdj
    refine ⟨{v, y.1}, Finset.mem_filter.mpr ⟨hGadj.2, ⟨v, hvU⟩, y, hyAdj, rfl⟩,
      Finset.mem_insert_self _ _⟩

private lemma pair_card_mul_le_two_of_card_three {α : Type*} [DecidableEq α]
    (b A B : Finset α) (hb : b.card = 3) (hdisj : Disjoint A B) :
    (b ∩ A).card * (b ∩ B).card ≤ 2 := by
  have hsum : (b ∩ A).card + (b ∩ B).card ≤ 3 := by
    have hdisj' : Disjoint (b ∩ A) (b ∩ B) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    calc (b ∩ A).card + (b ∩ B).card
        = ((b ∩ A) ∪ (b ∩ B)).card := (Finset.card_union_of_disjoint hdisj').symm
      _ ≤ b.card := Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      _ = 3 := hb
  have h1 : (b ∩ A).card ≤ 3 := by omega
  have h2 : (b ∩ B).card ≤ 3 := by omega
  interval_cases (b ∩ A).card <;> interval_cases (b ∩ B).card <;> omega

private lemma triple_cross_pairs_bound (b C₁ W : Finset (Fin 11))
    (hb : b.card = 3) (hCW : Disjoint C₁ W) :
    ((C₁ ×ˢ W).filter fun p => p.1 ∈ b ∧ p.2 ∈ b).card ≤
      if (b ∩ W).card = 0 ∨ (b ∩ W).card = 3 then 0 else 2 := by
  have hcard : ((C₁ ×ˢ W).filter fun p => p.1 ∈ b ∧ p.2 ∈ b).card =
      (b ∩ C₁).card * (b ∩ W).card := by
    have heq : (C₁ ×ˢ W).filter (fun p => p.1 ∈ b ∧ p.2 ∈ b) = (b ∩ C₁) ×ˢ (b ∩ W) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
      tauto
    rw [heq, Finset.card_product]
  rw [hcard]
  have hsum : (b ∩ C₁).card + (b ∩ W).card ≤ 3 := by
    have hdisj' : Disjoint (b ∩ C₁) (b ∩ W) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hCW (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    calc (b ∩ C₁).card + (b ∩ W).card
        = ((b ∩ C₁) ∪ (b ∩ W)).card := (Finset.card_union_of_disjoint hdisj').symm
      _ ≤ b.card := Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      _ = 3 := hb
  split_ifs with h
  · rcases h with h0 | h3
    · rw [h0, mul_zero]
    · have : (b ∩ C₁).card = 0 := by omega
      rw [this, zero_mul]
  · exact pair_card_mul_le_two_of_card_three b C₁ W hb hCW

private lemma matching_cross_pairs_bound (M : Finset (Finset (Fin 11)))
    (cov C₁ W : Finset (Fin 11))
    (hCW : Disjoint C₁ W)
    (hM2 : ∀ e ∈ M, e.card = 2)
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hM_avoid : ∀ e ∈ M, Disjoint e cov) :
    ((C₁ ×ˢ W).filter fun p => ∃ e ∈ M, p.1 ∈ e ∧ p.2 ∈ e).card ≤ (W \ cov).card := by
  let S := (C₁ ×ˢ W).filter fun p => ∃ e ∈ M, p.1 ∈ e ∧ p.2 ∈ e
  refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
  · intro p hp
    obtain ⟨hpCW, e, heM, _, hp2e⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_product.mp hpCW).2, ?_⟩
    exact Finset.disjoint_left.mp (hM_avoid e heM) hp2e
  · intro p₁ hp₁ p₂ hp₂ h2eq
    obtain ⟨hp₁CW, e₁, he₁M, hp₁1, hp₁2⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂CW, e₂, he₂M, hp₂1, hp₂2⟩ := Finset.mem_filter.mp hp₂
    have heeq : e₁ = e₂ := by
      by_contra hne
      have hdisj := hM_disj e₁ he₁M e₂ he₂M hne
      exact Finset.disjoint_left.mp hdisj hp₁2 (h2eq ▸ hp₂2)
    subst heeq
    have hne1 : p₁.1 ≠ p₁.2 := fun h =>
      Finset.disjoint_left.mp hCW (Finset.mem_product.mp hp₁CW).1 (h ▸ (Finset.mem_product.mp hp₁CW).2)
    have he_pair : e₁ = {p₁.1, p₁.2} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hne1, hM2 e₁ he₁M]
    have hp₂1_mem : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin 11)) := he_pair ▸ hp₂1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp₂1_mem
    have h1eq : p₁.1 = p₂.1 := by
      rcases hp₂1_mem with h | h
      · exact h.symm
      · exfalso
        exact Finset.disjoint_left.mp hCW (Finset.mem_product.mp hp₂CW).1
          (h ▸ (Finset.mem_product.mp hp₁CW).2)
    exact Prod.ext h1eq h2eq

private lemma card_sdiff_sub {α : Type*} [DecidableEq α] {s t : Finset α} (h : t ⊆ s) :
    (s \ t).card = s.card - t.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]

private lemma card_sdiff_eq_of_card_three_inter (W cov : Finset (Fin 11)) :
    (W \ cov).card + (cov ∩ W).card = W.card := by
  have h1 := Finset.card_sdiff_add_card_inter W cov
  rw [Finset.inter_comm] at h1
  exact h1

private lemma step_cross_pairs_le_four (b : Finset (Fin 11))
    (M : Finset (Finset (Fin 11))) (C₁ W : Finset (Fin 11))
    (hb : b.card = 3) (hW3 : W.card = 3) (hCW : Disjoint C₁ W)
    (hM2 : ∀ e ∈ M, e.card = 2)
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hM_avoid : ∀ e ∈ M, Disjoint e b) :
    ((C₁ ×ˢ W).filter fun p => p.1 ∈ b ∧ p.2 ∈ b).card +
      ((C₁ ×ˢ W).filter fun p => ∃ e ∈ M, p.1 ∈ e ∧ p.2 ∈ e).card ≤ 4 := by
  have h1 := triple_cross_pairs_bound b C₁ W hb hCW
  have h2 := matching_cross_pairs_bound M b C₁ W hCW hM2 hM_disj hM_avoid
  have h3 := card_sdiff_eq_of_card_three_inter W b
  split_ifs at h1 with h03
  · omega
  · omega

private lemma step0_two_triples_cross_pairs_le_five (b₁ b₂ : Finset (Fin 11))
    (M : Finset (Finset (Fin 11))) (C₁ W : Finset (Fin 11))
    (hb₁ : b₁.card = 3) (hb₂ : b₂.card = 3) (hdisj12 : Disjoint b₁ b₂)
    (hW3 : W.card = 3) (hCW : Disjoint C₁ W)
    (hM2 : ∀ e ∈ M, e.card = 2)
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hM_avoid : ∀ e ∈ M, Disjoint e (b₁ ∪ b₂)) :
    ((C₁ ×ˢ W).filter fun p => p.1 ∈ b₁ ∧ p.2 ∈ b₁).card +
      ((C₁ ×ˢ W).filter fun p => p.1 ∈ b₂ ∧ p.2 ∈ b₂).card +
      ((C₁ ×ˢ W).filter fun p => ∃ e ∈ M, p.1 ∈ e ∧ p.2 ∈ e).card ≤ 5 := by
  have h1 := triple_cross_pairs_bound b₁ C₁ W hb₁ hCW
  have h2 := triple_cross_pairs_bound b₂ C₁ W hb₂ hCW
  have hM := matching_cross_pairs_bound M (b₁ ∪ b₂) C₁ W hCW hM2 hM_disj hM_avoid
  have h3 := card_sdiff_eq_of_card_three_inter W (b₁ ∪ b₂)
  have hun : ((b₁ ∪ b₂) ∩ W).card = (b₁ ∩ W).card + (b₂ ∩ W).card := by
    rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_left.mp hdisj12 (Finset.mem_inter.mp hx1).1 (Finset.mem_inter.mp hx2).1
  rw [hun] at h3
  split_ifs at h1 h2 <;> omega

private lemma deg_in_U_ge_sub_cov {E : Finset (Finset (Fin 11))} {U : Finset (Fin 11)}
    (hE2 : ∀ e ∈ E, e.card = 2) (v : Fin 11) (hv : v ∈ U) :
    (E.filter fun e => v ∈ e).card ≤
      ((U.erase v).filter fun u => ({v, u} : Finset (Fin 11)) ∈ E).card +
        (Finset.univ \ U).card := by
  let Ev := E.filter fun e => v ∈ e
  let other : Finset (Fin 11) → Fin 11 := fun e =>
    if h : (e.erase v).Nonempty then h.choose else v
  have hother_mem : ∀ e ∈ Ev, other e ≠ v ∧ e = {v, other e} := by
    intro e he
    have heE : e ∈ E := (Finset.mem_filter.mp he).1
    have hve : v ∈ e := (Finset.mem_filter.mp he).2
    have hcard : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hve, hE2 e heE]
    have hne : (e.erase v).Nonempty := Finset.card_pos.mp (by omega)
    have hch : hne.choose ∈ e.erase v := hne.choose_spec
    have hneq : other e ≠ v := by
      dsimp only [other]; rw [dif_pos hne]; exact (Finset.mem_erase.mp hch).1
    have heq : e = {v, other e} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hve
        · dsimp only [other]; rw [dif_pos hne]; exact (Finset.mem_erase.mp hch).2
      · rw [Finset.card_pair hneq.symm, hE2 e heE]
    exact ⟨hneq, heq⟩
  let A := ((U.erase v).filter fun u => ({v, u} : Finset (Fin 11)) ∈ E) ∪ (Finset.univ \ U)
  have hle : Ev.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn other ?_ ?_
    · intro e he
      obtain ⟨hneq, heq⟩ := hother_mem e he
      by_cases hu : other e ∈ U
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hneq, hu⟩, ?_⟩)
        rw [← heq]; exact (Finset.mem_filter.mp he).1
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩)
    · intro e₁ he₁ e₂ he₂ heq
      rw [(hother_mem e₁ he₁).2, (hother_mem e₂ he₂).2, heq]
  exact hle.trans (Finset.card_union_le _ _)

set_option maxHeartbeats 1600000 in
/-- Exact 4-Class Tutte Absorption + Vizing on `Fin 11`: closes 100% of `|L_3| = 4` spaces and
100% of `|L_3| = 5` spaces containing two disjoint triples. -/
private theorem color_of_four_classes_n11 (L : Finset (Finset (Fin 11)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 11, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (C : Fin 4 → Finset (Finset (Fin 11)))
    (hC_sub : ∀ j, C j ⊆ L.filter fun b => 3 ≤ b.card)
    (hC_part : ∀ b ∈ L.filter (fun b => 3 ≤ b.card), ∃ j : Fin 4, b ∈ C j)
    (hC_disj_cls : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (C j₁) (C j₂))
    (hC_disj_in : ∀ j, ∀ a ∈ C j, ∀ b ∈ C j, a ≠ b → Disjoint a b)
    (hC0_shape : (∃ b₀, C 0 = {b₀}) ∨
      (∃ b₁ b₂, b₁ ≠ b₂ ∧ Disjoint b₁ b₂ ∧ C 0 = {b₁, b₂} ∧
        ∃ v : Fin 11, v ∉ b₁ ∪ b₂ ∧ ∃ b ∈ L.filter (fun b => 3 ≤ b.card), v ∈ b))
    (hC123 : ∀ j : Fin 4, j ≠ 0 → ∃ b, C j = {b}) :
    ∃ c : L → Fin 11, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  have hL2_2 : ∀ e ∈ L2, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  have hL3_3 : ∀ b ∈ L3, b.card = 3 := fun b hb => by
    have h1 := (Finset.mem_filter.mp hb).1
    have h2 := (Finset.mem_filter.mp hb).2
    have h3 := hle3 b h1; omega
  let cov : Fin 4 → Finset (Fin 11) := fun j => (C j).biUnion id
  have hcov_card_pos : ∀ j : Fin 4, j ≠ 0 → (cov j).card = 3 := by
    intro j hj
    obtain ⟨b, hb⟩ := hC123 j hj
    have hbL3 : b ∈ L3 := hC_sub j (hb ▸ Finset.mem_singleton_self b)
    simp [cov, hb, hL3_3 b hbL3]
  have hcov0_card : (cov 0).card = 3 ∨ (cov 0).card = 6 := by
    rcases hC0_shape with ⟨b₀, hb₀⟩ | ⟨b₁, b₂, _, hdisj, hb12, _⟩
    · left
      have hbL3 : b₀ ∈ L3 := hC_sub 0 (hb₀ ▸ Finset.mem_singleton_self b₀)
      simp [cov, hb₀, hL3_3 b₀ hbL3]
    · right
      have hb1L3 : b₁ ∈ L3 := hC_sub 0 (hb12 ▸ Finset.mem_insert_self b₁ _)
      have hb2L3 : b₂ ∈ L3 := hC_sub 0 (hb12 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂))
      have heq : cov 0 = b₁ ∪ b₂ := by simp [cov, hb12]
      rw [heq, Finset.card_union_of_disjoint hdisj, hL3_3 b₁ hb1L3, hL3_3 b₂ hb2L3]
  -- Count of remaining classes j' >= k containing v
  let r_rem : ℕ → Fin 11 → ℕ := fun k v =>
    (Finset.univ.filter fun j : Fin 4 => k ≤ j.val ∧ v ∈ cov j).card
  have hd_eq_r0 : ∀ v : Fin 11, (L3.filter fun b => v ∈ b).card = r_rem 0 v := by
    intro v
    dsimp only [r_rem]
    refine Finset.card_bij (fun b hb => Classical.choose (hC_part b (Finset.mem_filter.mp hb).1))
      ?_ ?_ ?_
    · intro b hb
      have hbL3 := (Finset.mem_filter.mp hb).1
      have hvb := (Finset.mem_filter.mp hb).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, ?_⟩
      exact Finset.mem_biUnion.mpr ⟨b, Classical.choose_spec (hC_part b hbL3), hvb⟩
    · intro b₁ hb₁ b₂ hb₂ hj
      have hb₁L3 := (Finset.mem_filter.mp hb₁).1
      have hb₂L3 := (Finset.mem_filter.mp hb₂).1
      have hvb₁ := (Finset.mem_filter.mp hb₁).2
      have hvb₂ := (Finset.mem_filter.mp hb₂).2
      have hm1 := Classical.choose_spec (hC_part b₁ hb₁L3)
      have hm2 := Classical.choose_spec (hC_part b₂ hb₂L3)
      rw [← hj] at hm2
      by_contra hne
      exact Finset.disjoint_left.mp (hC_disj_in _ b₁ hm1 b₂ hm2 hne) hvb₁ hvb₂
    · intro j hj
      obtain ⟨_, _, hvj⟩ := Finset.mem_filter.mp hj
      obtain ⟨b, hbCj, hvb⟩ := Finset.mem_biUnion.mp hvj
      have hbL3 : b ∈ L3 := hC_sub j hbCj
      refine ⟨b, Finset.mem_filter.mpr ⟨hbL3, hvb⟩, ?_⟩
      have hm := Classical.choose_spec (hC_part b hbL3)
      by_contra hne
      exact Finset.disjoint_left.mp (hC_disj_cls _ _ hne) hm hbCj
  have hr4 : ∀ v : Fin 11, r_rem 4 v = 0 := fun v => by
    dsimp only [r_rem]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h; omega
  have hr_step : ∀ (k : ℕ) (hk : k < 4) (v : Fin 11),
      r_rem k v = r_rem (k + 1) v + (if v ∈ cov ⟨k, hk⟩ then 1 else 0) := by
    intro k hk v
    dsimp only [r_rem]
    let S1 := Finset.univ.filter fun j : Fin 4 => k + 1 ≤ j.val ∧ v ∈ cov j
    let S0 := Finset.univ.filter fun j : Fin 4 => k ≤ j.val ∧ v ∈ cov j
    by_cases hv : v ∈ cov ⟨k, hk⟩
    · rw [if_pos hv]
      have hnot : (⟨k, hk⟩ : Fin 4) ∉ S1 := by simp [S1]
      have heq : S0 = insert ⟨k, hk⟩ S1 := by
        ext j; simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨hjk, hvj⟩
          by_cases hkeq : j.val = k
          · exact Or.inl hkeq
          · exact Or.inr ⟨by omega, hvj⟩
        · rintro (hkeq | ⟨hjk, hvj⟩)
          · exact ⟨by omega, (Fin.ext hkeq : j = ⟨k, hk⟩) ▸ hv⟩
          · exact ⟨by omega, hvj⟩
      change S0.card = S1.card + 1
      rw [heq, Finset.card_insert_of_notMem hnot, add_comm]
    · rw [if_neg hv, add_zero]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hjk, hvj⟩
        refine ⟨?_, hvj⟩
        by_contra hlt
        exact hv ((Fin.ext (by dsimp only; omega) : j = ⟨k, hk⟩) ▸ hvj)
      · rintro ⟨hjk, hvj⟩; exact ⟨by omega, hvj⟩
  have hr_le_rem : ∀ (k : ℕ) (hk : k < 4) (v : Fin 11),
      v ∉ cov ⟨k, hk⟩ → r_rem k v ≤ 3 - k := by
    intro k hk v hv
    have hsub : Finset.univ.filter (fun j : Fin 4 => k ≤ j.val ∧ v ∈ cov j) ⊆
        Finset.univ.filter (fun j : Fin 4 => k + 1 ≤ j.val) := by
      intro j hj
      obtain ⟨_, hjk, hvj⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hlt
      exact hv ((Fin.ext (by dsimp only; omega) : j = ⟨k, hk⟩) ▸ hvj)
    have hcard : (Finset.univ.filter fun j : Fin 4 => k + 1 ≤ j.val).card = 3 - k := by
      interval_cases k <;> decide
    exact (Finset.card_le_card hsub).trans (le_of_eq hcard)
  -- Main 4-step Tutte induction
  have hind : ∀ (k : ℕ) (hk4 : k ≤ 4),
      ∃ (E : Finset (Finset (Fin 11))) (ms : Fin k → Finset (Finset (Fin 11))),
        E ⊆ L2 ∧
        (∀ i : Fin k, ms i ⊆ L2) ∧
        (∀ i : Fin k, ∀ e ∈ ms i, Disjoint e (cov ⟨i.val, lt_of_lt_of_le i.isLt hk4⟩)) ∧
        (∀ i : Fin k, ∀ e₁ ∈ ms i, ∀ e₂ ∈ ms i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → Disjoint (ms i₁) (ms i₂)) ∧
        (∀ i : Fin k, Disjoint (ms i) E) ∧
        (∀ e ∈ L2, e ∈ E ∨ ∃ i : Fin k, e ∈ ms i) ∧
        (∀ v : Fin 11, (E.filter fun e => v ∈ e).card + r_rem k v ≤ 10 - k) ∧
        (∀ v : Fin 11, (L2.filter fun e => v ∈ e).card ≤ (E.filter fun e => v ∈ e).card +
          (Finset.univ.filter fun i : Fin k => v ∉ cov ⟨i.val, lt_of_lt_of_le i.isLt hk4⟩).card) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨L2, fun i => Fin.elim0 i, Subset.rfl, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun e he => Or.inl he, ?_, ?_⟩
      · intro v
        have hdeg := linear_space_deg_L2 L hsize hlin hcov hle3 v
        change (L2.filter fun e => v ∈ e).card + 2 * (L3.filter fun b => v ∈ b).card = 10 at hdeg
        rw [hd_eq_r0 v] at hdeg
        omega
      · intro v; simp
    | succ k ih =>
      intro hk4
      have hk_lt : k < 4 := by omega
      obtain ⟨E, ms, hEL2, hmsL2, hms_av, hms_disj, hms_pair, hms_disjE, hcovE, hinv, hloss⟩ := ih (by omega)
      let jk : Fin 4 := ⟨k, hk_lt⟩
      let U : Finset (Fin 11) := Finset.univ \ cov jk
      let T : Finset (Fin 11) := U.filter fun v => (E.filter fun e => v ∈ e).card + r_rem k v = 10 - k
      have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => hL2_2 e (hEL2 he)
      have hTU : T ⊆ U := Finset.filter_subset _ _
      -- Verify Tutte's condition for (E[U], T) with d = 0
      have htutte : ∀ S : Finset {v : Fin 11 // v ∈ U},
          let GS := ((⊤ : (graphOnU E U).Subgraph).deleteVerts (S : Set {v : Fin 11 // v ∈ U})).coe
          ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1.1 ∈ T}).ncard ≤ S.card := by
        intro S
        let V := {v : Fin 11 // v ∈ U}
        let G : SimpleGraph V := graphOnU E U
        let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
        let VGS := ↑((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts
        let compFin : GS.ConnectedComponent → Finset VGS := fun c =>
          Finset.univ.filter fun x : VGS => x ∈ c.supp
        have hcomp_ncard : ∀ c : GS.ConnectedComponent, c.supp.ncard = (compFin c).card := fun c => by
          rw [← Set.ncard_coe_finset (compFin c)]
          congr 1; ext x; simp only [compFin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and]
        let Q : Finset GS.ConnectedComponent :=
          Finset.univ.filter fun c : GS.ConnectedComponent =>
            Odd (compFin c).card ∧ ∀ x ∈ compFin c, x.1.1 ∈ T
        have hQ_eq : ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1.1 ∈ T}).ncard = Q.card := by
          rw [← Set.ncard_coe_finset Q]
          congr 1; ext c
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, Q, Finset.mem_filter, Finset.mem_univ,
            true_and, SimpleGraph.oddComponents, hcomp_ncard c, compFin]
          exact Iff.rfl
        change ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1.1 ∈ T}).ncard ≤ S.card
        rw [hQ_eq]
        -- Helper: for any x ∈ compFin c with c ∈ Q, G-degree of x.1 ≤ S.card + (compFin c).card - 1
        have hcomp_deg_le : ∀ c ∈ Q, ∀ x : VGS, x ∈ c.supp →
            (Finset.univ.filter fun y : V => G.Adj x.1 y).card + 1 ≤ S.card + (compFin c).card := by
          intro c hc x hx
          have hsub : (Finset.univ.filter fun y : V => G.Adj x.1 y) ⊆
              (S ∪ ((compFin c).image Subtype.val).erase x.1) := by
            intro y hy
            have hadj : G.Adj x.1 y := (Finset.mem_filter.mp hy).2
            by_cases hyS : y ∈ S
            · exact Finset.mem_union_left _ hyS
            · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hadj.1.symm, ?_⟩)
              let y' : VGS := ⟨y, Set.mem_univ y, hyS⟩
              refine Finset.mem_image.mpr ⟨y', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              have hGSadj : GS.Adj x y' := ⟨x.2, y'.2, hadj⟩
              have hreach : GS.Reachable x y' := hGSadj.reachable
              have hce : GS.connectedComponentMk x = c := hx
              exact hce ▸ (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm
          have hx_in : x.1 ∈ (compFin c).image Subtype.val :=
            Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
          have hle1 := Finset.card_le_card hsub
          have hle2 := Finset.card_union_le S (((compFin c).image Subtype.val).erase x.1)
          have hcard_er : (((compFin c).image Subtype.val).erase x.1).card + 1 =
              (compFin c).card := by
            rw [Finset.card_erase_add_one hx_in, Finset.card_image_of_injective _ Subtype.val_injective]
          omega
        have hQ_sum : ∑ c ∈ Q, (compFin c).card ≤ U.card - S.card := by
          have hdisj_Q : Set.PairwiseDisjoint (Q : Set GS.ConnectedComponent)
              (fun c => (compFin c).image Subtype.val) := by
            intro c₁ _ c₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro v hv₁ hv₂
            obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hv₁
            obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp hv₂
            have hxeq : x₁ = x₂ := Subtype.ext heq.symm
            subst hxeq
            have h1 : GS.connectedComponentMk x₁ = c₁ := (Finset.mem_filter.mp hx₁).2
            have h2 : GS.connectedComponentMk x₁ = c₂ := (Finset.mem_filter.mp hx₂).2
            exact hne (h1.symm.trans h2)
          have hsub_US : Q.biUnion (fun c => (compFin c).image Subtype.val) ⊆ Finset.univ \ S := by
            intro v hv
            obtain ⟨c, _, hvimg⟩ := Finset.mem_biUnion.mp hv
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hvimg
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2.2⟩
          have h1 := Finset.card_le_card hsub_US
          rw [Finset.card_biUnion hdisj_Q, card_sdiff_sub (Finset.subset_univ S),
            Finset.card_univ, Fintype.card_coe] at h1
          have h2 : ∑ c ∈ Q, ((compFin c).image Subtype.val).card =
              ∑ c ∈ Q, (compFin c).card :=
            Finset.sum_congr rfl fun c _ => Finset.card_image_of_injective _ Subtype.val_injective
          omega
        -- Split k = 0 vs k ∈ {1, 2, 3}
        by_cases hk0 : k = 0
        · -- Step k = 0: every v ∈ T has d(v) = 0, so v is universal in G!
          have hT_univ : ∀ x y : V, x.1 ∈ T → x ≠ y → G.Adj x y := by
            intro x y hxT hne
            have hx_eq := (Finset.mem_filter.mp hxT).2
            rw [hk0] at hx_eq
            have hdeg := linear_space_deg_L2 L hsize hlin hcov hle3 x.1
            change (L2.filter fun e => x.1 ∈ e).card + 2 * (L3.filter fun b => x.1 ∈ b).card = 10 at hdeg
            rw [hd_eq_r0 x.1] at hdeg
            have hEL2_le : (E.filter fun e => x.1 ∈ e).card ≤ (L2.filter fun e => x.1 ∈ e).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ hEL2)
            have hr0_zero : r_rem 0 x.1 = 0 := by omega
            have hd0 : (L3.filter fun b => x.1 ∈ b).card = 0 := by rw [hd_eq_r0, hr0_zero]
            have hE_eq_L2 : (E.filter fun e => x.1 ∈ e) = (L2.filter fun e => x.1 ∈ e) :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hEL2) (by omega)
            obtain ⟨e, heL, hxe, hye⟩ := hcov x.1 y.1 (fun h => hne (Subtype.ext h))
            have he2 : e.card = 2 := by
              by_contra hnot2
              have he3 : e ∈ L3 := Finset.mem_filter.mpr ⟨heL, by have := hsize e heL; omega⟩
              have hpos : 0 < (L3.filter fun b => x.1 ∈ b).card :=
                Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he3, hxe⟩⟩
              omega
            have he_pair : e = {x.1, y.1} := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption
              · rw [Finset.card_pair (fun h => hne (Subtype.ext h)), he2]
            have he_in_E : e ∈ E.filter fun e => x.1 ∈ e := by
              rw [hE_eq_L2]; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heL, he2⟩, hxe⟩
            exact ⟨hne, he_pair ▸ (Finset.mem_filter.mp he_in_E).1⟩
          by_cases hS0 : S.card = 0
          · have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
            by_contra hgt
            have hQpos : 0 < Q.card := by omega
            obtain ⟨c, hcQ⟩ := Finset.card_pos.mp hQpos
            have hc_mem := (Finset.mem_filter.mp hcQ).2
            obtain ⟨x, hx⟩ := c.nonempty_supp
            have hxT : x.1.1 ∈ T := hc_mem.2 x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
            -- Since S = ∅ and x is universal in G, c.supp contains EVERY vertex of GS!
            have hall : ∀ y : VGS, y ∈ c.supp := by
              intro y
              by_cases hxy : x = y
              · exact hxy ▸ hx
              · have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
                have hadj : GS.Adj x y := ⟨x.2, y.2, hT_univ x.1 y.1 hxT hne⟩
                have hce : GS.connectedComponentMk x = c := hx
                exact hce ▸ (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm
            have hU_card_eq : (compFin c).card = U.card := by
              have himg : (compFin c).image Subtype.val = Finset.univ := by
                ext v
                simp only [Finset.mem_image, Finset.mem_univ, iff_true, compFin, Finset.mem_filter, true_and]
                have hvS : v ∉ (S : Set V) := by simp [hSe]
                exact ⟨⟨v, Set.mem_univ v, hvS⟩, hall _, rfl⟩
              rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, Finset.card_univ, Fintype.card_coe]
            have hodd : Odd (compFin c).card := hc_mem.1
            have hU_card : U.card = 11 - (cov 0).card := by
              have hjk0 : jk = 0 := Fin.ext hk0
              dsimp only [U]
              rw [hjk0, card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
            rcases hcov0_card with hc3 | hc6
            · -- U.card = 8 is even, contradicting Odd (compFin c).card
              rw [hU_card_eq, hU_card, hc3] at hodd
              rcases hodd with ⟨m, hm⟩; omega
            · -- cov 0 = b₁ ∪ b₂ (size 6): by hC0_shape, some v ∈ U lies in a triple, so v ∉ T!
              rcases hC0_shape with ⟨b₀, hb₀⟩ | ⟨b₁, b₂, _, hdisj, hb12, v, hv_not, b, hbL3, hvb⟩
              · have hb0L3 : b₀ ∈ L3 := hC_sub 0 (hb₀ ▸ Finset.mem_singleton_self b₀)
                have : (cov 0).card = 3 := by simp [cov, hb₀, hL3_3 b₀ hb0L3]
                omega
              · have hvU : v ∈ U := by
                  have hjk0 : jk = 0 := Fin.ext hk0
                  have hcov_eq : cov 0 = b₁ ∪ b₂ := by simp [cov, hb12]
                  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [hjk0, hcov_eq]; exact hv_not⟩
                have hvS : (⟨v, hvU⟩ : V) ∉ (S : Set V) := by simp [hSe]
                let vx : VGS := ⟨⟨v, hvU⟩, Set.mem_univ _, hvS⟩
                have hv_in_c : vx ∈ compFin c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall vx⟩
                have hvT : v ∈ T := hc_mem.2 vx hv_in_c
                have hv_eq := (Finset.mem_filter.mp hvT).2
                rw [hk0] at hv_eq
                have hdeg := linear_space_deg_L2 L hsize hlin hcov hle3 v
                change (L2.filter fun e => v ∈ e).card + 2 * (L3.filter fun b => v ∈ b).card = 10 at hdeg
                rw [hd_eq_r0 v] at hdeg
                have hEL2_le : (E.filter fun e => v ∈ e).card ≤ (L2.filter fun e => v ∈ e).card :=
                  Finset.card_le_card (Finset.filter_subset_filter _ hEL2)
                have hr0_pos : 0 < r_rem 0 v := by
                  rw [← hd_eq_r0 v]; exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbL3, hvb⟩⟩
                omega
          · -- S.card ≥ 1: any two components in Q would be connected via T_univ, so Q.card ≤ 1 ≤ S.card
            have hQle1 : Q.card ≤ 1 := by
              refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => ?_
              have h1 := (Finset.mem_filter.mp hc₁).2
              have h2 := (Finset.mem_filter.mp hc₂).2
              obtain ⟨x₁, hx₁⟩ := c₁.nonempty_supp
              obtain ⟨x₂, hx₂⟩ := c₂.nonempty_supp
              by_cases hxeq : x₁ = x₂
              · subst hxeq; exact (hx₁ : GS.connectedComponentMk x₁ = c₁).symm.trans hx₂
              · have hadj : GS.Adj x₁ x₂ :=
                  ⟨x₁.2, x₂.2, hT_univ x₁.1 x₂.1 (h1.2 x₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁⟩))
                    (fun h => hxeq (Subtype.ext h))⟩
                have heq : GS.connectedComponentMk x₁ = GS.connectedComponentMk x₂ :=
                  SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
                exact (hx₁ : GS.connectedComponentMk x₁ = c₁).symm.trans (heq.trans hx₂)
            omega
        · -- Step k ∈ {1, 2, 3}: |cov jk| = 3 so |U| = 8 (EVEN!)
          have hjk_ne0 : jk ≠ 0 := fun h => hk0 (congrArg Fin.val h)
          have hcov_k3 : (cov jk).card = 3 := hcov_card_pos jk hjk_ne0
          have hU_card : U.card = 8 := by
            dsimp only [U]
            rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcov_k3]
          -- Every x ∈ T has G-degree ≥ 4
          have hT_deg4 : ∀ x : V, x.1 ∈ T → 4 ≤ (Finset.univ.filter fun y : V => G.Adj x y).card := by
            intro x hxT
            have hx_eq := (Finset.mem_filter.mp hxT).2
            have hx_notcov : x.1 ∉ cov jk := (Finset.mem_sdiff.mp x.2).2
            have hr_le := hr_le_rem k hk_lt x.1 hx_notcov
            have hdeg_E : 7 ≤ (E.filter fun e => x.1 ∈ e).card := by omega
            have hU_deg := deg_in_U_ge_sub_cov hE2 x.1 x.2
            have hsdiff_card : (Finset.univ \ U).card = 3 := by
              have : Finset.univ \ U = cov jk := by
                ext z; simp [U]
              rw [this, hcov_k3]
            have hbij : ((U.erase x.1).filter fun u => ({x.1, u} : Finset (Fin 11)) ∈ E).card =
                (Finset.univ.filter fun y : V => G.Adj x y).card := by
              refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).2⟩)
                ?_ ?_ ?_
              · intro u hu
                obtain ⟨hu_er, heE⟩ := Finset.mem_filter.mp hu
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, heE⟩
                intro h; exact (Finset.mem_erase.mp hu_er).1 (congrArg Subtype.val h).symm
              · intro u₁ _ u₂ _ h; exact congrArg Subtype.val h
              · intro y hy
                have hadj := (Finset.mem_filter.mp hy).2
                refine ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
                  ⟨fun h => hadj.1 (Subtype.ext h.symm), y.2⟩, hadj.2⟩, rfl⟩
            omega
          -- Every c ∈ Q has odd size and S.card + (compFin c).card ≥ 5
          have hQ_lb : ∀ c ∈ Q, Odd (compFin c).card ∧ 5 ≤ S.card + (compFin c).card := by
            intro c hc
            have hc_mem := (Finset.mem_filter.mp hc).2
            obtain ⟨x, hx⟩ := c.nonempty_supp
            have h1 := hcomp_deg_le c hc x hx
            have h2 := hT_deg4 x.1 (hc_mem.2 x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
            exact ⟨hc_mem.1, by omega⟩
          by_cases hS0 : S.card = 0
          · -- S = ∅: prove Q.card = 0!
            have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
            by_contra hgt
            have hQpos : 0 < Q.card := by omega
            obtain ⟨c, hcQ⟩ := Finset.card_pos.mp hQpos
            obtain ⟨hc_odd, hc_ge5⟩ := hQ_lb c hcQ
            have hc_le8 : (compFin c).card ≤ 8 := by
              have h1 := Finset.single_le_sum (f := fun d => (compFin d).card)
                (fun _ _ => Nat.zero_le _) hcQ
              omega
            -- Since (compFin c).card is odd and 5 ≤ (compFin c).card ≤ 8, either 5 or 7!
            have hc57 : (compFin c).card = 5 ∨ (compFin c).card = 7 := by
              rcases hc_odd with ⟨m, hm⟩; omega
            let C₁ : Finset (Fin 11) := (compFin c).image (fun x => x.1.1)
            have hC₁_sub : C₁ ⊆ U := by
              intro v hv
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
              exact x.1.2
            have hC₁_card : C₁.card = (compFin c).card := by
              refine Finset.card_image_of_injective _ ?_
              intro x₁ x₂ h; exact Subtype.ext (Subtype.ext h)
            have hC₁_T : C₁ ⊆ T := by
              intro v hv
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
              exact (Finset.mem_filter.mp hcQ).2.2 x hx
            let W : Finset (Fin 11) := U \ C₁
            have hCW_disj : Disjoint C₁ W := Finset.disjoint_sdiff
            have hCW_no_edge : ∀ u ∈ C₁, ∀ w ∈ W, ({u, w} : Finset (Fin 11)) ∉ E := by
              intro u hu w hw heE
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
              have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1
              have hwNotC : w ∉ C₁ := (Finset.mem_sdiff.mp hw).2
              have hne : x.1.1 ≠ w := fun h => hwNotC (h ▸ hu)
              have hwS : (⟨w, hwU⟩ : V) ∉ (S : Set V) := by simp [hSe]
              let wx : VGS := ⟨⟨w, hwU⟩, Set.mem_univ _, hwS⟩
              have hGSadj : GS.Adj x wx := ⟨x.2, wx.2, ⟨fun h => hne (congrArg Subtype.val h), heE⟩⟩
              have hx_c : GS.connectedComponentMk x = c := (Finset.mem_filter.mp hx).2
              have hw_c : wx ∈ compFin c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hx_c ▸ (SimpleGraph.ConnectedComponent.eq.mpr hGSadj.reachable).symm⟩
              exact hwNotC (Finset.mem_image.mpr ⟨wx, hw_c, rfl⟩)
            rcases hc57 with hc5 | hc7
            · -- |C₁| = 5, |W| = 3!
              have hC₁5 : C₁.card = 5 := hC₁_card.trans hc5
              have hW3 : W.card = 3 := by
                dsimp only [W]; rw [card_sdiff_sub hC₁_sub, hU_card, hC₁5]
              by_cases hk3 : k = 3
              · -- Step k = 3: all 5 * 3 = 15 pairs in C₁ × W must be covered by C 0..2 and ms 0..2 (≤ 5+4+4=13)!
                have htotal : (C₁ ×ˢ W).card = 15 := by rw [Finset.card_product, hC₁5, hW3]
                -- Every pair (u, w) ∈ C₁ × W is covered by some block in C 0..2 or some edge in ms 0..2
                have hcover_all : ∀ p ∈ C₁ ×ˢ W,
                    (∃ i : Fin 3, ∃ b ∈ C ⟨i.val, by omega⟩, p.1 ∈ b ∧ p.2 ∈ b) ∨
                    (∃ i : Fin k, ∃ e ∈ ms i, p.1 ∈ e ∧ p.2 ∈ e) := by
                  intro p hp
                  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
                  have hne : p.1 ≠ p.2 := fun h =>
                    Finset.disjoint_left.mp hCW_disj hp1 (h ▸ hp2)
                  obtain ⟨e, heL, hp1e, hp2e⟩ := hcov p.1 p.2 hne
                  by_cases he2 : e.card = 2
                  · have heL2 : e ∈ L2 := Finset.mem_filter.mpr ⟨heL, he2⟩
                    have he_pair : e = {p.1, p.2} := by
                      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
                      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                        rcases hz with rfl | rfl <;> assumption
                      · rw [Finset.card_pair hne, he2]
                    rcases hcovE e heL2 with heE | ⟨i, hemi⟩
                    · exact absurd (he_pair ▸ heE) (hCW_no_edge p.1 hp1 p.2 hp2)
                    · exact Or.inr ⟨i, e, hemi, hp1e, hp2e⟩
                  · have heL3 : e ∈ L3 := Finset.mem_filter.mpr ⟨heL, by have := hsize e heL; omega⟩
                    obtain ⟨j, hj⟩ := hC_part e heL3
                    have hj_ne3 : j.val ≠ 3 := by
                      intro h3
                      have hjeq : j = jk := Fin.ext (by dsimp only [jk]; omega)
                      rw [hjeq] at hj
                      have hp1_cov : p.1 ∈ cov jk := Finset.mem_biUnion.mpr ⟨e, hj, hp1e⟩
                      exact (Finset.mem_sdiff.mp (hC₁_sub hp1)).2 hp1_cov
                    exact Or.inl ⟨⟨j.val, by omega⟩, e, hj, hp1e, hp2e⟩
                -- Split the 15 pairs across steps i = 0, 1, 2
                let P0 := (C₁ ×ˢ W).filter fun p => (∃ b ∈ C 0, p.1 ∈ b ∧ p.2 ∈ b) ∨
                  (∃ e ∈ ms ⟨0, by omega⟩, p.1 ∈ e ∧ p.2 ∈ e)
                let P1 := (C₁ ×ˢ W).filter fun p => (∃ b ∈ C 1, p.1 ∈ b ∧ p.2 ∈ b) ∨
                  (∃ e ∈ ms ⟨1, by omega⟩, p.1 ∈ e ∧ p.2 ∈ e)
                let P2 := (C₁ ×ˢ W).filter fun p => (∃ b ∈ C 2, p.1 ∈ b ∧ p.2 ∈ b) ∨
                  (∃ e ∈ ms ⟨2, by omega⟩, p.1 ∈ e ∧ p.2 ∈ e)
                have hsub15 : C₁ ×ˢ W ⊆ P0 ∪ (P1 ∪ P2) := by
                  intro p hp
                  simp only [P0, P1, P2, Finset.mem_union, Finset.mem_filter]
                  rcases hcover_all p hp with ⟨i, b, hb, h1, h2⟩ | ⟨i, e, he, h1, h2⟩
                  · fin_cases i
                    · exact Or.inl ⟨hp, Or.inl ⟨b, hb, h1, h2⟩⟩
                    · exact Or.inr (Or.inl ⟨hp, Or.inl ⟨b, hb, h1, h2⟩⟩)
                    · exact Or.inr (Or.inr ⟨hp, Or.inl ⟨b, hb, h1, h2⟩⟩)
                  · have hi3 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
                    rcases hi3 with h0 | h1' | h2'
                    · have hEq : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hEq] at he
                      exact Or.inl ⟨hp, Or.inr ⟨e, he, h1, h2⟩⟩
                    · have hEq : i = ⟨1, by omega⟩ := Fin.ext h1'; rw [hEq] at he
                      exact Or.inr (Or.inl ⟨hp, Or.inr ⟨e, he, h1, h2⟩⟩)
                    · have hEq : i = ⟨2, by omega⟩ := Fin.ext h2'; rw [hEq] at he
                      exact Or.inr (Or.inr ⟨hp, Or.inr ⟨e, he, h1, h2⟩⟩)
                have hP0_le : P0.card ≤ 5 := by
                  rcases hC0_shape with ⟨b₀, hb₀⟩ | ⟨b₁, b₂, _, hdisj12, hb12, _⟩
                  · have hb03 : b₀.card = 3 := hL3_3 b₀ (hC_sub 0 (hb₀ ▸ Finset.mem_singleton_self b₀))
                    have hcov0_eq : cov 0 = b₀ := by simp [cov, hb₀]
                    have hsub : P0 ⊆ ((C₁ ×ˢ W).filter fun p => p.1 ∈ b₀ ∧ p.2 ∈ b₀) ∪
                        ((C₁ ×ˢ W).filter fun p => ∃ e ∈ ms ⟨0, by omega⟩, p.1 ∈ e ∧ p.2 ∈ e) := by
                      intro p hp
                      simp only [P0, Finset.mem_filter, Finset.mem_union] at hp ⊢
                      rcases hp with ⟨hpCW, ⟨b, hb, h1, h2⟩ | h⟩
                      · rw [hb₀, Finset.mem_singleton] at hb; subst hb
                        exact Or.inl ⟨hpCW, h1, h2⟩
                      · exact Or.inr ⟨hpCW, h⟩
                    have hbnd := step_cross_pairs_le_four b₀ (ms ⟨0, by omega⟩) C₁ W hb03 hW3 hCW_disj
                      (fun e he => hL2_2 e (hmsL2 _ he)) (hms_disj _)
                      (fun e he => hcov0_eq ▸ hms_av _ e he)
                    have hbnd' : ((C₁ ×ˢ W).filter fun p => p.1 ∈ b₀ ∧ p.2 ∈ b₀).card +
                        ((C₁ ×ˢ W).filter fun p => ∃ e ∈ ms ⟨0, by omega⟩, p.1 ∈ e ∧ p.2 ∈ e).card ≤ 4 := by
                      convert hbnd
                    exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)
                  · have hb13 : b₁.card = 3 := hL3_3 b₁ (hC_sub 0 (hb12 ▸ Finset.mem_insert_self _ _))
                    have hb23 : b₂.card = 3 := hL3_3 b₂ (hC_sub 0 (hb12 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                    have hcov0_eq : cov 0 = b₁ ∪ b₂ := by simp [cov, hb12]
                    have hsub : P0 ⊆ (((C₁ ×ˢ W).filter fun p => p.1 ∈ b₁ ∧ p.2 ∈ b₁) ∪
                        ((C₁ ×ˢ W).filter fun p => p.1 ∈ b₂ ∧ p.2 ∈ b₂)) ∪
                        ((C₁ ×ˢ W).filter fun p => ∃ e ∈ ms ⟨0, by omega⟩, p.1 ∈ e ∧ p.2 ∈ e) := by
                      intro p hp
                      simp only [P0, Finset.mem_filter, Finset.mem_union] at hp ⊢
                      rcases hp with ⟨hpCW, ⟨b, hb, h1, h2⟩ | h⟩
                      · rw [hb12, Finset.mem_insert, Finset.mem_singleton] at hb
                        rcases hb with rfl | rfl
                        · exact Or.inl (Or.inl ⟨hpCW, h1, h2⟩)
                        · exact Or.inl (Or.inr ⟨hpCW, h1, h2⟩)
                      · exact Or.inr ⟨hpCW, h⟩
                    have hbnd := step0_two_triples_cross_pairs_le_five b₁ b₂ (ms ⟨0, by omega⟩) C₁ W
                      hb13 hb23 hdisj12 hW3 hCW_disj
                      (fun e he => hL2_2 e (hmsL2 _ he)) (hms_disj _)
                      (fun e he => hcov0_eq ▸ hms_av _ e he)
                    have hu1 := Finset.card_union_le
                      (((C₁ ×ˢ W).filter fun p => p.1 ∈ b₁ ∧ p.2 ∈ b₁) ∪
                        ((C₁ ×ˢ W).filter fun p => p.1 ∈ b₂ ∧ p.2 ∈ b₂))
                      ((C₁ ×ˢ W).filter fun p => ∃ e ∈ ms ⟨0, by omega⟩, p.1 ∈ e ∧ p.2 ∈ e)
                    have hu2 := Finset.card_union_le
                      ((C₁ ×ˢ W).filter fun p => p.1 ∈ b₁ ∧ p.2 ∈ b₁)
                      ((C₁ ×ˢ W).filter fun p => p.1 ∈ b₂ ∧ p.2 ∈ b₂)
                    have hbnd' : ((C₁ ×ˢ W).filter fun p => p.1 ∈ b₁ ∧ p.2 ∈ b₁).card +
                        ((C₁ ×ˢ W).filter fun p => p.1 ∈ b₂ ∧ p.2 ∈ b₂).card +
                        ((C₁ ×ˢ W).filter fun p => ∃ e ∈ ms ⟨0, by omega⟩, p.1 ∈ e ∧ p.2 ∈ e).card ≤ 5 := by
                      convert hbnd
                    exact ((Finset.card_le_card hsub).trans hu1).trans (by omega)
                have hP1_le : P1.card ≤ 4 := by
                  obtain ⟨b₁, hb₁⟩ := hC123 1 (by decide)
                  have hb13 : b₁.card = 3 := hL3_3 b₁ (hC_sub 1 (hb₁ ▸ Finset.mem_singleton_self b₁))
                  have hcov1_eq : cov 1 = b₁ := by simp [cov, hb₁]
                  have hsub : P1 ⊆ ((C₁ ×ˢ W).filter fun p => p.1 ∈ b₁ ∧ p.2 ∈ b₁) ∪
                      ((C₁ ×ˢ W).filter fun p => ∃ e ∈ ms ⟨1, by omega⟩, p.1 ∈ e ∧ p.2 ∈ e) := by
                    intro p hp
                    simp only [P1, Finset.mem_filter, Finset.mem_union] at hp ⊢
                    rcases hp with ⟨hpCW, ⟨b, hb, h1, h2⟩ | h⟩
                    · rw [hb₁, Finset.mem_singleton] at hb; subst hb
                      exact Or.inl ⟨hpCW, h1, h2⟩
                    · exact Or.inr ⟨hpCW, h⟩
                  have hbnd := step_cross_pairs_le_four b₁ (ms ⟨1, by omega⟩) C₁ W hb13 hW3 hCW_disj
                    (fun e he => hL2_2 e (hmsL2 _ he)) (hms_disj _)
                    (fun e he => hcov1_eq ▸ hms_av _ e he)
                  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by convert hbnd; rfl)
                have hP2_le : P2.card ≤ 4 := by
                  obtain ⟨b₂, hb₂⟩ := hC123 2 (by decide)
                  have hb23 : b₂.card = 3 := hL3_3 b₂ (hC_sub 2 (hb₂ ▸ Finset.mem_singleton_self b₂))
                  have hcov2_eq : cov 2 = b₂ := by simp [cov, hb₂]
                  have hsub : P2 ⊆ ((C₁ ×ˢ W).filter fun p => p.1 ∈ b₂ ∧ p.2 ∈ b₂) ∪
                      ((C₁ ×ˢ W).filter fun p => ∃ e ∈ ms ⟨2, by omega⟩, p.1 ∈ e ∧ p.2 ∈ e) := by
                    intro p hp
                    simp only [P2, Finset.mem_filter, Finset.mem_union] at hp ⊢
                    rcases hp with ⟨hpCW, ⟨b, hb, h1, h2⟩ | h⟩
                    · rw [hb₂, Finset.mem_singleton] at hb; subst hb
                      exact Or.inl ⟨hpCW, h1, h2⟩
                    · exact Or.inr ⟨hpCW, h⟩
                  have hbnd := step_cross_pairs_le_four b₂ (ms ⟨2, by omega⟩) C₁ W hb23 hW3 hCW_disj
                    (fun e he => hL2_2 e (hmsL2 _ he)) (hms_disj _)
                    (fun e he => hcov2_eq ▸ hms_av _ e he)
                  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by convert hbnd; rfl)
                have hu := (Finset.card_le_card hsub15).trans
                  ((Finset.card_union_le P0 (P1 ∪ P2)).trans (Nat.add_le_add_left (Finset.card_union_le P1 P2) P0.card))
                omega
              · -- Step k ∈ {1, 2}: every v ∈ C₁ has deg_{G}(v) ≤ 4, forcing r_rem k v = 3 - k, hence C₁ ⊆ cov 3 (5 ≤ 3)!
                have hC₁_in_cov3 : C₁ ⊆ cov 3 := by
                  intro v hv
                  have hvT : v ∈ T := hC₁_T hv
                  have hvU : v ∈ U := hC₁_sub hv
                  have hv_eq := (Finset.mem_filter.mp hvT).2
                  have hdegU_le4 : ((U.erase v).filter fun u => ({v, u} : Finset (Fin 11)) ∈ E).card ≤ 4 := by
                    have hsub : (U.erase v).filter (fun u => ({v, u} : Finset (Fin 11)) ∈ E) ⊆ C₁.erase v := by
                      intro u hu
                      obtain ⟨hu_er, heE⟩ := Finset.mem_filter.mp hu
                      refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu_er).1, ?_⟩
                      by_contra huNotC
                      exact hCW_no_edge v hv u (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hu_er).2, huNotC⟩) heE
                    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hv, hC₁5])
                  have hU_deg := deg_in_U_ge_sub_cov hE2 v hvU
                  have hsdiff_card : (Finset.univ \ U).card = 3 := by
                    have : Finset.univ \ U = cov jk := by ext z; simp [U]
                    rw [this, hcov_k3]
                  have hr_ge : 3 - k ≤ r_rem k v := by omega
                  -- Since v ∉ cov jk, r_rem k v counts classes j > k containing v (at most 3 - k of them),
                  -- so EVERY j > k (in particular j = 3!) must contain v!
                  by_contra hvNot3
                  have hsub : Finset.univ.filter (fun j : Fin 4 => k ≤ j.val ∧ v ∈ cov j) ⊆
                      (Finset.univ.filter fun j : Fin 4 => k + 1 ≤ j.val).erase 3 := by
                    intro j hj
                    obtain ⟨_, hjk, hvj⟩ := Finset.mem_filter.mp hj
                    refine Finset.mem_erase.mpr ⟨fun h3 => hvNot3 (h3 ▸ hvj),
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                    by_contra hlt
                    exact (Finset.mem_sdiff.mp hvU).2 ((Fin.ext (by dsimp only [jk]; omega) : j = jk) ▸ hvj)
                  have hcard_er : ((Finset.univ.filter fun j : Fin 4 => k + 1 ≤ j.val).erase 3).card =
                      2 - k := by
                    interval_cases k <;> decide
                  have : r_rem k v ≤ 2 - k := (Finset.card_le_card hsub).trans (le_of_eq hcard_er)
                  omega
                have h5le3 := (Finset.card_le_card hC₁_in_cov3).trans (le_of_eq (hcov_card_pos 3 (by decide)))
                omega
            · -- |C₁| = 7, |W| = 1: the unique w ∈ W has deg_{G}(w) = 0, contradicting deg_{G}(w) ≥ 1!
              have hC₁7 : C₁.card = 7 := hC₁_card.trans hc7
              have hW1 : W.card = 1 := by
                dsimp only [W]; rw [card_sdiff_sub hC₁_sub, hU_card, hC₁7]
              obtain ⟨w, hwW⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
              have hwU : w ∈ U := (Finset.mem_sdiff.mp hwW).1
              have hw_deg0 : ((U.erase w).filter fun u => ({w, u} : Finset (Fin 11)) ∈ E).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro u hu heE
                have huU : u ∈ U := (Finset.mem_erase.mp hu).2
                have huw : u ≠ w := (Finset.mem_erase.mp hu).1
                have huC : u ∈ C₁ := by
                  by_contra huNotC
                  have huW : u ∈ W := Finset.mem_sdiff.mpr ⟨huU, huNotC⟩
                  have h2le : 2 ≤ W.card := by
                    calc 2 = ({u, w} : Finset (Fin 11)).card := (Finset.card_pair huw).symm
                      _ ≤ W.card := Finset.card_le_card (by
                        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                        rcases hz with rfl | rfl <;> assumption)
                  omega
                rw [Finset.pair_comm] at heE
                exact hCW_no_edge u huC w hwW heE
              have hU_deg := deg_in_U_ge_sub_cov hE2 w hwU
              have hsdiff_card : (Finset.univ \ U).card = 3 := by
                have : Finset.univ \ U = cov jk := by ext z; simp [U]
                rw [this, hcov_k3]
              have hEw_le3 : (E.filter fun e => w ∈ e).card ≤ 3 := by omega
              -- Bound loss of edges at w: deg_{L2}(w) = 10 - 2*d(w), and deg_{L2}(w) ≤ deg_E(w) + (k - past_cov(w))
              have hdegL2 := linear_space_deg_L2 L hsize hlin hcov hle3 w
              change (L2.filter fun e => w ∈ e).card + 2 * (L3.filter fun b => w ∈ b).card = 10 at hdegL2
              rw [hd_eq_r0 w] at hdegL2
              have hloss_w := hloss w
              -- r_rem 0 w = past_cov(w) + r_rem k w, and past_cov(w) + past_uncov(w) = k
              have hsplit_r0 : r_rem 0 w =
                  (Finset.univ.filter fun i : Fin k => w ∈ cov ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩).card +
                  r_rem k w := by
                dsimp only [r_rem]
                have hbij : (Finset.univ.filter fun i : Fin k => w ∈ cov ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩).card =
                    (Finset.univ.filter fun j : Fin 4 => j.val < k ∧ w ∈ cov j).card := by
                  refine Finset.card_bij (fun i _ => ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩) ?_ ?_ ?_
                  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt, (Finset.mem_filter.mp hi).2⟩
                  · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
                  · intro j hj
                    obtain ⟨_, hjk, hwj⟩ := Finset.mem_filter.mp hj
                    exact ⟨⟨j.val, hjk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj⟩, rfl⟩
                rw [hbij, ← Finset.card_union_of_disjoint]
                · congr 1; ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                  constructor
                  · rintro ⟨_, hw⟩
                    by_cases hlt : j.val < k
                    · exact Or.inl ⟨hlt, hw⟩
                    · exact Or.inr ⟨by omega, hw⟩
                  · rintro (⟨_, hw⟩ | ⟨_, hw⟩) <;> exact ⟨Nat.zero_le _, hw⟩
                · rw [Finset.disjoint_left]; intro j h1 h2
                  have := (Finset.mem_filter.mp h1).2.1
                  have := (Finset.mem_filter.mp h2).2.1; omega
              have hpart_k : (Finset.univ.filter fun i : Fin k => w ∈ cov ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩).card +
                  (Finset.univ.filter fun i : Fin k => w ∉ cov ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩).card = k := by
                rw [← Finset.card_union_of_disjoint]
                · have heq : (Finset.univ.filter fun i : Fin k => w ∈ cov ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩) ∪
                      (Finset.univ.filter fun i : Fin k => w ∉ cov ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩) = Finset.univ := by
                    ext i; simp [em]
                  rw [heq, Finset.card_univ, Fintype.card_fin]
                · rw [Finset.disjoint_left]; intro i h1 h2
                  exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
              have hr0_le3 : r_rem 0 w ≤ 3 := by
                have hnotcov : w ∉ cov jk := (Finset.mem_sdiff.mp hwU).2
                have hsub : Finset.univ.filter (fun j : Fin 4 => 0 ≤ j.val ∧ w ∈ cov j) ⊆
                    Finset.univ.erase jk := by
                  intro j hj
                  refine Finset.mem_erase.mpr ⟨fun h => hnotcov (h ▸ (Finset.mem_filter.mp hj).2.2),
                    Finset.mem_univ _⟩
                exact (Finset.card_le_card hsub).trans (by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
              have hrk_le := hr_le_rem k hk_lt w (Finset.mem_sdiff.mp hwU).2
              omega
          · -- S.card ≥ 1: impossible by pure size + oddness arithmetic!
            by_contra hgt
            have hQ_ge : S.card + 1 ≤ Q.card := by omega
            have hS_le : S.card ≤ 3 := by
              have h1 : Q.card ≤ ∑ c ∈ Q, (compFin c).card := by
                calc Q.card = ∑ _c ∈ Q, 1 := by simp
                  _ ≤ ∑ c ∈ Q, (compFin c).card := Finset.sum_le_sum fun c hc => by
                      obtain ⟨⟨m, hm⟩, _⟩ := hQ_lb c hc; omega
              omega
            have hS123 : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
            rcases hS123 with hS1 | hS2 | hS3
            · have hsum_ge : 5 * Q.card ≤ ∑ c ∈ Q, (compFin c).card := by
                calc 5 * Q.card = ∑ _c ∈ Q, 5 := by simp [Nat.mul_comm]
                  _ ≤ ∑ c ∈ Q, (compFin c).card := Finset.sum_le_sum fun c hc => by
                      obtain ⟨⟨m, hm⟩, hge⟩ := hQ_lb c hc; omega
              omega
            · have hsum_ge : 3 * Q.card ≤ ∑ c ∈ Q, (compFin c).card := by
                calc 3 * Q.card = ∑ _c ∈ Q, 3 := by simp [Nat.mul_comm]
                  _ ≤ ∑ c ∈ Q, (compFin c).card := Finset.sum_le_sum fun c hc => by
                      obtain ⟨⟨m, hm⟩, hge⟩ := hQ_lb c hc; omega
              omega
            · have hsum_ge : 3 * Q.card ≤ ∑ c ∈ Q, (compFin c).card := by
                calc 3 * Q.card = ∑ _c ∈ Q, 3 := by simp [Nat.mul_comm]
                  _ ≤ ∑ c ∈ Q, (compFin c).card := Finset.sum_le_sum fun c hc => by
                      obtain ⟨⟨m, hm⟩, hge⟩ := hQ_lb c hc; omega
              omega
      -- Apply Tutte matching cover to get matching M ⊆ E inside U covering T!
      obtain ⟨M, hME, hMU, hM_disj, hMT⟩ := matching_from_tutte_cover E U T hE2 hTU htutte
      let E' : Finset (Finset (Fin 11)) := E \ M
      let ms' : Fin (k + 1) → Finset (Finset (Fin 11)) := fun i =>
        if h : i.val < k then ms ⟨i.val, h⟩ else M
      refine ⟨E', ms', (Finset.sdiff_subset).trans hEL2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only [ms']; split_ifs with h
        · exact hmsL2 ⟨i.val, h⟩
        · exact hME.trans hEL2
      · intro i e he; dsimp only [ms'] at he; split_ifs at he with h
        · exact hms_av ⟨i.val, h⟩ e he
        · have hi : (⟨i.val, lt_of_lt_of_le i.isLt hk4⟩ : Fin 4) = jk := Fin.ext (by dsimp only [jk]; omega)
          rw [hi]
          exact Finset.disjoint_left.mpr fun v hve hvc => (Finset.mem_sdiff.mp (hMU e he hve)).2 hvc
      · intro i; dsimp only [ms']; split_ifs with h
        · exact hms_disj ⟨i.val, h⟩
        · exact hM_disj
      · intro i₁ i₂ hne
        dsimp only [ms']
        by_cases h1 : i₁.val < k <;> by_cases h2 : i₂.val < k
        · rw [dif_pos h1, dif_pos h2]
          exact hms_pair ⟨i₁.val, h1⟩ ⟨i₂.val, h2⟩ (fun h => hne (Fin.ext (Fin.mk.inj h)))
        · rw [dif_pos h1, dif_neg h2]
          exact Disjoint.mono_right hME (hms_disjE ⟨i₁.val, h1⟩)
        · rw [dif_neg h1, dif_pos h2]
          exact (Disjoint.mono_right hME (hms_disjE ⟨i₂.val, h2⟩)).symm
        · exfalso; exact hne (Fin.ext (by omega))
      · intro i; dsimp only [ms']; split_ifs with h
        · exact Disjoint.mono_right Finset.sdiff_subset (hms_disjE ⟨i.val, h⟩)
        · exact Finset.disjoint_sdiff
      · intro e heL2
        rcases hcovE e heL2 with heE | ⟨i, hi⟩
        · by_cases heM : e ∈ M
          · exact Or.inr ⟨⟨k, Nat.lt_succ_self k⟩, by dsimp only [ms']; rw [dif_neg (Nat.lt_irrefl k)]; exact heM⟩
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨heE, heM⟩)
        · exact Or.inr ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, by dsimp only [ms']; rw [dif_pos i.isLt]; exact hi⟩
      · -- Preserve invariant: deg_{E'}(v) + r_rem (k+1) v ≤ 10 - (k+1)
        intro v
        have hstep := hr_step k hk_lt v
        have hinv_v := hinv v
        by_cases hv : v ∈ cov jk
        · rw [if_pos hv] at hstep
          have hle : (E'.filter fun e => v ∈ e).card ≤ (E.filter fun e => v ∈ e).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
          omega
        · rw [if_neg hv, add_zero] at hstep
          by_cases hvT : v ∈ T
          · obtain ⟨e₀, he₀M, hve₀⟩ := hMT v hvT
            have he₀E : e₀ ∈ E.filter fun e => v ∈ e := Finset.mem_filter.mpr ⟨hME he₀M, hve₀⟩
            have hsub : E'.filter (fun e => v ∈ e) ⊆ (E.filter fun e => v ∈ e).erase e₀ := by
              intro e he
              obtain ⟨heE', hve⟩ := Finset.mem_filter.mp he
              obtain ⟨heE, heNotM⟩ := Finset.mem_sdiff.mp heE'
              exact Finset.mem_erase.mpr ⟨fun h => heNotM (h ▸ he₀M), Finset.mem_filter.mpr ⟨heE, hve⟩⟩
            have hcard_lt : (E'.filter fun e => v ∈ e).card + 1 ≤ (E.filter fun e => v ∈ e).card := by
              have h1 := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem he₀E] at h1
              have hpos : 0 < (E.filter fun e => v ∈ e).card := Finset.card_pos.mpr ⟨e₀, he₀E⟩
              omega
            omega
          · have hlt : (E.filter fun e => v ∈ e).card + r_rem k v < 10 - k := by
              have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
              have : (E.filter fun e => v ∈ e).card + r_rem k v ≠ 10 - k := fun heq =>
                hvT (Finset.mem_filter.mpr ⟨hvU, heq⟩)
              omega
            have hle : (E'.filter fun e => v ∈ e).card ≤ (E.filter fun e => v ∈ e).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
            omega
      · -- Preserve loss bound
        intro v
        have hlv := hloss v
        have hM_le1 : (M.filter fun e => v ∈ e).card ≤ if v ∉ cov jk then 1 else 0 := by
          by_cases hv : v ∈ cov jk
          · rw [if_neg (not_not.mpr hv)]
            have hzero : (M.filter fun e => v ∈ e).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro e heM hve
              exact (Finset.mem_sdiff.mp (hMU e heM hve)).2 hv
            omega
          · rw [if_pos hv]
            refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
            by_contra hne
            exact Finset.disjoint_left.mp (hM_disj e₁ (Finset.mem_filter.mp he₁).1
              e₂ (Finset.mem_filter.mp he₂).1 hne) (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
        have hE_split : (E.filter fun e => v ∈ e).card ≤
            (E'.filter fun e => v ∈ e).card + (M.filter fun e => v ∈ e).card := by
          have hsub : E.filter (fun e => v ∈ e) ⊆ (E'.filter fun e => v ∈ e) ∪ (M.filter fun e => v ∈ e) := by
            intro e he
            obtain ⟨heE, hve⟩ := Finset.mem_filter.mp he
            by_cases heM : e ∈ M
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heM, hve⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heE, heM⟩, hve⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hcnt_step : (Finset.univ.filter fun i : Fin (k + 1) =>
              v ∉ cov ⟨i.val, lt_of_lt_of_le i.isLt hk4⟩).card =
            (Finset.univ.filter fun i : Fin k =>
              v ∉ cov ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩).card +
            (if v ∉ cov jk then 1 else 0) := by
          let S_old := (Finset.univ.filter fun i : Fin k =>
            v ∉ cov ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩).map (Fin.castSuccEmb)
          have hS_old_card : S_old.card = (Finset.univ.filter fun i : Fin k =>
              v ∉ cov ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩).card := Finset.card_map _
          have hlast_not : Fin.last k ∉ S_old := by
            simp only [S_old, Finset.mem_map, Fin.castSuccEmb_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
            rintro ⟨i, _, hi⟩; omega
          by_cases hv : v ∉ cov jk
          · rw [if_pos hv, ← hS_old_card]
            have heq : (Finset.univ.filter fun i : Fin (k + 1) =>
                v ∉ cov ⟨i.val, lt_of_lt_of_le i.isLt hk4⟩) = insert (Fin.last k) S_old := by
              ext i
              simp only [S_old, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_map, Fin.castSuccEmb_apply, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
              constructor
              · intro hvi
                by_cases hlt : i.val < k
                · exact Or.inr ⟨⟨i.val, hlt⟩, hvi, rfl⟩
                · exact Or.inl (by omega)
              · rintro (heq | ⟨j, hvj, hji⟩)
                · have hfi : (⟨i.val, lt_of_lt_of_le i.isLt hk4⟩ : Fin 4) = jk := Fin.ext heq
                  rw [hfi]; exact hv
                · have hfi : (⟨i.val, lt_of_lt_of_le i.isLt hk4⟩ : Fin 4) =
                      ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩ := Fin.ext hji.symm
                  rw [hfi]; exact hvj
            rw [heq, Finset.card_insert_of_notMem hlast_not, add_comm]
          · rw [if_neg hv, add_zero, ← hS_old_card]
            congr 1; ext i
            simp only [S_old, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Fin.castSuccEmb_apply, Fin.ext_iff, Fin.val_castSucc]
            constructor
            · intro hvi
              have hlt : i.val < k := by
                by_contra hge
                have hfi : (⟨i.val, lt_of_lt_of_le i.isLt hk4⟩ : Fin 4) = jk :=
                  Fin.ext (by dsimp only [jk]; omega)
                exact hv (hfi ▸ hvi)
              exact ⟨⟨i.val, hlt⟩, hvi, rfl⟩
            · rintro ⟨j, hvj, hji⟩
              have hfi : (⟨i.val, lt_of_lt_of_le i.isLt hk4⟩ : Fin 4) =
                  ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩ := Fin.ext hji.symm
              rw [hfi]; exact hvj
        omega
  -- Instantiate hind at k = 4 and apply color_of_absorbed_vizing_on_core!
  obtain ⟨E4, ms4, hE4L2, hms4L2, hms4_av, hms4_disj, hms4_pair, _, hcov4, hinv4, _⟩ := hind 4 le_rfl
  let c3 : ↑L3 → Fin 4 := fun A => Classical.choose (hC_part A.1 A.2)
  have hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    intro A B hne hmeet heq
    dsimp only [c3] at heq
    have hA := Classical.choose_spec (hC_part A.1 A.2)
    have hB := Classical.choose_spec (hC_part B.1 B.2)
    rw [← heq] at hB
    obtain ⟨x, hx⟩ := hmeet
    exact Finset.disjoint_left.mp (hC_disj_in _ A.1 hA B.1 hB (fun h => hne (Subtype.ext h)))
      (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
  refine color_of_absorbed_vizing_on_core (by decide : 0 < 11) L L Subset.rfl hsize c3 ms4 hc3
    (fun j e he => Finset.mem_filter.mp (hms4L2 j he))
    hms4_disj ?_ hms4_pair ?_
  · intro j e he A hAeq
    have hA_in : A.1 ∈ C j := hAeq ▸ Classical.choose_spec (hC_part A.1 A.2)
    have hsub : A.1 ⊆ cov j := fun x hx => Finset.mem_biUnion.mpr ⟨A.1, hA_in, hx⟩
    exact Disjoint.mono_right hsub (hms4_av j e he)
  · intro v
    have hsub : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ (Finset.univ.biUnion ms4) ⊆
        E4.filter fun e => v ∈ e := by
      intro e he
      obtain ⟨heLv, heNotU⟩ := Finset.mem_sdiff.mp he
      obtain ⟨heL, he2, hve⟩ := Finset.mem_filter.mp heLv
      rcases hcov4 e (Finset.mem_filter.mpr ⟨heL, he2⟩) with heE4 | ⟨i, hi⟩
      · exact Finset.mem_filter.mpr ⟨heE4, hve⟩
      · exfalso; exact heNotU (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := hinv4 v
    rw [hr4 v, add_zero] at h2
    omega

/- ## Part 3: Canonical 11-Colorings for 5 Pairwise-Intersecting Triples on Fin 11 -/

private def idx11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Fin 11) (j : Fin 11) : Fin 11 :=
  match j.val with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
  | 5 => a5 | 6 => a6 | 7 => a7 | 8 => a8 | 9 => a9 | _ => a10

private def starTriples : Finset (Finset (Fin 11)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {0, 7, 8}, {0, 9, 10}}

private def starColorMat (i j : Fin 11) : Fin 11 :=
  match i.val with
  | 0 => idx11 0 0 0 1 1 2 2 3 3 4 4 j
  | 1 => idx11 0 0 0 2 3 1 4 5 6 7 8 j
  | 2 => idx11 0 0 0 3 2 4 1 6 5 8 7 j
  | 3 => idx11 1 2 3 0 1 0 5 4 7 6 9 j
  | 4 => idx11 1 3 2 1 0 5 0 7 4 9 6 j
  | 5 => idx11 2 1 4 0 5 0 2 8 9 3 10 j
  | 6 => idx11 2 4 1 5 0 2 0 9 8 10 3 j
  | 7 => idx11 3 5 6 4 7 8 9 0 3 0 1 j
  | 8 => idx11 3 6 5 7 4 9 8 3 0 1 0 j
  | 9 => idx11 4 7 8 6 9 3 10 0 1 0 4 j
  | _ => idx11 4 8 7 9 6 10 3 1 0 4 0 j

private def fanoTriples : Finset (Finset (Fin 11)) :=
  {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}, {0, 5, 6}}

private def fanoColorMat (i j : Fin 11) : Fin 11 :=
  match i.val with
  | 0 => idx11 0 0 0 1 1 4 4 2 3 5 6 j
  | 1 => idx11 0 0 0 2 4 2 1 3 5 7 8 j
  | 2 => idx11 0 0 0 4 3 3 2 1 6 8 7 j
  | 3 => idx11 1 2 4 0 1 2 0 5 7 3 9 j
  | 4 => idx11 1 4 3 1 0 3 5 6 0 2 10 j
  | 5 => idx11 4 2 3 2 3 0 4 0 1 6 5 j
  | 6 => idx11 4 1 2 0 5 4 0 7 8 9 3 j
  | 7 => idx11 2 3 1 5 6 0 7 0 9 10 4 j
  | 8 => idx11 3 5 6 7 0 1 8 9 0 4 2 j
  | 9 => idx11 5 7 8 3 2 6 9 10 4 0 0 j
  | _ => idx11 6 8 7 9 10 5 3 4 2 0 0 j

private def inTriple3 (a b c u v w : Fin 11) : Bool :=
  (u == a || u == b || u == c) && (v == a || v == b || v == c) && (w == a || w == b || w == c)

private def isStarTriple (u v w : Fin 11) : Bool :=
  inTriple3 0 1 2 u v w || inTriple3 0 3 4 u v w || inTriple3 0 5 6 u v w ||
    inTriple3 0 7 8 u v w || inTriple3 0 9 10 u v w

private def isFanoTriple (u v w : Fin 11) : Bool :=
  inTriple3 0 1 2 u v w || inTriple3 0 3 4 u v w || inTriple3 1 3 5 u v w ||
    inTriple3 2 4 5 u v w || inTriple3 0 5 6 u v w

private lemma starColorMat_symm : ∀ i j : Fin 11, starColorMat i j = starColorMat j i := by decide
private lemma starColorMat_triple_bool : ∀ u v w : Fin 11,
    isStarTriple u v w = true → u ≠ v → v ≠ w → u ≠ w → starColorMat u v = starColorMat u w := by decide
private lemma starColorMat_proper_bool : ∀ u v₁ v₂ : Fin 11, u ≠ v₁ → u ≠ v₂ → v₁ ≠ v₂ →
    isStarTriple u v₁ v₂ = false → starColorMat u v₁ ≠ starColorMat u v₂ := by decide

private lemma inTriple3_iff (a b c u v w : Fin 11) :
    inTriple3 a b c u v w = true ↔
      u ∈ ({a, b, c} : Finset (Fin 11)) ∧ v ∈ ({a, b, c} : Finset (Fin 11)) ∧ w ∈ ({a, b, c} : Finset (Fin 11)) := by
  simp only [inTriple3, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Finset.mem_insert, Finset.mem_singleton, and_assoc, or_assoc]

private lemma isStarTriple_iff (u v w : Fin 11) :
    isStarTriple u v w = true ↔ ∃ t ∈ starTriples, u ∈ t ∧ v ∈ t ∧ w ∈ t := by
  simp only [isStarTriple, starTriples, Bool.or_eq_true, inTriple3_iff,
    Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, or_assoc]

private lemma starColorMat_triple : ∀ t ∈ starTriples, ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t,
    a ≠ b → b ≠ c → a ≠ c → starColorMat a b = starColorMat a c := fun t ht a ha b hb c hc hab hbc hac =>
  starColorMat_triple_bool a b c ((isStarTriple_iff a b c).mpr ⟨t, ht, ha, hb, hc⟩) hab hbc hac

private lemma starColorMat_proper : ∀ u v₁ v₂ : Fin 11, u ≠ v₁ → u ≠ v₂ → v₁ ≠ v₂ →
    (∀ t ∈ starTriples, ¬ (u ∈ t ∧ v₁ ∈ t ∧ v₂ ∈ t)) →
    starColorMat u v₁ ≠ starColorMat u v₂ := fun u v₁ v₂ h1 h2 h3 hnot =>
  starColorMat_proper_bool u v₁ v₂ h1 h2 h3 (by
    cases hb : isStarTriple u v₁ v₂
    · rfl
    · obtain ⟨t, ht, hm⟩ := (isStarTriple_iff u v₁ v₂).mp hb
      exact absurd hm (hnot t ht))

private lemma starTriples_card : starTriples.card = 5 := by decide

private lemma mem_starTriples (j : Fin 5) :
    ({0, ⟨2 * j.val + 1, by omega⟩, ⟨2 * j.val + 2, by omega⟩} : Finset (Fin 11)) ∈ starTriples := by
  fin_cases j <;> decide

private lemma fanoColorMat_symm : ∀ i j : Fin 11, fanoColorMat i j = fanoColorMat j i := by decide
private lemma fanoColorMat_triple_bool : ∀ u v w : Fin 11,
    isFanoTriple u v w = true → u ≠ v → v ≠ w → u ≠ w → fanoColorMat u v = fanoColorMat u w := by decide
private lemma fanoColorMat_proper_bool : ∀ u v₁ v₂ : Fin 11, u ≠ v₁ → u ≠ v₂ → v₁ ≠ v₂ →
    isFanoTriple u v₁ v₂ = false → fanoColorMat u v₁ ≠ fanoColorMat u v₂ := by decide

private lemma isFanoTriple_iff (u v w : Fin 11) :
    isFanoTriple u v w = true ↔ ∃ t ∈ fanoTriples, u ∈ t ∧ v ∈ t ∧ w ∈ t := by
  simp only [isFanoTriple, fanoTriples, Bool.or_eq_true, inTriple3_iff,
    Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, or_assoc]

private lemma fanoColorMat_triple : ∀ t ∈ fanoTriples, ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t,
    a ≠ b → b ≠ c → a ≠ c → fanoColorMat a b = fanoColorMat a c := fun t ht a ha b hb c hc hab hbc hac =>
  fanoColorMat_triple_bool a b c ((isFanoTriple_iff a b c).mpr ⟨t, ht, ha, hb, hc⟩) hab hbc hac

private lemma fanoColorMat_proper : ∀ u v₁ v₂ : Fin 11, u ≠ v₁ → u ≠ v₂ → v₁ ≠ v₂ →
    (∀ t ∈ fanoTriples, ¬ (u ∈ t ∧ v₁ ∈ t ∧ v₂ ∈ t)) →
    fanoColorMat u v₁ ≠ fanoColorMat u v₂ := fun u v₁ v₂ h1 h2 h3 hnot =>
  fanoColorMat_proper_bool u v₁ v₂ h1 h2 h3 (by
    cases hb : isFanoTriple u v₁ v₂
    · rfl
    · obtain ⟨t, ht, hm⟩ := (isFanoTriple_iff u v₁ v₂).mp hb
      exact absurd hm (hnot t ht))

private lemma fanoTriples_card : fanoTriples.card = 5 := by decide

private lemma color_of_canonical_matrix (L : Finset (Finset (Fin 11)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL3_5 : (L.filter fun b => 3 ≤ b.card).card = 5)
    (canon : Finset (Finset (Fin 11))) (hcanon_card : canon.card = 5)
    (mat : Fin 11 → Fin 11 → Fin 11)
    (hsymm : ∀ i j, mat i j = mat j i)
    (htriple : ∀ t ∈ canon, ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, a ≠ b → b ≠ c → a ≠ c → mat a b = mat a c)
    (hproper : ∀ u v₁ v₂, u ≠ v₁ → u ≠ v₂ → v₁ ≠ v₂ →
      (∀ t ∈ canon, ¬ (u ∈ t ∧ v₁ ∈ t ∧ v₂ ∈ t)) → mat u v₁ ≠ mat u v₂)
    (φ : Fin 11 → Fin 11) (hφ_inj : Function.Injective φ)
    (hφ_maps : ∀ b ∈ L.filter (fun b => 3 ≤ b.card), b.image φ ∈ canon) :
    ∃ c : L → Fin 11, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  have hL3_c : L3.card = 5 := hL3_5
  have hL3_surj : ∀ t ∈ canon, ∃ b ∈ L3, b.image φ = t := by
    have himg_sub : L3.image (fun b => b.image φ) ⊆ canon := by
      intro t ht
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
      exact hφ_maps b hb
    have himg_inj : Set.InjOn (fun b : Finset (Fin 11) => b.image φ) (L3 : Set (Finset (Fin 11))) := by
      intro b₁ _ b₂ _ heq
      dsimp only at heq
      ext x
      have hiff : φ x ∈ b₁.image φ ↔ φ x ∈ b₂.image φ := by rw [heq]
      simpa only [Finset.mem_image, hφ_inj.eq_iff, exists_eq_right] using hiff
    have himg_eq : L3.image (fun b => b.image φ) = canon := by
      refine Finset.eq_of_subset_of_card_le himg_sub ?_
      rw [Finset.card_image_of_injOn himg_inj, hL3_5, hcanon_card]
    intro t ht
    rw [← himg_eq] at ht
    exact Finset.mem_image.mp ht
  have hex_pair : ∀ A : L, ∃ p : Fin 11 × Fin 11, p.1 ∈ A.1 ∧ p.2 ∈ A.1 ∧ p.1 ≠ p.2 := by
    intro A
    have h2 : 1 < A.1.card := by have := hsize A.1 A.2; omega
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp h2
    exact ⟨(a, b), ha, hb, hne⟩
  let c : L → Fin 11 := fun A =>
    let p := Classical.choose (hex_pair A)
    mat (φ p.1) (φ p.2)
  have hc_eval : ∀ (A : L) (x y : Fin 11), x ∈ A.1 → y ∈ A.1 → x ≠ y → c A = mat (φ x) (φ y) := by
    intro A x y hx hy hxy
    dsimp only [c]
    set p := Classical.choose (hex_pair A)
    obtain ⟨hp1, hp2, hpne⟩ := Classical.choose_spec (hex_pair A)
    by_cases h2 : A.1.card = 2
    · have hA_eq : A.1 = {p.1, p.2} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · rw [Finset.card_pair hpne, h2]
      have hx' : x ∈ ({p.1, p.2} : Finset (Fin 11)) := hA_eq ▸ hx
      have hy' : y ∈ ({p.1, p.2} : Finset (Fin 11)) := hA_eq ▸ hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact absurd rfl hxy
      · rfl
      · exact hsymm _ _
      · exact absurd rfl hxy
    · have hA3 : A.1 ∈ L3 := Finset.mem_filter.mpr ⟨A.2, by have := hsize A.1 A.2; omega⟩
      have ht : A.1.image φ ∈ canon := hφ_maps A.1 hA3
      have hmem : ∀ z ∈ A.1, φ z ∈ A.1.image φ := fun z hz => Finset.mem_image_of_mem φ hz
      -- Any two pairs in a 3-set in canon have the same mat value!
      have hpair_eq : ∀ u v w : Fin 11, u ∈ A.1 → v ∈ A.1 → w ∈ A.1 → u ≠ v → u ≠ w →
          mat (φ u) (φ v) = mat (φ u) (φ w) := by
        intro u v w hu hv hw huv huw
        by_cases hvw : v = w
        · subst hvw; rfl
        · exact htriple _ ht (φ u) (hmem u hu) (φ v) (hmem v hv) (φ w) (hmem w hw)
            (hφ_inj.ne huv) (hφ_inj.ne hvw) (hφ_inj.ne huw)
      by_cases h1 : p.1 = x
      · subst h1; exact hpair_eq p.1 p.2 y hp1 hp2 hy hpne hxy
      · by_cases h2' : p.1 = y
        · subst h2'
          rw [hpair_eq p.1 p.2 x hp1 hp2 hx hpne (Ne.symm hxy), hsymm]
        · -- p.1 ∉ {x, y}, so since A.card = 3, {x, y} has both elements ≠ p.1; in particular p.2 ∈ {x, y}!
          have hA3_card : A.1.card = 3 := by have := hsize A.1 A.2; have := hle3 A.1 A.2; omega
          have hA_eq : A.1 = {p.1, x, y} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            · rw [Finset.card_insert_of_notMem (by simp [h1, h2']), Finset.card_pair hxy, hA3_card]
          have hp2' : p.2 ∈ ({p.1, x, y} : Finset (Fin 11)) := hA_eq ▸ hp2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp2'
          rcases hp2' with hp21 | hp2x | hp2y
          · exact absurd hp21.symm hpne
          · rw [hp2x, hsymm (φ p.1) (φ x), hpair_eq x p.1 y hx hp1 hy (Ne.symm h1) hxy]
          · rw [hp2y, hsymm (φ p.1) (φ y), hpair_eq y p.1 x hy hp1 hx (Ne.symm h2') (Ne.symm hxy), hsymm]
  refine ⟨c, fun A B hne hmeet => ?_⟩
  obtain ⟨u, hu⟩ := hmeet
  obtain ⟨huA, huB⟩ := Finset.mem_inter.mp hu
  have hexA : ∃ v₁ ∈ A.1, v₁ ≠ u := by
    have hpos : 0 < (A.1.erase u).card := by rw [Finset.card_erase_of_mem huA]; have := hsize A.1 A.2; omega
    obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp hpos
    exact ⟨v₁, (Finset.mem_erase.mp hv₁).2, (Finset.mem_erase.mp hv₁).1⟩
  have hexB : ∃ v₂ ∈ B.1, v₂ ≠ u := by
    have hpos : 0 < (B.1.erase u).card := by rw [Finset.card_erase_of_mem huB]; have := hsize B.1 B.2; omega
    obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp hpos
    exact ⟨v₂, (Finset.mem_erase.mp hv₂).2, (Finset.mem_erase.mp hv₂).1⟩
  obtain ⟨v₁, hv₁A, hv₁u⟩ := hexA
  obtain ⟨v₂, hv₂B, hv₂u⟩ := hexB
  have hv12 : v₁ ≠ v₂ := by
    intro heq; subst heq
    have hsub : ({u, v₁} : Finset (Fin 11)) ⊆ A.1 ∩ B.1 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨huA, huB⟩
      · exact Finset.mem_inter.mpr ⟨hv₁A, hv₂B⟩
    have h2 : 2 ≤ (A.1 ∩ B.1).card := by
      calc 2 = ({u, v₁} : Finset (Fin 11)).card := (Finset.card_pair hv₁u.symm).symm
        _ ≤ (A.1 ∩ B.1).card := Finset.card_le_card hsub
    have := hlin A.1 A.2 B.1 B.2 (fun h => hne (Subtype.ext h))
    omega
  rw [hc_eval A u v₁ huA hv₁A hv₁u.symm, hc_eval B u v₂ huB hv₂B hv₂u.symm]
  refine hproper (φ u) (φ v₁) (φ v₂) (hφ_inj.ne hv₁u.symm) (hφ_inj.ne hv₂u.symm) (hφ_inj.ne hv12) ?_
  intro t ht ⟨hu_t, hv1_t, hv2_t⟩
  obtain ⟨C, hCL3, hCt⟩ := hL3_surj t ht
  rw [← hCt] at hu_t hv1_t hv2_t
  have huC : u ∈ C := by simpa only [Finset.mem_image, hφ_inj.eq_iff, exists_eq_right] using hu_t
  have hv1C : v₁ ∈ C := by simpa only [Finset.mem_image, hφ_inj.eq_iff, exists_eq_right] using hv1_t
  have hv2C : v₂ ∈ C := by simpa only [Finset.mem_image, hφ_inj.eq_iff, exists_eq_right] using hv2_t
  have hCL : C ∈ L := (Finset.mem_filter.mp hCL3).1
  have hAC : A.1 = C := by
    by_contra hneAC
    have hsub : ({u, v₁} : Finset (Fin 11)) ⊆ A.1 ∩ C := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
    have h2 : 2 ≤ (A.1 ∩ C).card := by
      calc 2 = ({u, v₁} : Finset (Fin 11)).card := (Finset.card_pair hv₁u.symm).symm
        _ ≤ (A.1 ∩ C).card := Finset.card_le_card hsub
    have := hlin A.1 A.2 C hCL hneAC; omega
  have hBC : B.1 = C := by
    by_contra hneBC
    have hsub : ({u, v₂} : Finset (Fin 11)) ⊆ B.1 ∩ C := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
    have h2 : 2 ≤ (B.1 ∩ C).card := by
      calc 2 = ({u, v₂} : Finset (Fin 11)).card := (Finset.card_pair hv₂u.symm).symm
        _ ≤ (B.1 ∩ C).card := Finset.card_le_card hsub
    have := hlin B.1 B.2 C hCL hneBC; omega
  exact hne (Subtype.ext (hAC.trans hBC.symm))

private theorem color_m5_pairwise_intersecting_n11 (L : Finset (Finset (Fin 11)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL3_5 : (L.filter fun b => 3 ≤ b.card).card = 5)
    (hpw : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), ∀ b ∈ L.filter (fun b => 3 ≤ b.card),
      (a ∩ b).Nonempty) :
    ∃ c : L → Fin 11, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  have hL3_c : L3.card = 5 := hL3_5
  have hL3_3 : ∀ b ∈ L3, b.card = 3 := fun b hb => by
    have := hle3 b (Finset.mem_filter.mp hb).1; have := (Finset.mem_filter.mp hb).2; omega
  let deg : Fin 11 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  by_cases hstar : ∃ v₀ : Fin 11, ∀ b ∈ L3, v₀ ∈ b
  · -- Case A: 5-star through v₀
    obtain ⟨v₀, hv₀⟩ := hstar
    let eL3 : L3 ≃ Fin 5 := L3.equivFinOfCardEq hL3_5
    let B : Fin 5 → Finset (Fin 11) := fun i => (eL3.symm i).1
    have hB_mem : ∀ i : Fin 5, B i ∈ L3 := fun i => (eL3.symm i).2
    have hB_inj : Function.Injective B := fun i j h => eL3.symm.injective (Subtype.ext h)
    have hpair : ∀ i : Fin 5, ∃ p : Fin 11 × Fin 11, p.1 ≠ p.2 ∧ p.1 ≠ v₀ ∧ p.2 ≠ v₀ ∧
        B i = {v₀, p.1, p.2} := by
      intro i
      have hcard2 : ((B i).erase v₀).card = 2 := by
        rw [Finset.card_erase_of_mem (hv₀ (B i) (hB_mem i)), hL3_3 (B i) (hB_mem i)]
      obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard2
      have ha_er : a ∈ (B i).erase v₀ := heq ▸ Finset.mem_insert_self a {b}
      have hb_er : b ∈ (B i).erase v₀ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      refine ⟨(a, b), hab, (Finset.mem_erase.mp ha_er).1, (Finset.mem_erase.mp hb_er).1, ?_⟩
      rw [← Finset.insert_erase (hv₀ (B i) (hB_mem i)), heq]
    let p : Fin 5 → Fin 11 := fun i => (Classical.choose (hpair i)).1
    let q : Fin 5 → Fin 11 := fun i => (Classical.choose (hpair i)).2
    have hpq : ∀ i : Fin 5, p i ≠ q i ∧ p i ≠ v₀ ∧ q i ≠ v₀ ∧ B i = {v₀, p i, q i} :=
      fun i => Classical.choose_spec (hpair i)
    -- Map Fin 11 → Fin 11: 0 ↦ v₀, 2i+1 ↦ p i, 2i+2 ↦ q i
    let ψ : Fin 11 → Fin 11 := fun k =>
      if h0 : k.val = 0 then v₀
      else if k.val % 2 = 1 then p ⟨(k.val - 1) / 2, by omega⟩
      else q ⟨(k.val - 1) / 2, by omega⟩
    have hdisj_ij : ∀ i j : Fin 5, i ≠ j →
        p i ≠ p j ∧ p i ≠ q j ∧ q i ≠ p j ∧ q i ≠ q j := by
      intro i j hij
      have hle1 := hlin (B i) (Finset.mem_filter.mp (hB_mem i)).1
        (B j) (Finset.mem_filter.mp (hB_mem j)).1 (hB_inj.ne hij)
      have hnot_in : ∀ x, x ≠ v₀ → x ∈ B i → x ∉ B j := by
        intro x hxv hxi hxj
        have hsub : ({v₀, x} : Finset (Fin 11)) ⊆ B i ∩ B j := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hv₀ _ (hB_mem i), hv₀ _ (hB_mem j)⟩
          · exact Finset.mem_inter.mpr ⟨hxi, hxj⟩
        have h2 : 2 ≤ (B i ∩ B j).card := by
          calc 2 = ({v₀, x} : Finset (Fin 11)).card := (Finset.card_pair hxv.symm).symm
            _ ≤ (B i ∩ B j).card := Finset.card_le_card hsub
        omega
      have hpi : p i ∈ B i := by rw [(hpq i).2.2.2]; simp
      have hqi : q i ∈ B i := by rw [(hpq i).2.2.2]; simp
      have hpj : p j ∈ B j := by rw [(hpq j).2.2.2]; simp
      have hqj : q j ∈ B j := by rw [(hpq j).2.2.2]; simp
      exact ⟨fun h => hnot_in (p i) (hpq i).2.1 hpi (h ▸ hpj),
        fun h => hnot_in (p i) (hpq i).2.1 hpi (h ▸ hqj),
        fun h => hnot_in (q i) (hpq i).2.2.1 hqi (h ▸ hpj),
        fun h => hnot_in (q i) (hpq i).2.2.1 hqi (h ▸ hqj)⟩
    have hψ_inj : Function.Injective ψ := by
      intro a b hab
      dsimp only [ψ] at hab
      split_ifs at hab with h1 h2 h3 h4 h5 h6
      · exact Fin.ext (by omega)
      · exact absurd hab.symm (hpq _).2.1
      · exact absurd hab.symm (hpq _).2.2.1
      · exact absurd hab (hpq _).2.1
      · by_cases hij : (⟨(a.val - 1) / 2, by omega⟩ : Fin 5) = ⟨(b.val - 1) / 2, by omega⟩
        · have hv := Fin.mk.inj hij; exact Fin.ext (by omega)
        · exact absurd hab (hdisj_ij _ _ hij).1
      · by_cases hij : (⟨(a.val - 1) / 2, by omega⟩ : Fin 5) = ⟨(b.val - 1) / 2, by omega⟩
        · rw [hij] at hab; exact absurd hab (hpq _).1
        · exact absurd hab (hdisj_ij _ _ hij).2.1
      · exact absurd hab (hpq _).2.2.1
      · by_cases hij : (⟨(a.val - 1) / 2, by omega⟩ : Fin 5) = ⟨(b.val - 1) / 2, by omega⟩
        · rw [hij] at hab; exact absurd hab.symm (hpq _).1
        · exact absurd hab (hdisj_ij _ _ hij).2.2.1
      · by_cases hij : (⟨(a.val - 1) / 2, by omega⟩ : Fin 5) = ⟨(b.val - 1) / 2, by omega⟩
        · have hv := Fin.mk.inj hij; exact Fin.ext (by omega)
        · exact absurd hab (hdisj_ij _ _ hij).2.2.2
    let e : Fin 11 ≃ Fin 11 := Equiv.ofBijective ψ (Finite.injective_iff_bijective.mp hψ_inj)
    refine color_of_canonical_matrix L hsize hlin hle3 hL3_5 starTriples starTriples_card
      starColorMat starColorMat_symm starColorMat_triple starColorMat_proper e.symm e.symm.injective ?_
    intro b hb
    let i := eL3 ⟨b, hb⟩
    have hbi : b = B i := by simp [B, i]
    rw [hbi, (hpq i).2.2.2]
    have h0 : e.symm v₀ = 0 := e.symm_apply_eq.mpr (by simp [e, ψ])
    have h1 : e.symm (p i) = ⟨2 * i.val + 1, by omega⟩ :=
      e.symm_apply_eq.mpr (by
        change p i = ψ ⟨2 * i.val + 1, by omega⟩
        dsimp only [ψ]
        rw [dif_neg (by omega), if_pos (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega)
    have h2 : e.symm (q i) = ⟨2 * i.val + 2, by omega⟩ :=
      e.symm_apply_eq.mpr (by
        change q i = ψ ⟨2 * i.val + 2, by omega⟩
        dsimp only [ψ]
        rw [dif_neg (by omega), if_neg (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega)
    simp only [Finset.image_insert, Finset.image_singleton, h0, h1, h2]
    exact mem_starTriples i
  · -- Case B: No common vertex -> Sub-Fano (Pasch + 1)!
    push Not at hstar
    -- Step 1: Prove ∀ v, deg v ≤ 3!
    have hdeg_le3 : ∀ v : Fin 11, deg v ≤ 3 := by
      intro v
      by_contra hgt
      have hge4 : 4 ≤ deg v := by omega
      obtain ⟨b₀, hb₀L3, hv_not⟩ := hstar v
      -- Every b ∈ L3 with v ∈ b gives a UNIQUE element u ∈ b₀ (since |b ∩ b₀| = 1)!
      let pick : Finset (Fin 11) → Fin 11 := fun c =>
        if h : (c ∩ b₀).Nonempty then h.choose else v
      have hinj_b0 : deg v ≤ b₀.card := by
        refine Finset.card_le_card_of_injOn pick ?_ ?_
        · intro c hc
          have hne := hpw c (Finset.mem_filter.mp hc).1 b₀ hb₀L3
          dsimp only [pick]
          rw [dif_pos hne]; exact (Finset.mem_inter.mp hne.choose_spec).2
        · intro a ha b hb heq
          have hna := hpw a (Finset.mem_filter.mp ha).1 b₀ hb₀L3
          have hnb := hpw b (Finset.mem_filter.mp hb).1 b₀ hb₀L3
          dsimp only [pick] at heq
          rw [dif_pos hna, dif_pos hnb] at heq
          by_contra hne
          set u := hna.choose
          have hua : u ∈ a := (Finset.mem_inter.mp hna.choose_spec).1
          have hub0 : u ∈ b₀ := (Finset.mem_inter.mp hna.choose_spec).2
          have hub : u ∈ b := (Finset.mem_inter.mp (heq ▸ hnb.choose_spec)).1
          have huv : u ≠ v := fun h => hv_not (h ▸ hub0)
          have hsub : ({u, v} : Finset (Fin 11)) ⊆ a ∩ b := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hua, hub⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
          have h2 : 2 ≤ (a ∩ b).card := by
            calc 2 = ({u, v} : Finset (Fin 11)).card := (Finset.card_pair huv).symm
              _ ≤ (a ∩ b).card := Finset.card_le_card hsub
          have := hlin a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
            b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1 hne
          omega
      have := hL3_3 b₀ hb₀L3
      omega
    -- Step 2: Double-count ∑ deg v = 15 and ∑ deg v * (deg v - 1) = 20 to get TWO vertices of deg 3!
    have hsum_deg : ∑ v : Fin 11, deg v = 15 := by
      have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (r := fun (v : Fin 11) (b : Finset (Fin 11)) => v ∈ b) (s := Finset.univ) (t := L3)
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
      have hR : ∑ b ∈ L3, (Finset.univ.filter fun v : Fin 11 => v ∈ b).card = 15 := by
        calc ∑ b ∈ L3, (Finset.univ.filter fun v : Fin 11 => v ∈ b).card
            = ∑ b ∈ L3, b.card := Finset.sum_congr rfl fun b _ => by
                congr 1; ext v; simp
          _ = ∑ _b ∈ L3, 3 := Finset.sum_congr rfl fun b hb => hL3_3 b hb
          _ = 15 := by simp [L3, hL3_5]
      rw [← hR]; exact h
    have hsum_pairs : ∑ v : Fin 11, deg v * (deg v - 1) = 20 := by
      let P := L3.offDiag
      have hP_card : P.card = 20 := by
        dsimp only [P]; rw [Finset.offDiag_card, hL3_c]
      have hpart : P = Finset.univ.biUnion (fun v : Fin 11 => (L3.filter fun b => v ∈ b).offDiag) := by
        ext ⟨a, b⟩
        simp only [P, Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨ha, hb, hne⟩
          obtain ⟨v, hv⟩ := hpw a ha b hb
          exact ⟨v, ⟨ha, (Finset.mem_inter.mp hv).1⟩, ⟨hb, (Finset.mem_inter.mp hv).2⟩, hne⟩
        · rintro ⟨v, ⟨ha, _⟩, ⟨hb, _⟩, hne⟩
          exact ⟨ha, hb, hne⟩
      have hdisj_P : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 11)) : Set (Fin 11))
          (fun v : Fin 11 => (L3.filter fun b => v ∈ b).offDiag) := by
        intro u _ v _ huv
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        obtain ⟨h1a, h1b, hne⟩ := Finset.mem_offDiag.mp h1
        obtain ⟨h2a, h2b, _⟩ := Finset.mem_offDiag.mp h2
        have haL3 := (Finset.mem_filter.mp h1a).1
        have hua := (Finset.mem_filter.mp h1a).2
        have hbL3 := (Finset.mem_filter.mp h1b).1
        have hub := (Finset.mem_filter.mp h1b).2
        have hva := (Finset.mem_filter.mp h2a).2
        have hvb := (Finset.mem_filter.mp h2b).2
        have hsub : ({u, v} : Finset (Fin 11)) ⊆ a ∩ b := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
        have h2c : 2 ≤ (a ∩ b).card := by
          calc 2 = ({u, v} : Finset (Fin 11)).card := (Finset.card_pair huv).symm
            _ ≤ (a ∩ b).card := Finset.card_le_card hsub
        have := hlin a (Finset.mem_filter.mp haL3).1 b (Finset.mem_filter.mp hbL3).1 hne
        omega
      rw [hpart, Finset.card_biUnion hdisj_P] at hP_card
      rw [← hP_card]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.offDiag_card]
      change deg v * (deg v - 1) = deg v * deg v - deg v
      have := hdeg_le3 v
      interval_cases (deg v) <;> rfl
    -- Deduce that D3 = {v | deg v = 3} has card ≥ 2!
    let D3 := Finset.univ.filter fun v : Fin 11 => deg v = 3
    have hD3_ge2 : 2 ≤ D3.card := by
      have hlin_comb : ∑ v : Fin 11, (deg v * (deg v - 1) - deg v) ≤ 3 * D3.card := by
        calc ∑ v : Fin 11, (deg v * (deg v - 1) - deg v)
            ≤ ∑ v : Fin 11, (if deg v = 3 then 3 else 0) := Finset.sum_le_sum fun v _ => by
              have := hdeg_le3 v; interval_cases (deg v) <;> simp
          _ = 3 * D3.card := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      have hsub_le : ∑ v : Fin 11, deg v * (deg v - 1) ≤
          (∑ v : Fin 11, (deg v * (deg v - 1) - deg v)) + ∑ v : Fin 11, deg v := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun v _ => by omega
      omega
    obtain ⟨x₀, hx₀D, x₅, hx₅D, hx05⟩ := Finset.one_lt_card.mp (by omega : 1 < D3.card)
    have hdx0 : (L3.filter fun b => x₀ ∈ b).card = 3 := (Finset.mem_filter.mp hx₀D).2
    have hdx5 : (L3.filter fun b => x₅ ∈ b).card = 3 := (Finset.mem_filter.mp hx₅D).2
    -- L3(x₀) and L3(x₅) are two 3-subsets of the 5-set L3, so they share a unique block b₄!
    have hshare_ge1 : 1 ≤ ((L3.filter fun b => x₀ ∈ b) ∩ (L3.filter fun b => x₅ ∈ b)).card := by
      have hu := Finset.card_union_add_card_inter (L3.filter fun b => x₀ ∈ b) (L3.filter fun b => x₅ ∈ b)
      have hsub : (L3.filter fun b => x₀ ∈ b) ∪ (L3.filter fun b => x₅ ∈ b) ⊆ L3 :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨b₄, hb₄_in⟩ := Finset.card_pos.mp (by omega : 0 < ((L3.filter fun b => x₀ ∈ b) ∩ (L3.filter fun b => x₅ ∈ b)).card)
    have hb₄L3 : b₄ ∈ L3 := (Finset.mem_filter.mp (Finset.mem_inter.mp hb₄_in).1).1
    have hx₀b₄ : x₀ ∈ b₄ := (Finset.mem_filter.mp (Finset.mem_inter.mp hb₄_in).1).2
    have hx₅b₄ : x₅ ∈ b₄ := (Finset.mem_filter.mp (Finset.mem_inter.mp hb₄_in).2).2
    -- The other 2 blocks through x₀ are b₀, b₁; the other 2 blocks through x₅ are b₂, b₃!
    have hcard0 : ((L3.filter fun b => x₀ ∈ b).erase b₄).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hb₄_in).1, hdx0]
    have hcard5 : ((L3.filter fun b => x₅ ∈ b).erase b₄).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hb₄_in).2, hdx5]
    obtain ⟨b₀, b₁, hb01, heq0⟩ := Finset.card_eq_two.mp hcard0
    obtain ⟨b₂, b₃, hb23, heq5⟩ := Finset.card_eq_two.mp hcard5
    have hb₀_in : b₀ ∈ (L3.filter fun b => x₀ ∈ b).erase b₄ := heq0 ▸ Finset.mem_insert_self _ _
    have hb₁_in : b₁ ∈ (L3.filter fun b => x₀ ∈ b).erase b₄ := heq0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hb₂_in : b₂ ∈ (L3.filter fun b => x₅ ∈ b).erase b₄ := heq5 ▸ Finset.mem_insert_self _ _
    have hb₃_in : b₃ ∈ (L3.filter fun b => x₅ ∈ b).erase b₄ := heq5 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hb₀L3 : b₀ ∈ L3 := (Finset.mem_filter.mp (Finset.mem_erase.mp hb₀_in).2).1
    have hb₁L3 : b₁ ∈ L3 := (Finset.mem_filter.mp (Finset.mem_erase.mp hb₁_in).2).1
    have hb₂L3 : b₂ ∈ L3 := (Finset.mem_filter.mp (Finset.mem_erase.mp hb₂_in).2).1
    have hb₃L3 : b₃ ∈ L3 := (Finset.mem_filter.mp (Finset.mem_erase.mp hb₃_in).2).1
    have hx₀b₀ : x₀ ∈ b₀ := (Finset.mem_filter.mp (Finset.mem_erase.mp hb₀_in).2).2
    have hx₀b₁ : x₀ ∈ b₁ := (Finset.mem_filter.mp (Finset.mem_erase.mp hb₁_in).2).2
    have hx₅b₂ : x₅ ∈ b₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp hb₂_in).2).2
    have hx₅b₃ : x₅ ∈ b₃ := (Finset.mem_filter.mp (Finset.mem_erase.mp hb₃_in).2).2
    -- Any block b ∈ L3 \ {b₄} cannot contain BOTH x₀ and x₅
    have hnot_both : ∀ b ∈ L3, b ≠ b₄ → ¬ (x₀ ∈ b ∧ x₅ ∈ b) := by
      intro b hbL3 hne ⟨h0, h5⟩
      have hsub : ({x₀, x₅} : Finset (Fin 11)) ⊆ b ∩ b₄ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
      have h2 : 2 ≤ (b ∩ b₄).card := by
        calc 2 = ({x₀, x₅} : Finset (Fin 11)).card := (Finset.card_pair hx05).symm
          _ ≤ (b ∩ b₄).card := Finset.card_le_card hsub
      have := hlin b (Finset.mem_filter.mp hbL3).1 b₄ (Finset.mem_filter.mp hb₄L3).1 hne
      omega
    have hx₅_not_b₀ : x₅ ∉ b₀ := fun h => hnot_both b₀ hb₀L3 (Finset.mem_erase.mp hb₀_in).1 ⟨hx₀b₀, h⟩
    have hx₅_not_b₁ : x₅ ∉ b₁ := fun h => hnot_both b₁ hb₁L3 (Finset.mem_erase.mp hb₁_in).1 ⟨hx₀b₁, h⟩
    have hx₀_not_b₂ : x₀ ∉ b₂ := fun h => hnot_both b₂ hb₂L3 (Finset.mem_erase.mp hb₂_in).1 ⟨h, hx₅b₂⟩
    have hx₀_not_b₃ : x₀ ∉ b₃ := fun h => hnot_both b₃ hb₃L3 (Finset.mem_erase.mp hb₃_in).1 ⟨h, hx₅b₃⟩
    -- All 5 blocks b₀, b₁, b₂, b₃, b₄ are distinct, hence L3 = {b₀, b₁, b₂, b₃, b₄}!
    have hL3_eq : L3 = {b₀, b₁, b₂, b₃, b₄} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl <;> assumption
      · have hne02 : b₀ ≠ b₂ := fun h => hx₀_not_b₂ (h ▸ hx₀b₀)
        have hne03 : b₀ ≠ b₃ := fun h => hx₀_not_b₃ (h ▸ hx₀b₀)
        have hne12 : b₁ ≠ b₂ := fun h => hx₀_not_b₂ (h ▸ hx₀b₁)
        have hne13 : b₁ ≠ b₃ := fun h => hx₀_not_b₃ (h ▸ hx₀b₁)
        have hne04 : b₀ ≠ b₄ := (Finset.mem_erase.mp hb₀_in).1
        have hne14 : b₁ ≠ b₄ := (Finset.mem_erase.mp hb₁_in).1
        have hne24 : b₂ ≠ b₄ := (Finset.mem_erase.mp hb₂_in).1
        have hne34 : b₃ ≠ b₄ := (Finset.mem_erase.mp hb₃_in).1
        rw [Finset.card_insert_of_notMem (by simp [hb01, hne02, hne03, hne04]),
          Finset.card_insert_of_notMem (by simp [hne12, hne13, hne14]),
          Finset.card_insert_of_notMem (by simp [hb23, hne24]),
          Finset.card_pair hne34, hL3_5]
    -- Extract intersection points x₁ ∈ b₀∩b₂, x₂ ∈ b₀∩b₃, x₃ ∈ b₁∩b₂, x₄ ∈ b₁∩b₃, and x₆ ∈ b₄ \ {x₀, x₅}!
    obtain ⟨x₁, hx₁⟩ := hpw b₀ hb₀L3 b₂ hb₂L3
    obtain ⟨x₂, hx₂⟩ := hpw b₀ hb₀L3 b₃ hb₃L3
    obtain ⟨x₃, hx₃⟩ := hpw b₁ hb₁L3 b₂ hb₂L3
    obtain ⟨x₄, hx₄⟩ := hpw b₁ hb₁L3 b₃ hb₃L3
    have hcard_b4 : ((b₄.erase x₀).erase x₅).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx05.symm, hx₅b₄⟩),
        Finset.card_erase_of_mem hx₀b₄, hL3_3 b₄ hb₄L3]
    obtain ⟨x₆, hx₆_eq⟩ := Finset.card_eq_one.mp hcard_b4
    have hx₆_in : x₆ ∈ (b₄.erase x₀).erase x₅ := hx₆_eq ▸ Finset.mem_singleton_self x₆
    have hx₆b₄ : x₆ ∈ b₄ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₆_in).2).2
    have hx₆5 : x₆ ≠ x₅ := (Finset.mem_erase.mp hx₆_in).1
    have hx₆0 : x₆ ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₆_in).2).1
    have hx₁b₀ : x₁ ∈ b₀ := (Finset.mem_inter.mp hx₁).1
    have hx₁b₂ : x₁ ∈ b₂ := (Finset.mem_inter.mp hx₁).2
    have hx₂b₀ : x₂ ∈ b₀ := (Finset.mem_inter.mp hx₂).1
    have hx₂b₃ : x₂ ∈ b₃ := (Finset.mem_inter.mp hx₂).2
    have hx₃b₁ : x₃ ∈ b₁ := (Finset.mem_inter.mp hx₃).1
    have hx₃b₂ : x₃ ∈ b₂ := (Finset.mem_inter.mp hx₃).2
    have hx₄b₁ : x₄ ∈ b₁ := (Finset.mem_inter.mp hx₄).1
    have hx₄b₃ : x₄ ∈ b₃ := (Finset.mem_inter.mp hx₄).2
    -- Prove all 7 points x₀, x₁, x₂, x₃, x₄, x₅, x₆ are pairwise distinct!
    have huniq_inter : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → ∀ u v, u ∈ a → u ∈ b → v ∈ a → v ∈ b → u = v := by
      intro a ha b hb hne u v hua hub hva hvb
      by_contra huv
      have hsub : ({u, v} : Finset (Fin 11)) ⊆ a ∩ b := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
      have h2 : 2 ≤ (a ∩ b).card := by
        calc 2 = ({u, v} : Finset (Fin 11)).card := (Finset.card_pair huv).symm
          _ ≤ (a ∩ b).card := Finset.card_le_card hsub
      have := hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
      omega
    have h01 : x₀ ≠ x₁ := fun h => hx₀_not_b₂ (h ▸ hx₁b₂)
    have h02 : x₀ ≠ x₂ := fun h => hx₀_not_b₃ (h ▸ hx₂b₃)
    have h03 : x₀ ≠ x₃ := fun h => hx₀_not_b₂ (h ▸ hx₃b₂)
    have h04 : x₀ ≠ x₄ := fun h => hx₀_not_b₃ (h ▸ hx₄b₃)
    have h15 : x₁ ≠ x₅ := fun h => hx₅_not_b₀ (h ▸ hx₁b₀)
    have h25 : x₂ ≠ x₅ := fun h => hx₅_not_b₀ (h ▸ hx₂b₀)
    have h35 : x₃ ≠ x₅ := fun h => hx₅_not_b₁ (h ▸ hx₃b₁)
    have h45 : x₄ ≠ x₅ := fun h => hx₅_not_b₁ (h ▸ hx₄b₁)
    have h12 : x₁ ≠ x₂ := fun h => h15 (huniq_inter b₂ hb₂L3 b₃ hb₃L3 hb23 x₁ x₅ hx₁b₂ (h ▸ hx₂b₃) hx₅b₂ hx₅b₃)
    have h13 : x₁ ≠ x₃ := fun h => h01.symm (huniq_inter b₀ hb₀L3 b₁ hb₁L3 hb01 x₁ x₀ hx₁b₀ (h ▸ hx₃b₁) hx₀b₀ hx₀b₁)
    have h14 : x₁ ≠ x₄ := fun h => h01.symm (huniq_inter b₀ hb₀L3 b₁ hb₁L3 hb01 x₁ x₀ hx₁b₀ (h ▸ hx₄b₁) hx₀b₀ hx₀b₁)
    have h23 : x₂ ≠ x₃ := fun h => h02.symm (huniq_inter b₀ hb₀L3 b₁ hb₁L3 hb01 x₂ x₀ hx₂b₀ (h ▸ hx₃b₁) hx₀b₀ hx₀b₁)
    have h24 : x₂ ≠ x₄ := fun h => h02.symm (huniq_inter b₀ hb₀L3 b₁ hb₁L3 hb01 x₂ x₀ hx₂b₀ (h ▸ hx₄b₁) hx₀b₀ hx₀b₁)
    have h34 : x₃ ≠ x₄ := fun h => h35 (huniq_inter b₂ hb₂L3 b₃ hb₃L3 hb23 x₃ x₅ hx₃b₂ (h ▸ hx₄b₃) hx₅b₂ hx₅b₃)
    have h16 : x₁ ≠ x₆ := fun h => hx₆0 (huniq_inter b₀ hb₀L3 b₄ hb₄L3 (Finset.mem_erase.mp hb₀_in).1 x₆ x₀ (h ▸ hx₁b₀) hx₆b₄ hx₀b₀ hx₀b₄)
    have h26 : x₂ ≠ x₆ := fun h => hx₆0 (huniq_inter b₀ hb₀L3 b₄ hb₄L3 (Finset.mem_erase.mp hb₀_in).1 x₆ x₀ (h ▸ hx₂b₀) hx₆b₄ hx₀b₀ hx₀b₄)
    have h36 : x₃ ≠ x₆ := fun h => hx₆0 (huniq_inter b₁ hb₁L3 b₄ hb₄L3 (Finset.mem_erase.mp hb₁_in).1 x₆ x₀ (h ▸ hx₃b₁) hx₆b₄ hx₀b₁ hx₀b₄)
    have h46 : x₄ ≠ x₆ := fun h => hx₆0 (huniq_inter b₁ hb₁L3 b₄ hb₄L3 (Finset.mem_erase.mp hb₁_in).1 x₆ x₀ (h ▸ hx₄b₁) hx₆b₄ hx₀b₁ hx₀b₄)
    -- Identify all 5 triples explicitly!
    have hb₀_eq : b₀ = {x₀, x₁, x₂} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12, hL3_3 b₀ hb₀L3]
    have hb₁_eq : b₁ = {x₀, x₃, x₄} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [h03, h04]), Finset.card_pair h34, hL3_3 b₁ hb₁L3]
    have hb₂_eq : b₂ = {x₁, x₃, x₅} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [h13, h15]), Finset.card_pair h35, hL3_3 b₂ hb₂L3]
    have hb₃_eq : b₃ = {x₂, x₄, x₅} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [h24, h25]), Finset.card_pair h45, hL3_3 b₃ hb₃L3]
    have hb₄_eq : b₄ = {x₀, x₅, x₆} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hx05, hx₆0.symm]), Finset.card_pair hx₆5.symm, hL3_3 b₄ hb₄L3]
    -- Build bijection ψ : Fin 11 ≃ Fin 11 sending 0..6 ↦ x₀..x₆ and 7..10 ↦ Finset.univ \ S7!
    let S7 : Finset (Fin 11) := {x₀, x₁, x₂, x₃, x₄, x₅, x₆}
    have hS7_card : S7.card = 7 := by
      dsimp only [S7]
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, h04, hx05, hx₆0.symm]),
        Finset.card_insert_of_notMem (by simp [h12, h13, h14, h15, h16]),
        Finset.card_insert_of_notMem (by simp [h23, h24, h25, h26]),
        Finset.card_insert_of_notMem (by simp [h34, h35, h36]),
        Finset.card_insert_of_notMem (by simp [h45, h46]),
        Finset.card_pair hx₆5.symm]
    let Z4 : Finset (Fin 11) := Finset.univ \ S7
    have hZ4_card : Z4.card = 4 := by
      dsimp only [Z4]; rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS7_card]
    let eZ4 : Z4 ≃ Fin 4 := Z4.equivFinOfCardEq hZ4_card
    let ψ : Fin 11 → Fin 11 := fun k =>
      match k.val with
      | 0 => x₀
      | 1 => x₁
      | 2 => x₂
      | 3 => x₃
      | 4 => x₄
      | 5 => x₅
      | 6 => x₆
      | _ => (eZ4.symm ⟨k.val - 7, by omega⟩).1
    have hψ_S7 : ∀ k : Fin 11, k.val < 7 → ψ k ∈ S7 := by
      intro k hk
      rcases k with ⟨kv, _⟩
      dsimp only [ψ, S7] at hk ⊢
      interval_cases kv <;> simp
    have hψ_ge7 : ∀ k : Fin 11, 7 ≤ k.val → ψ k = (eZ4.symm ⟨k.val - 7, by omega⟩).1 := by
      intro k hk
      rcases k with ⟨kv, _⟩
      dsimp only [ψ] at hk ⊢
      interval_cases kv <;> rfl
    have hψ_Z4 : ∀ k : Fin 11, 7 ≤ k.val → ψ k ∈ Z4 := fun k hk => by
      rw [hψ_ge7 k hk]; exact (eZ4.symm _).2
    have hψ_inj : Function.Injective ψ := by
      intro a b hab
      by_cases ha : a.val < 7 <;> by_cases hb : b.val < 7
      · have hval : a.val = b.val := by
          rcases a with ⟨av, _⟩; rcases b with ⟨bv, _⟩
          dsimp only [ψ] at hab
          dsimp only at ha hb ⊢
          interval_cases av <;> interval_cases bv <;> first
            | rfl
            | exact absurd hab h01 | exact absurd hab.symm h01
            | exact absurd hab h02 | exact absurd hab.symm h02
            | exact absurd hab h03 | exact absurd hab.symm h03
            | exact absurd hab h04 | exact absurd hab.symm h04
            | exact absurd hab hx05 | exact absurd hab.symm hx05
            | exact absurd hab hx₆0.symm | exact absurd hab.symm hx₆0.symm
            | exact absurd hab h12 | exact absurd hab.symm h12
            | exact absurd hab h13 | exact absurd hab.symm h13
            | exact absurd hab h14 | exact absurd hab.symm h14
            | exact absurd hab h15 | exact absurd hab.symm h15
            | exact absurd hab h16 | exact absurd hab.symm h16
            | exact absurd hab h23 | exact absurd hab.symm h23
            | exact absurd hab h24 | exact absurd hab.symm h24
            | exact absurd hab h25 | exact absurd hab.symm h25
            | exact absurd hab h26 | exact absurd hab.symm h26
            | exact absurd hab h34 | exact absurd hab.symm h34
            | exact absurd hab h35 | exact absurd hab.symm h35
            | exact absurd hab h36 | exact absurd hab.symm h36
            | exact absurd hab h45 | exact absurd hab.symm h45
            | exact absurd hab h46 | exact absurd hab.symm h46
            | exact absurd hab hx₆5.symm | exact absurd hab.symm hx₆5.symm
        exact Fin.ext hval
      · exfalso
        have h1 : ψ a ∈ S7 := hψ_S7 a ha
        have h2 : ψ b ∈ Z4 := hψ_Z4 b (by omega)
        exact (Finset.mem_sdiff.mp h2).2 (hab ▸ h1)
      · exfalso
        have h1 : ψ b ∈ S7 := hψ_S7 b hb
        have h2 : ψ a ∈ Z4 := hψ_Z4 a (by omega)
        exact (Finset.mem_sdiff.mp h2).2 (hab.symm ▸ h1)
      · rw [hψ_ge7 a (by omega), hψ_ge7 b (by omega)] at hab
        have heq := eZ4.symm.injective (Subtype.ext hab)
        have hval := Fin.mk.inj heq
        exact Fin.ext (by omega)
    let e : Fin 11 ≃ Fin 11 := Equiv.ofBijective ψ (Finite.injective_iff_bijective.mp hψ_inj)
    refine color_of_canonical_matrix L hsize hlin hle3 hL3_5 fanoTriples fanoTriples_card
      fanoColorMat fanoColorMat_symm fanoColorMat_triple fanoColorMat_proper e.symm e.symm.injective ?_
    intro b hb
    have hb_cases : b ∈ ({b₀, b₁, b₂, b₃, b₄} : Finset (Finset (Fin 11))) := hL3_eq ▸ hb
    have hx0 : e.symm x₀ = 0 := e.symm_apply_eq.mpr rfl
    have hx1 : e.symm x₁ = 1 := e.symm_apply_eq.mpr rfl
    have hx2 : e.symm x₂ = 2 := e.symm_apply_eq.mpr rfl
    have hx3 : e.symm x₃ = 3 := e.symm_apply_eq.mpr rfl
    have hx4 : e.symm x₄ = 4 := e.symm_apply_eq.mpr rfl
    have hx5 : e.symm x₅ = 5 := e.symm_apply_eq.mpr rfl
    have hx6 : e.symm x₆ = 6 := e.symm_apply_eq.mpr rfl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb_cases
    rcases hb_cases with rfl | rfl | rfl | rfl | rfl
    · rw [hb₀_eq]; simp only [Finset.image_insert, Finset.image_singleton, hx0, hx1, hx2]; decide
    · rw [hb₁_eq]; simp only [Finset.image_insert, Finset.image_singleton, hx0, hx3, hx4]; decide
    · rw [hb₂_eq]; simp only [Finset.image_insert, Finset.image_singleton, hx1, hx3, hx5]; decide
    · rw [hb₃_eq]; simp only [Finset.image_insert, Finset.image_singleton, hx2, hx4, hx5]; decide
    · rw [hb₄_eq]; simp only [Finset.image_insert, Finset.image_singleton, hx0, hx5, hx6]; decide

private lemma five_triples_not_in_six_set (L : Finset (Finset (Fin 11)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL3_5 : (L.filter fun b => 3 ≤ b.card).card = 5)
    (S6 : Finset (Fin 11)) (hS6 : S6.card = 6) :
    ∃ v : Fin 11, v ∉ S6 ∧ ∃ b ∈ L.filter (fun b => 3 ≤ b.card), v ∈ b := by
  let L3 := L.filter fun b => 3 ≤ b.card
  have hL3_c : L3.card = 5 := hL3_5
  by_contra hall
  push Not at hall
  have hsub6 : ∀ b ∈ L3, b ⊆ S6 := fun b hb v hv => by
    by_contra hv6; exact hall v hv6 b hb hv
  have hL3_3 : ∀ b ∈ L3, b.card = 3 := fun b hb => by
    have := hle3 b (Finset.mem_filter.mp hb).1; have := (Finset.mem_filter.mp hb).2; omega
  -- Every v ∈ S6 lies in at most 2 triples of L3 (since each triple takes 2 other vertices of S6, and |S6 \ {v}| = 5)!
  have hdeg_le2 : ∀ v ∈ S6, (L3.filter fun b => v ∈ b).card ≤ 2 := by
    intro v hv
    let Lv := L3.filter fun b => v ∈ b
    have hdisj : Set.PairwiseDisjoint (Lv : Set (Finset (Fin 11))) (fun b => b.erase v) := by
      intro a ha b hb hab
      change Disjoint (a.erase v) (b.erase v)
      rw [Finset.disjoint_left]
      intro u hua hub
      have huv : u ≠ v := (Finset.mem_erase.mp hua).1
      have hsub : ({u, v} : Finset (Fin 11)) ⊆ a ∩ b := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hua).2, (Finset.mem_erase.mp hub).2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
      have h2 : 2 ≤ (a ∩ b).card := by
        calc 2 = ({u, v} : Finset (Fin 11)).card := (Finset.card_pair huv).symm
          _ ≤ (a ∩ b).card := Finset.card_le_card hsub
      have := hlin a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
        b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1 hab
      omega
    have hsub : Lv.biUnion (fun b => b.erase v) ⊆ S6.erase v := by
      intro u hu
      obtain ⟨b, hb, hub⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hub).1,
        hsub6 b (Finset.mem_filter.mp hb).1 (Finset.mem_erase.mp hub).2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem hv, hS6] at hcard
    have hsum : ∑ b ∈ Lv, (b.erase v).card = 2 * Lv.card := by
      calc ∑ b ∈ Lv, (b.erase v).card
          = ∑ _b ∈ Lv, 2 := Finset.sum_congr rfl fun b hb => by
              rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hb).2,
                hL3_3 b (Finset.mem_filter.mp hb).1]
        _ = 2 * Lv.card := by simp [Nat.mul_comm]
    change Lv.card ≤ 2
    omega
  have hbc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (r := fun (v : Fin 11) (b : Finset (Fin 11)) => v ∈ b) (s := S6) (t := L3)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hbc
  have hL_le : ∑ v ∈ S6, (L3.filter fun b => v ∈ b).card ≤ 12 := by
    calc ∑ v ∈ S6, (L3.filter fun b => v ∈ b).card
        ≤ ∑ _v ∈ S6, 2 := Finset.sum_le_sum fun v hv => hdeg_le2 v hv
      _ = 12 := by simp [hS6]
  have hR_eq : ∑ b ∈ L3, (S6.filter fun v => v ∈ b).card = 15 := by
    calc ∑ b ∈ L3, (S6.filter fun v => v ∈ b).card
        = ∑ b ∈ L3, b.card := Finset.sum_congr rfl fun b hb => by
            congr 1; ext v; simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun hv => ⟨hsub6 b hb hv, hv⟩⟩
      _ = ∑ _b ∈ L3, 3 := Finset.sum_congr rfl fun b hb => hL3_3 b hb
      _ = 15 := by simp [L3, hL3_5]
  omega

end Helpers

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 L hsize hlin hcov hcore hgt hL3_4 hle3
  -- Step 1: Extract maximal peeled critical core M and close matching-absorption Vizing cases
  obtain ⟨S, hSL, hSL3, hSdeg, _⟩ := hcore
  obtain ⟨M, hML, hSM, hMdeg, hMext⟩ := E19H2Core.exists_maximal_peeled_core L S hSL hSdeg
  have hML3 : ∀ a ∈ L, 3 ≤ a.card → a ∈ M := fun a ha h3 => hSM (hSL3 a ha h3)
  by_cases habs : ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
      (ms : Fin k → Finset (Finset (Fin 11))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ j, ∀ e ∈ ms j, e ∈ M ∧ e.card = 2) ∧
      (∀ j, ∀ e₁ ∈ ms j, ∀ e₂ ∈ ms j, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ j, ∀ e ∈ ms j, ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = j → Disjoint e A.1) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (ms j₁) (ms j₂)) ∧
      ∀ v : Fin 11, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \
        (Finset.univ.biUnion ms)).card + 1 ≤ 11
  · obtain ⟨k, c3, ms, hc3, hsub, hdisj, havoid, hpair, hviz⟩ := habs
    exact hMext (color_of_absorbed_vizing_on_core (by decide : 0 < 11) L M hML hsize c3 ms
      hc3 hsub hdisj havoid hpair hviz)
  -- Step 2: Close |L_3| = 4 unconditionally via color_of_four_classes_n11
  let L3 := L.filter fun b => 3 ≤ b.card
  by_cases hm4 : L3.card = 4
  · let e4 : L3 ≃ Fin 4 := L3.equivFinOfCardEq hm4
    let C : Fin 4 → Finset (Finset (Fin 11)) := fun j => {(e4.symm j).1}
    refine color_of_four_classes_n11 L hsize hlin hcov hle3 C ?_ ?_ ?_ ?_ ?_ ?_
    · intro j b hb; rw [Finset.mem_singleton.mp hb]; exact (e4.symm j).2
    · intro b hb; exact ⟨e4 ⟨b, hb⟩, by simp [C]⟩
    · intro j₁ j₂ hne
      rw [Finset.disjoint_singleton]
      exact fun h => hne (e4.symm.injective (Subtype.ext h))
    · intro j a ha b hb hne
      exfalso; exact hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)
    · exact Or.inl ⟨(e4.symm 0).1, rfl⟩
    · intro j _; exact ⟨(e4.symm j).1, rfl⟩
  -- Step 3: Close |L_3| = 5 unconditionally (disjoint pair -> 4-class Tutte; pairwise intersecting -> Star/Sub-Fano)
  by_cases hm5 : L3.card = 5
  · by_cases hdisj5 : ∃ a ∈ L3, ∃ b ∈ L3, Disjoint a b
    · obtain ⟨b₁, hb₁, b₂, hb₂, hdisj12⟩ := hdisj5
      have hb12_ne : b₁ ≠ b₂ := by
        intro h; subst h
        have h3 : 3 ≤ b₁.card := (Finset.mem_filter.mp hb₁).2
        have hemp : b₁ = ∅ := disjoint_self.mp hdisj12
        rw [hemp, Finset.card_empty] at h3; omega
      have hS6 : (b₁ ∪ b₂).card = 6 := by
        have h1 : b₁.card = 3 := by have := hle3 b₁ (Finset.mem_filter.mp hb₁).1; have := (Finset.mem_filter.mp hb₁).2; omega
        have h2 : b₂.card = 3 := by have := hle3 b₂ (Finset.mem_filter.mp hb₂).1; have := (Finset.mem_filter.mp hb₂).2; omega
        rw [Finset.card_union_of_disjoint hdisj12, h1, h2]
      have hex_out := five_triples_not_in_six_set L hlin hle3 hm5 (b₁ ∪ b₂) hS6
      let L3rem := L3 \ {b₁, b₂}
      have hrem3 : L3rem.card = 3 := by
        have hsub : ({b₁, b₂} : Finset (Finset (Fin 11))) ⊆ L3 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [card_sdiff_sub hsub, hm5, Finset.card_pair hb12_ne]
      let e3 : L3rem ≃ Fin 3 := L3rem.equivFinOfCardEq hrem3
      let C : Fin 4 → Finset (Finset (Fin 11)) := fun j =>
        if h0 : j.val = 0 then {b₁, b₂} else {(e3.symm ⟨j.val - 1, by omega⟩).1}
      refine color_of_four_classes_n11 L hsize hlin hcov hle3 C ?_ ?_ ?_ ?_ ?_ ?_
      · intro j b hb
        dsimp only [C] at hb
        split_ifs at hb with h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl <;> assumption
        · rw [Finset.mem_singleton.mp hb]
          exact (Finset.mem_sdiff.mp (e3.symm _).2).1
      · intro b hb
        by_cases h12 : b ∈ ({b₁, b₂} : Finset (Finset (Fin 11)))
        · exact ⟨0, by simp [C, h12]⟩
        · let i := e3 ⟨b, Finset.mem_sdiff.mpr ⟨hb, h12⟩⟩
          refine ⟨⟨i.val + 1, by omega⟩, ?_⟩
          dsimp only [C]
          rw [dif_neg (by omega)]
          have : (⟨i.val + 1 - 1, by omega⟩ : Fin 3) = i := Fin.ext (by dsimp only; omega)
          rw [this]; simp [i]
      · intro j₁ j₂ hne
        dsimp only [C]
        split_ifs with h1 h2
        · exfalso; exact hne (Fin.ext (by omega))
        · rw [Finset.disjoint_right]
          intro b hb; rw [Finset.mem_singleton.mp hb]
          exact (Finset.mem_sdiff.mp (e3.symm _).2).2
        · rw [Finset.disjoint_left]
          intro b hb; rw [Finset.mem_singleton.mp hb]
          exact (Finset.mem_sdiff.mp (e3.symm _).2).2
        · rw [Finset.disjoint_singleton]
          intro heq
          have hsub := e3.symm.injective (Subtype.ext heq)
          have hv := Fin.mk.inj hsub
          exact hne (Fin.ext (by omega))
      · intro j a ha b hb hne
        dsimp only [C] at ha hb
        split_ifs at ha hb with h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hne
          · exact hdisj12
          · exact hdisj12.symm
          · exact absurd rfl hne
        · exfalso; exact hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)
      · exact Or.inr ⟨b₁, b₂, hb12_ne, hdisj12, rfl, hex_out⟩
      · intro j hj
        refine ⟨(e3.symm ⟨j.val - 1, by omega⟩).1, ?_⟩
        exact dif_neg (fun h => hj (Fin.ext h))
    · push Not at hdisj5
      have hpw : ∀ a ∈ L3, ∀ b ∈ L3, (a ∩ b).Nonempty := fun a ha b hb => by
        obtain ⟨x, hxa, hxb⟩ := Finset.not_disjoint_iff.mp (hdisj5 a ha b hb)
        exact ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩
      exact color_m5_pairwise_intersecting_n11 L hsize hlin hle3 hm5 hpw
  -- Step 4: Now 6 ≤ |L_3|; route |L_3| ≤ 10 to H1 and 11 ≤ |L_3| to H2!
  have hMpack : ∃ S' ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S') ∧
      (∀ a ∈ S', 11 ≤ ((S'.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (ms : Fin k → Finset (Finset (Fin 11))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ j, ∀ e ∈ ms j, e ∈ S' ∧ e.card = 2) ∧
        (∀ j, ∀ e₁ ∈ ms j, ∀ e₂ ∈ ms j, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ j, ∀ e ∈ ms j, ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = j → Disjoint e A.1) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (ms j₁) (ms j₂)) ∧
        ∀ v : Fin 11, k + ((S'.filter fun e => e.card = 2 ∧ v ∈ e) \
          (Finset.univ.biUnion ms)).card + 1 ≤ 11 :=
    ⟨M, hML, hML3, hMdeg, habs⟩
  have hL3_ge6 : 6 ≤ (L.filter fun b => 3 ≤ b.card).card := by
    dsimp only [L3] at hm4 hm5; omega
  by_cases hle10 : (L.filter fun b => 3 ≤ b.card).card ≤ 10
  · exact h1 L hsize hlin hcov hMpack hgt hL3_ge6 hle10 hle3
  · exact h2 L hsize hlin hcov hMpack hgt (by omega) hle3

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H2_R1
