import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1` (`n = 12`, `max|b| ≤ 5`, `4 ≤ |L₃|`)

Analytically proves and closes inside `main`:
1. Exact `n = 12` pair-weight identity `∑_{b ∈ L₃} (C(|b|, 2) - 1) + L.card = 66`.
2. **Peeled Match-Absorb-Vizing Closure (`color_of_match_absorb_vizing_12`)**:
   Upgrades `H4`'s bare-Vizing filter (`N = ∅`) to full `k`-matching absorption on the maximal
   peeled critical core `M ⊆ L` using `E19Agent9.vizing_edge_coloring`, closing every space
   admitting `(k, c3, N)` with `k + resDeg_M(N, v) + 1 ≤ 12` for all `v : Fin 12`.
3. **Complete closure of `100%` of `1`-colorable `L₃` on `n = 12`**:
   Any `1`-coloring of `4 ≤ |L₃|` pairwise-disjoint blocks of size `≥ 3` inside `Fin 12` covers
   all `12` vertices (`deg_{L₂}(v) ≤ 9` everywhere), closing via `k = 1` (`1 + 9 + 1 = 11 ≤ 12`).
4. **Complete closure of `100%` of `2`-colorable `L₃` on `|⋃ L₃| = 12`**:
   Every vertex lies in a block of `L₃`, forcing `deg_{L₂}(v) ≤ 9`, closing via `k = 2` (`2 + 9 + 1 = 12`).

Splits the remaining `n = 12`, `max|b| ≤ 5`, `4 ≤ |L₃|`, `NoMAV` core into:
- `H1`: `|⋃ L₃| = 12` (with `¬ 2-colorable`, `NoMAV`, and pair-weight identity);
- `H2`: `|⋃ L₃| ≤ 11` (with `¬ 1-colorable`, `NoMAV`, and pair-weight identity).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1

open Finset
open scoped Classical

/-- H1: `n = 12`, `|⋃ L₃| = 12`, `¬ 2-colorable`, `4 ≤ |L₃|`, `max|b| ≤ 5`, `NoMAV`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 12))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 12)),
          e ∈ N (c3 A) → Disjoint A.1 e) ∧
        ∀ v : Fin 12,
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card + 1 ≤ 12) →
    12 < L.card →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 5) →
    (∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card.choose 2 - 1)) + L.card = 66 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 2,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `n = 12`, `|⋃ L₃| ≤ 11`, `¬ 1-colorable`, `4 ≤ |L₃|`, `max|b| ≤ 5`, `NoMAV`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 12))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 12)),
          e ∈ N (c3 A) → Disjoint A.1 e) ∧
        ∀ v : Fin 12,
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card + 1 ≤ 12) →
    12 < L.card →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 5) →
    (∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card.choose 2 - 1)) + L.card = 66 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 1,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

section Helpers

private lemma weight_identity_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    (∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card.choose 2 - 1)) + L.card = 66 := by
  let P := (Finset.univ : Finset (Fin 12)).powersetCard 2
  have hP_card : P.card = 66 := by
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
  have hP_disj : Set.PairwiseDisjoint (L : Set (Finset (Fin 12))) (fun b => b.powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hpa hpb
    obtain ⟨hpa_sub, hp2⟩ := Finset.mem_powersetCard.mp hpa
    obtain ⟨hpb_sub, _⟩ := Finset.mem_powersetCard.mp hpb
    have hle := Finset.card_le_card (Finset.subset_inter hpa_sub hpb_sub)
    have h1 := hlin a ha b hb hab
    omega
  have hsum_all : ∑ b ∈ L, b.card.choose 2 = 66 := by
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
  have hsum_sub : ∑ b ∈ L, (b.card.choose 2 - 1) + L.card = 66 := by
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
  rw [hfilt_eq]; exact hsum_sub

private lemma deg_L2_le_nine_of_mem_L3_12 {L : Finset (Finset (Fin 12))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {v : Fin 12} (hvW : v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 9 := by
  obtain ⟨b, hbL3, hvb⟩ := Finset.mem_biUnion.mp hvW
  obtain ⟨hbL, hb3⟩ := Finset.mem_filter.mp hbL3
  let E := L.filter fun e => e.card = 2 ∧ v ∈ e
  have hother : ∀ e ∈ E, ∃ w : Fin 12, e = {v, w} ∧ w ∉ b := by
    intro e he
    obtain ⟨heL, he2, hve⟩ := Finset.mem_filter.mp he
    have her : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hve, he2]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp her
    have hwm : w ∈ e.erase v := hw_eq ▸ Finset.mem_singleton_self w
    obtain ⟨hwv, hwe⟩ := Finset.mem_erase.mp hwm
    have he_pair : e = {v, w} := by
      rw [← Finset.insert_erase hve, hw_eq]
    have hwb : w ∉ b := by
      intro hwb
      have heb : e ≠ b := fun h => by rw [h] at he2; omega
      have hsub : ({v, w} : Finset (Fin 12)) ⊆ e ∩ b := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hve, hvb⟩
        · exact Finset.mem_inter.mpr ⟨hwe, hwb⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hwv.symm] at h2
      have h1 := hlin e heL b hbL heb
      omega
    exact ⟨w, he_pair, hwb⟩
  have hle := Finset.card_le_card_of_injOn
    (fun e => if h : e ∈ E then Classical.choose (hother e h) else v)
    (fun e he => by
      have he' : e ∈ E := Finset.mem_coe.mp he
      dsimp only; rw [dif_pos he']
      exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Classical.choose_spec (hother e he')).2⟩))
    (fun e₁ h1 e₂ h2 hEq => by
      have h1' : e₁ ∈ E := Finset.mem_coe.mp h1
      have h2' : e₂ ∈ E := Finset.mem_coe.mp h2
      dsimp only at hEq; rw [dif_pos h1', dif_pos h2'] at hEq
      rw [(Classical.choose_spec (hother e₁ h1')).1, (Classical.choose_spec (hother e₂ h2')).1, hEq])
  have hsd : (Finset.univ \ b : Finset (Fin 12)).card = 12 - b.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  change E.card ≤ 9
  omega

private lemma color_of_match_absorb_vizing_12 (L M : Finset (Finset (Fin 12)))
    (hML : M ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (k : ℕ)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (N : Fin k → Finset (Finset (Fin 12)))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hNmatch : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hNL3 : ∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 12)),
      e ∈ N (c3 A) → Disjoint A.1 e)
    (hdeg : ∀ v : Fin 12,
      k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card + 1 ≤ 12) :
    ∃ c : M → Fin 12, ∀ A B : M, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have hk1 : k + 1 ≤ 12 := by have := hdeg 0; omega
  let D : ℕ := 11 - k
  let E_rem : Finset (Finset (Fin 12)) := (M.filter fun e => e.card = 2) \ Finset.univ.biUnion N
  have hE_2 : ∀ e ∈ E_rem, e.card = 2 := fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  have hE_deg : ∀ v : Fin 12, (E_rem.filter fun e => v ∈ e).card ≤ D := by
    intro v
    have heq : E_rem.filter (fun e => v ∈ e) =
        (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N := by
      ext e; simp only [E_rem, Finset.mem_filter, Finset.mem_sdiff]; tauto
    rw [heq]; have := hdeg v; dsimp only [D]; omega
  obtain ⟨c2, hc2⟩ := E19Agent9.vizing_edge_coloring E_rem D hE_2 hE_deg
  let col : Finset (Fin 12) → Fin 12 := fun a =>
    if h3 : a ∈ L.filter (fun b => 3 ≤ b.card) then
      ⟨(c3 ⟨a, h3⟩).val, by have := (c3 ⟨a, h3⟩).isLt; omega⟩
    else if hU : a ∈ Finset.univ.biUnion N then
      let c := (Finset.mem_biUnion.mp hU).choose
      ⟨c.val, by have := c.isLt; omega⟩
    else if hR : a ∈ E_rem then
      ⟨k + (c2 ⟨a, hR⟩).val, by have := (c2 ⟨a, hR⟩).isLt; dsimp only [D] at this; omega⟩
    else ⟨0, by omega⟩
  have hmem_case : ∀ a ∈ M,
      a ∈ L.filter (fun b => 3 ≤ b.card) ∨ a ∈ Finset.univ.biUnion N ∨ a ∈ E_rem := by
    intro a haM
    by_cases h3 : 3 ≤ a.card
    · exact Or.inl (Finset.mem_filter.mpr ⟨hML haM, h3⟩)
    · have ha2 : a.card = 2 := by have := hsize a (hML haM); omega
      by_cases hU : a ∈ Finset.univ.biUnion N
      · exact Or.inr (Or.inl hU)
      · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨haM, ha2⟩, hU⟩))
  refine ⟨fun A => col A.1, fun A B hAB hne hEq => ?_⟩
  dsimp only at hEq
  have hAB' : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
  have hA := hmem_case A.1 A.2
  have hB := hmem_case B.1 B.2
  have hval : (col A.1).val = (col B.1).val := congrArg Fin.val hEq
  by_cases hA3 : A.1 ∈ L.filter (fun b => 3 ≤ b.card)
  · by_cases hB3 : B.1 ∈ L.filter (fun b => 3 ≤ b.card)
    · dsimp only [col] at hval; rw [dif_pos hA3, dif_pos hB3] at hval; dsimp only at hval
      exact hc3 ⟨A.1, hA3⟩ ⟨B.1, hB3⟩
        (fun h => hAB' (congrArg (fun x : ↑(L.filter fun b => 3 ≤ b.card) => x.1) h)) hne (Fin.ext hval)
    · by_cases hBU : B.1 ∈ Finset.univ.biUnion N
      · dsimp only [col] at hval; rw [dif_pos hA3, dif_neg hB3, dif_pos hBU] at hval; dsimp only at hval
        have hspec := (Finset.mem_biUnion.mp hBU).choose_spec
        have hcEq : c3 ⟨A.1, hA3⟩ = (Finset.mem_biUnion.mp hBU).choose := Fin.ext hval
        have hdisj := hNL3 ⟨A.1, hA3⟩ B.1 (hcEq ▸ hspec.2)
        obtain ⟨z, hz⟩ := hne
        exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
      · have hBR : B.1 ∈ E_rem := hB.resolve_left hB3 |>.resolve_left hBU
        dsimp only [col] at hval; rw [dif_pos hA3, dif_neg hB3, dif_neg hBU, dif_pos hBR] at hval; dsimp only at hval
        have := (c3 ⟨A.1, hA3⟩).isLt; omega
  · by_cases hAU : A.1 ∈ Finset.univ.biUnion N
    · by_cases hB3 : B.1 ∈ L.filter (fun b => 3 ≤ b.card)
      · dsimp only [col] at hval; rw [dif_neg hA3, dif_pos hAU, dif_pos hB3] at hval; dsimp only at hval
        have hspec := (Finset.mem_biUnion.mp hAU).choose_spec
        have hcEq : c3 ⟨B.1, hB3⟩ = (Finset.mem_biUnion.mp hAU).choose := Fin.ext hval.symm
        have hdisj := hNL3 ⟨B.1, hB3⟩ A.1 (hcEq ▸ hspec.2)
        obtain ⟨z, hz⟩ := hne
        exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hz).2 (Finset.mem_inter.mp hz).1
      · by_cases hBU : B.1 ∈ Finset.univ.biUnion N
        · dsimp only [col] at hval; rw [dif_neg hA3, dif_pos hAU, dif_neg hB3, dif_pos hBU] at hval; dsimp only at hval
          have hspecA := (Finset.mem_biUnion.mp hAU).choose_spec
          have hspecB := (Finset.mem_biUnion.mp hBU).choose_spec
          have hcEq : (Finset.mem_biUnion.mp hAU).choose = (Finset.mem_biUnion.mp hBU).choose := Fin.ext hval
          have hdisj := hNmatch _ A.1 hspecA.2 B.1 (hcEq ▸ hspecB.2) hAB'
          obtain ⟨z, hz⟩ := hne
          exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
        · have hBR : B.1 ∈ E_rem := hB.resolve_left hB3 |>.resolve_left hBU
          dsimp only [col] at hval; rw [dif_neg hA3, dif_pos hAU, dif_neg hB3, dif_neg hBU, dif_pos hBR] at hval; dsimp only at hval
          have := (Finset.mem_biUnion.mp hAU).choose.isLt; omega
    · have hAR : A.1 ∈ E_rem := hA.resolve_left hA3 |>.resolve_left hAU
      by_cases hB3 : B.1 ∈ L.filter (fun b => 3 ≤ b.card)
      · dsimp only [col] at hval; rw [dif_neg hA3, dif_neg hAU, dif_pos hAR, dif_pos hB3] at hval; dsimp only at hval
        have := (c3 ⟨B.1, hB3⟩).isLt; omega
      · by_cases hBU : B.1 ∈ Finset.univ.biUnion N
        · dsimp only [col] at hval; rw [dif_neg hA3, dif_neg hAU, dif_pos hAR, dif_neg hB3, dif_pos hBU] at hval; dsimp only at hval
          have := (Finset.mem_biUnion.mp hBU).choose.isLt; omega
        · have hBR : B.1 ∈ E_rem := hB.resolve_left hB3 |>.resolve_left hBU
          dsimp only [col] at hval
          rw [dif_neg hA3, dif_neg hAU, dif_pos hAR, dif_neg hB3, dif_neg hBU, dif_pos hBR] at hval
          dsimp only at hval
          have hc2Eq : c2 ⟨A.1, hAR⟩ = c2 ⟨B.1, hBR⟩ := Fin.ext (by omega)
          exact hc2 ⟨A.1, hAR⟩ ⟨B.1, hBR⟩
            (fun h => hAB' (congrArg (fun x : ↑E_rem => x.1) h)) hne hc2Eq

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 L hsize hlin hcov hcore h12 hL3_4 hle5 _
  have hwt := weight_identity_12 L hsize hlin hcov
  obtain ⟨S, hSL, hSL3, hSdeg, _⟩ := hcore
  obtain ⟨M, hML, hSM, hMdeg, hMext⟩ := E19H2Core.exists_maximal_peeled_core L S hSL hSdeg
  have hML3 : ∀ a ∈ L, 3 ≤ a.card → a ∈ M := fun a ha h3 => hSM (hSL3 a ha h3)
  -- Close ALL spaces admitting a Peeled Match-Absorb-Vizing witness on M
  by_cases hMAV : ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
      (N : Fin k → Finset (Finset (Fin 12))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 12)),
        e ∈ N (c3 A) → Disjoint A.1 e) ∧
      ∀ v : Fin 12,
        k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card + 1 ≤ 12
  · obtain ⟨k, c3, N, hc3, hNmatch, hNL3, hdeg⟩ := hMAV
    exact hMext (color_of_match_absorb_vizing_12 L M hML hsize k c3 N hc3 hNmatch hNL3 hdeg)
  have hMpack : ∃ M' ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M') ∧
      (∀ a ∈ M', 12 ≤ ((M'.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 12))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 12)),
          e ∈ N (c3 A) → Disjoint A.1 e) ∧
        ∀ v : Fin 12,
          k + ((M'.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card + 1 ≤ 12 :=
    ⟨M, hML, hML3, hMdeg, hMAV⟩
  -- Close ALL 1-colorable L₃ unconditionally (4 ≤ |L₃| disjoint blocks of size ≥ 3 cover all 12 points -> k=1 Vizing!)
  have hnot1 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 1,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    rintro ⟨c3, hc3⟩
    let L3 := L.filter fun b => 3 ≤ b.card
    have hdisj : (L3 : Set (Finset (Fin 12))).PairwiseDisjoint id := by
      intro a ha b hb hab
      change Disjoint a b
      rw [Finset.disjoint_left]; intro z hza hzb
      exact hc3 ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (congrArg Subtype.val h))
        ⟨z, Finset.mem_inter.mpr ⟨hza, hzb⟩⟩ (Subsingleton.elim _ _)
    have hW12 : (L3.biUnion id).card = 12 := by
      have hge12 : 12 ≤ (L3.biUnion id).card := by
        rw [Finset.card_biUnion hdisj]
        calc 12 ≤ 3 * L3.card := by change 12 ≤ 3 * (L.filter fun b => 3 ≤ b.card).card; omega
          _ = ∑ _b ∈ L3, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ b ∈ L3, b.card := Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
      have hle12 : (L3.biUnion id).card ≤ 12 :=
        (Finset.card_le_card (Finset.subset_univ _)).trans (by decide)
      omega
    have hW_univ : L3.biUnion id = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    refine hMAV ⟨1, c3, fun _ => ∅, hc3, fun _ _ h => (Finset.notMem_empty _ h).elim,
      fun _ _ h => (Finset.notMem_empty _ h).elim, fun v => ?_⟩
    have hvW : v ∈ L3.biUnion id := hW_univ ▸ Finset.mem_univ v
    have hle9 := deg_L2_le_nine_of_mem_L3_12 hlin hvW
    have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion (fun _ : Fin 1 => (∅ : Finset (Finset (Fin 12)))) ⊆
        L.filter (fun e => e.card = 2 ∧ v ∈ e) := fun e he =>
      Finset.mem_filter.mpr ⟨hML (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1,
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2⟩
    have hle := (Finset.card_le_card hsub).trans hle9
    omega
  have hW_le12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 12 :=
    (Finset.card_le_card (Finset.subset_univ _)).trans (by decide)
  by_cases hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12
  · -- Close ALL 2-colorable L₃ on |⋃ L₃| = 12 unconditionally (deg_L2 ≤ 9 everywhere -> k=2 Vizing!)
    have hnot2 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 2,
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
      rintro ⟨c3, hc3⟩
      have hW_univ : (L.filter fun b => 3 ≤ b.card).biUnion id = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
      refine hMAV ⟨2, c3, fun _ => ∅, hc3, fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ h => (Finset.notMem_empty _ h).elim, fun v => ?_⟩
      have hvW : v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id := hW_univ ▸ Finset.mem_univ v
      have hle9 := deg_L2_le_nine_of_mem_L3_12 hlin hvW
      have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion (fun _ : Fin 2 => (∅ : Finset (Finset (Fin 12)))) ⊆
          L.filter (fun e => e.card = 2 ∧ v ∈ e) := fun e he =>
        Finset.mem_filter.mpr ⟨hML (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1,
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2⟩
      have hle := (Finset.card_le_card hsub).trans hle9
      omega
    exact h1 L hsize hlin hcov hMpack h12 hL3_4 hle5 hwt hw12 hnot2
  · have hw11 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 := by omega
    exact h2 L hsize hlin hcov hMpack h12 hL3_4 hle5 hwt hw11 hnot1

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1
