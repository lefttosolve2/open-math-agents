import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1

-- Reduction Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H3.R1 of step Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H3

/-!
# Exact 4-set double-counting, unconditional `δ ≥ 7/18` closure, and `K₄⁻` extraction for Turán's tetrahedron conjecture

The target step `OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1.H3` asks that for every
`ε > 0` and `δ > 0`, every sufficiently large `K₄^(3)`-free 3-uniform hypergraph `H` on `Fin n`
having at least `δ * C(n, 4)` four-sets inducing exactly `1` triple satisfies
`|H| ≤ (5/9 + ε) * C(n, 3)`.

Inside this reduction we prove unconditionally:
1. **Exact 4-set / triple incidence identity** (`sum_induce_card_eq`):
   `∑ S ∈ univ.powersetCard 4, (H.hypergraphInduce S).card = (n - 3) * H.card`.
2. **`K₄^(3)`-free 4-set ceiling** (`induce_card_le_three`): every 4-set `S` satisfies
   `(H.hypergraphInduce S).card ≤ 3`.
3. **One-edge 4-set deficiency inequality** (`card_deficiency_bound`):
   `(n - 3) * H.card + 2 * c₁ ≤ 3 * n.choose 4`, where `c₁` is the number of 4-sets inducing
   precisely `1` triple.
4. **Unconditional closure of `δ ≥ 7/18`** (and every `H` with `c₁ ≥ (7/18) * C(n, 4)`):
   for every `n ≥ 4`, `(7/18) * C(n, 4) ≤ c₁` implies `|H| ≤ (5/9) * C(n, 3)`.
5. **Unconditional `K₄⁻` density extraction** (`three_edge_foursets_lower`): any counterexample
   with `|H| > (5/9 + ε) * C(n, 3)` must have `c₃ > (2/9) * C(n, 4)` four-sets inducing `3` triples.

This reduces the target cleanly to the remaining regime `0 < δ < 7/18` with both `δ * C(n, 4) ≤ c₁ < (7/18) * C(n, 4)` and `(2/9) * C(n, 4) ≤ c₃`, split by maximum pair-codegree:
- `H1`: High-codegree regime (`∃ x ≠ y, codeg(x, y) > 2n/3`).
- `H2`: Bounded-codegree regime (`∀ x ≠ y, codeg(x, y) ≤ 2n/3`).
-/

namespace OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H3_R1

open Filter Finset

/-- High-codegree (`> 2n/3`) positive-`c₁`, dense-`K₄⁻` Turán tetrahedron upper bound on `0 < δ < 7/18`. -/
def H1 : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → δ < 7 / 18 → ∀ᶠ n : ℕ in atTop,
    ∀ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 →
    ¬ H.ContainsCompleteHypergraph 3 4 →
    δ * (n.choose 4 : ℝ) ≤ ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
      (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) →
    ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
      (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) < (7 / 18 : ℝ) * (n.choose 4 : ℝ) →
    (2 / 9 : ℝ) * (n.choose 4 : ℝ) ≤ ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
      (fun S => (H.hypergraphInduce S).card = 3)).card : ℝ) →
    (∃ x y : Fin n, x ≠ y ∧ (2 * (n : ℝ)) / 3 < ((H.filter (fun e => x ∈ e ∧ y ∈ e)).card : ℝ)) →
    (H.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ)

/-- Bounded-codegree (`≤ 2n/3`) positive-`c₁`, dense-`K₄⁻` Turán tetrahedron upper bound on `0 < δ < 7/18`. -/
def H2 : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → δ < 7 / 18 → ∀ᶠ n : ℕ in atTop,
    ∀ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 →
    ¬ H.ContainsCompleteHypergraph 3 4 →
    δ * (n.choose 4 : ℝ) ≤ ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
      (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) →
    ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
      (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) < (7 / 18 : ℝ) * (n.choose 4 : ℝ) →
    (2 / 9 : ℝ) * (n.choose 4 : ℝ) ≤ ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
      (fun S => (H.hypergraphInduce S).card = 3)).card : ℝ) →
    (∀ x y : Fin n, x ≠ y → ((H.filter (fun e => x ∈ e ∧ y ∈ e)).card : ℝ) ≤ (2 * (n : ℝ)) / 3) →
    (H.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ)

section Proof

private lemma four_mul_choose_four (n : ℕ) : 4 * n.choose 4 = (n - 3) * n.choose 3 := by
  have h := Nat.choose_succ_right_eq n 3
  linarith

private lemma count_foursets_containing_triple {n : ℕ} {e : Finset (Fin n)} (he : e.card = 3) :
    (((Finset.univ : Finset (Fin n)).powersetCard 4).filter (fun S => e ⊆ S)).card = n - 3 := by
  have hbij :
      ((Finset.univ : Finset (Fin n)).powersetCard 4).filter (fun S => e ⊆ S) =
        (Finset.univ \ e).image (fun x => insert x e) := by
    ext S
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
    constructor
    · rintro ⟨hS4, heS⟩
      have hcard_sdiff : (S \ e).card = 1 := by
        rw [card_sdiff, inter_eq_left.mpr heS, hS4, he]
      obtain ⟨x, hx⟩ := card_eq_one.mp hcard_sdiff
      have hx_mem : x ∈ S \ e := by rw [hx]; exact mem_singleton_self x
      refine ⟨x, mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx_mem).2⟩, ?_⟩
      ext y
      simp only [mem_insert]
      constructor
      · rintro (rfl | hye)
        · exact (mem_sdiff.mp hx_mem).1
        · exact heS hye
      · intro hyS
        by_cases hye : y ∈ e
        · exact Or.inr hye
        · have hy_sd : y ∈ S \ e := mem_sdiff.mpr ⟨hyS, hye⟩
          rw [hx, mem_singleton] at hy_sd
          exact Or.inl hy_sd
    · rintro ⟨x, hxe, rfl⟩
      have hx' : x ∉ e := (mem_sdiff.mp hxe).2
      exact ⟨by rw [card_insert_of_notMem hx', he], subset_insert x e⟩
  rw [hbij, card_image_of_injOn]
  · rw [card_sdiff, inter_eq_left.mpr (subset_univ e), card_univ, Fintype.card_fin, he]
  · intro x hx y hy hxy
    dsimp only at hxy
    have hx' : x ∉ e := (mem_sdiff.mp hx).2
    have hx_in : x ∈ insert y e := by rw [← hxy]; exact mem_insert_self x e
    rcases mem_insert.mp hx_in with rfl | hxe
    · rfl
    · exact absurd hxe hx'

private lemma sum_induce_card_eq {n : ℕ} {H : Finset (Finset (Fin n))}
    (hH : H ⊆ Finset.univ.powersetCard 3) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 4, (H.hypergraphInduce S).card) =
      (n - 3) * H.card := by
  classical
  have hrew :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 4, (H.hypergraphInduce S).card) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
        ∑ e ∈ H, if e ⊆ S then (1 : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold Finset.hypergraphInduce
    rw [Finset.card_filter]
  rw [hrew, Finset.sum_comm]
  have hinner : ∀ e ∈ H,
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 4, if e ⊆ S then (1 : ℕ) else 0) =
        n - 3 := by
    intro e he
    rw [← Finset.card_filter]
    exact count_foursets_containing_triple (mem_powersetCard.mp (hH he)).2
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma induce_card_le_three {n : ℕ} {H : Finset (Finset (Fin n))}
    (hH : H ⊆ Finset.univ.powersetCard 3)
    (hfree : ¬ H.ContainsCompleteHypergraph 3 4)
    {S : Finset (Fin n)} (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard 4) :
    (H.hypergraphInduce S).card ≤ 3 := by
  have hS4 : S.card = 4 := (mem_powersetCard.mp hS).2
  have hsub : H.hypergraphInduce S ⊆ S.powersetCard 3 := by
    intro e he
    have heH : e ∈ H := (mem_filter.mp he).1
    have heS : e ⊆ S := (mem_filter.mp he).2
    exact mem_powersetCard.mpr ⟨heS, (mem_powersetCard.mp (hH heH)).2⟩
  have hcard4 : (S.powersetCard 3).card = 4 := by
    rw [card_powersetCard, hS4]
    decide
  by_contra hgt
  have hge4 : 4 ≤ (H.hypergraphInduce S).card := by omega
  have heq : H.hypergraphInduce S = S.powersetCard 3 :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  apply hfree
  refine ⟨S, hS4, ?_⟩
  rw [← heq]
  exact Finset.filter_subset _ _

private lemma card_deficiency_bound {n : ℕ} {H : Finset (Finset (Fin n))}
    (hH : H ⊆ Finset.univ.powersetCard 3)
    (hfree : ¬ H.ContainsCompleteHypergraph 3 4) :
    (n - 3) * H.card +
      2 * (((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card ≤ 3 * n.choose 4 := by
  classical
  have hpt : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
      (H.hypergraphInduce S).card + (if (H.hypergraphInduce S).card = 1 then 2 else 0) ≤ 3 := by
    intro S hS
    have hle := induce_card_le_three hH hfree hS
    split_ifs with h1 <;> omega
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, sum_induce_card_eq hH, Finset.sum_const, card_powersetCard,
    card_univ, Fintype.card_fin, smul_eq_mul, mul_comm (n.choose 4) 3] at hsum
  have hc1 :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
        if (H.hypergraphInduce S).card = 1 then (2 : ℕ) else 0) =
      2 * (((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hc1] at hsum
  exact hsum

private lemma card_le_five_ninths_of_large_c1 {n : ℕ} (hn : 4 ≤ n)
    {H : Finset (Finset (Fin n))} (hH : H ⊆ Finset.univ.powersetCard 3)
    (hfree : ¬ H.ContainsCompleteHypergraph 3 4)
    (hc1 : (7 / 18 : ℝ) * (n.choose 4 : ℝ) ≤
      ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ)) :
    (H.card : ℝ) ≤ (5 / 9 : ℝ) * (n.choose 3 : ℝ) := by
  have hdef : ((n - 3 : ℕ) : ℝ) * (H.card : ℝ) +
      2 * ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) ≤ 3 * (n.choose 4 : ℝ) := by
    exact_mod_cast card_deficiency_bound hH hfree
  have hch : 4 * (n.choose 4 : ℝ) = ((n - 3 : ℕ) : ℝ) * (n.choose 3 : ℝ) := by
    exact_mod_cast four_mul_choose_four n
  have hn3 : (0 : ℝ) < ((n - 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 3 by omega)
  have hmul : ((n - 3 : ℕ) : ℝ) * (H.card : ℝ) ≤
      ((n - 3 : ℕ) : ℝ) * ((5 / 9 : ℝ) * (n.choose 3 : ℝ)) := by
    linarith
  exact le_of_mul_le_mul_left hmul hn3

private lemma three_edge_foursets_lower {n : ℕ} (hn : 4 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {H : Finset (Finset (Fin n))} (hH : H ⊆ Finset.univ.powersetCard 3)
    (hfree : ¬ H.ContainsCompleteHypergraph 3 4)
    (hgt : (5 / 9 + ε) * (n.choose 3 : ℝ) < (H.card : ℝ)) :
    (2 / 9 : ℝ) * (n.choose 4 : ℝ) ≤
      ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 3)).card : ℝ) := by
  classical
  have hpt : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
      (H.hypergraphInduce S).card ≤ 2 + (if (H.hypergraphInduce S).card = 3 then 1 else 0) := by
    intro S hS
    have hle := induce_card_le_three hH hfree hS
    split_ifs with h3 <;> omega
  have hsum := Finset.sum_le_sum hpt
  rw [sum_induce_card_eq hH, Finset.sum_add_distrib, Finset.sum_const, card_powersetCard,
    card_univ, Fintype.card_fin, smul_eq_mul, mul_comm (n.choose 4) 2, ← Finset.card_filter] at hsum
  have hsumR : ((n - 3 : ℕ) : ℝ) * (H.card : ℝ) ≤
      2 * (n.choose 4 : ℝ) + ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 3)).card : ℝ) := by
    exact_mod_cast hsum
  have hch : 4 * (n.choose 4 : ℝ) = ((n - 3 : ℕ) : ℝ) * (n.choose 3 : ℝ) := by
    exact_mod_cast four_mul_choose_four n
  have hn3 : (0 : ℝ) < ((n - 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 3 by omega)
  have hch3_nn : (0 : ℝ) ≤ (n.choose 3 : ℝ) := Nat.cast_nonneg _
  have hmul : ((n - 3 : ℕ) : ℝ) * ((5 / 9 + ε) * (n.choose 3 : ℝ)) <
      ((n - 3 : ℕ) : ℝ) * (H.card : ℝ) := mul_lt_mul_of_pos_left hgt hn3
  have hε_nn : 0 ≤ ((n - 3 : ℕ) : ℝ) * (ε * (n.choose 3 : ℝ)) := by positivity
  linarith

end Proof

theorem main : H1 → H2 → OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1.H3 := by
  intro h1 h2 ε δ hε hδ
  by_cases hδ_big : (7 / 18 : ℝ) ≤ δ
  · filter_upwards [eventually_ge_atTop 4] with n hn H hH hfree hc1
    have hc1_big : (7 / 18 : ℝ) * (n.choose 4 : ℝ) ≤
        ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
          (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) := by
      calc (7 / 18 : ℝ) * (n.choose 4 : ℝ)
          ≤ δ * (n.choose 4 : ℝ) := mul_le_mul_of_nonneg_right hδ_big (Nat.cast_nonneg _)
        _ ≤ _ := hc1
    have hle := card_le_five_ninths_of_large_c1 hn hH hfree hc1_big
    have hch3_nn : (0 : ℝ) ≤ (n.choose 3 : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hδ_lt : δ < (7 / 18 : ℝ) := lt_of_not_ge hδ_big
    filter_upwards [h1 ε δ hε hδ hδ_lt, h2 ε δ hε hδ hδ_lt, eventually_ge_atTop 4]
      with n h1n h2n hn H hH hfree hc1
    by_cases hc1_big : (7 / 18 : ℝ) * (n.choose 4 : ℝ) ≤
        ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
          (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ)
    · have hle := card_le_five_ninths_of_large_c1 hn hH hfree hc1_big
      have hch3_nn : (0 : ℝ) ≤ (n.choose 3 : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hc1_lt : ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
          (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) < (7 / 18 : ℝ) * (n.choose 4 : ℝ) :=
        lt_of_not_ge hc1_big
      by_contra hgt
      push Not at hgt
      have hc3 := three_edge_foursets_lower hn hε hH hfree hgt
      by_cases hcodeg : ∃ x y : Fin n, x ≠ y ∧
          (2 * (n : ℝ)) / 3 < ((H.filter (fun e => x ∈ e ∧ y ∈ e)).card : ℝ)
      · exact (not_le_of_gt hgt) (h1n H hH hfree hc1 hc1_lt hc3 hcodeg)
      · push Not at hcodeg
        exact (not_le_of_gt hgt) (h2n H hH hfree hc1 hc1_lt hc3 hcodeg)

end OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H3_R1
