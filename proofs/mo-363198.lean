import OMAStatements.S_mo_363198
import Mathlib

namespace Mo363198Proof

open Finset
open OMA.S_mo_363198.QuadColoring

/-! ### Section 1: Basic counting and monotonicity lemmas -/

private lemma fintype_card_block (n : ℕ) : Fintype.card (Block n) = n.choose 4 := by
  let e : Block n ≃ (univ : Finset (Fin n)).powersetCard 4 :=
    Equiv.subtypeEquivRight (fun A => by simp [mem_powersetCard])
  rw [Fintype.card_congr e, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]

private lemma fintype_card_pair (n : ℕ) : Fintype.card (Pair n) = n.choose 2 := by
  let e : Pair n ≃ (univ : Finset (Fin n)).powersetCard 2 :=
    Equiv.subtypeEquivRight (fun T => by simp [mem_powersetCard])
  rw [Fintype.card_congr e, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]

private lemma block_pair_subset_card {n : ℕ} (A : Block n) :
    (univ.filter (fun T : Pair n => T.val ⊆ A.val)).card = 6 := by
  have hbij :
      (univ.filter (fun T : Pair n => T.val ⊆ A.val)).card = (A.val.powersetCard 2).card := by
    refine card_bij (fun T _ => T.val) ?_ ?_ ?_
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT
      exact mem_powersetCard.mpr ⟨hT, T.property⟩
    · intro T₁ _ T₂ _ h
      exact Subtype.ext h
    · intro S hS
      rw [mem_powersetCard] at hS
      exact ⟨⟨S, hS.2⟩, by simp [hS.1], rfl⟩
  rw [hbij, card_powersetCard, A.property]
  decide

private lemma large_imp_good {n m : ℕ} {c : Block n → Fin m} (h : Large c) : Good c := by
  intro A B hc hcard
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hcard
  obtain ⟨X, _, huniq⟩ := h (c A) ⟨T, hTcard⟩
  have hAX : A = X := huniq A ⟨rfl, subset_trans hTsub inter_subset_left⟩
  have hBX : B = X := huniq B ⟨hc.symm, subset_trans hTsub inter_subset_right⟩
  exact hAX.trans hBX.symm

private lemma feasible_mono_n {n₁ n₂ m : ℕ} (hn : n₁ ≤ n₂) (h : Feasible n₂ m) :
    Feasible n₁ m := by
  obtain ⟨c, hc⟩ := h
  let emb : Fin n₁ ↪ Fin n₂ := Fin.castLEEmb hn
  let lift : Block n₁ → Block n₂ := fun A => ⟨A.val.map emb, by rw [card_map, A.property]⟩
  refine ⟨fun A => c (lift A), ?_⟩
  intro A B hAB hcard
  have hcard' : 2 ≤ ((lift A).val ∩ (lift B).val).card := by
    have hsub : (A.val ∩ B.val).map emb ⊆ (lift A).val ∩ (lift B).val := by
      intro x hx
      rw [mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [mem_inter] at hy ⊢
      exact ⟨mem_map_of_mem emb hy.1, mem_map_of_mem emb hy.2⟩
    calc
      2 ≤ (A.val ∩ B.val).card := hcard
      _ = ((A.val ∩ B.val).map emb).card := (card_map emb).symm
      _ ≤ ((lift A).val ∩ (lift B).val).card := card_le_card hsub
  have hl : lift A = lift B := hc (lift A) (lift B) hAB hcard'
  apply Subtype.ext
  exact Finset.map_injective emb (congrArg Subtype.val hl)

private lemma feasible_mono_m {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (h : Feasible n m₁) :
    Feasible n m₂ := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun A => Fin.castLE hm (c A), ?_⟩
  intro A B hAB hcard
  have hval : (c A).val = (c B).val := congrArg (fun z : Fin m₂ => z.val) hAB
  exact hc A B (Fin.ext hval) hcard

private lemma largeAt_imp_feasible {n : ℕ} (h : LargeAt n) :
    Feasible n ((n - 2).choose 2) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, large_imp_good hc⟩

/-! ### Section 2: Color class degree bounds, Conjuncts 2 and 3, lower bounds at 10 and 11 -/

private def colorClass {n m : ℕ} (c : Block n → Fin m) (j : Fin m) : Finset (Block n) :=
  univ.filter (fun A => c A = j)

private def GoodClass {n : ℕ} (C : Finset (Block n)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, 2 ≤ (A.val ∩ B.val).card → A = B

private lemma goodClass_colorClass {n m : ℕ} {c : Block n → Fin m} (hc : Good c) (j : Fin m) :
    GoodClass (colorClass c j) := by
  intro A hA B hB hcard
  simp only [colorClass, mem_filter, mem_univ, true_and] at hA hB
  exact hc A B (hA.trans hB.symm) hcard

private def starAt {n : ℕ} (C : Finset (Block n)) (x : Fin n) : Finset (Block n) :=
  C.filter (fun A => x ∈ A.val)

private lemma starAt_pairwiseDisjoint {n : ℕ} {C : Finset (Block n)} (hC : GoodClass C) (x : Fin n) :
    ((starAt C x : Set (Block n)).PairwiseDisjoint (fun A => A.val.erase x)) := by
  intro A hA B hB hne
  change Disjoint (A.val.erase x) (B.val.erase x)
  rw [Finset.disjoint_left]
  intro y hyA hyB
  simp only [mem_coe, starAt, mem_filter] at hA hB
  simp only [mem_erase] at hyA hyB
  have hsub : ({x, y} : Finset (Fin n)) ⊆ A.val ∩ B.val := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rw [mem_inter]
    rcases hz with rfl | rfl
    · exact ⟨hA.2, hB.2⟩
    · exact ⟨hyA.2, hyB.2⟩
  have h2 : 2 ≤ (A.val ∩ B.val).card := by
    calc
      2 = ({x, y} : Finset (Fin n)).card := (card_pair hyA.1.symm).symm
      _ ≤ (A.val ∩ B.val).card := card_le_card hsub
  exact hne (hC A hA.1 B hB.1 h2)

private lemma starAt_biUnion_card {n : ℕ} {C : Finset (Block n)} (hC : GoodClass C) (x : Fin n) :
    ((starAt C x).biUnion (fun A => A.val.erase x)).card = 3 * (starAt C x).card := by
  rw [card_biUnion (starAt_pairwiseDisjoint hC x)]
  have h3 : ∀ A ∈ starAt C x, (A.val.erase x).card = 3 := by
    intro A hA
    simp only [starAt, mem_filter] at hA
    rw [card_erase_of_mem hA.2, A.property]
  rw [sum_congr rfl h3, sum_const, smul_eq_mul, mul_comm]

private lemma starAt_biUnion_subset {n : ℕ} (C : Finset (Block n)) (x : Fin n) :
    (starAt C x).biUnion (fun A => A.val.erase x) ⊆ univ.erase x := by
  intro y hy
  rw [mem_biUnion] at hy
  obtain ⟨A, _, hyA⟩ := hy
  rw [mem_erase] at hyA ⊢
  exact ⟨hyA.1, mem_univ y⟩

private lemma starAt_card_mul_three {n : ℕ} {C : Finset (Block n)} (hC : GoodClass C) (x : Fin n) :
    3 * (starAt C x).card ≤ n - 1 := by
  calc
    3 * (starAt C x).card
        = ((starAt C x).biUnion (fun A => A.val.erase x)).card :=
          (starAt_biUnion_card hC x).symm
    _ ≤ (univ.erase x).card := card_le_card (starAt_biUnion_subset C x)
    _ = n - 1 := by rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]

private lemma starAt_card_le {n : ℕ} {C : Finset (Block n)} (hC : GoodClass C) (x : Fin n) :
    (starAt C x).card ≤ (n - 1) / 3 := by
  have h := starAt_card_mul_three hC x
  omega

private lemma double_count_vertex {n : ℕ} (C : Finset (Block n)) :
    4 * C.card = ∑ x : Fin n, (starAt C x).card := by
  have h1 : ∑ x : Fin n, (starAt C x).card = ∑ A ∈ C, (univ.filter (fun x : Fin n => x ∈ A.val)).card := by
    simp only [starAt, card_filter]
    exact sum_comm
  rw [h1]
  have h2 : ∀ A ∈ C, (univ.filter (fun x : Fin n => x ∈ A.val)).card = 4 := by
    intro A _
    have hfilt : univ.filter (fun x : Fin n => x ∈ A.val) = A.val := by
      ext x; simp
    rw [hfilt, A.property]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

private lemma goodClass_card_le {n : ℕ} {C : Finset (Block n)} (hC : GoodClass C) :
    C.card ≤ n * ((n - 1) / 3) / 4 := by
  have h4 : 4 * C.card ≤ n * ((n - 1) / 3) := by
    rw [double_count_vertex C]
    calc
      ∑ x : Fin n, (starAt C x).card ≤ ∑ _x : Fin n, ((n - 1) / 3) :=
        sum_le_sum (fun x _ => starAt_card_le hC x)
      _ = n * ((n - 1) / 3) := by simp
  omega

private lemma sum_colorClass_card {n m : ℕ} (c : Block n → Fin m) :
    n.choose 4 = ∑ j : Fin m, (colorClass c j).card := by
  have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := (univ : Finset (Block n)))
    (t := (univ : Finset (Fin m))) (fun A _ => mem_univ (c A))
  rw [card_univ, fintype_card_block] at h
  exact h

private lemma conjunct2 {n m : ℕ} (c : Block n → Fin m) (hc : Good c) :
    n.choose 4 ≤ m * (n * ((n - 1) / 3) / 4) := by
  rw [sum_colorClass_card c]
  calc
    ∑ j : Fin m, (colorClass c j).card
        ≤ ∑ _j : Fin m, (n * ((n - 1) / 3) / 4) :=
          sum_le_sum (fun j _ => goodClass_card_le (goodClass_colorClass hc j))
    _ = m * (n * ((n - 1) / 3) / 4) := by simp

private lemma twentyfour_mul_choose_four {n : ℕ} :
    24 * n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 4
  have hfac : Nat.factorial 4 = 24 := by decide
  rw [hfac] at h
  rw [← h]
  simp [Nat.descFactorial_succ, mul_assoc, mul_comm]

private lemma conjunct3 {n m : ℕ} (hn : 4 ≤ n) (c : Block n → Fin m) (hc : Good c) :
    (n % 3 = 0 → (n - 1) * (n - 2) ≤ 2 * m) ∧ (n % 3 = 2 → (n - 1) * (n - 3) ≤ 2 * m) := by
  have h2 := conjunct2 c hc
  have h24 : 24 * n.choose 4 ≤ 6 * m * (n * ((n - 1) / 3)) := by
    have hdiv : 4 * (n * ((n - 1) / 3) / 4) ≤ n * ((n - 1) / 3) := Nat.mul_div_le _ 4
    calc
      24 * n.choose 4 ≤ 24 * (m * (n * ((n - 1) / 3) / 4)) := Nat.mul_le_mul_left 24 h2
      _ = 6 * m * (4 * (n * ((n - 1) / 3) / 4)) := by ring
      _ ≤ 6 * m * (n * ((n - 1) / 3)) := Nat.mul_le_mul_left _ hdiv
  rw [twentyfour_mul_choose_four] at h24
  constructor
  · intro hmod
    set k := n / 3 with hk_def
    have hnk : n = 3 * k := by omega
    have hk2 : 2 ≤ k := by omega
    have hk1 : 1 ≤ k - 1 := by omega
    have hdiv3 : (n - 1) / 3 = k - 1 := by omega
    have hn3 : n - 3 = 3 * (k - 1) := by omega
    have hpos : 0 < 9 * k * (k - 1) := by nlinarith
    have hmul : 9 * k * (k - 1) * ((n - 1) * (n - 2)) ≤ 9 * k * (k - 1) * (2 * m) := by
      have hlhs : n * (n - 1) * (n - 2) * (n - 3) = 9 * k * (k - 1) * ((n - 1) * (n - 2)) := by
        rw [hn3]
        nth_rw 1 [hnk]
        ring
      have hrhs : 6 * m * (n * ((n - 1) / 3)) = 9 * k * (k - 1) * (2 * m) := by
        rw [hdiv3, hnk]; ring
      linarith
    exact Nat.le_of_mul_le_mul_left hmul hpos
  · intro hmod
    set k := n / 3 with hk_def
    have hnk : n = 3 * k + 2 := by omega
    have hk1 : 1 ≤ k := by omega
    have hdiv3 : (n - 1) / 3 = k := by omega
    have hn2 : n - 2 = 3 * k := by omega
    have hpos : 0 < 3 * n * k := by nlinarith
    have hmul : 3 * n * k * ((n - 1) * (n - 3)) ≤ 3 * n * k * (2 * m) := by
      have hlhs : n * (n - 1) * (n - 2) * (n - 3) = 3 * n * k * ((n - 1) * (n - 3)) := by
        rw [hn2]; ring
      have hrhs : 6 * m * (n * ((n - 1) / 3)) = 3 * n * k * (2 * m) := by
        rw [hdiv3]; ring
      linarith
    exact Nat.le_of_mul_le_mul_left hmul hpos

private lemma inter_biUnion_starAt_le {n : ℕ} {C : Finset (Block n)} (hC : GoodClass C)
    (x : Fin n) {B : Block n} (hBC : B ∈ C) (hxB : x ∉ B.val) :
    (B.val ∩ (starAt C x).biUnion (fun A => A.val.erase x)).card ≤ (starAt C x).card := by
  have hsub : B.val ∩ (starAt C x).biUnion (fun A => A.val.erase x) ⊆
      (starAt C x).biUnion (fun A => B.val ∩ (A.val.erase x)) := by
    intro z hz
    rw [mem_inter, mem_biUnion] at hz
    obtain ⟨hzB, A, hAS, hzA⟩ := hz
    exact mem_biUnion.mpr ⟨A, hAS, mem_inter.mpr ⟨hzB, hzA⟩⟩
  calc
    (B.val ∩ (starAt C x).biUnion (fun A => A.val.erase x)).card
        ≤ ((starAt C x).biUnion (fun A => B.val ∩ (A.val.erase x))).card := card_le_card hsub
    _ ≤ ∑ A ∈ starAt C x, (B.val ∩ (A.val.erase x)).card := card_biUnion_le
    _ ≤ ∑ _A ∈ starAt C x, 1 := by
        refine sum_le_sum (fun A hA => ?_)
        simp only [starAt, mem_filter] at hA
        have hne : B ≠ A := fun heq => hxB (heq ▸ hA.2)
        have hle1 : (B.val ∩ A.val).card ≤ 1 := by
          by_contra hgt
          push Not at hgt
          exact hne (hC B hBC A hA.1 hgt)
        have hsub' : B.val ∩ A.val.erase x ⊆ B.val ∩ A.val :=
          inter_subset_inter_left (erase_subset x A.val)
        exact (card_le_card hsub').trans hle1
    _ = (starAt C x).card := by simp

private lemma goodClass_card_le_five_of_ten {C : Finset (Block 10)} (hC : GoodClass C) :
    C.card ≤ 5 := by
  by_cases hdeg : ∀ x : Fin 10, (starAt C x).card ≤ 2
  · have h4 : 4 * C.card ≤ 20 := by
      rw [double_count_vertex C]
      calc
        ∑ x : Fin 10, (starAt C x).card ≤ ∑ _x : Fin 10, 2 := sum_le_sum (fun x _ => hdeg x)
        _ = 20 := by simp
    omega
  · push Not at hdeg
    obtain ⟨x, hx⟩ := hdeg
    have hx3 : (starAt C x).card = 3 := by
      have hle := starAt_card_mul_three hC x
      omega
    set U := (starAt C x).biUnion (fun A => A.val.erase x) with hU_def
    have hUsub : U ⊆ univ.erase x := starAt_biUnion_subset C x
    have hUcard : U.card = 9 := by
      rw [hU_def, starAt_biUnion_card hC x, hx3]
    have hUeq : U = univ.erase x := by
      apply eq_of_subset_of_card_le hUsub
      rw [hUcard, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
    have hCsub : C ⊆ starAt C x := by
      intro B hBC
      by_contra hnot
      have hxB : x ∉ B.val := by
        intro hxB
        exact hnot (mem_filter.mpr ⟨hBC, hxB⟩)
      have hBU : B.val ⊆ U := by
        rw [hUeq]
        intro z hz
        exact mem_erase.mpr ⟨fun hzx => hxB (hzx ▸ hz), mem_univ z⟩
      have hle := inter_biUnion_starAt_le hC x hBC hxB
      rw [← hU_def, inter_eq_left.mpr hBU, B.property, hx3] at hle
      omega
    have hle : C.card ≤ (starAt C x).card := card_le_card hCsub
    omega

private lemma lower_10 : ∀ r : ℕ, Feasible 10 r → 42 ≤ r := by
  rintro r ⟨c, hc⟩
  have hsum : Nat.choose 10 4 ≤ r * 5 := by
    rw [sum_colorClass_card c]
    calc
      ∑ j : Fin r, (colorClass c j).card
          ≤ ∑ _j : Fin r, 5 :=
            sum_le_sum (fun j _ => goodClass_card_le_five_of_ten (goodClass_colorClass hc j))
      _ = r * 5 := by simp
  have h210 : Nat.choose 10 4 = 210 := by decide
  omega

private lemma goodClass_card_le_six_of_eleven {C : Finset (Block 11)} (hC : GoodClass C) :
    C.card ≤ 6 := by
  by_cases hdeg : ∀ x : Fin 11, (starAt C x).card ≤ 2
  · have h4 : 4 * C.card ≤ 22 := by
      rw [double_count_vertex C]
      calc
        ∑ x : Fin 11, (starAt C x).card ≤ ∑ _x : Fin 11, 2 := sum_le_sum (fun x _ => hdeg x)
        _ = 22 := by simp
    omega
  · push Not at hdeg
    obtain ⟨x, hx⟩ := hdeg
    have hx3 : (starAt C x).card = 3 := by
      have hle := starAt_card_mul_three hC x
      omega
    set U := (starAt C x).biUnion (fun A => A.val.erase x) with hU_def
    have hUsub : U ⊆ univ.erase x := starAt_biUnion_subset C x
    have hUcard : U.card = 9 := by
      rw [hU_def, starAt_biUnion_card hC x, hx3]
    have hsdiff_card : ((univ.erase x) \ U).card = 1 := by
      rw [card_sdiff, inter_eq_left.mpr hUsub, hUcard, card_erase_of_mem (mem_univ x),
        card_univ, Fintype.card_fin]
    obtain ⟨y, hy_eq⟩ := card_eq_one.mp hsdiff_card
    have hCsub : C ⊆ starAt C x ∪ starAt C y := by
      intro B hBC
      rw [mem_union]
      by_cases hxB : x ∈ B.val
      · exact Or.inl (mem_filter.mpr ⟨hBC, hxB⟩)
      · right
        refine mem_filter.mpr ⟨hBC, ?_⟩
        by_contra hyB
        have hBU : B.val ⊆ U := by
          intro z hz
          have hz_er : z ∈ univ.erase x := mem_erase.mpr ⟨fun hzx => hxB (hzx ▸ hz), mem_univ z⟩
          by_contra hzU
          have hzs : z ∈ (univ.erase x) \ U := mem_sdiff.mpr ⟨hz_er, hzU⟩
          rw [hy_eq, mem_singleton] at hzs
          exact hyB (hzs ▸ hz)
        have hle := inter_biUnion_starAt_le hC x hBC hxB
        rw [← hU_def, inter_eq_left.mpr hBU, B.property, hx3] at hle
        omega
    have hy_le : (starAt C y).card ≤ 3 := by
      have h := starAt_card_mul_three hC y
      omega
    calc
      C.card ≤ (starAt C x ∪ starAt C y).card := card_le_card hCsub
      _ ≤ (starAt C x).card + (starAt C y).card := card_union_le _ _
      _ ≤ 6 := by omega

private lemma lower_11 : ∀ r : ℕ, Feasible 11 r → 55 ≤ r := by
  rintro r ⟨c, hc⟩
  have hsum : Nat.choose 11 4 ≤ r * 6 := by
    rw [sum_colorClass_card c]
    calc
      ∑ j : Fin r, (colorClass c j).card
          ≤ ∑ _j : Fin r, 6 :=
            sum_le_sum (fun j _ => goodClass_card_le_six_of_eleven (goodClass_colorClass hc j))
      _ = r * 6 := by simp
  have h330 : Nat.choose 11 4 = 330 := by decide
  omega

/-! ### Section 3: Pair-incidence bijection, general lower bound, Conjuncts 4, 5, 6 -/

private abbrev Inc (n : ℕ) := {p : Block n × Pair n // p.2.val ⊆ p.1.val}

private lemma card_inc (n : ℕ) : Fintype.card (Inc n) = 6 * n.choose 4 := by
  let e : Inc n ≃ Σ A : Block n, {T : Pair n // T.val ⊆ A.val} :=
    { toFun := fun x => ⟨x.val.1, ⟨x.val.2, x.property⟩⟩
      invFun := fun y => ⟨(y.1, y.2.val), y.2.property⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hfib : ∀ A : Block n, Fintype.card {T : Pair n // T.val ⊆ A.val} = 6 := by
    intro A
    rw [Fintype.card_subtype]
    exact block_pair_subset_card A
  simp only [hfib, sum_const, card_univ, smul_eq_mul, fintype_card_block, mul_comm]

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose k 2
  have hfac : Nat.factorial 2 = 2 := by decide
  rw [hfac] at h
  rw [← h]
  simp [Nat.descFactorial_succ, mul_comm]

private lemma six_mul_choose_four (n : ℕ) :
    6 * n.choose 4 = (n - 2).choose 2 * n.choose 2 := by
  by_cases hn : n < 4
  · interval_cases n <;> decide
  · have hn4 : 4 ≤ n := by omega
    have h4 : 4 * (6 * n.choose 4) = 4 * ((n - 2).choose 2 * n.choose 2) := by
      calc
        4 * (6 * n.choose 4) = 24 * n.choose 4 := by ring
        _ = n * (n - 1) * (n - 2) * (n - 3) := twentyfour_mul_choose_four
        _ = ((n - 2) * (n - 2 - 1)) * (n * (n - 1)) := by
            have hsub : n - 2 - 1 = n - 3 := by omega
            rw [hsub]; ring
        _ = (2 * (n - 2).choose 2) * (2 * n.choose 2) := by
            rw [two_mul_choose_two, two_mul_choose_two]
        _ = 4 * ((n - 2).choose 2 * n.choose 2) := by ring
    omega

private def incMap {n m : ℕ} (c : Block n → Fin m) (x : Inc n) : Fin m × Pair n :=
  (c x.val.1, x.val.2)

private lemma incMap_injective {n m : ℕ} {c : Block n → Fin m} (hc : Good c) :
    Function.Injective (incMap c) := by
  intro ⟨⟨A₁, T₁⟩, h₁⟩ ⟨⟨A₂, T₂⟩, h₂⟩ heq
  simp only [incMap, Prod.mk.injEq] at heq
  rcases heq with ⟨hc_eq, rfl⟩
  have hsub : T₁.val ⊆ A₁.val ∩ A₂.val := subset_inter h₁ h₂
  have h2 : 2 ≤ (A₁.val ∩ A₂.val).card := by
    rw [← T₁.property]
    exact card_le_card hsub
  have hA : A₁ = A₂ := hc A₁ A₂ hc_eq h2
  subst hA
  rfl

private lemma lower_general {n m : ℕ} (hn : 4 ≤ n) (h : Feasible n m) :
    (n - 2).choose 2 ≤ m := by
  obtain ⟨c, hc⟩ := h
  have hcard : Fintype.card (Inc n) ≤ Fintype.card (Fin m × Pair n) :=
    Fintype.card_le_of_injective (incMap c) (incMap_injective hc)
  rw [card_inc, Fintype.card_prod, Fintype.card_fin, fintype_card_pair, six_mul_choose_four] at hcard
  have hpos : 0 < n.choose 2 := Nat.choose_pos (by omega)
  exact Nat.le_of_mul_le_mul_right hcard hpos

private lemma conjunct4 {n : ℕ} (hn : 4 ≤ n) (c : Block n → Fin ((n - 2).choose 2)) :
    (Good c ↔ Large c) ∧ (Good c → n % 12 = 1 ∨ n % 12 = 4) := by
  have hiff : Good c ↔ Large c := by
    constructor
    · intro hc
      have hcard_eq :
          Fintype.card (Inc n) = Fintype.card (Fin ((n - 2).choose 2) × Pair n) := by
        rw [card_inc, Fintype.card_prod, Fintype.card_fin, fintype_card_pair, six_mul_choose_four]
      have hbij : Function.Bijective (incMap c) :=
        (Fintype.bijective_iff_injective_and_card (incMap c)).mpr
          ⟨incMap_injective hc, hcard_eq⟩
      intro j T
      obtain ⟨⟨⟨A, T'⟩, hsub⟩, heq⟩ := hbij.2 (j, T)
      simp only [incMap, Prod.mk.injEq] at heq
      rcases heq with ⟨hcA, rfl⟩
      refine ⟨A, ⟨hcA, hsub⟩, ?_⟩
      intro B ⟨hcB, hsubB⟩
      have hinj := hbij.1 (show incMap c ⟨(B, T'), hsubB⟩ = incMap c ⟨(A, T'), hsub⟩ by
        simp [incMap, hcA, hcB])
      exact congrArg (fun z => z.val.1) hinj
    · exact large_imp_good
  refine ⟨hiff, ?_⟩
  intro hc
  have hL : Large c := hiff.mp hc
  have hm_pos : 0 < (n - 2).choose 2 := Nat.choose_pos (by omega)
  let j₀ : Fin ((n - 2).choose 2) := ⟨0, hm_pos⟩
  let C₀ : Finset (Block n) := colorClass c j₀
  have hC₀_good : GoodClass C₀ := goodClass_colorClass hc j₀
  let x₀ : Fin n := ⟨0, by omega⟩
  have h3div : 3 * (starAt C₀ x₀).card = n - 1 := by
    have hEq : (starAt C₀ x₀).biUnion (fun A => A.val.erase x₀) = univ.erase x₀ := by
      apply Subset.antisymm (starAt_biUnion_subset C₀ x₀)
      intro y hy
      rw [mem_erase] at hy
      let T : Pair n := ⟨{x₀, y}, card_pair hy.1.symm⟩
      obtain ⟨A, ⟨hcA, hTA⟩, _⟩ := hL j₀ T
      have hxA : x₀ ∈ A.val := hTA (mem_insert_self x₀ {y})
      have hyA : y ∈ A.val := hTA (mem_insert_of_mem (mem_singleton_self y))
      refine mem_biUnion.mpr ⟨A, ?_, mem_erase.mpr ⟨hy.1, hyA⟩⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ A, hcA⟩, hxA⟩
    calc
      3 * (starAt C₀ x₀).card
          = ((starAt C₀ x₀).biUnion (fun A => A.val.erase x₀)).card :=
            (starAt_biUnion_card hC₀_good x₀).symm
      _ = (univ.erase x₀).card := by rw [hEq]
      _ = n - 1 := by rw [card_erase_of_mem (mem_univ x₀), card_univ, Fintype.card_fin]
  have h12div : 12 * C₀.card = n * (n - 1) := by
    let fib : Block n → Finset (Pair n) := fun A => univ.filter (fun T : Pair n => T.val ⊆ A.val)
    have hdisj : (C₀ : Set (Block n)).PairwiseDisjoint fib := by
      intro A hA B hB hne
      change Disjoint (fib A) (fib B)
      rw [Finset.disjoint_left]
      intro T hTA hTB
      simp only [fib, mem_filter, mem_univ, true_and] at hTA hTB
      have h2 : 2 ≤ (A.val ∩ B.val).card := by
        rw [← T.property]
        exact card_le_card (subset_inter hTA hTB)
      exact hne (hC₀_good A hA B hB h2)
    have hunion : C₀.biUnion fib = univ := by
      ext T
      simp only [mem_biUnion, mem_univ, iff_true]
      obtain ⟨A, ⟨hcA, hTA⟩, _⟩ := hL j₀ T
      exact ⟨A, mem_filter.mpr ⟨mem_univ A, hcA⟩, mem_filter.mpr ⟨mem_univ T, hTA⟩⟩
    have h6 : 6 * C₀.card = n.choose 2 := by
      calc
        6 * C₀.card = ∑ _A ∈ C₀, 6 := by simp [mul_comm]
        _ = ∑ A ∈ C₀, (fib A).card := sum_congr rfl (fun A _ => (block_pair_subset_card A).symm)
        _ = (C₀.biUnion fib).card := (card_biUnion hdisj).symm
        _ = (univ : Finset (Pair n)).card := by rw [hunion]
        _ = n.choose 2 := by rw [card_univ, fintype_card_pair]
    calc
      12 * C₀.card = 2 * (6 * C₀.card) := by ring
      _ = 2 * n.choose 2 := by rw [h6]
      _ = n * (n - 1) := two_mul_choose_two n
  have hrlt : n % 12 < 12 := Nat.mod_lt n (by decide)
  have hmod12 : (n * (n - 1)) % 12 = 0 := by rw [← h12div]; omega
  have hmod3 : (n - 1) % 3 = 0 := by rw [← h3div]; omega
  set q := n / 12
  set r := n % 12
  have hn_eq : n = 12 * q + r := by omega
  have hr_cases : r = 1 ∨ r = 4 ∨ r = 7 ∨ r = 10 := by omega
  rcases hr_cases with hr | hr | hr | hr
  · exact Or.inl hr
  · exact Or.inr hr
  · exfalso
    have hcalc : n * (n - 1) = 12 * (12 * q * q + 13 * q + 3) + 6 := by
      have : n - 1 = 12 * q + 6 := by omega
      rw [this, hn_eq, hr]; ring
    omega
  · exfalso
    have hcalc : n * (n - 1) = 12 * (12 * q * q + 19 * q + 7) + 6 := by
      have : n - 1 = 12 * q + 9 := by omega
      rw [this, hn_eq, hr]; ring
    omega

private lemma exists_mod12_above (n : ℕ) :
    ∃ N, n ≤ N ∧ N ≤ n + 8 ∧ (N % 12 = 1 ∨ N % 12 = 4) := by
  have hlt : n % 12 < 12 := Nat.mod_lt n (by decide)
  interval_cases h : n % 12
  · exact ⟨n + 1, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨n, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨n + 2, by omega, by omega, Or.inr (by omega)⟩
  · exact ⟨n + 1, by omega, by omega, Or.inr (by omega)⟩
  · exact ⟨n, by omega, by omega, Or.inr (by omega)⟩
  · exact ⟨n + 8, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨n + 7, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨n + 6, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨n + 5, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨n + 4, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨n + 3, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨n + 2, by omega, by omega, Or.inl (by omega)⟩

private lemma conjunct5 {N₀ : ℕ}
    (hL : ∀ N, N₀ ≤ N → (N % 12 = 1 ∨ N % 12 = 4) → LargeAt N)
    (n : ℕ) (hn4 : 4 ≤ n) (hn0 : N₀ ≤ n) :
    (∃ m, Minimum n m ∧ (n - 2).choose 2 ≤ m ∧ m ≤ (n + 6).choose 2) ∧
    ((n % 12 = 1 ∨ n % 12 = 4) → Minimum n ((n - 2).choose 2)) ∧
    ((n % 12 = 0 ∨ n % 12 = 3) → Minimum n ((n - 1).choose 2)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨N, hleN, hNle, hNmod⟩ := exists_mod12_above n
    have hfeasN : Feasible N ((N - 2).choose 2) := largeAt_imp_feasible (hL N (by omega) hNmod)
    have hfeas_n : Feasible n ((N - 2).choose 2) := feasible_mono_n hleN hfeasN
    have hchoose_le : (N - 2).choose 2 ≤ (n + 6).choose 2 := Nat.choose_le_choose 2 (by omega)
    have hfeas_ub : Feasible n ((n + 6).choose 2) := feasible_mono_m hchoose_le hfeas_n
    have hex : ∃ r, Feasible n r := ⟨(n + 6).choose 2, hfeas_ub⟩
    refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun r hr => Nat.find_min' hex hr⟩, ?_, ?_⟩
    · exact lower_general hn4 (Nat.find_spec hex)
    · exact Nat.find_min' hex hfeas_ub
  · intro hmod
    exact ⟨largeAt_imp_feasible (hL n hn0 hmod), fun r hr => lower_general hn4 hr⟩
  · intro hmod
    have hNmod : (n + 1) % 12 = 1 ∨ (n + 1) % 12 = 4 := by omega
    have hfeas1 : Feasible (n + 1) ((n - 1).choose 2) := by
      have h := largeAt_imp_feasible (hL (n + 1) (by omega) hNmod)
      have hsub : n + 1 - 2 = n - 1 := by omega
      rwa [hsub] at h
    refine ⟨feasible_mono_n (by omega) hfeas1, ?_⟩
    rintro r ⟨c, hc⟩
    have h3 : (n - 1) * (n - 2) ≤ 2 * r := (conjunct3 hn4 c hc).1 (by omega)
    have hch : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
      have h := two_mul_choose_two (n - 1)
      have hsub : n - 1 - 1 = n - 2 := by omega
      rwa [hsub] at h
    omega

private lemma conjunct6 (h16 : LargeAt 16) : Minimum 15 91 ∧ Minimum 16 91 := by
  have hfeas16 : Feasible 16 91 := by
    have h := largeAt_imp_feasible h16
    have h91 : (16 - 2).choose 2 = 91 := by decide
    rwa [h91] at h
  have hfeas15 : Feasible 15 91 := feasible_mono_n (by decide) hfeas16
  refine ⟨⟨hfeas15, ?_⟩, ⟨hfeas16, ?_⟩⟩
  · rintro r ⟨c, hc⟩
    have h := (conjunct3 (by decide) c hc).1 (by decide)
    omega
  · intro r hr
    have h := lower_general (n := 16) (by decide) hr
    have h91 : (16 - 2).choose 2 = 91 := by decide
    omega

/-! ### Section 4: Fast bitmask and 4-tuple reflection utilities -/

private def allFin : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allFin n p && p n

private lemma allFin_true {n : ℕ} {p : ℕ → Bool} (h : allFin n p = true) :
    ∀ i < n, p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [allFin, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.1 i hlt
    · exact h.2

private abbrev Quad := ℕ × ℕ × ℕ × ℕ

private def mask4 (q : Quad) : ℕ :=
  (1 <<< q.1) ||| (1 <<< q.2.1) ||| (1 <<< q.2.2.1) ||| (1 <<< q.2.2.2)

private def map4 (f : ℕ → ℕ) (q : Quad) : Quad :=
  (f q.1, f q.2.1, f q.2.2.1, f q.2.2.2)

private def in4 (x : ℕ) (q : Quad) : Bool :=
  (x == q.1) || (x == q.2.1) || (x == q.2.2.1) || (x == q.2.2.2)

private def inter4 (q₁ q₂ : Quad) : ℕ :=
  (if in4 q₁.1 q₂ then 1 else 0) + (if in4 q₁.2.1 q₂ then 1 else 0) +
  (if in4 q₁.2.2.1 q₂ then 1 else 0) + (if in4 q₁.2.2.2 q₂ then 1 else 0)

private def validStrict (n : ℕ) (q : Quad) : Bool :=
  decide (q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.2.2.2 < n)

private def ofMask (n m : ℕ) : Finset (Fin n) :=
  univ.filter (fun x : Fin n => m.testBit x.val)

private lemma testBit_one_shiftLeft (a k : ℕ) :
    (1 <<< a).testBit k = (k == a) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hka : a ≤ k
  · by_cases heq : k = a
    · subst heq; simp
    · have hne : k - a ≠ 0 := by omega
      have h1 : Nat.testBit 1 (k - a) = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
        exact hne
      have h2 : (k == a) = false := beq_eq_false_iff_ne.mpr heq
      simp [hka, h1, h2]
  · have hne : k ≠ a := by omega
    simp [hka, hne]

private lemma testBit_mask4 (q : Quad) (k : ℕ) :
    (mask4 q).testBit k = in4 k q := by
  simp only [mask4, in4, Nat.testBit_or, testBit_one_shiftLeft]

private lemma mem_ofMask_mask4 {n : ℕ} (q : Quad) (x : Fin n) :
    x ∈ ofMask n (mask4 q) ↔
      x.val = q.1 ∨ x.val = q.2.1 ∨ x.val = q.2.2.1 ∨ x.val = q.2.2.2 := by
  simp only [ofMask, mem_filter, mem_univ, true_and, testBit_mask4, in4,
    Bool.or_eq_true, beq_iff_eq]
  tauto

private lemma ofMask_mask4_eq_finset {n : ℕ} (q : Quad)
    (h1 : q.1 < n) (h2 : q.2.1 < n) (h3 : q.2.2.1 < n) (h4 : q.2.2.2 < n) :
    ofMask n (mask4 q) = {⟨q.1, h1⟩, ⟨q.2.1, h2⟩, ⟨q.2.2.1, h3⟩, ⟨q.2.2.2, h4⟩} := by
  ext x
  rw [mem_ofMask_mask4]
  simp only [mem_insert, mem_singleton, Fin.ext_iff]

private lemma card_ofMask_mask4_of_valid {n : ℕ} {q : Quad} (hq : validStrict n q = true) :
    (ofMask n (mask4 q)).card = 4 := by
  simp only [validStrict, decide_eq_true_eq] at hq
  rcases hq with ⟨h12, h23, h34, h4n⟩
  rw [ofMask_mask4_eq_finset q (by omega) (by omega) (by omega) h4n]
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp only [mem_singleton, Fin.ext_iff]; omega
  · simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega
  · simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega

private lemma mask4_eq_of_ofMask_eq {n : ℕ} {q₁ q₂ : Quad}
    (h₁ : q₁.1 < n ∧ q₁.2.1 < n ∧ q₁.2.2.1 < n ∧ q₁.2.2.2 < n)
    (h₂ : q₂.1 < n ∧ q₂.2.1 < n ∧ q₂.2.2.1 < n ∧ q₂.2.2.2 < n)
    (heq : ofMask n (mask4 q₁) = ofMask n (mask4 q₂)) :
    mask4 q₁ = mask4 q₂ := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · have hmem := Finset.ext_iff.mp heq ⟨k, hk⟩
    simp only [ofMask, mem_filter, mem_univ, true_and] at hmem
    exact Bool.eq_iff_iff.mpr hmem
  · rw [testBit_mask4, testBit_mask4]
    have hf1 : in4 k q₁ = false := by
      simp only [in4, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      omega
    have hf2 : in4 k q₂ = false := by
      simp only [in4, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      omega
    rw [hf1, hf2]

private lemma map_ofMask_mask4 {n : ℕ} (e : Fin n ≃ Fin n) (fn : ℕ → ℕ)
    (hfn : ∀ x : Fin n, (e x).val = fn x.val)
    (q : Quad) (hq : q.1 < n ∧ q.2.1 < n ∧ q.2.2.1 < n ∧ q.2.2.2 < n) :
    (ofMask n (mask4 q)).map e.toEmbedding = ofMask n (mask4 (map4 fn q)) := by
  ext y
  rw [mem_map, mem_ofMask_mask4]
  simp only [Equiv.toEmbedding_apply, mem_ofMask_mask4, map4]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hfn x]
    rcases hx with h | h | h | h <;> simp [h]
  · intro hy
    rcases hy with h | h | h | h
    · exact ⟨⟨q.1, hq.1⟩, Or.inl rfl, Fin.ext (by rw [hfn, h])⟩
    · exact ⟨⟨q.2.1, hq.2.1⟩, Or.inr (Or.inl rfl), Fin.ext (by rw [hfn, h])⟩
    · exact ⟨⟨q.2.2.1, hq.2.2.1⟩, Or.inr (Or.inr (Or.inl rfl)), Fin.ext (by rw [hfn, h])⟩
    · exact ⟨⟨q.2.2.2, hq.2.2.2⟩, Or.inr (Or.inr (Or.inr rfl)), Fin.ext (by rw [hfn, h])⟩

private lemma card_inter_ofMask_le_inter4 {n : ℕ} (q₁ q₂ : Quad)
    (h₁ : q₁.1 < n ∧ q₁.2.1 < n ∧ q₁.2.2.1 < n ∧ q₁.2.2.2 < n) :
    (ofMask n (mask4 q₁) ∩ ofMask n (mask4 q₂)).card ≤ inter4 q₁ q₂ := by
  let S := ofMask n (mask4 q₂)
  let s1 : Finset (Fin n) := if in4 q₁.1 q₂ then {⟨q₁.1, h₁.1⟩} else ∅
  let s2 : Finset (Fin n) := if in4 q₁.2.1 q₂ then {⟨q₁.2.1, h₁.2.1⟩} else ∅
  let s3 : Finset (Fin n) := if in4 q₁.2.2.1 q₂ then {⟨q₁.2.2.1, h₁.2.2.1⟩} else ∅
  let s4 : Finset (Fin n) := if in4 q₁.2.2.2 q₂ then {⟨q₁.2.2.2, h₁.2.2.2⟩} else ∅
  have hsub : ofMask n (mask4 q₁) ∩ S ⊆ s1 ∪ s2 ∪ s3 ∪ s4 := by
    intro x hx
    rw [mem_inter, mem_ofMask_mask4] at hx
    have hxS : in4 x.val q₂ = true := by
      have h := (mem_filter.mp hx.2).2
      rwa [testBit_mask4] at h
    simp only [mem_union, s1, s2, s3, s4]
    rcases hx.1 with h | h | h | h
    · left; left; left
      have hin : in4 q₁.1 q₂ = true := h ▸ hxS
      simp only [hin, ↓reduceIte, mem_singleton]
      exact Fin.ext h
    · left; left; right
      have hin : in4 q₁.2.1 q₂ = true := h ▸ hxS
      simp only [hin, ↓reduceIte, mem_singleton]
      exact Fin.ext h
    · left; right
      have hin : in4 q₁.2.2.1 q₂ = true := h ▸ hxS
      simp only [hin, ↓reduceIte, mem_singleton]
      exact Fin.ext h
    · right
      have hin : in4 q₁.2.2.2 q₂ = true := h ▸ hxS
      simp only [hin, ↓reduceIte, mem_singleton]
      exact Fin.ext h
  have hc1 : s1.card = if in4 q₁.1 q₂ then 1 else 0 := by dsimp [s1]; split_ifs <;> simp
  have hc2 : s2.card = if in4 q₁.2.1 q₂ then 1 else 0 := by dsimp [s2]; split_ifs <;> simp
  have hc3 : s3.card = if in4 q₁.2.2.1 q₂ then 1 else 0 := by dsimp [s3]; split_ifs <;> simp
  have hc4 : s4.card = if in4 q₁.2.2.2 q₂ then 1 else 0 := by dsimp [s4]; split_ifs <;> simp
  calc
    (ofMask n (mask4 q₁) ∩ S).card
        ≤ (s1 ∪ s2 ∪ s3 ∪ s4).card := card_le_card hsub
    _ ≤ (s1 ∪ s2 ∪ s3).card + s4.card := card_union_le _ _
    _ ≤ (s1 ∪ s2).card + s3.card + s4.card := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ s1.card + s2.card + s3.card + s4.card :=
        Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
    _ = inter4 q₁ q₂ := by rw [hc1, hc2, hc3, hc4]; rfl

private lemma card_inter_map_equiv {n : ℕ} (e : Fin n ≃ Fin n) (A B : Finset (Fin n)) :
    (A.map e.toEmbedding ∩ B.map e.toEmbedding).card = (A ∩ B).card := by
  rw [← Finset.map_inter, card_map]

/-! ### Section 5: Explicit 42-coloring of Block 10 via Z_7 action -/

private def base10 : ℕ → Quad
  | 0  => (0, 3, 5, 6) | 1  => (0, 7, 8, 9) | 2  => (1, 2, 3, 7) | 3  => (1, 4, 5, 8) | 4  => (2, 4, 6, 9)
  | 5  => (0, 1, 7, 8) | 6  => (0, 5, 6, 9) | 7  => (1, 3, 4, 6) | 8  => (2, 3, 7, 9) | 9  => (2, 4, 5, 8)
  | 10 => (0, 2, 7, 8) | 11 => (0, 4, 6, 9) | 12 => (1, 3, 8, 9) | 13 => (1, 4, 5, 7) | 14 => (2, 3, 5, 6)
  | 15 => (0, 2, 6, 9) | 16 => (0, 3, 7, 8) | 17 => (1, 4, 6, 8) | 18 => (1, 5, 7, 9) | 19 => (2, 3, 4, 5)
  | 20 => (0, 1, 3, 7) | 21 => (0, 4, 8, 9) | 22 => (1, 5, 6, 8) | 23 => (2, 3, 6, 9) | 24 => (2, 4, 5, 7)
  | 25 => (0, 2, 7, 9) | 26 => (0, 5, 6, 8) | 27 => (1, 2, 3, 5) | 28 => (1, 4, 6, 7) | _  => (3, 4, 8, 9)

private def shift7Nat (b x : ℕ) : ℕ :=
  if x < 7 then (x + b) % 7 else x

private def shift7Equiv (b : Fin 7) : Fin 10 ≃ Fin 10 where
  toFun x := ⟨shift7Nat b.val x.val, by dsimp [shift7Nat]; split_ifs <;> omega⟩
  invFun x := ⟨shift7Nat ((7 - b.val) % 7) x.val, by dsimp [shift7Nat]; split_ifs <;> omega⟩
  left_inv x := by
    ext
    dsimp [shift7Nat]
    split_ifs <;> omega
  right_inv x := by
    ext
    dsimp [shift7Nat]
    split_ifs <;> omega

private lemma shift7Nat_comp (b₁ b₂ x : ℕ) :
    shift7Nat b₂ (shift7Nat b₁ x) = shift7Nat ((b₁ + b₂) % 7) x := by
  dsimp [shift7Nat]
  split_ifs <;> omega

private def checkValid10 : Bool :=
  allFin 30 (fun t => validStrict 10 (base10 t))

private def checkOrb10 : Bool :=
  allFin 30 (fun t₁ =>
    allFin 7 (fun b =>
      let m := mask4 (map4 (shift7Nat b) (base10 t₁))
      allFin 30 (fun t₂ =>
        !(m == mask4 (base10 t₂)) || ((t₁ == t₂) && (b == 0)))))

private def checkK5_10 : Bool :=
  allFin 6 (fun q =>
    allFin 5 (fun i₁ =>
      allFin 5 (fun i₂ =>
        (i₁ == i₂) || decide (inter4 (base10 (5 * q + i₁)) (base10 (5 * q + i₂)) ≤ 1))))

private lemma checkValid10_ok : checkValid10 = true := by decide
private lemma checkOrb10_ok : checkOrb10 = true := by decide
private lemma checkK5_10_ok : checkK5_10 = true := by decide

private lemma base10_valid (t : Fin 30) : validStrict 10 (base10 t.val) = true :=
  allFin_true checkValid10_ok t.val t.isLt

private lemma base10_lt (t : Fin 30) :
    (base10 t.val).1 < 10 ∧ (base10 t.val).2.1 < 10 ∧
    (base10 t.val).2.2.1 < 10 ∧ (base10 t.val).2.2.2 < 10 := by
  have h := base10_valid t
  simp only [validStrict, decide_eq_true_eq] at h
  omega

private def baseBlock10 (t : Fin 30) : Block 10 :=
  ⟨ofMask 10 (mask4 (base10 t.val)), card_ofMask_mask4_of_valid (base10_valid t)⟩

private def phi10 (p : (Fin 6 × Fin 7) × Fin 5) : Block 10 :=
  let t : Fin 30 := ⟨5 * p.1.1.val + p.2.val, by omega⟩
  ⟨(baseBlock10 t).val.map (shift7Equiv p.1.2).toEmbedding, by
    rw [card_map, (baseBlock10 t).property]⟩

private lemma phi10_injective : Function.Injective phi10 := by
  intro ⟨⟨q₁, b₁⟩, i₁⟩ ⟨⟨q₂, b₂⟩, i₂⟩ heq
  let t₁ : Fin 30 := ⟨5 * q₁.val + i₁.val, by omega⟩
  let t₂ : Fin 30 := ⟨5 * q₂.val + i₂.val, by omega⟩
  have hset : (baseBlock10 t₁).val.map (shift7Equiv b₁).toEmbedding =
      (baseBlock10 t₂).val.map (shift7Equiv b₂).toEmbedding := congrArg Subtype.val heq
  have hinv := congrArg (fun S => S.map (shift7Equiv b₂).symm.toEmbedding) hset
  simp only [Finset.map_map] at hinv
  have hright : (shift7Equiv b₂).toEmbedding.trans (shift7Equiv b₂).symm.toEmbedding =
      Function.Embedding.refl _ := by
    ext x; simp
  rw [hright, Finset.map_refl] at hinv
  let d : Fin 7 := ⟨(b₁.val + (7 - b₂.val) % 7) % 7, Nat.mod_lt _ (by decide)⟩
  have hcomp : (shift7Equiv b₁).toEmbedding.trans (shift7Equiv b₂).symm.toEmbedding =
      (shift7Equiv d).toEmbedding := by
    ext x
    change shift7Nat ((7 - b₂.val) % 7) (shift7Nat b₁.val x.val) = shift7Nat d.val x.val
    rw [shift7Nat_comp]
  rw [hcomp] at hinv
  change (ofMask 10 (mask4 (base10 t₁.val))).map (shift7Equiv d).toEmbedding =
    ofMask 10 (mask4 (base10 t₂.val)) at hinv
  rw [map_ofMask_mask4 (shift7Equiv d) (shift7Nat d.val) (fun _ => rfl)
    (base10 t₁.val) (base10_lt t₁)] at hinv
  have hmap_lt :
      (map4 (shift7Nat d.val) (base10 t₁.val)).1 < 10 ∧
      (map4 (shift7Nat d.val) (base10 t₁.val)).2.1 < 10 ∧
      (map4 (shift7Nat d.val) (base10 t₁.val)).2.2.1 < 10 ∧
      (map4 (shift7Nat d.val) (base10 t₁.val)).2.2.2 < 10 := by
    have hlt := base10_lt t₁
    dsimp [map4, shift7Nat]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega
  have hmask := mask4_eq_of_ofMask_eq hmap_lt (base10_lt t₂) hinv
  have hchk := allFin_true (allFin_true (allFin_true checkOrb10_ok t₁.val t₁.isLt) d.val d.isLt)
    t₂.val t₂.isLt
  simp only [hmask, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    beq_iff_eq] at hchk
  dsimp [t₁, t₂, d] at hchk
  have hq : q₁ = q₂ := Fin.ext (by omega)
  have hi : i₁ = i₂ := Fin.ext (by omega)
  have hb : b₁ = b₂ := Fin.ext (by omega)
  subst hq; subst hi; subst hb; rfl

private lemma feasible_10_42 : Feasible 10 42 := by
  have hcard : Fintype.card ((Fin 6 × Fin 7) × Fin 5) = Fintype.card (Block 10) := by
    simp only [Fintype.card_prod, Fintype.card_fin, fintype_card_block]
    decide
  have hbij : Function.Bijective phi10 :=
    (Fintype.bijective_iff_injective_and_card phi10).mpr ⟨phi10_injective, hcard⟩
  let eBlock : Block 10 ≃ (Fin 6 × Fin 7) × Fin 5 := (Equiv.ofBijective phi10 hbij).symm
  let eCol : Fin 6 × Fin 7 ≃ Fin 42 := finProdFinEquiv
  refine ⟨fun A => eCol (eBlock A).1, ?_⟩
  intro A B hc hinter
  have hcol : (eBlock A).1 = (eBlock B).1 := eCol.injective hc
  have hA : A = phi10 (eBlock A) := (Equiv.ofBijective phi10 hbij).apply_symm_apply A |>.symm
  have hB : B = phi10 (eBlock B) := (Equiv.ofBijective phi10 hbij).apply_symm_apply B |>.symm
  rcases h1 : eBlock A with ⟨⟨q₁, b₁⟩, i₁⟩
  rcases h2 : eBlock B with ⟨⟨q₂, b₂⟩, i₂⟩
  rw [h1, h2] at hcol
  simp only [Prod.mk.injEq] at hcol
  rcases hcol with ⟨rfl, rfl⟩
  rw [h1] at hA
  rw [h2] at hB
  rw [hA, hB] at hinter
  dsimp [phi10] at hinter
  rw [card_inter_map_equiv] at hinter
  let t₁ : Fin 30 := ⟨5 * q₁.val + i₁.val, by omega⟩
  let t₂ : Fin 30 := ⟨5 * q₁.val + i₂.val, by omega⟩
  have hle : inter4 (base10 t₁.val) (base10 t₂.val) ≥ 2 := by
    have h := card_inter_ofMask_le_inter4 (base10 t₁.val) (base10 t₂.val) (base10_lt t₁)
    exact hinter.trans h
  have hchk := allFin_true (allFin_true (allFin_true checkK5_10_ok q₁.val q₁.isLt)
    i₁.val i₁.isLt) i₂.val i₂.isLt
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  have hi : i₁ = i₂ := by
    rcases hchk with heq | hle1
    · exact Fin.ext heq
    · dsimp [t₁, t₂] at hle; omega
  subst hi
  rw [hA, hB]

/-! ### Section 6: Explicit 55-coloring of Block 13 via Chouinard G_39 construction -/

private def base13 : ℕ → Quad
  | 0  => (0, 1, 3, 9)    -- P13 fixed line (x3-invariant)
  | 1  => (0, 2, 5, 6)    -- C0 base line (x3-invariant)
  | 2  => (0, 4, 10, 12)  -- C1 base line (x3-invariant)
  | 3  => (0, 7, 8, 11)   -- C2 base line (x3-invariant)
  | 4  => (0, 2, 4, 8)    -- P13 orbit rep 0
  | 5  => (1, 2, 5, 11)   -- P13 orbit rep 1
  | 6  => (1, 4, 6, 10)   -- P13 orbit rep 2
  | 7  => (1, 7, 8, 12)   -- P13 orbit rep 3
  | 8  => (0, 1, 2, 3)    -- P39 lines (8..20)
  | 9  => (0, 4, 7, 12)
  | 10 => (0, 5, 9, 10)
  | 11 => (0, 6, 8, 11)
  | 12 => (1, 4, 8, 9)
  | 13 => (1, 5, 7, 11)
  | 14 => (1, 6, 10, 12)
  | 15 => (2, 4, 5, 6)
  | 16 => (2, 7, 8, 10)
  | 17 => (2, 9, 11, 12)
  | 18 => (3, 4, 10, 11)
  | 19 => (3, 5, 8, 12)
  | _  => (3, 6, 7, 9)

private def pow3Nat : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | _ => 9

private def act39Nat (k b x : ℕ) : ℕ :=
  (pow3Nat k * x + b) % 13

private def invK3 : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | _ => 1

private lemma invK3_lt (k : ℕ) : invK3 k < 3 := by
  rcases k with _ | _ | k <;> simp [invK3]

private def invB13 (k b : ℕ) : ℕ := (pow3Nat (invK3 k) * (13 - b)) % 13

private lemma act39Nat_comp (k₁ k₂ b₁ b₂ x : ℕ) (hk₁ : k₁ < 3) (hk₂ : k₂ < 3) :
    act39Nat k₂ b₂ (act39Nat k₁ b₁ x) =
      act39Nat ((k₁ + k₂) % 3) ((pow3Nat k₂ * b₁ + b₂) % 13) x := by
  dsimp [act39Nat]
  interval_cases k₁ <;> interval_cases k₂ <;> simp only [pow3Nat] <;> omega

private lemma act39Nat_inv_left (k b x : ℕ) (hk : k < 3) (hb : b < 13) (hx : x < 13) :
    act39Nat (invK3 k) (invB13 k b) (act39Nat k b x) = x := by
  rw [act39Nat_comp k (invK3 k) b (invB13 k b) x hk (invK3_lt k)]
  dsimp [act39Nat, invB13]
  interval_cases k <;> simp only [invK3, pow3Nat] <;> omega

private lemma act39Nat_inv_right (k b x : ℕ) (hk : k < 3) (hb : b < 13) (hx : x < 13) :
    act39Nat k b (act39Nat (invK3 k) (invB13 k b) x) = x := by
  rw [act39Nat_comp (invK3 k) k (invB13 k b) b x (invK3_lt k) hk]
  dsimp [act39Nat, invB13]
  interval_cases k <;> simp only [invK3, pow3Nat] <;> omega

private def act39Equiv (k : Fin 3) (b : Fin 13) : Fin 13 ≃ Fin 13 where
  toFun x := ⟨act39Nat k.val b.val x.val, Nat.mod_lt _ (by decide)⟩
  invFun x := ⟨act39Nat (invK3 k.val) (invB13 k.val b.val) x.val, Nat.mod_lt _ (by decide)⟩
  left_inv x := Fin.ext (act39Nat_inv_left k.val b.val x.val k.isLt b.isLt x.isLt)
  right_inv x := Fin.ext (act39Nat_inv_right k.val b.val x.val k.isLt b.isLt x.isLt)

private def p13Line (i : ℕ) : Quad :=
  if i == 0 then base13 0
  else map4 (act39Nat ((i - 1) % 3) 0) (base13 (4 + (i - 1) / 3))

private def checkValid13 : Bool :=
  allFin 21 (fun t => validStrict 13 (base13 t))

private def checkOrb13 : Bool :=
  allFin 21 (fun t₁ =>
    allFin 3 (fun k =>
      allFin 13 (fun b =>
        let m := mask4 (map4 (act39Nat k b) (base13 t₁))
        allFin 21 (fun t₂ =>
          !(m == mask4 (base13 t₂)) ||
          ((t₁ == t₂) && (b == 0) && (decide (t₁ < 4) || (k == 0)))))))

private def checkCyc13 : Bool :=
  allFin 3 (fun j =>
    allFin 13 (fun b =>
      (b == 0) || decide (inter4 (map4 (act39Nat 0 b) (base13 (j + 1))) (base13 (j + 1)) ≤ 1)))

private def checkP13 : Bool :=
  allFin 13 (fun i₁ =>
    allFin 13 (fun i₂ =>
      (i₁ == i₂) || decide (inter4 (p13Line i₁) (p13Line i₂) ≤ 1)))

private def checkP39 : Bool :=
  allFin 13 (fun i₁ =>
    allFin 13 (fun i₂ =>
      (i₁ == i₂) || decide (inter4 (base13 (8 + i₁)) (base13 (8 + i₂)) ≤ 1)))

private lemma checkValid13_ok : checkValid13 = true := by decide
private lemma checkOrb13_ok : checkOrb13 = true := by decide
private lemma checkCyc13_ok : checkCyc13 = true := by decide
private lemma checkP13_ok : checkP13 = true := by decide
private lemma checkP39_ok : checkP39 = true := by decide

private lemma base13_valid (t : Fin 21) : validStrict 13 (base13 t.val) = true :=
  allFin_true checkValid13_ok t.val t.isLt

private lemma base13_lt (t : Fin 21) :
    (base13 t.val).1 < 13 ∧ (base13 t.val).2.1 < 13 ∧
    (base13 t.val).2.2.1 < 13 ∧ (base13 t.val).2.2.2 < 13 := by
  have h := base13_valid t
  simp only [validStrict, decide_eq_true_eq] at h
  omega

private def baseBlock13 (t : Fin 21) : Block 13 :=
  ⟨ofMask 13 (mask4 (base13 t.val)), card_ofMask_mask4_of_valid (base13_valid t)⟩

private abbrev Dom13 := (Fin 4 × Fin 13) ⊕ (Fin 17 × Fin 3 × Fin 13)

private def dom13Base (x : Dom13) : Fin 21 :=
  match x with
  | Sum.inl (t, _) => ⟨t.val, by omega⟩
  | Sum.inr (t, _, _) => ⟨t.val + 4, by omega⟩

private def dom13K (x : Dom13) : Fin 3 :=
  match x with
  | Sum.inl _ => 0
  | Sum.inr (_, k, _) => k

private def dom13B (x : Dom13) : Fin 13 :=
  match x with
  | Sum.inl (_, b) => b
  | Sum.inr (_, _, b) => b

private def phi13 (x : Dom13) : Block 13 :=
  ⟨(baseBlock13 (dom13Base x)).val.map (act39Equiv (dom13K x) (dom13B x)).toEmbedding, by
    rw [card_map, (baseBlock13 (dom13Base x)).property]⟩

private lemma phi13_injective : Function.Injective phi13 := by
  intro x₁ x₂ heq
  set t₁ := dom13Base x₁
  set t₂ := dom13Base x₂
  set k₁ := dom13K x₁
  set k₂ := dom13K x₂
  set b₁ := dom13B x₁
  set b₂ := dom13B x₂
  have hset : (baseBlock13 t₁).val.map (act39Equiv k₁ b₁).toEmbedding =
      (baseBlock13 t₂).val.map (act39Equiv k₂ b₂).toEmbedding := congrArg Subtype.val heq
  have hinv := congrArg (fun S => S.map (act39Equiv k₂ b₂).symm.toEmbedding) hset
  simp only [Finset.map_map] at hinv
  have hright : (act39Equiv k₂ b₂).toEmbedding.trans (act39Equiv k₂ b₂).symm.toEmbedding =
      Function.Embedding.refl _ := by
    ext z; simp
  rw [hright, Finset.map_refl] at hinv
  let kd : Fin 3 := ⟨(k₁.val + invK3 k₂.val) % 3, Nat.mod_lt _ (by decide)⟩
  let bd : Fin 13 :=
    ⟨(pow3Nat (invK3 k₂.val) * b₁.val + invB13 k₂.val b₂.val) % 13, Nat.mod_lt _ (by decide)⟩
  have hcomp : (act39Equiv k₁ b₁).toEmbedding.trans (act39Equiv k₂ b₂).symm.toEmbedding =
      (act39Equiv kd bd).toEmbedding := by
    ext z
    change act39Nat (invK3 k₂.val) (invB13 k₂.val b₂.val) (act39Nat k₁.val b₁.val z.val) =
      act39Nat kd.val bd.val z.val
    exact act39Nat_comp k₁.val (invK3 k₂.val) b₁.val (invB13 k₂.val b₂.val) z.val
      k₁.isLt (invK3_lt k₂.val)
  rw [hcomp] at hinv
  change (ofMask 13 (mask4 (base13 t₁.val))).map (act39Equiv kd bd).toEmbedding =
    ofMask 13 (mask4 (base13 t₂.val)) at hinv
  rw [map_ofMask_mask4 (act39Equiv kd bd) (act39Nat kd.val bd.val) (fun _ => rfl)
    (base13 t₁.val) (base13_lt t₁)] at hinv
  have hmap_lt :
      (map4 (act39Nat kd.val bd.val) (base13 t₁.val)).1 < 13 ∧
      (map4 (act39Nat kd.val bd.val) (base13 t₁.val)).2.1 < 13 ∧
      (map4 (act39Nat kd.val bd.val) (base13 t₁.val)).2.2.1 < 13 ∧
      (map4 (act39Nat kd.val bd.val) (base13 t₁.val)).2.2.2 < 13 := by
    dsimp [map4, act39Nat]
    exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
      Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
  have hmask := mask4_eq_of_ofMask_eq hmap_lt (base13_lt t₂) hinv
  have hchk := allFin_true (allFin_true (allFin_true (allFin_true checkOrb13_ok t₁.val t₁.isLt)
    kd.val kd.isLt) bd.val bd.isLt) t₂.val t₂.isLt
  simp only [hmask, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨ht_eq, hbd0⟩, hk_case⟩
  have hb_eq : b₁ = b₂ := by
    have hk2 : k₂.val < 3 := k₂.isLt
    have hb1 : b₁.val < 13 := b₁.isLt
    have hb2 : b₂.val < 13 := b₂.isLt
    dsimp [bd, invB13] at hbd0
    apply Fin.ext
    interval_cases k₂.val <;> simp only [invK3, pow3Nat] at hbd0 <;> omega
  cases x₁ with
  | inl p₁ =>
    cases x₂ with
    | inl p₂ =>
      rcases p₁ with ⟨u₁, c₁⟩
      rcases p₂ with ⟨u₂, c₂⟩
      dsimp [t₁, t₂, b₁, b₂, dom13Base, dom13B] at ht_eq hb_eq
      have hu : u₁ = u₂ := Fin.ext ht_eq
      subst hu; subst hb_eq; rfl
    | inr p₂ =>
      rcases p₁ with ⟨u₁, _⟩
      rcases p₂ with ⟨u₂, _, _⟩
      dsimp [t₁, t₂, dom13Base] at ht_eq
      omega
  | inr p₁ =>
    cases x₂ with
    | inl p₂ =>
      rcases p₁ with ⟨u₁, _, _⟩
      rcases p₂ with ⟨u₂, _⟩
      dsimp [t₁, t₂, dom13Base] at ht_eq
      omega
    | inr p₂ =>
      rcases p₁ with ⟨u₁, m₁, c₁⟩
      rcases p₂ with ⟨u₂, m₂, c₂⟩
      dsimp [t₁, t₂, k₁, k₂, b₁, b₂, dom13Base, dom13K, dom13B] at ht_eq hk_case hb_eq
      have hu : u₁ = u₂ := Fin.ext (by omega)
      have hkd0 : kd.val = 0 := by
        rcases hk_case with hlt | h0
        · omega
        · exact h0
      have hm : m₁ = m₂ := by
        dsimp [kd, k₁, k₂, dom13K] at hkd0
        have hm1 := m₁.isLt
        have hm2 := m₂.isLt
        apply Fin.ext
        interval_cases m₂.val <;> simp only [invK3] at hkd0 <;> omega
      subst hu; subst hm; subst hb_eq; rfl

private abbrev Color13 := Fin 3 ⊕ Fin 13 ⊕ (Fin 3 × Fin 13)

private def colorOfDom13 (x : Dom13) : Color13 :=
  match x with
  | Sum.inl (t, b) =>
    if h : t.val = 0 then Sum.inr (Sum.inl b)
    else Sum.inl ⟨t.val - 1, by omega⟩
  | Sum.inr (t, k, b) =>
    if t.val < 4 then Sum.inr (Sum.inl b)
    else Sum.inr (Sum.inr (k, b))

private lemma p13Line_ofMask (x : Dom13) (b : Fin 13)
    (hc : colorOfDom13 x = Sum.inr (Sum.inl b)) :
    ∃ i < 13, (phi13 x).val = (ofMask 13 (mask4 (p13Line i))).map (act39Equiv 0 b).toEmbedding := by
  cases x with
  | inl p =>
    rcases p with ⟨t, b'⟩
    dsimp [colorOfDom13] at hc
    split_ifs at hc with ht0
    simp only [Sum.inr.injEq, Sum.inl.injEq] at hc
    subst hc
    refine ⟨0, by decide, ?_⟩
    have ht : t = 0 := Fin.ext ht0
    subst ht
    rfl
  | inr p =>
    rcases p with ⟨t, k, b'⟩
    dsimp [colorOfDom13] at hc
    split_ifs at hc with ht4
    · simp only [Sum.inr.injEq, Sum.inl.injEq] at hc
      subst b'
      let i := 1 + 3 * t.val + k.val
      have hi : i < 13 := by omega
      refine ⟨i, hi, ?_⟩
      have hp13 : p13Line i = map4 (act39Nat k.val 0) (base13 (t.val + 4)) := by
        dsimp [p13Line, i]
        have hne : (1 + 3 * t.val + k.val == 0) = false := by
          rw [beq_eq_false_iff_ne]; omega
        rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmod : (1 + 3 * t.val + k.val - 1) % 3 = k.val := by omega
        have hdiv : (1 + 3 * t.val + k.val - 1) / 3 = t.val := by omega
        rw [hmod, hdiv, Nat.add_comm 4 t.val]
      rw [hp13]
      let t21 : Fin 21 := ⟨t.val + 4, by omega⟩
      rw [← map_ofMask_mask4 (act39Equiv k 0) (act39Nat k.val 0) (fun _ => rfl)
        (base13 t21.val) (base13_lt t21)]
      rw [Finset.map_map]
      have hcomp : (act39Equiv k 0).toEmbedding.trans (act39Equiv 0 b).toEmbedding =
          (act39Equiv k b).toEmbedding := by
        ext z
        change act39Nat 0 b.val (act39Nat k.val 0 z.val) = act39Nat k.val b.val z.val
        rw [act39Nat_comp k.val 0 0 b.val z.val k.isLt (by decide)]
        simp only [Nat.add_zero, pow3Nat, one_mul, Nat.zero_add,
          Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt b.isLt]
      rw [hcomp]
      rfl
    · cases hc

private lemma p13Line_lt (i : ℕ) :
    (p13Line i).1 < 13 ∧ (p13Line i).2.1 < 13 ∧
    (p13Line i).2.2.1 < 13 ∧ (p13Line i).2.2.2 < 13 := by
  dsimp [p13Line]
  split_ifs
  · exact base13_lt ⟨0, by decide⟩
  · dsimp [map4, act39Nat]
    exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
      Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

private lemma colorOfDom13_eq_inl (x : Dom13) (j : Fin 3)
    (hc : colorOfDom13 x = Sum.inl j) :
    ∃ b : Fin 13, x = Sum.inl (⟨j.val + 1, by omega⟩, b) := by
  cases x with
  | inl p =>
    rcases p with ⟨t, b⟩
    dsimp [colorOfDom13] at hc
    split_ifs at hc with ht0
    simp only [Sum.inl.injEq, Fin.ext_iff] at hc
    refine ⟨b, congrArg Sum.inl (Prod.ext (Fin.ext ?_) rfl)⟩
    dsimp only
    omega
  | inr p =>
    rcases p with ⟨t, k, b⟩
    dsimp [colorOfDom13] at hc
    split_ifs at hc

private lemma colorOfDom13_eq_inr_inr (x : Dom13) (k : Fin 3) (b : Fin 13)
    (hc : colorOfDom13 x = Sum.inr (Sum.inr (k, b))) :
    ∃ i : Fin 13, x = Sum.inr (⟨i.val + 4, by omega⟩, k, b) := by
  cases x with
  | inl p =>
    rcases p with ⟨t, b'⟩
    dsimp [colorOfDom13] at hc
    split_ifs at hc
    cases hc
  | inr p =>
    rcases p with ⟨t, k', b'⟩
    dsimp [colorOfDom13] at hc
    split_ifs at hc with ht4
    · cases hc
    · cases hc
      refine ⟨⟨t.val - 4, by omega⟩, congrArg Sum.inr (Prod.ext (Fin.ext ?_) rfl)⟩
      dsimp only
      omega

private lemma feasible_13_55 : Feasible 13 55 := by
  have hcard : Fintype.card Dom13 = Fintype.card (Block 13) := by
    simp only [Dom13, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, fintype_card_block]
    decide
  have hbij : Function.Bijective phi13 :=
    (Fintype.bijective_iff_injective_and_card phi13).mpr ⟨phi13_injective, hcard⟩
  let eBlock : Block 13 ≃ Dom13 := (Equiv.ofBijective phi13 hbij).symm
  have hcolCard : Fintype.card Color13 = 55 := by
    simp only [Color13, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  let eCol : Color13 ≃ Fin 55 := (Fintype.equivFin Color13).trans (finCongr hcolCard)
  refine ⟨fun A => eCol (colorOfDom13 (eBlock A)), ?_⟩
  intro A B hc hinter
  have hcol : colorOfDom13 (eBlock A) = colorOfDom13 (eBlock B) := eCol.injective hc
  have hA : A = phi13 (eBlock A) := (Equiv.ofBijective phi13 hbij).apply_symm_apply A |>.symm
  have hB : B = phi13 (eBlock B) := (Equiv.ofBijective phi13 hbij).apply_symm_apply B |>.symm
  set x₁ := eBlock A
  set x₂ := eBlock B
  rw [hA, hB] at hinter
  cases hC : colorOfDom13 x₁ with
  | inl j =>
    have hC2 : colorOfDom13 x₂ = Sum.inl j := hcol.symm.trans hC
    obtain ⟨b₁, hx1_eq⟩ := colorOfDom13_eq_inl x₁ j hC
    obtain ⟨b₂, hx2_eq⟩ := colorOfDom13_eq_inl x₂ j hC2
    rw [hx1_eq, hx2_eq] at hinter
    dsimp [phi13, dom13Base, dom13K, dom13B] at hinter
    let tj : Fin 21 := ⟨j.val + 1, by omega⟩
    have hinv_inter :
        ((baseBlock13 tj).val.map (act39Equiv 0 b₁).toEmbedding ∩
         (baseBlock13 tj).val.map (act39Equiv 0 b₂).toEmbedding).card =
        (((baseBlock13 tj).val.map (act39Equiv 0 b₁).toEmbedding).map (act39Equiv 0 b₂).symm.toEmbedding ∩
         ((baseBlock13 tj).val.map (act39Equiv 0 b₂).toEmbedding).map (act39Equiv 0 b₂).symm.toEmbedding).card :=
      (card_inter_map_equiv (act39Equiv 0 b₂).symm _ _).symm
    rw [hinv_inter, Finset.map_map, Finset.map_map] at hinter
    have hright : (act39Equiv 0 b₂).toEmbedding.trans (act39Equiv 0 b₂).symm.toEmbedding =
        Function.Embedding.refl _ := by ext z; simp
    let bd : Fin 13 := ⟨(b₁.val + invB13 0 b₂.val) % 13, Nat.mod_lt _ (by decide)⟩
    have hleft : (act39Equiv 0 b₁).toEmbedding.trans (act39Equiv 0 b₂).symm.toEmbedding =
        (act39Equiv 0 bd).toEmbedding := by
      ext z
      change act39Nat (invK3 0) (invB13 0 b₂.val) (act39Nat 0 b₁.val z.val) =
        act39Nat 0 bd.val z.val
      rw [act39Nat_comp 0 (invK3 0) b₁.val (invB13 0 b₂.val) z.val (by decide) (by decide)]
      dsimp [invK3, pow3Nat, bd]
      simp
    rw [hright, Finset.map_refl, hleft] at hinter
    change ((ofMask 13 (mask4 (base13 tj.val))).map (act39Equiv 0 bd).toEmbedding ∩
      ofMask 13 (mask4 (base13 tj.val))).card ≥ 2 at hinter
    rw [map_ofMask_mask4 (act39Equiv 0 bd) (act39Nat 0 bd.val) (fun _ => rfl)
      (base13 tj.val) (base13_lt tj)] at hinter
    have hmap_lt :
        (map4 (act39Nat 0 bd.val) (base13 tj.val)).1 < 13 ∧
        (map4 (act39Nat 0 bd.val) (base13 tj.val)).2.1 < 13 ∧
        (map4 (act39Nat 0 bd.val) (base13 tj.val)).2.2.1 < 13 ∧
        (map4 (act39Nat 0 bd.val) (base13 tj.val)).2.2.2 < 13 := by
      dsimp [map4, act39Nat]
      exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
        Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
    have hle := hinter.trans (card_inter_ofMask_le_inter4 _ _ hmap_lt)
    have hchk := allFin_true (allFin_true checkCyc13_ok j.val j.isLt) bd.val bd.isLt
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    have hbd0 : bd.val = 0 := by
      rcases hchk with h0 | hle1
      · exact h0
      · dsimp [tj] at hle; omega
    have hb_eq : b₁ = b₂ := by
      simp only [bd, invB13, invK3, pow3Nat] at hbd0
      have hb1 := b₁.isLt; have hb2 := b₂.isLt
      apply Fin.ext; omega
    rw [hA, hB, hx1_eq, hx2_eq, hb_eq]
  | inr col =>
    cases col with
    | inl b =>
      have hC2 : colorOfDom13 x₂ = Sum.inr (Sum.inl b) := hcol.symm.trans hC
      obtain ⟨i₁, hi₁, hphi1⟩ := p13Line_ofMask x₁ b hC
      obtain ⟨i₂, hi₂, hphi2⟩ := p13Line_ofMask x₂ b hC2
      rw [hphi1, hphi2, card_inter_map_equiv] at hinter
      have hle := hinter.trans (card_inter_ofMask_le_inter4 _ _ (p13Line_lt i₁))
      have hchk := allFin_true (allFin_true checkP13_ok i₁ hi₁) i₂ hi₂
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      have hi_eq : i₁ = i₂ := by
        rcases hchk with h0 | hle1
        · exact h0
        · omega
      subst hi_eq
      rw [hA, hB]
      apply Subtype.ext
      rw [hphi1, hphi2]
    | inr kb =>
      rcases kb with ⟨k, b⟩
      have hC2 : colorOfDom13 x₂ = Sum.inr (Sum.inr (k, b)) := hcol.symm.trans hC
      obtain ⟨i₁, hx1_eq⟩ := colorOfDom13_eq_inr_inr x₁ k b hC
      obtain ⟨i₂, hx2_eq⟩ := colorOfDom13_eq_inr_inr x₂ k b hC2
      rw [hx1_eq, hx2_eq] at hinter
      dsimp [phi13, dom13Base, dom13K, dom13B] at hinter
      rw [card_inter_map_equiv] at hinter
      let t₁ : Fin 21 := ⟨i₁.val + 4 + 4, by omega⟩
      let t₂ : Fin 21 := ⟨i₂.val + 4 + 4, by omega⟩
      have hle := hinter.trans (card_inter_ofMask_le_inter4 (base13 t₁.val) (base13 t₂.val)
        (base13_lt t₁))
      have hchk := allFin_true (allFin_true checkP39_ok i₁.val i₁.isLt) i₂.val i₂.isLt
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      have hi_eq : i₁ = i₂ := by
        rcases hchk with h0 | hle1
        · exact Fin.ext h0
        · have heq1 : t₁.val = 8 + i₁.val := by dsimp [t₁]; omega
          have heq2 : t₂.val = 8 + i₂.val := by dsimp [t₂]; omega
          rw [heq1, heq2] at hle; omega
      subst hi_eq
      rw [hA, hB, hx1_eq, hx2_eq]

private lemma conjunct1 :
    Minimum 10 42 ∧ Minimum 11 55 ∧ Minimum 12 55 ∧ Minimum 13 55 := by
  have h13 : Feasible 13 55 := feasible_13_55
  have h12 : Feasible 12 55 := feasible_mono_n (by decide) h13
  have h11 : Feasible 11 55 := feasible_mono_n (by decide) h13
  refine ⟨⟨feasible_10_42, lower_10⟩, ⟨h11, lower_11⟩, ⟨h12, ?_⟩, ⟨h13, ?_⟩⟩
  · rintro r ⟨c, hc⟩
    have h := (conjunct3 (by decide) c hc).1 (by decide)
    omega
  · intro r hr
    have h := lower_general (n := 13) (by decide) hr
    have h55 : (13 - 2).choose 2 = 55 := by decide
    omega

private lemma main_proof :
    (Minimum 10 42 ∧ Minimum 11 55 ∧ Minimum 12 55 ∧ Minimum 13 55) ∧
    (∀ {n m : ℕ} (c : Block n → Fin m), Good c → n.choose 4 ≤ m * (n * ((n - 1) / 3) / 4)) ∧
    (∀ {n m : ℕ}, 4 ≤ n → ∀ (c : Block n → Fin m), Good c →
      (n % 3 = 0 → (n - 1) * (n - 2) ≤ 2 * m) ∧ (n % 3 = 2 → (n - 1) * (n - 3) ≤ 2 * m)) ∧
    (∀ {n : ℕ}, 4 ≤ n → ∀ c : Block n → Fin ((n - 2).choose 2),
      (Good c ↔ Large c) ∧ (Good c → n % 12 = 1 ∨ n % 12 = 4)) ∧
    (∀ {N₀ : ℕ}, (∀ N, N₀ ≤ N → (N % 12 = 1 ∨ N % 12 = 4) → LargeAt N) →
      ∀ n, 4 ≤ n → N₀ ≤ n →
      (∃ m, Minimum n m ∧ (n - 2).choose 2 ≤ m ∧ m ≤ (n + 6).choose 2) ∧
      ((n % 12 = 1 ∨ n % 12 = 4) → Minimum n ((n - 2).choose 2)) ∧
      ((n % 12 = 0 ∨ n % 12 = 3) → Minimum n ((n - 1).choose 2))) ∧
    (LargeAt 16 → Minimum 15 91 ∧ Minimum 16 91) :=
  ⟨conjunct1, fun c hc => conjunct2 c hc, fun hn c hc => conjunct3 hn c hc,
   fun hn c => conjunct4 hn c, fun hL n hn4 hn0 => conjunct5 hL n hn4 hn0, conjunct6⟩

end Mo363198Proof

theorem OMA.solution : type_of% @OMA.S_mo_363198.main := by
  exact Mo363198Proof.main_proof
