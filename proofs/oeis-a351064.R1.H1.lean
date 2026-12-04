import OMAReductions.R_oeis_a351064_R1

open scoped BigOperators
open OMA.S_oeis_a351064

namespace OMA_oeis_a351064_R1_H1

private def bs2 : List ℕ := [0, 2, 3, 4, 5, 6, 7, 8]
private def bs3 : List ℕ := [0, 2, 3, 4]
private def bs4 : List ℕ := [0, 2]
private def bs5 : List ℕ := [0, 2]
private def bs6 : List ℕ := [0, 2]

private def cnt (b : ℕ) : ℕ := if b = 0 then 0 else 1

private def hasRepFast (n m : ℕ) : Bool :=
  bs2.any fun b2 =>
    let v2 := b2 * b2
    v2 ≤ n &&
    bs3.any fun b3 =>
      let v23 := v2 + b3 * b3 * b3
      v23 ≤ n &&
      bs4.any fun b4 =>
        let v234 := v23 + b4 * b4 * b4 * b4
        v234 ≤ n &&
        bs5.any fun b5 =>
          let v2345 := v234 + b5 * b5 * b5 * b5 * b5
          v2345 ≤ n &&
          bs6.any fun b6 =>
            let s := v2345 + b6 * b6 * b6 * b6 * b6 * b6
            let k := cnt b2 + cnt b3 + cnt b4 + cnt b5 + cnt b6
            k ≤ m && s + (m - k) == n

private def checkOne (n : ℕ) : Bool :=
  let lhs := hasRepFast n 5 &&
    !hasRepFast n 0 && !hasRepFast n 1 && !hasRepFast n 2 && !hasRepFast n 3 && !hasRepFast n 4
  let rhs := n == 15 || n == 23 || n == 55 || n == 62 || n == 71
  lhs == rhs

private def checkAll : ℕ → Bool
  | 0 => true
  | k + 1 => checkOne (k + 1) && checkAll k

private lemma checkAll_71 : checkAll 71 = true := by
  decide +kernel

private lemma checkOne_of_checkAll : ∀ k n : ℕ, checkAll k = true → 0 < n → n ≤ k → checkOne n = true
  | 0, _, _, hn, hle => by omega
  | k + 1, n, hall, hn, hle => by
    simp only [checkAll, Bool.and_eq_true] at hall
    by_cases h : n = k + 1
    · subst h; exact hall.1
    · exact checkOne_of_checkAll k n hall.2 hn (by omega)

private def onesFinset : ℕ → Finset ℕ
  | 0 => ∅
  | r + 1 => insert (7 + r) (onesFinset r)

private lemma mem_onesFinset : ∀ r e : ℕ, e ∈ onesFinset r → 7 ≤ e ∧ e < 7 + r
  | 0, _, h => by simp [onesFinset] at h
  | r + 1, e, h => by
    simp only [onesFinset, Finset.mem_insert] at h
    rcases h with rfl | h
    · omega
    · have := mem_onesFinset r e h
      omega

private lemma card_onesFinset : ∀ r : ℕ, (onesFinset r).card = r
  | 0 => rfl
  | r + 1 => by
    have hnot : 7 + r ∉ onesFinset r := fun h => by
      have := mem_onesFinset r (7 + r) h
      omega
    simp [onesFinset, hnot, card_onesFinset r]

private lemma exp_lt_seven {b e : ℕ} (hb : 2 ≤ b) (hle : b ^ e ≤ 71) : e < 7 := by
  by_contra h
  have h7 : 7 ≤ e := by omega
  have h1 : 2 ^ 7 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) h7
  have h2 : 2 ^ e ≤ b ^ e := Nat.pow_le_pow_left hb e
  omega

private lemma hasRepFast_of_hasRepresentation {n m : ℕ} (hn : n ≤ 71) (hrep : HasRepresentation n m) :
    hasRepFast n m = true := by
  classical
  rcases hrep with ⟨exponents, base, hcard, hvalid, hsum⟩
  let big := exponents.filter (fun e => 2 ≤ base e)
  let ones := exponents.filter (fun e => ¬ (2 ≤ base e))
  have hcard_split : big.card + ones.card = m := by
    have h1 := Finset.sum_filter_add_sum_filter_not exponents (fun e => 2 ≤ base e) (fun _ => (1 : ℕ))
    simpa [big, ones, hcard] using h1
  have hsum_split : (∑ e ∈ big, base e ^ e) + (∑ e ∈ ones, base e ^ e) = n := by
    rw [← hsum]
    exact Finset.sum_filter_add_sum_filter_not exponents (fun e => 2 ≤ base e) (fun e => base e ^ e)
  have hones_sum : (∑ e ∈ ones, base e ^ e) = ones.card := by
    have h1 : ∀ e ∈ ones, base e ^ e = 1 := by
      intro e he
      simp only [ones, Finset.mem_filter] at he
      have hv := (hvalid e he.1).2
      have hbe : base e = 1 := by omega
      simp [hbe]
    rw [Finset.sum_congr rfl h1]
    simp
  have hbig_le : ∀ e ∈ big, base e ^ e ≤ 71 := by
    intro e he
    have h1 : base e ^ e + ∑ x ∈ big.erase e, base x ^ x = ∑ x ∈ big, base x ^ x :=
      Finset.add_sum_erase big (fun x => base x ^ x) he
    omega
  have hbig_sub : big ⊆ ({2, 3, 4, 5, 6} : Finset ℕ) := by
    intro e he
    simp only [big, Finset.mem_filter] at he
    have h2e : 2 ≤ e := (hvalid e he.1).1
    have he7 : e < 7 := exp_lt_seven he.2 (hbig_le e (by simp [big, he.1, he.2]))
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  let b : ℕ → ℕ := fun e => if e ∈ big then base e else 0
  have hb_ne_zero : ∀ e ∈ big, b e ≠ 0 := by
    intro e he
    simp only [b, if_pos he]
    simp only [big, Finset.mem_filter] at he
    omega
  have hcnt_eq : ∀ e, cnt (b e) = if e ∈ big then 1 else 0 := by
    intro e
    by_cases he : e ∈ big
    · have hne := hb_ne_zero e he
      simp [cnt, hne, he]
    · simp [cnt, b, he]
  have hbig_card : big.card = cnt (b 2) + cnt (b 3) + cnt (b 4) + cnt (b 5) + cnt (b 6) := by
    have h1 : big.card = ∑ e ∈ ({2, 3, 4, 5, 6} : Finset ℕ), (if e ∈ big then 1 else 0) := by
      rw [← Finset.sum_filter]
      have hf : ({2, 3, 4, 5, 6} : Finset ℕ).filter (· ∈ big) = big := by
        ext e
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun h => hbig_sub h
      rw [hf]
      simp
    rw [h1]
    simp only [← hcnt_eq]
    simp [Finset.sum_insert, Finset.sum_singleton]
    omega
  have hbig_sum : (∑ e ∈ big, base e ^ e) =
      b 2 * b 2 + b 3 * b 3 * b 3 + b 4 * b 4 * b 4 * b 4 +
      b 5 * b 5 * b 5 * b 5 * b 5 + b 6 * b 6 * b 6 * b 6 * b 6 * b 6 := by
    have h1 : (∑ e ∈ big, base e ^ e) = ∑ e ∈ ({2, 3, 4, 5, 6} : Finset ℕ), b e ^ e := by
      rw [← Finset.sum_subset hbig_sub]
      · refine Finset.sum_congr rfl ?_
        intro e he
        simp [b, he]
      · intro e he hnot
        have h2e : 2 ≤ e := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          omega
        simp only [b, if_neg hnot]
        exact Nat.zero_pow (by omega)
    rw [h1]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have hp2 : b 2 ^ 2 = b 2 * b 2 := by simp [pow_succ]
    have hp3 : b 3 ^ 3 = b 3 * b 3 * b 3 := by simp [pow_succ]
    have hp4 : b 4 ^ 4 = b 4 * b 4 * b 4 * b 4 := by simp [pow_succ]
    have hp5 : b 5 ^ 5 = b 5 * b 5 * b 5 * b 5 * b 5 := by simp [pow_succ]
    have hp6 : b 6 ^ 6 = b 6 * b 6 * b 6 * b 6 * b 6 * b 6 := by simp [pow_succ]
    rw [hp2, hp3, hp4, hp5, hp6]
    omega
  have hb2 : b 2 ∈ bs2 := by
    by_cases h : 2 ∈ big
    · have hle := hbig_le 2 h
      have hge : 2 ≤ base 2 := (Finset.mem_filter.mp h).2
      have hlt : base 2 ≤ 8 := by
        by_contra hc
        have h9 : 9 ≤ base 2 := by omega
        have : 9 ^ 2 ≤ base 2 ^ 2 := Nat.pow_le_pow_left h9 2
        omega
      simp only [b, if_pos h, bs2, List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp [b, h, bs2]
  have hb3 : b 3 ∈ bs3 := by
    by_cases h : 3 ∈ big
    · have hle := hbig_le 3 h
      have hge : 2 ≤ base 3 := (Finset.mem_filter.mp h).2
      have hlt : base 3 ≤ 4 := by
        by_contra hc
        have h5 : 5 ≤ base 3 := by omega
        have : 5 ^ 3 ≤ base 3 ^ 3 := Nat.pow_le_pow_left h5 3
        omega
      simp only [b, if_pos h, bs3, List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp [b, h, bs3]
  have hb4 : b 4 ∈ bs4 := by
    by_cases h : 4 ∈ big
    · have hle := hbig_le 4 h
      have hge : 2 ≤ base 4 := (Finset.mem_filter.mp h).2
      have hlt : base 4 ≤ 2 := by
        by_contra hc
        have h3 : 3 ≤ base 4 := by omega
        have : 3 ^ 4 ≤ base 4 ^ 4 := Nat.pow_le_pow_left h3 4
        omega
      simp only [b, if_pos h, bs4, List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp [b, h, bs4]
  have hb5 : b 5 ∈ bs5 := by
    by_cases h : 5 ∈ big
    · have hle := hbig_le 5 h
      have hge : 2 ≤ base 5 := (Finset.mem_filter.mp h).2
      have hlt : base 5 ≤ 2 := by
        by_contra hc
        have h3 : 3 ≤ base 5 := by omega
        have : 3 ^ 5 ≤ base 5 ^ 5 := Nat.pow_le_pow_left h3 5
        omega
      simp only [b, if_pos h, bs5, List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp [b, h, bs5]
  have hb6 : b 6 ∈ bs6 := by
    by_cases h : 6 ∈ big
    · have hle := hbig_le 6 h
      have hge : 2 ≤ base 6 := (Finset.mem_filter.mp h).2
      have hlt : base 6 ≤ 2 := by
        by_contra hc
        have h3 : 3 ≤ base 6 := by omega
        have : 3 ^ 6 ≤ base 6 ^ 6 := Nat.pow_le_pow_left h3 6
        omega
      simp only [b, if_pos h, bs6, List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp [b, h, bs6]
  unfold hasRepFast
  rw [List.any_eq_true]
  refine ⟨b 2, hb2, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
  refine ⟨by omega, b 3, hb3, by omega, b 4, hb4, by omega, b 5, hb5, by omega, b 6, hb6, ?_, ?_⟩
  · omega
  · omega

private lemma hasRepresentation_of_hasRepFast {n m : ℕ} (h : hasRepFast n m = true) :
    HasRepresentation n m := by
  unfold hasRepFast at h
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨b2, _, _, b3, _, _, b4, _, _, b5, _, _, b6, _, hk, hs⟩
  let base : ℕ → ℕ := fun e =>
    if e = 2 then b2
    else if e = 3 then b3
    else if e = 4 then b4
    else if e = 5 then b5
    else if e = 6 then b6
    else 1
  let k := cnt b2 + cnt b3 + cnt b4 + cnt b5 + cnt b6
  let big : Finset ℕ := ({2, 3, 4, 5, 6} : Finset ℕ).filter (fun e => base e ≠ 0)
  let ones : Finset ℕ := onesFinset (m - k)
  have hdisj : Disjoint big ones := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [big, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at he1
    have := mem_onesFinset (m - k) e he2
    omega
  have hbig_card : big.card = k := by
    have h1 : big.card = ∑ e ∈ ({2, 3, 4, 5, 6} : Finset ℕ), (if base e ≠ 0 then 1 else 0) := by
      rw [← Finset.sum_filter]
      simp [big]
    rw [h1]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
    simp only [base, cnt, k, Nat.reduceEqDiff, ↓reduceIte, ne_eq, ite_not]
    omega
  have hbig_sum : (∑ e ∈ big, base e ^ e) =
      b2 * b2 + b3 * b3 * b3 + b4 * b4 * b4 * b4 +
      b5 * b5 * b5 * b5 * b5 + b6 * b6 * b6 * b6 * b6 * b6 := by
    have h1 : (∑ e ∈ big, base e ^ e) = ∑ e ∈ ({2, 3, 4, 5, 6} : Finset ℕ), base e ^ e := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro e he hnot
      simp only [big, Finset.mem_filter, not_and, not_not] at hnot
      have h0 : base e = 0 := hnot he
      have h2e : 2 ≤ e := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        omega
      rw [h0]
      exact Nat.zero_pow (by omega)
    rw [h1]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
    simp only [base, Nat.reduceEqDiff, ↓reduceIte]
    have hp2 : b2 ^ 2 = b2 * b2 := by simp [pow_succ]
    have hp3 : b3 ^ 3 = b3 * b3 * b3 := by simp [pow_succ]
    have hp4 : b4 ^ 4 = b4 * b4 * b4 * b4 := by simp [pow_succ]
    have hp5 : b5 ^ 5 = b5 * b5 * b5 * b5 * b5 := by simp [pow_succ]
    have hp6 : b6 ^ 6 = b6 * b6 * b6 * b6 * b6 * b6 := by simp [pow_succ]
    rw [hp2, hp3, hp4, hp5, hp6]
    omega
  have hones_sum : (∑ e ∈ ones, base e ^ e) = m - k := by
    have h1 : ∀ e ∈ ones, base e ^ e = 1 := by
      intro e he
      have h7 := (mem_onesFinset (m - k) e he).1
      have hbe : base e = 1 := by
        simp only [base]
        split_ifs <;> omega
      simp [hbe]
    rw [Finset.sum_congr rfl h1]
    simp [ones, card_onesFinset]
  refine ⟨big ∪ ones, base, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hbig_card, card_onesFinset]
    omega
  · intro e he
    rw [Finset.mem_union] at he
    rcases he with he | he
    · simp only [big, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at he
      exact ⟨by omega, by omega⟩
    · have h7 := (mem_onesFinset (m - k) e he).1
      have hbe : base e = 1 := by
        simp only [base]
        split_ifs <;> omega
      omega
  · rw [Finset.sum_union hdisj, hbig_sum, hones_sum]
    omega

private lemma hasRepresentation_iff_fast {n m : ℕ} (hn : n ≤ 71) :
    HasRepresentation n m ↔ hasRepFast n m = true :=
  ⟨hasRepFast_of_hasRepresentation hn, hasRepresentation_of_hasRepFast⟩

end OMA_oeis_a351064_R1_H1

theorem OMA.solution : OMA.R_oeis_a351064_R1.H1 := by
  intro n hn hle
  have hchk := OMA_oeis_a351064_R1_H1.checkOne_of_checkAll 71 n
    OMA_oeis_a351064_R1_H1.checkAll_71 hn hle
  simp only [OMA_oeis_a351064_R1_H1.checkOne, beq_iff_eq] at hchk
  have hlhs : (OMA.S_oeis_a351064.HasRepresentation n 5 ∧
      ∀ m : ℕ, m < 5 → ¬ OMA.S_oeis_a351064.HasRepresentation n m) ↔
      (OMA_oeis_a351064_R1_H1.hasRepFast n 5 &&
        !OMA_oeis_a351064_R1_H1.hasRepFast n 0 &&
        !OMA_oeis_a351064_R1_H1.hasRepFast n 1 &&
        !OMA_oeis_a351064_R1_H1.hasRepFast n 2 &&
        !OMA_oeis_a351064_R1_H1.hasRepFast n 3 &&
        !OMA_oeis_a351064_R1_H1.hasRepFast n 4) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true',
      OMA_oeis_a351064_R1_H1.hasRepresentation_iff_fast hle]
    constructor
    · rintro ⟨h5, hlt⟩
      refine ⟨⟨⟨⟨⟨h5, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      all_goals
        cases hf : OMA_oeis_a351064_R1_H1.hasRepFast n _
        · rfl
        · exfalso; exact hlt _ (by omega) hf
    · rintro ⟨⟨⟨⟨⟨h5, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩
      refine ⟨h5, ?_⟩
      intro m hm hrep
      have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp_all
  have hrhs : n ∈ ({15, 23, 55, 62, 71} : Finset ℕ) ↔
      (n == 15 || n == 23 || n == 55 || n == 62 || n == 71) = true := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true, beq_iff_eq]
    tauto
  rw [hlhs, hrhs, hchk]
