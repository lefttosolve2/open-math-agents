import OMAReductions.R_oeis_a351064_R1
import Mathlib.Tactic

namespace OMA.P_oeis_a351064_R1_H1

open OMA.S_oeis_a351064

private def powVal (e b : ℕ) : ℕ := if b = 0 then 0 else b ^ e
private def cntVal (b : ℕ) : ℕ := if b = 0 then 0 else 1

private def b2s : List ℕ := [0, 2, 3, 4, 5, 6, 7, 8]
private def b3s : List ℕ := [0, 2, 3, 4]
private def b4s : List ℕ := [0, 2]
private def b5s : List ℕ := [0, 2]
private def b6s : List ℕ := [0, 2]

private def tupleSum (b2 b3 b4 b5 b6 : ℕ) : ℕ :=
  powVal 2 b2 + powVal 3 b3 + powVal 4 b4 + powVal 5 b5 + powVal 6 b6

private def tupleCnt (b2 b3 b4 b5 b6 : ℕ) : ℕ :=
  cntVal b2 + cntVal b3 + cntVal b4 + cntVal b5 + cntVal b6

private def tupleValid (b2 b3 b4 b5 b6 : ℕ) : Bool :=
  (decide (b2 = 0) || decide (2 ≤ b2)) &&
  (decide (b3 = 0) || decide (2 ≤ b3)) &&
  (decide (b4 = 0) || decide (2 ≤ b4)) &&
  (decide (b5 = 0) || decide (2 ≤ b5)) &&
  (decide (b6 = 0) || decide (2 ≤ b6))

private lemma hasRep_of_tuple {n m b2 b3 b4 b5 b6 : ℕ}
    (hval : tupleValid b2 b3 b4 b5 b6 = true)
    (hle : tupleSum b2 b3 b4 b5 b6 ≤ n)
    (hm : tupleCnt b2 b3 b4 b5 b6 + (n - tupleSum b2 b3 b4 b5 b6) = m) :
    HasRepresentation n m := by
  simp only [tupleValid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hval
  obtain ⟨⟨⟨⟨hb2, hb3⟩, hb4⟩, hb5⟩, hb6⟩ := hval
  let baseFn : ℕ → ℕ := fun e =>
    if e = 2 then b2 else if e = 3 then b3 else if e = 4 then b4
    else if e = 5 then b5 else if e = 6 then b6 else 1
  let big : Finset ℕ := ({2, 3, 4, 5, 6} : Finset ℕ).filter (fun e => baseFn e ≠ 0)
  let ones : Finset ℕ := Finset.Ico 7 (7 + (n - tupleSum b2 b3 b4 b5 b6))
  have hdisj : Disjoint big ones := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [big, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at he1
    simp only [ones, Finset.mem_Ico] at he2
    omega
  have hbig_card : big.card = tupleCnt b2 b3 b4 b5 b6 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have h1 : ∑ x ∈ ({2, 3, 4, 5, 6} : Finset ℕ), (if baseFn x ≠ 0 then 1 else 0) =
        ∑ x ∈ ({2, 3, 4, 5, 6} : Finset ℕ), cntVal (baseFn x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold cntVal; split_ifs <;> omega
    rw [h1]
    simp [tupleCnt, baseFn]
    ring
  have hbig_sum : ∑ e ∈ big, baseFn e ^ e = tupleSum b2 b3 b4 b5 b6 := by
    rw [Finset.sum_filter]
    have h1 : ∑ x ∈ ({2, 3, 4, 5, 6} : Finset ℕ), (if baseFn x ≠ 0 then baseFn x ^ x else 0) =
        ∑ x ∈ ({2, 3, 4, 5, 6} : Finset ℕ), powVal x (baseFn x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold powVal; split_ifs <;> omega
    rw [h1]
    simp [tupleSum, baseFn]
    ring
  refine ⟨big ∪ ones, baseFn, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hbig_card, Nat.card_Ico]
    omega
  · intro e he
    rw [Finset.mem_union] at he
    rcases he with he1 | he2
    · simp only [big, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at he1
      rcases he1 with ⟨rfl | rfl | rfl | rfl | rfl, hne⟩
      all_goals (simp only [baseFn] at hne ⊢; omega)
    · simp only [ones, Finset.mem_Ico] at he2
      have : baseFn e = 1 := by simp only [baseFn]; split_ifs <;> omega
      rw [this]; omega
  · rw [Finset.sum_union hdisj, hbig_sum]
    have hones_sum : ∑ e ∈ ones, baseFn e ^ e = n - tupleSum b2 b3 b4 b5 b6 := by
      have : ∀ e ∈ ones, baseFn e ^ e = 1 := by
        intro e he
        simp only [ones, Finset.mem_Ico] at he
        have : baseFn e = 1 := by simp only [baseFn]; split_ifs <;> omega
        rw [this, one_pow]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
      omega
    rw [hones_sum]
    omega

private lemma tuple_of_hasRep {n m : ℕ} (hn : n ≤ 71) (h : HasRepresentation n m) :
    ∃ b2 ∈ b2s, ∃ b3 ∈ b3s, ∃ b4 ∈ b4s, ∃ b5 ∈ b5s, ∃ b6 ∈ b6s,
      tupleSum b2 b3 b4 b5 b6 ≤ n ∧ tupleCnt b2 b3 b4 b5 b6 + (n - tupleSum b2 b3 b4 b5 b6) = m := by
  obtain ⟨exps, base, hcard, hcond, hsum⟩ := h
  let big := exps.filter (fun e => 2 ≤ base e)
  let ones := exps.filter (fun e => ¬ 2 ≤ base e)
  have hbig_sub : big ⊆ ({2, 3, 4, 5, 6} : Finset ℕ) := by
    intro e he
    simp only [big, Finset.mem_filter] at he
    obtain ⟨he_mem, hb2⟩ := he
    have he2 : 2 ≤ e := (hcond e he_mem).1
    have hpow_le : base e ^ e ≤ n := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun x => base x ^ x) (fun x _ => Nat.zero_le _) he_mem
    have h2e : 2 ^ e ≤ 71 := le_trans (Nat.pow_le_pow_left hb2 e) (le_trans hpow_le hn)
    have he_le : e ≤ 6 := by
      by_contra hgt
      have h7 : 2 ^ 7 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  let b (e : ℕ) : ℕ := if e ∈ big then base e else 0
  have hb_bound : ∀ e ∈ ({2, 3, 4, 5, 6} : Finset ℕ),
      b e = 0 ∨ (2 ≤ b e ∧ b e ^ e ≤ 71) := by
    intro e _
    dsimp [b]
    split_ifs with he
    · right
      have he' := he
      simp only [big, Finset.mem_filter] at he'
      have hpow_le : base e ^ e ≤ n := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun x => base x ^ x) (fun x _ => Nat.zero_le _) he'.1
      exact ⟨he'.2, le_trans hpow_le hn⟩
    · left; rfl
  have hb2_mem : b 2 ∈ b2s := by
    rcases hb_bound 2 (by simp) with h0 | ⟨h2, hle⟩
    · simp [b2s, h0]
    · have : b 2 ≤ 8 := by nlinarith
      interval_cases (b 2) <;> simp [b2s]
  have hb3_mem : b 3 ∈ b3s := by
    rcases hb_bound 3 (by simp) with h0 | ⟨h2, hle⟩
    · simp [b3s, h0]
    · have : b 3 ≤ 4 := by
        by_contra hgt
        have : 5 ^ 3 ≤ b 3 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
      interval_cases (b 3) <;> simp [b3s]
  have hb4_mem : b 4 ∈ b4s := by
    rcases hb_bound 4 (by simp) with h0 | ⟨h2, hle⟩
    · simp [b4s, h0]
    · have : b 4 ≤ 2 := by
        by_contra hgt
        have : 3 ^ 4 ≤ b 4 ^ 4 := Nat.pow_le_pow_left (by omega) 4
        omega
      interval_cases (b 4) <;> simp [b4s]
  have hb5_mem : b 5 ∈ b5s := by
    rcases hb_bound 5 (by simp) with h0 | ⟨h2, hle⟩
    · simp [b5s, h0]
    · have : b 5 ≤ 2 := by
        by_contra hgt
        have : 3 ^ 5 ≤ b 5 ^ 5 := Nat.pow_le_pow_left (by omega) 5
        omega
      interval_cases (b 5) <;> simp [b5s]
  have hb6_mem : b 6 ∈ b6s := by
    rcases hb_bound 6 (by simp) with h0 | ⟨h2, hle⟩
    · simp [b6s, h0]
    · have : b 6 ≤ 2 := by
        by_contra hgt
        have : 3 ^ 6 ≤ b 6 ^ 6 := Nat.pow_le_pow_left (by omega) 6
        omega
      interval_cases (b 6) <;> simp [b6s]
  have hbig_sum : ∑ e ∈ big, base e ^ e = tupleSum (b 2) (b 3) (b 4) (b 5) (b 6) := by
    have h1 : ∑ e ∈ big, base e ^ e = ∑ e ∈ ({2, 3, 4, 5, 6} : Finset ℕ), powVal e (b e) := by
      rw [← Finset.sum_subset hbig_sub]
      · refine Finset.sum_congr rfl fun e he => ?_
        have hpos : base e ≠ 0 := by
          have := (Finset.mem_filter.mp he).2; omega
        simp [powVal, b, he, hpos]
      · intro e _ he
        simp [powVal, b, he]
    rw [h1]
    simp [tupleSum]
    ring
  have hbig_cnt : big.card = tupleCnt (b 2) (b 3) (b 4) (b 5) (b 6) := by
    have h1 : big.card = ∑ e ∈ ({2, 3, 4, 5, 6} : Finset ℕ), cntVal (b e) := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_subset hbig_sub]
      · refine Finset.sum_congr rfl fun e he => ?_
        have hpos : base e ≠ 0 := by
          have := (Finset.mem_filter.mp he).2; omega
        simp [cntVal, b, he, hpos]
      · intro e _ he
        simp [cntVal, b, he]
    rw [h1]
    simp [tupleCnt]
    ring
  have hones_sum : ∑ e ∈ ones, base e ^ e = ones.card := by
    have : ∀ e ∈ ones, base e ^ e = 1 := by
      intro e he
      simp only [ones, Finset.mem_filter] at he
      have hpos := (hcond e he.1).2
      have h1 : base e = 1 := by omega
      rw [h1, one_pow]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
  have hsplit_sum : (∑ e ∈ big, base e ^ e) + (∑ e ∈ ones, base e ^ e) = n := by
    rw [← hsum]
    exact Finset.sum_filter_add_sum_filter_not exps (fun e => 2 ≤ base e) (fun e => base e ^ e)
  have hsplit_card : big.card + ones.card = m := by
    rw [← hcard]
    have h := Finset.sum_filter_add_sum_filter_not exps (fun e => 2 ≤ base e) (fun _ => (1 : ℕ))
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const, smul_eq_mul, mul_one] at h
    exact h
  refine ⟨b 2, hb2_mem, b 3, hb3_mem, b 4, hb4_mem, b 5, hb5_mem, b 6, hb6_mem, ?_, ?_⟩
  · omega
  · omega

private def excList : List ℕ := [15, 23, 55, 62, 71]

private def anyTuple (p : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  b2s.any fun b2 => b3s.any fun b3 => b4s.any fun b4 => b5s.any fun b5 => b6s.any fun b6 =>
    p b2 b3 b4 b5 b6

private def allTuple (p : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  b2s.all fun b2 => b3s.all fun b3 => b4s.all fun b4 => b5s.all fun b5 => b6s.all fun b6 =>
    p b2 b3 b4 b5 b6

private def checkFive : Bool :=
  excList.all fun n =>
    anyTuple (fun b2 b3 b4 b5 b6 =>
      tupleValid b2 b3 b4 b5 b6 && decide (tupleSum b2 b3 b4 b5 b6 ≤ n) &&
      decide (tupleCnt b2 b3 b4 b5 b6 + (n - tupleSum b2 b3 b4 b5 b6) = 5)) &&
    allTuple (fun b2 b3 b4 b5 b6 =>
      decide (n < tupleSum b2 b3 b4 b5 b6) ||
      decide (5 ≤ tupleCnt b2 b3 b4 b5 b6 + (n - tupleSum b2 b3 b4 b5 b6)))

private def checkOther : Bool :=
  (List.range 72).all fun n =>
    decide (n = 0) || excList.contains n ||
      anyTuple (fun b2 b3 b4 b5 b6 =>
        tupleValid b2 b3 b4 b5 b6 && decide (tupleSum b2 b3 b4 b5 b6 ≤ n) &&
        decide (tupleCnt b2 b3 b4 b5 b6 + (n - tupleSum b2 b3 b4 b5 b6) < 5))

set_option maxRecDepth 4000 in
private lemma checkFive_eq : checkFive = true := by rfl

set_option maxRecDepth 4000 in
private lemma checkOther_eq : checkOther = true := by rfl

end OMA.P_oeis_a351064_R1_H1

theorem OMA.solution : OMA.R_oeis_a351064_R1.H1 := by
  intro n hpos hle
  by_cases hmem : n ∈ ({15, 23, 55, 62, 71} : Finset ℕ)
  · constructor
    · intro _; exact hmem
    · intro _
      have hlist : n ∈ OMA.P_oeis_a351064_R1_H1.excList := by
        simp [OMA.P_oeis_a351064_R1_H1.excList] at hmem ⊢; exact hmem
      have hchk := OMA.P_oeis_a351064_R1_H1.checkFive_eq
      unfold OMA.P_oeis_a351064_R1_H1.checkFive OMA.P_oeis_a351064_R1_H1.anyTuple
        OMA.P_oeis_a351064_R1_H1.allTuple at hchk
      rw [List.all_eq_true] at hchk
      have h1 := hchk n hlist
      simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
        Bool.or_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨b2, _, b3, _, b4, _, b5, _, b6, _, ⟨hval, hsum⟩, hm5⟩, hmin⟩ := h1
      refine ⟨OMA.P_oeis_a351064_R1_H1.hasRep_of_tuple hval hsum hm5, ?_⟩
      intro m hm hrep
      obtain ⟨b2', hb2', b3', hb3', b4', hb4', b5', hb5', b6', hb6', hsum', hm'⟩ :=
        OMA.P_oeis_a351064_R1_H1.tuple_of_hasRep hle hrep
      rcases hmin b2' hb2' b3' hb3' b4' hb4' b5' hb5' b6' hb6' with hgt | hge5
      · omega
      · omega
  · constructor
    · intro ⟨_, hno⟩
      exfalso
      have hnotlist : n ∉ OMA.P_oeis_a351064_R1_H1.excList := by
        simp [OMA.P_oeis_a351064_R1_H1.excList] at hmem ⊢; exact hmem
      have hchk := OMA.P_oeis_a351064_R1_H1.checkOther_eq
      unfold OMA.P_oeis_a351064_R1_H1.checkOther OMA.P_oeis_a351064_R1_H1.anyTuple at hchk
      rw [List.all_eq_true] at hchk
      have h1 := hchk n (List.mem_range.mpr (by omega))
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem,
        List.any_eq_true, Bool.and_eq_true] at h1
      rcases h1 with (h0 | hlin) | ⟨b2, _, b3, _, b4, _, b5, _, b6, _, ⟨hval, hsum⟩, hlt5⟩
      · omega
      · exact absurd hlin hnotlist
      · exact hno _ hlt5 (OMA.P_oeis_a351064_R1_H1.hasRep_of_tuple hval hsum rfl)
    · intro hm; exact absurd hm hmem
