import OMAStatements.S_mo_43774
import Mathlib

/-!
# Proof of mo-43774

Verifies the 20 representation counts `r 1 .. r 20` for `2x² + y² + z² = n`
(integer and half-integer triples) by converting the triple `Finset.product`
filters into nested `Finset.sum` loops (`rIntFast`, `rHalfFast`) and certifying
each block via `decide +kernel`.
-/

namespace OMA.P_mo_43774

open OMA.S_mo_43774

private def rIntFast (n : ℕ) : ℕ :=
  let s : ℤ := Nat.sqrt n
  ∑ a ∈ Finset.range (2 * Nat.sqrt n + 1),
    let da := 2 * ((a : ℤ) - s) ^ 2
    if (n : ℤ) < da then 0 else
    ∑ b ∈ Finset.range (2 * Nat.sqrt n + 1),
      let db := da + ((b : ℤ) - s) ^ 2
      if (n : ℤ) < db then 0 else
      ∑ c ∈ Finset.range (2 * Nat.sqrt n + 1),
        if db + ((c : ℤ) - s) ^ 2 = (n : ℤ) then 1 else 0

private lemma rInt_eq_fast (n : ℕ) : rInt n = rIntFast n := by
  simp only [rInt, rIntFast, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    have hnn1 : 0 ≤ ((b : ℤ) - ↑(Nat.sqrt n)) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ ((c : ℤ) - ↑(Nat.sqrt n)) ^ 2 := sq_nonneg _
    rw [if_neg (fun h => by linarith)]
  · refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · refine Finset.sum_eq_zero fun c _ => ?_
      have hnn2 : 0 ≤ ((c : ℤ) - ↑(Nat.sqrt n)) ^ 2 := sq_nonneg _
      rw [if_neg (fun h => by linarith)]
    · rfl

private def rHalfFast (n : ℕ) : ℕ :=
  let s : ℤ := Nat.sqrt (4 * n)
  ∑ a ∈ Finset.range (2 * Nat.sqrt (4 * n) + 1),
    let xa := (a : ℤ) - s
    if xa % 2 ≠ 1 ∨ 4 * (n : ℤ) < 2 * xa ^ 2 then 0 else
    ∑ b ∈ Finset.range (2 * Nat.sqrt (4 * n) + 1),
      let xb := (b : ℤ) - s
      if xb % 2 ≠ 1 ∨ 4 * (n : ℤ) < 2 * xa ^ 2 + xb ^ 2 then 0 else
      ∑ c ∈ Finset.range (2 * Nat.sqrt (4 * n) + 1),
        let xc := (c : ℤ) - s
        if xc % 2 = 1 ∧ 2 * xa ^ 2 + xb ^ 2 + xc ^ 2 = 4 * (n : ℤ) then 1 else 0

private lemma rHalf_eq_fast (n : ℕ) : rHalf n = rHalfFast n := by
  simp only [rHalf, rHalfFast, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    have hnn1 : 0 ≤ ((b : ℤ) - ↑(Nat.sqrt (4 * n))) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ ((c : ℤ) - ↑(Nat.sqrt (4 * n))) ^ 2 := sq_nonneg _
    refine if_neg (fun h => ?_)
    rcases ha with h1 | h2
    · exact h1 h.1
    · linarith [h.2.2.2]
  · refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · refine Finset.sum_eq_zero fun c _ => ?_
      have hnn2 : 0 ≤ ((c : ℤ) - ↑(Nat.sqrt (4 * n))) ^ 2 := sq_nonneg _
      refine if_neg (fun h => ?_)
      rcases hb with h1 | h2
      · exact h1 h.2.1
      · linarith [h.2.2.2]
    · refine Finset.sum_congr rfl fun c _ => ?_
      have ha1 : ((a : ℤ) - ↑(Nat.sqrt (4 * n))) % 2 = 1 := by
        by_contra hc; exact ha (Or.inl hc)
      have hb1 : ((b : ℤ) - ↑(Nat.sqrt (4 * n))) % 2 = 1 := by
        by_contra hc; exact hb (Or.inl hc)
      simp only [ha1, hb1, true_and]

private def rFast (n : ℕ) : ℕ := rIntFast n + rHalfFast n

private lemma r_eq_fast (n : ℕ) : r n = rFast n := by
  rw [r, rInt_eq_fast, rHalf_eq_fast, rFast]

private lemma check_1_10 : (List.range 10).map (fun i => rFast (i + 1)) =
    [12, 6, 24, 12, 24, 8, 48, 6, 36, 24] := by decide +kernel

private lemma check_11_15 : (List.range 5).map (fun i => rFast (i + 11)) =
    [24, 24, 72, 0, 48] := by decide +kernel

private lemma check_16_20 : (List.range 5).map (fun i => rFast (i + 16)) =
    [12, 48, 30, 72, 24] := by decide +kernel

theorem main_proof : (List.range 20).map (fun i => r (i + 1)) =
    [12, 6, 24, 12, 24, 8, 48, 6, 36, 24, 24, 24, 72, 0, 48, 12, 48, 30, 72, 24] := by
  simp_rw [r_eq_fast]
  have h10 := check_1_10
  have h15 := check_11_15
  have h20 := check_16_20
  have hsplit : List.range 20 =
      List.range 10 ++ (List.range 5).map (· + 10) ++ (List.range 5).map (· + 15) := by
    decide
  rw [hsplit, List.map_append, List.map_append, List.map_map, List.map_map]
  simp [Function.comp_def, Nat.add_assoc, h10, h15, h20]

end OMA.P_mo_43774

theorem OMA.solution : type_of% @OMA.S_mo_43774.main := OMA.P_mo_43774.main_proof
