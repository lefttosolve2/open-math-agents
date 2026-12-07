import OMAStatements.S_oeis_a212839

/-!
Source: https://oeis.org/A212839 (OEIS Foundation, CC BY-SA 4.0).
R. H. Hardin supplied the sequence and Colin Barker stated both conjectures.
The counting and coefficient arguments adapt @grp06's proof of A212837.
-/

namespace OMA.S_oeis_a212839

open Finset PowerSeries
open scoped BigOperators

-- The tags 0, 1, and 2 denote the low endpoint, high endpoint, and interior.
private def tag (n : ℕ) (x : Fin (n + 1)) : Fin 3 :=
  if x.val = 0 then 0 else if x.val = n then 1 else 2

private theorem tag_low {n : ℕ} (x : Fin (n + 1)) :
    tag n x = 0 ↔ x.val = 0 := by
  unfold tag
  split_ifs <;> simp_all +decide

private theorem tag_high {n : ℕ} (hn : 0 < n) (x : Fin (n + 1)) :
    tag n x = 1 ↔ x.val = n := by
  unfold tag
  split_ifs <;> simp_all +decide
  omega

private def letters (n : ℕ) (c : Fin 3) : Finset (Fin (n + 1)) :=
  univ.filter fun x => tag n x = c

private theorem card_letters {n : ℕ} (hn : 0 < n) (c : Fin 3) :
    (letters n c).card = if c = 2 then n - 1 else 1 := by
  have zeroEq (x : Fin (n + 1)) : x.val = 0 ↔ x = 0 := Fin.val_eq_zero_iff
  have lastEq (x : Fin (n + 1)) : x.val = n ↔ x = Fin.last n := by
    simp only [Fin.ext_iff, Fin.val_last]
  have hl : Fin.last n ≠ (0 : Fin (n + 1)) := by simpa [Fin.ext_iff] using hn.ne'
  have low : letters n 0 = {0} := by ext x; simp [letters, tag_low, zeroEq]
  have high : letters n 1 = {Fin.last n} := by ext x; simp [letters, tag_high hn, lastEq]
  have interior : letters n 2 = (univ.erase 0).erase (Fin.last n) := by
    ext x
    simp only [letters, mem_filter, mem_univ, true_and, mem_erase, and_true]
    unfold tag
    split_ifs <;> simp_all +decide
  fin_cases c <;> simp_all +decide [card_erase_of_mem]

private def validTags {m : ℕ} (w : Fin m → Fin 3) : Prop :=
  ∀ i j : Fin m, j.val = i.val + 1 →
    ¬ ((w i = 0 ∧ w j = 1) ∨ (w i = 1 ∧ w j = 0))

private instance {m : ℕ} (w : Fin m → Fin 3) : Decidable (validTags w) := by
  unfold validTags
  infer_instance

private def validWords (m : ℕ) : Finset (Fin m → Fin 3) :=
  univ.filter validTags

private def interiorSlots {m : ℕ} (w : Fin m → Fin 3) : Finset (Fin m) :=
  univ.filter fun i => w i = 2

private theorem card_words (m n : ℕ) (hn : 0 < n) :
    ((univ : Finset (Fin m → Fin (n + 1))).filter
      (fun f => ∀ i j : Fin m, j.val = i.val + 1 → ¬ zn n (f i) (f j))).card =
      ∑ w ∈ validWords m, (n - 1) ^ (interiorSlots w).card := by
  let label : (Fin m → Fin (n + 1)) → (Fin m → Fin 3) := fun f i => tag n (f i)
  have valid_filter :
      (univ.filter fun f => label f ∈ validWords m) =
        (univ.filter fun f => ∀ i j : Fin m, j.val = i.val + 1 → ¬ zn n (f i) (f j)) := by
    ext f
    rw [mem_filter, mem_filter]
    simp only [validWords, mem_filter, mem_univ, true_and]
    simp only [validTags, label, tag_low, tag_high hn, zn]
  rw [← valid_filter, ← sum_card_fiberwise_eq_card_filter univ (validWords m) label]
  apply sum_congr rfl
  intro w _
  have fiber : (univ.filter fun f => label f = w) =
      Fintype.piFinset (fun i => letters n (w i)) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, letters, funext_iff, label]
  rw [fiber, Fintype.card_piFinset]
  simp_rw [card_letters hn]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rfl

private def interiorNumber {m : ℕ} (w : Fin m → Fin 3) : Fin (m + 1) :=
  ⟨(interiorSlots w).card, by
    have h := Finset.card_le_univ (interiorSlots w)
    simpa only [Fintype.card_fin, Nat.lt_succ_iff] using h⟩

private def populations : Fin 7 → ℕ := ![2, 20, 66, 88, 50, 12, 1]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tag_populations : ∀ j : Fin 7,
    ((validWords 6).filter fun w => interiorNumber w = j).card = populations j := by
  intro j
  fin_cases j <;> decide

private theorem count_shifted (n : ℕ) (hn : 0 < n) :
    a n = 2 + 20 * (n - 1) + 66 * (n - 1) ^ 2 + 88 * (n - 1) ^ 3 + 50 * (n - 1) ^ 4 + 12 * (n - 1) ^ 5 + (n - 1) ^ 6 := by
  unfold a
  rw [card_words 6 n hn]
  calc
    (∑ w ∈ validWords 6, (n - 1) ^ (interiorSlots w).card) =
        ∑ j : Fin 7, ∑ w ∈ (validWords 6).filter (fun w => interiorNumber w = j),
          (n - 1) ^ j.val := by
      symm
      exact Finset.sum_fiberwise_of_maps_to' (fun _ _ => mem_univ _)
        (fun j : Fin 7 => (n - 1) ^ j.val)
    _ = ∑ j : Fin 7, populations j * (n - 1) ^ j.val := by
      simp only [sum_const, Nat.nsmul_eq_mul, tag_populations]
    _ = _ := by
      norm_num [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, populations]
      ring

private def sequencePolynomial {R : Type*} [Ring R] (x : R) : R :=
  - 1 + 6 * x - 3 * x ^ 2 - 12 * x ^ 3 + 5 * x ^ 4 + 6 * x ^ 5 + x ^ 6

private theorem cast_count {R : Type*} [CommRing R] (n : ℕ) (hn : 0 < n) :
    (a n : R) = sequencePolynomial (n : R) := by
  have h := congrArg (fun k : ℕ => (k : R)) (count_shifted n hn)
  push_cast [Nat.cast_sub hn] at h
  rw [h, sequencePolynomial]
  ring

private theorem generating_function :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 7 =
      X * (2 + 225 * X + 627 * X ^ 2 - 130 * X ^ 3 - 12 * X ^ 4 + 9 * X ^ 5 - X ^ 6) := by
  let A : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℚ))
  have hleft : A * (1 - X) ^ 7 =
      A + (- A * X ^ 1 * C 7 + A * X ^ 2 * C 21 - A * X ^ 3 * C 35 + A * X ^ 4 * C 35 - A * X ^ 5 * C 21 + A * X ^ 6 * C 7 - A * X ^ 7) := by
    simp only [map_ofNat]
    ring
  have hright : (X : PowerSeries ℚ) * (2 + 225 * X + 627 * X ^ 2 - 130 * X ^ 3 - 12 * X ^ 4 + 9 * X ^ 5 - X ^ 6) =
      C 2 * X ^ 1 + C 225 * X ^ 2 + C 627 * X ^ 3 - C 130 * X ^ 4 - C 12 * X ^ 5 + C 9 * X ^ 6 - X ^ 7 := by
    simp only [map_ofNat]
    ring
  change A * (1 - X) ^ 7 = _
  rw [hleft, hright]
  apply PowerSeries.ext
  intro d
  simp only [map_add, map_sub, map_neg, coeff_mul_C, coeff_mul_X_pow',
    coeff_C, coeff_X_pow, A, coeff_mk]
  by_cases hd : d ≤ 7
  · interval_cases d <;> norm_num [cast_count, sequencePolynomial]
  · simp (disch := omega) only [cast_count, if_pos, if_neg, Nat.cast_sub,
      Nat.cast_one, Nat.cast_ofNat]
    unfold sequencePolynomial
    ring

end OMA.S_oeis_a212839

open OMA.S_oeis_a212839

theorem OMA.solution : type_of% @OMA.S_oeis_a212839.main := by
  refine ⟨generating_function, ?_⟩
  intro n hn
  simp (disch := omega) only [cast_count, Nat.cast_sub, Nat.cast_one, Nat.cast_ofNat]
  unfold sequencePolynomial
  ring
