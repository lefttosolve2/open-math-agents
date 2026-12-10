import OMAStatements.S_oeis_a212838


namespace OMA.S_oeis_a212838

open Finset PowerSeries

private def tag (n : ℕ) (x : Fin (n + 1)) : Fin 3 :=
  if x.val = 0 then 0 else if x.val = n then 1 else 2

private theorem qe {n} (x : Fin (n + 1)) : tag n x = 0 ↔ x.val = 0 := by
  unfold tag
  split_ifs <;> omega

private theorem qc {n} (hn : 0 < n) (x : Fin (n + 1)) :
    tag n x = 1 ↔ x.val = n := by
  unfold tag
  split_ifs <;> omega

private def q4 (n : ℕ) (c : Fin 3) : Finset (Fin (n + 1)) :=
  univ.filter fun x => tag n x = c

private theorem qb {n} (hn : 0 < n) (c : Fin 3) :
    (q4 n c).card = if c = 2 then n - 1 else 1 := by
  have low : q4 n 0 = {0} := by
    ext x
    simp [q4, qe]
  have high : q4 n 1 = {Fin.last n} := by
    ext x
    simp [q4, qc hn, Fin.ext_iff]
  have interior : q4 n 2 = (univ.erase 0).erase (Fin.last n) := by
    ext x
    simp only [q4, mem_filter, mem_univ, true_and, mem_erase, ne_eq, Fin.ext_iff,
      Fin.val_last, Fin.val_zero, and_true, tag]
    split_ifs <;> omega
  have last : Fin.last n ≠ 0 := by simpa [Fin.ext_iff] using hn.ne'
  fin_cases c
  · simpa using congrArg card low
  · simpa using congrArg card high
  · simpa [Finset.card_erase_of_mem, last] using congrArg card interior

private def q7 {m : ℕ} (w : Fin m → Fin 3) : Prop :=
  ∀ i j : Fin m, j.val = i.val + 1 →
    ¬ ((w i = 0 ∧ w j = 1) ∨ (w i = 1 ∧ w j = 0))

private instance {m : ℕ} (w : Fin m → Fin 3) : Decidable (q7 w) := by
  unfold q7
  infer_instance

private def q1 (m : ℕ) : Finset (Fin m → Fin 3) :=
  univ.filter q7

private def q3 {m : ℕ} (w : Fin m → Fin 3) : Finset (Fin m) :=
  univ.filter fun i => w i = 2

private theorem qd (m n : ℕ) (hn : 0 < n) :
    ((univ : Finset (Fin m → Fin (n + 1))).filter
      (fun f => ∀ i j : Fin m, j.val = i.val + 1 → ¬ zn n (f i) (f j))).card =
      ∑ w ∈ q1 m, (n - 1) ^ (q3 w).card := by
  let label : (Fin m → Fin (n + 1)) → (Fin m → Fin 3) := fun f i => tag n (f i)
  have valid_filter :
      (univ.filter fun f => label f ∈ q1 m) =
        (univ.filter fun f => ∀ i j : Fin m, j.val = i.val + 1 → ¬ zn n (f i) (f j)) := by
    ext f
    rw [mem_filter, mem_filter]
    simp only [q1, mem_filter, mem_univ, true_and]
    simp only [q7, label, qe, qc hn, zn]
  rw [← valid_filter, ← sum_card_fiberwise_eq_card_filter univ (q1 m) label]
  apply sum_congr rfl
  intro w _
  have fiber : (univ.filter fun f => label f = w) =
      Fintype.piFinset (fun i => q4 n (w i)) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, q4, funext_iff, label]
  rw [fiber, Fintype.card_piFinset]
  simp_rw [qb hn]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const] <;> rfl

private def q6 {m : ℕ} (w : Fin m → Fin 3) : Fin (m + 1) :=
  ⟨(q3 w).card, by
    have h := Finset.card_le_univ (q3 w)
    simpa only [Fintype.card_fin, Nat.lt_succ_iff] using h⟩

private def q5 (j : Fin 6) : ℕ :=
  if j.val = 0 then 2 else if j.val = 1 then 16 else if j.val = 2 then 38 else if j.val = 3 then 32 else if j.val = 4 then 10 else 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem q8 : ∀ j : Fin 6,
    ((q1 5).filter fun w => q6 w = j).card = q5 j := by
  intro j
  fin_cases j <;> decide

private theorem qa (n : ℕ) (hn : 0 < n) :
    a n = 2 + 16 * (n - 1) + 38 * (n - 1) ^ 2 + 32 * (n - 1) ^ 3 + 10 * (n - 1) ^ 4 + (n - 1) ^ 5 := by
  unfold a
  rw [qd 5 n hn]
  calc
    (∑ w ∈ q1 5, (n - 1) ^ (q3 w).card) =
        ∑ j : Fin 6, ∑ w ∈ (q1 5).filter (fun w => q6 w = j),
          (n - 1) ^ j.val := by
      symm
      exact Finset.sum_fiberwise_of_maps_to' (fun _ _ => mem_univ _)
        (fun j : Fin 6 => (n - 1) ^ j.val)
    _ = ∑ j : Fin 6, q5 j * (n - 1) ^ j.val := by
      simp only [sum_const, Nat.nsmul_eq_mul, q8]
    _ = _ := by
      norm_num [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, q5] <;> ring

private def q0 {R : Type*} [Ring R] (x : R) : R :=
  1 + x - 8 * x ^ 2 + 2 * x ^ 3 + 5 * x ^ 4 + x ^ 5

private theorem q9 {R : Type*} [CommRing R] (n : ℕ) (hn : 0 < n) :
    (a n : R) = q0 (n : R) := by
  have h := congrArg (fun k : ℕ => (k : R)) (qa n hn)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [h, q0, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  ring

private theorem recurrence (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4) + 6 * a (n - 5) - a (n - 6) := by
  simp (disch := omega) only [q9, Nat.cast_sub, Nat.cast_one, Nat.cast_ofNat]
  unfold q0
  ring

private def q2 (n : ℕ) : ℚ :=
  if n = 0 then 0 else q0 (n : ℚ)

private theorem generating_function :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 6 =
      X * (2 + 87 * X + 70 * X ^ 2 - 50 * X ^ 3 + 12 * X ^ 4 - X ^ 5) := by
  have hoffset : (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = q2 := by
    funext n
    by_cases hn : n = 0
    · simp [q2, hn]
    · simp [q2, hn, q9 n (by omega : 0 < n)]
  rw [hoffset]
  let A : PowerSeries ℚ := PowerSeries.mk q2
  have hleft : A * (1 - X) ^ 6 =
      A + (- A * X ^ 1 * C 6 + A * X ^ 2 * C 15 - A * X ^ 3 * C 20 + A * X ^ 4 * C 15 - A * X ^ 5 * C 6 + A * X ^ 6) := by
    simp only [map_ofNat]
    ring
  have hright : (X : PowerSeries ℚ) * (2 + 87 * X + 70 * X ^ 2 - 50 * X ^ 3 + 12 * X ^ 4 - X ^ 5) =
      C 2 * X ^ 1 + C 87 * X ^ 2 + C 70 * X ^ 3 - C 50 * X ^ 4 + C 12 * X ^ 5 - X ^ 6 := by
    simp only [map_ofNat]
    ring
  change A * (1 - X) ^ 6 = _
  rw [hleft, hright]
  apply PowerSeries.ext
  intro d
  simp only [map_add, map_sub, map_neg, coeff_mul_C, coeff_mul_X_pow',
    coeff_C, coeff_X_pow, A, coeff_mk]
  by_cases hd : d ≤ 6
  · interval_cases d <;> norm_num [q2, q0]
  · simp (disch := omega) only [q2, if_pos, if_neg, Nat.cast_sub,
      Nat.cast_one, Nat.cast_ofNat]
    unfold q0
    ring

end OMA.S_oeis_a212838

theorem OMA.solution : type_of% @OMA.S_oeis_a212838.main := by
  exact ⟨OMA.S_oeis_a212838.generating_function, OMA.S_oeis_a212838.recurrence⟩
