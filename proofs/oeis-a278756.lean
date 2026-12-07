import OMAStatements.S_oeis_a278756
import Mathlib

namespace OMA.S_oeis_a278756

open PowerSeries

def E (m : ℤ) (i j : ℤ) : Bool :=
  if (j = 0 ∧ -m ≤ i ∧ i ≤ m) ∨ (i = 0 ∧ -m ≤ j ∧ j ≤ m) ∨ (-1 ≤ i ∧ i ≤ 1 ∧ -1 ≤ j ∧ j ≤ 1)
  then true else false

def O (m : ℤ) (i j : ℤ) : Bool :=
  if (-1 ≤ i ∧ i ≤ 1 ∧ -m ≤ j ∧ j ≤ m) ∨ (-1 ≤ j ∧ j ≤ 1 ∧ -m ≤ i ∧ i ≤ m) ∨
    (j = 0 ∧ (i = m + 1 ∨ i = -m - 1)) ∨ (i = 0 ∧ (j = m + 1 ∨ j = -m - 1))
  then false else true

lemma cls (m i : ℤ) (hm : 2 ≤ m) :
    i ≤ -m-3 ∨ i = -m-2 ∨ i = -m-1 ∨ i = -m ∨ (-m+1 ≤ i ∧ i ≤ -2) ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨
    (2 ≤ i ∧ i ≤ m-1) ∨ i = m ∨ i = m+1 ∨ i = m+2 ∨ m+3 ≤ i := by omega

lemma stepEO (m : ℤ) (hm : 2 ≤ m) (i j : ℤ) :
    (65 : ℕ).testBit ((E m i j).toNat + 2 * ((E m (i + 1) j).toNat +
      (E m (i - 1) j).toNat + (E m i (j + 1)).toNat + (E m i (j - 1)).toNat)) = O m i j := by
  rcases cls m i hm with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1 <;>
  rcases cls m j hm with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2|h2|h2|h2 <;>
  (simp (disch := omega) only [E, O, if_pos, if_neg]; (try decide); (try (split_ifs <;> first | omega | decide)))

lemma stepOE (m : ℤ) (hm : 2 ≤ m) (i j : ℤ) :
    (65 : ℕ).testBit ((O m i j).toNat + 2 * ((O m (i + 1) j).toNat +
      (O m (i - 1) j).toNat + (O m i (j + 1)).toNat + (O m i (j - 1)).toNat)) = E (m + 1) i j := by
  rcases cls m i hm with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1 <;>
  rcases cls m j hm with h2|h2|h2|h2|h2|h2|h2|h2|h2|h2|h2|h2|h2 <;>
  (simp (disch := omega) only [E, O, if_pos, if_neg]; (try decide); (try (split_ifs <;> first | omega | decide)))

lemma cell_succ (t : ℕ) (i j : ℤ) : cell 65 (t + 1) i j =
    (65 : ℕ).testBit ((cell 65 t i j).toNat + 2 * ((cell 65 t (i + 1) j).toNat +
      (cell 65 t (i - 1) j).toNat + (cell 65 t i (j + 1)).toNat + (cell 65 t i (j - 1)).toNat)) := rfl

lemma far : ∀ t : ℕ, ∀ i j : ℤ, (t : ℤ) < (max i (-i) + max j (-j)) → cell 65 t i j = decide (t % 2 = 1) := by
  intro t
  induction t with
  | zero =>
    intro i j h
    simp only [cell, Nat.zero_mod, Nat.zero_ne_one, decide_false, decide_eq_false_iff_not]
    omega
  | succ t ih =>
    intro i j h
    push_cast at h
    rw [cell_succ]
    simp (disch := omega) only [ih]
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht <;>
      simp [Nat.add_mod, ht] <;> decide

lemma cell5 : cell 65 5 = O 2 := by
  funext i j
  by_cases hw : -5 ≤ i ∧ i ≤ 5 ∧ -5 ≤ j ∧ j ≤ 5
  · obtain ⟨h1, h2, h3, h4⟩ := hw
    interval_cases i <;> interval_cases j <;> decide +kernel
  · rw [far 5 i j (by omega)]
    simp only [O]
    rw [if_neg (by omega)]
    decide

lemma cell_pat (k : ℕ) : cell 65 (2 * k + 5) = O (k + 2) ∧ cell 65 (2 * k + 6) = E (k + 3) := by
  have advance (t : ℕ) (m : ℤ) (hm : 2 ≤ m) (h : cell 65 t = O m) :
      cell 65 (t + 1) = E (m + 1) := by
    funext i j
    rw [cell_succ, h, stepOE m hm]
  induction k with
  | zero => exact ⟨cell5, advance 5 2 (by decide) cell5⟩
  | succ k ih =>
    have h : cell 65 (2 * (k + 1) + 5) = O ((k : ℤ) + 3) := by
      rw [show 2 * (k + 1) + 5 = (2 * k + 6) + 1 by omega]
      funext i j
      rw [cell_succ, ih.2, stepEO _ (by omega)]
    exact ⟨by convert h using 2; push_cast; ring,
      by convert advance _ _ (by omega) h using 2; push_cast; ring⟩

lemma prefixSum (n c : ℕ) (hc : c ≤ n + 1) :
    ∑ k ∈ Finset.range (n + 1), (if k < c then (2 : ℤ) ^ (n - k) else 0) =
      2 ^ (n + 1) - 2 ^ (n + 1 - c) := by
  rw [← Finset.sum_filter, show (Finset.range (n + 1)).filter (· < c) = Finset.range c by ext; simp; omega]
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, ih (by omega),
      show n + 1 - c = n - c + 1 by omega, show n + 1 - (c + 1) = n - c by omega, pow_succ]
    ring

lemma aEvenAll (p : ℕ) : a (2 * p) = 2 ^ (2 * p + 1) - 2 ^ p := by
  by_cases hp : p < 3
  · interval_cases p <;> decide +kernel
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  rw [show 2 * (k + 3) = 2 * k + 6 by omega, a, (cell_pat k).2]
  have axis (x : ℕ) : E (k + 3) x 0 = true ↔ x < k + 4 := by
    simp [E]; omega
  simp_rw [axis]
  rw [prefixSum _ _ (by omega), show 2 * k + 6 + 1 - (k + 4) = k + 3 by omega]

lemma aOddAll (p : ℕ) : a (2 * p + 1) = 2 ^ p - 1 := by
  by_cases hp : p < 2
  · interval_cases p <;> decide +kernel
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  rw [show 2 * (k + 2) + 1 = 2 * k + 5 by omega, a, (cell_pat k).1]
  have axis (x : ℕ) : O (k + 2) x 0 = true ↔ ¬ x < k + 4 := by
    simp [O]; omega
  have cut (x : ℕ) (z : ℤ) : (if ¬ x < k + 4 then z else 0) =
      z - (if x < k + 4 then z else 0) := by split_ifs <;> simp_all
  simp_rw [axis, cut]
  rw [Finset.sum_sub_distrib, prefixSum _ _ (by omega)]
  have full := prefixSum (2 * k + 5) (2 * k + 5 + 1) (le_refl _)
  rw [Finset.sum_congr rfl (g := fun x => (2 : ℤ) ^ (2 * k + 5 - x))
    (fun x hx => if_pos (Finset.mem_range.mp hx)), Nat.sub_self, pow_zero] at full
  rw [full, show 2 * k + 5 + 1 - (k + 4) = k + 2 by omega]
  ring

lemma a_vals : a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 6 ∧ a 3 = 1 ∧ a 4 = 28 ∧ a 5 = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma a_rec (m : ℕ) : (a (m + 6) : ℚ) = 7 * a (m + 4) - 14 * a (m + 2) + 8 * a m := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · rw [show 2 * q + 6 = 2 * (q + 3) by omega, show 2 * q + 4 = 2 * (q + 2) by omega,
      show 2 * q + 2 = 2 * (q + 1) by omega]
    simp only [aEvenAll]; push_cast; ring
  · rw [show 2 * q + 1 + 6 = 2 * (q + 3) + 1 by omega, show 2 * q + 1 + 4 = 2 * (q + 2) + 1 by omega,
      show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by omega]
    simp only [aOddAll]; push_cast; ring

theorem coeff_eq (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk (fun n => (a n : ℚ)) * (8 * X ^ 6 - 14 * X ^ 4 + 7 * X ^ 2 - 1 : PowerSeries ℚ)) =
      PowerSeries.coeff n (4 * X ^ 5 - X ^ 3 + X ^ 2 - 1 : PowerSeries ℚ) := by
  have e : (8 * X ^ 6 - 14 * X ^ 4 + 7 * X ^ 2 - 1 : PowerSeries ℚ) =
      C 8 * X ^ 6 - C 14 * X ^ 4 + C 7 * X ^ 2 - C 1 * X ^ 0 := by
    simp only [map_one, map_ofNat]; ring
  have e2 : (4 * X ^ 5 - X ^ 3 + X ^ 2 - 1 : PowerSeries ℚ) =
      C 4 * X ^ 5 - C 1 * X ^ 3 + C 1 * X ^ 2 - C 1 * X ^ 0 := by
    simp only [map_one, map_ofNat]; ring
  rw [e, e2, mul_comm]
  simp only [sub_mul, add_mul, mul_assoc, map_sub, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, coeff_mk, one_mul, map_one,
    PowerSeries.coeff_one]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := a_vals
  by_cases hn : n < 6
  · interval_cases n <;> simp [h0, h1, h2, h3, h4, h5] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have := a_rec m
    simp
    linarith

end OMA.S_oeis_a278756

theorem OMA.solution : type_of% @OMA.S_oeis_a278756.main := by
  refine ⟨fun n hn => ?_, PowerSeries.ext OMA.S_oeis_a278756.coeff_eq⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have := OMA.S_oeis_a278756.a_rec m
  simpa using this
