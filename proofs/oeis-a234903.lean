import OMAStatements.S_oeis_a234903
import Mathlib

namespace OMA.A234903Proof

open OMA.S_oeis_a234903 PowerSeries

/-! The curve repeats after 6 half circles. -/

lemma start_step (c : ℕ → ℤ) (s : ℤ) (k j : ℕ) :
    start c s (k + (j + 1)) = 2 * c (k + j) - start c s (k + j) := rfl

lemma start_period (c : ℕ → ℤ) (hc : ∀ k, c (k + 3) = c k) (s : ℤ) (k : ℕ) :
    start c s (k + 6) = start c s k := by
  have s0 := start_step c s k 0
  have s1 := start_step c s k 1
  have s2 := start_step c s k 2
  have s3 := start_step c s k 3
  have s4 := start_step c s k 4
  have s5 := start_step c s k 5
  have c0 := hc k
  have c1 := hc (k + 1)
  have c2 := hc (k + 2)
  simp only [Nat.reduceAdd, add_zero, Nat.add_assoc] at *
  linarith

lemma ctr_per (p : Fin 3 → ℤ) (k : ℕ) : ctr p (k + 3) = ctr p k := by
  unfold ctr
  exact congrArg p (Fin.ext (Nat.add_mod_right k 3))

lemma ctr_per6 (p : Fin 3 → ℤ) (k : ℕ) : ctr p (k + 6) = ctr p k := by
  have h := ctr_per p (k + 3)
  rw [show k + 3 + 3 = k + 6 by omega] at h
  rw [h, ctr_per]

lemma radius_per (k : ℕ) : radius (k + 6) = radius k := by
  unfold radius
  rw [start_period (ctr place) (ctr_per place) 2 k, ctr_per6]

lemma radius_mod (q r : ℕ) : radius (6 * q + r) = radius r := by
  induction q with
  | zero => simp
  | succ q ih => rw [show 6 * (q + 1) + r = 6 * q + r + 6 by ring, radius_per, ih]

/-! The half circles of nonzero radius: 5 in every 6, at k = 0, 1, 2, 3, 4 mod 6. -/

/-- Half circle k has nonzero radius. -/
abbrev P : ℕ → Prop := fun k => radius k ≠ 0

lemma count_per (k : ℕ) : Nat.count P (k + 6) = Nat.count P k + 5 := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have h : P (k + 6) ↔ P k := by
      show radius (k + 6) ≠ 0 ↔ radius k ≠ 0
      rw [radius_per]
    have h1 : Nat.count P (k + 6 + 1) = Nat.count P (k + 6) + if P (k + 6) then 1 else 0 :=
      Nat.count_succ P (k + 6)
    have h2 : Nat.count P (k + 1) = Nat.count P k + if P k then 1 else 0 :=
      Nat.count_succ P k
    have e : (if P (k + 6) then 1 else 0) = (if P k then 1 else 0) := if_congr h rfl rfl
    rw [show k + 1 + 6 = k + 6 + 1 by omega, h1, h2, ih, e]
    exact Nat.add_right_comm _ _ _

lemma count_mod (q r : ℕ) : Nat.count P (6 * q + r) = 5 * q + Nat.count P r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 6 * (q + 1) + r = 6 * q + r + 6 by ring, count_per, ih]
    ring

lemma small_facts (j : ℕ) (hj : j < 5) : P j ∧ Nat.count P j = j := by
  interval_cases j <;> decide +kernel

lemma nz_eq (i : ℕ) : nz i = 6 * (i / 5) + i % 5 := by
  obtain ⟨hP, hc⟩ := small_facts (i % 5) (Nat.mod_lt _ (by norm_num))
  have hP' : P (6 * (i / 5) + i % 5) := by
    show radius (6 * (i / 5) + i % 5) ≠ 0
    rw [radius_mod]
    exact hP
  have hcount : Nat.count P (6 * (i / 5) + i % 5) = i := by
    rw [count_mod, hc]
    omega
  have h := Nat.nth_count hP'
  rw [hcount] at h
  exact h

/-- The radius of the i-th half circle of nonzero radius, in computable form. -/
def f (i : ℕ) : ℤ := radius (i % 5)

lemma rad_nz (i : ℕ) : radius (nz i) = f i := by
  rw [nz_eq, radius_mod]
  rfl

lemma f_per (i : ℕ) : f (i + 10) = f i := by
  unfold f
  rw [show (i + 10) % 5 = i % 5 by omega]

lemma a_eq (n : ℕ) : a n = ∑ i ∈ Finset.range (2 * n), f i := by
  unfold a
  exact Finset.sum_congr rfl (fun i _ => rad_nz i)

/-! Controls: the first listed terms of A234903, from the definition. -/

lemma a0 : a 0 = 0 := by rw [a_eq]; decide +kernel
lemma a1 : a 1 = 4 := by rw [a_eq]; decide +kernel
lemma a2 : a 2 = 11 := by rw [a_eq]; decide +kernel
lemma a3 : a 3 = 13 := by rw [a_eq]; decide +kernel
lemma a4 : a 4 = 20 := by rw [a_eq]; decide +kernel
lemma a5 : a 5 = 24 := by rw [a_eq]; decide +kernel
lemma a6 : a 6 = 28 := by rw [a_eq]; decide +kernel
lemma a7 : a 7 = 35 := by rw [a_eq]; decide +kernel
lemma a8 : a 8 = 37 := by rw [a_eq]; decide +kernel
lemma a9 : a 9 = 44 := by rw [a_eq]; decide +kernel
lemma a10 : a 10 = 48 := by rw [a_eq]; decide +kernel
lemma a11 : a 11 = 52 := by rw [a_eq]; decide +kernel
lemma a12 : a 12 = 59 := by rw [a_eq]; decide +kernel

/-- Any 10 consecutive nonzero radii add up to 24. -/
lemma win (j : ℕ) : ∑ i ∈ Finset.range 10, f (j + i) = 24 := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [← ih]
    have e1 : ∑ i ∈ Finset.range 10, f (j + i) =
        ∑ i ∈ Finset.range 9, f (j + (i + 1)) + f (j + 0) :=
      Finset.sum_range_succ' (fun i => f (j + i)) 9
    have e2 : ∑ i ∈ Finset.range 10, f (j + 1 + i) =
        ∑ i ∈ Finset.range 9, f (j + 1 + i) + f (j + 1 + 9) :=
      Finset.sum_range_succ (fun i => f (j + 1 + i)) 9
    have e3 : ∑ i ∈ Finset.range 9, f (j + 1 + i) =
        ∑ i ∈ Finset.range 9, f (j + (i + 1)) :=
      Finset.sum_congr rfl (fun i _ => by rw [show j + 1 + i = j + (i + 1) by omega])
    have e4 : f (j + 1 + 9) = f (j + 0) := by
      rw [show j + 1 + 9 = j + 10 by omega, f_per]; rfl
    rw [e2, e3, e4, e1]

lemma a_step (n : ℕ) : a (n + 5) = a n + 24 := by
  rw [a_eq, a_eq, show 2 * (n + 5) = 2 * n + 10 by ring, Finset.sum_range_add, win]

/-! Control: the definition satisfies the rule of the entry's program, a(1) = 4 and
a(n+1) = a(n) + d1, where d1 = 4 if (n+1) mod 5 is 0 or 1, d1 = 7 if it is 2 or 4, else d1 = 2. -/

/-- The value of d1 in pass n of the program's loop. -/
def d (n : ℕ) : ℤ :=
  if (n + 1) % 5 = 0 ∨ (n + 1) % 5 = 1 then 4
  else if (n + 1) % 5 = 2 ∨ (n + 1) % 5 = 4 then 7 else 2

lemma d_per (n : ℕ) : d (n + 5) = d n := by
  unfold d
  rw [show (n + 5 + 1) % 5 = (n + 1) % 5 by omega]

lemma program_rule (n : ℕ) (hn : 1 ≤ n) : a (n + 1) = a n + d n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ 5
    · interval_cases n
      · show a 2 = a 1 + d 1
        linarith [a1, a2, (by decide +kernel : d 1 = 7)]
      · show a 3 = a 2 + d 2
        linarith [a2, a3, (by decide +kernel : d 2 = 2)]
      · show a 4 = a 3 + d 3
        linarith [a3, a4, (by decide +kernel : d 3 = 7)]
      · show a 5 = a 4 + d 4
        linarith [a4, a5, (by decide +kernel : d 4 = 4)]
      · show a 6 = a 5 + d 5
        linarith [a5, a6, (by decide +kernel : d 5 = 4)]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have e1 : a (m + 1 + 5) = a (m + 1) + 24 := a_step (m + 1)
      have e2 : a (m + 5) = a m + 24 := a_step m
      have e3 : a (m + 1) = a m + d m := ih m (by omega) (by omega)
      have e4 : d (m + 5) = d m := d_per m
      rw [show m + 5 + 1 = m + 1 + 5 by omega, e1, e2, e3, e4]
      ring

/-! The generating function. -/

lemma rec7 (m : ℕ) : a (m + 7) = a (m + 6) + a (m + 2) - a (m + 1) := by
  have e1 : a (m + 2 + 5) = a (m + 2) + 24 := a_step (m + 2)
  have e2 : a (m + 1 + 5) = a (m + 1) + 24 := a_step (m + 1)
  rw [show m + 2 + 5 = m + 7 by omega] at e1
  rw [show m + 1 + 5 = m + 6 by omega] at e2
  linarith

lemma mk_eq : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
    PowerSeries.mk (fun n => (a n : ℚ)) := by
  ext n
  simp only [coeff_mk]
  split_ifs with h
  · subst h
    simp [a0]
  · rfl

lemma gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) * (1 - X ^ 5)) =
      X * (4 * X ^ 4 + 7 * X ^ 3 + 2 * X ^ 2 + 7 * X + 4) := by
  have hD : ((1 - X) * (1 - X ^ 5) : PowerSeries ℚ) = X ^ 6 - X ^ 5 - X ^ 1 + 1 := by
    ring
  have hN : (X * (4 * X ^ 4 + 7 * X ^ 3 + 2 * X ^ 2 + 7 * X + 4) : PowerSeries ℚ) =
      C (4:ℚ) * X ^ 1 + C (7:ℚ) * X ^ 2 + C (2:ℚ) * X ^ 3 + C (7:ℚ) * X ^ 4 +
        C (4:ℚ) * X ^ 5 := by
    simp only [map_ofNat]; ring
  rw [mk_eq, hD, hN]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk]
  by_cases hn : n ≤ 6
  · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5, a6] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have hq : (a (m + 7) : ℚ) = a (m + 6) + a (m + 2) - a (m + 1) := by
      exact_mod_cast rec7 m
    have h1 : 1 ≤ m + 7 := by omega
    have h2 : 2 ≤ m + 7 := by omega
    have h3 : 3 ≤ m + 7 := by omega
    have h4 : 4 ≤ m + 7 := by omega
    have h5 : 5 ≤ m + 7 := by omega
    have h6 : 6 ≤ m + 7 := by omega
    have e1 : m + 7 - 1 = m + 6 := by omega
    have e2 : m + 7 - 2 = m + 5 := by omega
    have e3 : m + 7 - 3 = m + 4 := by omega
    have e4 : m + 7 - 4 = m + 3 := by omega
    have e5 : m + 7 - 5 = m + 2 := by omega
    have e6 : m + 7 - 6 = m + 1 := by omega
    simp only [if_pos h1, if_pos h2, if_pos h3, if_pos h4, if_pos h5, if_pos h6, e1, e2, e3,
      e4, e5, e6, coeff_C, if_neg (show ¬ m + 6 = 0 by omega),
      if_neg (show ¬ m + 5 = 0 by omega), if_neg (show ¬ m + 4 = 0 by omega),
      if_neg (show ¬ m + 3 = 0 by omega), if_neg (show ¬ m + 2 = 0 by omega)]
    linarith

end OMA.A234903Proof

open OMA.A234903Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a234903.main := gf
