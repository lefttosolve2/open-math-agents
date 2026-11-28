import OMAStatements.S_oeis_a236535
import Mathlib

namespace OMA.A236535Proof

open OMA.S_oeis_a236535 PowerSeries

/-! Controls: the first listed terms of A236535, from the definition. -/

lemma a0 : a 0 = 0 := by decide +kernel
lemma a1 : a 1 = 2 := by decide +kernel
lemma a2 : a 2 = 5 := by decide +kernel
lemma a3 : a 3 = 8 := by decide +kernel
lemma a4 : a 4 = 10 := by decide +kernel
lemma a5 : a 5 = 13 := by decide +kernel
lemma a6 : a 6 = 16 := by decide +kernel
lemma a7 : a 7 = 18 := by decide +kernel
lemma a8 : a 8 = 21 := by decide +kernel
lemma a9 : a 9 = 24 := by decide +kernel
lemma a10 : a 10 = 26 := by decide +kernel
lemma a11 : a 11 = 29 := by decide +kernel
lemma a12 : a 12 = 32 := by decide +kernel

/-! The curve repeats after 6 half circles, for any centers of period 3. -/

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
  rw [start_period (ctr place) (ctr_per place) 4 k, ctr_per6]

/-- Any 6 consecutive radii add up to 8. -/
lemma win (j : ℕ) : ∑ i ∈ Finset.range 6, radius (j + i) = 8 := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [← ih]
    have e1 : ∑ i ∈ Finset.range 6, radius (j + i) =
        ∑ i ∈ Finset.range 5, radius (j + (i + 1)) + radius (j + 0) :=
      Finset.sum_range_succ' (fun i => radius (j + i)) 5
    have e2 : ∑ i ∈ Finset.range 6, radius (j + 1 + i) =
        ∑ i ∈ Finset.range 5, radius (j + 1 + i) + radius (j + 1 + 5) :=
      Finset.sum_range_succ (fun i => radius (j + 1 + i)) 5
    have e3 : ∑ i ∈ Finset.range 5, radius (j + 1 + i) =
        ∑ i ∈ Finset.range 5, radius (j + (i + 1)) :=
      Finset.sum_congr rfl (fun i _ => by rw [show j + 1 + i = j + (i + 1) by omega])
    have e4 : radius (j + 1 + 5) = radius (j + 0) := by
      rw [show j + 1 + 5 = j + 6 by omega, radius_per]; rfl
    rw [e2, e3, e4, e1]

lemma a_step (n : ℕ) : a (n + 3) = a n + 8 := by
  unfold a
  rw [show 2 * (n + 3) = 2 * n + 6 by ring, Finset.sum_range_add, win]

/-! The three parts of the statement. -/

lemma part1 : ∀ σ : Equiv.Perm (Fin 3), ∀ s : ℤ, s = form σ 0 + 1 ∨ s = form σ 0 - 1 →
      ∃ p : ℕ, 0 < p ∧ ∀ k : ℕ,
        start (ctr (form σ)) s (k + p) = start (ctr (form σ)) s k ∧
          ctr (form σ) (k + p) = ctr (form σ) k ∧ (k + p) % 2 = k % 2 := by
  intro σ s _
  exact ⟨6, by norm_num, fun k =>
    ⟨start_period _ (ctr_per (form σ)) s k, ctr_per6 (form σ) k, by omega⟩⟩

lemma rec5 (m : ℕ) : a (m + 5) = a (m + 4) + a (m + 2) - a (m + 1) := by
  have e1 : a (m + 2 + 3) = a (m + 2) + 8 := a_step (m + 2)
  have e2 : a (m + 1 + 3) = a (m + 1) + 8 := a_step (m + 1)
  rw [show m + 2 + 3 = m + 5 by omega] at e1
  rw [show m + 1 + 3 = m + 4 by omega] at e2
  linarith

lemma part2 : ∀ n : ℕ, 5 ≤ n → a n = a (n - 1) + a (n - 3) - a (n - 4) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 3 = m + 2 by omega,
    show m + 5 - 4 = m + 1 by omega]
  exact rec5 m

lemma mk_eq : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
    PowerSeries.mk (fun n => (a n : ℚ)) := by
  ext n
  simp only [coeff_mk]
  split_ifs with h
  · subst h
    simp [a0]
  · rfl

lemma part3 :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((X - 1) ^ 2 * (X ^ 2 + X + 1)) =
      X * (3 * X ^ 2 + 3 * X + 2) := by
  have hD : ((X - 1) ^ 2 * (X ^ 2 + X + 1) : PowerSeries ℚ) = X ^ 4 - X ^ 3 - X ^ 1 + 1 := by
    ring
  have hN : (X * (3 * X ^ 2 + 3 * X + 2) : PowerSeries ℚ) =
      C (2:ℚ) * X ^ 1 + C (3:ℚ) * X ^ 2 + C (3:ℚ) * X ^ 3 := by
    simp only [map_ofNat]; ring
  rw [mk_eq, hD, hN]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk]
  by_cases hn : n ≤ 4
  · interval_cases n <;> simp [a0, a1, a2, a3, a4] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have hq : (a (m + 5) : ℚ) = a (m + 4) + a (m + 2) - a (m + 1) := by
      exact_mod_cast rec5 m
    have h1 : 1 ≤ m + 5 := by omega
    have h2 : 2 ≤ m + 5 := by omega
    have h3 : 3 ≤ m + 5 := by omega
    have h4 : 4 ≤ m + 5 := by omega
    have e1 : m + 5 - 1 = m + 4 := by omega
    have e2 : m + 5 - 2 = m + 3 := by omega
    have e3 : m + 5 - 3 = m + 2 := by omega
    have e4 : m + 5 - 4 = m + 1 := by omega
    simp only [if_pos h1, if_pos h2, if_pos h3, if_pos h4, e1, e2, e3, e4, coeff_C,
      if_neg (show ¬ m + 4 = 0 by omega), if_neg (show ¬ m + 3 = 0 by omega),
      if_neg (show ¬ m + 2 = 0 by omega)]
    linarith

end OMA.A236535Proof

open OMA.A236535Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a236535.main :=
  ⟨part1, part2, part3⟩
