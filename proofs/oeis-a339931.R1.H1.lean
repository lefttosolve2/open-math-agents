import OMAReductions.R_oeis_a339931_R1

-- Source: https://oeis.org/A339931
-- The table stability argument is adapted from @perturbedmuffin on A339930,
-- https://github.com/lefttosolve2/open-math-agents/pull/141671
-- The new argument uses only first visits and one direction of the error.
open OMA.S_oeis_a339931

private theorem table_length (k : ℕ) : (table k).length = k + 4 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [table, extend, List.length_append, List.length_singleton, ih]

private theorem table_getD_stable {k l i : ℕ} (hkl : k ≤ l) (hi : i < k + 4) :
    (table l).getD i 0 = (table k).getD i 0 := by
  induction l with
  | zero =>
      have hk : k = 0 := by omega
      subst k
      rfl
  | succ l ih =>
      by_cases h : k ≤ l
      · rw [table, extend, List.getD_append _ _ _ _ (by rw [table_length]; omega)]
        exact ih h
      · have he : k = l + 1 := by omega
        subst k
        rfl

private theorem a_eq_table_getD {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k + 4) :
    a m = (table k).getD (m - 1) 0 := by
  unfold a
  rcases le_total m k with h | h
  · exact (table_getD_stable h (by omega)).symm
  · exact table_getD_stable h (by omega)

private theorem a_eq_table_getLastD (k : ℕ) : a (k + 4) = (table k).getLastD 0 := by
  rw [a_eq_table_getD (k := k) (by omega) (by omega),
    List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, table_length]

private theorem recurrence {n : ℕ} (hn : 4 ≤ n) :
    a (n + 1) = a (max 1 (n - 3 - (a n)^2)) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
  rw [a_eq_table_getD (k := k + 1) (by omega) (by omega)]
  rw [table, extend, List.getD_append_right _ _ _ _ (by rw [table_length]; omega)]
  rw [table_length, show k + 4 + 1 - 1 - (k + 4) = 0 by omega]
  simp only [List.getD_cons_zero]
  rw [← a_eq_table_getLastD]
  rw [a_eq_table_getD (m := max 1 (k + 4 - 3 - (a (k + 4)) ^ 2))
    (k := k) (by omega) (by omega)]
  have hidx : k + 4 - 3 - (a (k + 4)) ^ 2 - 1 =
      max 1 (k + 4 - 3 - (a (k + 4)) ^ 2) - 1 := by omega
  rw [hidx]

private theorem pay (h b x y n m : ℕ)
    (ih : h^3 ≤ 3*m + 2*h^2 + 6*h*x)
    (lag : m + 4 + b^2 ≤ n)
    (cost : x + (h-b) ≤ y) :
    (h+1)^3 ≤ 3*n + 2*(h+1)^2 + 6*(h+1)*y := by
  have hh : h^2 ≤ b^2 + 2*h*(h-b) := by
    by_cases he : h ≤ b
    · exact (Nat.pow_le_pow_left he 2).trans (Nat.le_add_right _ _)
    · have hg : b+(h-b)=h := by omega
      nlinarith [congrArg (fun t : ℕ => t^2) hg, Nat.zero_le ((h-b)^2)]
  have hc := Nat.mul_le_mul_left (6*h) cost
  nlinarith [Nat.zero_le y]

theorem OMA.solution : OMA.R_oeis_a339931_R1.H1 := by
  let loss (i : ℕ) : ℕ := if ∀ j ∈ Finset.range i, a j ≠ a i then
      a i - 1 - a (i-1) else 0
  let D (n : ℕ) := ∑ i ∈ Finset.range (n+1), loss i
  have mono : Monotone D := by
    intro u v huv
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ huv))
  change ∀ n : ℕ, a n ^ 3 ≤ 3*n + 2*(a n)^2 + 6*a n * D n
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 5
    · have z : a n = 0 := by interval_cases n <;> rfl
      simp [z]
    by_cases fresh : ∀ j ∈ Finset.range n, a j ≠ a n
    · have hs : 4 ≤ n-1 := by omega
      let p := max 1 (n-1-3-a (n-1)^2)
      have step : a n = a p + 1 := by
        simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega), p] using recurrence hs
      by_cases hp : p=1
      · have hz : a p = 0 := by rw [hp]; rfl
        rw [step, hz]
        omega
      have lag : p+4+a (n-1)^2 ≤ n := by unfold p at *; omega
      have cost : D p + (a p - a (n-1)) ≤ D n := by
        have hl : loss n = a p - a (n-1) := by
          unfold loss
          rw [if_pos fresh, step, Nat.add_sub_cancel]
        have hD : D n = D (n-1) + loss n := by
          unfold D
          rw [Finset.sum_range_succ, Nat.sub_add_cancel (show 1 ≤ n by omega)]
        rw [hD, hl]
        exact Nat.add_le_add_right (mono (show p ≤ n-1 by omega)) _
      rw [step]
      exact pay _ _ _ _ _ _ (ih p (by omega)) lag cost
    · push Not at fresh
      obtain ⟨j,hj,he⟩ := fresh
      have hjn := Finset.mem_range.mp hj
      rw [← he]
      exact (ih j hjn).trans (Nat.add_le_add
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hjn.le) _)
        (Nat.mul_le_mul_left _ (mono hjn.le)))
