import OMAStatements.S_oeis_a285647

open OMA.S_oeis_a285647 PowerSeries

private theorem abs_neighbors (i : ℤ) : |i| ≤ |i+1|+1 ∧ |i| ≤ |i-1|+1 := by
  constructor
  · have h := abs_add_le (i+1) (-1)
    rw [show i+1 + -1 = i by omega] at h
    simpa using h
  · have h := abs_add_le (i-1) 1
    rw [show i-1+1=i by omega] at h
    simpa using h

private theorem outside (n : ℕ) (i j : ℤ)
    (h : (n : ℤ) < |i| ∨ (n : ℤ) < |j|) :
    cell 73 n i j = if n%2=0 then false else true := by
  induction n generalizing i j with
  | zero =>
    have hn : ¬ (i=0 ∧ j=0) := by rintro ⟨rfl,rfl⟩; simp at h
    simp [cell,hn]
  | succ n ih =>
    have hi := abs_neighbors i
    have hj := abs_neighbors j
    have h0 : (n : ℤ) < |i| ∨ (n : ℤ) < |j| := by omega
    have h1 : (n : ℤ) < |i+1| ∨ (n : ℤ) < |j| := by omega
    have h2 : (n : ℤ) < |i-1| ∨ (n : ℤ) < |j| := by omega
    have h3 : (n : ℤ) < |i| ∨ (n : ℤ) < |j+1| := by omega
    have h4 : (n : ℤ) < |i| ∨ (n : ℤ) < |j-1| := by omega
    simp only [cell, ih i j h0, ih (i+1) j h1, ih (i-1) j h2,
      ih i (j+1) h3, ih i (j-1) h4]
    by_cases hp : n%2=0
    · have hq : (n+1)%2 ≠ 0 := by omega
      simp only [hp,hq,if_pos,if_false]
      decide +kernel
    · have hq : (n+1)%2 = 0 := by omega
      simp only [hp,hq,if_false,if_pos]
      decide +kernel

set_option maxHeartbeats 2000000 in
private theorem base4 (i j : ℤ) : cell 73 4 i j = false := by
  by_cases hi : |i| ≤ 4
  · by_cases hj : |j| ≤ 4
    · obtain ⟨hil, hiu⟩ := abs_le.mp hi
      obtain ⟨hjl, hju⟩ := abs_le.mp hj
      interval_cases i <;> interval_cases j <;> decide +kernel
    · rw [outside 4 i j (Or.inr (by omega))]
      decide
  · rw [outside 4 i j (Or.inl (by omega))]
    decide

private theorem constant_cells (k : ℕ) (i j : ℤ) :
    cell 73 (k + 4) i j = if k % 2 = 0 then false else true := by
  induction k generalizing i j with
  | zero => exact base4 i j
  | succ k ih =>
    rw [show k + 1 + 4 = k + 4 + 1 by omega, cell]
    simp only [ih]
    by_cases hk : k % 2 = 0
    · have hh : (k + 1) % 2 ≠ 0 := by omega
      simp only [hk, hh, if_true, if_false]
      decide
    · have hh : (k + 1) % 2 = 0 := by omega
      simp only [hk, hh, if_true, if_false]
      decide

private theorem even_val (n : ℕ) (hn : 4 ≤ n) (he : Even n) : (a n : ℚ) = 0 := by
  have hk : (n - 4) % 2 = 0 := by rcases he with ⟨b, hb⟩; omega
  have h (i j : ℤ) : cell 73 n i j = false := by
    have h := constant_cells (n - 4) i j
    rwa [show n - 4 + 4 = n by omega, if_pos hk] at h
  simp [a, h]

private theorem geom (n : ℕ) : 9 * (∑ k ∈ Finset.range (n + 1), (10 : ℚ)^k) = 10^(n+1)-1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ (10 : ℚ) (n + 1)]
    ring

private theorem odd_val (n : ℕ) (hn : 4 ≤ n) (ho : Odd n) :
    (a n : ℚ) = ((10 : ℚ) ^ (n + 1) - 1) / 9 := by
  have hk : (n - 4) % 2 ≠ 0 := by rcases ho with ⟨b, hb⟩; omega
  have h (i j : ℤ) : cell 73 n i j = true := by
    have h := constant_cells (n - 4) i j
    rwa [show n - 4 + 4 = n by omega, if_neg hk] at h
  simp only [a, h, if_true, Int.cast_sum, Int.cast_pow, Int.cast_ofNat]
  have hreflect : (∑ k ∈ Finset.range (n+1), (10 : ℚ)^(n-k)) =
      ∑ k ∈ Finset.range (n+1), (10 : ℚ)^k := by
    apply Finset.sum_bij (fun k _ => n - k)
    · intro k hk
      simp only [Finset.mem_range] at hk ⊢
      omega
    · intro k hk l hl h
      simp only [Finset.mem_range] at hk hl
      omega
    · intro l hl
      simp only [Finset.mem_range] at hl
      exact ⟨n-l, Finset.mem_range.mpr (by omega), by omega⟩
    · intros
      rfl
  rw [hreflect]
  linarith only [geom n]

private theorem recurrence (n : ℕ) (hn : 8 ≤ n) :
    (a n : ℚ) = 101 * a (n - 2) - 100 * a (n - 4) := by
  by_cases he : n % 2 = 0
  · have ee (k : ℕ) (h : k = 0 ∨ k = 2 ∨ k = 4) : Even (n-k) := by
      refine ⟨(n-k)/2, ?_⟩
      rcases h with h | h | h <;> omega
    rw [even_val n (by omega) (by simpa using ee 0 (by omega)),
      even_val (n-2) (by omega) (ee 2 (by omega)), even_val (n-4) (by omega) (ee 4 (by omega))]
    ring
  · have oo (k : ℕ) (h : k = 0 ∨ k = 2 ∨ k = 4) : Odd (n-k) := by
      refine ⟨(n-k)/2, ?_⟩
      rcases h with h | h | h <;> omega
    rw [odd_val n (by omega) (by simpa using oo 0 (by omega)),
      odd_val (n-2) (by omega) (oo 2 (by omega)), odd_val (n-4) (by omega) (oo 4 (by omega))]
    rw [show n+1 = n-4+1+4 by omega, show n-2+1 = n-4+1+2 by omega]
    rw [pow_add (10 : ℚ) _ 4, pow_add (10 : ℚ) _ 2]
    ring

private theorem init0 : a 0 = 1 := by decide
private theorem init1 : a 1 = 10 := by decide
private theorem init2 : a 2 = 1 := by decide
private theorem init3 : a 3 = 1100 := by decide
private theorem init4 : (a 4 : ℚ) = 0 := even_val 4 (by decide) (by decide)
private theorem init5 : (a 5 : ℚ) = 111111 := by
  have h := odd_val 5 (by decide) (by decide)
  norm_num at h
  exact h
private theorem init6 : (a 6 : ℚ) = 0 := even_val 6 (by decide) (by decide)
private theorem init7 : (a 7 : ℚ) = 11111111 := by
  have h := odd_val 7 (by decide) (by decide)
  norm_num at h
  exact h

private theorem series_eq :
    mk (fun n => (a n : ℚ)) * ((1-X)*(1+X)*(1-10*X)*(1+10*X) : PowerSeries ℚ) =
      1 + 10*X - 100*X^2 + 90*X^3 - X^4 + 1011*X^5 + 100*X^6 - 1100*X^7 := by
  have den : ((1-X)*(1+X)*(1-10*X)*(1+10*X) : PowerSeries ℚ) =
      1 - C (101 : ℚ)*X^2 + C (100 : ℚ)*X^4 := by
    rw [map_ofNat C 101,map_ofNat C 100]
    ring
  have num : (1 + 10*X - 100*X^2 + 90*X^3 - X^4 + 1011*X^5 + 100*X^6 - 1100*X^7 : PowerSeries ℚ) =
      C (1 : ℚ)*X^0+C (10 : ℚ)*X^1+C (-100 : ℚ)*X^2+C (90 : ℚ)*X^3+C (-1 : ℚ)*X^4+
        C (1011 : ℚ)*X^5+C (100 : ℚ)*X^6+C (-1100 : ℚ)*X^7 := by
    simp only [map_one,map_neg,map_ofNat]
    ring
  rw [den,num]
  refine PowerSeries.ext fun n => ?_
  simp only [mul_sub,mul_add,mul_one,map_sub,map_add,coeff_mul_X_pow',coeff_mk,coeff_C]
  have coeff_mul_cast (z : ℚ) (k : ℕ) :
      coeff n (mk (fun i => (a i : ℚ)) * C z * X^k) =
        if k≤n then (a (n-k) : ℚ)*z else 0 := by
    rw [coeff_mul_X_pow']
    simp only [coeff_mul_C,coeff_mk]
  simp only [← mul_assoc,coeff_mul_cast]
  by_cases hn : n ≤ 7
  · interval_cases n <;> norm_num [init0,init1,init2,init3,init4,init5,init6,init7]
  · have h2 : 2 ≤ n := by omega
    have h4 : 4 ≤ n := by omega
    have hdiff : ∀ k≤7, n-k ≠ 0 := by omega
    simp (disch := omega) only [if_pos h2, if_pos h4, hdiff, if_false, if_pos, add_zero]
    linarith only [recurrence n (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a285647.main :=
  ⟨series_eq, even_val, odd_val, recurrence⟩