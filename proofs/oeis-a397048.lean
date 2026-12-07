import OMAStatements.S_oeis_a397048

open Finset OMA.S_oeis_a397048

namespace A397048S

private theorem DX (g : ℕ → ℚ) (r : ℕ) : (fwdDiff (1 : ℕ))^[r] g 0 =
    ∑ i ∈ range (r + 1), (-1 : ℚ) ^ (r - i) * ((r.choose i : ℚ) * g i) := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine sum_congr rfl fun i _ => ?_
  simp only [smul_eq_mul, mul_one, zero_add, zsmul_eq_mul]; push_cast; ring

private theorem L1 (g : ℕ → ℚ) (r : ℕ) : ∀ y : ℕ,
    (fwdDiff (1 : ℕ))^[r + 1] (fun x : ℕ => (x : ℚ) * g x) y =
      (y : ℚ) * (fwdDiff (1 : ℕ))^[r + 1] g y + ((r : ℚ) + 1) * (fwdDiff (1 : ℕ))^[r] g (y + 1) := by
  induction r with
  | zero => intro y; change fwdDiff (1 : ℕ) (fun x : ℕ => (x : ℚ) * g x) y = (y : ℚ) * fwdDiff (1 : ℕ) g y + ((0 : ℕ) + 1) * g (y + 1); simp only [fwdDiff]; push_cast; ring
  | succ r ih =>
    intro y
    have hs (h : ℕ → ℚ) (k z : ℕ) : (fwdDiff (1 : ℕ))^[k + 1] h z =
        (fwdDiff (1 : ℕ))^[k] h (z + 1) - (fwdDiff (1 : ℕ))^[k] h z := by
      rw [Function.iterate_succ_apply']; rfl
    rw [hs _ (r + 1) y, ih (y + 1), ih y]
    have h1 := hs g r (y + 1); have h2 := hs g (r + 1) y
    push_cast at h1 h2 ⊢; linear_combination -(y : ℚ) * h2 - ((r : ℚ) + 1) * h1

private theorem L1z (g : ℕ → ℚ) (r : ℕ) :
    (fwdDiff (1 : ℕ))^[r + 1] (fun x : ℕ => (x : ℚ) * g x) 0 =
      ((r : ℚ) + 1) * (fwdDiff (1 : ℕ))^[r] g 1 := by
  simpa using L1 g r 0

private theorem SH (g : ℕ → ℚ) (r : ℕ) :
    (fwdDiff (1 : ℕ))^[r] (fun x => g (x + 1)) 0 = (fwdDiff (1 : ℕ))^[r] g 1 := by
  simpa using fwdDiff_iter_comp_add (1 : ℕ) g 1 r 0

private theorem stir2_explicit (m : ℕ) : ∀ r : ℕ,
    (r.factorial : ℚ) * (Nat.stirlingSecond m r : ℚ) =
      (fwdDiff (1 : ℕ))^[r] (fun x : ℕ => (x : ℚ) ^ m) 0 := by
  induction m with
  | zero =>
    rintro (_ | r)
    · simp
    · have hc : fwdDiff (1 : ℕ) (fun _ : ℕ => (1 : ℚ)) = fun _ => 0 := funext fun _ => by simp [fwdDiff]
      rw [show Nat.stirlingSecond 0 (r + 1) = 0 from rfl, Function.iterate_succ_apply]
      simp only [pow_zero, hc, Function.iterate_fixed (fwdDiff_const (1 : ℕ) (0 : ℚ)) r, Nat.cast_zero, mul_zero]
  | succ m ih =>
    rintro (_ | r)
    · rw [show Nat.stirlingSecond (m + 1) 0 = 0 from rfl]; simp [pow_succ]
    · have hp : (fun x : ℕ => (x : ℚ) ^ (m + 1)) = fun x : ℕ => (x : ℚ) * (x : ℚ) ^ m := funext fun x => by ring
      rw [hp, L1z]
      have hs : (fwdDiff (1 : ℕ))^[r + 1] (fun x : ℕ => (x : ℚ) ^ m) 0 =
          (fwdDiff (1 : ℕ))^[r] (fun x : ℕ => (x : ℚ) ^ m) 1 - (fwdDiff (1 : ℕ))^[r] (fun x : ℕ => (x : ℚ) ^ m) 0 := by
        rw [Function.iterate_succ_apply']; rfl
      have i1 := ih (r + 1); have i0 := ih r
      rw [Nat.factorial_succ] at i1; rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      push_cast at hs i1 i0 ⊢
      linear_combination ((r : ℚ) + 1) * i1 + ((r : ℚ) + 1) * i0 + ((r : ℚ) + 1) * hs

private theorem s_zero_of_lt : ∀ n k : ℕ, n < k → s n k = 0
  | _, 0, hk => absurd hk (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, hk => by
    change s n k - (n : ℤ) * s n (k + 1) = 0
    rw [s_zero_of_lt n k (by omega), s_zero_of_lt n (k + 1) (by omega)]; simp

private theorem stir1_poly (x : ℕ) : ∀ n : ℕ,
    ∑ j ∈ range (n + 1), (s n j : ℚ) * (x : ℚ) ^ j = (x.descFactorial n : ℚ) := by
  intro n; induction n with
  | zero => simp [s]
  | succ n ih =>
    rw [sum_range_succ' (fun j => (s (n + 1) j : ℚ) * (x : ℚ) ^ j) (n + 1)]
    have h1 : ∑ j ∈ range (n + 1), (s (n + 1) (j + 1) : ℚ) * (x : ℚ) ^ (j + 1) =
        (x : ℚ) * ∑ j ∈ range (n + 1), (s n j : ℚ) * (x : ℚ) ^ j -
        (n : ℚ) * ∑ j ∈ range (n + 1), (s n (j + 1) : ℚ) * (x : ℚ) ^ (j + 1) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      change ((s n j - (n : ℤ) * s n (j + 1) : ℤ) : ℚ) * _ = _; push_cast; ring
    have hB := sum_range_succ' (fun j => (s n j : ℚ) * (x : ℚ) ^ j) (n + 1)
    have hC := sum_range_succ (fun j => (s n j : ℚ) * (x : ℚ) ^ j) (n + 1)
    rw [s_zero_of_lt n (n + 1) (by omega)] at hC
    have hn0 : (n : ℚ) * (s n 0 : ℚ) = 0 := by cases n <;> simp [s]
    have hD : (x.descFactorial (n + 1) : ℚ) = ((x : ℚ) - n) * (x.descFactorial n : ℚ) := by
      rcases Nat.lt_or_ge x n with hx | hx
      · simp [Nat.descFactorial_eq_zero_iff_lt.2 hx, Nat.descFactorial_eq_zero_iff_lt.2 (by omega : x < n + 1)]
      · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hx]
    rw [h1, show s (n + 1) 0 = 0 from rfl]; push_cast at ih hB hC hD hn0 ⊢
    linear_combination ((x : ℚ) - n) * ih + hn0 + (n : ℚ) * hB - (n : ℚ) * hC - hD

private theorem desc_mul_shift (n : ℕ) : ∀ (h : ℕ → ℚ) (k : ℕ),
    (fwdDiff (1 : ℕ))^[n + k] (fun x : ℕ => (x.descFactorial n : ℚ) * h x) 0 * (k.factorial : ℚ) =
      ((n + k).factorial : ℚ) * (fwdDiff (1 : ℕ))^[k] (fun x => h (x + n)) 0 := by
  induction n with
  | zero => intro h k; simp; ring
  | succ n ih =>
    intro h k
    have hφ : (fun x : ℕ => (x.descFactorial (n + 1) : ℚ) * h x) =
        fun x : ℕ => (x : ℚ) * (((x - 1).descFactorial n : ℚ) * h x) := funext fun x => by
      cases x with
      | zero => simp
      | succ y => rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel]; push_cast; ring
    have hi := ih (fun x => h (x + 1)) k
    have hshift : (fun x => h (x + n + 1)) = (fun x => h (x + (n + 1))) := funext fun x => by rw [Nat.add_assoc]
    rw [hshift] at hi
    rw [show n + 1 + k = n + k + 1 by omega, hφ, L1z, ← SH, Nat.factorial_succ]
    simp only [Nat.add_sub_cancel]; push_cast at hi ⊢
    linear_combination ((n : ℚ) + k + 1) * hi

private theorem T_mul_fact (n k : ℕ) : T n k * (k.factorial : ℚ) =
    (fwdDiff (1 : ℕ))^[k] (fun x : ℕ => ((n : ℚ) + x) ^ n) 0 := by
  have hk : (k.factorial : ℚ) ≠ 0 := by positivity
  rw [DX]; unfold T; rw [div_mul_cancel₀ _ hk, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
  obtain ⟨d, rfl⟩ : ∃ d, k = i + d := ⟨k - i, by omega⟩
  rw [show i + d - i = d by omega, pow_add]
  have hsq : ((-1 : ℚ) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination (((i + d).choose i : ℚ) * ((n : ℚ) + i) ^ n * (-1 : ℚ) ^ d) * hsq

private theorem conj1 (n k : ℕ) (hk : k ≤ n) : T n k = ∑ i ∈ range (n - k + 1),
    (s n (k + i) : ℚ) * (Nat.stirlingSecond (n + k + i) (n + k) : ℚ) := by
  have hext : ∑ i ∈ range (n - k + 1), (s n (k + i) : ℚ) * (Nat.stirlingSecond (n + k + i) (n + k) : ℚ) =
      ∑ j ∈ range (n + 1), (s n j : ℚ) * (Nat.stirlingSecond (n + j) (n + k) : ℚ) := by
    rw [show n + 1 = k + (n - k + 1) by omega,
      sum_range_add (fun j => (s n j : ℚ) * (Nat.stirlingSecond (n + j) (n + k) : ℚ))]
    have hz : ∑ j ∈ range k, (s n j : ℚ) * (Nat.stirlingSecond (n + j) (n + k) : ℚ) = 0 :=
      sum_eq_zero fun j hj => by rw [mem_range] at hj; simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : n + j < n + k)]
    rw [hz, zero_add]; exact sum_congr rfl fun i _ => by rw [Nat.add_assoc]
  rw [hext]
  have hR : ((n + k).factorial : ℚ) * ∑ j ∈ range (n + 1), (s n j : ℚ) * (Nat.stirlingSecond (n + j) (n + k) : ℚ) =
      (fwdDiff (1 : ℕ))^[n + k] (fun x : ℕ => (x.descFactorial n : ℚ) * (x : ℚ) ^ n) 0 := by
    rw [mul_sum, DX]
    calc ∑ j ∈ range (n + 1), ((n + k).factorial : ℚ) * ((s n j : ℚ) * (Nat.stirlingSecond (n + j) (n + k) : ℚ))
        = ∑ j ∈ range (n + 1), ∑ i ∈ range (n + k + 1),
            (s n j : ℚ) * ((-1 : ℚ) ^ (n + k - i) * (((n + k).choose i : ℚ) * (i : ℚ) ^ (n + j))) :=
          sum_congr rfl fun j _ => by have h := stir2_explicit (n + j) (n + k); rw [DX] at h; rw [← mul_sum, ← h]; ring
      _ = ∑ i ∈ range (n + k + 1), ∑ j ∈ range (n + 1),
            (s n j : ℚ) * ((-1 : ℚ) ^ (n + k - i) * (((n + k).choose i : ℚ) * (i : ℚ) ^ (n + j))) := sum_comm
      _ = _ := sum_congr rfl fun i _ => by
          rw [← stir1_poly i n, sum_mul, mul_sum, mul_sum]; exact sum_congr rfl fun j _ => by ring
  have hG := desc_mul_shift n (fun x : ℕ => (x : ℚ) ^ n) k
  have hsh : (fun x : ℕ => ((x + n : ℕ) : ℚ) ^ n) = fun x : ℕ => ((n : ℚ) + x) ^ n := funext fun x => by push_cast; ring
  rw [hsh] at hG
  have hne : ((n + k).factorial : ℚ) * (k.factorial : ℚ) ≠ 0 := by positivity
  exact mul_left_cancel₀ hne (by linear_combination ((n + k).factorial : ℚ) * T_mul_fact n k - hG - (k.factorial : ℚ) * hR)

private theorem T_stir (n k : ℕ) : T n k = ∑ m ∈ range (n + 1),
    (n.choose m : ℚ) * (n : ℚ) ^ (n - m) * (Nat.stirlingSecond m k : ℚ) := by
  apply mul_right_cancel₀ (by positivity : (k.factorial : ℚ) ≠ 0)
  rw [T_mul_fact, DX, sum_mul]
  calc ∑ i ∈ range (k + 1), (-1 : ℚ) ^ (k - i) * ((k.choose i : ℚ) * ((n : ℚ) + i) ^ n)
      = ∑ i ∈ range (k + 1), ∑ m ∈ range (n + 1),
          (n.choose m : ℚ) * (n : ℚ) ^ (n - m) * ((-1 : ℚ) ^ (k - i) * ((k.choose i : ℚ) * (i : ℚ) ^ m)) :=
        sum_congr rfl fun i _ => by rw [add_comm (n : ℚ) i, add_pow, mul_sum, mul_sum]; exact sum_congr rfl fun m _ => by ring
    _ = ∑ m ∈ range (n + 1), ∑ i ∈ range (k + 1),
          (n.choose m : ℚ) * (n : ℚ) ^ (n - m) * ((-1 : ℚ) ^ (k - i) * ((k.choose i : ℚ) * (i : ℚ) ^ m)) := sum_comm
    _ = _ := sum_congr rfl fun m _ => by have h := stir2_explicit m k; rw [DX] at h; rw [← mul_sum, ← h]; ring

private theorem SE (j m : ℕ) (h : j ≤ m) : ∑ r ∈ range (m + 1), (Nat.stirlingSecond j r : ℚ) =
    ∑ r ∈ range (j + 1), (Nat.stirlingSecond j r : ℚ) := by
  rw [show m + 1 = j + 1 + (m - j) by omega, sum_range_add]
  have hz : ∑ x ∈ range (m - j), (Nat.stirlingSecond j (j + 1 + x) : ℚ) = 0 :=
    sum_eq_zero fun x _ => by simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : j < j + 1 + x)]
  rw [hz, add_zero]

private theorem SRq (m r : ℕ) : (Nat.stirlingSecond (m + 1) (r + 1) : ℚ) =
    ∑ j ∈ range (m + 1), (m.choose j : ℚ) * (Nat.stirlingSecond j r : ℚ) := by
  have h1 := stir2_explicit (m + 1) (r + 1)
  have hp : (fun x : ℕ => (x : ℚ) ^ (m + 1)) = fun x : ℕ => (x : ℚ) * (x : ℚ) ^ m := funext fun x => by ring
  rw [hp, L1z, ← SH, DX] at h1
  have h2 : ∑ i ∈ range (r + 1), (-1 : ℚ) ^ (r - i) * ((r.choose i : ℚ) * (((i + 1 : ℕ) : ℚ)) ^ m) =
      (r.factorial : ℚ) * ∑ j ∈ range (m + 1), (m.choose j : ℚ) * (Nat.stirlingSecond j r : ℚ) := by
    rw [mul_sum]
    calc _ = ∑ i ∈ range (r + 1), ∑ j ∈ range (m + 1),
              (m.choose j : ℚ) * ((-1 : ℚ) ^ (r - i) * ((r.choose i : ℚ) * (i : ℚ) ^ j)) :=
          sum_congr rfl fun i _ => by push_cast; rw [add_pow, mul_sum, mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ = ∑ j ∈ range (m + 1), ∑ i ∈ range (r + 1),
              (m.choose j : ℚ) * ((-1 : ℚ) ^ (r - i) * ((r.choose i : ℚ) * (i : ℚ) ^ j)) := sum_comm
      _ = _ := sum_congr rfl fun j _ => by have h := stir2_explicit j r; rw [DX] at h; rw [← mul_sum, ← h]; ring
  rw [h2, Nat.factorial_succ] at h1; push_cast at h1
  exact mul_left_cancel₀ (by positivity : ((r : ℚ) + 1) * (r.factorial : ℚ) ≠ 0) (by linear_combination h1)

private theorem bellS (m : ℕ) : ∑ k ∈ range (m + 1), (Nat.stirlingSecond m k : ℚ) = (Nat.bell m : ℚ) := by
  refine Nat.strong_induction_on m fun m ih => ?_
  cases m with
  | zero => simp
  | succ m =>
    have hL : ∑ k ∈ range (m + 1 + 1), (Nat.stirlingSecond (m + 1) k : ℚ) =
        ∑ j ∈ range (m + 1), (m.choose j : ℚ) * (Nat.bell j : ℚ) := by
      rw [sum_range_succ' (fun k => (Nat.stirlingSecond (m + 1) k : ℚ)) (m + 1),
        show Nat.stirlingSecond (m + 1) 0 = 0 from rfl, Nat.cast_zero, add_zero,
        sum_congr rfl (fun r _ => SRq m r), sum_comm]
      refine sum_congr rfl fun j hj => ?_
      rw [← mul_sum, SE j m (Nat.lt_succ_iff.1 (mem_range.1 hj)), ih j (by rw [mem_range] at hj; omega)]
    rw [hL, Nat.bell_succ, ← Nat.range_succ_eq_Iic]; push_cast
    rw [← sum_range_reflect (fun j => (m.choose j : ℚ) * (Nat.bell j : ℚ)) (m + 1)]
    refine sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [show m + 1 - 1 - i = m - i by omega, Nat.choose_symm him]

private theorem conj2 (n : ℕ) : ∑ k ∈ range (n + 1), T n k = (a134980 n : ℚ) := by
  rw [sum_congr rfl (fun k _ => T_stir n k), sum_comm]; unfold a134980; push_cast
  exact sum_congr rfl fun m hm => by rw [← mul_sum, SE m n (Nat.lt_succ_iff.1 (mem_range.1 hm)), bellS m]

private theorem conj3 (n k : ℕ) :
    ∑ i ∈ range (k + 1), T n i * (k.factorial : ℚ) / ((k - i).factorial : ℚ) = ((n : ℚ) + k) ^ n := by
  have hshift := shift_eq_sum_fwdDiff_iter (1 : ℕ) (fun j : ℕ => ((n : ℚ) + j) ^ n) k 0
  simp only [smul_eq_mul, mul_one, zero_add] at hshift
  rw [hshift]
  refine sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have hT : T n i = (fwdDiff (1 : ℕ))^[i] (fun j : ℕ => ((n : ℚ) + j) ^ n) 0 / (i.factorial : ℚ) :=
    eq_div_of_mul_eq (by positivity) (T_mul_fact n i)
  have hfac : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) = (k.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  rw [hT, nsmul_eq_mul, ← hfac]
  have h1 : (i.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((k - i).factorial : ℚ) ≠ 0 := by positivity
  field

end A397048S

theorem OMA.solution : type_of% @OMA.S_oeis_a397048.main :=
  ⟨A397048S.conj1, A397048S.conj2, fun n k _ => A397048S.conj3 n k⟩
