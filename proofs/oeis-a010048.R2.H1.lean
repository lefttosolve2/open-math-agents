import OMAReductions.R_oeis_a010048_R2

namespace OMA.S_oeis_a010048

open Polynomial Finset

lemma fib_pos_of_pos {i : ℕ} (h : 0 < i) : 0 < Nat.fib i := Nat.fib_pos.mpr h

lemma prodFib_pos (k : ℕ) : 0 < ∏ i ∈ Finset.range k, Nat.fib (i + 1) := by
  apply Finset.prod_pos
  intro i _
  exact fib_pos_of_pos (Nat.succ_pos i)

def A (n k : ℕ) : ℕ := ∏ i ∈ Finset.range k, Nat.fib (n - i)

def B (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, Nat.fib (i + 1)

lemma A_eq (n k : ℕ) : A n k = ∏ i ∈ Finset.range k, Nat.fib (n - i) := rfl
lemma B_eq (k : ℕ) : B k = ∏ i ∈ Finset.range k, Nat.fib (i + 1) := rfl

lemma B_succ (k : ℕ) : B (k + 1) = B k * Nat.fib (k + 1) := by
  rw [B_eq (k + 1), B_eq k, Finset.prod_range_succ]

lemma A_self (n : ℕ) : A n n = B n := by
  rw [A_eq, B_eq, ← Finset.prod_range_reflect (fun i => Nat.fib (i + 1)) n]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' : j < n := Finset.mem_range.mp hj
  congr 1
  omega

lemma A_mul_B (n k : ℕ) (hk : k ≤ n) : A n k * B (n - k) = B n := by
  induction k with
  | zero => simp [A_eq, B_eq]
  | succ k ih =>
    have hk' : k ≤ n := by omega
    have hlt : k < n := by omega
    have hB : B (n - k) = B (n - k - 1) * Nat.fib (n - k) := by
      have h1 : 1 ≤ n - k := by omega
      conv_lhs => rw [← Nat.sub_add_cancel h1]
      rw [B_succ, show (n - k - 1) + 1 = n - k from by omega]
    have hA : A n (k + 1) = A n k * Nat.fib (n - k) := by
      rw [A_eq, A_eq, Finset.prod_range_succ]
    have hk1 : n - (k + 1) = n - k - 1 := by omega
    rw [hk1, hA]
    calc
      (A n k * Nat.fib (n - k)) * B (n - k - 1)
          = A n k * (B (n - k - 1) * Nat.fib (n - k)) := by ring
      _ = A n k * B (n - k) := by rw [← hB]
      _ = B n := ih hk'

lemma A_mul_B' (n k : ℕ) (hk : k ≤ n) : A n (n - k) * B k = B n := by
  have h := A_mul_B n (n - k) (Nat.sub_le n k)
  rwa [Nat.sub_sub_self hk] at h

lemma cast_div_bounds (a b : ℕ) (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) - 1 < ((a / b : ℕ) : ℚ) ∧ ((a / b : ℕ) : ℚ) ≤ (a : ℚ) / (b : ℚ) := by
  have hbq : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  constructor
  · have h1 : a < b * (a / b + 1) := by
      have h2 : b * (a / b) + a % b = a := Nat.div_add_mod a b
      have h3 : a % b < b := Nat.mod_lt a hb
      nlinarith
    have h1q : (a : ℚ) < (b : ℚ) * (((a / b : ℕ) : ℚ) + 1) := by
      exact_mod_cast h1
    have h2q : (a : ℚ) / (b : ℚ) < ((a / b : ℕ) : ℚ) + 1 := by
      rw [div_lt_iff₀ hbq]
      linarith
    linarith
  · exact Nat.cast_div_le

lemma fibonomial_symm (n k : ℕ) (hk : k ≤ n) : fibonomial n k = fibonomial n (n - k) := by
  have hBk : 0 < B k := prodFib_pos k
  have hBnk : 0 < B (n - k) := prodFib_pos (n - k)
  have hBkq : (B k : ℚ) ≠ 0 := by exact_mod_cast hBk.ne'
  have hBnkq : (B (n - k) : ℚ) ≠ 0 := by exact_mod_cast hBnk.ne'
  have hAk : (A n k : ℚ) * (B (n - k) : ℚ) = (B n : ℚ) := by
    have h := A_mul_B n k hk
    exact_mod_cast h
  have hAnk : (A n (n - k) : ℚ) * (B k : ℚ) = (B n : ℚ) := by
    have h := A_mul_B' n k hk
    exact_mod_cast h
  have hq : (A n k : ℚ) / (B k : ℚ) = (A n (n - k) : ℚ) / (B (n - k) : ℚ) := by
    rw [div_eq_div_iff hBkq hBnkq]
    rw [hAk, hAnk]
  have hk_b := cast_div_bounds (A n k) (B k) hBk
  have hnk_b := cast_div_bounds (A n (n - k)) (B (n - k)) hBnk
  have hfk : (fibonomial n k : ℚ) = ((A n k / B k : ℕ) : ℚ) := rfl
  have hfnk : (fibonomial n (n - k) : ℚ) = ((A n (n - k) / B (n - k) : ℕ) : ℚ) := rfl
  have hle_k : (fibonomial n k : ℚ) ≤ (A n k : ℚ) / (B k : ℚ) := by
    rw [hfk]; exact hk_b.2
  have hgt_k : (A n k : ℚ) / (B k : ℚ) - 1 < (fibonomial n k : ℚ) := by
    rw [hfk]; exact hk_b.1
  have hle_nk : (fibonomial n (n - k) : ℚ) ≤ (A n (n - k) : ℚ) / (B (n - k) : ℚ) := by
    rw [hfnk]; exact hnk_b.2
  have hgt_nk : (A n (n - k) : ℚ) / (B (n - k) : ℚ) - 1 < (fibonomial n (n - k) : ℚ) := by
    rw [hfnk]; exact hnk_b.1
  have hle_nk' : (fibonomial n (n - k) : ℚ) ≤ (A n k : ℚ) / (B k : ℚ) := by
    rw [hq]; exact hle_nk
  have hgt_nk' : (A n k : ℚ) / (B k : ℚ) - 1 < (fibonomial n (n - k) : ℚ) := by
    rw [hq]; exact hgt_nk
  have hcast : ((fibonomial n k : ℕ) : ℚ) = ((fibonomial n (n - k) : ℕ) : ℚ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : fibonomial n k < fibonomial n (n - k) := Nat.cast_lt.mp hlt
      have h2 : ((fibonomial n (n - k) : ℕ) : ℚ) ≤ (A n k : ℚ) / (B k : ℚ) := hle_nk'
      have h3 : (A n k : ℚ) / (B k : ℚ) < ((fibonomial n k : ℕ) : ℚ) + 1 := by linarith [hgt_k]
      have h4 : ((fibonomial n k : ℕ) : ℚ) + 1 ≤ ((fibonomial n (n - k) : ℕ) : ℚ) := by
        have := Nat.succ_le_of_lt h1
        exact_mod_cast this
      linarith [h2, h3, h4]
    · have h1 : fibonomial n (n - k) < fibonomial n k := Nat.cast_lt.mp hlt
      have h2 : ((fibonomial n k : ℕ) : ℚ) ≤ (A n k : ℚ) / (B k : ℚ) := hle_k
      have h3 : (A n k : ℚ) / (B k : ℚ) < ((fibonomial n (n - k) : ℕ) : ℚ) + 1 := by linarith [hgt_nk']
      have h4 : ((fibonomial n (n - k) : ℕ) : ℚ) + 1 ≤ ((fibonomial n k : ℕ) : ℚ) := by
        have := Nat.succ_le_of_lt h1
        exact_mod_cast this
      linarith [h2, h3, h4]
  exact Nat.cast_injective hcast
-- ===== Part 3: the polynomial argument =====

lemma coeff_fibPoly (n N : ℕ) :
    (fibPoly n).coeff N = ∑ k ∈ Finset.range (n + 1), (if N = k then (fibonomial n k : ℚ) else 0) := by
  simp [fibPoly]

lemma fibonomial_self (n : ℕ) : fibonomial n n = 1 := by
  have h : fibonomial n n = A n n / B n := rfl
  rw [h, A_self n]
  exact Nat.div_self (prodFib_pos n)

lemma natDegree_fibPoly (n : ℕ) : (fibPoly n).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_fibPoly]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : k ≤ n := by
      have := Finset.mem_range.mp hk
      omega
    have hNk : N ≠ k := by omega
    simp [hNk]
  · rw [coeff_fibPoly]
    have hsum : (∑ k ∈ Finset.range (n + 1), (if n = k then (fibonomial n k : ℚ) else 0)) = 1 := by
      rw [Finset.sum_eq_single n]
      · simp [fibonomial_self n]
      · intro b hb hbn
        simp [Ne.symm hbn]
      · intro hn
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
    rw [hsum]
    exact one_ne_zero

lemma neg_one_pow_sub (n j : ℕ) (hn : Odd n) (hj : j ≤ n) :
    (-1 : ℚ) ^ (n - j) = -((-1 : ℚ) ^ j) := by
  have h1 : (-1 : ℚ) ^ (n - j) * (-1 : ℚ) ^ j = (-1 : ℚ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have h2 : (-1 : ℚ) ^ n = -1 := Odd.neg_one_pow hn
  have h3 : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨j, by ring⟩
  have h1' : (-1 : ℚ) ^ (n - j) * (-1 : ℚ) ^ j = -1 := by rw [h1, h2]
  calc (-1 : ℚ) ^ (n - j)
      = (((-1 : ℚ) ^ (n - j) * (-1 : ℚ) ^ j) * (-1 : ℚ) ^ j) := by
          rw [mul_assoc, h3, mul_one]
    _ = -((-1 : ℚ) ^ j) := by rw [h1']; ring

lemma alt_sum_zero (n : ℕ) (hn : Odd n) :
    (∑ k ∈ Finset.range (n + 1), (fibonomial n k : ℚ) * (-1 : ℚ) ^ k) = 0 := by
  set f : ℕ → ℚ := fun k => (fibonomial n k : ℚ) * (-1 : ℚ) ^ k with hf
  have hreflect : (∑ k ∈ Finset.range (n + 1), f k) = ∑ k ∈ Finset.range (n + 1), f (n - k) := by
    rw [← Finset.sum_range_reflect f (n + 1)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < n + 1 := Finset.mem_range.mp hj
    congr 1
  have hneg : (∑ k ∈ Finset.range (n + 1), f (n - k)) = -∑ k ∈ Finset.range (n + 1), f k := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ n := by
      have := Finset.mem_range.mp hj
      omega
    have hsymm : (fibonomial n (n - j) : ℚ) = (fibonomial n j : ℚ) := by
      have h := fibonomial_symm n j hjle
      exact_mod_cast h.symm
    have hsign := neg_one_pow_sub n j hn hjle
    simp only [hf]
    rw [hsymm, hsign]
    ring
  have hfix : (∑ k ∈ Finset.range (n + 1), f k) = -(∑ k ∈ Finset.range (n + 1), f k) :=
    hreflect.trans hneg
  have h2 : (2 : ℚ) * (∑ k ∈ Finset.range (n + 1), f k) = 0 := by linarith
  have hzero := (mul_eq_zero.mp h2).resolve_left (by norm_num)
  simpa [hf] using hzero

lemma eval_neg_one_fibPoly (n : ℕ) (hn : Odd n) :
    Polynomial.eval (-1) (fibPoly n) = 0 := by
  have heval : Polynomial.eval (-1) (fibPoly n)
      = ∑ k ∈ Finset.range (n + 1), (fibonomial n k : ℚ) * (-1 : ℚ) ^ k := by
    simp [fibPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow]
  rw [heval]
  exact alt_sum_zero n hn

lemma dvd_fibPoly (n : ℕ) (hn : Odd n) :
    (Polynomial.X - Polynomial.C (-1) : ℚ[X]) ∣ fibPoly n := by
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
  exact eval_neg_one_fibPoly n hn

theorem H1 (n : ℕ) (hn : Odd n) (hn1 : 1 < n) : ¬ Irreducible (fibPoly n) := by
  intro hirr
  obtain ⟨q, hq⟩ := dvd_fibPoly n hn
  have hdeg : (fibPoly n).natDegree = n := natDegree_fibPoly n
  have hXne : (Polynomial.X - Polynomial.C (-1) : ℚ[X]) ≠ 0 := by
    intro h
    have h2 : (Polynomial.X - Polynomial.C (-1) : ℚ[X]).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C (-1)
    rw [h, Polynomial.natDegree_zero] at h2
    exact one_ne_zero h2.symm
  have hq0 : q ≠ 0 := by
    intro hq0
    have hzero : fibPoly n = 0 := by rw [hq, hq0, mul_zero]
    have : n = 0 := by rw [← hdeg, hzero, Polynomial.natDegree_zero]
    omega
  have hdegq : q.natDegree = n - 1 := by
    have hmul := Polynomial.natDegree_mul hXne hq0
    have hmul' : (fibPoly n).natDegree = (Polynomial.X - Polynomial.C (-1) : ℚ[X]).natDegree + q.natDegree := by
      rw [hq]
      exact hmul
    rw [hdeg, Polynomial.natDegree_X_sub_C] at hmul'
    omega
  have hXunit : ¬ IsUnit (Polynomial.X - Polynomial.C (-1) : ℚ[X]) := by
    intro hu
    have hd : (Polynomial.X - Polynomial.C (-1) : ℚ[X]).degree = 0 :=
      (Polynomial.isUnit_iff_degree_eq_zero).mp hu
    have hd1 : (Polynomial.X - Polynomial.C (-1) : ℚ[X]).degree = (1 : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hXne, Polynomial.natDegree_X_sub_C]
      norm_num
    rw [hd1] at hd
    norm_num at hd
  have hqunit : ¬ IsUnit q := by
    intro hu
    have hd : q.degree = 0 := (Polynomial.isUnit_iff_degree_eq_zero).mp hu
    have hcoedeg : q.degree = ((q.natDegree : ℕ) : WithBot ℕ) := Polynomial.degree_eq_natDegree hq0
    rw [hcoedeg] at hd
    have hqnd : q.natDegree = 0 := by
      by_contra hne
      have hpos : 0 < q.natDegree := Nat.pos_of_ne_zero hne
      have hlt : (0 : WithBot ℕ) < ((q.natDegree : ℕ) : WithBot ℕ) := by
        exact_mod_cast hpos
      rw [hd] at hlt
      exact lt_irrefl (0 : WithBot ℕ) hlt
    omega
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · exact hXunit hu
  · exact hqunit hu

end OMA.S_oeis_a010048

theorem OMA.solution : OMA.R_oeis_a010048_R2.H1 := by
  intro n hn hn1
  exact OMA.S_oeis_a010048.H1 n hn hn1
