import OMAStatements.S_mo_233457
import Mathlib

open Finset

private def denominator (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => denominator q n * (q ^ n * (q ^ (n + 1) - 1))

private theorem denominator_cast (q : ℕ) (hq : 2 ≤ q) (n : ℕ) :
    (denominator q n : ℝ) = ∏ k ∈ range n, ((q : ℝ) ^ n - (q : ℝ) ^ k) := by
  have hq' : (1 : ℕ) ≤ q := by omega
  induction n with
  | zero => simp [denominator]
  | succ n ih =>
    rw [denominator, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (one_le_pow₀ hq'), Nat.cast_one, Nat.cast_pow, ih,
      prod_range_succ']
    simp only [pow_zero, pow_succ' _ (n := n), pow_succ' _ (n := _)]
    simp only [← mul_sub, prod_mul_distrib, prod_const, card_range]
    ring

private theorem ratio_bound (q : ℕ) (hq : 2 ≤ q) (n : ℕ) :
    n + 1 ≤ q ^ n * (q ^ (n + 1) - 1) := by
  have hp (k : ℕ) : k + 1 ≤ q ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have := Nat.mul_le_mul ih hq
      omega
  have h : 1 ≤ q ^ (n + 1) - 1 := by have := hp (n + 1); omega
  exact (hp n).trans (Nat.le_mul_of_pos_right _ (by omega))

private theorem denominator_pos (q : ℕ) (hq : 2 ≤ q) (n : ℕ) :
    0 < denominator q n := by
  induction n with
  | zero => simp [denominator]
  | succ n ih =>
    have := ratio_bound q hq n
    exact Nat.mul_pos ih (by omega)

private theorem tail_bound (q : ℕ) (hq : 2 ≤ q) (N : ℕ) (hN : 1 ≤ N) (j : ℕ) :
    denominator q N * 2 ^ j ≤ denominator q (j + N) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, show j + 1 + N = j + N + 1 by omega, denominator]
    exact Nat.mul_le_mul ih ((show 2 ≤ j + N + 1 by omega).trans (ratio_bound q hq _))

private theorem denominator_dvd {q k n : ℕ} (h : k ≤ n) : denominator q k ∣ denominator q n := by
  induction n, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ n _ ih => exact ih.trans (dvd_mul_right _ _)

theorem OMA.solution : type_of% @OMA.S_mo_233457.main := by
  intro q hq
  simp_rw [← denominator_cast q hq]
  let f (n : ℕ) : ℝ := 1 / (denominator q n : ℝ)
  change Irrational (∑' n, f n)
  have hpos (n : ℕ) : (0 : ℝ) < denominator q n := by
    exact_mod_cast denominator_pos q hq n
  have hfpos (n : ℕ) : 0 < f n := one_div_pos.mpr (hpos n)
  have htail (N : ℕ) (hN : 1 ≤ N) :
      Summable (fun j => f (j + N)) ∧ (∑' j, f (j + N)) ≤ 2 / (denominator q N : ℝ) := by
    have hgeom (j : ℕ) : f (j + N) ≤ (1 / (denominator q N : ℝ)) * (1 / 2) ^ j := by
      have h : (denominator q N : ℝ) * 2 ^ j ≤ denominator q (j + N) := by
        exact_mod_cast tail_bound q hq N hN j
      have hp : 0 < (denominator q N : ℝ) * 2 ^ j :=
        mul_pos (hpos N) (pow_pos (by norm_num) _)
      dsimp [f]
      simpa only [div_pow, one_pow, div_mul_div_comm, one_mul] using
        one_div_le_one_div_of_le hp h
    have hs := summable_geometric_two.mul_left (1 / (denominator q N : ℝ))
    have ht := hs.of_nonneg_of_le (fun j => (hfpos _).le) hgeom
    refine ⟨ht, (ht.tsum_le_tsum hgeom hs).trans_eq ?_⟩
    rw [tsum_mul_left, tsum_geometric_two]
    ring
  have hs : Summable f := (summable_nat_add_iff 1).1 (htail 1 le_rfl).1
  intro h
  obtain ⟨a, ha⟩ := h
  let N := 2 * a.den + 1
  let D := denominator q N
  have hD : (0 : ℝ) < D := hpos N
  have hA : (0 : ℝ) < a.den := by exact_mod_cast a.den_pos
  have hN : 1 ≤ N := by omega
  have hbound : (2 * (a.den : ℝ)) * D < denominator q (N + 1) := by
    have hr : (2 * a.den : ℝ) < (q : ℝ) ^ N * ((q ^ (N + 1) - 1 : ℕ) : ℝ) := by
      have : 2 * a.den < q ^ N * (q ^ (N + 1) - 1) :=
        (show 2 * a.den < N + 1 by omega).trans_le (ratio_bound q hq N)
      exact_mod_cast this
    have hstep : (denominator q (N + 1) : ℝ) =
        D * ((q : ℝ) ^ N * ((q ^ (N + 1) - 1 : ℕ) : ℝ)) := by
      simp only [D, denominator, Nat.cast_mul, Nat.cast_pow]
    rw [hstep]
    simpa only [mul_comm] using mul_lt_mul_of_pos_left hr hD
  have hpartial : ((D : ℝ) * ∑ k ∈ range (N + 1), f k) =
      ((∑ k ∈ range (N + 1), D / denominator q k) : ℕ) := by
    rw [mul_sum, Nat.cast_sum]
    apply sum_congr rfl
    intro k hk
    have hd : denominator q k ∣ D := denominator_dvd (by simpa using (mem_range.mp hk))
    obtain ⟨r, hr⟩ := hd
    have hk0 := (denominator_pos q hq k).ne'
    have hk0' := (hpos k).ne'
    simp only [f, hr, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk0), Nat.cast_mul]
    field_simp
  have hRat : (a.den : ℝ) * (∑' n, f n) = a.num := by
    rw [← ha, Rat.cast_def]
    field_simp
  let tail := ∑' j, f (j + (N + 1))
  have hTail : Summable (fun j => f (j + (N + 1))) ∧
      tail ≤ 2 / (denominator q (N + 1) : ℝ) := htail (N + 1) (by omega)
  have hp : 0 < tail :=
    hTail.1.tsum_pos (fun j => (hfpos _).le) 0 (hfpos _)
  have hab : (a.den : ℝ) * (D : ℝ) * tail < 1 := by
    calc
      _ ≤ ((a.den : ℝ) * (D : ℝ)) * (2 / (denominator q (N + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left hTail.2 (by positivity)
      _ < 1 := by
        rw [← mul_div_assoc, div_lt_one (hpos _)]
        nlinarith only [hbound]
  let m : ℤ := (D : ℤ) * a.num - (a.den : ℤ) *
    ((∑ k ∈ range (N + 1), D / denominator q k : ℕ) : ℤ)
  have hm : (m : ℝ) = (a.den : ℝ) * (D : ℝ) * tail := by
    have hspl : (∑ k ∈ range (N + 1), f k) + tail = ∑' n, f n :=
      hs.sum_add_tsum_nat_add _
    simp only [m, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [← hpartial, ← hRat, ← hspl]
    ring
  have hm0 : (0 : ℝ) < m := by rw [hm]; positivity
  have hm1 : (m : ℝ) < 1 := hm ▸ hab
  have hm0' : 0 < m := by exact_mod_cast hm0
  have hm1' : m < 1 := by exact_mod_cast hm1
  omega
