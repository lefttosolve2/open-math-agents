import OMAStatements.S_mo_143065
import Mathlib

/-! Proof. Write `z = x + yω`; then `N z = x² + xy + 3y²` and `4 N z = (2x + y)² + 11 y²`, so `N ≥ 0` with
equality only at `0`; `N` is multiplicative, hence `O` has no zero divisors.

Key identity: for `w = a · star b` and `n = N b`, `N (a - q b) · n = X² + XY + 3Y²` where
`X = w.re - q.re · n`, `Y = w.im - q.im · n`.
* Division: rounding `q.im` and then `q.re` gives `|2Y| ≤ n`, `|2X + Y| ≤ n`, so
  `16 N(r) n ≤ 15 n² < 16 n²`.
* Remainders: `N (a - q b) < n` forces `|Y| < n` and `|2X + Y| < 2n`, so `q.im ∈ {⌊w.im/n⌋, ⌊w.im/n⌋+1}`
  and then `q.re` has two candidates: every remainder set is an explicit computable list `remList a b`.
* Chains: Boolean recursions over `remList` are sound and complete for `Chain`, and an exhaustive
  greedy checker bounds all greedy chains; the specific lengths for `A, B` are kernel computations. -/

namespace OMA.P143065

open OMA.S_mo_143065

theorem N_eq (z : O) : N z = z.re * z.re + z.re * z.im + 3 * (z.im * z.im) := by
  simp only [N, QuadraticAlgebra.norm_def]
  ring

theorem N_nonneg (z : O) : 0 ≤ N z := by
  rw [N_eq]
  nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]

theorem N_eq_zero (z : O) : N z = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [N_eq] at h
    have h1 : z.im ^ 2 = 0 := by nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
    have h1' : z.im = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    rw [h1'] at h
    have h2 : z.re ^ 2 = 0 := by nlinarith
    have h2' : z.re = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    ext
    · exact h2'
    · exact h1'
  · rintro rfl
    simp [N_eq]

theorem N_mul (z w : O) : N (z * w) = N z * N w := map_mul QuadraticAlgebra.norm z w

instance : NoZeroDivisors O := ⟨fun {x y} h => by
  have h' := congrArg N h
  rw [N_mul, (N_eq_zero 0).mpr rfl] at h'
  rcases mul_eq_zero.mp h' with h1 | h1
  · exact Or.inl ((N_eq_zero x).mp h1)
  · exact Or.inr ((N_eq_zero y).mp h1)⟩

theorem key_identity (a b q : O) :
    N (a - q * b) * N b =
      ((a * star b).re - q.re * N b) ^ 2 +
        ((a * star b).re - q.re * N b) * ((a * star b).im - q.im * N b) +
        3 * ((a * star b).im - q.im * N b) ^ 2 := by
  simp only [N_eq, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  ring

theorem bound_aux (n v y : ℤ) (hn : 0 < n) (h1 : -n < v - y * n) (h2 : v - y * n < n) :
    y = v / n ∨ y = v / n + 1 := by
  have m1 := Int.emod_nonneg v hn.ne'
  have m2 := Int.emod_lt_of_pos v hn
  have d1 := Int.mul_ediv_add_emod v n
  have e1 : v / n ≤ y := by
    by_contra h
    have h' : (0 : ℤ) ≤ v / n - 1 - y := by omega
    nlinarith [mul_nonneg h' hn.le]
  have e2 : y ≤ v / n + 1 := by
    by_contra h
    have h' : (0 : ℤ) ≤ y - v / n - 2 := by omega
    nlinarith [mul_nonneg h' hn.le]
  omega

/-- The (at most four) candidate remainders of `a` divided by `b`. -/
def remList (a b : O) : List O :=
  ([(a * star b).im / N b, (a * star b).im / N b + 1].flatMap fun q2 =>
    [(2 * (a * star b).re + ((a * star b).im - q2 * N b)) / (2 * N b),
      (2 * (a * star b).re + ((a * star b).im - q2 * N b)) / (2 * N b) + 1].map
      fun q1 => a - (⟨q1, q2⟩ : O) * b).filter (fun r => decide (N r < N b))

theorem rem_iff (a b r : O) : IsRem a b r ↔ r ∈ remList a b := by
  constructor
  · rintro ⟨⟨q, hq⟩, hN⟩
    have hr : r = a - q * b := by rw [hq]; ring
    have hn : 0 < N b := lt_of_le_of_lt (N_nonneg r) hN
    have key := key_identity a b q
    rw [← hr] at key
    have hlt : ((a * star b).re - q.re * N b) ^ 2 +
        ((a * star b).re - q.re * N b) * ((a * star b).im - q.im * N b) +
        3 * ((a * star b).im - q.im * N b) ^ 2 < N b * N b := by
      rw [← key]
      exact mul_lt_mul_of_pos_right hN hn
    have hY1 : -N b < (a * star b).im - q.im * N b := by
      nlinarith [sq_nonneg (2 * ((a * star b).re - q.re * N b) + ((a * star b).im - q.im * N b))]
    have hY2 : (a * star b).im - q.im * N b < N b := by
      nlinarith [sq_nonneg (2 * ((a * star b).re - q.re * N b) + ((a * star b).im - q.im * N b))]
    have hZ1 : -(2 * N b) < (2 * (a * star b).re + ((a * star b).im - q.im * N b)) -
        q.re * (2 * N b) := by
      nlinarith [sq_nonneg ((a * star b).im - q.im * N b)]
    have hZ2 : (2 * (a * star b).re + ((a * star b).im - q.im * N b)) - q.re * (2 * N b) <
        2 * N b := by
      nlinarith [sq_nonneg ((a * star b).im - q.im * N b)]
    have bi := bound_aux (N b) ((a * star b).im) q.im hn hY1 hY2
    have br := bound_aux (2 * N b) (2 * (a * star b).re + ((a * star b).im - q.im * N b)) q.re
      (by linarith) hZ1 hZ2
    unfold remList
    rw [List.mem_filter, decide_eq_true_eq]
    refine ⟨?_, hN⟩
    rw [List.mem_flatMap]
    refine ⟨q.im, ?_, ?_⟩
    · rcases bi with h | h <;> simp [h]
    · rw [List.mem_map]
      refine ⟨q.re, ?_, ?_⟩
      · rcases br with h | h <;> simp [h]
      · rw [hr]
  · intro h
    unfold remList at h
    rw [List.mem_filter, decide_eq_true_eq, List.mem_flatMap] at h
    obtain ⟨⟨q2, -, hm⟩, hN⟩ := h
    rw [List.mem_map] at hm
    obtain ⟨q1, -, rfl⟩ := hm
    exact ⟨⟨⟨q1, q2⟩, by ring⟩, hN⟩

/-- `chainB g k a b`: there is a (greedy if `g`) Euclid chain of length exactly `k` from `a, b`. -/
def chainB (g : Bool) : ℕ → O → O → Bool
  | 0, _, _ => false
  | 1, a, b => decide ((0 : O) ∈ remList a b)
  | k + 2, a, b => (remList a b).any fun r =>
      decide (r ≠ 0) && (!g || (remList a b).all (fun r' => decide (N r ≤ N r'))) &&
        chainB g (k + 1) b r

theorem chainB_sound (g : Bool) : ∀ k a b, chainB g k a b = true → Chain g a b k
  | 0, a, b, h => by simp [chainB] at h
  | 1, a, b, h => by
    simp only [chainB, decide_eq_true_eq] at h
    exact Chain.last ((rem_iff a b 0).mpr h)
  | k + 2, a, b, h => by
    simp only [chainB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨r, hr, ⟨hr0, hg⟩, hc⟩ := h
    refine Chain.step ((rem_iff a b r).mpr hr) hr0 ?_ (chainB_sound g (k + 1) b r hc)
    intro hgt r' hr'
    rw [hgt] at hg
    simp only [Bool.not_true, Bool.false_or, List.all_eq_true, decide_eq_true_eq] at hg
    exact hg r' ((rem_iff a b r').mp hr')

theorem chainB_complete (g : Bool) {a b : O} {k : ℕ} (h : Chain g a b k) :
    chainB g k a b = true := by
  induction h with
  | last h0 =>
    simp only [chainB, decide_eq_true_eq]
    exact (rem_iff _ _ 0).mp h0
  | @step a b r k hr hr0 hg hc ih =>
    cases k with
    | zero => simp [chainB] at ih
    | succ k =>
      simp only [chainB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨r, (rem_iff a b r).mp hr, ⟨hr0, ?_⟩, ih⟩
      cases g with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_or, List.all_eq_true, decide_eq_true_eq]
        intro r' hr'
        exact hg rfl r' ((rem_iff a b r').mpr hr')

/-- `allGreedy fuel a b L`: every greedy Euclid chain from `a, b` has length `L`. -/
def allGreedy : ℕ → O → O → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, a, b, L =>
    if (0 : O) ∈ remList a b then L == 1
    else decide (2 ≤ L) && (remList a b).all (fun r =>
      !((remList a b).all (fun r' => decide (N r ≤ N r'))) || allGreedy fuel b r (L - 1))

theorem allGreedy_spec : ∀ fuel a b L, allGreedy fuel a b L = true →
    ∀ k, Chain true a b k → k = L
  | 0, a, b, L, h, _, _ => by simp [allGreedy] at h
  | fuel + 1, a, b, L, h, k, hc => by
    cases hc with
    | last h0 =>
      have hm := (rem_iff a b 0).mp h0
      simp only [allGreedy, hm, if_true, beq_iff_eq] at h
      exact h.symm
    | @step _ _ r k' hr hr0 hg hc' =>
      have hm := (rem_iff a b r).mp hr
      by_cases h0 : (0 : O) ∈ remList a b
      · exfalso
        have := hg rfl 0 ((rem_iff a b 0).mpr h0)
        rw [(N_eq_zero 0).mpr rfl] at this
        exact hr0 ((N_eq_zero r).mp (le_antisymm this (N_nonneg r)))
      · simp only [allGreedy, h0, if_false, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true] at h
        obtain ⟨hL, hall⟩ := h
        have hgood : (remList a b).all (fun r' => decide (N r ≤ N r')) = true := by
          simp only [List.all_eq_true, decide_eq_true_eq]
          intro r' hr'
          exact hg rfl r' ((rem_iff a b r').mpr hr')
        have h2 := hall r hm
        rw [hgood, Bool.not_true, Bool.false_or] at h2
        have := allGreedy_spec fuel b r (L - 1) h2 k' hc'
        omega

end OMA.P143065

open OMA.S_mo_143065 OMA.P143065 in
theorem OMA.solution : type_of% @OMA.S_mo_143065.main := by
  refine ⟨NoZeroDivisors.to_isDomain O, fun z => ⟨N_nonneg z, N_eq_zero z⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hb
    have hn : 0 < N b := lt_of_le_of_ne (N_nonneg b) (fun h => hb ((N_eq_zero b).mp h.symm))
    let q2 : ℤ := (2 * (a * star b).im + N b) / (2 * N b)
    let q1 : ℤ := (2 * (a * star b).re + ((a * star b).im - q2 * N b) + N b) / (2 * N b)
    refine ⟨⟨q1, q2⟩, a - ⟨q1, q2⟩ * b, by ring, ?_⟩
    have key := key_identity a b ⟨q1, q2⟩
    have m1 := Int.emod_nonneg (2 * (a * star b).im + N b) (by omega : 2 * N b ≠ 0)
    have m2 := Int.emod_lt_of_pos (2 * (a * star b).im + N b) (by omega : 0 < 2 * N b)
    have d1 := Int.mul_ediv_add_emod (2 * (a * star b).im + N b) (2 * N b)
    have m3 := Int.emod_nonneg (2 * (a * star b).re + ((a * star b).im - q2 * N b) + N b)
      (by omega : 2 * N b ≠ 0)
    have m4 := Int.emod_lt_of_pos (2 * (a * star b).re + ((a * star b).im - q2 * N b) + N b)
      (by omega : 0 < 2 * N b)
    have d2 := Int.mul_ediv_add_emod (2 * (a * star b).re + ((a * star b).im - q2 * N b) + N b)
      (2 * N b)
    have eY : 2 * ((a * star b).im - q2 * N b) =
        (2 * (a * star b).im + N b) % (2 * N b) - N b := by
      linear_combination -d1
    have eZ : 2 * ((a * star b).re - q1 * N b) + ((a * star b).im - q2 * N b) =
        (2 * (a * star b).re + ((a * star b).im - q2 * N b) + N b) % (2 * N b) - N b := by
      linear_combination -d2
    dsimp only at key
    have hlt : N (a - ⟨q1, q2⟩ * b) * N b < N b * N b := by
      rw [key]
      nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ N b - 2 * ((a * star b).im - q2 * N b))
          (by omega : (0 : ℤ) ≤ N b + 2 * ((a * star b).im - q2 * N b)),
        mul_nonneg (by omega : (0 : ℤ) ≤ N b - (2 * ((a * star b).re - q1 * N b) +
            ((a * star b).im - q2 * N b)))
          (by omega : (0 : ℤ) ≤ N b + (2 * ((a * star b).re - q1 * N b) +
            ((a * star b).im - q2 * N b)))]
    exact lt_of_mul_lt_mul_right hlt hn.le
  · exact chainB_sound false 5 A B (by decide +kernel)
  · intro k hk
    have := chainB_complete false hk
    by_contra hlt
    push Not at hlt
    interval_cases k <;> revert this <;> decide +kernel
  · exact chainB_sound true 6 A B (by decide +kernel)
  · exact allGreedy_spec 10 A B 6 (by decide +kernel)
