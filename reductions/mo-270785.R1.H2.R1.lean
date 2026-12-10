import OMAReductions.R_mo_270785_R1

/-!
Touchard's congruence for the complementary Bell numbers gives a recurrence of order
`p` modulo each prime `p`. The calculation below uses the ordinary formal series of
the recurrence, so it applies in positive characteristic without dividing by factorials.
-/

namespace OMA.R_mo_270785_R1_H2_R1

open Finset

private def bell : ℕ → ℤ :=
  Nat.strongRec fun n prev =>
    if h : n = 0 then 1 else
      -∑ k ∈ range n, ((n - 1).choose k : ℤ) * prev (n - 1 - k) (by omega)

private theorem bell_zero : bell 0 = 1 := by
  rw [bell, Nat.strongRec_eq]
  simp

private theorem bell_succ (n : ℕ) :
    bell (n + 1) = -∑ k ∈ range (n + 1), (n.choose k : ℤ) * bell (n - k) := by
  conv_lhs => rw [bell, Nat.strongRec_eq]
  simp only [Nat.add_one_ne_zero, Nat.add_sub_cancel]
  rfl

private theorem eq_bell (b : ℕ → ℤ) (h0 : b 0 = 1)
    (hrec : ∀ n, b (n + 1) = -∑ k ∈ range (n + 1), (n.choose k : ℤ) * b (n - k))
    (n : ℕ) : b n = bell n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [h0, bell_zero]
    | succ n =>
      rw [hrec, bell_succ]
      congr 1
      apply sum_congr rfl
      intro k hk
      rw [ih _ (by omega)]

private theorem bell_initial :
    bell 1 = -1 ∧ bell 2 = 0 ∧ bell 3 = 1 ∧ bell 4 = 1 ∧
      bell 5 = -2 ∧ bell 6 = -9 ∧ bell 7 = -9 := by
  decide +kernel

private theorem coeff_binomial {R : Type*} [CommRing R] (n k : ℕ) :
    PowerSeries.coeff k ((PowerSeries.X + 1 : PowerSeries R) ^ n) = (n.choose k : R) := by
  rw [← Polynomial.coe_X, ← Polynomial.coe_one, ← Polynomial.coe_add, ← Polynomial.coe_pow,
    Polynomial.coeff_coe, Polynomial.coeff_X_add_one_pow]

private theorem coeff_twist {R : Type*} [CommRing R] (b : ℕ → R) (n m : ℕ) :
    PowerSeries.coeff (n + m)
        (((PowerSeries.X + 1 : PowerSeries R) ^ n) * PowerSeries.mk b) =
      ∑ k ∈ range (n + 1), (n.choose k : R) * b (n + m - k) := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_binomial, PowerSeries.coeff_mk]
  symm
  apply sum_subset
  · intro k hk
    simp only [mem_range] at hk ⊢
    omega
  · intro k _ hk
    have hnk : n < k := by simpa [mem_range] using hk
    simp [Nat.choose_eq_zero_of_lt hnk]

private theorem touchard (p : ℕ) [Fact p.Prime]
    (hbase : (bell p : ZMod p) = (bell 1 : ZMod p) - (bell 0 : ZMod p)) (n : ℕ) :
    (bell (n + p) : ZMod p) = (bell (n + 1) : ZMod p) - (bell n : ZMod p) := by
  let b : ℕ → ZMod p := fun k => (bell k : ZMod p)
  let X : PowerSeries (ZMod p) := PowerSeries.X
  let S : ℕ → PowerSeries (ZMod p) := fun k => (X + 1) ^ k * PowerSeries.mk b
  let c := PowerSeries.coeff (R := ZMod p)
  have hrec (k : ℕ) : b (k + 1) = -c k (S k) := by
    change (bell (k + 1) : ZMod p) = -c k (S k)
    rw [bell_succ]
    push_cast
    simpa [X, S, c, b] using congrArg Neg.neg (coeff_twist b k 0).symm
  have freshman : (X + 1) ^ p = X ^ p + 1 := by
    have h := congrArg (fun f : Polynomial (ZMod p) => (f : PowerSeries (ZMod p)))
      (add_pow_char (Polynomial.X : Polynomial (ZMod p)) 1 p)
    simpa only [X, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_one,
      Polynomial.coe_pow, one_pow] using h
  have shift (k : ℕ) : S (k + p) = S k * X ^ p + S k := by
    dsimp [S]
    rw [pow_add, freshman]
    ring
  have succ (k : ℕ) : S (k + 1) = S k * X + S k := by
    dsimp [S]
    rw [pow_succ]
    ring
  change b (n + p) = b (n + 1) - b n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [b] using hbase
    | succ n =>
      have hfold (m : ℕ) : c (n + m) (S n) =
          ∑ k ∈ range (n + 1), (n.choose k : ZMod p) * b (n + m - k) :=
        coeff_twist b n m
      have hdiff : c (n + p) (S n) = c (n + 1) (S n) - c n (S n) := by
        simpa only [Nat.add_zero] using (show c (n + p) (S n) =
            c (n + 1) (S n) - c (n + 0) (S n) from by
          rw [hfold p, hfold 1, hfold 0, ← sum_sub_distrib]
          refine sum_congr rfl fun k hk => ?_
          have hk' := mem_range.mp hk
          rw [show n + p - k = (n - k) + p by omega,
            show n + 1 - k = (n - k) + 1 by omega, ih (n - k) (by omega), mul_sub]
          simp only [Nat.add_zero])
      rw [show n + 1 + p = n + p + 1 by omega, hrec (n + p), hrec (n + 1), hrec n,
        shift, succ, map_add, map_add]
      change -(_ + _) = -(_ + _) - -_
      have hpow : c (n + p) (S n * X ^ p) = c n (S n) := by
        simp [c, X, PowerSeries.coeff_mul_X_pow']
      have hone : c (n + 1) (S n * X) = c n (S n) := by
        simp [c, X]
      rw [hpow, hone, hdiff]
      ring

/-- The state transition for the recurrence `a (n+p) = a (n+1) - a n`. -/
private def step (p : ℕ) (v : Fin (p + 2) → ZMod (p + 2))
    (i : Fin (p + 2)) : ZMod (p + 2) :=
  if h : i.val + 1 < p + 2 then v ⟨i.val + 1, h⟩ else v 1 - v 0

private def residue (p n : ℕ) : ZMod (p + 2) :=
  ((step p)^[n] (fun i => (bell i.val : ZMod (p + 2)))) 0

private theorem residue_eq (p : ℕ) [Fact (p + 2).Prime]
    (hbase : (bell (p + 2) : ZMod (p + 2)) = (bell 1 : ZMod (p + 2)) - (bell 0 : ZMod (p + 2)))
    (n : ℕ) : residue p n = (bell n : ZMod (p + 2)) := by
  have h (n : ℕ) (i : Fin (p + 2)) :
      ((step p)^[n] (fun j => (bell j.val : ZMod (p + 2)))) i =
        (bell (n + i.val) : ZMod (p + 2)) := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', step]
      split_ifs with hi
      · rw [ih, show n + (i.val + 1) = n + 1 + i.val by omega]
      · rw [ih 1, ih 0]
        have index : n + 1 + i.val = n + (p + 2) := by have := i.isLt; omega
        simpa [index] using (touchard (p + 2) hbase n).symm
  simpa [residue] using h n 0

private theorem residue_two (n : ℕ) : residue 0 n = (bell n : ZMod 2) := by
  let : Fact (0 + 2).Prime := ⟨by decide⟩
  obtain ⟨h1, h2, -⟩ := bell_initial
  exact residue_eq 0 (by rw [h1, h2, bell_zero]; decide) n

private theorem residue_three (n : ℕ) : residue 1 n = (bell n : ZMod 3) := by
  let : Fact (1 + 2).Prime := ⟨by decide⟩
  obtain ⟨h1, -, h3, -⟩ := bell_initial
  exact residue_eq 1 (by rw [h1, h3, bell_zero]; decide) n

private theorem residue_five (n : ℕ) : residue 3 n = (bell n : ZMod 5) := by
  let : Fact (3 + 2).Prime := ⟨by decide⟩
  obtain ⟨h1, -, -, -, h5, -⟩ := bell_initial
  exact residue_eq 3 (by rw [h1, h5, bell_zero]; decide) n

private theorem residue_seven (n : ℕ) : residue 5 n = (bell n : ZMod 7) := by
  let : Fact (5 + 2).Prime := ⟨by decide⟩
  obtain ⟨h1, -, -, -, -, -, h7⟩ := bell_initial
  exact residue_eq 5 (by rw [h1, h7, bell_zero]; decide) n

private theorem residue_reduce (p T n : ℕ)
    (hperiod : ∀ i : Fin (p + 2),
      ((step p)^[T] (fun j => (bell j.val : ZMod (p + 2)))) i = (bell i.val : ZMod (p + 2))) :
    residue p n = residue p (n % T) := by
  let init : Fin (p + 2) → ZMod (p + 2) := fun j => (bell j.val : ZMod (p + 2))
  have hfix : (step p)^[T] init = init := funext hperiod
  have hmul (k : ℕ) : (step p)^[T * k] init = init := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, hfix, ih]
  have hdecomp : n = n % T + T * (n / T) := (Nat.mod_add_div n T).symm
  conv_lhs => rw [hdecomp]
  unfold residue
  change ((step p)^[n % T + T * (n / T)] init) 0 = ((step p)^[n % T] init) 0
  rw [Function.iterate_add_apply, hmul]

private theorem two_classes (n : ℕ) : residue 0 n = 0 ↔ n % 3 = 2 := by
  rw [residue_reduce 0 3 n (by decide +kernel)]
  have h : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases n % 3 <;> decide +kernel

private theorem three_classes (n : ℕ) : residue 1 n = 0 ↔
    n % 26 ∈ ({2, 6, 7, 9, 15, 19, 20, 22} : Finset ℕ) := by
  rw [residue_reduce 1 26 n (by decide +kernel)]
  have h : n % 26 < 26 := Nat.mod_lt n (by decide)
  interval_cases n % 26 <;> decide +kernel

private def survives (n : ℕ) : Prop :=
  n % 3 = 2 ∧ n % 26 ∈ ({2, 6, 7, 9, 15, 19, 20, 22} : Finset ℕ) ∧
    residue 3 n = 0 ∧ residue 5 n = 0

private theorem survives_of_zero {n : ℕ} (h : bell n = 0) : survives n := by
  have h2 : residue 0 n = 0 := by simp [residue_two, h]
  have h3 : residue 1 n = 0 := by simp [residue_three, h]
  exact ⟨(two_classes n).mp h2, (three_classes n).mp h3,
    by simp [residue_five, h], by simp [residue_seven, h]⟩

/-- Even indices surviving the four prime-modulus tests. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n % 2 = 0 → survives n → bell n ≠ 0

/-- Odd indices surviving the four prime-modulus tests. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → n % 2 = 1 → survives n → bell n ≠ 0

theorem main : H1 → H2 → OMA.R_mo_270785_R1.H2 := by
  intro he ho b h0 hrec n hn hz
  have h := (eq_bell b h0 hrec n).symm.trans hz
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hp | hp
  · exact he n hn hp (survives_of_zero h) h
  · exact ho n hn hp (survives_of_zero h) h

end OMA.R_mo_270785_R1_H2_R1
