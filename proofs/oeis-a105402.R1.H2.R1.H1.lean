import OMAReductions.R_oeis_a105402_R1_H2_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
Exclude a two-prime closed divisor-sum chain by LTE,
multiplicative orders and geometric-sum bounds.

Reduction credit: @journeyseeker29-dotcom.
Uses the merged reduction and Mathlib under Apache-2.0.
-/

open ArithmeticFunction
open scoped BigOperators

namespace A105402TwoPrime

private def gs (x n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, x ^ k

private theorem gs_succ (x n : ℕ) :
    gs x (n + 1) = gs x n * x + 1 := by
  simp only [gs, Finset.sum_range_succ',
    Finset.sum_mul, pow_succ, pow_zero]

private theorem gs_ge_length {x : ℕ}
    (hx : 1 < x) (n : ℕ) :
    n ≤ gs x n := by
  induction n with
  | zero =>
      simp [gs]
  | succ n ih =>
      rw [gs_succ]
      have hm : gs x n * 1 ≤ gs x n * x :=
        Nat.mul_le_mul_left _ (by omega)
      rw [mul_one] at hm
      omega

private theorem gs_gt_length {x n : ℕ}
    (hx : 1 < x) (hn : 1 < n) :
    n < gs x n := by
  cases n with
  | zero =>
      omega
  | succ n =>
      rw [gs_succ]
      have hg := gs_ge_length hx n
      have hm : gs x n * 2 ≤ gs x n * x :=
        Nat.mul_le_mul_left _ (by omega)
      omega

private theorem gs_lt_pow {x : ℕ}
    (hx : 1 < x) (n : ℕ) :
    gs x n < x ^ n := by
  induction n with
  | zero =>
      simp [gs]
  | succ n ih =>
      rw [gs_succ, pow_succ]
      have hh : gs x n + 1 ≤ x ^ n := by
        omega
      have hm := Nat.mul_le_mul_right x hh
      rw [Nat.add_mul, one_mul] at hm
      omega

private theorem gs_identity {x : ℕ}
    (hx : 1 < x) (n : ℕ) :
    gs x n * (x - 1) + 1 = x ^ n := by
  induction n with
  | zero =>
      simp [gs]
  | succ n ih =>
      rw [gs_succ, pow_succ]
      have hx' : x - 1 + 1 = x := by
        omega
      calc
        (gs x n * x + 1) * (x - 1) + 1 =
            (gs x n * (x - 1)) * x +
              (x - 1 + 1) := by ring
        _ = (gs x n * (x - 1) + 1) * x := by
              rw [hx']
              ring
        _ = x ^ n * x := by rw [ih]

private theorem gs_sub_identity {x : ℕ}
    (hx : 1 < x) (n : ℕ) :
    x ^ n - 1 = gs x n * (x - 1) := by
  have h := gs_identity hx n
  omega

private theorem gs_add (x n m : ℕ) :
    gs x (n + m) =
      gs x n * x ^ m + gs x m := by
  induction m with
  | zero =>
      simp [gs]
  | succ m ih =>
      rw [Nat.add_succ, gs_succ, ih, gs_succ,
        pow_succ]
      ring

private theorem gs_mul (x d t : ℕ) :
    gs x (d * t) =
      gs x d * gs (x ^ d) t := by
  induction t with
  | zero =>
      simp [gs]
  | succ t ih =>
      rw [Nat.mul_succ, gs_add, ih, gs_succ]
      ring

private theorem gs_power_exponent_pos
    {x q n i : ℕ}
    (hx : 1 < x) (hn : 1 < n)
    (heq : gs x n = q ^ i) :
    0 < i := by
  by_contra hi
  have hi0 : i = 0 := by
    omega
  rw [hi0, pow_zero] at heq
  have hg := gs_gt_length hx hn
  omega

private theorem no_power_of_prime_of_dvd_sub
    {x q n e : ℕ}
    (hx : 1 < x)
    (hq : q.Prime)
    (hqodd : Odd q)
    (hn : 1 < n)
    (hdiv : q ∣ x - 1)
    (heq : gs x n = q ^ e) :
    False := by
  letI : Fact q.Prime := ⟨hq⟩

  have hxnot : ¬ q ∣ x := by
    intro hd
    have hadd : q ∣ (x - 1) + 1 := by
      have he : x - 1 + 1 = x := by omega
      rw [he]
      exact hd
    have hone : q ∣ 1 :=
      (Nat.dvd_add_right hdiv).mp hadd
    exact hq.ne_one (Nat.dvd_one.mp hone)

  have hn0 : n ≠ 0 := by omega

  have hval :
      padicValNat q (x ^ n - 1) =
        padicValNat q (x - 1) +
          padicValNat q n := by
    simpa only [one_pow] using
      (padicValNat.pow_sub_pow
        (p := q) (x := x) (y := 1)
        hqodd hx hdiv hxnot (n := n) hn0)

  have hpow0 : q ^ e ≠ 0 :=
    pow_ne_zero _ hq.ne_zero

  have hsub0 : x - 1 ≠ 0 := by
    omega

  rw [gs_sub_identity hx n, heq,
    padicValNat.mul hpow0 hsub0,
    padicValNat.prime_pow] at hval

  have he : e = padicValNat q n := by
    omega

  have hdvd : q ^ e ∣ n :=
    (padicValNat_dvd_iff_le
      (p := q) (a := n) (n := e) hn0).mpr
      (by omega)

  have hle : q ^ e ≤ n :=
    Nat.le_of_dvd (by omega) hdvd

  have hgt : n < gs x n :=
    gs_gt_length hx hn

  omega

private theorem order_eq_length
    {x q n i : ℕ}
    (hx : 1 < x)
    (hq : q.Prime)
    (hqodd : Odd q)
    (hn : 1 < n)
    (heq : gs x n = q ^ i) :
    orderOf (x : ZMod q) = n := by
  have hi : 0 < i :=
    gs_power_exponent_pos hx hn heq

  have hdiv : q ∣ gs x n := by
    rw [heq]
    exact dvd_pow_self q (by omega)

  have hcast :
      (↑(gs x n) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdiv

  have hnpow : (x : ZMod q) ^ n = 1 := by
    have h := congrArg
      (fun u : ℕ => (u : ZMod q))
      (gs_identity hx n)
    simpa only [Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_one, hcast,
      zero_mul, zero_add] using h.symm

  let d : ℕ := orderOf (x : ZMod q)

  have hdvd : d ∣ n :=
    orderOf_dvd_of_pow_eq_one hnpow

  obtain ⟨t, ht⟩ := hdvd

  have hdpos : 0 < d := by
    by_contra hd
    have hd0 : d = 0 := by omega
    rw [hd0, zero_mul] at ht
    omega

  have htpos : 0 < t := by
    by_contra ht'
    have ht0 : t = 0 := by omega
    rw [ht0, mul_zero] at ht
    omega

  have hdpow : (x : ZMod q) ^ d = 1 :=
    pow_orderOf_eq_one _

  have hy : 1 < x ^ d := by
    simpa only [one_pow] using
      (Nat.pow_lt_pow_left hx
        (show d ≠ 0 by omega))

  have hcastsub :
      (↑(x ^ d - 1 : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_sub (show 1 ≤ x ^ d by omega),
      Nat.cast_pow, Nat.cast_one,
      hdpow, sub_self]

  have hdsub : q ∣ x ^ d - 1 :=
    (ZMod.natCast_eq_zero_iff _ _).mp hcastsub

  have hgdiv : gs (x ^ d) t ∣ q ^ i := by
    refine ⟨gs x d, ?_⟩
    calc
      q ^ i = gs x n := heq.symm
      _ = gs x (d * t) :=
        congrArg (gs x) ht
      _ = gs x d * gs (x ^ d) t :=
        gs_mul x d t
      _ = gs (x ^ d) t * gs x d :=
        Nat.mul_comm _ _

  obtain ⟨e, _, he⟩ :=
    (Nat.dvd_prime_pow hq).mp hgdiv

  have ht1 : t = 1 := by
    by_contra htne
    exact no_power_of_prime_of_dvd_sub
      hy hq hqodd (by omega) hdsub he

  change d = n
  rw [ht, ht1, mul_one]

private theorem gs_cast_self
    (q m : ℕ) (hm : 0 < m) :
    (↑(gs q m) : ZMod q) = 1 := by
  cases m with
  | zero =>
      omega
  | succ m =>
      simp only [gs_succ, Nat.cast_add,
        Nat.cast_mul, Nat.cast_one,
        ZMod.natCast_self, mul_zero, zero_add]

end A105402TwoPrime

open A105402TwoPrime

set_option maxHeartbeats 1000000 in
theorem OMA.solution :
    OMA.R_oeis_a105402_R1_H2_R1.H1 := by
  intro p q a b i j hp hq hpq hpodd hqodd
    ha hb hi hj

  rw [sigma_one_apply_prime_pow hp] at hi
  rw [sigma_one_apply_prime_pow hq] at hj

  change gs p (2 * a + 1) = q ^ i at hi
  change gs q (2 * b + 1) = p ^ j at hj

  have hpn : 1 < p := hp.one_lt
  have hqn : 1 < q := hq.one_lt

  have hN : 1 < 2 * a + 1 := by omega
  have hM : 1 < 2 * b + 1 := by omega

  have hipos : 0 < i :=
    gs_power_exponent_pos hpn hN hi

  have hjpos : 0 < j :=
    gs_power_exponent_pos hqn hM hj

  have hordP :
      orderOf (p : ZMod q) = 2 * a + 1 :=
    order_eq_length hpn hq hqodd hN hi

  have hordQ :
      orderOf (q : ZMod p) = 2 * b + 1 :=
    order_eq_length hqn hp hpodd hM hj

  have hpj : (p : ZMod q) ^ j = 1 := by
    have h := congrArg
      (fun u : ℕ => (u : ZMod q)) hj.symm
    simpa only [Nat.cast_pow,
      gs_cast_self q (2 * b + 1) (by omega)]
      using h

  have hqi : (q : ZMod p) ^ i = 1 := by
    have h := congrArg
      (fun u : ℕ => (u : ZMod p)) hi.symm
    simpa only [Nat.cast_pow,
      gs_cast_self p (2 * a + 1) (by omega)]
      using h

  have hjlarge : 2 * a + 1 ≤ j := by
    simpa only [hordP] using
      (orderOf_le_of_pow_eq_one hjpos hpj)

  have hilarge : 2 * b + 1 ≤ i := by
    simpa only [hordQ] using
      (orderOf_le_of_pow_eq_one hipos hqi)

  have hbound : q ^ i < q ^ i := by
    calc
      q ^ i = gs p (2 * a + 1) := hi.symm
      _ < p ^ (2 * a + 1) :=
        gs_lt_pow hpn _
      _ ≤ p ^ j :=
        Nat.pow_le_pow_right hp.pos hjlarge
      _ = gs q (2 * b + 1) := hj.symm
      _ < q ^ (2 * b + 1) :=
        gs_lt_pow hqn _
      _ ≤ q ^ i :=
        Nat.pow_le_pow_right hq.pos hilarge

  exact (lt_irrefl _) hbound
