import OMAReductions.R_mo_491762_R2_H4_R1
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic.Eval
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.Zify
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
I use the factorial ratio (n+2)!²/(2n-105)! on the three consecutive
rows for n ≥ 105. The reflected coefficients become integer polynomials
of bounded degree. Exact forward differences show that their determinant
has nonnegative coefficients in the binomial basis. Smaller n are covered
by direct reflection as in #266631. All tables are checked by the kernel.

Credit: @ywb10150011 for the forward moments, packed arithmetic, and
forward-difference lemmas. This adapts the tables to normalized reflected rows.
Source: https://github.com/lefttosolve2/open-math-agents/pull/257831
Source: https://github.com/lefttosolve2/open-math-agents/pull/266631
-/
namespace RecurrenceMoments

open Finset

def weight (t k i : ℕ) : ℤ :=
  (t.choose i : ℤ)^2 * (t.choose (k-i) : ℤ)^2 * (k.choose i : ℤ)

def moment (t k a b : ℕ) : ℤ :=
  ∑ i ∈ range (k+1), weight t k i * (i : ℤ)^a * ((k-i : ℕ) : ℤ)^b

theorem moment_symm (t k a b : ℕ) : moment t k a b = moment t k b a := by
  unfold moment
  rw [← sum_range_reflect (fun i => weight t k i * (i : ℤ)^b * ((k-i : ℕ) : ℤ)^a) (k+1)]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [Nat.add_sub_cancel, weight, Nat.sub_sub_self h, Nat.choose_symm h]
  ring

theorem moment_raise (t k a b : ℕ) :
    (k:ℤ) * moment t k a b = moment t k (a+1) b + moment t k a (b+1) := by
  unfold moment
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [Nat.cast_sub h]
  ring

private theorem choose_lower (t j : ℕ) :
    (t.choose (j+1) : ℤ) * ((j : ℤ)+1) = (t.choose j : ℤ) * ((t:ℤ) - (j:ℤ)) := by
  by_cases h : j ≤ t
  · have h' := congrArg (fun n : ℕ => (n : ℤ)) (Nat.choose_succ_right_eq t j)
    simpa [Nat.cast_sub h] using h'
  · have h1 : t < j := by omega
    have h2 : t < j+1 := by omega
    simp [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2]

private theorem weight_lower (t k i : ℕ) (hi : i ≤ k) :
    weight t (k+1) i * (((k+1-i : ℕ):ℤ))^3 =
    ((k:ℤ)+1) * weight t k i * ((t:ℤ) - ((k-i : ℕ):ℤ))^2 := by
  let j := k-i
  have hs : k+1-i = j+1 := by dsimp [j]; omega
  have hk' := congrArg (fun n : ℕ => (n : ℤ)) (Nat.choose_mul_succ_eq k i)
  have hk : (k.choose i : ℤ) * ((k:ℤ)+1) = ((k+1).choose i : ℤ) * ((j:ℤ)+1) := by
    simpa [hs] using hk'
  change (t.choose i : ℤ)^2 * (t.choose (k+1-i):ℤ)^2 * ((k+1).choose i:ℤ) * _ =
    ((k:ℤ)+1) * ((t.choose i:ℤ)^2 * (t.choose j:ℤ)^2 * (k.choose i:ℤ)) * ((t:ℤ)-(j:ℤ))^2
  rw [hs, Nat.cast_add, Nat.cast_one]
  calc
    _ = (t.choose i:ℤ)^2 * ((t.choose (j+1):ℤ) * ((j:ℤ)+1))^2 *
      (((k+1).choose i:ℤ) * ((j:ℤ)+1)) := by ring
    _ = _ := by rw [choose_lower, ← hk]; ring

theorem moment_lower (t k a : ℕ) :
    moment t (k+1) a 3 = ((k:ℤ)+1) *
      (moment t k a 2 - 2*(t:ℤ)*moment t k a 1 + (t:ℤ)^2*moment t k a 0) := by
  unfold moment
  rw [sum_range_succ]
  simp only [Nat.sub_self, Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h := weight_lower t k i (Nat.lt_succ_iff.mp (mem_range.mp hi))
  calc
    _ = (weight t (k+1) i * (((k+1-i : ℕ):ℤ))^3) * (i:ℤ)^a := by ring
    _ = _ := by rw [h]; ring

theorem moment_zero (t a b : ℕ) : moment t 0 a b = (0 : ℤ)^a * (0 : ℤ)^b := by
  simp [moment, weight]

def lowered (t k a : ℕ) : ℤ :=
  moment t k a 2 - 2*(t:ℤ)*moment t k a 1 + (t:ℤ)^2*moment t k a 0

theorem moment_rules (t k : ℕ) :
    let M := moment t (k+1)
    let K : ℤ := k+1
    M 2 2 = 2*lowered t k 2 ∧
    K*M 1 2 = M 2 2 + K*lowered t k 1 ∧
    K*M 1 1 = 2*M 1 2 ∧
    K*M 0 2 = M 1 2 + K*lowered t k 0 ∧
    K*M 0 1 = M 1 1 + M 0 2 ∧
    K*M 0 0 = 2*M 0 1 := by
  dsimp only
  have r (a b : ℕ) := moment_raise t (k+1) a b
  simp only [Nat.cast_add, Nat.cast_one] at r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := r 2 2
    change _ = moment t (k+1) 3 2 + moment t (k+1) 2 3 at h
    rw [moment_symm t _ 3 2, moment_lower] at h
    apply mul_left_cancel₀ (a := (k:ℤ)+1) (by omega)
    rw [h]; unfold lowered; ring
  · exact (r 1 2).trans (by rw [show 2+1 = 3 by rfl, moment_lower]; rfl)
  · have h := r 1 1
    change _ = moment t (k+1) 2 1 + moment t (k+1) 1 2 at h
    rw [moment_symm t _ 2 1] at h
    simpa [two_mul] using h
  · exact (r 0 2).trans (by rw [show 2+1 = 3 by rfl, moment_lower]; rfl)
  · exact r 0 1
  · have h := r 0 0
    change _ = moment t (k+1) 1 0 + moment t (k+1) 0 1 at h
    rw [moment_symm t _ 1 0] at h
    simpa [two_mul] using h

end RecurrenceMoments

namespace MomentCost

structure Moments where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat

def next (t k : Nat) (p : Moments) : Moments :=
  let l0 := t*t*p.a + p.c - 2*t*p.b
  let l1 := t*t*p.b + p.e - 2*t*p.d
  let l2 := t*t*p.c + p.f - 2*t*p.e
  let f := 2*l2
  let e := f/k+l1
  let d := 2*e/k
  let c := e/k+l0
  let b := (c+d)/k
  ⟨2*b/k,b,c,d,e,f⟩

def rows (t m : Nat) : List Nat := Id.run do
  let mut p : Moments := ⟨1,0,0,0,0,0⟩
  let mut accum := [1]
  for j in [1:m+1] do
    p := next t j p
    accum := p.a :: accum
  return accum.reverse

open RecurrenceMoments

theorem moment_nonneg (t k a b : ℕ) : 0 ≤ moment t k a b := by
  unfold moment
  apply Finset.sum_nonneg
  intro i _
  dsimp [weight]
  positivity

theorem lower_nonneg (t k a : ℕ) : 0 ≤ lowered t k a := by
  by_contra! h
  have h' := mul_neg_of_pos_of_neg (show (0:ℤ) < (k:ℤ)+1 by omega) h
  unfold lowered at h'
  rw [← moment_lower] at h'
  have := moment_nonneg t (k+1) a 3
  omega

def mc (t k a b : ℕ) := (moment t k a b).toNat

theorem mc_cast (t k a b : ℕ) : (mc t k a b : ℤ) = moment t k a b :=
  Int.toNat_of_nonneg (moment_nonneg ..)

theorem mc_swap (t k a b : ℕ) : mc t k a b = mc t k b a :=
  congrArg Int.toNat (moment_symm ..)

def lc (t k a : ℕ) := t*t*mc t k a 0 + mc t k a 2 - 2*t*mc t k a 1

theorem lc_cast (t k a : ℕ) : (lc t k a : ℤ) = lowered t k a := by
  have h := lower_nonneg t k a
  unfold lowered at h
  have le : 2*t*mc t k a 1 ≤ t*t*mc t k a 0 + mc t k a 2 := by
    have z : ((2*t*mc t k a 1 : ℕ):ℤ) ≤ ((t*t*mc t k a 0 + mc t k a 2 : ℕ):ℤ) := by
      push_cast
      simp only [mc_cast, ← sq] at *
      omega
    exact_mod_cast z
  unfold lc lowered
  rw [Nat.cast_sub le]
  push_cast
  simp only [mc_cast]
  ring

def spec (t k : ℕ) : Moments :=
  ⟨mc t k 0 0, mc t k 0 1, mc t k 0 2, mc t k 1 1, mc t k 1 2, mc t k 2 2⟩

private theorem div_solve {K x y : ℕ} (hK : 0 < K) (h : K*x = y) : y/K = x := by
  rw [← h, Nat.mul_div_cancel_left x hK]

private theorem div_add_solve {K x y z : ℕ} (hK : 0 < K) (h : K*x = y + K*z) :
    y/K+z = x := by
  rw [← Nat.add_mul_div_left y z hK, ← h, Nat.mul_div_cancel_left x hK]

theorem next_spec (t k : ℕ) : next t (k+1) (spec t k) = spec t (k+1) := by
  have h := moment_rules t k
  rcases h with ⟨hf, he, hd, hc, hb, ha⟩
  have Fn : mc t (k+1) 2 2 = 2 * lc t k 2 := by
    exact_mod_cast (show (mc t (k+1) 2 2 : ℤ) = 2 * (lc t k 2 : ℤ) by simpa [mc_cast, lc_cast] using hf)
  have En : (k+1)*mc t (k+1) 1 2 = mc t (k+1) 2 2 + (k+1)*lc t k 1 := by
    exact_mod_cast (show ((k:ℤ)+1)*(mc t (k+1) 1 2 : ℤ) = (mc t (k+1) 2 2 : ℤ) + ((k:ℤ)+1)*(lc t k 1 : ℤ) by simpa [mc_cast, lc_cast] using he)
  have Dn : (k+1)*mc t (k+1) 1 1 = 2*mc t (k+1) 1 2 := by
    exact_mod_cast (show ((k:ℤ)+1)*(mc t (k+1) 1 1 : ℤ) = 2*(mc t (k+1) 1 2 : ℤ) by simpa [mc_cast] using hd)
  have Cn : (k+1)*mc t (k+1) 0 2 = mc t (k+1) 1 2 + (k+1)*lc t k 0 := by
    exact_mod_cast (show ((k:ℤ)+1)*(mc t (k+1) 0 2 : ℤ) = (mc t (k+1) 1 2 : ℤ) + ((k:ℤ)+1)*(lc t k 0 : ℤ) by simpa [mc_cast,lc_cast] using hc)
  have Bn : (k+1)*mc t (k+1) 0 1 = mc t (k+1) 1 1 + mc t (k+1) 0 2 := by
    exact_mod_cast (show ((k:ℤ)+1)*(mc t (k+1) 0 1 : ℤ) = (mc t (k+1) 1 1 : ℤ) + (mc t (k+1) 0 2 : ℤ) by simpa [mc_cast] using hb)
  have An : (k+1)*mc t (k+1) 0 0 = 2*mc t (k+1) 0 1 := by
    exact_mod_cast (show ((k:ℤ)+1)*(mc t (k+1) 0 0 : ℤ) = 2*(mc t (k+1) 0 1 : ℤ) by simpa [mc_cast] using ha)
  have hL1 : lc t k 1 = t*t*mc t k 0 1 + mc t k 1 2 - 2*t*mc t k 1 1 := by
    unfold lc; rw [mc_swap t k 1 0]
  have hL2 : lc t k 2 = t*t*mc t k 0 2 + mc t k 2 2 - 2*t*mc t k 1 2 := by
    unfold lc; rw [mc_swap t k 2 0, mc_swap t k 2 1]
  dsimp [next, spec]
  rw [← hL2, ← hL1, ← Fn, div_add_solve (by omega) En, div_solve (by omega) Dn]
  rw [← show lc t k 0 = t*t*mc t k 0 0 + mc t k 0 2 - 2*t*mc t k 0 1 from rfl]
  rw [div_add_solve (by omega) Cn, Nat.add_comm (mc t (k+1) 0 2) (mc t (k+1) 1 1), div_solve (by omega) Bn, div_solve (by omega) An]

theorem spec_zero (t : ℕ) : spec t 0 = ⟨1,0,0,0,0,0⟩ := by
  simp [spec, mc, moment_zero]

private def stepPair (t : ℕ) (p : Moments × List ℕ) (j : ℕ) : Moments × List ℕ :=
  (next t j p.1, (next t j p.1).a :: p.2)

private theorem fold_spec (t m : ℕ) :
    (List.range' 1 m).foldl (stepPair t) (⟨1,0,0,0,0,0⟩,[1]) =
    (spec t m, ((List.range (m+1)).map (fun i => mc t i 0 0)).reverse) := by
  induction m with
  | zero => simp [spec_zero, mc, moment_zero]
  | succ m ih =>
    rw [List.range'_concat, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, Nat.one_mul]
    rw [Nat.add_comm 1 m]
    simp only [stepPair, next_spec]
    rw [List.range_succ (n := m+1), List.map_append, List.reverse_append]
    rfl

theorem rows_spec (t m : ℕ) : rows t m = (List.range (m+1)).map (fun i => mc t i 0 0) := by
  unfold rows
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one]
  change (forIn (m := Id) (List.range' 1 m) ((⟨1,0,0,0,0,0⟩,[1]) : Moments × List ℕ)
    (fun j p => pure (.yield (stepPair t p j)))).2.reverse = _
  rw [List.forIn_pure_yield_eq_foldl (m := Id) (fun j p => stepPair t p j)]
  change ((List.range' 1 m).foldl (stepPair t) _).2.reverse = _
  rw [fold_spec, List.reverse_reverse]

def radix (w : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + (radix w xs <<< w)
lemma radix_append (w : ℕ) (xs ys : List ℕ) : radix w (xs++ys) =
    radix w xs + radix w ys * (2^w)^xs.length := by
  induction xs with
  | nil => simp [radix]
  | cons x xs ih =>
    simp only [List.cons_append, radix, ih, Nat.shiftLeft_eq, List.length_cons, pow_succ]
    ring

lemma radix_map_range (w N : ℕ) (f : ℕ → ℕ) :
    radix w ((List.range N).map f) = ∑ j ∈ Finset.range N, f j * (2^w)^j := by
  induction N with
  | zero => simp [radix]
  | succ N ih =>
    rw [List.range_succ, List.map_append, radix_append, ih, Finset.sum_range_succ]
    simp [radix]

lemma mc00 (n j : ℕ) : mc n j 0 0 =
    ∑ i ∈ Finset.range (j+1), n.choose i^2 * n.choose (j-i)^2 * j.choose i := by
  have hc := mc_cast n j 0 0
  simp only [RecurrenceMoments.moment, RecurrenceMoments.weight, pow_zero, mul_one] at hc
  exact_mod_cast hc

end MomentCost
namespace PackedBench
def guardMask (w : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => guardMask w k ||| 2^(k*w+(w-1))

def checkedSub (totalWidth guard x y : Nat) : Option Nat :=
  let mask := (1 <<< totalWidth) - 1
  let a := x &&& mask
  let b := y &&& mask
  let z := a - b
  if b ≤ a && (b &&& guard) == 0 && (z &&& guard) == 0 then some z else none

end PackedBench
namespace AnalyticPacking
open Polynomial Finset

lemma eval_split (b : ℕ) (p : ℕ[X]) :
    p.eval b = p.coeff 0 + b * p.divX.eval b := by
  have h := congrArg (fun q : ℕ[X] => q.eval b) (Polynomial.X_mul_divX_add p)
  simpa only [eval_add, eval_mul, eval_X, eval_C, add_comm] using h.symm

lemma digit (b j : ℕ) (p : ℕ[X]) (hb : 0 < b)
    (h : ∀ k ≤ j, p.coeff k < b) : (p.eval b / b^j) % b = p.coeff j := by
  induction j generalizing p with
  | zero =>
    rw [pow_zero, Nat.div_one, eval_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0 (by omega))]
  | succ j ih =>
    have step : p.eval b / b = p.divX.eval b := by
      rw [eval_split, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (h 0 (by omega)), Nat.zero_add]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, step, ih p.divX, coeff_divX]
    intro k hk
    rw [coeff_divX]
    exact h _ (by omega)

lemma coeff_convolution (p q : ℕ[X]) (j : ℕ) :
    (p*q).coeff j = ∑ i ∈ range (j+1), p.coeff i * q.coeff (j-i) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => p.coeff i * q.coeff k) j

lemma digit_product (b j P Q : ℕ) (p q : ℕ[X]) (hp : ∀ k ≤ j, p.coeff k ≤ P)
    (hq : ∀ k ≤ j, q.coeff k ≤ Q) (hb : (j+1) * (P*Q) < b) :
    (p.eval b * q.eval b / b^j) % b =
      ∑ i ∈ range (j+1), p.coeff i * q.coeff (j-i) := by
  rw [← eval_mul, ← coeff_convolution]
  apply digit b j _ (by omega)
  intro k hk
  rw [coeff_convolution]
  calc
    _ ≤ ∑ _i ∈ range (k+1), P*Q := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      exact Nat.mul_le_mul (hp i (by omega)) (hq (k-i) (by omega))
    _ = (k+1)*(P*Q) := by simp
    _ ≤ (j+1)*(P*Q) := Nat.mul_le_mul_right _ (by omega)
    _ < b := hb

noncomputable def digitsPoly (M : ℕ) (f : ℕ → ℕ) : ℕ[X] := ∑ i ∈ range (M+1), monomial i (f i)

lemma digitsPoly_coeff (M i : ℕ) (f : ℕ → ℕ) (hi : i ≤ M) :
    (digitsPoly M f).coeff i = f i := by
  simp [digitsPoly, finsetSum_coeff, coeff_monomial, show i < M+1 by omega]

lemma digitsPoly_eval (M b : ℕ) (f : ℕ → ℕ) :
    (digitsPoly M f).eval b = ∑ i ∈ range (M+1), f i * b^i := by
  simp [digitsPoly, eval_finsetSum, eval_monomial]

end AnalyticPacking
namespace PackedBench
def lane (base index x : ℕ) := x / base^index % base

lemma guard_bit (w L k : ℕ) (hk : k<L) : (guardMask w L).testBit (k*w+(w-1)) = true := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [guardMask, Nat.testBit_or]
    by_cases he : k=L
    · subst k; simp [Nat.testBit_two_pow_self]
    · simp [ih (by omega)]

lemma guard_half (w L k x : ℕ) (hw : 0<w) (hk : k<L) (h : x &&& guardMask w L = 0) :
    lane (2^w) k x < 2^(w-1) := by
  let t := k*w + (w-1)
  have hx := congrArg (fun n : ℕ => n.testBit t) h
  change (x &&& guardMask w L).testBit (k*w + (w-1)) = (0:ℕ).testBit (k*w + (w-1)) at hx
  simp [guard_bit w L k hk] at hx
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  unfold lane
  rw [← pow_mul, Nat.mul_comm w k, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight]
  by_cases he : i < w
  · have hi' : i=w-1 := by omega
    subst i; simp [he,hx]
  · simp [he]

lemma lane_next (b i x : ℕ) : lane b (i+1) x = lane b i (x/b) := by
  simp only [lane, pow_succ', Nat.div_div_eq_div_mul]

lemma lane_add (b k x y : ℕ) (hb : 0 < b) (h : ∀ i ≤ k, lane b i x + lane b i y < b) :
    lane b k (x+y) = lane b k x + lane b k y := by
  induction k generalizing x y with
  | zero =>
    have hh := h 0 (by omega)
    simp only [lane, pow_zero, Nat.div_one] at hh ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt hh]
  | succ k ih =>
    have hh := h 0 (by omega)
    simp only [lane, pow_zero, Nat.div_one] at hh
    have e : (x+y)/b = x/b + y/b := by rw [Nat.add_div hb, if_neg (by omega), Nat.add_zero]
    rw [lane_next, lane_next, lane_next, e, ih]
    intro i hi
    simpa only [← lane_next] using h (i+1) (by omega)

lemma lane_mod (b L k x : ℕ) (hk : k<L) : lane b k (x % b^L) = lane b k x := by
  have e : L=k+((L-k-1)+1) := by omega
  unfold lane
  conv_lhs => rw [e, pow_add, Nat.mod_mul_right_div_self, pow_succ', Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]

lemma checkedSub_sound (w L x y z k : ℕ) (hw : 0<w) (hk : k<L)
    (h : checkedSub (L*w) (guardMask w L) x y = some z) :
    (lane (2^w) k z : ℤ) = (lane (2^w) k x : ℤ) - lane (2^w) k y := by
  unfold checkedSub at h
  simp only [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  split at h
  · rename_i cond
    injection h with he
    obtain ⟨⟨hxy,hy⟩,hz⟩ := cond
    rw [he] at hz
    have hs : y % (2^(L*w)) + z = x % (2^(L*w)) := by omega
    have hL : 2^(L*w) = (2^w)^L := by rw [← pow_mul, Nat.mul_comm L w]
    rw [hL] at hs hy
    have hbase : 2^(w-1) + 2^(w-1) = 2^w := by
      conv_rhs => rw [show w=w-1+1 by omega, pow_succ, Nat.mul_two]
    have ha := lane_add (2^w) k (y % (2^w)^L) z (Nat.two_pow_pos _) (by
      intro i hi
      have h1 := guard_half w L i _ hw (by omega) hy
      have h2 := guard_half w L i _ hw (by omega) hz
      omega)
    rw [hs, lane_mod _ _ _ _ hk, lane_mod _ _ _ _ hk] at ha
    omega
  · simp_all

end PackedBench
namespace PackedBench
open Polynomial Finset OMA.S_mo_491762
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-491762.R1.lean
lemma row_coefficient (n m : ℕ) :
    (a n).coeff m = ∑ i ∈ range (m+1),
      (n.choose i : ℤ)^2 * (n.choose (m-i) : ℤ)^2 * (m.choose i : ℤ) := by
  classical
  let weight (i j : ℕ) : ℤ :=
    (n.choose i : ℤ)^2 * (n.choose j : ℤ)^2 * ((i+j).choose i : ℤ)
  have gather (i : ℕ) :
      (∑ j ∈ range (n+1), if m = i+j then weight i j else 0) =
      if i ≤ m then weight i (m-i) else 0 := by
    by_cases hi : i ≤ m
    · rw [if_pos hi]
      by_cases hj : m-i ≤ n
      · rw [sum_eq_single_of_mem (m-i) (mem_range.mpr (by omega))]
        · rw [if_pos (by omega)]
        · intro j _ hne
          rw [if_neg (by omega)]
      · rw [sum_eq_zero]
        · simp [weight, Nat.choose_eq_zero_of_lt (show n < m-i by omega)]
        · intro j hj'
          have := mem_range.mp hj'
          rw [if_neg (by omega)]
    · rw [if_neg hi]
      exact sum_eq_zero fun j _ => if_neg (by omega)
  unfold a
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Nat.cast_mul, Nat.cast_pow]
  change (∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
    if m = i+j then weight i j else 0) = _
  simp_rw [gather]
  let F (i : ℕ) : ℤ := if i ≤ m then weight i (m-i) else 0
  have support : ∑ i ∈ range (n+1), F i = ∑ i ∈ range (m+1), F i := by
    rcases le_total n m with h | h
    · apply sum_subset (range_mono (by omega))
      intro i _ hi
      simp only [mem_range, not_lt] at hi
      have : n < i := by omega
      simp [F, weight, Nat.choose_eq_zero_of_lt this]
    · symm
      apply sum_subset (range_mono (by omega))
      intro i _ hi
      simp only [mem_range, not_lt] at hi
      have : ¬i ≤ m := by omega
      simp [F, this]
  change ∑ i ∈ range (n+1), F i = _
  rw [support]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp [F, weight, h, Nat.add_sub_of_le h]

open Polynomial Finset OMA.S_mo_491762

def natRow (n j : ℕ) : ℕ := ∑ i ∈ range (j+1), n.choose i^2 * n.choose (j-i)^2 * j.choose i

end PackedBench
namespace ReverseBand

open MomentCost PackedBench

-- The index is the distance from the top degree 2*n. We only need
-- the first 106 reversed entries, padded at the right for small n.
def encode (n : ℕ) :=
  radix 7168 (((rows n (2*n)).reverse ++ List.replicate 106 0).take 106)

def compareRows (x y z : ℕ) :=
  (checkedSub (106*7168) (guardMask 7168 106) (x*z) (y*y)).isSome

def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, n, x, y =>
    let z := encode (n+2)
    compareRows x y z && scan k (n+1) y z

def run (n len : ℕ) := scan len n (encode n) (encode (n+1))

end ReverseBand
namespace ReverseBand

open Finset Polynomial OMA.S_mo_491762
open PackedBench MomentCost AnalyticPacking

lemma row_as_int (n j : ℕ) : (natRow n j : ℤ) = (a n).coeff j := by
  rw [row_coefficient]
  simp [natRow]

lemma row_above (n j : ℕ) (h : 2*n < j) : natRow n j = 0 := by
  unfold natRow
  apply sum_eq_zero
  intro i _
  by_cases hi : n < i
  · simp [Nat.choose_eq_zero_of_lt hi]
  · simp [Nat.choose_eq_zero_of_lt (show n < j-i by omega)]

lemma degree_bound (n : ℕ) : (a n).natDegree ≤ 2*n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [← row_as_int, row_above n j hj, Nat.cast_zero]

def revRow (n j : ℕ) : ℕ := if j ≤ 2*n then natRow n (2*n-j) else 0

lemma rev_cast (n j : ℕ) :
    (revRow n j : ℤ) = (reflect (2*n) (a n)).coeff j := by
  rw [coeff_reflect]
  unfold revRow
  split
  · rename_i h
    rw [revAt_le h, row_as_int]
  · rename_i h
    rw [revAt_eq_self_of_lt (lt_of_not_ge h), ← row_as_int,
      row_above n j (lt_of_not_ge h)]

set_option maxRecDepth 8000 in
lemma rev_rows (n : ℕ) :
    ((rows n (2*n)).reverse ++ List.replicate 106 0).take 106 =
    (List.range 106).map (revRow n) := by
  rw [rows_spec]
  apply List.ext_getElem
  · simp only [List.length_take, List.length_append, List.length_reverse, List.length_map, List.length_range, List.length_replicate]; omega
  · intro i hi hi'
    rw [List.getElem_take, List.getElem_map, List.getElem_range]
    by_cases h : i ≤ 2*n
    · rw [List.getElem_append_left (by simp; omega), List.getElem_reverse,
        List.getElem_map, List.getElem_range, revRow, if_pos h]
      simp only [List.length_map, List.length_range, mc00, natRow,
        Nat.add_sub_cancel]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate,
        revRow, if_neg h]

lemma encode_spec (n : ℕ) :
    (digitsPoly 105 (revRow n)).eval (2^7168) = encode n := by
  rw [encode, rev_rows, radix_map_range, digitsPoly_eval]

-- A uniform coefficient bound, before multiplying the two rows.
private abbrev limit : ℕ := 783 * ((2^391)^2 * (2^391)^2 * 2^782)

lemma bound (n j : ℕ) (hn : n ≤ 391) : revRow n j ≤ limit := by
  unfold revRow
  split
  · let m := 2*n-j
    have hm : m ≤ 782 := by unfold m; omega
    have hc (i : ℕ) : n.choose i ≤ 2^391 :=
      (Nat.choose_le_two_pow n i).trans (Nat.pow_le_pow_right (by decide) hn)
    change natRow n m ≤ _
    calc
      _ ≤ ∑ _i ∈ range (m+1), ((2^391)^2 * (2^391)^2 * 2^782 : ℕ) := by
        apply sum_le_sum
        intro i hi
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (hc _) 2)
          (Nat.pow_le_pow_left (hc _) 2))
          ((Nat.choose_le_two_pow m i).trans (Nat.pow_le_pow_right (by decide) hm))
      _ = (m+1) * _ := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · exact Nat.zero_le _

set_option maxRecDepth 20000 in
lemma packed_product (n t e : ℕ) (hn : n ≤ 391) (ht : t ≤ 391)
    (he : e < 106) (he' : e ≤ 2*n+2*t) :
    (lane (2^7168) e (encode n * encode t) : ℤ) =
      (a n * a t).coeff (2*n+2*t-e) := by
  have high : 106*(limit*limit) < 2^7168 := by decide +kernel
  have h := digit_product (2^7168) e limit limit
    (digitsPoly 105 (revRow n)) (digitsPoly 105 (revRow t))
    (by intro k hk; rw [digitsPoly_coeff _ _ _ (by omega)]; exact bound _ _ hn)
    (by intro k hk; rw [digitsPoly_coeff _ _ _ (by omega)]; exact bound _ _ ht)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (show e+1 ≤ 106 by omega)) high)
  rw [encode_spec, encode_spec] at h
  have hrev := reflect_mul (a n) (a t) (degree_bound n) (degree_bound t)
  have herr := congrArg (fun p : ℤ[X] => p.coeff e) hrev
  rw [coeff_reflect, revAt_le he'] at herr
  unfold lane
  rw [h, Nat.cast_sum, herr, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => (reflect (2*n) (a n)).coeff i * (reflect (2*t) (a t)).coeff k)]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [digitsPoly_coeff _ _ _ (by omega), digitsPoly_coeff _ _ _ (by omega),
      Nat.cast_mul, rev_cast, rev_cast]

lemma single (n e : ℕ) (hn : n < 390) (he : e < 106)
    (ht : e ≤ 4*(n+1)) (h : compareRows (encode n) (encode (n+1)) (encode (n+2)) = true) :
    0 ≤ (a n * a (n+2) - a (n+1)^2).coeff (4*(n+1)-e) := by
  unfold compareRows at h
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp h
  have hg := checkedSub_sound 7168 106 _ _ z e (by decide) he hz
  rw [packed_product n (n+2) e (by omega) (by omega) he (by omega),
    packed_product (n+1) (n+1) e (by omega) (by omega) he (by omega),
    show 2*n+2*(n+2) = 4*(n+1) by omega,
    show 2*(n+1)+2*(n+1) = 4*(n+1) by omega] at hg
  rw [sq, coeff_sub, ← hg]
  exact Int.natCast_nonneg _

def Covered (s len : ℕ) : Prop :=
  ∀ n e : ℕ, s ≤ n → n < s+len → n < 390 → e < 106 → e ≤ 4*(n+1) →
    0 ≤ (a n * a (n+2) - a (n+1)^2).coeff (4*(n+1)-e)

lemma run_sound (s len : ℕ) (h : run s len = true) : Covered s len := by
  induction len generalizing s with
  | zero => intro n e hs hl; omega
  | succ len ih =>
    unfold run at h
    rw [scan, Bool.and_eq_true] at h
    intro n e hs hl hn he ht
    by_cases hsn : s = n
    · subst s
      exact single n e hn he ht h.1
    · exact ih (s+1) h.2 n e (by omega) (by omega) hn he ht

lemma glue (s a b : ℕ) (l : Covered s a) (r : Covered (s+a) b) :
    Covered s (a+b) := by
  intro n e hs hl
  by_cases h : n < s+a
  · exact l n e hs h
  · exact r n e (by omega) (by omega)

end ReverseBand
namespace PackedBench
def zipDiff (sub : Nat → Nat → Option Nat) (prev : Nat) : List Nat → Option (List Nat)
  | [] => some []
  | x::xs => do
    let h ← sub x prev
    let tail ← zipDiff sub x xs
    pure (h::tail)

def diffRow (sub : Nat → Nat → Option Nat) : List Nat → Option (List Nat)
  | [] => some []
  | x::xs => zipDiff sub x xs

def block (sub : Nat → Nat → Option Nat) : Nat → List Nat → Option (List Nat)
  | 0, xs => some xs
  | k+1, xs => do
    let ys ← diffRow sub xs
    block sub k ys
end PackedBench
namespace YWBNewton
open Finset Polynomial OMA.S_mo_491762
open scoped fwdDiff

lemma difference_zero (k : ℕ) :
    (fwdDiff (1 : ℕ))^[k] (0 : ℕ → ℤ) = 0 := by
  ext n
  simp [fwdDiff_iter_eq_sum_shift]

lemma difference_weaken (f : ℕ → ℤ) {d k : ℕ}
    (h : (fwdDiff 1)^[d] f = 0) (hd : d ≤ k) : (fwdDiff 1)^[k] f = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm, Function.iterate_add_apply, h, difference_zero]

lemma difference_product (k : ℕ) (f g : ℕ → ℤ) (p q : ℕ)
    (hf : (fwdDiff 1)^[p] f = 0) (hg : (fwdDiff 1)^[q] g = 0)
    (hk : p + q ≤ k + 1) : (fwdDiff 1)^[k] (f * g) = 0 := by
  induction k generalizing f g p q with
  | zero =>
    rcases (show p = 0 ∨ q = 0 by omega) with rfl | rfl
    · simp [show f = 0 from hf]
    · simp [show g = 0 from hg]
  | succ k ih =>
    cases p with
    | zero => simpa [show f = 0 from hf] using difference_zero (k+1)
    | succ p =>
      cases q with
      | zero => simpa [show g = 0 from hg] using difference_zero (k+1)
      | succ q =>
        have hshift : (fwdDiff 1)^[q+1] (fun x => g (x+1)) = 0 := by
          ext x
          rw [fwdDiff_iter_comp_add, hg]
          rfl
        have hprod : fwdDiff 1 (f*g) =
            fwdDiff 1 f * (fun x => g (x+1)) + f * fwdDiff 1 g := by
          ext x
          simp only [fwdDiff, Pi.mul_apply, Pi.add_apply]
          ring
        rw [Function.iterate_succ_apply, hprod, fwdDiff_iter_add,
          ih _ _ p (q+1) (by simpa only [Function.iterate_succ_apply] using hf) hshift (by omega),
          ih _ _ (p+1) q hf (by simpa only [Function.iterate_succ_apply] using hg) (by omega),
          add_zero]

lemma difference_choose (i : ℕ) :
    (fwdDiff 1)^[i+1] (fun n : ℕ => (n.choose i : ℤ)) = 0 := by
  have h := fwdDiff_iter_choose 0 i
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one] at h
  rw [Function.iterate_succ_apply', h, fwdDiff_const]
  rfl

lemma difference_choose_squared (i : ℕ) :
    (fwdDiff 1)^[2*i+1] (fun n : ℕ => (n.choose i : ℤ)^2) = 0 := by
  simpa only [pow_two, Pi.mul_def] using difference_product (2*i+1)
    (fun n : ℕ => (n.choose i : ℤ)) (fun n : ℕ => (n.choose i : ℤ))
    (i+1) (i+1) (difference_choose i) (difference_choose i) (by omega)
lemma difference_sub (k : ℕ) (f g : ℕ → ℤ) :
    (fwdDiff 1)^[k] (f-g) = (fwdDiff 1)^[k] f - (fwdDiff 1)^[k] g := by
  funext n
  simp [fwdDiff_iter_eq_sum_shift, mul_sub, sum_sub_distrib]
lemma newton_evaluation (f : ℕ → ℤ) (d n : ℕ)
    (h : (fwdDiff 1)^[d+1] f = 0) :
    f n = ∑ r ∈ range (d+1), (n.choose r : ℤ) * (fwdDiff 1)^[r] f 0 := by
  have hn := shift_eq_sum_fwdDiff_iter 1 f n 0
  simp only [zero_add, nsmul_eq_mul, Nat.cast_id, mul_one] at hn
  rw [hn]
  rcases le_total n d with hnd | hdn
  · apply sum_subset (range_mono (by omega))
    intro r _ hr
    simp only [mem_range, not_lt] at hr
    simp [Nat.choose_eq_zero_of_lt (show n < r by omega)]
  · symm
    apply sum_subset (range_mono (by omega))
    intro r _ hr
    simp only [mem_range, not_lt] at hr
    rw [difference_weaken _ h hr]
    simp

end YWBNewton
namespace PackedBench
open scoped fwdDiff
def Models (digit : Nat → Nat) (f : Nat → ℤ) (xs : List Nat) : Prop :=
  ∀ i v, xs[i]? = some v → (digit v : ℤ) = f i

def Sound (digit : Nat → Nat) (sub : Nat → Nat → Option Nat) : Prop :=
  ∀ a b c, sub a b = some c → (digit c : ℤ) = (digit a : ℤ) - digit b

lemma zip_spec {digit sub} (hs : Sound digit sub) (xs : List Nat)
    (prev : Nat) (ys : List Nat) (f : Nat → ℤ)
    (hp : (digit prev : ℤ) = f 0) (hx : Models digit (fun i => f (i+1)) xs)
    (hz : zipDiff sub prev xs = some ys) :
    ys.length = xs.length ∧ Models digit (fwdDiff 1 f) ys := by
  induction xs generalizing prev ys f with
  | nil =>
    simp [zipDiff] at hz
    subst ys
    exact ⟨rfl, by simp [Models]⟩
  | cons a as ih =>
    cases ha : sub a prev with
    | none => simp [zipDiff, ha] at hz
    | some v =>
      cases ht : zipDiff sub a as with
      | none => simp [zipDiff, ha, ht] at hz
      | some tail =>
        simp [zipDiff, ha, ht] at hz
        subst ys
        have h0 := hx 0 a (by simp)
        have hn : Models digit (fun i => f ((i+1)+1)) as := by
          intro i z h
          exact hx (i+1) z (by simpa using h)
        obtain ⟨hlen, hm⟩ := ih a tail (fun i => f (i+1)) h0 hn ht
        refine ⟨by simp [hlen], ?_⟩
        intro i z h
        cases i with
        | zero =>
          simp at h
          subst z
          simpa [fwdDiff, hp, h0] using hs a prev v ha
        | succ i =>
          exact hm i z (by simpa using h)

lemma diff_spec {digit sub} (hs : Sound digit sub) (xs ys : List Nat) (f : Nat → ℤ)
    (hx : Models digit f xs) (h : diffRow sub xs = some ys) :
    ys.length = xs.length-1 ∧ Models digit (fwdDiff 1 f) ys := by
  cases xs with
  | nil =>
    simp [diffRow] at h
    subst ys
    exact ⟨rfl, by simp [Models]⟩
  | cons x xs =>
    apply zip_spec hs xs x ys f (hx 0 x (by simp)) _ h
    intro i z hz
    exact hx (i+1) z (by simpa using hz)

lemma block_spec {digit sub} (hs : Sound digit sub) (k : Nat) (xs ys : List Nat)
    (f : Nat → ℤ) (hx : Models digit f xs) (h : block sub k xs = some ys) :
    ys.length = xs.length-k ∧ Models digit ((fwdDiff 1)^[k] f) ys := by
  induction k generalizing xs ys f with
  | zero =>
    simp [block] at h
    subst ys
    exact ⟨by simp, hx⟩
  | succ k ih =>
    cases ht : diffRow sub xs with
    | none => simp [block, ht] at h
    | some next =>
      simp [block, ht] at h
      obtain ⟨hl, hm⟩ := diff_spec hs xs next f hx ht
      obtain ⟨hl', hm'⟩ := ih next ys _ hm h
      exact ⟨by omega, by simpa [Function.iterate_succ_apply] using hm'⟩

lemma block_add (sub : Nat → Nat → Option Nat) (a b : Nat) (xs : List Nat) :
    block sub (a+b) xs = (block sub a xs).bind (block sub b) := by
  induction a generalizing xs with
  | zero => simp [block]
  | succ a ih =>
    rw [Nat.succ_add]
    cases h : diffRow sub xs <;> simp [block, h, ih]

lemma nonneg_differences {digit sub} (hs : Sound digit sub) (k : Nat) (xs ys : List Nat)
    (f : Nat → ℤ) (hx : Models digit f xs) (h : block sub k xs = some ys)
    {r : Nat} (hr : r ≤ k) (hl : r < xs.length) : 0 ≤ (fwdDiff 1)^[r] f 0 := by
  rw [show k = r+(k-r) by omega, block_add] at h
  cases h' : block sub r xs with
  | none => simp [h'] at h
  | some mid =>
    obtain ⟨hn,hm⟩ := block_spec hs r xs mid f hx h'
    have hp : 0 < mid.length := by omega
    rw [← hm 0 mid[0] (List.getElem?_eq_getElem hp)]
    exact Int.natCast_nonneg _


end PackedBench
namespace Tables

open PackedBench ReverseBand

def guard : ℕ := eval% (guardMask 7168 106)
theorem guard_ok : guard = guardMask 7168 106 := by decide +kernel
def rawTest := checkedSub (106*7168) guard

-- Add one low-order column for the difference computation only.
-- The scaled factorials otherwise make many huge naturals agree in their
-- low bits. Distinct low bits speed up the kernel's comparisons. Neither
-- the values nor the formula for this auxiliary column are trusted:
-- read_mark projects it away, and checkedSub verifies every subtraction.
def column : List ℕ := eval% ((List.range 660).map fun i =>
  (i+600).factorial / i.factorial / (600 : ℕ).factorial)

def mark (n v : ℕ) := column.getD n 0 % (2^7168) + (v <<< 7168)

lemma restore_column (w u v i : ℕ) :
    lane (2^w) (i+1) (u % (2^w) + (v <<< w)) = lane (2^w) i v := by
  rw [lane_next, Nat.shiftLeft_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), zero_add]

lemma read_mark (n v i : ℕ) :
    lane (2^7168) (i+1) (mark n v) = lane (2^7168) i v :=
  restore_column 7168 (column.getD n 0) v i

def diffGuard : ℕ := eval% (guardMask 7168 107)
theorem diffGuard_ok : diffGuard = guardMask 7168 107 := by decide +kernel
def test := checkedSub (107*7168) diffGuard


def scale (n v : ℕ) := v * (n+2).factorial^2 / (2*n-105).factorial

def gap (n a b c : ℕ) :=
  rawTest (scale n a * scale n c) (scale n b * scale n b)

def sample : ℕ → ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, _, _ => some []
  | k+1, n, x, y => do
    let z := encode (n+2)
    let v ← gap n x y z
    let t ← sample k (n+1) y z
    pure (mark n v::t)

def batch (n k : ℕ) := sample k n (encode n) (encode (n+1))

end Tables
namespace Tables

open PackedBench ReverseBand
theorem joinBatch (n k l : ℕ) {xs ys : List ℕ}
    (left : batch n k = some xs) (right : batch (n+k) l = some ys) :
    batch n (k+l) = some (xs ++ ys) := by
  induction k generalizing n xs with
  | zero =>
    simp [batch, sample] at left
    subst xs
    simpa using right
  | succ k ih =>
    unfold batch at left ⊢
    rw [Nat.succ_add, sample]
    rw [sample] at left
    cases h : gap n (encode n) (encode (n+1)) (encode (n+2)) with
    | none => simp [h] at left
    | some v =>
      cases ht : batch (n+1) k with
      | none =>
        unfold batch at ht
        simp [h, ht] at left
      | some t =>
        have rest := ih (n+1) ht (by rw [show n+1+k = n+(k+1) by omega]; exact right)
        unfold batch at ht rest
        simp [h, ht] at left
        subst xs
        simp [rest]

theorem joinBlock (a b : ℕ) (xs ys zs : List ℕ)
    (l : block test a xs = some ys) (r : block test b ys = some zs) :
    block test (a+b) xs = some zs := by
  rw [block_add, l]
  exact r

end Tables

namespace ClearedRows

open ReverseBand Tables PackedBench MomentCost AnalyticPacking
open Finset Polynomial OMA.S_mo_491762

-- For e ≤ t the nonzero summands for the reflected coefficient
-- correspond to choosing i and e-i omitted positions.
theorem reflected (t e : ℕ) (he : e ≤ t) :
    revRow t e = ∑ i ∈ range (e+1),
      t.choose i ^ 2 * t.choose (e-i) ^ 2 * (2*t-e).choose (t-i) := by
  let w (j : ℕ) := t.choose j ^ 2 * t.choose (2*t-e-j) ^ 2 * (2*t-e).choose j
  rw [revRow, if_pos (by omega)]
  change (∑ j ∈ range (2*t-e+1), w j) = _
  have h : (∑ j ∈ range (t+1), w j) = ∑ j ∈ range (2*t-e+1), w j := by
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    have hj' : t < j := by simp only [mem_range] at hj; omega
    simp [w, Nat.choose_eq_zero_of_lt hj']
  rw [← h, ← sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  calc
    _ = ∑ i ∈ range (e+1), w (t-i) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro j hj hj'
      simp only [mem_range] at hj hj'
      have : t < 2*t-e-(t-j) := by omega
      simp [w, Nat.choose_eq_zero_of_lt this]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      unfold w
      rw [Nat.choose_symm (show i ≤ t by omega), show 2*t-e-(t-i) = t-(e-i) by omega,
        Nat.choose_symm (show e-i ≤ t by omega)]

theorem cross (t e i : ℕ) (hi : i ≤ e) (he : e ≤ t) :
    (2*t-e).choose (t-i) * t.factorial^2 =
      (2*t-e).factorial * t.descFactorial i * t.descFactorial (e-i) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show t-i ≤ 2*t-e by omega)
  rw [show 2*t-e-(t-i) = t-(e-i) by omega] at h
  rw [← h, pow_two]
  conv_lhs =>
    arg 2
    lhs
    rw [← Nat.factorial_mul_descFactorial (show i ≤ t by omega)]
  conv_lhs =>
    arg 2
    rhs
    rw [← Nat.factorial_mul_descFactorial (show e-i ≤ t by omega)]
  ring

def summand (n s e i : ℕ) :=
  let t := n+s
  t.choose i ^ 2 * t.choose (e-i) ^ 2 *
    t.descFactorial i * t.descFactorial (e-i) *
    (2*t-e).descFactorial (105+2*s-e) *
    (n+2).descFactorial (2-s) ^ 2

def row (n s e : ℕ) := ∑ i ∈ range (e+1), summand n s e i
def den (n : ℕ) := (2*n-105).factorial
def num (n : ℕ) := (n+2).factorial^2

set_option maxHeartbeats 1000000 in
theorem clear (n s e : ℕ) (hn : 105 ≤ n) (hs : s ≤ 2) (he : e ≤ 105) :
    den n * row n s e = revRow (n+s) e * num n := by
  rw [reflected _ _ (by omega), row, Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ e := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have remove := Nat.factorial_mul_descFactorial (show 105+2*s-e ≤ 2*(n+s)-e by omega)
  rw [show 2*(n+s)-e-(105+2*s-e) = 2*n-105 by omega] at remove
  have extend := Nat.factorial_mul_descFactorial (show 2-s ≤ n+2 by omega)
  rw [show n+2-(2-s) = n+s by omega] at extend
  unfold summand den num
  dsimp only
  rw [← extend, mul_pow]
  have h := cross (n+s) e i hi' (by omega)
  rw [← remove] at h
  conv_rhs => rw [← mul_assoc, mul_assoc (_ * _) _ ((n+s).factorial ^ 2), h]
  ring

theorem scale_poly (b n s : ℕ) (hn : 105 ≤ n) (hs : s ≤ 2) :
    scale n ((digitsPoly 105 (revRow (n+s))).eval b) = (digitsPoly 105 (row n s)).eval b := by
  rw [scale, digitsPoly_eval, digitsPoly_eval]
  apply Nat.div_eq_of_eq_mul_right (Nat.factorial_pos _)
  change (∑ j ∈ range (105+1), revRow (n+s) j * b^j) * num n =
    den n * ∑ j ∈ range (105+1), row n s j * b^j
  rw [Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← mul_assoc, clear _ _ _ hn hs (Nat.lt_succ_iff.mp (mem_range.mp hi)), mul_right_comm]

theorem scale_encode (n s : ℕ) (hn : 105 ≤ n) (hs : s ≤ 2) :
    scale n (encode (n+s)) = (digitsPoly 105 (row n s)).eval (2^7168) := by
  rw [← encode_spec, scale_poly _ _ _ hn hs]

end ClearedRows

namespace ClearedRows

open ReverseBand Tables PackedBench MomentCost AnalyticPacking
open Finset Polynomial OMA.S_mo_491762

def convRow (n s t e : ℕ) : ℕ := ∑ i ∈ range (e+1), row n s i * row n t (e-i)
def net (e n : ℕ) : ℤ := (convRow n 0 2 e : ℤ) - convRow n 1 1 e

theorem identity (n s t e : ℕ) (hn : 105 ≤ n) (hs : s ≤ 2) (ht : t ≤ 2)
    (hst : s+t=2) (he : e ≤ 105) :
    (den n : ℤ)^2 * convRow n s t e =
      (a (n+s) * a (n+t)).coeff (4*(n+1)-e) * (num n : ℤ)^2 := by
  have hr := congrArg (fun p : ℤ[X] => p.coeff e)
    (reflect_mul (a (n+s)) (a (n+t)) (degree_bound (n+s)) (degree_bound (n+t)))
  rw [coeff_reflect, revAt_le (by omega : e ≤ 2*(n+s)+2*(n+t)),
    show 2*(n+s)+2*(n+t) = 4*(n+1) by omega] at hr
  rw [convRow, Nat.cast_sum, hr, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (reflect (2*(n+s)) (a (n+s))).coeff i * (reflect (2*(n+t)) (a (n+t))).coeff j),
    Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [← rev_cast, ← rev_cast]
  have l := clear n s i hn hs (by omega)
  have r := clear n t (e-i) hn ht (by omega)
  exact_mod_cast (show den n ^ 2 * (row n s i * row n t (e-i)) =
      revRow (n+s) i * revRow (n+t) (e-i) * num n ^ 2 by
    rw [show den n^2 * (row n s i * row n t (e-i)) =
      (den n * row n s i) * (den n * row n t (e-i)) by ring, l, r]
    ring)

theorem sign (n e : ℕ) (hn : 105 ≤ n) (he : e ≤ 105) (h : 0 ≤ net e n) :
    0 ≤ (a n * a (n+2) - a (n+1)^2).coeff (4*(n+1)-e) := by
  have hh := mul_nonneg (sq_nonneg (den n : ℤ)) h
  rw [net, mul_sub, identity n 0 2 e hn (by decide) (by decide) (by decide) he,
    identity n 1 1 e hn (by decide) (by decide) (by decide) he, ← sub_mul] at hh
  rw [sq, coeff_sub]
  have hp : 0 < (num n : ℤ) := by exact_mod_cast pow_pos (Nat.factorial_pos (n+2)) 2
  exact nonneg_of_mul_nonneg_left hh (pow_pos hp _)

def boundRow := 106 * 2048^319

set_option maxHeartbeats 1000000 in
theorem row_le (n s e : ℕ) (hn : n ≤ 533) (hs : s ≤ 2) (he : e ≤ 105) :
    row n s e ≤ boundRow := by
  have hc (j : ℕ) : (n+s).choose j ≤ 2048^j :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have hd (t j : ℕ) (h : t ≤ 2048) : t.descFactorial j ≤ 2048^j :=
    (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left h _)
  calc
    _ ≤ ∑ _i ∈ range (e+1), 2048^319 := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_left (hc i) 2) (Nat.pow_le_pow_left (hc (e-i)) 2))
        (hd (n+s) i (by omega))) (hd (n+s) (e-i) (by omega)))
        (hd (2*(n+s)-e) (105+2*s-e) (by omega))) (Nat.pow_le_pow_left (hd (n+2) (2-s) (by omega)) 2))
      simp only [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ = (e+1)*2048^319 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

set_option maxRecDepth 30000 in
theorem packed (n s t e : ℕ) (hn : 105 ≤ n) (hb : n ≤ 533) (hs : s ≤ 2) (ht : t ≤ 2)
    (he : e ≤ 105) :
    lane (2^7168) e (scale n (encode (n+s)) * scale n (encode (n+t))) = convRow n s t e := by
  have big : 106 * (boundRow * boundRow) < 2^7168 := by decide +kernel
  have h := digit_product (2^7168) e boundRow boundRow
    (digitsPoly 105 (row n s)) (digitsPoly 105 (row n t))
    (by intro j hj; rw [digitsPoly_coeff _ _ _ (by omega)]; exact row_le _ _ _ hb hs (by omega))
    (by intro j hj; rw [digitsPoly_coeff _ _ _ (by omega)]; exact row_le _ _ _ hb ht (by omega))
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (show e+1 ≤ 106 by omega)) big)
  rw [scale_encode n s hn hs, scale_encode n t hn ht, lane, h, convRow]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [digitsPoly_coeff _ _ _ (by omega), digitsPoly_coeff _ _ _ (by omega)]

theorem gap_sound (n e z : ℕ) (hn : 105 ≤ n) (hb : n ≤ 533) (he : e ≤ 105)
    (h : gap n (encode n) (encode (n+1)) (encode (n+2)) = some z) :
    (lane (2^7168) e z : ℤ) = net e n := by
  unfold gap rawTest at h
  rw [guard_ok] at h
  have hd := checkedSub_sound 7168 106 _ _ z e (by decide) (by omega) h
  have h02 := packed n 0 2 e hn hb (by decide) (by decide) he
  rw [Nat.add_zero] at h02
  rw [hd, h02,
    packed n 1 1 e hn hb (by decide) (by decide) he, net]

end ClearedRows

namespace ClearedRows

open Finset YWBNewton
open scoped fwdDiff

def Low (d : ℕ) (f : ℕ → ℤ) := (fwdDiff 1)^[d+1] f = 0

lemma Low.raise {a b : ℕ} {f : ℕ → ℤ} (h : Low a f) (le : a ≤ b) : Low b f :=
  difference_weaken f h (Nat.succ_le_succ le)

lemma Low.congr {a : ℕ} {f g : ℕ → ℤ} (h : Low a f) (eq : ∀ x, f x = g x) : Low a g :=
  (funext eq : f = g) ▸ h

lemma Low.times {a b : ℕ} {f g : ℕ → ℤ} (h : Low a f) (k : Low b g) :
    Low (a+b) (fun x => f x * g x) :=
  difference_product (a+b+1) f g (a+1) (b+1) h k (by omega)

lemma Low.square {a : ℕ} {f : ℕ → ℤ} (h : Low a f) :
    Low (a+a) (fun x => f x ^ 2) := by
  simpa only [pow_two] using h.times h

lemma low_sum (d m : ℕ) (v : ℕ → ℕ → ℤ) (h : ∀ i ≤ m, Low d (v i)) :
    Low d (fun x => ∑ i ∈ range (m+1), v i x) := by
  have hex : (fun x => ∑ i ∈ range (m+1), v i x) = ∑ i ∈ range (m+1), v i := by
    funext x
    rw [Finset.sum_apply]
  rw [Low, hex, fwdDiff_iter_finsetSum]
  exact sum_eq_zero fun i hi => h i (Nat.lt_succ_iff.mp (mem_range.mp hi))

lemma low_fall (a b d : ℕ) (hb : d ≤ b) :
    Low d (fun x : ℕ => ((a*x+b).descFactorial d : ℤ)) := by
  induction d with
  | zero =>
    simp only [Low, Nat.descFactorial_zero, Nat.cast_one]
    rfl
  | succ d ih =>
    have affine : Low 1 (fun x : ℕ => ((a*x+b-d : ℕ) : ℤ)) := by
      unfold Low
      funext x
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, fwdDiff,
        Pi.zero_apply, Nat.cast_sub (show d ≤ a*x+b by omega),
        Nat.cast_sub (show d ≤ a*(x+1)+b by omega),
        Nat.cast_sub (show d ≤ a*(x+1+1)+b by omega)]
      push_cast
      ring
    simp only [Nat.descFactorial_succ, Nat.cast_mul]
    exact (affine.times (ih (by omega))).raise (by omega)

lemma low_choose_sq (b i : ℕ) :
    Low (2*i) (fun x : ℕ => ((x+b).choose i : ℤ)^2) := by
  unfold Low
  funext x
  exact (fwdDiff_iter_comp_add 1 (fun x : ℕ => (x.choose i : ℤ)^2) b (2*i+1) x).trans
    (congrFun (difference_choose_squared i) (x+b))

set_option maxHeartbeats 900000 in
lemma low_term (s e i : ℕ) (hs : s ≤ 2) (he : e ≤ 105) (hi : i ≤ e) :
    Low (109+2*e) (fun x : ℕ => (summand (x+105) s e i : ℤ)) := by
  have h₁ := (low_choose_sq (105+s) i).times (low_choose_sq (105+s) (e-i))
  have h₂ := (h₁.times (low_fall 1 (105+s) i (by omega))).times
    (low_fall 1 (105+s) (e-i) (by omega))
  have h₃ := h₂.times (low_fall 2 (2*(105+s)-e) (105+2*s-e) (by omega))
  have h₄ := h₃.times (low_fall 1 107 (2-s) (by omega)).square
  refine (h₄.raise (b := 109+2*e) (by omega)).congr ?_
  intro x
  simp only [summand, Nat.cast_mul, Nat.cast_pow, one_mul, Nat.add_assoc,
    show 2*(x+(105+s))-e = 2*x+(2*(105+s)-e) by omega]

lemma low_row (s e : ℕ) (hs : s ≤ 2) (he : e ≤ 105) :
    Low (109+2*e) (fun x : ℕ => (row (x+105) s e : ℤ)) := by
  simp only [row, Nat.cast_sum]
  exact low_sum _ e (fun i x => (summand (x+105) s e i : ℤ)) (low_term s e · hs he)

lemma low_conv (s t e : ℕ) (hs : s ≤ 2) (ht : t ≤ 2) (he : e ≤ 105) :
    Low 428 (fun x : ℕ => (convRow (x+105) s t e : ℤ)) := by
  simp only [convRow, Nat.cast_sum, Nat.cast_mul]
  apply low_sum _ e (fun i x => (row (x+105) s i : ℤ) * row (x+105) t (e-i))
  intro i hi
  exact ((low_row s i hs (by omega)).times (low_row t (e-i) ht (by omega))).raise (by omega)

theorem low_net (e : ℕ) (he : e ≤ 105) : Low 428 (fun x => net e (x+105)) := by
  have u := low_conv 0 2 e (by decide) (by decide) he
  have v := low_conv 1 1 e (by decide) (by decide) he
  unfold Low at u v ⊢
  change (fwdDiff 1)^[428+1] ((fun x => (convRow (x+105) 0 2 e : ℤ)) -
    (fun x => (convRow (x+105) 1 1 e : ℤ))) = 0
  rw [difference_sub, u, v, sub_zero]

end ClearedRows

namespace ClearedRows
open Finset ReverseBand Tables PackedBench YWBNewton
open scoped fwdDiff

theorem sample_sound (e n k : ℕ) {xs : List ℕ}
    (he : e ≤ 105) (hn : 105 ≤ n) (hb : n+k ≤ 534) (h : batch n k = some xs) :
    xs.length = k ∧ Models (lane (2^7168) (e+1)) (fun i => net e (i+n)) xs := by
  induction k generalizing xs n with
  | zero =>
    simp [batch, sample] at h
    subst xs
    simp [Models]
  | succ k ih =>
    unfold batch at h
    rw [sample] at h
    cases hg : gap n (encode n) (encode (n+1)) (encode (n+2)) with
    | none => simp [hg] at h
    | some v =>
      cases ht : batch (n+1) k with
      | none =>
        unfold batch at ht
        simp [hg, ht] at h
      | some ys =>
        obtain ⟨len, next⟩ := ih (n+1) (by omega) (by omega) ht
        unfold batch at ht
        simp [hg, ht] at h
        subst xs
        refine ⟨by simp [len], ?_⟩
        intro i z hz
        dsimp only
        cases i with
        | zero =>
          simp at hz
          subst z
          rw [zero_add, read_mark]
          exact gap_sound _ _ _ hn (by omega) he hg
        | succ j =>
          rw [show j+1+n = j+(n+1) by omega]
          exact next j z (by simpa using hz)

theorem large {xs ys : List ℕ} (hx : batch 105 429 = some xs)
    (hy : block test 428 xs = some ys) (n e : ℕ) (hn : 105 ≤ n) (he : e ≤ 105) :
    0 ≤ net e n := by
  have sound : Sound (lane (2^7168) (e+1)) test := by
    intro a b c h
    apply checkedSub_sound 7168 107 _ _ _ _ (by decide) (by omega)
    simpa only [test, diffGuard_ok] using h
  obtain ⟨len, data⟩ := sample_sound e 105 429 he le_rfl (by decide) hx
  have eval := newton_evaluation (fun x => net e (x+105)) 428 (n-105) (low_net e he)
  rw [Nat.sub_add_cancel hn] at eval
  rw [eval]
  apply sum_nonneg
  intro i hi
  have hi' := mem_range.mp hi
  exact mul_nonneg (Int.natCast_nonneg _)
    (nonneg_differences sound 428 xs ys _ data hy (by omega) (by omega))

theorem all_rows {xs ys : List ℕ} (hx : batch 105 429 = some xs)
    (hy : block test 428 xs = some ys) (hz : Covered 0 105) :
    OMA.R_mo_491762_R2_H4_R1.H1 := by
  intro T e ht _ he hlt _
  cases T with
  | zero => omega
  | succ n =>
    by_cases h : n < 105
    · exact hz n e (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact sign n e (by omega) he (large hx hy n e (by omega) he)

end ClearedRows

namespace ReverseBand

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low0_6 : Covered 0 6 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low6_7 : Covered 6 7 := by
  apply run_sound
  decide +kernel

theorem low0_13 : Covered 0 13 := glue 0 6 7 low0_6 low6_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low13_6 : Covered 13 6 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low19_7 : Covered 19 7 := by
  apply run_sound
  decide +kernel

theorem low13_13 : Covered 13 13 := glue 13 6 7 low13_6 low19_7

theorem low0_26 : Covered 0 26 := glue 0 13 13 low0_13 low13_13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low26_6 : Covered 26 6 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low32_7 : Covered 32 7 := by
  apply run_sound
  decide +kernel

theorem low26_13 : Covered 26 13 := glue 26 6 7 low26_6 low32_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low39_6 : Covered 39 6 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low45_7 : Covered 45 7 := by
  apply run_sound
  decide +kernel

theorem low39_13 : Covered 39 13 := glue 39 6 7 low39_6 low45_7

theorem low26_26 : Covered 26 26 := glue 26 13 13 low26_13 low39_13

theorem low0_52 : Covered 0 52 := glue 0 26 26 low0_26 low26_26

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low52_6 : Covered 52 6 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low58_7 : Covered 58 7 := by
  apply run_sound
  decide +kernel

theorem low52_13 : Covered 52 13 := glue 52 6 7 low52_6 low58_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low65_6 : Covered 65 6 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low71_7 : Covered 71 7 := by
  apply run_sound
  decide +kernel

theorem low65_13 : Covered 65 13 := glue 65 6 7 low65_6 low71_7

theorem low52_26 : Covered 52 26 := glue 52 13 13 low52_13 low65_13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low78_6 : Covered 78 6 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low84_7 : Covered 84 7 := by
  apply run_sound
  decide +kernel

theorem low78_13 : Covered 78 13 := glue 78 6 7 low78_6 low84_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low91_7 : Covered 91 7 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low98_7 : Covered 98 7 := by
  apply run_sound
  decide +kernel

theorem low91_14 : Covered 91 14 := glue 91 7 7 low91_7 low98_7

theorem low78_27 : Covered 78 27 := glue 78 13 14 low78_13 low91_14

theorem low52_53 : Covered 52 53 := glue 52 26 27 low52_26 low78_27

theorem low0_105 : Covered 0 105 := glue 0 52 53 low0_52 low52_53

end ReverseBand

namespace Tables
open PackedBench ReverseBand

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows105 : List ℕ := eval% ((batch 105 6).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good105_6 : batch 105 6 = some rows105 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows111 : List ℕ := eval% ((batch 111 7).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good111_7 : batch 111 7 = some rows111 := by decide +kernel

def rows105_13 := rows105 ++ rows111
theorem good105_13 : batch 105 13 = some rows105_13 :=
  joinBatch 105 6 7 good105_6 good111_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows118 : List ℕ := eval% ((batch 118 6).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good118_6 : batch 118 6 = some rows118 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows124 : List ℕ := eval% ((batch 124 7).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good124_7 : batch 124 7 = some rows124 := by decide +kernel

def rows118_13 := rows118 ++ rows124
theorem good118_13 : batch 118 13 = some rows118_13 :=
  joinBatch 118 6 7 good118_6 good124_7

def rows105_26 := rows105_13 ++ rows118_13
theorem good105_26 : batch 105 26 = some rows105_26 :=
  joinBatch 105 13 13 good105_13 good118_13

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows131 : List ℕ := eval% ((batch 131 6).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good131_6 : batch 131 6 = some rows131 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows137 : List ℕ := eval% ((batch 137 7).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good137_7 : batch 137 7 = some rows137 := by decide +kernel

def rows131_13 := rows131 ++ rows137
theorem good131_13 : batch 131 13 = some rows131_13 :=
  joinBatch 131 6 7 good131_6 good137_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows144 : List ℕ := eval% ((batch 144 7).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good144_7 : batch 144 7 = some rows144 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows151 : List ℕ := eval% ((batch 151 7).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good151_7 : batch 151 7 = some rows151 := by decide +kernel

def rows144_14 := rows144 ++ rows151
theorem good144_14 : batch 144 14 = some rows144_14 :=
  joinBatch 144 7 7 good144_7 good151_7

def rows131_27 := rows131_13 ++ rows144_14
theorem good131_27 : batch 131 27 = some rows131_27 :=
  joinBatch 131 13 14 good131_13 good144_14

def rows105_53 := rows105_26 ++ rows131_27
theorem good105_53 : batch 105 53 = some rows105_53 :=
  joinBatch 105 26 27 good105_26 good131_27

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows158 : List ℕ := eval% ((batch 158 6).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good158_6 : batch 158 6 = some rows158 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows164 : List ℕ := eval% ((batch 164 7).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good164_7 : batch 164 7 = some rows164 := by decide +kernel

def rows158_13 := rows158 ++ rows164
theorem good158_13 : batch 158 13 = some rows158_13 :=
  joinBatch 158 6 7 good158_6 good164_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows171 : List ℕ := eval% ((batch 171 7).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good171_7 : batch 171 7 = some rows171 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows178 : List ℕ := eval% ((batch 178 7).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good178_7 : batch 178 7 = some rows178 := by decide +kernel

def rows171_14 := rows171 ++ rows178
theorem good171_14 : batch 171 14 = some rows171_14 :=
  joinBatch 171 7 7 good171_7 good178_7

def rows158_27 := rows158_13 ++ rows171_14
theorem good158_27 : batch 158 27 = some rows158_27 :=
  joinBatch 158 13 14 good158_13 good171_14

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows185 : List ℕ := eval% ((batch 185 6).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good185_6 : batch 185 6 = some rows185 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows191 : List ℕ := eval% ((batch 191 7).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good191_7 : batch 191 7 = some rows191 := by decide +kernel

def rows185_13 := rows185 ++ rows191
theorem good185_13 : batch 185 13 = some rows185_13 :=
  joinBatch 185 6 7 good185_6 good191_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows198 : List ℕ := eval% ((batch 198 7).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good198_7 : batch 198 7 = some rows198 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows205 : List ℕ := eval% ((batch 205 7).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good205_7 : batch 205 7 = some rows205 := by decide +kernel

def rows198_14 := rows198 ++ rows205
theorem good198_14 : batch 198 14 = some rows198_14 :=
  joinBatch 198 7 7 good198_7 good205_7

def rows185_27 := rows185_13 ++ rows198_14
theorem good185_27 : batch 185 27 = some rows185_27 :=
  joinBatch 185 13 14 good185_13 good198_14

def rows158_54 := rows158_27 ++ rows185_27
theorem good158_54 : batch 158 54 = some rows158_54 :=
  joinBatch 158 27 27 good158_27 good185_27

def rows105_107 := rows105_53 ++ rows158_54
theorem good105_107 : batch 105 107 = some rows105_107 :=
  joinBatch 105 53 54 good105_53 good158_54

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows212 : List ℕ := eval% ((batch 212 6).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good212_6 : batch 212 6 = some rows212 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows218 : List ℕ := eval% ((batch 218 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good218_3 : batch 218 3 = some rows218 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows221 : List ℕ := eval% ((batch 221 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good221_4 : batch 221 4 = some rows221 := by decide +kernel

def rows218_7 := rows218 ++ rows221
theorem good218_7 : batch 218 7 = some rows218_7 :=
  joinBatch 218 3 4 good218_3 good221_4

def rows212_13 := rows212 ++ rows218_7
theorem good212_13 : batch 212 13 = some rows212_13 :=
  joinBatch 212 6 7 good212_6 good218_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows225 : List ℕ := eval% ((batch 225 6).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good225_6 : batch 225 6 = some rows225 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows231 : List ℕ := eval% ((batch 231 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good231_3 : batch 231 3 = some rows231 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows234 : List ℕ := eval% ((batch 234 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good234_4 : batch 234 4 = some rows234 := by decide +kernel

def rows231_7 := rows231 ++ rows234
theorem good231_7 : batch 231 7 = some rows231_7 :=
  joinBatch 231 3 4 good231_3 good234_4

def rows225_13 := rows225 ++ rows231_7
theorem good225_13 : batch 225 13 = some rows225_13 :=
  joinBatch 225 6 7 good225_6 good231_7

def rows212_26 := rows212_13 ++ rows225_13
theorem good212_26 : batch 212 26 = some rows212_26 :=
  joinBatch 212 13 13 good212_13 good225_13

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows238 : List ℕ := eval% ((batch 238 6).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good238_6 : batch 238 6 = some rows238 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows244 : List ℕ := eval% ((batch 244 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good244_3 : batch 244 3 = some rows244 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows247 : List ℕ := eval% ((batch 247 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good247_4 : batch 247 4 = some rows247 := by decide +kernel

def rows244_7 := rows244 ++ rows247
theorem good244_7 : batch 244 7 = some rows244_7 :=
  joinBatch 244 3 4 good244_3 good247_4

def rows238_13 := rows238 ++ rows244_7
theorem good238_13 : batch 238 13 = some rows238_13 :=
  joinBatch 238 6 7 good238_6 good244_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows251 : List ℕ := eval% ((batch 251 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good251_3 : batch 251 3 = some rows251 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows254 : List ℕ := eval% ((batch 254 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good254_4 : batch 254 4 = some rows254 := by decide +kernel

def rows251_7 := rows251 ++ rows254
theorem good251_7 : batch 251 7 = some rows251_7 :=
  joinBatch 251 3 4 good251_3 good254_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows258 : List ℕ := eval% ((batch 258 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good258_3 : batch 258 3 = some rows258 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows261 : List ℕ := eval% ((batch 261 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good261_4 : batch 261 4 = some rows261 := by decide +kernel

def rows258_7 := rows258 ++ rows261
theorem good258_7 : batch 258 7 = some rows258_7 :=
  joinBatch 258 3 4 good258_3 good261_4

def rows251_14 := rows251_7 ++ rows258_7
theorem good251_14 : batch 251 14 = some rows251_14 :=
  joinBatch 251 7 7 good251_7 good258_7

def rows238_27 := rows238_13 ++ rows251_14
theorem good238_27 : batch 238 27 = some rows238_27 :=
  joinBatch 238 13 14 good238_13 good251_14

def rows212_53 := rows212_26 ++ rows238_27
theorem good212_53 : batch 212 53 = some rows212_53 :=
  joinBatch 212 26 27 good212_26 good238_27

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows265 : List ℕ := eval% ((batch 265 6).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good265_6 : batch 265 6 = some rows265 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows271 : List ℕ := eval% ((batch 271 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good271_3 : batch 271 3 = some rows271 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows274 : List ℕ := eval% ((batch 274 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good274_4 : batch 274 4 = some rows274 := by decide +kernel

def rows271_7 := rows271 ++ rows274
theorem good271_7 : batch 271 7 = some rows271_7 :=
  joinBatch 271 3 4 good271_3 good274_4

def rows265_13 := rows265 ++ rows271_7
theorem good265_13 : batch 265 13 = some rows265_13 :=
  joinBatch 265 6 7 good265_6 good271_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows278 : List ℕ := eval% ((batch 278 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good278_3 : batch 278 3 = some rows278 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows281 : List ℕ := eval% ((batch 281 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good281_4 : batch 281 4 = some rows281 := by decide +kernel

def rows278_7 := rows278 ++ rows281
theorem good278_7 : batch 278 7 = some rows278_7 :=
  joinBatch 278 3 4 good278_3 good281_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows285 : List ℕ := eval% ((batch 285 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good285_3 : batch 285 3 = some rows285 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows288 : List ℕ := eval% ((batch 288 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good288_4 : batch 288 4 = some rows288 := by decide +kernel

def rows285_7 := rows285 ++ rows288
theorem good285_7 : batch 285 7 = some rows285_7 :=
  joinBatch 285 3 4 good285_3 good288_4

def rows278_14 := rows278_7 ++ rows285_7
theorem good278_14 : batch 278 14 = some rows278_14 :=
  joinBatch 278 7 7 good278_7 good285_7

def rows265_27 := rows265_13 ++ rows278_14
theorem good265_27 : batch 265 27 = some rows265_27 :=
  joinBatch 265 13 14 good265_13 good278_14

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows292 : List ℕ := eval% ((batch 292 6).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good292_6 : batch 292 6 = some rows292 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows298 : List ℕ := eval% ((batch 298 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good298_3 : batch 298 3 = some rows298 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows301 : List ℕ := eval% ((batch 301 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good301_4 : batch 301 4 = some rows301 := by decide +kernel

def rows298_7 := rows298 ++ rows301
theorem good298_7 : batch 298 7 = some rows298_7 :=
  joinBatch 298 3 4 good298_3 good301_4

def rows292_13 := rows292 ++ rows298_7
theorem good292_13 : batch 292 13 = some rows292_13 :=
  joinBatch 292 6 7 good292_6 good298_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows305 : List ℕ := eval% ((batch 305 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good305_3 : batch 305 3 = some rows305 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows308 : List ℕ := eval% ((batch 308 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good308_4 : batch 308 4 = some rows308 := by decide +kernel

def rows305_7 := rows305 ++ rows308
theorem good305_7 : batch 305 7 = some rows305_7 :=
  joinBatch 305 3 4 good305_3 good308_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows312 : List ℕ := eval% ((batch 312 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good312_3 : batch 312 3 = some rows312 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows315 : List ℕ := eval% ((batch 315 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good315_4 : batch 315 4 = some rows315 := by decide +kernel

def rows312_7 := rows312 ++ rows315
theorem good312_7 : batch 312 7 = some rows312_7 :=
  joinBatch 312 3 4 good312_3 good315_4

def rows305_14 := rows305_7 ++ rows312_7
theorem good305_14 : batch 305 14 = some rows305_14 :=
  joinBatch 305 7 7 good305_7 good312_7

def rows292_27 := rows292_13 ++ rows305_14
theorem good292_27 : batch 292 27 = some rows292_27 :=
  joinBatch 292 13 14 good292_13 good305_14

def rows265_54 := rows265_27 ++ rows292_27
theorem good265_54 : batch 265 54 = some rows265_54 :=
  joinBatch 265 27 27 good265_27 good292_27

def rows212_107 := rows212_53 ++ rows265_54
theorem good212_107 : batch 212 107 = some rows212_107 :=
  joinBatch 212 53 54 good212_53 good265_54

def rows105_214 := rows105_107 ++ rows212_107
theorem good105_214 : batch 105 214 = some rows105_214 :=
  joinBatch 105 107 107 good105_107 good212_107

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows319 : List ℕ := eval% ((batch 319 6).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good319_6 : batch 319 6 = some rows319 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows325 : List ℕ := eval% ((batch 325 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good325_3 : batch 325 3 = some rows325 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows328 : List ℕ := eval% ((batch 328 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good328_4 : batch 328 4 = some rows328 := by decide +kernel

def rows325_7 := rows325 ++ rows328
theorem good325_7 : batch 325 7 = some rows325_7 :=
  joinBatch 325 3 4 good325_3 good328_4

def rows319_13 := rows319 ++ rows325_7
theorem good319_13 : batch 319 13 = some rows319_13 :=
  joinBatch 319 6 7 good319_6 good325_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows332 : List ℕ := eval% ((batch 332 6).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good332_6 : batch 332 6 = some rows332 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows338 : List ℕ := eval% ((batch 338 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good338_3 : batch 338 3 = some rows338 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows341 : List ℕ := eval% ((batch 341 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good341_4 : batch 341 4 = some rows341 := by decide +kernel

def rows338_7 := rows338 ++ rows341
theorem good338_7 : batch 338 7 = some rows338_7 :=
  joinBatch 338 3 4 good338_3 good341_4

def rows332_13 := rows332 ++ rows338_7
theorem good332_13 : batch 332 13 = some rows332_13 :=
  joinBatch 332 6 7 good332_6 good338_7

def rows319_26 := rows319_13 ++ rows332_13
theorem good319_26 : batch 319 26 = some rows319_26 :=
  joinBatch 319 13 13 good319_13 good332_13

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows345 : List ℕ := eval% ((batch 345 6).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good345_6 : batch 345 6 = some rows345 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows351 : List ℕ := eval% ((batch 351 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good351_3 : batch 351 3 = some rows351 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows354 : List ℕ := eval% ((batch 354 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good354_4 : batch 354 4 = some rows354 := by decide +kernel

def rows351_7 := rows351 ++ rows354
theorem good351_7 : batch 351 7 = some rows351_7 :=
  joinBatch 351 3 4 good351_3 good354_4

def rows345_13 := rows345 ++ rows351_7
theorem good345_13 : batch 345 13 = some rows345_13 :=
  joinBatch 345 6 7 good345_6 good351_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows358 : List ℕ := eval% ((batch 358 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good358_3 : batch 358 3 = some rows358 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows361 : List ℕ := eval% ((batch 361 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good361_4 : batch 361 4 = some rows361 := by decide +kernel

def rows358_7 := rows358 ++ rows361
theorem good358_7 : batch 358 7 = some rows358_7 :=
  joinBatch 358 3 4 good358_3 good361_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows365 : List ℕ := eval% ((batch 365 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good365_3 : batch 365 3 = some rows365 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows368 : List ℕ := eval% ((batch 368 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good368_4 : batch 368 4 = some rows368 := by decide +kernel

def rows365_7 := rows365 ++ rows368
theorem good365_7 : batch 365 7 = some rows365_7 :=
  joinBatch 365 3 4 good365_3 good368_4

def rows358_14 := rows358_7 ++ rows365_7
theorem good358_14 : batch 358 14 = some rows358_14 :=
  joinBatch 358 7 7 good358_7 good365_7

def rows345_27 := rows345_13 ++ rows358_14
theorem good345_27 : batch 345 27 = some rows345_27 :=
  joinBatch 345 13 14 good345_13 good358_14

def rows319_53 := rows319_26 ++ rows345_27
theorem good319_53 : batch 319 53 = some rows319_53 :=
  joinBatch 319 26 27 good319_26 good345_27

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows372 : List ℕ := eval% ((batch 372 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good372_3 : batch 372 3 = some rows372 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows375 : List ℕ := eval% ((batch 375 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good375_3 : batch 375 3 = some rows375 := by decide +kernel

def rows372_6 := rows372 ++ rows375
theorem good372_6 : batch 372 6 = some rows372_6 :=
  joinBatch 372 3 3 good372_3 good375_3

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows378 : List ℕ := eval% ((batch 378 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good378_3 : batch 378 3 = some rows378 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows381 : List ℕ := eval% ((batch 381 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good381_2 : batch 381 2 = some rows381 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows383 : List ℕ := eval% ((batch 383 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good383_2 : batch 383 2 = some rows383 := by decide +kernel

def rows381_4 := rows381 ++ rows383
theorem good381_4 : batch 381 4 = some rows381_4 :=
  joinBatch 381 2 2 good381_2 good383_2

def rows378_7 := rows378 ++ rows381_4
theorem good378_7 : batch 378 7 = some rows378_7 :=
  joinBatch 378 3 4 good378_3 good381_4

def rows372_13 := rows372_6 ++ rows378_7
theorem good372_13 : batch 372 13 = some rows372_13 :=
  joinBatch 372 6 7 good372_6 good378_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows385 : List ℕ := eval% ((batch 385 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good385_3 : batch 385 3 = some rows385 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows388 : List ℕ := eval% ((batch 388 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good388_2 : batch 388 2 = some rows388 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows390 : List ℕ := eval% ((batch 390 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good390_2 : batch 390 2 = some rows390 := by decide +kernel

def rows388_4 := rows388 ++ rows390
theorem good388_4 : batch 388 4 = some rows388_4 :=
  joinBatch 388 2 2 good388_2 good390_2

def rows385_7 := rows385 ++ rows388_4
theorem good385_7 : batch 385 7 = some rows385_7 :=
  joinBatch 385 3 4 good385_3 good388_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows392 : List ℕ := eval% ((batch 392 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good392_3 : batch 392 3 = some rows392 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows395 : List ℕ := eval% ((batch 395 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good395_2 : batch 395 2 = some rows395 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows397 : List ℕ := eval% ((batch 397 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good397_2 : batch 397 2 = some rows397 := by decide +kernel

def rows395_4 := rows395 ++ rows397
theorem good395_4 : batch 395 4 = some rows395_4 :=
  joinBatch 395 2 2 good395_2 good397_2

def rows392_7 := rows392 ++ rows395_4
theorem good392_7 : batch 392 7 = some rows392_7 :=
  joinBatch 392 3 4 good392_3 good395_4

def rows385_14 := rows385_7 ++ rows392_7
theorem good385_14 : batch 385 14 = some rows385_14 :=
  joinBatch 385 7 7 good385_7 good392_7

def rows372_27 := rows372_13 ++ rows385_14
theorem good372_27 : batch 372 27 = some rows372_27 :=
  joinBatch 372 13 14 good372_13 good385_14

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows399 : List ℕ := eval% ((batch 399 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good399_3 : batch 399 3 = some rows399 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows402 : List ℕ := eval% ((batch 402 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good402_3 : batch 402 3 = some rows402 := by decide +kernel

def rows399_6 := rows399 ++ rows402
theorem good399_6 : batch 399 6 = some rows399_6 :=
  joinBatch 399 3 3 good399_3 good402_3

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows405 : List ℕ := eval% ((batch 405 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good405_3 : batch 405 3 = some rows405 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows408 : List ℕ := eval% ((batch 408 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good408_2 : batch 408 2 = some rows408 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows410 : List ℕ := eval% ((batch 410 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good410_2 : batch 410 2 = some rows410 := by decide +kernel

def rows408_4 := rows408 ++ rows410
theorem good408_4 : batch 408 4 = some rows408_4 :=
  joinBatch 408 2 2 good408_2 good410_2

def rows405_7 := rows405 ++ rows408_4
theorem good405_7 : batch 405 7 = some rows405_7 :=
  joinBatch 405 3 4 good405_3 good408_4

def rows399_13 := rows399_6 ++ rows405_7
theorem good399_13 : batch 399 13 = some rows399_13 :=
  joinBatch 399 6 7 good399_6 good405_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows412 : List ℕ := eval% ((batch 412 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good412_3 : batch 412 3 = some rows412 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows415 : List ℕ := eval% ((batch 415 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good415_2 : batch 415 2 = some rows415 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows417 : List ℕ := eval% ((batch 417 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good417_2 : batch 417 2 = some rows417 := by decide +kernel

def rows415_4 := rows415 ++ rows417
theorem good415_4 : batch 415 4 = some rows415_4 :=
  joinBatch 415 2 2 good415_2 good417_2

def rows412_7 := rows412 ++ rows415_4
theorem good412_7 : batch 412 7 = some rows412_7 :=
  joinBatch 412 3 4 good412_3 good415_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows419 : List ℕ := eval% ((batch 419 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good419_3 : batch 419 3 = some rows419 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows422 : List ℕ := eval% ((batch 422 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good422_2 : batch 422 2 = some rows422 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows424 : List ℕ := eval% ((batch 424 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good424_2 : batch 424 2 = some rows424 := by decide +kernel

def rows422_4 := rows422 ++ rows424
theorem good422_4 : batch 422 4 = some rows422_4 :=
  joinBatch 422 2 2 good422_2 good424_2

def rows419_7 := rows419 ++ rows422_4
theorem good419_7 : batch 419 7 = some rows419_7 :=
  joinBatch 419 3 4 good419_3 good422_4

def rows412_14 := rows412_7 ++ rows419_7
theorem good412_14 : batch 412 14 = some rows412_14 :=
  joinBatch 412 7 7 good412_7 good419_7

def rows399_27 := rows399_13 ++ rows412_14
theorem good399_27 : batch 399 27 = some rows399_27 :=
  joinBatch 399 13 14 good399_13 good412_14

def rows372_54 := rows372_27 ++ rows399_27
theorem good372_54 : batch 372 54 = some rows372_54 :=
  joinBatch 372 27 27 good372_27 good399_27

def rows319_107 := rows319_53 ++ rows372_54
theorem good319_107 : batch 319 107 = some rows319_107 :=
  joinBatch 319 53 54 good319_53 good372_54

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows426 : List ℕ := eval% ((batch 426 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good426_3 : batch 426 3 = some rows426 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows429 : List ℕ := eval% ((batch 429 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good429_3 : batch 429 3 = some rows429 := by decide +kernel

def rows426_6 := rows426 ++ rows429
theorem good426_6 : batch 426 6 = some rows426_6 :=
  joinBatch 426 3 3 good426_3 good429_3

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows432 : List ℕ := eval% ((batch 432 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good432_3 : batch 432 3 = some rows432 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows435 : List ℕ := eval% ((batch 435 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good435_2 : batch 435 2 = some rows435 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows437 : List ℕ := eval% ((batch 437 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good437_2 : batch 437 2 = some rows437 := by decide +kernel

def rows435_4 := rows435 ++ rows437
theorem good435_4 : batch 435 4 = some rows435_4 :=
  joinBatch 435 2 2 good435_2 good437_2

def rows432_7 := rows432 ++ rows435_4
theorem good432_7 : batch 432 7 = some rows432_7 :=
  joinBatch 432 3 4 good432_3 good435_4

def rows426_13 := rows426_6 ++ rows432_7
theorem good426_13 : batch 426 13 = some rows426_13 :=
  joinBatch 426 6 7 good426_6 good432_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows439 : List ℕ := eval% ((batch 439 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good439_3 : batch 439 3 = some rows439 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows442 : List ℕ := eval% ((batch 442 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good442_2 : batch 442 2 = some rows442 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows444 : List ℕ := eval% ((batch 444 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good444_2 : batch 444 2 = some rows444 := by decide +kernel

def rows442_4 := rows442 ++ rows444
theorem good442_4 : batch 442 4 = some rows442_4 :=
  joinBatch 442 2 2 good442_2 good444_2

def rows439_7 := rows439 ++ rows442_4
theorem good439_7 : batch 439 7 = some rows439_7 :=
  joinBatch 439 3 4 good439_3 good442_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows446 : List ℕ := eval% ((batch 446 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good446_3 : batch 446 3 = some rows446 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows449 : List ℕ := eval% ((batch 449 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good449_2 : batch 449 2 = some rows449 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows451 : List ℕ := eval% ((batch 451 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good451_2 : batch 451 2 = some rows451 := by decide +kernel

def rows449_4 := rows449 ++ rows451
theorem good449_4 : batch 449 4 = some rows449_4 :=
  joinBatch 449 2 2 good449_2 good451_2

def rows446_7 := rows446 ++ rows449_4
theorem good446_7 : batch 446 7 = some rows446_7 :=
  joinBatch 446 3 4 good446_3 good449_4

def rows439_14 := rows439_7 ++ rows446_7
theorem good439_14 : batch 439 14 = some rows439_14 :=
  joinBatch 439 7 7 good439_7 good446_7

def rows426_27 := rows426_13 ++ rows439_14
theorem good426_27 : batch 426 27 = some rows426_27 :=
  joinBatch 426 13 14 good426_13 good439_14

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows453 : List ℕ := eval% ((batch 453 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good453_3 : batch 453 3 = some rows453 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows456 : List ℕ := eval% ((batch 456 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good456_3 : batch 456 3 = some rows456 := by decide +kernel

def rows453_6 := rows453 ++ rows456
theorem good453_6 : batch 453 6 = some rows453_6 :=
  joinBatch 453 3 3 good453_3 good456_3

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows459 : List ℕ := eval% ((batch 459 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good459_3 : batch 459 3 = some rows459 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows462 : List ℕ := eval% ((batch 462 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good462_2 : batch 462 2 = some rows462 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows464 : List ℕ := eval% ((batch 464 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good464_2 : batch 464 2 = some rows464 := by decide +kernel

def rows462_4 := rows462 ++ rows464
theorem good462_4 : batch 462 4 = some rows462_4 :=
  joinBatch 462 2 2 good462_2 good464_2

def rows459_7 := rows459 ++ rows462_4
theorem good459_7 : batch 459 7 = some rows459_7 :=
  joinBatch 459 3 4 good459_3 good462_4

def rows453_13 := rows453_6 ++ rows459_7
theorem good453_13 : batch 453 13 = some rows453_13 :=
  joinBatch 453 6 7 good453_6 good459_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows466 : List ℕ := eval% ((batch 466 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good466_3 : batch 466 3 = some rows466 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows469 : List ℕ := eval% ((batch 469 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good469_2 : batch 469 2 = some rows469 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows471 : List ℕ := eval% ((batch 471 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good471_2 : batch 471 2 = some rows471 := by decide +kernel

def rows469_4 := rows469 ++ rows471
theorem good469_4 : batch 469 4 = some rows469_4 :=
  joinBatch 469 2 2 good469_2 good471_2

def rows466_7 := rows466 ++ rows469_4
theorem good466_7 : batch 466 7 = some rows466_7 :=
  joinBatch 466 3 4 good466_3 good469_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows473 : List ℕ := eval% ((batch 473 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good473_3 : batch 473 3 = some rows473 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows476 : List ℕ := eval% ((batch 476 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good476_2 : batch 476 2 = some rows476 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows478 : List ℕ := eval% ((batch 478 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good478_2 : batch 478 2 = some rows478 := by decide +kernel

def rows476_4 := rows476 ++ rows478
theorem good476_4 : batch 476 4 = some rows476_4 :=
  joinBatch 476 2 2 good476_2 good478_2

def rows473_7 := rows473 ++ rows476_4
theorem good473_7 : batch 473 7 = some rows473_7 :=
  joinBatch 473 3 4 good473_3 good476_4

def rows466_14 := rows466_7 ++ rows473_7
theorem good466_14 : batch 466 14 = some rows466_14 :=
  joinBatch 466 7 7 good466_7 good473_7

def rows453_27 := rows453_13 ++ rows466_14
theorem good453_27 : batch 453 27 = some rows453_27 :=
  joinBatch 453 13 14 good453_13 good466_14

def rows426_54 := rows426_27 ++ rows453_27
theorem good426_54 : batch 426 54 = some rows426_54 :=
  joinBatch 426 27 27 good426_27 good453_27

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows480 : List ℕ := eval% ((batch 480 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good480_3 : batch 480 3 = some rows480 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows483 : List ℕ := eval% ((batch 483 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good483_3 : batch 483 3 = some rows483 := by decide +kernel

def rows480_6 := rows480 ++ rows483
theorem good480_6 : batch 480 6 = some rows480_6 :=
  joinBatch 480 3 3 good480_3 good483_3

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows486 : List ℕ := eval% ((batch 486 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good486_3 : batch 486 3 = some rows486 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows489 : List ℕ := eval% ((batch 489 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good489_2 : batch 489 2 = some rows489 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows491 : List ℕ := eval% ((batch 491 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good491_2 : batch 491 2 = some rows491 := by decide +kernel

def rows489_4 := rows489 ++ rows491
theorem good489_4 : batch 489 4 = some rows489_4 :=
  joinBatch 489 2 2 good489_2 good491_2

def rows486_7 := rows486 ++ rows489_4
theorem good486_7 : batch 486 7 = some rows486_7 :=
  joinBatch 486 3 4 good486_3 good489_4

def rows480_13 := rows480_6 ++ rows486_7
theorem good480_13 : batch 480 13 = some rows480_13 :=
  joinBatch 480 6 7 good480_6 good486_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows493 : List ℕ := eval% ((batch 493 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good493_3 : batch 493 3 = some rows493 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows496 : List ℕ := eval% ((batch 496 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good496_2 : batch 496 2 = some rows496 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows498 : List ℕ := eval% ((batch 498 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good498_2 : batch 498 2 = some rows498 := by decide +kernel

def rows496_4 := rows496 ++ rows498
theorem good496_4 : batch 496 4 = some rows496_4 :=
  joinBatch 496 2 2 good496_2 good498_2

def rows493_7 := rows493 ++ rows496_4
theorem good493_7 : batch 493 7 = some rows493_7 :=
  joinBatch 493 3 4 good493_3 good496_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows500 : List ℕ := eval% ((batch 500 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good500_3 : batch 500 3 = some rows500 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows503 : List ℕ := eval% ((batch 503 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good503_2 : batch 503 2 = some rows503 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows505 : List ℕ := eval% ((batch 505 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good505_2 : batch 505 2 = some rows505 := by decide +kernel

def rows503_4 := rows503 ++ rows505
theorem good503_4 : batch 503 4 = some rows503_4 :=
  joinBatch 503 2 2 good503_2 good505_2

def rows500_7 := rows500 ++ rows503_4
theorem good500_7 : batch 500 7 = some rows500_7 :=
  joinBatch 500 3 4 good500_3 good503_4

def rows493_14 := rows493_7 ++ rows500_7
theorem good493_14 : batch 493 14 = some rows493_14 :=
  joinBatch 493 7 7 good493_7 good500_7

def rows480_27 := rows480_13 ++ rows493_14
theorem good480_27 : batch 480 27 = some rows480_27 :=
  joinBatch 480 13 14 good480_13 good493_14

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows507 : List ℕ := eval% ((batch 507 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good507_3 : batch 507 3 = some rows507 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows510 : List ℕ := eval% ((batch 510 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good510_3 : batch 510 3 = some rows510 := by decide +kernel

def rows507_6 := rows507 ++ rows510
theorem good507_6 : batch 507 6 = some rows507_6 :=
  joinBatch 507 3 3 good507_3 good510_3

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows513 : List ℕ := eval% ((batch 513 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good513_3 : batch 513 3 = some rows513 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows516 : List ℕ := eval% ((batch 516 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good516_2 : batch 516 2 = some rows516 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows518 : List ℕ := eval% ((batch 518 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good518_2 : batch 518 2 = some rows518 := by decide +kernel

def rows516_4 := rows516 ++ rows518
theorem good516_4 : batch 516 4 = some rows516_4 :=
  joinBatch 516 2 2 good516_2 good518_2

def rows513_7 := rows513 ++ rows516_4
theorem good513_7 : batch 513 7 = some rows513_7 :=
  joinBatch 513 3 4 good513_3 good516_4

def rows507_13 := rows507_6 ++ rows513_7
theorem good507_13 : batch 507 13 = some rows507_13 :=
  joinBatch 507 6 7 good507_6 good513_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows520 : List ℕ := eval% ((batch 520 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good520_3 : batch 520 3 = some rows520 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows523 : List ℕ := eval% ((batch 523 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good523_2 : batch 523 2 = some rows523 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows525 : List ℕ := eval% ((batch 525 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good525_2 : batch 525 2 = some rows525 := by decide +kernel

def rows523_4 := rows523 ++ rows525
theorem good523_4 : batch 523 4 = some rows523_4 :=
  joinBatch 523 2 2 good523_2 good525_2

def rows520_7 := rows520 ++ rows523_4
theorem good520_7 : batch 520 7 = some rows520_7 :=
  joinBatch 520 3 4 good520_3 good523_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows527 : List ℕ := eval% ((batch 527 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good527_3 : batch 527 3 = some rows527 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows530 : List ℕ := eval% ((batch 530 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good530_2 : batch 530 2 = some rows530 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows532 : List ℕ := eval% ((batch 532 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good532_2 : batch 532 2 = some rows532 := by decide +kernel

def rows530_4 := rows530 ++ rows532
theorem good530_4 : batch 530 4 = some rows530_4 :=
  joinBatch 530 2 2 good530_2 good532_2

def rows527_7 := rows527 ++ rows530_4
theorem good527_7 : batch 527 7 = some rows527_7 :=
  joinBatch 527 3 4 good527_3 good530_4

def rows520_14 := rows520_7 ++ rows527_7
theorem good520_14 : batch 520 14 = some rows520_14 :=
  joinBatch 520 7 7 good520_7 good527_7

def rows507_27 := rows507_13 ++ rows520_14
theorem good507_27 : batch 507 27 = some rows507_27 :=
  joinBatch 507 13 14 good507_13 good520_14

def rows480_54 := rows480_27 ++ rows507_27
theorem good480_54 : batch 480 54 = some rows480_54 :=
  joinBatch 480 27 27 good480_27 good507_27

def rows426_108 := rows426_54 ++ rows480_54
theorem good426_108 : batch 426 108 = some rows426_108 :=
  joinBatch 426 54 54 good426_54 good480_54

def rows319_215 := rows319_107 ++ rows426_108
theorem good319_215 : batch 319 215 = some rows319_215 :=
  joinBatch 319 107 108 good319_107 good426_108

def rows105_429 := rows105_214 ++ rows319_215
theorem good105_429 : batch 105 429 = some rows105_429 :=
  joinBatch 105 214 215 good105_214 good319_215

def vals0 := rows105_429
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals6 : List ℕ := eval% ((block test 6 vals0).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff0_6 : block test 6 vals0 = some vals6 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals13 : List ℕ := eval% ((block test 7 vals6).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff6_7 : block test 7 vals6 = some vals13 := by decide +kernel

theorem diff0_13 : block test 13 vals0 = some vals13 :=
  joinBlock 6 7 vals0 vals6 vals13 diff0_6 diff6_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals19 : List ℕ := eval% ((block test 6 vals13).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff13_6 : block test 6 vals13 = some vals19 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals26 : List ℕ := eval% ((block test 7 vals19).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff19_7 : block test 7 vals19 = some vals26 := by decide +kernel

theorem diff13_13 : block test 13 vals13 = some vals26 :=
  joinBlock 6 7 vals13 vals19 vals26 diff13_6 diff19_7

theorem diff0_26 : block test 26 vals0 = some vals26 :=
  joinBlock 13 13 vals0 vals13 vals26 diff0_13 diff13_13

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals32 : List ℕ := eval% ((block test 6 vals26).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff26_6 : block test 6 vals26 = some vals32 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals39 : List ℕ := eval% ((block test 7 vals32).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff32_7 : block test 7 vals32 = some vals39 := by decide +kernel

theorem diff26_13 : block test 13 vals26 = some vals39 :=
  joinBlock 6 7 vals26 vals32 vals39 diff26_6 diff32_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals46 : List ℕ := eval% ((block test 7 vals39).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff39_7 : block test 7 vals39 = some vals46 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals53 : List ℕ := eval% ((block test 7 vals46).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff46_7 : block test 7 vals46 = some vals53 := by decide +kernel

theorem diff39_14 : block test 14 vals39 = some vals53 :=
  joinBlock 7 7 vals39 vals46 vals53 diff39_7 diff46_7

theorem diff26_27 : block test 27 vals26 = some vals53 :=
  joinBlock 13 14 vals26 vals39 vals53 diff26_13 diff39_14

theorem diff0_53 : block test 53 vals0 = some vals53 :=
  joinBlock 26 27 vals0 vals26 vals53 diff0_26 diff26_27

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals59 : List ℕ := eval% ((block test 6 vals53).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff53_6 : block test 6 vals53 = some vals59 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals66 : List ℕ := eval% ((block test 7 vals59).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff59_7 : block test 7 vals59 = some vals66 := by decide +kernel

theorem diff53_13 : block test 13 vals53 = some vals66 :=
  joinBlock 6 7 vals53 vals59 vals66 diff53_6 diff59_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals73 : List ℕ := eval% ((block test 7 vals66).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff66_7 : block test 7 vals66 = some vals73 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals80 : List ℕ := eval% ((block test 7 vals73).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff73_7 : block test 7 vals73 = some vals80 := by decide +kernel

theorem diff66_14 : block test 14 vals66 = some vals80 :=
  joinBlock 7 7 vals66 vals73 vals80 diff66_7 diff73_7

theorem diff53_27 : block test 27 vals53 = some vals80 :=
  joinBlock 13 14 vals53 vals66 vals80 diff53_13 diff66_14

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals86 : List ℕ := eval% ((block test 6 vals80).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff80_6 : block test 6 vals80 = some vals86 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals93 : List ℕ := eval% ((block test 7 vals86).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff86_7 : block test 7 vals86 = some vals93 := by decide +kernel

theorem diff80_13 : block test 13 vals80 = some vals93 :=
  joinBlock 6 7 vals80 vals86 vals93 diff80_6 diff86_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals100 : List ℕ := eval% ((block test 7 vals93).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff93_7 : block test 7 vals93 = some vals100 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals107 : List ℕ := eval% ((block test 7 vals100).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff100_7 : block test 7 vals100 = some vals107 := by decide +kernel

theorem diff93_14 : block test 14 vals93 = some vals107 :=
  joinBlock 7 7 vals93 vals100 vals107 diff93_7 diff100_7

theorem diff80_27 : block test 27 vals80 = some vals107 :=
  joinBlock 13 14 vals80 vals93 vals107 diff80_13 diff93_14

theorem diff53_54 : block test 54 vals53 = some vals107 :=
  joinBlock 27 27 vals53 vals80 vals107 diff53_27 diff80_27

theorem diff0_107 : block test 107 vals0 = some vals107 :=
  joinBlock 53 54 vals0 vals53 vals107 diff0_53 diff53_54

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals113 : List ℕ := eval% ((block test 6 vals107).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff107_6 : block test 6 vals107 = some vals113 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals120 : List ℕ := eval% ((block test 7 vals113).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff113_7 : block test 7 vals113 = some vals120 := by decide +kernel

theorem diff107_13 : block test 13 vals107 = some vals120 :=
  joinBlock 6 7 vals107 vals113 vals120 diff107_6 diff113_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals126 : List ℕ := eval% ((block test 6 vals120).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff120_6 : block test 6 vals120 = some vals126 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals133 : List ℕ := eval% ((block test 7 vals126).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff126_7 : block test 7 vals126 = some vals133 := by decide +kernel

theorem diff120_13 : block test 13 vals120 = some vals133 :=
  joinBlock 6 7 vals120 vals126 vals133 diff120_6 diff126_7

theorem diff107_26 : block test 26 vals107 = some vals133 :=
  joinBlock 13 13 vals107 vals120 vals133 diff107_13 diff120_13

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals139 : List ℕ := eval% ((block test 6 vals133).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff133_6 : block test 6 vals133 = some vals139 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals146 : List ℕ := eval% ((block test 7 vals139).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff139_7 : block test 7 vals139 = some vals146 := by decide +kernel

theorem diff133_13 : block test 13 vals133 = some vals146 :=
  joinBlock 6 7 vals133 vals139 vals146 diff133_6 diff139_7

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals153 : List ℕ := eval% ((block test 7 vals146).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff146_7 : block test 7 vals146 = some vals153 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals160 : List ℕ := eval% ((block test 7 vals153).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff153_7 : block test 7 vals153 = some vals160 := by decide +kernel

theorem diff146_14 : block test 14 vals146 = some vals160 :=
  joinBlock 7 7 vals146 vals153 vals160 diff146_7 diff153_7

theorem diff133_27 : block test 27 vals133 = some vals160 :=
  joinBlock 13 14 vals133 vals146 vals160 diff133_13 diff146_14

theorem diff107_53 : block test 53 vals107 = some vals160 :=
  joinBlock 26 27 vals107 vals133 vals160 diff107_26 diff133_27

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals173 : List ℕ := eval% ((block test 13 vals160).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff160_13 : block test 13 vals160 = some vals173 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals187 : List ℕ := eval% ((block test 14 vals173).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff173_14 : block test 14 vals173 = some vals187 := by decide +kernel

theorem diff160_27 : block test 27 vals160 = some vals187 :=
  joinBlock 13 14 vals160 vals173 vals187 diff160_13 diff173_14

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals200 : List ℕ := eval% ((block test 13 vals187).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff187_13 : block test 13 vals187 = some vals200 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals214 : List ℕ := eval% ((block test 14 vals200).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff200_14 : block test 14 vals200 = some vals214 := by decide +kernel

theorem diff187_27 : block test 27 vals187 = some vals214 :=
  joinBlock 13 14 vals187 vals200 vals214 diff187_13 diff200_14

theorem diff160_54 : block test 54 vals160 = some vals214 :=
  joinBlock 27 27 vals160 vals187 vals214 diff160_27 diff187_27

theorem diff107_107 : block test 107 vals107 = some vals214 :=
  joinBlock 53 54 vals107 vals160 vals214 diff107_53 diff160_54

theorem diff0_214 : block test 214 vals0 = some vals214 :=
  joinBlock 107 107 vals0 vals107 vals214 diff0_107 diff107_107

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals227 : List ℕ := eval% ((block test 13 vals214).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff214_13 : block test 13 vals214 = some vals227 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals240 : List ℕ := eval% ((block test 13 vals227).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff227_13 : block test 13 vals227 = some vals240 := by decide +kernel

theorem diff214_26 : block test 26 vals214 = some vals240 :=
  joinBlock 13 13 vals214 vals227 vals240 diff214_13 diff227_13

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals253 : List ℕ := eval% ((block test 13 vals240).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff240_13 : block test 13 vals240 = some vals253 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals267 : List ℕ := eval% ((block test 14 vals253).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff253_14 : block test 14 vals253 = some vals267 := by decide +kernel

theorem diff240_27 : block test 27 vals240 = some vals267 :=
  joinBlock 13 14 vals240 vals253 vals267 diff240_13 diff253_14

theorem diff214_53 : block test 53 vals214 = some vals267 :=
  joinBlock 26 27 vals214 vals240 vals267 diff214_26 diff240_27

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals280 : List ℕ := eval% ((block test 13 vals267).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff267_13 : block test 13 vals267 = some vals280 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals294 : List ℕ := eval% ((block test 14 vals280).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff280_14 : block test 14 vals280 = some vals294 := by decide +kernel

theorem diff267_27 : block test 27 vals267 = some vals294 :=
  joinBlock 13 14 vals267 vals280 vals294 diff267_13 diff280_14

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals321 : List ℕ := eval% ((block test 27 vals294).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff294_27 : block test 27 vals294 = some vals321 := by decide +kernel

theorem diff267_54 : block test 54 vals267 = some vals321 :=
  joinBlock 27 27 vals267 vals294 vals321 diff267_27 diff294_27

theorem diff214_107 : block test 107 vals214 = some vals321 :=
  joinBlock 53 54 vals214 vals267 vals321 diff214_53 diff267_54

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals347 : List ℕ := eval% ((block test 26 vals321).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff321_26 : block test 26 vals321 = some vals347 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals374 : List ℕ := eval% ((block test 27 vals347).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff347_27 : block test 27 vals347 = some vals374 := by decide +kernel

theorem diff321_53 : block test 53 vals321 = some vals374 :=
  joinBlock 26 27 vals321 vals347 vals374 diff321_26 diff347_27

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals401 : List ℕ := eval% ((block test 27 vals374).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff374_27 : block test 27 vals374 = some vals401 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals428 : List ℕ := eval% ((block test 27 vals401).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff401_27 : block test 27 vals401 = some vals428 := by decide +kernel

theorem diff374_54 : block test 54 vals374 = some vals428 :=
  joinBlock 27 27 vals374 vals401 vals428 diff374_27 diff401_27

theorem diff321_107 : block test 107 vals321 = some vals428 :=
  joinBlock 53 54 vals321 vals374 vals428 diff321_53 diff374_54

theorem diff214_214 : block test 214 vals214 = some vals428 :=
  joinBlock 107 107 vals214 vals321 vals428 diff214_107 diff321_107

theorem diff0_428 : block test 428 vals0 = some vals428 :=
  joinBlock 214 214 vals0 vals214 vals428 diff0_214 diff214_214

end Tables

theorem OMA.solution : OMA.R_mo_491762_R2_H4_R1.H1 :=
  ClearedRows.all_rows Tables.good105_429 Tables.diff0_428 ReverseBand.low0_105
