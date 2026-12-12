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
I use the factorial ratio (n+2)!²/(2n-130)! on the three consecutive
rows for n ≥ 130. The reflected coefficients become integer polynomials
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
-- the first 131 reversed entries, padded at the right for small n.
def encode (n : ℕ) :=
  radix 8704 (((rows n (2*n)).reverse ++ List.replicate 131 0).take 131)

def compareRows (x y z : ℕ) :=
  (checkedSub (131*8704) (guardMask 8704 131) (x*z) (y*y)).isSome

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
    ((rows n (2*n)).reverse ++ List.replicate 131 0).take 131 =
    (List.range 131).map (revRow n) := by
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
    (digitsPoly 130 (revRow n)).eval (2^8704) = encode n := by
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
    (he : e < 131) (he' : e ≤ 2*n+2*t) :
    (lane (2^8704) e (encode n * encode t) : ℤ) =
      (a n * a t).coeff (2*n+2*t-e) := by
  have high : 131*(limit*limit) < 2^8704 := by decide +kernel
  have h := digit_product (2^8704) e limit limit
    (digitsPoly 130 (revRow n)) (digitsPoly 130 (revRow t))
    (by intro k hk; rw [digitsPoly_coeff _ _ _ (by omega)]; exact bound _ _ hn)
    (by intro k hk; rw [digitsPoly_coeff _ _ _ (by omega)]; exact bound _ _ ht)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (show e+1 ≤ 131 by omega)) high)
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

lemma single (n e : ℕ) (hn : n < 390) (he : e < 131)
    (ht : e ≤ 4*(n+1)) (h : compareRows (encode n) (encode (n+1)) (encode (n+2)) = true) :
    0 ≤ (a n * a (n+2) - a (n+1)^2).coeff (4*(n+1)-e) := by
  unfold compareRows at h
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp h
  have hg := checkedSub_sound 8704 131 _ _ z e (by decide) he hz
  rw [packed_product n (n+2) e (by omega) (by omega) he (by omega),
    packed_product (n+1) (n+1) e (by omega) (by omega) he (by omega),
    show 2*n+2*(n+2) = 4*(n+1) by omega,
    show 2*(n+1)+2*(n+1) = 4*(n+1) by omega] at hg
  rw [sq, coeff_sub, ← hg]
  exact Int.natCast_nonneg _

def Covered (s len : ℕ) : Prop :=
  ∀ n e : ℕ, s ≤ n → n < s+len → n < 390 → e < 131 → e ≤ 4*(n+1) →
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

def guard : ℕ := eval% (guardMask 8704 131)
theorem guard_ok : guard = guardMask 8704 131 := by decide +kernel
def rawTest := checkedSub (131*8704) guard

-- Add one low-order column for the difference computation only.
-- The scaled factorials otherwise make many huge naturals agree in their
-- low bits. Distinct low bits speed up the kernel's comparisons. Neither
-- the values nor the formula for this auxiliary column are trusted:
-- read_mark projects it away, and checkedSub verifies every subtraction.
def column : List ℕ := eval% ((List.range 660).map fun i =>
  (i+600).factorial / i.factorial / (600 : ℕ).factorial)

def mark (n v : ℕ) := column.getD n 0 % (2^8704) + (v <<< 8704)

lemma restore_column (w u v i : ℕ) :
    lane (2^w) (i+1) (u % (2^w) + (v <<< w)) = lane (2^w) i v := by
  rw [lane_next, Nat.shiftLeft_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), zero_add]

lemma read_mark (n v i : ℕ) :
    lane (2^8704) (i+1) (mark n v) = lane (2^8704) i v :=
  restore_column 8704 (column.getD n 0) v i

def diffGuard : ℕ := eval% (guardMask 8704 26)
theorem diffGuard_ok : diffGuard = guardMask 8704 26 := by decide +kernel
def test := checkedSub (26*8704) diffGuard
def scale (n v : ℕ) := v * (n+2).factorial^2 / (2*n-130).factorial

def gap (n a b c : ℕ) :=
  rawTest (scale n a * scale n c) (scale n b * scale n b)

def sample : ℕ → ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, _, _ => some []
  | k+1, n, x, y => do
    let z := encode (n+2)
    let v ← gap n x y z
    let t ← sample k (n+1) y z
    pure (mark n (v >>> (106*8704))::t)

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
    (2*t-e).descFactorial (130+2*s-e) *
    (n+2).descFactorial (2-s) ^ 2

def row (n s e : ℕ) := ∑ i ∈ range (e+1), summand n s e i
def den (n : ℕ) := (2*n-130).factorial
def num (n : ℕ) := (n+2).factorial^2

set_option maxHeartbeats 1000000 in
theorem clear (n s e : ℕ) (hn : 130 ≤ n) (hs : s ≤ 2) (he : e ≤ 130) :
    den n * row n s e = revRow (n+s) e * num n := by
  rw [reflected _ _ (by omega), row, Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ e := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have remove := Nat.factorial_mul_descFactorial (show 130+2*s-e ≤ 2*(n+s)-e by omega)
  rw [show 2*(n+s)-e-(130+2*s-e) = 2*n-130 by omega] at remove
  have extend := Nat.factorial_mul_descFactorial (show 2-s ≤ n+2 by omega)
  rw [show n+2-(2-s) = n+s by omega] at extend
  unfold summand den num
  dsimp only
  rw [← extend, mul_pow]
  have h := cross (n+s) e i hi' (by omega)
  rw [← remove] at h
  conv_rhs => rw [← mul_assoc, mul_assoc (_ * _) _ ((n+s).factorial ^ 2), h]
  ring

theorem scale_poly (b n s : ℕ) (hn : 130 ≤ n) (hs : s ≤ 2) :
    scale n ((digitsPoly 130 (revRow (n+s))).eval b) = (digitsPoly 130 (row n s)).eval b := by
  rw [scale, digitsPoly_eval, digitsPoly_eval]
  apply Nat.div_eq_of_eq_mul_right (Nat.factorial_pos _)
  change (∑ j ∈ range (130+1), revRow (n+s) j * b^j) * num n =
    den n * ∑ j ∈ range (130+1), row n s j * b^j
  rw [Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← mul_assoc, clear _ _ _ hn hs (Nat.lt_succ_iff.mp (mem_range.mp hi)), mul_right_comm]

theorem scale_encode (n s : ℕ) (hn : 130 ≤ n) (hs : s ≤ 2) :
    scale n (encode (n+s)) = (digitsPoly 130 (row n s)).eval (2^8704) := by
  rw [← encode_spec, scale_poly _ _ _ hn hs]

end ClearedRows

namespace ClearedRows

open ReverseBand Tables PackedBench MomentCost AnalyticPacking
open Finset Polynomial OMA.S_mo_491762

def convRow (n s t e : ℕ) : ℕ := ∑ i ∈ range (e+1), row n s i * row n t (e-i)
def net (e n : ℕ) : ℤ := (convRow n 0 2 e : ℤ) - convRow n 1 1 e

theorem identity (n s t e : ℕ) (hn : 130 ≤ n) (hs : s ≤ 2) (ht : t ≤ 2)
    (hst : s+t=2) (he : e ≤ 130) :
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

theorem sign (n e : ℕ) (hn : 130 ≤ n) (he : e ≤ 130) (h : 0 ≤ net e n) :
    0 ≤ (a n * a (n+2) - a (n+1)^2).coeff (4*(n+1)-e) := by
  have hh := mul_nonneg (sq_nonneg (den n : ℤ)) h
  rw [net, mul_sub, identity n 0 2 e hn (by decide) (by decide) (by decide) he,
    identity n 1 1 e hn (by decide) (by decide) (by decide) he, ← sub_mul] at hh
  rw [sq, coeff_sub]
  have hp : 0 < (num n : ℤ) := by exact_mod_cast pow_pos (Nat.factorial_pos (n+2)) 2
  exact nonneg_of_mul_nonneg_left hh (pow_pos hp _)

def boundRow := 131 * 2048^394

set_option maxHeartbeats 1000000 in
theorem row_le (n s e : ℕ) (hn : n ≤ 658) (hs : s ≤ 2) (he : e ≤ 130) :
    row n s e ≤ boundRow := by
  have hc (j : ℕ) : (n+s).choose j ≤ 2048^j :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have hd (t j : ℕ) (h : t ≤ 2048) : t.descFactorial j ≤ 2048^j :=
    (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left h _)
  calc
    _ ≤ ∑ _i ∈ range (e+1), 2048^394 := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_left (hc i) 2) (Nat.pow_le_pow_left (hc (e-i)) 2))
        (hd (n+s) i (by omega))) (hd (n+s) (e-i) (by omega)))
        (hd (2*(n+s)-e) (130+2*s-e) (by omega))) (Nat.pow_le_pow_left (hd (n+2) (2-s) (by omega)) 2))
      simp only [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ = (e+1)*2048^394 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

set_option maxRecDepth 30000 in
theorem packed (n s t e : ℕ) (hn : 130 ≤ n) (hb : n ≤ 658) (hs : s ≤ 2) (ht : t ≤ 2)
    (he : e ≤ 130) :
    lane (2^8704) e (scale n (encode (n+s)) * scale n (encode (n+t))) = convRow n s t e := by
  have big : 131 * (boundRow * boundRow) < 2^8704 := by decide +kernel
  have h := digit_product (2^8704) e boundRow boundRow
    (digitsPoly 130 (row n s)) (digitsPoly 130 (row n t))
    (by intro j hj; rw [digitsPoly_coeff _ _ _ (by omega)]; exact row_le _ _ _ hb hs (by omega))
    (by intro j hj; rw [digitsPoly_coeff _ _ _ (by omega)]; exact row_le _ _ _ hb ht (by omega))
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (show e+1 ≤ 131 by omega)) big)
  rw [scale_encode n s hn hs, scale_encode n t hn ht, lane, h, convRow]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [digitsPoly_coeff _ _ _ (by omega), digitsPoly_coeff _ _ _ (by omega)]

theorem gap_sound (n e z : ℕ) (hn : 130 ≤ n) (hb : n ≤ 658) (he : e ≤ 130)
    (h : gap n (encode n) (encode (n+1)) (encode (n+2)) = some z) :
    (lane (2^8704) e z : ℤ) = net e n := by
  unfold gap rawTest at h
  rw [guard_ok] at h
  have hd := checkedSub_sound 8704 131 _ _ z e (by decide) (by omega) h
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
lemma low_term (s e i : ℕ) (hs : s ≤ 2) (he : e ≤ 130) (hi : i ≤ e) :
    Low (134+2*e) (fun x : ℕ => (summand (x+130) s e i : ℤ)) := by
  have h₁ := (low_choose_sq (130+s) i).times (low_choose_sq (130+s) (e-i))
  have h₂ := (h₁.times (low_fall 1 (130+s) i (by omega))).times
    (low_fall 1 (130+s) (e-i) (by omega))
  have h₃ := h₂.times (low_fall 2 (2*(130+s)-e) (130+2*s-e) (by omega))
  have h₄ := h₃.times (low_fall 1 132 (2-s) (by omega)).square
  refine (h₄.raise (b := 134+2*e) (by omega)).congr ?_
  intro x
  simp only [summand, Nat.cast_mul, Nat.cast_pow, one_mul, Nat.add_assoc,
    show 2*(x+(130+s))-e = 2*x+(2*(130+s)-e) by omega]

lemma low_row (s e : ℕ) (hs : s ≤ 2) (he : e ≤ 130) :
    Low (134+2*e) (fun x : ℕ => (row (x+130) s e : ℤ)) := by
  simp only [row, Nat.cast_sum]
  exact low_sum _ e (fun i x => (summand (x+130) s e i : ℤ)) (low_term s e · hs he)

lemma low_conv (s t e : ℕ) (hs : s ≤ 2) (ht : t ≤ 2) (he : e ≤ 130) :
    Low 528 (fun x : ℕ => (convRow (x+130) s t e : ℤ)) := by
  simp only [convRow, Nat.cast_sum, Nat.cast_mul]
  apply low_sum _ e (fun i x => (row (x+130) s i : ℤ) * row (x+130) t (e-i))
  intro i hi
  exact ((low_row s i hs (by omega)).times (low_row t (e-i) ht (by omega))).raise (by omega)

theorem low_net (e : ℕ) (he : e ≤ 130) : Low 528 (fun x => net e (x+130)) := by
  have u := low_conv 0 2 e (by decide) (by decide) he
  have v := low_conv 1 1 e (by decide) (by decide) he
  unfold Low at u v ⊢
  change (fwdDiff 1)^[528+1] ((fun x => (convRow (x+130) 0 2 e : ℤ)) -
    (fun x => (convRow (x+130) 1 1 e : ℤ))) = 0
  rw [difference_sub, u, v, sub_zero]

end ClearedRows

namespace ClearedRows
open Finset ReverseBand Tables PackedBench YWBNewton
open scoped fwdDiff

-- Only these 25 upper coefficients are needed in the difference table.
lemma shift_digit (v e : ℕ) (he : 106 ≤ e) :
    lane (2^8704) (e-106) (v >>> (106*8704)) = lane (2^8704) e v := by
  rw [Nat.shiftRight_eq_div_pow, show 2^(106*8704) = (2^8704)^106 by
    rw [Nat.mul_comm, pow_mul]]
  unfold lane
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le he]

theorem sample_sound (e n k : ℕ) {xs : List ℕ}
    (hl : 106 ≤ e) (he : e ≤ 130) (hn : 130 ≤ n) (hb : n+k ≤ 659) (h : batch n k = some xs) :
    xs.length = k ∧ Models (lane (2^8704) ((e-106)+1)) (fun i => net e (i+n)) xs := by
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
          rw [zero_add, read_mark, shift_digit _ _ hl]
          exact gap_sound _ _ _ hn (by omega) he hg
        | succ j =>
          rw [show j+1+n = j+(n+1) by omega]
          exact next j z (by simpa using hz)

theorem large {xs ys : List ℕ} (hx : batch 130 529 = some xs)
    (hy : block test 528 xs = some ys) (n e : ℕ) (hn : 130 ≤ n) (hl : 106 ≤ e) (he : e ≤ 130) :
    0 ≤ net e n := by
  have sound : Sound (lane (2^8704) ((e-106)+1)) test := by
    intro a b c h
    apply checkedSub_sound 8704 26 _ _ _ _ (by decide) (by omega)
    simpa only [test, diffGuard_ok] using h
  obtain ⟨len, data⟩ := sample_sound e 130 529 hl he le_rfl (by decide) hx
  have eval := newton_evaluation (fun x => net e (x+130)) 528 (n-130) (low_net e he)
  rw [Nat.sub_add_cancel hn] at eval
  rw [eval]
  apply sum_nonneg
  intro i hi
  have hi' := mem_range.mp hi
  exact mul_nonneg (Int.natCast_nonneg _)
    (nonneg_differences sound 528 xs ys _ data hy (by omega) (by omega))

theorem all_rows {xs ys : List ℕ} (hx : batch 130 529 = some xs)
    (hy : block test 528 xs = some ys) (hz : Covered 0 130) :
    OMA.R_mo_491762_R2_H4_R1.H2 := by
  intro T e ht hl he hlt _
  cases T with
  | zero => omega
  | succ n =>
    by_cases h : n < 130
    · exact hz n e (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact sign n e (by omega) he (large hx hy n e (by omega) hl he)

end ClearedRows

namespace ReverseBand

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low0_8 : Covered 0 8 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low8_8 : Covered 8 8 := by
  apply run_sound
  decide +kernel

theorem low0_16 : Covered 0 16 := glue 0 8 8 low0_8 low8_8

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low16_8 : Covered 16 8 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low24_8 : Covered 24 8 := by
  apply run_sound
  decide +kernel

theorem low16_16 : Covered 16 16 := glue 16 8 8 low16_8 low24_8

theorem low0_32 : Covered 0 32 := glue 0 16 16 low0_16 low16_16

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low32_8 : Covered 32 8 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low40_8 : Covered 40 8 := by
  apply run_sound
  decide +kernel

theorem low32_16 : Covered 32 16 := glue 32 8 8 low32_8 low40_8

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low48_8 : Covered 48 8 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low56_9 : Covered 56 9 := by
  apply run_sound
  decide +kernel

theorem low48_17 : Covered 48 17 := glue 48 8 9 low48_8 low56_9

theorem low32_33 : Covered 32 33 := glue 32 16 17 low32_16 low48_17

theorem low0_65 : Covered 0 65 := glue 0 32 33 low0_32 low32_33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low65_8 : Covered 65 8 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low73_8 : Covered 73 8 := by
  apply run_sound
  decide +kernel

theorem low65_16 : Covered 65 16 := glue 65 8 8 low65_8 low73_8

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low81_8 : Covered 81 8 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low89_8 : Covered 89 8 := by
  apply run_sound
  decide +kernel

theorem low81_16 : Covered 81 16 := glue 81 8 8 low81_8 low89_8

theorem low65_32 : Covered 65 32 := glue 65 16 16 low65_16 low81_16

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low97_8 : Covered 97 8 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low105_8 : Covered 105 8 := by
  apply run_sound
  decide +kernel

theorem low97_16 : Covered 97 16 := glue 97 8 8 low97_8 low105_8

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low113_8 : Covered 113 8 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem low121_9 : Covered 121 9 := by
  apply run_sound
  decide +kernel

theorem low113_17 : Covered 113 17 := glue 113 8 9 low113_8 low121_9

theorem low97_33 : Covered 97 33 := glue 97 16 17 low97_16 low113_17

theorem low65_65 : Covered 65 65 := glue 65 32 33 low65_32 low97_33

theorem low0_130 : Covered 0 130 := glue 0 65 65 low0_65 low65_65

end ReverseBand

namespace Tables
open PackedBench ReverseBand

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows130 : List ℕ := eval% ((batch 130 8).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good130_8 : batch 130 8 = some rows130 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows138 : List ℕ := eval% ((batch 138 8).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good138_8 : batch 138 8 = some rows138 := by decide +kernel

def rows130_16 := rows130 ++ rows138
theorem good130_16 : batch 130 16 = some rows130_16 :=
  joinBatch 130 8 8 good130_8 good138_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows146 : List ℕ := eval% ((batch 146 8).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good146_8 : batch 146 8 = some rows146 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows154 : List ℕ := eval% ((batch 154 9).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good154_9 : batch 154 9 = some rows154 := by decide +kernel

def rows146_17 := rows146 ++ rows154
theorem good146_17 : batch 146 17 = some rows146_17 :=
  joinBatch 146 8 9 good146_8 good154_9

def rows130_33 := rows130_16 ++ rows146_17
theorem good130_33 : batch 130 33 = some rows130_33 :=
  joinBatch 130 16 17 good130_16 good146_17

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows163 : List ℕ := eval% ((batch 163 8).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good163_8 : batch 163 8 = some rows163 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows171 : List ℕ := eval% ((batch 171 8).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good171_8 : batch 171 8 = some rows171 := by decide +kernel

def rows163_16 := rows163 ++ rows171
theorem good163_16 : batch 163 16 = some rows163_16 :=
  joinBatch 163 8 8 good163_8 good171_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows179 : List ℕ := eval% ((batch 179 8).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good179_8 : batch 179 8 = some rows179 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows187 : List ℕ := eval% ((batch 187 9).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good187_9 : batch 187 9 = some rows187 := by decide +kernel

def rows179_17 := rows179 ++ rows187
theorem good179_17 : batch 179 17 = some rows179_17 :=
  joinBatch 179 8 9 good179_8 good187_9

def rows163_33 := rows163_16 ++ rows179_17
theorem good163_33 : batch 163 33 = some rows163_33 :=
  joinBatch 163 16 17 good163_16 good179_17

def rows130_66 := rows130_33 ++ rows163_33
theorem good130_66 : batch 130 66 = some rows130_66 :=
  joinBatch 130 33 33 good130_33 good163_33

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows196 : List ℕ := eval% ((batch 196 8).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good196_8 : batch 196 8 = some rows196 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows204 : List ℕ := eval% ((batch 204 8).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good204_8 : batch 204 8 = some rows204 := by decide +kernel

def rows196_16 := rows196 ++ rows204
theorem good196_16 : batch 196 16 = some rows196_16 :=
  joinBatch 196 8 8 good196_8 good204_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows212 : List ℕ := eval% ((batch 212 8).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good212_8 : batch 212 8 = some rows212 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows220 : List ℕ := eval% ((batch 220 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good220_4 : batch 220 4 = some rows220 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows224 : List ℕ := eval% ((batch 224 5).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good224_5 : batch 224 5 = some rows224 := by decide +kernel

def rows220_9 := rows220 ++ rows224
theorem good220_9 : batch 220 9 = some rows220_9 :=
  joinBatch 220 4 5 good220_4 good224_5

def rows212_17 := rows212 ++ rows220_9
theorem good212_17 : batch 212 17 = some rows212_17 :=
  joinBatch 212 8 9 good212_8 good220_9

def rows196_33 := rows196_16 ++ rows212_17
theorem good196_33 : batch 196 33 = some rows196_33 :=
  joinBatch 196 16 17 good196_16 good212_17

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows229 : List ℕ := eval% ((batch 229 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good229_4 : batch 229 4 = some rows229 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows233 : List ℕ := eval% ((batch 233 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good233_4 : batch 233 4 = some rows233 := by decide +kernel

def rows229_8 := rows229 ++ rows233
theorem good229_8 : batch 229 8 = some rows229_8 :=
  joinBatch 229 4 4 good229_4 good233_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows237 : List ℕ := eval% ((batch 237 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good237_4 : batch 237 4 = some rows237 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows241 : List ℕ := eval% ((batch 241 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good241_4 : batch 241 4 = some rows241 := by decide +kernel

def rows237_8 := rows237 ++ rows241
theorem good237_8 : batch 237 8 = some rows237_8 :=
  joinBatch 237 4 4 good237_4 good241_4

def rows229_16 := rows229_8 ++ rows237_8
theorem good229_16 : batch 229 16 = some rows229_16 :=
  joinBatch 229 8 8 good229_8 good237_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows245 : List ℕ := eval% ((batch 245 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good245_4 : batch 245 4 = some rows245 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows249 : List ℕ := eval% ((batch 249 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good249_4 : batch 249 4 = some rows249 := by decide +kernel

def rows245_8 := rows245 ++ rows249
theorem good245_8 : batch 245 8 = some rows245_8 :=
  joinBatch 245 4 4 good245_4 good249_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows253 : List ℕ := eval% ((batch 253 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good253_4 : batch 253 4 = some rows253 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows257 : List ℕ := eval% ((batch 257 5).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good257_5 : batch 257 5 = some rows257 := by decide +kernel

def rows253_9 := rows253 ++ rows257
theorem good253_9 : batch 253 9 = some rows253_9 :=
  joinBatch 253 4 5 good253_4 good257_5

def rows245_17 := rows245_8 ++ rows253_9
theorem good245_17 : batch 245 17 = some rows245_17 :=
  joinBatch 245 8 9 good245_8 good253_9

def rows229_33 := rows229_16 ++ rows245_17
theorem good229_33 : batch 229 33 = some rows229_33 :=
  joinBatch 229 16 17 good229_16 good245_17

def rows196_66 := rows196_33 ++ rows229_33
theorem good196_66 : batch 196 66 = some rows196_66 :=
  joinBatch 196 33 33 good196_33 good229_33

def rows130_132 := rows130_66 ++ rows196_66
theorem good130_132 : batch 130 132 = some rows130_132 :=
  joinBatch 130 66 66 good130_66 good196_66

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows262 : List ℕ := eval% ((batch 262 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good262_4 : batch 262 4 = some rows262 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows266 : List ℕ := eval% ((batch 266 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good266_4 : batch 266 4 = some rows266 := by decide +kernel

def rows262_8 := rows262 ++ rows266
theorem good262_8 : batch 262 8 = some rows262_8 :=
  joinBatch 262 4 4 good262_4 good266_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows270 : List ℕ := eval% ((batch 270 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good270_4 : batch 270 4 = some rows270 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows274 : List ℕ := eval% ((batch 274 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good274_4 : batch 274 4 = some rows274 := by decide +kernel

def rows270_8 := rows270 ++ rows274
theorem good270_8 : batch 270 8 = some rows270_8 :=
  joinBatch 270 4 4 good270_4 good274_4

def rows262_16 := rows262_8 ++ rows270_8
theorem good262_16 : batch 262 16 = some rows262_16 :=
  joinBatch 262 8 8 good262_8 good270_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows278 : List ℕ := eval% ((batch 278 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good278_4 : batch 278 4 = some rows278 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows282 : List ℕ := eval% ((batch 282 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good282_4 : batch 282 4 = some rows282 := by decide +kernel

def rows278_8 := rows278 ++ rows282
theorem good278_8 : batch 278 8 = some rows278_8 :=
  joinBatch 278 4 4 good278_4 good282_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows286 : List ℕ := eval% ((batch 286 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good286_4 : batch 286 4 = some rows286 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows290 : List ℕ := eval% ((batch 290 5).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good290_5 : batch 290 5 = some rows290 := by decide +kernel

def rows286_9 := rows286 ++ rows290
theorem good286_9 : batch 286 9 = some rows286_9 :=
  joinBatch 286 4 5 good286_4 good290_5

def rows278_17 := rows278_8 ++ rows286_9
theorem good278_17 : batch 278 17 = some rows278_17 :=
  joinBatch 278 8 9 good278_8 good286_9

def rows262_33 := rows262_16 ++ rows278_17
theorem good262_33 : batch 262 33 = some rows262_33 :=
  joinBatch 262 16 17 good262_16 good278_17

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows295 : List ℕ := eval% ((batch 295 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good295_4 : batch 295 4 = some rows295 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows299 : List ℕ := eval% ((batch 299 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good299_4 : batch 299 4 = some rows299 := by decide +kernel

def rows295_8 := rows295 ++ rows299
theorem good295_8 : batch 295 8 = some rows295_8 :=
  joinBatch 295 4 4 good295_4 good299_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows303 : List ℕ := eval% ((batch 303 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good303_4 : batch 303 4 = some rows303 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows307 : List ℕ := eval% ((batch 307 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good307_4 : batch 307 4 = some rows307 := by decide +kernel

def rows303_8 := rows303 ++ rows307
theorem good303_8 : batch 303 8 = some rows303_8 :=
  joinBatch 303 4 4 good303_4 good307_4

def rows295_16 := rows295_8 ++ rows303_8
theorem good295_16 : batch 295 16 = some rows295_16 :=
  joinBatch 295 8 8 good295_8 good303_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows311 : List ℕ := eval% ((batch 311 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good311_4 : batch 311 4 = some rows311 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows315 : List ℕ := eval% ((batch 315 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good315_4 : batch 315 4 = some rows315 := by decide +kernel

def rows311_8 := rows311 ++ rows315
theorem good311_8 : batch 311 8 = some rows311_8 :=
  joinBatch 311 4 4 good311_4 good315_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows319 : List ℕ := eval% ((batch 319 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good319_4 : batch 319 4 = some rows319 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows323 : List ℕ := eval% ((batch 323 5).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good323_5 : batch 323 5 = some rows323 := by decide +kernel

def rows319_9 := rows319 ++ rows323
theorem good319_9 : batch 319 9 = some rows319_9 :=
  joinBatch 319 4 5 good319_4 good323_5

def rows311_17 := rows311_8 ++ rows319_9
theorem good311_17 : batch 311 17 = some rows311_17 :=
  joinBatch 311 8 9 good311_8 good319_9

def rows295_33 := rows295_16 ++ rows311_17
theorem good295_33 : batch 295 33 = some rows295_33 :=
  joinBatch 295 16 17 good295_16 good311_17

def rows262_66 := rows262_33 ++ rows295_33
theorem good262_66 : batch 262 66 = some rows262_66 :=
  joinBatch 262 33 33 good262_33 good295_33

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows328 : List ℕ := eval% ((batch 328 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good328_4 : batch 328 4 = some rows328 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows332 : List ℕ := eval% ((batch 332 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good332_4 : batch 332 4 = some rows332 := by decide +kernel

def rows328_8 := rows328 ++ rows332
theorem good328_8 : batch 328 8 = some rows328_8 :=
  joinBatch 328 4 4 good328_4 good332_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows336 : List ℕ := eval% ((batch 336 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good336_4 : batch 336 4 = some rows336 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows340 : List ℕ := eval% ((batch 340 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good340_4 : batch 340 4 = some rows340 := by decide +kernel

def rows336_8 := rows336 ++ rows340
theorem good336_8 : batch 336 8 = some rows336_8 :=
  joinBatch 336 4 4 good336_4 good340_4

def rows328_16 := rows328_8 ++ rows336_8
theorem good328_16 : batch 328 16 = some rows328_16 :=
  joinBatch 328 8 8 good328_8 good336_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows344 : List ℕ := eval% ((batch 344 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good344_4 : batch 344 4 = some rows344 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows348 : List ℕ := eval% ((batch 348 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good348_4 : batch 348 4 = some rows348 := by decide +kernel

def rows344_8 := rows344 ++ rows348
theorem good344_8 : batch 344 8 = some rows344_8 :=
  joinBatch 344 4 4 good344_4 good348_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows352 : List ℕ := eval% ((batch 352 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good352_4 : batch 352 4 = some rows352 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows356 : List ℕ := eval% ((batch 356 5).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good356_5 : batch 356 5 = some rows356 := by decide +kernel

def rows352_9 := rows352 ++ rows356
theorem good352_9 : batch 352 9 = some rows352_9 :=
  joinBatch 352 4 5 good352_4 good356_5

def rows344_17 := rows344_8 ++ rows352_9
theorem good344_17 : batch 344 17 = some rows344_17 :=
  joinBatch 344 8 9 good344_8 good352_9

def rows328_33 := rows328_16 ++ rows344_17
theorem good328_33 : batch 328 33 = some rows328_33 :=
  joinBatch 328 16 17 good328_16 good344_17

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows361 : List ℕ := eval% ((batch 361 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good361_4 : batch 361 4 = some rows361 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows365 : List ℕ := eval% ((batch 365 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good365_4 : batch 365 4 = some rows365 := by decide +kernel

def rows361_8 := rows361 ++ rows365
theorem good361_8 : batch 361 8 = some rows361_8 :=
  joinBatch 361 4 4 good361_4 good365_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows369 : List ℕ := eval% ((batch 369 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good369_4 : batch 369 4 = some rows369 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows373 : List ℕ := eval% ((batch 373 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good373_4 : batch 373 4 = some rows373 := by decide +kernel

def rows369_8 := rows369 ++ rows373
theorem good369_8 : batch 369 8 = some rows369_8 :=
  joinBatch 369 4 4 good369_4 good373_4

def rows361_16 := rows361_8 ++ rows369_8
theorem good361_16 : batch 361 16 = some rows361_16 :=
  joinBatch 361 8 8 good361_8 good369_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows377 : List ℕ := eval% ((batch 377 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good377_4 : batch 377 4 = some rows377 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows381 : List ℕ := eval% ((batch 381 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good381_4 : batch 381 4 = some rows381 := by decide +kernel

def rows377_8 := rows377 ++ rows381
theorem good377_8 : batch 377 8 = some rows377_8 :=
  joinBatch 377 4 4 good377_4 good381_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows385 : List ℕ := eval% ((batch 385 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good385_4 : batch 385 4 = some rows385 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows389 : List ℕ := eval% ((batch 389 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good389_2 : batch 389 2 = some rows389 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows391 : List ℕ := eval% ((batch 391 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good391_3 : batch 391 3 = some rows391 := by decide +kernel

def rows389_5 := rows389 ++ rows391
theorem good389_5 : batch 389 5 = some rows389_5 :=
  joinBatch 389 2 3 good389_2 good391_3

def rows385_9 := rows385 ++ rows389_5
theorem good385_9 : batch 385 9 = some rows385_9 :=
  joinBatch 385 4 5 good385_4 good389_5

def rows377_17 := rows377_8 ++ rows385_9
theorem good377_17 : batch 377 17 = some rows377_17 :=
  joinBatch 377 8 9 good377_8 good385_9

def rows361_33 := rows361_16 ++ rows377_17
theorem good361_33 : batch 361 33 = some rows361_33 :=
  joinBatch 361 16 17 good361_16 good377_17

def rows328_66 := rows328_33 ++ rows361_33
theorem good328_66 : batch 328 66 = some rows328_66 :=
  joinBatch 328 33 33 good328_33 good361_33

def rows262_132 := rows262_66 ++ rows328_66
theorem good262_132 : batch 262 132 = some rows262_132 :=
  joinBatch 262 66 66 good262_66 good328_66

def rows130_264 := rows130_132 ++ rows262_132
theorem good130_264 : batch 130 264 = some rows130_264 :=
  joinBatch 130 132 132 good130_132 good262_132

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows394 : List ℕ := eval% ((batch 394 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good394_4 : batch 394 4 = some rows394 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows398 : List ℕ := eval% ((batch 398 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good398_4 : batch 398 4 = some rows398 := by decide +kernel

def rows394_8 := rows394 ++ rows398
theorem good394_8 : batch 394 8 = some rows394_8 :=
  joinBatch 394 4 4 good394_4 good398_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows402 : List ℕ := eval% ((batch 402 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good402_4 : batch 402 4 = some rows402 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows406 : List ℕ := eval% ((batch 406 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good406_4 : batch 406 4 = some rows406 := by decide +kernel

def rows402_8 := rows402 ++ rows406
theorem good402_8 : batch 402 8 = some rows402_8 :=
  joinBatch 402 4 4 good402_4 good406_4

def rows394_16 := rows394_8 ++ rows402_8
theorem good394_16 : batch 394 16 = some rows394_16 :=
  joinBatch 394 8 8 good394_8 good402_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows410 : List ℕ := eval% ((batch 410 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good410_4 : batch 410 4 = some rows410 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows414 : List ℕ := eval% ((batch 414 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good414_4 : batch 414 4 = some rows414 := by decide +kernel

def rows410_8 := rows410 ++ rows414
theorem good410_8 : batch 410 8 = some rows410_8 :=
  joinBatch 410 4 4 good410_4 good414_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows418 : List ℕ := eval% ((batch 418 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good418_4 : batch 418 4 = some rows418 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows422 : List ℕ := eval% ((batch 422 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good422_2 : batch 422 2 = some rows422 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows424 : List ℕ := eval% ((batch 424 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good424_3 : batch 424 3 = some rows424 := by decide +kernel

def rows422_5 := rows422 ++ rows424
theorem good422_5 : batch 422 5 = some rows422_5 :=
  joinBatch 422 2 3 good422_2 good424_3

def rows418_9 := rows418 ++ rows422_5
theorem good418_9 : batch 418 9 = some rows418_9 :=
  joinBatch 418 4 5 good418_4 good422_5

def rows410_17 := rows410_8 ++ rows418_9
theorem good410_17 : batch 410 17 = some rows410_17 :=
  joinBatch 410 8 9 good410_8 good418_9

def rows394_33 := rows394_16 ++ rows410_17
theorem good394_33 : batch 394 33 = some rows394_33 :=
  joinBatch 394 16 17 good394_16 good410_17

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows427 : List ℕ := eval% ((batch 427 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good427_4 : batch 427 4 = some rows427 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows431 : List ℕ := eval% ((batch 431 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good431_4 : batch 431 4 = some rows431 := by decide +kernel

def rows427_8 := rows427 ++ rows431
theorem good427_8 : batch 427 8 = some rows427_8 :=
  joinBatch 427 4 4 good427_4 good431_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows435 : List ℕ := eval% ((batch 435 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good435_4 : batch 435 4 = some rows435 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows439 : List ℕ := eval% ((batch 439 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good439_4 : batch 439 4 = some rows439 := by decide +kernel

def rows435_8 := rows435 ++ rows439
theorem good435_8 : batch 435 8 = some rows435_8 :=
  joinBatch 435 4 4 good435_4 good439_4

def rows427_16 := rows427_8 ++ rows435_8
theorem good427_16 : batch 427 16 = some rows427_16 :=
  joinBatch 427 8 8 good427_8 good435_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows443 : List ℕ := eval% ((batch 443 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good443_4 : batch 443 4 = some rows443 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows447 : List ℕ := eval% ((batch 447 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good447_4 : batch 447 4 = some rows447 := by decide +kernel

def rows443_8 := rows443 ++ rows447
theorem good443_8 : batch 443 8 = some rows443_8 :=
  joinBatch 443 4 4 good443_4 good447_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows451 : List ℕ := eval% ((batch 451 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good451_4 : batch 451 4 = some rows451 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows455 : List ℕ := eval% ((batch 455 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good455_2 : batch 455 2 = some rows455 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows457 : List ℕ := eval% ((batch 457 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good457_3 : batch 457 3 = some rows457 := by decide +kernel

def rows455_5 := rows455 ++ rows457
theorem good455_5 : batch 455 5 = some rows455_5 :=
  joinBatch 455 2 3 good455_2 good457_3

def rows451_9 := rows451 ++ rows455_5
theorem good451_9 : batch 451 9 = some rows451_9 :=
  joinBatch 451 4 5 good451_4 good455_5

def rows443_17 := rows443_8 ++ rows451_9
theorem good443_17 : batch 443 17 = some rows443_17 :=
  joinBatch 443 8 9 good443_8 good451_9

def rows427_33 := rows427_16 ++ rows443_17
theorem good427_33 : batch 427 33 = some rows427_33 :=
  joinBatch 427 16 17 good427_16 good443_17

def rows394_66 := rows394_33 ++ rows427_33
theorem good394_66 : batch 394 66 = some rows394_66 :=
  joinBatch 394 33 33 good394_33 good427_33

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows460 : List ℕ := eval% ((batch 460 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good460_4 : batch 460 4 = some rows460 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows464 : List ℕ := eval% ((batch 464 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good464_4 : batch 464 4 = some rows464 := by decide +kernel

def rows460_8 := rows460 ++ rows464
theorem good460_8 : batch 460 8 = some rows460_8 :=
  joinBatch 460 4 4 good460_4 good464_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows468 : List ℕ := eval% ((batch 468 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good468_4 : batch 468 4 = some rows468 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows472 : List ℕ := eval% ((batch 472 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good472_4 : batch 472 4 = some rows472 := by decide +kernel

def rows468_8 := rows468 ++ rows472
theorem good468_8 : batch 468 8 = some rows468_8 :=
  joinBatch 468 4 4 good468_4 good472_4

def rows460_16 := rows460_8 ++ rows468_8
theorem good460_16 : batch 460 16 = some rows460_16 :=
  joinBatch 460 8 8 good460_8 good468_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows476 : List ℕ := eval% ((batch 476 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good476_4 : batch 476 4 = some rows476 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows480 : List ℕ := eval% ((batch 480 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good480_4 : batch 480 4 = some rows480 := by decide +kernel

def rows476_8 := rows476 ++ rows480
theorem good476_8 : batch 476 8 = some rows476_8 :=
  joinBatch 476 4 4 good476_4 good480_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows484 : List ℕ := eval% ((batch 484 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good484_4 : batch 484 4 = some rows484 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows488 : List ℕ := eval% ((batch 488 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good488_2 : batch 488 2 = some rows488 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows490 : List ℕ := eval% ((batch 490 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good490_3 : batch 490 3 = some rows490 := by decide +kernel

def rows488_5 := rows488 ++ rows490
theorem good488_5 : batch 488 5 = some rows488_5 :=
  joinBatch 488 2 3 good488_2 good490_3

def rows484_9 := rows484 ++ rows488_5
theorem good484_9 : batch 484 9 = some rows484_9 :=
  joinBatch 484 4 5 good484_4 good488_5

def rows476_17 := rows476_8 ++ rows484_9
theorem good476_17 : batch 476 17 = some rows476_17 :=
  joinBatch 476 8 9 good476_8 good484_9

def rows460_33 := rows460_16 ++ rows476_17
theorem good460_33 : batch 460 33 = some rows460_33 :=
  joinBatch 460 16 17 good460_16 good476_17

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows493 : List ℕ := eval% ((batch 493 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good493_4 : batch 493 4 = some rows493 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows497 : List ℕ := eval% ((batch 497 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good497_4 : batch 497 4 = some rows497 := by decide +kernel

def rows493_8 := rows493 ++ rows497
theorem good493_8 : batch 493 8 = some rows493_8 :=
  joinBatch 493 4 4 good493_4 good497_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows501 : List ℕ := eval% ((batch 501 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good501_4 : batch 501 4 = some rows501 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows505 : List ℕ := eval% ((batch 505 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good505_4 : batch 505 4 = some rows505 := by decide +kernel

def rows501_8 := rows501 ++ rows505
theorem good501_8 : batch 501 8 = some rows501_8 :=
  joinBatch 501 4 4 good501_4 good505_4

def rows493_16 := rows493_8 ++ rows501_8
theorem good493_16 : batch 493 16 = some rows493_16 :=
  joinBatch 493 8 8 good493_8 good501_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows509 : List ℕ := eval% ((batch 509 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good509_4 : batch 509 4 = some rows509 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows513 : List ℕ := eval% ((batch 513 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good513_4 : batch 513 4 = some rows513 := by decide +kernel

def rows509_8 := rows509 ++ rows513
theorem good509_8 : batch 509 8 = some rows509_8 :=
  joinBatch 509 4 4 good509_4 good513_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows517 : List ℕ := eval% ((batch 517 4).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good517_4 : batch 517 4 = some rows517 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows521 : List ℕ := eval% ((batch 521 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good521_2 : batch 521 2 = some rows521 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows523 : List ℕ := eval% ((batch 523 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good523_3 : batch 523 3 = some rows523 := by decide +kernel

def rows521_5 := rows521 ++ rows523
theorem good521_5 : batch 521 5 = some rows521_5 :=
  joinBatch 521 2 3 good521_2 good523_3

def rows517_9 := rows517 ++ rows521_5
theorem good517_9 : batch 517 9 = some rows517_9 :=
  joinBatch 517 4 5 good517_4 good521_5

def rows509_17 := rows509_8 ++ rows517_9
theorem good509_17 : batch 509 17 = some rows509_17 :=
  joinBatch 509 8 9 good509_8 good517_9

def rows493_33 := rows493_16 ++ rows509_17
theorem good493_33 : batch 493 33 = some rows493_33 :=
  joinBatch 493 16 17 good493_16 good509_17

def rows460_66 := rows460_33 ++ rows493_33
theorem good460_66 : batch 460 66 = some rows460_66 :=
  joinBatch 460 33 33 good460_33 good493_33

def rows394_132 := rows394_66 ++ rows460_66
theorem good394_132 : batch 394 132 = some rows394_132 :=
  joinBatch 394 66 66 good394_66 good460_66

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows526 : List ℕ := eval% ((batch 526 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good526_2 : batch 526 2 = some rows526 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows528 : List ℕ := eval% ((batch 528 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good528_2 : batch 528 2 = some rows528 := by decide +kernel

def rows526_4 := rows526 ++ rows528
theorem good526_4 : batch 526 4 = some rows526_4 :=
  joinBatch 526 2 2 good526_2 good528_2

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

def rows526_8 := rows526_4 ++ rows530_4
theorem good526_8 : batch 526 8 = some rows526_8 :=
  joinBatch 526 4 4 good526_4 good530_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows534 : List ℕ := eval% ((batch 534 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good534_2 : batch 534 2 = some rows534 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows536 : List ℕ := eval% ((batch 536 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good536_2 : batch 536 2 = some rows536 := by decide +kernel

def rows534_4 := rows534 ++ rows536
theorem good534_4 : batch 534 4 = some rows534_4 :=
  joinBatch 534 2 2 good534_2 good536_2

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows538 : List ℕ := eval% ((batch 538 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good538_2 : batch 538 2 = some rows538 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows540 : List ℕ := eval% ((batch 540 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good540_2 : batch 540 2 = some rows540 := by decide +kernel

def rows538_4 := rows538 ++ rows540
theorem good538_4 : batch 538 4 = some rows538_4 :=
  joinBatch 538 2 2 good538_2 good540_2

def rows534_8 := rows534_4 ++ rows538_4
theorem good534_8 : batch 534 8 = some rows534_8 :=
  joinBatch 534 4 4 good534_4 good538_4

def rows526_16 := rows526_8 ++ rows534_8
theorem good526_16 : batch 526 16 = some rows526_16 :=
  joinBatch 526 8 8 good526_8 good534_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows542 : List ℕ := eval% ((batch 542 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good542_2 : batch 542 2 = some rows542 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows544 : List ℕ := eval% ((batch 544 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good544_2 : batch 544 2 = some rows544 := by decide +kernel

def rows542_4 := rows542 ++ rows544
theorem good542_4 : batch 542 4 = some rows542_4 :=
  joinBatch 542 2 2 good542_2 good544_2

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows546 : List ℕ := eval% ((batch 546 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good546_2 : batch 546 2 = some rows546 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows548 : List ℕ := eval% ((batch 548 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good548_2 : batch 548 2 = some rows548 := by decide +kernel

def rows546_4 := rows546 ++ rows548
theorem good546_4 : batch 546 4 = some rows546_4 :=
  joinBatch 546 2 2 good546_2 good548_2

def rows542_8 := rows542_4 ++ rows546_4
theorem good542_8 : batch 542 8 = some rows542_8 :=
  joinBatch 542 4 4 good542_4 good546_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows550 : List ℕ := eval% ((batch 550 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good550_2 : batch 550 2 = some rows550 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows552 : List ℕ := eval% ((batch 552 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good552_2 : batch 552 2 = some rows552 := by decide +kernel

def rows550_4 := rows550 ++ rows552
theorem good550_4 : batch 550 4 = some rows550_4 :=
  joinBatch 550 2 2 good550_2 good552_2

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows554 : List ℕ := eval% ((batch 554 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good554_2 : batch 554 2 = some rows554 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows556 : List ℕ := eval% ((batch 556 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good556_3 : batch 556 3 = some rows556 := by decide +kernel

def rows554_5 := rows554 ++ rows556
theorem good554_5 : batch 554 5 = some rows554_5 :=
  joinBatch 554 2 3 good554_2 good556_3

def rows550_9 := rows550_4 ++ rows554_5
theorem good550_9 : batch 550 9 = some rows550_9 :=
  joinBatch 550 4 5 good550_4 good554_5

def rows542_17 := rows542_8 ++ rows550_9
theorem good542_17 : batch 542 17 = some rows542_17 :=
  joinBatch 542 8 9 good542_8 good550_9

def rows526_33 := rows526_16 ++ rows542_17
theorem good526_33 : batch 526 33 = some rows526_33 :=
  joinBatch 526 16 17 good526_16 good542_17

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows559 : List ℕ := eval% ((batch 559 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good559_2 : batch 559 2 = some rows559 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows561 : List ℕ := eval% ((batch 561 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good561_2 : batch 561 2 = some rows561 := by decide +kernel

def rows559_4 := rows559 ++ rows561
theorem good559_4 : batch 559 4 = some rows559_4 :=
  joinBatch 559 2 2 good559_2 good561_2

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows563 : List ℕ := eval% ((batch 563 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good563_2 : batch 563 2 = some rows563 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows565 : List ℕ := eval% ((batch 565 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good565_2 : batch 565 2 = some rows565 := by decide +kernel

def rows563_4 := rows563 ++ rows565
theorem good563_4 : batch 563 4 = some rows563_4 :=
  joinBatch 563 2 2 good563_2 good565_2

def rows559_8 := rows559_4 ++ rows563_4
theorem good559_8 : batch 559 8 = some rows559_8 :=
  joinBatch 559 4 4 good559_4 good563_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows567 : List ℕ := eval% ((batch 567 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good567_2 : batch 567 2 = some rows567 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows569 : List ℕ := eval% ((batch 569 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good569_2 : batch 569 2 = some rows569 := by decide +kernel

def rows567_4 := rows567 ++ rows569
theorem good567_4 : batch 567 4 = some rows567_4 :=
  joinBatch 567 2 2 good567_2 good569_2

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows571 : List ℕ := eval% ((batch 571 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good571_2 : batch 571 2 = some rows571 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows573 : List ℕ := eval% ((batch 573 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good573_2 : batch 573 2 = some rows573 := by decide +kernel

def rows571_4 := rows571 ++ rows573
theorem good571_4 : batch 571 4 = some rows571_4 :=
  joinBatch 571 2 2 good571_2 good573_2

def rows567_8 := rows567_4 ++ rows571_4
theorem good567_8 : batch 567 8 = some rows567_8 :=
  joinBatch 567 4 4 good567_4 good571_4

def rows559_16 := rows559_8 ++ rows567_8
theorem good559_16 : batch 559 16 = some rows559_16 :=
  joinBatch 559 8 8 good559_8 good567_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows575 : List ℕ := eval% ((batch 575 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good575_2 : batch 575 2 = some rows575 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows577 : List ℕ := eval% ((batch 577 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good577_2 : batch 577 2 = some rows577 := by decide +kernel

def rows575_4 := rows575 ++ rows577
theorem good575_4 : batch 575 4 = some rows575_4 :=
  joinBatch 575 2 2 good575_2 good577_2

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows579 : List ℕ := eval% ((batch 579 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good579_2 : batch 579 2 = some rows579 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows581 : List ℕ := eval% ((batch 581 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good581_2 : batch 581 2 = some rows581 := by decide +kernel

def rows579_4 := rows579 ++ rows581
theorem good579_4 : batch 579 4 = some rows579_4 :=
  joinBatch 579 2 2 good579_2 good581_2

def rows575_8 := rows575_4 ++ rows579_4
theorem good575_8 : batch 575 8 = some rows575_8 :=
  joinBatch 575 4 4 good575_4 good579_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows583 : List ℕ := eval% ((batch 583 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good583_2 : batch 583 2 = some rows583 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows585 : List ℕ := eval% ((batch 585 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good585_2 : batch 585 2 = some rows585 := by decide +kernel

def rows583_4 := rows583 ++ rows585
theorem good583_4 : batch 583 4 = some rows583_4 :=
  joinBatch 583 2 2 good583_2 good585_2

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows587 : List ℕ := eval% ((batch 587 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good587_2 : batch 587 2 = some rows587 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows589 : List ℕ := eval% ((batch 589 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good589_3 : batch 589 3 = some rows589 := by decide +kernel

def rows587_5 := rows587 ++ rows589
theorem good587_5 : batch 587 5 = some rows587_5 :=
  joinBatch 587 2 3 good587_2 good589_3

def rows583_9 := rows583_4 ++ rows587_5
theorem good583_9 : batch 583 9 = some rows583_9 :=
  joinBatch 583 4 5 good583_4 good587_5

def rows575_17 := rows575_8 ++ rows583_9
theorem good575_17 : batch 575 17 = some rows575_17 :=
  joinBatch 575 8 9 good575_8 good583_9

def rows559_33 := rows559_16 ++ rows575_17
theorem good559_33 : batch 559 33 = some rows559_33 :=
  joinBatch 559 16 17 good559_16 good575_17

def rows526_66 := rows526_33 ++ rows559_33
theorem good526_66 : batch 526 66 = some rows526_66 :=
  joinBatch 526 33 33 good526_33 good559_33

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows592 : List ℕ := eval% ((batch 592 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good592_2 : batch 592 2 = some rows592 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows594 : List ℕ := eval% ((batch 594 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good594_2 : batch 594 2 = some rows594 := by decide +kernel

def rows592_4 := rows592 ++ rows594
theorem good592_4 : batch 592 4 = some rows592_4 :=
  joinBatch 592 2 2 good592_2 good594_2

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows596 : List ℕ := eval% ((batch 596 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good596_2 : batch 596 2 = some rows596 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows598 : List ℕ := eval% ((batch 598 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good598_2 : batch 598 2 = some rows598 := by decide +kernel

def rows596_4 := rows596 ++ rows598
theorem good596_4 : batch 596 4 = some rows596_4 :=
  joinBatch 596 2 2 good596_2 good598_2

def rows592_8 := rows592_4 ++ rows596_4
theorem good592_8 : batch 592 8 = some rows592_8 :=
  joinBatch 592 4 4 good592_4 good596_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows600 : List ℕ := eval% ((batch 600 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good600_2 : batch 600 2 = some rows600 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows602 : List ℕ := eval% ((batch 602 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good602_2 : batch 602 2 = some rows602 := by decide +kernel

def rows600_4 := rows600 ++ rows602
theorem good600_4 : batch 600 4 = some rows600_4 :=
  joinBatch 600 2 2 good600_2 good602_2

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows604 : List ℕ := eval% ((batch 604 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good604_2 : batch 604 2 = some rows604 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows606 : List ℕ := eval% ((batch 606 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good606_2 : batch 606 2 = some rows606 := by decide +kernel

def rows604_4 := rows604 ++ rows606
theorem good604_4 : batch 604 4 = some rows604_4 :=
  joinBatch 604 2 2 good604_2 good606_2

def rows600_8 := rows600_4 ++ rows604_4
theorem good600_8 : batch 600 8 = some rows600_8 :=
  joinBatch 600 4 4 good600_4 good604_4

def rows592_16 := rows592_8 ++ rows600_8
theorem good592_16 : batch 592 16 = some rows592_16 :=
  joinBatch 592 8 8 good592_8 good600_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows608 : List ℕ := eval% ((batch 608 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good608_2 : batch 608 2 = some rows608 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows610 : List ℕ := eval% ((batch 610 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good610_2 : batch 610 2 = some rows610 := by decide +kernel

def rows608_4 := rows608 ++ rows610
theorem good608_4 : batch 608 4 = some rows608_4 :=
  joinBatch 608 2 2 good608_2 good610_2

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows612 : List ℕ := eval% ((batch 612 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good612_2 : batch 612 2 = some rows612 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows614 : List ℕ := eval% ((batch 614 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good614_2 : batch 614 2 = some rows614 := by decide +kernel

def rows612_4 := rows612 ++ rows614
theorem good612_4 : batch 612 4 = some rows612_4 :=
  joinBatch 612 2 2 good612_2 good614_2

def rows608_8 := rows608_4 ++ rows612_4
theorem good608_8 : batch 608 8 = some rows608_8 :=
  joinBatch 608 4 4 good608_4 good612_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows616 : List ℕ := eval% ((batch 616 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good616_2 : batch 616 2 = some rows616 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows618 : List ℕ := eval% ((batch 618 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good618_2 : batch 618 2 = some rows618 := by decide +kernel

def rows616_4 := rows616 ++ rows618
theorem good616_4 : batch 616 4 = some rows616_4 :=
  joinBatch 616 2 2 good616_2 good618_2

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows620 : List ℕ := eval% ((batch 620 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good620_2 : batch 620 2 = some rows620 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows622 : List ℕ := eval% ((batch 622 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good622_3 : batch 622 3 = some rows622 := by decide +kernel

def rows620_5 := rows620 ++ rows622
theorem good620_5 : batch 620 5 = some rows620_5 :=
  joinBatch 620 2 3 good620_2 good622_3

def rows616_9 := rows616_4 ++ rows620_5
theorem good616_9 : batch 616 9 = some rows616_9 :=
  joinBatch 616 4 5 good616_4 good620_5

def rows608_17 := rows608_8 ++ rows616_9
theorem good608_17 : batch 608 17 = some rows608_17 :=
  joinBatch 608 8 9 good608_8 good616_9

def rows592_33 := rows592_16 ++ rows608_17
theorem good592_33 : batch 592 33 = some rows592_33 :=
  joinBatch 592 16 17 good592_16 good608_17

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows625 : List ℕ := eval% ((batch 625 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good625_2 : batch 625 2 = some rows625 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows627 : List ℕ := eval% ((batch 627 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good627_2 : batch 627 2 = some rows627 := by decide +kernel

def rows625_4 := rows625 ++ rows627
theorem good625_4 : batch 625 4 = some rows625_4 :=
  joinBatch 625 2 2 good625_2 good627_2

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows629 : List ℕ := eval% ((batch 629 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good629_2 : batch 629 2 = some rows629 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows631 : List ℕ := eval% ((batch 631 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good631_2 : batch 631 2 = some rows631 := by decide +kernel

def rows629_4 := rows629 ++ rows631
theorem good629_4 : batch 629 4 = some rows629_4 :=
  joinBatch 629 2 2 good629_2 good631_2

def rows625_8 := rows625_4 ++ rows629_4
theorem good625_8 : batch 625 8 = some rows625_8 :=
  joinBatch 625 4 4 good625_4 good629_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows633 : List ℕ := eval% ((batch 633 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good633_2 : batch 633 2 = some rows633 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows635 : List ℕ := eval% ((batch 635 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good635_2 : batch 635 2 = some rows635 := by decide +kernel

def rows633_4 := rows633 ++ rows635
theorem good633_4 : batch 633 4 = some rows633_4 :=
  joinBatch 633 2 2 good633_2 good635_2

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows637 : List ℕ := eval% ((batch 637 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good637_2 : batch 637 2 = some rows637 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows639 : List ℕ := eval% ((batch 639 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good639_3 : batch 639 3 = some rows639 := by decide +kernel

def rows637_5 := rows637 ++ rows639
theorem good637_5 : batch 637 5 = some rows637_5 :=
  joinBatch 637 2 3 good637_2 good639_3

def rows633_9 := rows633_4 ++ rows637_5
theorem good633_9 : batch 633 9 = some rows633_9 :=
  joinBatch 633 4 5 good633_4 good637_5

def rows625_17 := rows625_8 ++ rows633_9
theorem good625_17 : batch 625 17 = some rows625_17 :=
  joinBatch 625 8 9 good625_8 good633_9

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows642 : List ℕ := eval% ((batch 642 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good642_2 : batch 642 2 = some rows642 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows644 : List ℕ := eval% ((batch 644 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good644_2 : batch 644 2 = some rows644 := by decide +kernel

def rows642_4 := rows642 ++ rows644
theorem good642_4 : batch 642 4 = some rows642_4 :=
  joinBatch 642 2 2 good642_2 good644_2

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows646 : List ℕ := eval% ((batch 646 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good646_2 : batch 646 2 = some rows646 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows648 : List ℕ := eval% ((batch 648 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good648_2 : batch 648 2 = some rows648 := by decide +kernel

def rows646_4 := rows646 ++ rows648
theorem good646_4 : batch 646 4 = some rows646_4 :=
  joinBatch 646 2 2 good646_2 good648_2

def rows642_8 := rows642_4 ++ rows646_4
theorem good642_8 : batch 642 8 = some rows642_8 :=
  joinBatch 642 4 4 good642_4 good646_4

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows650 : List ℕ := eval% ((batch 650 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good650_2 : batch 650 2 = some rows650 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows652 : List ℕ := eval% ((batch 652 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good652_2 : batch 652 2 = some rows652 := by decide +kernel

def rows650_4 := rows650 ++ rows652
theorem good650_4 : batch 650 4 = some rows650_4 :=
  joinBatch 650 2 2 good650_2 good652_2

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows654 : List ℕ := eval% ((batch 654 2).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good654_2 : batch 654 2 = some rows654 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def rows656 : List ℕ := eval% ((batch 656 3).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem good656_3 : batch 656 3 = some rows656 := by decide +kernel

def rows654_5 := rows654 ++ rows656
theorem good654_5 : batch 654 5 = some rows654_5 :=
  joinBatch 654 2 3 good654_2 good656_3

def rows650_9 := rows650_4 ++ rows654_5
theorem good650_9 : batch 650 9 = some rows650_9 :=
  joinBatch 650 4 5 good650_4 good654_5

def rows642_17 := rows642_8 ++ rows650_9
theorem good642_17 : batch 642 17 = some rows642_17 :=
  joinBatch 642 8 9 good642_8 good650_9

def rows625_34 := rows625_17 ++ rows642_17
theorem good625_34 : batch 625 34 = some rows625_34 :=
  joinBatch 625 17 17 good625_17 good642_17

def rows592_67 := rows592_33 ++ rows625_34
theorem good592_67 : batch 592 67 = some rows592_67 :=
  joinBatch 592 33 34 good592_33 good625_34

def rows526_133 := rows526_66 ++ rows592_67
theorem good526_133 : batch 526 133 = some rows526_133 :=
  joinBatch 526 66 67 good526_66 good592_67

def rows394_265 := rows394_132 ++ rows526_133
theorem good394_265 : batch 394 265 = some rows394_265 :=
  joinBatch 394 132 133 good394_132 good526_133

def rows130_529 := rows130_264 ++ rows394_265
theorem good130_529 : batch 130 529 = some rows130_529 :=
  joinBatch 130 264 265 good130_264 good394_265

def vals0 := rows130_529
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals8 : List ℕ := eval% ((block test 8 vals0).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff0_8 : block test 8 vals0 = some vals8 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals16 : List ℕ := eval% ((block test 8 vals8).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff8_8 : block test 8 vals8 = some vals16 := by decide +kernel

theorem diff0_16 : block test 16 vals0 = some vals16 :=
  joinBlock 8 8 vals0 vals8 vals16 diff0_8 diff8_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals24 : List ℕ := eval% ((block test 8 vals16).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff16_8 : block test 8 vals16 = some vals24 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals33 : List ℕ := eval% ((block test 9 vals24).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff24_9 : block test 9 vals24 = some vals33 := by decide +kernel

theorem diff16_17 : block test 17 vals16 = some vals33 :=
  joinBlock 8 9 vals16 vals24 vals33 diff16_8 diff24_9

theorem diff0_33 : block test 33 vals0 = some vals33 :=
  joinBlock 16 17 vals0 vals16 vals33 diff0_16 diff16_17

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals41 : List ℕ := eval% ((block test 8 vals33).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff33_8 : block test 8 vals33 = some vals41 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals49 : List ℕ := eval% ((block test 8 vals41).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff41_8 : block test 8 vals41 = some vals49 := by decide +kernel

theorem diff33_16 : block test 16 vals33 = some vals49 :=
  joinBlock 8 8 vals33 vals41 vals49 diff33_8 diff41_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals57 : List ℕ := eval% ((block test 8 vals49).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff49_8 : block test 8 vals49 = some vals57 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals66 : List ℕ := eval% ((block test 9 vals57).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff57_9 : block test 9 vals57 = some vals66 := by decide +kernel

theorem diff49_17 : block test 17 vals49 = some vals66 :=
  joinBlock 8 9 vals49 vals57 vals66 diff49_8 diff57_9

theorem diff33_33 : block test 33 vals33 = some vals66 :=
  joinBlock 16 17 vals33 vals49 vals66 diff33_16 diff49_17

theorem diff0_66 : block test 66 vals0 = some vals66 :=
  joinBlock 33 33 vals0 vals33 vals66 diff0_33 diff33_33

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals74 : List ℕ := eval% ((block test 8 vals66).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff66_8 : block test 8 vals66 = some vals74 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals82 : List ℕ := eval% ((block test 8 vals74).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff74_8 : block test 8 vals74 = some vals82 := by decide +kernel

theorem diff66_16 : block test 16 vals66 = some vals82 :=
  joinBlock 8 8 vals66 vals74 vals82 diff66_8 diff74_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals90 : List ℕ := eval% ((block test 8 vals82).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff82_8 : block test 8 vals82 = some vals90 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals99 : List ℕ := eval% ((block test 9 vals90).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff90_9 : block test 9 vals90 = some vals99 := by decide +kernel

theorem diff82_17 : block test 17 vals82 = some vals99 :=
  joinBlock 8 9 vals82 vals90 vals99 diff82_8 diff90_9

theorem diff66_33 : block test 33 vals66 = some vals99 :=
  joinBlock 16 17 vals66 vals82 vals99 diff66_16 diff82_17

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals107 : List ℕ := eval% ((block test 8 vals99).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff99_8 : block test 8 vals99 = some vals107 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals115 : List ℕ := eval% ((block test 8 vals107).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff107_8 : block test 8 vals107 = some vals115 := by decide +kernel

theorem diff99_16 : block test 16 vals99 = some vals115 :=
  joinBlock 8 8 vals99 vals107 vals115 diff99_8 diff107_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals123 : List ℕ := eval% ((block test 8 vals115).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff115_8 : block test 8 vals115 = some vals123 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals132 : List ℕ := eval% ((block test 9 vals123).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff123_9 : block test 9 vals123 = some vals132 := by decide +kernel

theorem diff115_17 : block test 17 vals115 = some vals132 :=
  joinBlock 8 9 vals115 vals123 vals132 diff115_8 diff123_9

theorem diff99_33 : block test 33 vals99 = some vals132 :=
  joinBlock 16 17 vals99 vals115 vals132 diff99_16 diff115_17

theorem diff66_66 : block test 66 vals66 = some vals132 :=
  joinBlock 33 33 vals66 vals99 vals132 diff66_33 diff99_33

theorem diff0_132 : block test 132 vals0 = some vals132 :=
  joinBlock 66 66 vals0 vals66 vals132 diff0_66 diff66_66

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals140 : List ℕ := eval% ((block test 8 vals132).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff132_8 : block test 8 vals132 = some vals140 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals148 : List ℕ := eval% ((block test 8 vals140).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff140_8 : block test 8 vals140 = some vals148 := by decide +kernel

theorem diff132_16 : block test 16 vals132 = some vals148 :=
  joinBlock 8 8 vals132 vals140 vals148 diff132_8 diff140_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals156 : List ℕ := eval% ((block test 8 vals148).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff148_8 : block test 8 vals148 = some vals156 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals165 : List ℕ := eval% ((block test 9 vals156).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff156_9 : block test 9 vals156 = some vals165 := by decide +kernel

theorem diff148_17 : block test 17 vals148 = some vals165 :=
  joinBlock 8 9 vals148 vals156 vals165 diff148_8 diff156_9

theorem diff132_33 : block test 33 vals132 = some vals165 :=
  joinBlock 16 17 vals132 vals148 vals165 diff132_16 diff148_17

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals173 : List ℕ := eval% ((block test 8 vals165).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff165_8 : block test 8 vals165 = some vals173 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals181 : List ℕ := eval% ((block test 8 vals173).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff173_8 : block test 8 vals173 = some vals181 := by decide +kernel

theorem diff165_16 : block test 16 vals165 = some vals181 :=
  joinBlock 8 8 vals165 vals173 vals181 diff165_8 diff173_8

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals198 : List ℕ := eval% ((block test 17 vals181).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff181_17 : block test 17 vals181 = some vals198 := by decide +kernel

theorem diff165_33 : block test 33 vals165 = some vals198 :=
  joinBlock 16 17 vals165 vals181 vals198 diff165_16 diff181_17

theorem diff132_66 : block test 66 vals132 = some vals198 :=
  joinBlock 33 33 vals132 vals165 vals198 diff132_33 diff165_33

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals214 : List ℕ := eval% ((block test 16 vals198).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff198_16 : block test 16 vals198 = some vals214 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals231 : List ℕ := eval% ((block test 17 vals214).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff214_17 : block test 17 vals214 = some vals231 := by decide +kernel

theorem diff198_33 : block test 33 vals198 = some vals231 :=
  joinBlock 16 17 vals198 vals214 vals231 diff198_16 diff214_17

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals247 : List ℕ := eval% ((block test 16 vals231).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff231_16 : block test 16 vals231 = some vals247 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals264 : List ℕ := eval% ((block test 17 vals247).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff247_17 : block test 17 vals247 = some vals264 := by decide +kernel

theorem diff231_33 : block test 33 vals231 = some vals264 :=
  joinBlock 16 17 vals231 vals247 vals264 diff231_16 diff247_17

theorem diff198_66 : block test 66 vals198 = some vals264 :=
  joinBlock 33 33 vals198 vals231 vals264 diff198_33 diff231_33

theorem diff132_132 : block test 132 vals132 = some vals264 :=
  joinBlock 66 66 vals132 vals198 vals264 diff132_66 diff198_66

theorem diff0_264 : block test 264 vals0 = some vals264 :=
  joinBlock 132 132 vals0 vals132 vals264 diff0_132 diff132_132

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals280 : List ℕ := eval% ((block test 16 vals264).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff264_16 : block test 16 vals264 = some vals280 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals297 : List ℕ := eval% ((block test 17 vals280).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff280_17 : block test 17 vals280 = some vals297 := by decide +kernel

theorem diff264_33 : block test 33 vals264 = some vals297 :=
  joinBlock 16 17 vals264 vals280 vals297 diff264_16 diff280_17

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals313 : List ℕ := eval% ((block test 16 vals297).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff297_16 : block test 16 vals297 = some vals313 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals330 : List ℕ := eval% ((block test 17 vals313).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff313_17 : block test 17 vals313 = some vals330 := by decide +kernel

theorem diff297_33 : block test 33 vals297 = some vals330 :=
  joinBlock 16 17 vals297 vals313 vals330 diff297_16 diff313_17

theorem diff264_66 : block test 66 vals264 = some vals330 :=
  joinBlock 33 33 vals264 vals297 vals330 diff264_33 diff297_33

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals346 : List ℕ := eval% ((block test 16 vals330).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff330_16 : block test 16 vals330 = some vals346 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals363 : List ℕ := eval% ((block test 17 vals346).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff346_17 : block test 17 vals346 = some vals363 := by decide +kernel

theorem diff330_33 : block test 33 vals330 = some vals363 :=
  joinBlock 16 17 vals330 vals346 vals363 diff330_16 diff346_17

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals379 : List ℕ := eval% ((block test 16 vals363).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff363_16 : block test 16 vals363 = some vals379 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals396 : List ℕ := eval% ((block test 17 vals379).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff379_17 : block test 17 vals379 = some vals396 := by decide +kernel

theorem diff363_33 : block test 33 vals363 = some vals396 :=
  joinBlock 16 17 vals363 vals379 vals396 diff363_16 diff379_17

theorem diff330_66 : block test 66 vals330 = some vals396 :=
  joinBlock 33 33 vals330 vals363 vals396 diff330_33 diff363_33

theorem diff264_132 : block test 132 vals264 = some vals396 :=
  joinBlock 66 66 vals264 vals330 vals396 diff264_66 diff330_66

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals412 : List ℕ := eval% ((block test 16 vals396).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff396_16 : block test 16 vals396 = some vals412 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals429 : List ℕ := eval% ((block test 17 vals412).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff412_17 : block test 17 vals412 = some vals429 := by decide +kernel

theorem diff396_33 : block test 33 vals396 = some vals429 :=
  joinBlock 16 17 vals396 vals412 vals429 diff396_16 diff412_17

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals445 : List ℕ := eval% ((block test 16 vals429).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff429_16 : block test 16 vals429 = some vals445 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals462 : List ℕ := eval% ((block test 17 vals445).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff445_17 : block test 17 vals445 = some vals462 := by decide +kernel

theorem diff429_33 : block test 33 vals429 = some vals462 :=
  joinBlock 16 17 vals429 vals445 vals462 diff429_16 diff445_17

theorem diff396_66 : block test 66 vals396 = some vals462 :=
  joinBlock 33 33 vals396 vals429 vals462 diff396_33 diff429_33

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals478 : List ℕ := eval% ((block test 16 vals462).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff462_16 : block test 16 vals462 = some vals478 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals495 : List ℕ := eval% ((block test 17 vals478).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff478_17 : block test 17 vals478 = some vals495 := by decide +kernel

theorem diff462_33 : block test 33 vals462 = some vals495 :=
  joinBlock 16 17 vals462 vals478 vals495 diff462_16 diff478_17

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals511 : List ℕ := eval% ((block test 16 vals495).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff495_16 : block test 16 vals495 = some vals511 := by decide +kernel

set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
def vals528 : List ℕ := eval% ((block test 17 vals511).getD [])
set_option maxRecDepth 75000 in
set_option maxHeartbeats 200000000 in
theorem diff511_17 : block test 17 vals511 = some vals528 := by decide +kernel

theorem diff495_33 : block test 33 vals495 = some vals528 :=
  joinBlock 16 17 vals495 vals511 vals528 diff495_16 diff511_17

theorem diff462_66 : block test 66 vals462 = some vals528 :=
  joinBlock 33 33 vals462 vals495 vals528 diff462_33 diff495_33

theorem diff396_132 : block test 132 vals396 = some vals528 :=
  joinBlock 66 66 vals396 vals462 vals528 diff396_66 diff462_66

theorem diff264_264 : block test 264 vals264 = some vals528 :=
  joinBlock 132 132 vals264 vals396 vals528 diff264_132 diff396_132

theorem diff0_528 : block test 528 vals0 = some vals528 :=
  joinBlock 264 264 vals0 vals264 vals528 diff0_264 diff264_264

end Tables

theorem OMA.solution : OMA.R_mo_491762_R2_H4_R1.H2 :=
  ClearedRows.all_rows Tables.good130_529 Tables.diff0_528 ReverseBand.low0_130
