import OMAReductions.R_mo_491762_R2_H4_R1
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.Zify
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The cap on e forces 66 ≤ T ≤ 390. Compute each polynomial from its
six moments, reflect about degree 2 n, then keep the lowest 240
coefficients in base 2^4800. The two products are compared in this
base with a guard bit, and each interval of rows is checked by the kernel.

Credit: @ywb10150011 for the forward moment recurrence, radix lemmas,
digit-product bound and guard-bit argument. Adapted from the forward band.
Source: https://github.com/lefttosolve2/open-math-agents/pull/257831
Source: https://github.com/ywb10150011/open-math-agents/blob/7b017ee28169712dbf2b7859a2d6ef1cabfaf315/proofs/mo-491762.R2.H3.lean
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
-- the first 240 reversed entries, padded at the right for small n.
def encode (n : ℕ) :=
  radix 4800 (((rows n (2*n)).reverse ++ List.replicate 240 0).take 240)

def compareRows (x y z : ℕ) :=
  (checkedSub (240*4800) (guardMask 4800 240) (x*z) (y*y)).isSome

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

private lemma row_as_int (n j : ℕ) : (natRow n j : ℤ) = (a n).coeff j := by
  rw [row_coefficient]
  simp [natRow]

private lemma row_above (n j : ℕ) (h : 2*n < j) : natRow n j = 0 := by
  unfold natRow
  apply sum_eq_zero
  intro i _
  by_cases hi : n < i
  · simp [Nat.choose_eq_zero_of_lt hi]
  · simp [Nat.choose_eq_zero_of_lt (show n < j-i by omega)]

private lemma degree_bound (n : ℕ) : (a n).natDegree ≤ 2*n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [← row_as_int, row_above n j hj, Nat.cast_zero]

def revRow (n j : ℕ) : ℕ := if j ≤ 2*n then natRow n (2*n-j) else 0

private lemma rev_cast (n j : ℕ) :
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
private lemma rev_rows (n : ℕ) :
    ((rows n (2*n)).reverse ++ List.replicate 240 0).take 240 =
    (List.range 240).map (revRow n) := by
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

private lemma encode_spec (n : ℕ) :
    (digitsPoly 239 (revRow n)).eval (2^4800) = encode n := by
  rw [encode, rev_rows, radix_map_range, digitsPoly_eval]

-- A uniform coefficient bound, before multiplying the two rows.
private abbrev limit : ℕ := 783 * ((2^391)^2 * (2^391)^2 * 2^782)

private lemma bound (n j : ℕ) (hn : n ≤ 391) : revRow n j ≤ limit := by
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
private lemma packed_product (n t e : ℕ) (hn : n ≤ 391) (ht : t ≤ 391)
    (he : e < 240) (he' : e ≤ 2*n+2*t) :
    (lane (2^4800) e (encode n * encode t) : ℤ) =
      (a n * a t).coeff (2*n+2*t-e) := by
  have high : 240*(limit*limit) < 2^4800 := by decide +kernel
  have h := digit_product (2^4800) e limit limit
    (digitsPoly 239 (revRow n)) (digitsPoly 239 (revRow t))
    (by intro k hk; rw [digitsPoly_coeff _ _ _ (by omega)]; exact bound _ _ hn)
    (by intro k hk; rw [digitsPoly_coeff _ _ _ (by omega)]; exact bound _ _ ht)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (show e+1 ≤ 240 by omega)) high)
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

private lemma single (n e : ℕ) (hn : n < 390) (he : e < 240)
    (ht : e ≤ 4*(n+1)) (h : compareRows (encode n) (encode (n+1)) (encode (n+2)) = true) :
    0 ≤ (a n * a (n+2) - a (n+1)^2).coeff (4*(n+1)-e) := by
  unfold compareRows at h
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp h
  have hg := checkedSub_sound 4800 240 _ _ z e (by decide) he hz
  rw [packed_product n (n+2) e (by omega) (by omega) he (by omega),
    packed_product (n+1) (n+1) e (by omega) (by omega) he (by omega),
    show 2*n+2*(n+2) = 4*(n+1) by omega,
    show 2*(n+1)+2*(n+1) = 4*(n+1) by omega] at hg
  rw [sq, coeff_sub, ← hg]
  exact Int.natCast_nonneg _

def Covered (s len : ℕ) : Prop :=
  ∀ n e : ℕ, s ≤ n → n < s+len → n < 390 → e < 240 → e ≤ 4*(n+1) →
    0 ≤ (a n * a (n+2) - a (n+1)^2).coeff (4*(n+1)-e)

private lemma run_sound (s len : ℕ) (h : run s len = true) : Covered s len := by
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

private lemma glue (s a b : ℕ) (l : Covered s a) (r : Covered (s+a) b) :
    Covered s (a+b) := by
  intro n e hs hl
  by_cases h : n < s+a
  · exact l n e hs h
  · exact r n e (by omega) (by omega)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_65_70 : Covered 65 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_70_75 : Covered 70 5 := by
  apply run_sound
  decide +kernel

private theorem check_65_75 : Covered 65 10 :=
  glue 65 5 5 check_65_70 check_70_75

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_75_80 : Covered 75 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_80_85 : Covered 80 5 := by
  apply run_sound
  decide +kernel

private theorem check_75_85 : Covered 75 10 :=
  glue 75 5 5 check_75_80 check_80_85

private theorem check_65_85 : Covered 65 20 :=
  glue 65 10 10 check_65_75 check_75_85

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_85_90 : Covered 85 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_90_95 : Covered 90 5 := by
  apply run_sound
  decide +kernel

private theorem check_85_95 : Covered 85 10 :=
  glue 85 5 5 check_85_90 check_90_95

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_95_100 : Covered 95 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_100_105 : Covered 100 5 := by
  apply run_sound
  decide +kernel

private theorem check_95_105 : Covered 95 10 :=
  glue 95 5 5 check_95_100 check_100_105

private theorem check_85_105 : Covered 85 20 :=
  glue 85 10 10 check_85_95 check_95_105

private theorem check_65_105 : Covered 65 40 :=
  glue 65 20 20 check_65_85 check_85_105

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_105_110 : Covered 105 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_110_115 : Covered 110 5 := by
  apply run_sound
  decide +kernel

private theorem check_105_115 : Covered 105 10 :=
  glue 105 5 5 check_105_110 check_110_115

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_115_120 : Covered 115 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_120_125 : Covered 120 5 := by
  apply run_sound
  decide +kernel

private theorem check_115_125 : Covered 115 10 :=
  glue 115 5 5 check_115_120 check_120_125

private theorem check_105_125 : Covered 105 20 :=
  glue 105 10 10 check_105_115 check_115_125

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_125_130 : Covered 125 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_130_135 : Covered 130 5 := by
  apply run_sound
  decide +kernel

private theorem check_125_135 : Covered 125 10 :=
  glue 125 5 5 check_125_130 check_130_135

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_135_140 : Covered 135 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_140_143 : Covered 140 3 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_143_146 : Covered 143 3 := by
  apply run_sound
  decide +kernel

private theorem check_140_146 : Covered 140 6 :=
  glue 140 3 3 check_140_143 check_143_146

private theorem check_135_146 : Covered 135 11 :=
  glue 135 5 6 check_135_140 check_140_146

private theorem check_125_146 : Covered 125 21 :=
  glue 125 10 11 check_125_135 check_135_146

private theorem check_105_146 : Covered 105 41 :=
  glue 105 20 21 check_105_125 check_125_146

private theorem check_65_146 : Covered 65 81 :=
  glue 65 40 41 check_65_105 check_105_146

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_146_151 : Covered 146 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_151_156 : Covered 151 5 := by
  apply run_sound
  decide +kernel

private theorem check_146_156 : Covered 146 10 :=
  glue 146 5 5 check_146_151 check_151_156

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_156_161 : Covered 156 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_161_166 : Covered 161 5 := by
  apply run_sound
  decide +kernel

private theorem check_156_166 : Covered 156 10 :=
  glue 156 5 5 check_156_161 check_161_166

private theorem check_146_166 : Covered 146 20 :=
  glue 146 10 10 check_146_156 check_156_166

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_166_171 : Covered 166 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_171_176 : Covered 171 5 := by
  apply run_sound
  decide +kernel

private theorem check_166_176 : Covered 166 10 :=
  glue 166 5 5 check_166_171 check_171_176

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_176_181 : Covered 176 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_181_186 : Covered 181 5 := by
  apply run_sound
  decide +kernel

private theorem check_176_186 : Covered 176 10 :=
  glue 176 5 5 check_176_181 check_181_186

private theorem check_166_186 : Covered 166 20 :=
  glue 166 10 10 check_166_176 check_176_186

private theorem check_146_186 : Covered 146 40 :=
  glue 146 20 20 check_146_166 check_166_186

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_186_191 : Covered 186 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_191_196 : Covered 191 5 := by
  apply run_sound
  decide +kernel

private theorem check_186_196 : Covered 186 10 :=
  glue 186 5 5 check_186_191 check_191_196

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_196_201 : Covered 196 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_201_206 : Covered 201 5 := by
  apply run_sound
  decide +kernel

private theorem check_196_206 : Covered 196 10 :=
  glue 196 5 5 check_196_201 check_201_206

private theorem check_186_206 : Covered 186 20 :=
  glue 186 10 10 check_186_196 check_196_206

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_206_211 : Covered 206 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_211_216 : Covered 211 5 := by
  apply run_sound
  decide +kernel

private theorem check_206_216 : Covered 206 10 :=
  glue 206 5 5 check_206_211 check_211_216

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_216_221 : Covered 216 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_221_224 : Covered 221 3 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_224_227 : Covered 224 3 := by
  apply run_sound
  decide +kernel

private theorem check_221_227 : Covered 221 6 :=
  glue 221 3 3 check_221_224 check_224_227

private theorem check_216_227 : Covered 216 11 :=
  glue 216 5 6 check_216_221 check_221_227

private theorem check_206_227 : Covered 206 21 :=
  glue 206 10 11 check_206_216 check_216_227

private theorem check_186_227 : Covered 186 41 :=
  glue 186 20 21 check_186_206 check_206_227

private theorem check_146_227 : Covered 146 81 :=
  glue 146 40 41 check_146_186 check_186_227

private theorem check_65_227 : Covered 65 162 :=
  glue 65 81 81 check_65_146 check_146_227

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_227_232 : Covered 227 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_232_237 : Covered 232 5 := by
  apply run_sound
  decide +kernel

private theorem check_227_237 : Covered 227 10 :=
  glue 227 5 5 check_227_232 check_232_237

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_237_242 : Covered 237 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_242_247 : Covered 242 5 := by
  apply run_sound
  decide +kernel

private theorem check_237_247 : Covered 237 10 :=
  glue 237 5 5 check_237_242 check_242_247

private theorem check_227_247 : Covered 227 20 :=
  glue 227 10 10 check_227_237 check_237_247

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_247_252 : Covered 247 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_252_257 : Covered 252 5 := by
  apply run_sound
  decide +kernel

private theorem check_247_257 : Covered 247 10 :=
  glue 247 5 5 check_247_252 check_252_257

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_257_262 : Covered 257 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_262_267 : Covered 262 5 := by
  apply run_sound
  decide +kernel

private theorem check_257_267 : Covered 257 10 :=
  glue 257 5 5 check_257_262 check_262_267

private theorem check_247_267 : Covered 247 20 :=
  glue 247 10 10 check_247_257 check_257_267

private theorem check_227_267 : Covered 227 40 :=
  glue 227 20 20 check_227_247 check_247_267

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_267_272 : Covered 267 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_272_277 : Covered 272 5 := by
  apply run_sound
  decide +kernel

private theorem check_267_277 : Covered 267 10 :=
  glue 267 5 5 check_267_272 check_272_277

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_277_282 : Covered 277 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_282_287 : Covered 282 5 := by
  apply run_sound
  decide +kernel

private theorem check_277_287 : Covered 277 10 :=
  glue 277 5 5 check_277_282 check_282_287

private theorem check_267_287 : Covered 267 20 :=
  glue 267 10 10 check_267_277 check_277_287

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_287_292 : Covered 287 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_292_297 : Covered 292 5 := by
  apply run_sound
  decide +kernel

private theorem check_287_297 : Covered 287 10 :=
  glue 287 5 5 check_287_292 check_292_297

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_297_302 : Covered 297 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_302_305 : Covered 302 3 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_305_308 : Covered 305 3 := by
  apply run_sound
  decide +kernel

private theorem check_302_308 : Covered 302 6 :=
  glue 302 3 3 check_302_305 check_305_308

private theorem check_297_308 : Covered 297 11 :=
  glue 297 5 6 check_297_302 check_302_308

private theorem check_287_308 : Covered 287 21 :=
  glue 287 10 11 check_287_297 check_297_308

private theorem check_267_308 : Covered 267 41 :=
  glue 267 20 21 check_267_287 check_287_308

private theorem check_227_308 : Covered 227 81 :=
  glue 227 40 41 check_227_267 check_267_308

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_308_313 : Covered 308 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_313_318 : Covered 313 5 := by
  apply run_sound
  decide +kernel

private theorem check_308_318 : Covered 308 10 :=
  glue 308 5 5 check_308_313 check_313_318

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_318_323 : Covered 318 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_323_328 : Covered 323 5 := by
  apply run_sound
  decide +kernel

private theorem check_318_328 : Covered 318 10 :=
  glue 318 5 5 check_318_323 check_323_328

private theorem check_308_328 : Covered 308 20 :=
  glue 308 10 10 check_308_318 check_318_328

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_328_333 : Covered 328 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_333_338 : Covered 333 5 := by
  apply run_sound
  decide +kernel

private theorem check_328_338 : Covered 328 10 :=
  glue 328 5 5 check_328_333 check_333_338

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_338_343 : Covered 338 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_343_346 : Covered 343 3 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_346_349 : Covered 346 3 := by
  apply run_sound
  decide +kernel

private theorem check_343_349 : Covered 343 6 :=
  glue 343 3 3 check_343_346 check_346_349

private theorem check_338_349 : Covered 338 11 :=
  glue 338 5 6 check_338_343 check_343_349

private theorem check_328_349 : Covered 328 21 :=
  glue 328 10 11 check_328_338 check_338_349

private theorem check_308_349 : Covered 308 41 :=
  glue 308 20 21 check_308_328 check_328_349

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_349_354 : Covered 349 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_354_359 : Covered 354 5 := by
  apply run_sound
  decide +kernel

private theorem check_349_359 : Covered 349 10 :=
  glue 349 5 5 check_349_354 check_354_359

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_359_364 : Covered 359 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_364_369 : Covered 364 5 := by
  apply run_sound
  decide +kernel

private theorem check_359_369 : Covered 359 10 :=
  glue 359 5 5 check_359_364 check_364_369

private theorem check_349_369 : Covered 349 20 :=
  glue 349 10 10 check_349_359 check_359_369

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_369_374 : Covered 369 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_374_379 : Covered 374 5 := by
  apply run_sound
  decide +kernel

private theorem check_369_379 : Covered 369 10 :=
  glue 369 5 5 check_369_374 check_374_379

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_379_384 : Covered 379 5 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_384_387 : Covered 384 3 := by
  apply run_sound
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
private theorem check_387_390 : Covered 387 3 := by
  apply run_sound
  decide +kernel

private theorem check_384_390 : Covered 384 6 :=
  glue 384 3 3 check_384_387 check_387_390

private theorem check_379_390 : Covered 379 11 :=
  glue 379 5 6 check_379_384 check_384_390

private theorem check_369_390 : Covered 369 21 :=
  glue 369 10 11 check_369_379 check_379_390

private theorem check_349_390 : Covered 349 41 :=
  glue 349 20 21 check_349_369 check_369_390

private theorem check_308_390 : Covered 308 82 :=
  glue 308 41 41 check_308_349 check_349_390

private theorem check_227_390 : Covered 227 163 :=
  glue 227 81 82 check_227_308 check_308_390

private theorem check_65_390 : Covered 65 325 :=
  glue 65 162 163 check_65_227 check_227_390

-- Because e < 2*T the product e*(4*T-e) increases with e.
lemma restrict_T (T e : ℕ) (h : 131 ≤ e) (ht : e < 2*T)
    (hcap : e*(4*T-e) < 480*T) : 66 ≤ T ∧ T ≤ 390 := by
  have hle : e ≤ 4*T := by omega
  zify [hle] at hcap
  have prod : (0:ℤ) ≤ ((e:ℤ)-131) * (4*(T:ℤ)-(e:ℤ)-131) :=
    mul_nonneg (by omega) (by omega)
  constructor
  · omega
  · by_contra! hlarge
    have : (391 : ℤ) ≤ T := by omega
    nlinarith

end ReverseBand

theorem OMA.solution : OMA.R_mo_491762_R2_H4_R1.H3 := by
  intro T e hT he he' half cap
  obtain ⟨low,high⟩ := ReverseBand.restrict_T T e he half cap
  have h := ReverseBand.check_65_390 (T-1) e (by omega) (by omega)
    (by omega) (by omega) (by omega)
  rw [show T-1+2 = T+1 by omega, show T-1+1 = T by omega] at h
  exact h
