import OMAStatements.S_oeis_a164735
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# A164735: Number of n-digit cycles of length 3 under the base-10 Kaprekar map

Proves both Chai Wah Wu's order-23 linear recurrence (for `n > 25`) and rational generating
function for `A164735(n)`, the number of `n`-digit cycles of exact length 3 under the base-10
Kaprekar map `A151949`.

## Overview
1. Every `n`-digit Kaprekar cycle of length 3 corresponds bijectively to a cycle of length 3 of
   valid digit-difference 9-tuples `DiffCount` under the induced map `nextT`.
2. Every length-3 cycle of `nextT` belongs to one of two disjoint parametric families:
   - Family A (`m9 = 0`, `c9 = 0`, `(hi, lo)` cycling through `(6, 1) -> (8, 1) -> (8, 3)`),
     enumerated by `solSet [2, 2, 2] (n - 8)` with generating function `X^8 / (1 - X^2)^3`.
   - Family B (`c9 >= 1`, `(hi, lo) = (9, 1)` at all 3 steps, `c8 = c6 = c4 = c2 = m9`, and
     `(c7, c5, c1)` cyclically permuted and not all equal), enumerated by
     `solSet [2, 2, 2, 2, 6, 9] (n - 10)` with generating function
     `X^10 / ((1 - X^2)^4 * (1 - X^6) * (1 - X^9))`.
3. Summing the two generating functions yields the exact `PowerSeries ℤ` identity with denominator
   `D_wu = (1 - X^2)^4 * (1 - X^6) * (1 - X^9)`, from which the linear recurrence follows directly.
-/

namespace OMA.P_oeis_a164735

open OMA.S_oeis_a164735 PowerSeries

/-! ## Section 1: PowerSeries helpers, linear Diophantine counting sets, and G.f. / recurrence -/

private theorem coeff_mul_X_eq (f : PowerSeries ℤ) (n : ℕ) :
    coeff n (f * X) = if 1 ≤ n then coeff (n - 1) f else 0 := by
  cases n with
  | zero => simp [mul_comm]
  | succ m => rw [mul_comm, coeff_succ_X_mul]; simp

private theorem coeff_mul_X_pow_eq (f : PowerSeries ℤ) (k n : ℕ) :
    coeff n (f * X ^ k) = if k ≤ n then coeff (n - k) f else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero =>
      rw [pow_succ, ← mul_assoc, coeff_mul_X_eq]
      simp
    | succ m =>
      rw [pow_succ, ← mul_assoc, coeff_mul_X_eq]
      simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte,
        Nat.add_sub_cancel, ih m, add_le_add_iff_right, Nat.add_sub_add_right]

private theorem mk_mul_one_sub_X_pow (f : ℕ → ℤ) (k : ℕ) :
    mk f * (1 - X ^ k) = mk fun n => if k ≤ n then f n - f (n - k) else f n := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mk, coeff_mk, coeff_mul_X_pow_eq, coeff_mk]
  split_ifs <;> ring

private def solSet : List ℕ → ℕ → Finset (List ℕ)
  | [], n => if n = 0 then {[]} else ∅
  | w :: ws, n =>
    (Finset.range (n + 1)).biUnion fun k =>
      if k * w ≤ n then (solSet ws (n - k * w)).image (k :: ·) else ∅

private theorem mem_solSet {ws : List ℕ} (hws : ∀ w ∈ ws, 1 ≤ w) {n : ℕ} {l : List ℕ} :
    l ∈ solSet ws n ↔ l.length = ws.length ∧ (List.zipWith (· * ·) l ws).sum = n := by
  induction ws generalizing n l with
  | nil =>
    simp only [solSet, List.length_nil, List.zipWith_nil_right, List.sum_nil]
    split_ifs with h
    · subst h; simp [List.length_eq_zero_iff]
    · simp only [Finset.notMem_empty, false_iff, not_and]
      intro hl
      obtain rfl : l = [] := List.length_eq_zero_iff.mp hl
      exact fun h' => h h'.symm
  | cons w ws ih =>
    have hw : 1 ≤ w := hws w (by simp)
    have hws' : ∀ x ∈ ws, 1 ≤ x := fun x hx => hws x (by simp [hx])
    cases l with
    | nil =>
      simp only [solSet, Finset.mem_biUnion, Finset.mem_range, List.length_nil, List.length_cons]
      constructor
      · rintro ⟨k, _, hk⟩; split_ifs at hk <;> simp at hk
      · rintro ⟨h, _⟩; simp at h
    | cons k xs =>
      simp only [solSet, Finset.mem_biUnion, Finset.mem_range, List.length_cons,
        List.zipWith_cons_cons, List.sum_cons]
      constructor
      · rintro ⟨k', _, hmem⟩
        split_ifs at hmem with hk'
        · rw [Finset.mem_image] at hmem
          rcases hmem with ⟨xs', hxs', heq⟩
          injection heq with hk hxs
          subst hk; subst hxs
          rw [ih hws'] at hxs'
          exact ⟨congrArg Nat.succ hxs'.1, by omega⟩
        · simp at hmem
      · rintro ⟨hlen, hsum⟩
        have hkw : k * w ≤ n := by omega
        have hkw1 : k ≤ k * w := Nat.le_mul_of_pos_right k hw
        have hk_le : k ≤ n := by omega
        have hsub : (List.zipWith (· * ·) xs ws).sum = n - k * w := by omega
        have hxs : xs ∈ solSet ws (n - k * w) := (ih hws').mpr ⟨Nat.succ.inj hlen, hsub⟩
        refine ⟨k, Nat.lt_succ_of_le hk_le, ?_⟩
        rw [if_pos hkw, Finset.mem_image]
        exact ⟨xs, hxs, rfl⟩

private theorem solSet_card_rec (w : ℕ) (hw : 1 ≤ w) (ws : List ℕ) (hws : ∀ x ∈ ws, 1 ≤ x) (n : ℕ) :
    ((solSet (w :: ws) n).card : ℤ) =
      ((solSet ws n).card : ℤ) +
        (if w ≤ n then ((solSet (w :: ws) (n - w)).card : ℤ) else 0) := by
  have hall : ∀ x ∈ w :: ws, 1 ≤ x := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx <;> [exact hw; exact hws x hx]
  have h0 : (solSet ws n).image (0 :: ·) =
      (solSet (w :: ws) n).filter (fun l => l.head? = some 0) := by
    ext l
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨xs, hxs, rfl⟩
      rw [mem_solSet hws] at hxs
      refine ⟨(mem_solSet hall).mpr ⟨by simp [hxs.1], by simp [hxs.2]⟩, rfl⟩
    · rintro ⟨hl, hhd⟩
      cases l with
      | nil => simp at hhd
      | cons k xs =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        rw [mem_solSet hall] at hl
        refine ⟨xs, (mem_solSet hws).mpr ⟨by simpa using hl.1, by simpa using hl.2⟩, rfl⟩
  have h0_card : ((solSet (w :: ws) n).filter (fun l => l.head? = some 0)).card =
      (solSet ws n).card := by
    rw [← h0, Finset.card_image_of_injective _ (fun a b h => by injection h)]
  have hpos : (solSet (w :: ws) n).filter (fun l => l.head? ≠ some 0) =
      if w ≤ n then (solSet (w :: ws) (n - w)).image (fun l => match l with
        | [] => []
        | k :: xs => (k + 1) :: xs) else ∅ := by
    ext l
    split_ifs with hwn
    · simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hl, hne⟩
        cases l with
        | nil => rw [mem_solSet hall] at hl; simp at hl
        | cons k xs =>
          cases k with
          | zero => exact absurd rfl hne
          | succ k' =>
            rw [mem_solSet hall] at hl
            simp only [List.length_cons, List.zipWith_cons_cons, List.sum_cons,
              Nat.succ_mul] at hl
            refine ⟨k' :: xs, (mem_solSet hall).mpr ⟨by simp; omega, ?_⟩, rfl⟩
            simp only [List.zipWith_cons_cons, List.sum_cons]
            omega
      · rintro ⟨l', hl', rfl⟩
        cases l' with
        | nil => rw [mem_solSet hall] at hl'; simp at hl'
        | cons k' xs =>
          rw [mem_solSet hall] at hl'
          simp only [List.length_cons, List.zipWith_cons_cons, List.sum_cons] at hl'
          refine ⟨(mem_solSet hall).mpr ⟨by simp; omega, ?_⟩, by simp⟩
          simp only [List.zipWith_cons_cons, List.sum_cons, Nat.succ_mul]
          omega
    · simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
      intro hl
      cases l with
      | nil => rw [mem_solSet hall] at hl; simp at hl
      | cons k xs =>
        rw [mem_solSet hall] at hl
        simp only [List.zipWith_cons_cons, List.sum_cons] at hl
        cases k with
        | zero => rfl
        | succ k' =>
          have : (k' + 1) * w ≥ w := by nlinarith
          omega
  have hpos_card : ((solSet (w :: ws) n).filter (fun l => l.head? ≠ some 0)).card =
      if w ≤ n then (solSet (w :: ws) (n - w)).card else 0 := by
    rw [hpos]
    split_ifs with hwn
    · apply Finset.card_image_of_injOn
      intro a ha b hb hab
      rw [Finset.mem_coe] at ha hb
      cases a with
      | nil => rw [mem_solSet hall] at ha; simp at ha
      | cons ka xa =>
        cases b with
        | nil => rw [mem_solSet hall] at hb; simp at hb
        | cons kb xb =>
          simp only at hab
          injection hab with hk hx
          have : ka = kb := by omega
          subst this; subst hx; rfl
    · simp
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := solSet (w :: ws) n) (p := fun l => l.head? = some 0)
  rw [h0_card, hpos_card] at hsplit
  split_ifs at hsplit ⊢ <;> omega

private theorem mk_solSet (ws : List ℕ) (hws : ∀ w ∈ ws, 1 ≤ w) (b : ℕ) :
    mk (fun n => if b ≤ n then ((solSet ws (n - b)).card : ℤ) else 0) *
      (ws.map fun w => (1 - X ^ w : PowerSeries ℤ)).prod = X ^ b := by
  induction ws with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one]
    ext n
    rw [coeff_mk, coeff_X_pow]
    split_ifs with h1 h2
    · subst h2; simp [solSet]
    · have : n - b ≠ 0 := by omega
      simp [solSet, this]
    · omega
    · rfl
  | cons w ws ih =>
    have hw : 1 ≤ w := hws w (by simp)
    have hws' : ∀ x ∈ ws, 1 ≤ x := fun x hx => hws x (by simp [hx])
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, mk_mul_one_sub_X_pow]
    have hfun : (fun n => if w ≤ n then
        (if b ≤ n then ((solSet (w :: ws) (n - b)).card : ℤ) else 0) -
        (if b ≤ n - w then ((solSet (w :: ws) (n - w - b)).card : ℤ) else 0)
        else (if b ≤ n then ((solSet (w :: ws) (n - b)).card : ℤ) else 0)) =
      (fun n => if b ≤ n then ((solSet ws (n - b)).card : ℤ) else 0) := by
      funext n
      by_cases hbn : b ≤ n
      · have hrec := solSet_card_rec w hw ws hws' (n - b)
        by_cases hwn : w ≤ n
        · by_cases hbw : b ≤ n - w
          · have hsub : w ≤ n - b := by omega
            have heq : n - b - w = n - w - b := by omega
            simp only [hwn, hbn, hbw, ↓reduceIte, hsub, heq] at hrec ⊢
            omega
          · have hsub : ¬ (w ≤ n - b) := by omega
            simp only [hwn, hbn, hbw, ↓reduceIte, hsub] at hrec ⊢
            omega
        · have hsub : ¬ (w ≤ n - b) := by omega
          simp only [hwn, hbn, ↓reduceIte, hsub] at hrec ⊢
          omega
      · have hbw : ¬ (b ≤ n - w) := by omega
        simp [hbn, hbw]
    rw [hfun]
    exact ih hws'

private def aFamA (n : ℕ) : ℕ :=
  if 8 ≤ n then (solSet [2, 2, 2] (n - 8)).card else 0

private def aFamB (n : ℕ) : ℕ :=
  if 10 ≤ n then (solSet [2, 2, 2, 2, 6, 9] (n - 10)).card else 0

private def aTotal (n : ℕ) : ℕ := aFamA n + aFamB n

private noncomputable def D_wu : PowerSeries ℤ :=
  (X - 1) ^ 6 * (X + 1) ^ 5 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) ^ 2 * (X ^ 6 + X ^ 3 + 1)

private noncomputable def N_wu : PowerSeries ℤ :=
  X * (-X ^ 24 + X ^ 22 + X ^ 18 - X ^ 16 + X ^ 15 - X ^ 13 + X ^ 7)

private theorem D_wu_eq :
    D_wu = (1 - X ^ 2) ^ 4 * (1 - X ^ 6) * (1 - X ^ 9) := by
  unfold D_wu
  ring

private theorem aTotal_gf : mk (fun n => (aTotal n : ℤ)) * D_wu = N_wu := by
  have hA := mk_solSet [2, 2, 2] (by decide) 8
  have hB := mk_solSet [2, 2, 2, 2, 6, 9] (by decide) 10
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hA hB
  have hsum : mk (fun n => (aTotal n : ℤ)) =
      mk (fun n => if 8 ≤ n then ((solSet [2, 2, 2] (n - 8)).card : ℤ) else 0) +
      mk (fun n => if 10 ≤ n then ((solSet [2, 2, 2, 2, 6, 9] (n - 10)).card : ℤ) else 0) := by
    ext n
    simp only [map_add, coeff_mk, aTotal, aFamA, aFamB, Nat.cast_add]
    split_ifs <;> simp
  rw [hsum, add_mul, D_wu_eq]
  have hA' : mk (fun n => if 8 ≤ n then ((solSet [2, 2, 2] (n - 8)).card : ℤ) else 0) *
      ((1 - X ^ 2) ^ 4 * (1 - X ^ 6) * (1 - X ^ 9)) =
      X ^ 8 * ((1 - X ^ 2) * (1 - X ^ 6) * (1 - X ^ 9)) := by
    calc mk (fun n => if 8 ≤ n then ((solSet [2, 2, 2] (n - 8)).card : ℤ) else 0) *
          ((1 - X ^ 2) ^ 4 * (1 - X ^ 6) * (1 - X ^ 9))
        = (mk (fun n => if 8 ≤ n then ((solSet [2, 2, 2] (n - 8)).card : ℤ) else 0) *
          ((1 - X ^ 2) * ((1 - X ^ 2) * (1 - X ^ 2)))) *
          ((1 - X ^ 2) * (1 - X ^ 6) * (1 - X ^ 9)) := by ring
      _ = X ^ 8 * ((1 - X ^ 2) * (1 - X ^ 6) * (1 - X ^ 9)) := by rw [hA]
  have hB' : mk (fun n => if 10 ≤ n then ((solSet [2, 2, 2, 2, 6, 9] (n - 10)).card : ℤ) else 0) *
      ((1 - X ^ 2) ^ 4 * (1 - X ^ 6) * (1 - X ^ 9)) = X ^ 10 := by
    calc mk (fun n => if 10 ≤ n then ((solSet [2, 2, 2, 2, 6, 9] (n - 10)).card : ℤ) else 0) *
          ((1 - X ^ 2) ^ 4 * (1 - X ^ 6) * (1 - X ^ 9))
        = mk (fun n => if 10 ≤ n then ((solSet [2, 2, 2, 2, 6, 9] (n - 10)).card : ℤ) else 0) *
          ((1 - X ^ 2) * ((1 - X ^ 2) * ((1 - X ^ 2) * ((1 - X ^ 2) * ((1 - X ^ 6) * (1 - X ^ 9)))))) := by ring
      _ = X ^ 10 := hB
  rw [hA', hB']
  unfold N_wu
  ring

private theorem coeff_X_pow_lt (k n : ℕ) (hk : k < n) :
    coeff n (X ^ k : PowerSeries ℤ) = 0 := by
  rw [coeff_X_pow, if_neg (by omega)]

private theorem recur_of_gf (f : ℕ → ℤ) (hgf : mk f * D_wu = N_wu) :
    ∀ n : ℕ, 25 < n →
      f n =
        4 * f (n - 2) - 6 * f (n - 4) + 5 * f (n - 6) - 5 * f (n - 8) + f (n - 9) +
        6 * f (n - 10) - 4 * f (n - 11) - 4 * f (n - 12) + 6 * f (n - 13) + f (n - 14) -
        5 * f (n - 15) + 5 * f (n - 17) - 6 * f (n - 19) + 4 * f (n - 21) - f (n - 23) := by
  intro n hn
  have hD_exp : D_wu =
      1 - C 4 * X ^ 2 + C 6 * X ^ 4 - C 5 * X ^ 6 + C 5 * X ^ 8 - X ^ 9 -
      C 6 * X ^ 10 + C 4 * X ^ 11 + C 4 * X ^ 12 - C 6 * X ^ 13 - X ^ 14 +
      C 5 * X ^ 15 - C 5 * X ^ 17 + C 6 * X ^ 19 - C 4 * X ^ 21 + X ^ 23 := by
    rw [D_wu_eq]
    simp only [map_ofNat]
    ring
  have hN_zero : coeff n N_wu = 0 := by
    have hN_exp : N_wu =
        -X ^ 25 + X ^ 23 + X ^ 19 - X ^ 17 + X ^ 16 - X ^ 14 + X ^ 8 := by
      unfold N_wu; ring
    rw [hN_exp]
    simp only [map_add, map_sub, map_neg,
      coeff_X_pow_lt 25 n (by omega), coeff_X_pow_lt 23 n (by omega),
      coeff_X_pow_lt 19 n (by omega), coeff_X_pow_lt 17 n (by omega),
      coeff_X_pow_lt 16 n (by omega), coeff_X_pow_lt 14 n (by omega),
      coeff_X_pow_lt 8 n (by omega)]
    ring
  have hcoeff := congrArg (coeff n) hgf
  rw [hN_zero, hD_exp] at hcoeff
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub] at hcoeff
  have hc (c : ℤ) (k : ℕ) (hk : k ≤ n) :
      coeff n (mk f * C c * X ^ k) = c * f (n - k) := by
    rw [coeff_mul_X_pow_eq, if_pos hk, mul_comm (mk f), coeff_C_mul, coeff_mk]
  have hc1 (k : ℕ) (hk : k ≤ n) :
      coeff n (mk f * X ^ k) = f (n - k) := by
    rw [coeff_mul_X_pow_eq, if_pos hk, coeff_mk]
  rw [coeff_mk,
    hc 4 2 (by omega), hc 6 4 (by omega), hc 5 6 (by omega), hc 5 8 (by omega),
    hc1 9 (by omega), hc 6 10 (by omega), hc 4 11 (by omega), hc 4 12 (by omega),
    hc 6 13 (by omega), hc1 14 (by omega), hc 5 15 (by omega), hc 5 17 (by omega),
    hc 6 19 (by omega), hc 4 21 (by omega), hc1 23 (by omega)] at hcoeff
  linarith

/-! ## Section 2: Base-10 Kaprekar digits, DC, and exact transition map -/

private structure DC where
  c9 : ℕ
  c8 : ℕ
  c7 : ℕ
  c6 : ℕ
  c5 : ℕ
  c4 : ℕ
  c3 : ℕ
  c2 : ℕ
  c1 : ℕ
  m9 : ℕ
  deriving DecidableEq

namespace DC

private def r (p : DC) : ℕ :=
  p.c9 + p.c8 + p.c7 + p.c6 + p.c5 + p.c4 + p.c3 + p.c2 + p.c1

private def len (p : DC) : ℕ := 2 * p.r + p.m9

private def valid (p : DC) : Prop :=
  1 ≤ p.r ∧ (p.r = 1 → p.c1 = 0)

private def A8 (p : DC) : ℕ := p.c8 + p.c1
private def A7 (p : DC) : ℕ := p.c7 + p.c2
private def A6 (p : DC) : ℕ := p.c6 + p.c3
private def A5 (p : DC) : ℕ := p.c5 + p.c4

private def hi (p : DC) : ℕ :=
  if p.c9 > 0 then 9
  else if p.c8 > 0 then 8
  else if p.c7 > 0 then 7
  else if p.c6 > 0 then 6
  else if p.c5 > 0 then 5
  else if p.c4 > 0 then 4
  else if p.c3 > 0 then 3
  else if p.c2 > 0 then 2
  else 1

private def lo (p : DC) : ℕ :=
  if p.c1 > 0 then 1
  else if p.c2 > 0 then 2
  else if p.c3 > 0 then 3
  else if p.c4 > 0 then 4
  else if p.c5 > 0 then 5
  else if p.c6 > 0 then 6
  else if p.c7 > 0 then 7
  else if p.c8 > 0 then 8
  else 9

private def pD (p : DC) : List ℕ :=
  List.replicate p.c9 9 ++ List.replicate p.c8 8 ++ List.replicate p.c7 7 ++
  List.replicate p.c6 6 ++ List.replicate p.c5 5 ++ List.replicate p.c4 4 ++
  List.replicate p.c3 3 ++ List.replicate p.c2 2 ++ List.replicate p.c1 1

private theorem posDiffs_length (p : DC) : p.pD.length = p.r := by
  simp [pD, r, Nat.add_assoc]

private theorem posDiffs_bounds (p : DC) : ∀ x ∈ p.pD, 1 ≤ x ∧ x ≤ 9 := by
  intro x hx
  simp only [pD, List.mem_append, List.mem_replicate] at hx
  rcases hx with (((((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) |
    ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega

private theorem posDiffs_count (p : DC) (v : ℕ) :
    p.pD.count v =
      if v = 9 then p.c9 else if v = 8 then p.c8 else if v = 7 then p.c7
      else if v = 6 then p.c6 else if v = 5 then p.c5 else if v = 4 then p.c4
      else if v = 3 then p.c3 else if v = 2 then p.c2 else if v = 1 then p.c1 else 0 := by
  simp only [pD, List.count_append, List.count_replicate, beq_iff_eq]
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | v <;> simp

private theorem posDiffs_head? {p : DC} (hr : 1 ≤ p.r) :
    p.pD.head? = some p.hi := by
  rcases p with ⟨c9, c8, c7, c6, c5, c4, c3, c2, c1, m9⟩
  simp only [r] at hr
  unfold pD hi
  rcases c9 with _ | c9
  · rcases c8 with _ | c8
    · rcases c7 with _ | c7
      · rcases c6 with _ | c6
        · rcases c5 with _ | c5
          · rcases c4 with _ | c4
            · rcases c3 with _ | c3
              · rcases c2 with _ | c2
                · rcases c1 with _ | c1
                  · omega
                  · simp [List.replicate_succ]
                · simp [List.replicate_succ]
              · simp [List.replicate_succ]
            · simp [List.replicate_succ]
          · simp [List.replicate_succ]
        · simp [List.replicate_succ]
      · simp [List.replicate_succ]
    · simp [List.replicate_succ]
  · simp [List.replicate_succ]

private theorem posDiffs_getLast? {p : DC} (hr : 1 ≤ p.r) :
    p.pD.getLast? = some p.lo := by
  rcases p with ⟨c9, c8, c7, c6, c5, c4, c3, c2, c1, m9⟩
  simp only [r] at hr
  unfold pD lo
  rcases c1 with _ | c1
  · rcases c2 with _ | c2
    · rcases c3 with _ | c3
      · rcases c4 with _ | c4
        · rcases c5 with _ | c5
          · rcases c6 with _ | c6
            · rcases c7 with _ | c7
              · rcases c8 with _ | c8
                · rcases c9 with _ | c9
                  · omega
                  · simp [List.replicate_succ']
                · simp [List.replicate_succ']
              · simp [List.replicate_succ']
            · simp [List.replicate_succ']
          · simp [List.replicate_succ']
        · simp [List.replicate_succ']
      · simp [List.replicate_succ']
    · simp [List.replicate_succ']
  · simp [List.replicate_succ']

end DC

private def diffDigits (d : List ℕ) (m9 : ℕ) : List ℕ :=
  match d with
  | [] => []
  | d0 :: rest =>
    ((10 - d0) :: rest.map (9 - ·)) ++
      List.replicate m9 9 ++
      (((d0 :: rest).getLast (by simp) - 1) :: (d0 :: rest).dropLast.reverse)

private theorem diffDigits_length (d : List ℕ) (hd : d ≠ []) (m9 : ℕ) :
    (diffDigits d m9).length = 2 * d.length + m9 := by
  cases d with
  | nil => exact absurd rfl hd
  | cons d0 rest =>
    simp only [diffDigits, List.length_append, List.length_cons, List.length_map,
      List.length_replicate, List.length_reverse, List.length_dropLast]
    omega

private theorem diffDigits_lt_ten (d : List ℕ) (hb : ∀ x ∈ d, 1 ≤ x ∧ x ≤ 9) (m9 : ℕ) :
    ∀ x ∈ diffDigits d m9, x < 10 := by
  cases d with
  | nil => simp [diffDigits]
  | cons d0 rest =>
    intro x hx
    simp only [diffDigits, List.mem_append, List.mem_cons, List.mem_map, List.mem_replicate,
      List.mem_reverse] at hx
    rcases hx with (((rfl | ⟨y, hy, rfl⟩) | ⟨_, rfl⟩) | (rfl | hx))
    · have := hb d0 (by simp); omega
    · have := hb y (by simp [hy]); omega
    · omega
    · have := hb _ (List.getLast_mem (show d0 :: rest ≠ [] by simp)); omega
    · have hmem : x ∈ d0 :: rest := List.dropLast_subset _ hx
      have := hb x hmem; omega

private theorem diffDigits_getLast_ne_zero (d : List ℕ) (hd : d ≠ [])
    (hb : ∀ x ∈ d, 1 ≤ x ∧ x ≤ 9) (h1 : d.length = 1 → d ≠ [1]) (m9 : ℕ) :
    (diffDigits d m9).getLast (by
      intro h
      have hlen := diffDigits_length d hd m9
      rw [h] at hlen
      cases d with
      | nil => exact hd rfl
      | cons _ _ => simp at hlen; omega) ≠ 0 := by
  cases d with
  | nil => exact absurd rfl hd
  | cons d0 rest =>
    cases rest with
    | nil =>
      have hd0_ne : d0 ≠ 1 := fun h => h1 rfl (by simp [h])
      have hd0 : 1 ≤ d0 ∧ d0 ≤ 9 := hb d0 (by simp)
      simp only [diffDigits, List.map_nil, List.getLast_singleton, List.dropLast_singleton,
        List.reverse_nil, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast_singleton]
      omega
    | cons d1 rest' =>
      have hd0 : 1 ≤ d0 ∧ d0 ≤ 9 := hb d0 (by simp)
      simp only [diffDigits, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      have hdl : (d0 :: d1 :: rest').dropLast.reverse ≠ [] := by simp
      rw [List.getLast_cons hdl, List.getLast_reverse]
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil d1 rest'), List.head_cons]
      omega

private theorem ofDigits_append_ten (l1 l2 : List ℕ) :
    Nat.ofDigits 10 (l1 ++ l2) = Nat.ofDigits 10 l1 + 10 ^ l1.length * Nat.ofDigits 10 l2 := by
  induction l1 with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, Nat.ofDigits_cons, ih, List.length_cons, pow_succ]
    ring

private theorem ofDigits_replicate_nine (m : ℕ) :
    Nat.ofDigits 10 (List.replicate m 9) + 1 = 10 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

private theorem ofDigits_map_nine_sub (l : List ℕ) (hl : ∀ d ∈ l, d ≤ 9) :
    Nat.ofDigits 10 (l.map (9 - ·)) + Nat.ofDigits 10 l + 1 = 10 ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a ≤ 9 := hl a (by simp)
    have hrec := ih (fun d hd => hl d (by simp [hd]))
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

private theorem ofDigits_diffDigits (d : List ℕ) (hd : d ≠ [])
    (hb : ∀ x ∈ d, 1 ≤ x ∧ x ≤ 9) (m9 : ℕ) :
    Nat.ofDigits 10 (diffDigits d m9) + Nat.ofDigits 10 d =
      10 ^ (d.length + m9) * Nat.ofDigits 10 d.reverse := by
  cases d with
  | nil => exact absurd rfl hd
  | cons d0 rest =>
    set k := rest.length + 1
    have hd0 : 1 ≤ d0 ∧ d0 ≤ 9 := hb d0 (by simp)
    have hrest : ∀ x ∈ rest, x ≤ 9 := fun x hx => (hb x (by simp [hx])).2
    have hlast_pos : 1 ≤ (d0 :: rest).getLast (by simp) :=
      (hb _ (List.getLast_mem (by simp))).1
    have hrev : (d0 :: rest).reverse =
        (d0 :: rest).getLast (by simp) :: (d0 :: rest).dropLast.reverse := by
      have hdl := List.dropLast_append_getLast (show (d0 :: rest) ≠ [] by simp)
      conv_lhs => rw [← hdl]
      simp [List.reverse_append]
    have hm := ofDigits_map_nine_sub rest hrest
    have hlow : Nat.ofDigits 10 ((10 - d0) :: rest.map (9 - ·)) + Nat.ofDigits 10 (d0 :: rest) =
        10 ^ k := by
      simp only [Nat.ofDigits_cons, k, pow_succ]; omega
    have hmid := ofDigits_replicate_nine m9
    have hlowlen : ((10 - d0) :: rest.map (9 - ·)).length = k := by simp [k]
    have hlmlen : (((10 - d0) :: rest.map (9 - ·)) ++ List.replicate m9 9).length = k + m9 := by
      simp [k]; omega
    unfold diffDigits
    rw [ofDigits_append_ten, ofDigits_append_ten, hlowlen, hlmlen, hrev, Nat.ofDigits_cons,
      Nat.ofDigits_cons]
    have h1 : 10 ^ k * (Nat.ofDigits 10 (List.replicate m9 9) + 1) = 10 ^ (k + m9) := by
      rw [hmid, ← pow_add]
    have h2 : (d0 :: rest).getLast (by simp) =
        ((d0 :: rest).getLast (by simp) - 1) + 1 := by omega
    calc
      Nat.ofDigits 10 ((10 - d0) :: rest.map (9 - ·)) +
          10 ^ k * Nat.ofDigits 10 (List.replicate m9 9) +
          10 ^ (k + m9) * ((d0 :: rest).getLast (by simp) - 1 +
            10 * Nat.ofDigits 10 (d0 :: rest).dropLast.reverse) +
          Nat.ofDigits 10 (d0 :: rest)
        = (Nat.ofDigits 10 ((10 - d0) :: rest.map (9 - ·)) + Nat.ofDigits 10 (d0 :: rest)) +
          10 ^ k * Nat.ofDigits 10 (List.replicate m9 9) +
          10 ^ (k + m9) * ((d0 :: rest).getLast (by simp) - 1 +
            10 * Nat.ofDigits 10 (d0 :: rest).dropLast.reverse) := by ring
      _ = 10 ^ k + 10 ^ k * Nat.ofDigits 10 (List.replicate m9 9) +
          10 ^ (k + m9) * ((d0 :: rest).getLast (by simp) - 1 +
            10 * Nat.ofDigits 10 (d0 :: rest).dropLast.reverse) := by rw [hlow]
      _ = 10 ^ k * (Nat.ofDigits 10 (List.replicate m9 9) + 1) +
          10 ^ (k + m9) * ((d0 :: rest).getLast (by simp) - 1 +
            10 * Nat.ofDigits 10 (d0 :: rest).dropLast.reverse) := by ring
      _ = 10 ^ (k + m9) + 10 ^ (k + m9) * ((d0 :: rest).getLast (by simp) - 1 +
            10 * Nat.ofDigits 10 (d0 :: rest).dropLast.reverse) := by rw [h1]
      _ = 10 ^ (k + m9) * ((((d0 :: rest).getLast (by simp) - 1) + 1) +
            10 * Nat.ofDigits 10 (d0 :: rest).dropLast.reverse) := by ring
      _ = 10 ^ (k + m9) * ((d0 :: rest).getLast (by simp) +
            10 * Nat.ofDigits 10 (d0 :: rest).dropLast.reverse) := by rw [← h2]

private def DC.kapVal (p : DC) : ℕ :=
  Nat.ofDigits 10 (diffDigits p.pD p.m9)

private theorem DC.posDiffs_ne_nil {p : DC} (hr : 1 ≤ p.r) :
    p.pD ≠ [] := by
  intro h
  have hlen := p.posDiffs_length
  rw [h, List.length_nil] at hlen
  omega

private theorem DC.digits_kapVal {p : DC} (hv : p.valid) :
    Nat.digits 10 p.kapVal = diffDigits p.pD p.m9 := by
  have hne : p.pD ≠ [] := p.posDiffs_ne_nil hv.1
  have h1 : p.pD.length = 1 → p.pD ≠ [1] := by
    intro hlen hEq
    have hr1 : p.r = 1 := by rw [← p.posDiffs_length, hlen]
    have hc1 := hv.2 hr1
    have hcnt := p.posDiffs_count 1
    rw [hEq] at hcnt
    simp [hc1] at hcnt
  exact Nat.digits_ofDigits 10 (by omega) _ (diffDigits_lt_ten _ p.posDiffs_bounds p.m9)
    (fun h => diffDigits_getLast_ne_zero _ hne p.posDiffs_bounds h1 p.m9)

private theorem DC.kapVal_pos {p : DC} (hv : p.valid) : 0 < p.kapVal := by
  have hd := p.digits_kapVal hv
  have hne : p.pD ≠ [] := p.posDiffs_ne_nil hv.1
  have hlen : (Nat.digits 10 p.kapVal).length = p.len := by
    rw [hd, diffDigits_length _ hne, p.posDiffs_length]; rfl
  rcases Nat.eq_zero_or_pos p.kapVal with h0 | hpos
  · rw [h0, Nat.digits_zero] at hlen
    simp [DC.len] at hlen
    have := hv.1; omega
  · exact hpos

private theorem DC.numDigits_kapVal {p : DC} (hv : p.valid) :
    numDigits p.kapVal = p.len := by
  have hpos := p.kapVal_pos hv
  have hd := p.digits_kapVal hv
  have hne : p.pD ≠ [] := p.posDiffs_ne_nil hv.1
  unfold numDigits
  rw [if_neg (by omega), hd, diffDigits_length _ hne, p.posDiffs_length]
  rfl

private theorem DC.kapVal_lt_pow {p : DC} (hv : p.valid) :
    p.kapVal < 10 ^ p.len := by
  have hd := p.digits_kapVal hv
  have hne : p.pD ≠ [] := p.posDiffs_ne_nil hv.1
  have hlen : (diffDigits p.pD p.m9).length = p.len := by
    rw [diffDigits_length _ hne, p.posDiffs_length]; rfl
  rw [← hlen]
  exact Nat.ofDigits_lt_base_pow_length (b := 10) (by omega) (diffDigits_lt_ten _ p.posDiffs_bounds p.m9)

private theorem diffDigits_getElem_low {d : List ℕ} (hd : d ≠ []) (m9 : ℕ) {i : ℕ}
    (hi : i < d.length) :
    (diffDigits d m9)[i]'(by rw [diffDigits_length d hd m9]; omega) =
      if i = 0 then 10 - d[0]'(by cases d <;> simp_all)
      else 9 - d[i]'hi := by
  cases d with
  | nil => exact absurd rfl hd
  | cons d0 rest =>
    unfold diffDigits
    have hlow : ((10 - d0) :: rest.map (9 - ·)).length = rest.length + 1 := by simp
    have h1 : i < (((10 - d0) :: rest.map (9 - ·)) ++ List.replicate m9 9).length := by
      simp at hi ⊢; omega
    rw [List.getElem_append_left h1, List.getElem_append_left (by simp at hi ⊢; omega)]
    cases i with
    | zero => simp
    | succ j => simp

private theorem diffDigits_getElem_mid {d : List ℕ} (hd : d ≠ []) (m9 : ℕ) {i : ℕ}
    (h1 : d.length ≤ i) (h2 : i < d.length + m9) :
    (diffDigits d m9)[i]'(by rw [diffDigits_length d hd m9]; omega) = 9 := by
  cases d with
  | nil => exact absurd rfl hd
  | cons d0 rest =>
    unfold diffDigits
    have hlt1 : i < (((10 - d0) :: rest.map (9 - ·)) ++ List.replicate m9 9).length := by
      simp at h2 ⊢; omega
    have hge1 : ((10 - d0) :: rest.map (9 - ·)).length ≤ i := by
      simp at h1 ⊢; omega
    rw [List.getElem_append_left hlt1, List.getElem_append_right hge1]
    simp

private theorem diffDigits_getElem_high {d : List ℕ} (hd : d ≠ []) (m9 : ℕ) {j : ℕ}
    (hj : j < d.length) :
    (diffDigits d m9)[d.length + m9 + (d.length - 1 - j)]'(by
      rw [diffDigits_length d hd m9]; omega) =
      if j = d.length - 1 then d[j]'hj - 1 else d[j]'hj := by
  cases d with
  | nil => exact absurd rfl hd
  | cons d0 rest =>
    unfold diffDigits
    have hpre : (((10 - d0) :: rest.map (9 - ·)) ++ List.replicate m9 9).length =
        (d0 :: rest).length + m9 := by simp; omega
    rw [List.getElem_append_right (by omega)]
    have hidx : (d0 :: rest).length + m9 + ((d0 :: rest).length - 1 - j) -
        (((10 - d0) :: rest.map (9 - ·)) ++ List.replicate m9 9).length =
        (d0 :: rest).length - 1 - j := by omega
    simp only [hidx]
    by_cases hlast : j = (d0 :: rest).length - 1
    · subst hlast
      have h0 : (d0 :: rest).length - 1 - ((d0 :: rest).length - 1) = 0 := by omega
      simp only [↓reduceIte, h0, List.getElem_cons_zero, List.getLast_eq_getElem]
    · have hne0 : (d0 :: rest).length - 1 - j = ((d0 :: rest).length - 2 - j) + 1 := by omega
      simp only [hlast, ↓reduceIte, hne0, List.getElem_cons_succ]
      rw [List.getElem_reverse]
      have hdl_len : (d0 :: rest).dropLast.length = (d0 :: rest).length - 1 := by simp
      have hidx2 : (d0 :: rest).dropLast.length - 1 - ((d0 :: rest).length - 2 - j) = j := by
        omega
      simp only [hidx2]
      rw [List.getElem_dropLast]

private theorem diffDigits_pair_sum {d : List ℕ} (hd : d ≠ [])
    (hb : ∀ x ∈ d, 1 ≤ x ∧ x ≤ 9) (m9 : ℕ) {j : ℕ} (hj : j < d.length + m9 / 2) :
    (diffDigits d m9)[j]'(by rw [diffDigits_length d hd m9]; omega) +
      (diffDigits d m9)[2 * d.length + m9 - 1 - j]'(by rw [diffDigits_length d hd m9]; omega) =
      if j < d.length then
        if d.length = 1 then 9
        else if j = 0 then 10
        else if j = d.length - 1 then 8
        else 9
      else 18 := by
  by_cases hlt : j < d.length
  · have hlow := diffDigits_getElem_low hd m9 hlt
    have hhi_idx : 2 * d.length + m9 - 1 - j = d.length + m9 + (d.length - 1 - j) := by omega
    have hhi := diffDigits_getElem_high hd m9 hlt
    simp only [hhi_idx]
    rw [hlow, hhi]
    have hdj : 1 ≤ d[j]'hlt ∧ d[j]'hlt ≤ 9 := hb _ (List.getElem_mem hlt)
    have hd0 : 1 ≤ d[0]'(by omega) ∧ d[0]'(by omega) ≤ 9 := hb _ (List.getElem_mem (by omega))
    simp only [hlt, ↓reduceIte]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte]
      split_ifs <;> omega
    · simp only [hj0, ↓reduceIte]
      split_ifs <;> omega
  · have hmid1 := diffDigits_getElem_mid hd m9 (i := j) (by omega) (by omega)
    have hmid2 := diffDigits_getElem_mid hd m9 (i := 2 * d.length + m9 - 1 - j) (by omega) (by omega)
    rw [hmid1, hmid2, if_neg hlt]

private theorem diffDigits_injective {d1 d2 : List ℕ} (hd1 : d1 ≠ []) (hd2 : d2 ≠ [])
    (hb1 : ∀ x ∈ d1, 1 ≤ x ∧ x ≤ 9) (hb2 : ∀ x ∈ d2, 1 ≤ x ∧ x ≤ 9) (m1 m2 : ℕ)
    (heq : diffDigits d1 m1 = diffDigits d2 m2) : d1 = d2 ∧ m1 = m2 := by
  have hlen : 2 * d1.length + m1 = 2 * d2.length + m2 := by
    have := congrArg List.length heq
    rw [diffDigits_length d1 hd1 m1, diffDigits_length d2 hd2 m2] at this
    exact this
  have hlen_d : d1.length = d2.length := by
    by_contra hne
    have hne' : d1.length < d2.length ∨ d2.length < d1.length := by omega
    rcases hne' with hlt | hlt
    · have hj : d1.length < d2.length + m2 / 2 := by omega
      have h1 : d1.length < d1.length + m1 / 2 := by omega
      have hs1 := diffDigits_pair_sum hd1 hb1 m1 h1
      have hs2 := diffDigits_pair_sum hd2 hb2 m2 hj
      have hget : (diffDigits d1 m1)[d1.length]'(by rw [diffDigits_length d1 hd1 m1]; omega) +
          (diffDigits d1 m1)[2 * d1.length + m1 - 1 - d1.length]'(by rw [diffDigits_length d1 hd1 m1]; omega) =
          (diffDigits d2 m2)[d1.length]'(by rw [diffDigits_length d2 hd2 m2]; omega) +
          (diffDigits d2 m2)[2 * d2.length + m2 - 1 - d1.length]'(by rw [diffDigits_length d2 hd2 m2]; omega) := by
        simp only [heq, hlen]
      rw [hs1, hs2] at hget
      simp only [lt_self_iff_false, ↓reduceIte, hlt] at hget
      split_ifs at hget <;> omega
    · have hj : d2.length < d1.length + m1 / 2 := by omega
      have h2 : d2.length < d2.length + m2 / 2 := by omega
      have hs1 := diffDigits_pair_sum hd1 hb1 m1 hj
      have hs2 := diffDigits_pair_sum hd2 hb2 m2 h2
      have hget : (diffDigits d1 m1)[d2.length]'(by rw [diffDigits_length d1 hd1 m1]; omega) +
          (diffDigits d1 m1)[2 * d1.length + m1 - 1 - d2.length]'(by rw [diffDigits_length d1 hd1 m1]; omega) =
          (diffDigits d2 m2)[d2.length]'(by rw [diffDigits_length d2 hd2 m2]; omega) +
          (diffDigits d2 m2)[2 * d2.length + m2 - 1 - d2.length]'(by rw [diffDigits_length d2 hd2 m2]; omega) := by
        simp only [heq, hlen]
      rw [hs1, hs2] at hget
      simp only [lt_self_iff_false, ↓reduceIte, hlt] at hget
      split_ifs at hget <;> omega
  have hm : m1 = m2 := by omega
  refine ⟨List.ext_getElem hlen_d fun i h1 h2 => ?_, hm⟩
  have hl1 := diffDigits_getElem_low hd1 m1 h1
  have hl2 := diffDigits_getElem_low hd2 m2 h2
  have hget : (diffDigits d1 m1)[i]'(by rw [diffDigits_length d1 hd1 m1]; omega) =
      (diffDigits d2 m2)[i]'(by rw [diffDigits_length d2 hd2 m2]; omega) := by
    simp only [heq]
  rw [hl1, hl2] at hget
  have hb1i := hb1 _ (List.getElem_mem h1)
  have hb2i := hb2 _ (List.getElem_mem h2)
  split_ifs at hget with hi0
  · subst hi0; omega
  · omega

private theorem DC.kapVal_injective {p q : DC} (hp : p.valid) (hq : q.valid)
    (heq : p.kapVal = q.kapVal) : p = q := by
  have hd : diffDigits p.pD p.m9 = diffDigits q.pD q.m9 := by
    rw [← p.digits_kapVal hp, ← q.digits_kapVal hq, heq]
  have ⟨hpd, hm⟩ := diffDigits_injective (p.posDiffs_ne_nil hp.1) (q.posDiffs_ne_nil hq.1)
    p.posDiffs_bounds q.posDiffs_bounds p.m9 q.m9 hd
  have hcnt (v : ℕ) : p.pD.count v = q.pD.count v := by rw [hpd]
  have h9 := hcnt 9; have h8 := hcnt 8; have h7 := hcnt 7; have h6 := hcnt 6
  have h5 := hcnt 5; have h4 := hcnt 4; have h3 := hcnt 3; have h2 := hcnt 2; have h1 := hcnt 1
  simp only [DC.posDiffs_count] at h9 h8 h7 h6 h5 h4 h3 h2 h1
  rcases p with ⟨p9, p8, p7, p6, p5, p4, p3, p2, p1, pm⟩
  rcases q with ⟨q9, q8, q7, q6, q5, q4, q3, q2, q1, qm⟩
  simp only at h9 h8 h7 h6 h5 h4 h3 h2 h1 hm
  subst h9 h8 h7 h6 h5 h4 h3 h2 h1 hm
  rfl

private def dLst (s : List ℕ) : List ℕ :=
  (List.range (s.length / 2)).map fun i => s[s.length - 1 - i]! - s[i]!

private def dCnt (s : List ℕ) : DC :=
  let ds := dLst s
  let c9 := ds.count 9
  let c8 := ds.count 8
  let c7 := ds.count 7
  let c6 := ds.count 6
  let c5 := ds.count 5
  let c4 := ds.count 4
  let c3 := ds.count 3
  let c2 := ds.count 2
  let c1 := ds.count 1
  let r := c9 + c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1
  ⟨c9, c8, c7, c6, c5, c4, c3, c2, c1, s.length - 2 * r⟩

private def DC.nextT (p : DC) : DC :=
  dCnt ((diffDigits p.pD p.m9).insertionSort (· ≤ ·))

private theorem ofDigits_eq_sum_range (l : List ℕ) :
    Nat.ofDigits 10 l = ∑ i ∈ Finset.range l.length, l[i]! * 10 ^ i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Nat.ofDigits_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, pow_zero, mul_one,
      pow_succ', ← mul_assoc]
    rw [Finset.mul_sum]
    have : ∀ x ∈ Finset.range l.length, 10 * (l[x]! * 10 ^ x) = l[x]! * (10 * 10 ^ x) := by
      intro x _; ring
    rw [Finset.sum_congr rfl this]
    ring

private theorem ofDigits_reverse_eq_sum_range (l : List ℕ) :
    Nat.ofDigits 10 l.reverse =
      ∑ i ∈ Finset.range l.length, l[l.length - 1 - i]! * 10 ^ i := by
  rw [ofDigits_eq_sum_range, List.length_reverse]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have h1 : i < l.reverse.length := by simpa using hi
  have h2 : l.length - 1 - i < l.length := by omega
  rw [getElem!_pos l.reverse i h1, getElem!_pos l (l.length - 1 - i) h2, List.getElem_reverse]

private theorem pairwise_ge_split_pos (l : List ℕ) (hl : List.Pairwise (· ≥ ·) l) :
    l = l.filter (fun x => decide (0 < x)) ++ l.filter (fun x => decide (x = 0)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : ∀ b ∈ t, a ≥ b := (List.pairwise_cons.mp hl).1
    have ht : List.Pairwise (· ≥ ·) t := (List.pairwise_cons.mp hl).2
    by_cases ha0 : 0 < a
    · have ha_ne : a ≠ 0 := by omega
      rw [List.filter_cons_of_pos (by simpa using ha0),
        List.filter_cons_of_neg (by simpa using ha_ne), List.cons_append]
      exact congrArg (a :: ·) (ih ht)
    · have ha_eq : a = 0 := by omega
      subst ha_eq
      have ht0 : ∀ b ∈ t, b = 0 := fun b hb => by have := ha b hb; omega
      have hf1 : t.filter (fun x => decide (0 < x)) = [] :=
        List.filter_eq_nil_iff.mpr (fun b hb => by simp [ht0 b hb])
      have hf2 : t.filter (fun x => decide (x = 0)) = t :=
        List.filter_eq_self.mpr (fun b hb => by simp [ht0 b hb])
      rw [List.filter_cons_of_neg (by simp), List.filter_cons_of_pos (by simp), hf1, hf2, List.nil_append]

private theorem DC.posDiffs_pairwise_ge (p : DC) :
    List.Pairwise (· ≥ ·) p.pD := by
  have hrep (k v : ℕ) : List.Pairwise (· ≥ ·) (List.replicate k v) :=
    List.pairwise_replicate.mpr (Or.inr (le_refl v))
  have happ {a b : List ℕ} (ha : List.Pairwise (· ≥ ·) a) (hb : List.Pairwise (· ≥ ·) b)
      (hab : ∀ x ∈ a, ∀ y ∈ b, x ≥ y) : List.Pairwise (· ≥ ·) (a ++ b) :=
    List.pairwise_append.mpr ⟨ha, hb, hab⟩
  have h98 := happ (hrep p.c9 9) (hrep p.c8 8) (by intro x hx y hy; simp only [List.mem_replicate] at hx hy; omega)
  have h97 := happ h98 (hrep p.c7 7) (by intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega)
  have h96 := happ h97 (hrep p.c6 6) (by intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega)
  have h95 := happ h96 (hrep p.c5 5) (by intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; rcases hx with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega)
  have h94 := happ h95 (hrep p.c4 4) (by intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; rcases hx with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega)
  have h93 := happ h94 (hrep p.c3 3) (by intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; rcases hx with ((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega)
  have h92 := happ h93 (hrep p.c2 2) (by intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; rcases hx with (((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega)
  exact happ h92 (hrep p.c1 1) (by intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; rcases hx with ((((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega)

private theorem ofDigits_sub_reverse_eq (s : List ℕ) (hs : List.Pairwise (· ≤ ·) s)
    (h10 : ∀ d ∈ s, d < 10) :
    Nat.ofDigits 10 s - Nat.ofDigits 10 s.reverse =
      (dCnt s).kapVal ∨ (dCnt s).r = 0 := by
  set p := dCnt s
  by_cases hr0 : p.r = 0
  · exact Or.inr hr0
  · left
    have hpos : 1 ≤ p.r := by omega
    have hne : p.pD ≠ [] := p.posDiffs_ne_nil hpos
    set ds := dLst s
    have hds_len : ds.length = s.length / 2 := by simp [ds, dLst]
    have hds_get (i : ℕ) (hi : i < s.length / 2) :
        ds[i]'(by rw [hds_len]; exact hi) = s[s.length - 1 - i]'(by omega) - s[i]'(by omega) := by
      simp only [ds, dLst, List.getElem_map, List.getElem_range]
      rw [getElem!_pos s (s.length - 1 - i) (by omega), getElem!_pos s i (by omega)]
    have hds_le9 : ∀ x ∈ ds, x ≤ 9 := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨i, hi, rfl⟩
      rw [hds_len] at hi
      rw [hds_get i hi]
      have hmem : s[s.length - 1 - i]'(by omega) ∈ s := List.getElem_mem (by omega)
      have := h10 _ hmem
      omega
    have hds_anti : List.Pairwise (· ≥ ·) ds := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [hds_len] at hi hj
      rw [hds_get i hi, hds_get j hj]
      have hs_pw := List.pairwise_iff_getElem.mp hs
      have hle1 : s[i]'(by omega) ≤ s[j]'(by omega) := hs_pw i j (by omega) (by omega) hij
      have hle2 : s[s.length - 1 - j]'(by omega) ≤ s[s.length - 1 - i]'(by omega) :=
        hs_pw (s.length - 1 - j) (s.length - 1 - i) (by omega) (by omega) (by omega)
      omega
    have hfilter : ds.filter (fun x => decide (0 < x)) = p.pD := by
      have hanti_f : List.Pairwise (· ≥ ·) (ds.filter (fun x => decide (0 < x))) := hds_anti.filter _
      have hanti_p : List.Pairwise (· ≥ ·) p.pD := p.posDiffs_pairwise_ge
      have hperm : (ds.filter (fun x => decide (0 < x))).Perm p.pD := by
        rw [List.perm_iff_count]
        intro v
        rw [p.posDiffs_count]
        have hcf : (ds.filter (fun x => decide (0 < x))).count v =
            if 0 < v then ds.count v else 0 := by
          induction ds with
          | nil => simp
          | cons a l ih =>
            by_cases ha : 0 < a
            · rw [List.filter_cons_of_pos (by simpa using ha), List.count_cons, List.count_cons, ih]
              by_cases hav : a = v
              · subst hav; simp [ha]
              · simp [hav]
            · rw [List.filter_cons_of_neg (by simpa using ha), List.count_cons, ih]
              by_cases hav : a = v
              · subst hav; simp [ha]
              · simp [hav]
        rw [hcf]
        by_cases hv : 0 < v
        · simp only [hv, ↓reduceIte]
          by_cases hv9 : v ≤ 9
          · interval_cases v <;> rfl
          · have h0 : ds.count v = 0 := List.count_eq_zero.mpr (fun h => by have := hds_le9 v h; omega)
            rw [h0]
            split_ifs <;> omega
        · have hv0 : v = 0 := by omega
          subst hv0; simp
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hanti_f hanti_p
    have hsplit_ds := pairwise_ge_split_pos ds hds_anti
    have htake : ds.take p.r = p.pD := by
      have hlen_f : (ds.filter (fun x => decide (0 < x))).length = p.r := by
        rw [hfilter, p.posDiffs_length]
      rw [← hlen_f]
      conv_lhs => arg 2; rw [hsplit_ds]
      rw [List.take_left, hfilter]
    have hr_le : p.r ≤ s.length / 2 := by
      have : (ds.filter (fun x => decide (0 < x))).length ≤ ds.length := List.length_filter_le _ _
      rw [hfilter, p.posDiffs_length, hds_len] at this
      exact this
    have hlen_p : p.len = s.length := by
      simp only [p, DC.len, dCnt, DC.r] at hr_le ⊢; omega
    have hdiff_zero (i : ℕ) (hi1 : p.r ≤ i) (hi2 : i < s.length / 2) :
        s[s.length - 1 - i]! = s[i]! := by
      have hds0 : ds[i]'(by rw [hds_len]; exact hi2) = 0 := by
        have hlen_f : (ds.filter (fun x => decide (0 < x))).length = p.r := by
          rw [hfilter, p.posDiffs_length]
        have h1 : ds[i]'(by rw [hds_len]; exact hi2) ∈ ds.filter (fun x => decide (x = 0)) := by
          have hget := congrArg (fun l => l[i]?) hsplit_ds
          rw [List.getElem?_eq_getElem (by rw [hds_len]; exact hi2),
            List.getElem?_append_right (by rw [hlen_f]; exact hi1)] at hget
          have hlt2 : i - p.r < (ds.filter (fun x => decide (x = 0))).length := by
            have := congrArg List.length hsplit_ds
            rw [List.length_append, hlen_f, hds_len] at this; omega
          rw [hlen_f, List.getElem?_eq_getElem hlt2] at hget
          rw [Option.some.inj hget]
          exact List.getElem_mem hlt2
        rw [List.mem_filter] at h1
        simpa using h1.2
      rw [hds_get i hi2] at hds0
      have hle : s[i]'(by omega) ≤ s[s.length - 1 - i]'(by omega) :=
        List.pairwise_iff_getElem.mp hs i (s.length - 1 - i) (by omega) (by omega) (by omega)
      rw [getElem!_pos s (s.length - 1 - i) (by omega), getElem!_pos s i (by omega)]
      omega
    have hmain : Nat.ofDigits 10 s + Nat.ofDigits 10 p.pD =
        Nat.ofDigits 10 s.reverse + 10 ^ (p.r + p.m9) * Nat.ofDigits 10 p.pD.reverse := by
      rw [ofDigits_eq_sum_range, ofDigits_reverse_eq_sum_range, ofDigits_eq_sum_range,
        ofDigits_reverse_eq_sum_range, p.posDiffs_length]
      have hmul : 10 ^ (p.r + p.m9) * ∑ i ∈ Finset.range p.r, p.pD[p.r - 1 - i]! * 10 ^ i =
          ∑ i ∈ Finset.range p.r, p.pD[i]! * 10 ^ (s.length - 1 - i) := by
        rw [Finset.mul_sum]
        have hrev_sum := Finset.sum_range_reflect (fun i => p.pD[i]! * 10 ^ (s.length - 1 - i)) p.r
        rw [← hrev_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        have hexp : p.r + p.m9 + i = s.length - 1 - (p.r - 1 - i) := by
          simp only [DC.len] at hlen_p; omega
        have h1 : 10 ^ (p.r + p.m9) * (p.pD[p.r - 1 - i]! * 10 ^ i) =
            p.pD[p.r - 1 - i]! * 10 ^ (p.r + p.m9 + i) := by rw [pow_add]; ring
        rw [h1, hexp]
      rw [hmul]
      have hsplit_s (f : ℕ → ℕ) :
          ∑ i ∈ Finset.range s.length, f i =
            (∑ i ∈ Finset.range p.r, f i) +
            (∑ i ∈ Finset.Ico p.r (s.length - p.r), f i) +
            (∑ i ∈ Finset.range p.r, f (s.length - 1 - i)) := by
        rw [← Finset.sum_range_add_sum_Ico f (show p.r ≤ s.length by omega)]
        have h3 : Finset.Ico p.r s.length =
            Finset.Ico p.r (s.length - p.r) ∪ Finset.Ico (s.length - p.r) s.length :=
          (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
        rw [h3, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
        have htop : ∑ i ∈ Finset.Ico (s.length - p.r) s.length, f i =
            ∑ i ∈ Finset.range p.r, f (s.length - 1 - i) := by
          apply Finset.sum_nbij (fun i => s.length - 1 - i)
          · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
          · intro i hi j hj hij
            rw [Finset.mem_coe, Finset.mem_Ico] at hi hj
            dsimp only at hij; omega
          · intro j hj
            rw [Finset.mem_coe, Finset.mem_range] at hj
            exact ⟨s.length - 1 - j, by rw [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
          · intro i hi; rw [Finset.mem_Ico] at hi; congr 1; omega
        rw [htop, add_assoc]
      rw [hsplit_s (fun i => s[i]! * 10 ^ i), hsplit_s (fun i => s[s.length - 1 - i]! * 10 ^ i)]
      have hmid_eq : ∑ i ∈ Finset.Ico p.r (s.length - p.r), s[i]! * 10 ^ i =
          ∑ i ∈ Finset.Ico p.r (s.length - p.r), s[s.length - 1 - i]! * 10 ^ i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_Ico] at hi
        by_cases hlt : i < s.length / 2
        · rw [hdiff_zero i hi.1 hlt]
        · by_cases hgt : s.length - 1 - i < s.length / 2
          · have hsym := hdiff_zero (s.length - 1 - i) (by omega) hgt
            have hinv : s.length - 1 - (s.length - 1 - i) = i := by omega
            rw [hinv] at hsym
            rw [hsym]
          · have heq : s.length - 1 - i = i := by omega
            rw [heq]
      have hlow_eq : (∑ i ∈ Finset.range p.r, s[i]! * 10 ^ i) +
          (∑ i ∈ Finset.range p.r, p.pD[i]! * 10 ^ i) =
          ∑ i ∈ Finset.range p.r, s[s.length - 1 - i]! * 10 ^ i := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        have hpd_i : p.pD[i]! = s[s.length - 1 - i]! - s[i]! := by
          rw [← htake, getElem!_pos _ _ (by rw [List.length_take_of_le (by rw [hds_len]; omega)]; exact hi),
            List.getElem_take, hds_get i (by omega),
            getElem!_pos s (s.length - 1 - i) (by omega), getElem!_pos s i (by omega)]
        have hle : s[i]! ≤ s[s.length - 1 - i]! := by
          rw [getElem!_pos s i (by omega), getElem!_pos s (s.length - 1 - i) (by omega)]
          exact List.pairwise_iff_getElem.mp hs i (s.length - 1 - i) (by omega) (by omega) (by omega)
        rw [hpd_i, ← add_mul, Nat.add_sub_cancel' hle]
      have hhi_eq : (∑ i ∈ Finset.range p.r, s[s.length - 1 - (s.length - 1 - i)]! * 10 ^ (s.length - 1 - i)) +
          (∑ i ∈ Finset.range p.r, p.pD[i]! * 10 ^ (s.length - 1 - i)) =
          ∑ i ∈ Finset.range p.r, s[s.length - 1 - i]! * 10 ^ (s.length - 1 - i) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        have hinv : s.length - 1 - (s.length - 1 - i) = i := by omega
        have hpd_i : p.pD[i]! = s[s.length - 1 - i]! - s[i]! := by
          rw [← htake, getElem!_pos _ _ (by rw [List.length_take_of_le (by rw [hds_len]; omega)]; exact hi),
            List.getElem_take, hds_get i (by omega),
            getElem!_pos s (s.length - 1 - i) (by omega), getElem!_pos s i (by omega)]
        have hle : s[i]! ≤ s[s.length - 1 - i]! := by
          rw [getElem!_pos s i (by omega), getElem!_pos s (s.length - 1 - i) (by omega)]
          exact List.pairwise_iff_getElem.mp hs i (s.length - 1 - i) (by omega) (by omega) (by omega)
        rw [hinv, hpd_i, ← add_mul, Nat.add_sub_cancel' hle]
      omega
    have hdd := ofDigits_diffDigits p.pD hne p.posDiffs_bounds p.m9
    rw [p.posDiffs_length] at hdd
    unfold DC.kapVal
    omega

private theorem kaprekar_eq_kapVal {m n : ℕ} (hnd : numDigits m = n) (hndK : numDigits (kaprekar m) = n)
    (hn : 2 ≤ n) :
    let p := dCnt ((Nat.digits 10 m).insertionSort (· ≤ ·))
    kaprekar m = p.kapVal ∧ p.valid ∧ p.len = n := by
  have hm0 : m ≠ 0 := by
    intro h0; subst h0; simp [numDigits] at hnd; omega
  set s := (Nat.digits 10 m).insertionSort (· ≤ ·)
  have hs_perm : s.Perm (Nat.digits 10 m) := List.perm_insertionSort _ _
  have hs_len : s.length = n := by
    rw [hs_perm.length_eq]; unfold numDigits at hnd; rw [if_neg hm0] at hnd; exact hnd
  have hs_sort : List.Pairwise (· ≤ ·) s := List.pairwise_insertionSort _ _
  have hs_lt : ∀ d ∈ s, d < 10 := fun d hd =>
    Nat.digits_lt_base (by omega) (hs_perm.subset hd)
  set p := dCnt s
  have hkap_eq : kaprekar m = Nat.ofDigits 10 s - Nat.ofDigits 10 s.reverse := rfl
  have hsub := ofDigits_sub_reverse_eq s hs_sort hs_lt
  have hK0 : kaprekar m ≠ 0 := by
    intro h0; rw [h0] at hndK; simp [numDigits] at hndK; omega
  have hr_pos : 1 ≤ p.r := by
    rcases hsub with heq | hr0
    · by_contra h0
      have hr0 : p.r = 0 := by omega
      have hpd : p.pD = [] := List.eq_nil_of_length_eq_zero (by rw [p.posDiffs_length, hr0])
      have hkv0 : p.kapVal = 0 := by unfold DC.kapVal; rw [hpd]; rfl
      rw [hkap_eq, heq, hkv0] at hK0
      exact hK0 rfl
    · have hds0 : ∀ i, i < s.length / 2 → s[s.length - 1 - i]! = s[i]! := by
        intro i hi
        have hds_i : (dLst s)[i]! = 0 := by
          by_contra hne0
          have hmem : (dLst s)[i]! ∈ dLst s := by
            rw [getElem!_pos _ _ (by simp [dLst]; exact hi)]
            exact List.getElem_mem _
          have hle9 : (dLst s)[i]! ≤ 9 := by
            rw [getElem!_pos _ _ (by simp [dLst]; exact hi)]
            simp only [dLst, List.getElem_map, List.getElem_range]
            have hmem_s : s[s.length - 1 - i]'(by omega) ∈ s := List.getElem_mem (by omega)
            have := hs_lt _ hmem_s
            rw [getElem!_pos s (s.length - 1 - i) (by omega)]; omega
          have hcnt_pos : 1 ≤ (dLst s).count (dLst s)[i]! :=
            List.count_pos_iff.mpr hmem
          have h1 : 1 ≤ (dLst s)[i]! := by omega
          set v := (dLst s)[i]!
          simp only [dCnt, DC.r] at hr0
          interval_cases v <;> omega
        rw [getElem!_pos _ _ (by simp [dLst]; exact hi)] at hds_i
        simp only [dLst, List.getElem_map, List.getElem_range] at hds_i
        have hle : s[i]! ≤ s[s.length - 1 - i]! := by
          rw [getElem!_pos s i (by omega), getElem!_pos s (s.length - 1 - i) (by omega)]
          exact List.pairwise_iff_getElem.mp hs_sort i (s.length - 1 - i) (by omega) (by omega) (by omega)
        omega
      have hrev : s.reverse = s := by
        apply List.ext_getElem (by simp)
        intro i h1 h2
        rw [List.getElem_reverse]
        by_cases hlt : i < s.length / 2
        · have := hds0 i hlt
          rwa [getElem!_pos s (s.length - 1 - i) (by omega), getElem!_pos s i (by omega)] at this
        · by_cases hgt : s.length - 1 - i < s.length / 2
          · have := hds0 (s.length - 1 - i) hgt
            have hinv : s.length - 1 - (s.length - 1 - i) = i := by omega
            rw [hinv, getElem!_pos s i (by omega), getElem!_pos s (s.length - 1 - i) (by omega)] at this
            exact this.symm
          · have heq : s.length - 1 - i = i := by omega
            simp only [heq]
      rw [hkap_eq, hrev, Nat.sub_self] at hK0
      exact absurd rfl hK0
  have hkap : kaprekar m = p.kapVal := by
    rcases hsub with heq | hr0
    · rw [hkap_eq, heq]
    · exact absurd hr0 (show p.r ≠ 0 by omega)
  have hr_le : 2 * p.r ≤ s.length := by
    have hsum : (dLst s).count 9 + (dLst s).count 8 +
        (dLst s).count 7 + (dLst s).count 6 +
        (dLst s).count 5 + (dLst s).count 4 +
        (dLst s).count 3 + (dLst s).count 2 +
        (dLst s).count 1 ≤ (dLst s).length := by
      have hfilt : ∀ (l : List ℕ), l.count 9 + l.count 8 + l.count 7 + l.count 6 + l.count 5 +
          l.count 4 + l.count 3 + l.count 2 + l.count 1 ≤ l.length := by
        intro l; induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.count_cons, List.length_cons, beq_iff_eq]
          rcases a with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | a <;> simp <;> omega
      exact hfilt _
    have hlen_ds : (dLst s).length = s.length / 2 := by simp [dLst]
    rw [hlen_ds] at hsum
    change 2 * ((dLst s).count 9 + (dLst s).count 8 +
      (dLst s).count 7 + (dLst s).count 6 +
      (dLst s).count 5 + (dLst s).count 4 +
      (dLst s).count 3 + (dLst s).count 2 +
      (dLst s).count 1) ≤ s.length
    omega
  have hlen_p : p.len = n := by
    simp only [p, DC.len, dCnt, DC.r] at hr_le ⊢; omega
  have hvalid : p.valid := by
    refine ⟨hr_pos, ?_⟩
    intro hr1
    by_contra hc1
    have hpd : p.pD = [1] := by
      have hlen1 : p.pD.length = 1 := by rw [p.posDiffs_length, hr1]
      have hcnt1 : p.pD.count 1 = 1 := by
        rw [p.posDiffs_count]; simp; simp only [DC.r] at hr1; omega
      cases h : p.pD with
      | nil => simp [h] at hlen1
      | cons a l =>
        rw [h, List.length_cons] at hlen1
        have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hl
        rw [h] at hcnt1
        simp only [List.count_singleton, beq_iff_eq] at hcnt1
        split_ifs at hcnt1 with ha
        · subst ha; rfl
    have hdd : diffDigits p.pD p.m9 = (9 :: List.replicate p.m9 9) ++ [0] := by
      rw [hpd]; simp [diffDigits]
    have hkv : p.kapVal = Nat.ofDigits 10 (9 :: List.replicate p.m9 9) := by
      unfold DC.kapVal
      rw [hdd, ofDigits_append_ten]
      simp
    have hlt : p.kapVal < 10 ^ (n - 1) := by
      rw [hkv]
      have hlt1 := Nat.ofDigits_lt_base_pow_length (b := 10) (l := 9 :: List.replicate p.m9 9)
        (by omega) (by intro d hd; simp at hd; rcases hd with rfl | ⟨_, rfl⟩ <;> omega)
      simp only [List.length_cons, List.length_replicate] at hlt1
      have hlen1 : p.m9 + 1 = n - 1 := by
        simp only [DC.len] at hlen_p; omega
      rwa [hlen1] at hlt1
    rw [hkap] at hndK hK0
    unfold numDigits at hndK
    rw [if_neg hK0] at hndK
    have hge : 10 ^ (n - 1) ≤ p.kapVal := by
      have h1 := Nat.base_pow_length_digits_le 10 p.kapVal (by omega) hK0
      rw [hndK, show n = (n - 1) + 1 by omega, pow_succ] at h1
      omega
    omega
  exact ⟨hkap, hvalid, hlen_p⟩

private theorem DC.kaprekar_kapVal {p : DC} (hp : p.valid)
    (hnd : numDigits (kaprekar p.kapVal) = p.len) :
    kaprekar p.kapVal = p.nextT.kapVal ∧ p.nextT.valid ∧ p.nextT.len = p.len := by
  have hn : 2 ≤ p.len := by
    have := hp.1; simp only [DC.len]; omega
  have hres := kaprekar_eq_kapVal (p.numDigits_kapVal hp) hnd hn
  rwa [p.digits_kapVal hp] at hres

/-! ## Section 3: Exact digit counts and interval-overlap formula for nextT -/

private def ov (a1 a2 b1 b2 : ℕ) : ℕ := min a2 b2 - max a1 b1

private theorem card_filter_Ico_inter (h a1 a2 b1 b2 : ℕ) :
    ((Finset.range h).filter (fun i => a1 ≤ i ∧ i < a2 ∧ b1 ≤ i ∧ i < b2)).card =
      ov a1 (min a2 h) b1 (min b2 h) := by
  have heq : (Finset.range h).filter (fun i => a1 ≤ i ∧ i < a2 ∧ b1 ≤ i ∧ i < b2) =
      Finset.Ico (max a1 b1) (min (min a2 h) (min b2 h)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [heq, Nat.card_Ico]
  rfl

private def sCnt (c : Fin 10 → ℕ) : List ℕ :=
  List.replicate (c 0) 0 ++ List.replicate (c 1) 1 ++ List.replicate (c 2) 2 ++
  List.replicate (c 3) 3 ++ List.replicate (c 4) 4 ++ List.replicate (c 5) 5 ++
  List.replicate (c 6) 6 ++ List.replicate (c 7) 7 ++ List.replicate (c 8) 8 ++
  List.replicate (c 9) 9

private theorem sortedOfCounts_length (c : Fin 10 → ℕ) :
    (sCnt c).length =
      c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 + c 8 + c 9 := by
  simp [sCnt, Nat.add_assoc]

private theorem sortedOfCounts_count (c : Fin 10 → ℕ) (d : ℕ) :
    (sCnt c).count d =
      if h : d < 10 then c ⟨d, h⟩ else 0 := by
  simp only [sCnt, List.count_append, List.count_replicate, beq_iff_eq]
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d <;> simp

private theorem sortedOfCounts_pairwise (c : Fin 10 → ℕ) :
    List.Pairwise (· ≤ ·) (sCnt c) := by
  have hrep (k v : ℕ) : List.Pairwise (· ≤ ·) (List.replicate k v) :=
    List.pairwise_replicate.mpr (Or.inr (le_refl v))
  have happ {a b : List ℕ} (ha : List.Pairwise (· ≤ ·) a) (hb : List.Pairwise (· ≤ ·) b)
      (hab : ∀ x ∈ a, ∀ y ∈ b, x ≤ y) : List.Pairwise (· ≤ ·) (a ++ b) :=
    List.pairwise_append.mpr ⟨ha, hb, hab⟩
  have h01 := happ (hrep (c 0) 0) (hrep (c 1) 1) (by intro x hx y hy; simp only [List.mem_replicate] at hx hy; omega)
  have h02 := happ h01 (hrep (c 2) 2) (by intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega)
  have h03 := happ h02 (hrep (c 3) 3) (by intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega)
  have h04 := happ h03 (hrep (c 4) 4) (by intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; rcases hx with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega)
  have h05 := happ h04 (hrep (c 5) 5) (by intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; rcases hx with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega)
  have h06 := happ h05 (hrep (c 6) 6) (by intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; rcases hx with ((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega)
  have h07 := happ h06 (hrep (c 7) 7) (by intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; rcases hx with (((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega)
  have h08 := happ h07 (hrep (c 8) 8) (by intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; rcases hx with ((((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega)
  exact happ h08 (hrep (c 9) 9) (by intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; rcases hx with (((((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega)

private def pL (c : Fin 10 → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => c 0
  | 2 => c 0 + c 1
  | 3 => c 0 + c 1 + c 2
  | 4 => c 0 + c 1 + c 2 + c 3
  | 5 => c 0 + c 1 + c 2 + c 3 + c 4
  | 6 => c 0 + c 1 + c 2 + c 3 + c 4 + c 5
  | 7 => c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6
  | 8 => c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7
  | 9 => c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 + c 8
  | _ => c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 + c 8 + c 9

private def sR (c : Fin 10 → ℕ) (b : ℕ) : ℕ :=
  pL c 10 - pL c b

private theorem sortedOfCounts_getElem_eq (c : Fin 10 → ℕ) {i : ℕ}
    (hi : i < (sCnt c).length) (a : Fin 10) :
    (sCnt c)[i]'hi = a.val ↔ pL c a.val ≤ i ∧ i < pL c (a.val + 1) := by
  have hlen := sortedOfCounts_length c
  have hget : ∀ k : Fin 10, pL c k.val ≤ i → i < pL c (k.val + 1) →
      (sCnt c)[i]'hi = k.val := by
    intro k h1 h2
    have hi' : i < (List.replicate (c 0) 0 ++ List.replicate (c 1) 1 ++ List.replicate (c 2) 2 ++
        List.replicate (c 3) 3 ++ List.replicate (c 4) 4 ++ List.replicate (c 5) 5 ++
        List.replicate (c 6) 6 ++ List.replicate (c 7) 7 ++ List.replicate (c 8) 8 ++
        List.replicate (c 9) 9).length := hi
    change (List.replicate (c 0) 0 ++ List.replicate (c 1) 1 ++ List.replicate (c 2) 2 ++
        List.replicate (c 3) 3 ++ List.replicate (c 4) 4 ++ List.replicate (c 5) 5 ++
        List.replicate (c 6) 6 ++ List.replicate (c 7) 7 ++ List.replicate (c 8) 8 ++
        List.replicate (c 9) 9)[i]'hi' = k.val
    fin_cases k <;> simp only [pL] at h1 h2 ⊢
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_replicate]
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega), List.getElem_replicate]
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
        List.getElem_replicate]
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega), List.getElem_replicate]
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
        List.getElem_replicate]
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega), List.getElem_replicate]
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
        List.getElem_replicate]
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega), List.getElem_replicate]
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
        List.getElem_replicate]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
  constructor
  · intro heq
    have hex : ∃ k : Fin 10, pL c k.val ≤ i ∧ i < pL c (k.val + 1) := by
      by_cases h0 : i < pL c 1
      · exact ⟨⟨0, by decide⟩, by simp [pL], h0⟩
      by_cases h1 : i < pL c 2
      · exact ⟨⟨1, by decide⟩, by simp; omega, h1⟩
      by_cases h2 : i < pL c 3
      · exact ⟨⟨2, by decide⟩, by simp; omega, h2⟩
      by_cases h3 : i < pL c 4
      · exact ⟨⟨3, by decide⟩, by simp; omega, h3⟩
      by_cases h4 : i < pL c 5
      · exact ⟨⟨4, by decide⟩, by simp; omega, h4⟩
      by_cases h5 : i < pL c 6
      · exact ⟨⟨5, by decide⟩, by simp; omega, h5⟩
      by_cases h6 : i < pL c 7
      · exact ⟨⟨6, by decide⟩, by simp; omega, h6⟩
      by_cases h7 : i < pL c 8
      · exact ⟨⟨7, by decide⟩, by simp; omega, h7⟩
      by_cases h8 : i < pL c 9
      · exact ⟨⟨8, by decide⟩, by simp; omega, h8⟩
      exact ⟨⟨9, by decide⟩, by simp; omega, by simp [pL]; omega⟩
    rcases hex with ⟨k, hk1, hk2⟩
    have hval := hget k hk1 hk2
    rw [heq] at hval
    have : a = k := Fin.ext hval
    subst this
    exact ⟨hk1, hk2⟩
  · rintro ⟨h1, h2⟩
    exact hget a h1 h2

private def pOv (c : Fin 10 → ℕ) (a b : ℕ) : ℕ :=
  ov (pL c a) (min (pL c (a + 1)) (pL c 10 / 2))
    (sR c (b + 1)) (min (sR c b) (pL c 10 / 2))

private def nCnt (c : Fin 10 → ℕ) : DC :=
  let c9 := pOv c 0 9
  let c8 := pOv c 0 8 + pOv c 1 9
  let c7 := pOv c 0 7 + pOv c 1 8 + pOv c 2 9
  let c6 := pOv c 0 6 + pOv c 1 7 + pOv c 2 8 + pOv c 3 9
  let c5 := pOv c 0 5 + pOv c 1 6 + pOv c 2 7 + pOv c 3 8 + pOv c 4 9
  let c4 := pOv c 0 4 + pOv c 1 5 + pOv c 2 6 + pOv c 3 7 + pOv c 4 8 + pOv c 5 9
  let c3 := pOv c 0 3 + pOv c 1 4 + pOv c 2 5 + pOv c 3 6 + pOv c 4 7 + pOv c 5 8 + pOv c 6 9
  let c2 := pOv c 0 2 + pOv c 1 3 + pOv c 2 4 + pOv c 3 5 + pOv c 4 6 + pOv c 5 7 + pOv c 6 8 + pOv c 7 9
  let c1 := pOv c 0 1 + pOv c 1 2 + pOv c 2 3 + pOv c 3 4 + pOv c 4 5 + pOv c 5 6 + pOv c 6 7 + pOv c 7 8 + pOv c 8 9
  let r := c9 + c8 + c7 + c6 + c5 + c4 + c3 + c2 + c1
  ⟨c9, c8, c7, c6, c5, c4, c3, c2, c1, pL c 10 - 2 * r⟩

private theorem count_diffListOfSorted_eq (c : Fin 10 → ℕ) (d : ℕ) (hd1 : 1 ≤ d) (hd9 : d ≤ 9) :
    (dLst (sCnt c)).count d =
      ∑ a ∈ Finset.range (10 - d), pOv c a (a + d) := by
  set s := sCnt c
  have hlen : s.length = pL c 10 := by
    rw [sortedOfCounts_length]; simp [pL]
  set h := pL c 10 / 2
  have hcount : (dLst s).count d =
      ((Finset.range h).filter (fun i => s[s.length - 1 - i]! - s[i]! = d)).card := by
    unfold dLst
    rw [hlen, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    have hlist : (List.range h).filter (fun i => decide (s[s.length - 1 - i]! - s[i]! = d)) =
        ((Finset.range h).filter (fun i => s[s.length - 1 - i]! - s[i]! = d)).sort (· ≤ ·) := by
      have hnd : ((List.range h).filter (fun i => decide (s[s.length - 1 - i]! - s[i]! = d))).Nodup :=
        List.nodup_range.filter _
      have hpw : List.Pairwise (· ≤ ·) ((List.range h).filter (fun i => decide (s[s.length - 1 - i]! - s[i]! = d))) :=
        (List.pairwise_lt_range.imp (fun h => Nat.le_of_lt h)).filter _
      have hperm : ((List.range h).filter (fun i => decide (s[s.length - 1 - i]! - s[i]! = d))).Perm
          (((Finset.range h).filter (fun i => s[s.length - 1 - i]! - s[i]! = d)).sort (· ≤ ·)) := by
        rw [List.perm_ext_iff_of_nodup hnd (Finset.sort_nodup _ _)]
        intro x
        simp only [List.mem_filter, List.mem_range, Finset.mem_sort, Finset.mem_filter,
          Finset.mem_range, decide_eq_true_eq]
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw (Finset.pairwise_sort _ _)
    have hfeq : ((fun x => x == d) ∘ fun i => s[pL c 10 - 1 - i]! - s[i]!) =
        (fun i => decide (s[s.length - 1 - i]! - s[i]! = d)) := by
      funext i; simp only [Function.comp_apply, hlen, beq_eq_decide]
    rw [hfeq, hlist, Finset.length_sort]
    simp only [hlen]
  rw [hcount]
  have hpart : (Finset.range h).filter (fun i => s[s.length - 1 - i]! - s[i]! = d) =
      (Finset.range (10 - d)).biUnion fun a =>
        (Finset.range h).filter (fun i => s[i]! = a ∧ s[s.length - 1 - i]! = a + d) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hi, hsub⟩
      have hi1 : i < s.length := by omega
      have hi2 : s.length - 1 - i < s.length := by omega
      have hlt_s : ∀ x ∈ s, x < 10 := by
        intro x hx; unfold s sCnt at hx
        simp only [List.mem_append, List.mem_replicate] at hx
        rcases hx with ((((((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) |
          ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
      have hbi : s[s.length - 1 - i]! < 10 := by
        rw [getElem!_pos s _ hi2]; exact hlt_s _ (List.getElem_mem hi2)
      have hle : s[i]! ≤ s[s.length - 1 - i]! := by
        rw [getElem!_pos s _ hi1, getElem!_pos s _ hi2]
        exact List.pairwise_iff_getElem.mp (sortedOfCounts_pairwise c) i (s.length - 1 - i) hi1 hi2 (by omega)
      refine ⟨s[i]!, by omega, hi, rfl, by omega⟩
    · rintro ⟨a, _, hi, ha, hb⟩
      exact ⟨hi, by omega⟩
  rw [hpart, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_range] at ha
    have ha10 : a < 10 := by omega
    have hb10 : a + d < 10 := by omega
    have hfilt : (Finset.range h).filter (fun i => s[i]! = a ∧ s[s.length - 1 - i]! = a + d) =
        (Finset.range h).filter (fun i =>
          pL c a ≤ i ∧ i < pL c (a + 1) ∧ sR c (a + d + 1) ≤ i ∧ i < sR c (a + d)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      refine and_congr_right fun hi => ?_
      have hi1 : i < s.length := by omega
      have hi2 : s.length - 1 - i < s.length := by omega
      rw [getElem!_pos s i hi1, getElem!_pos s (s.length - 1 - i) hi2]
      have h1 := sortedOfCounts_getElem_eq c hi1 ⟨a, ha10⟩
      have h2 := sortedOfCounts_getElem_eq c hi2 ⟨a + d, hb10⟩
      simp only at h1 h2
      rw [h1, h2]
      have hle_p : ∀ k ≤ 10, pL c k ≤ pL c 10 := by
        intro k hk; interval_cases k <;> simp [pL] <;> omega
      have hp1 := hle_p (a + d) (by omega)
      have hp2 := hle_p (a + d + 1) (by omega)
      simp only [sR]
      omega
    rw [hfilt, card_filter_Ico_inter]
    rfl
  · intro a _ b _ hab
    simp only [Function.onFun, Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter] at hi1 hi2
    exact hab (hi1.2.1.symm.trans hi2.2.1)

private theorem diffCountOfSorted_sortedOfCounts (c : Fin 10 → ℕ) :
    dCnt (sCnt c) = nCnt c := by
  have hlen : (sCnt c).length = pL c 10 := by
    rw [sortedOfCounts_length]; simp [pL]
  have hc9 := count_diffListOfSorted_eq c 9 (by omega) (by omega)
  have hc8 := count_diffListOfSorted_eq c 8 (by omega) (by omega)
  have hc7 := count_diffListOfSorted_eq c 7 (by omega) (by omega)
  have hc6 := count_diffListOfSorted_eq c 6 (by omega) (by omega)
  have hc5 := count_diffListOfSorted_eq c 5 (by omega) (by omega)
  have hc4 := count_diffListOfSorted_eq c 4 (by omega) (by omega)
  have hc3 := count_diffListOfSorted_eq c 3 (by omega) (by omega)
  have hc2 := count_diffListOfSorted_eq c 2 (by omega) (by omega)
  have hc1 := count_diffListOfSorted_eq c 1 (by omega) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hc9 hc8 hc7 hc6 hc5 hc4 hc3 hc2 hc1
  unfold dCnt nCnt
  dsimp only
  rw [hlen, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]

private def DC.dC (p : DC) : Fin 10 → ℕ :=
  fun d =>
    let base : ℕ :=
      match d.val with
      | 0 => p.c9
      | 1 => p.A8
      | 2 => p.A7
      | 3 => p.A6
      | 4 => p.A5
      | 5 => p.A5
      | 6 => p.A6
      | 7 => p.A7
      | 8 => p.A8
      | _ => p.c9 + p.m9
    base + (if d.val = 10 - p.hi then 1 else 0) + (if d.val = p.lo - 1 then 1 else 0)
      - (if d.val = 9 - p.hi then 1 else 0) - (if d.val = p.lo then 1 else 0)

private theorem count_map_nine_sub (l : List ℕ) (hl : ∀ x ∈ l, x ≤ 9) (v : ℕ) (hv : v ≤ 9) :
    (l.map (9 - ·)).count v = l.count (9 - v) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a ≤ 9 := hl a (by simp)
    have ht : ∀ x ∈ t, x ≤ 9 := fun x hx => hl x (by simp [hx])
    simp only [List.map_cons, List.count_cons, beq_iff_eq, ih ht]
    have : 9 - a = v ↔ a = 9 - v := by omega
    simp [this]

private theorem diffDigits_count_eq {p : DC} (hr : 1 ≤ p.r) (d : Fin 10) :
    (diffDigits p.pD p.m9).count d.val = p.dC d := by
  have hne : p.pD ≠ [] := p.posDiffs_ne_nil hr
  have hhd := p.posDiffs_head? hr
  have hlast := p.posDiffs_getLast? hr
  cases hpd : p.pD with
  | nil => exact absurd hpd hne
  | cons d0 rest =>
    rw [hpd, List.head?_cons] at hhd
    have hd0 : d0 = p.hi := Option.some.inj hhd
    rw [hpd, List.getLast?_eq_some_getLast (by simp)] at hlast
    have hdlast : (d0 :: rest).getLast (by simp) = p.lo := Option.some.inj hlast
    have hcnt_all (v : ℕ) : (d0 :: rest).count v = p.pD.count v := by rw [hpd]
    have hcnt_rest (v : ℕ) : rest.count v + (if d0 = v then 1 else 0) = p.pD.count v := by
      simp only [← hcnt_all, List.count_cons, beq_iff_eq]
    have hcnt_dl (v : ℕ) : (d0 :: rest).dropLast.count v + (if (d0 :: rest).getLast (by simp) = v then 1 else 0) =
        p.pD.count v := by
      have hdl := List.dropLast_append_getLast (show (d0 :: rest) ≠ [] by simp)
      have := congrArg (List.count v) hdl
      simp only [List.count_append, List.count_singleton, beq_iff_eq] at this
      rw [← hcnt_all]; exact this
    have hrb : ∀ x ∈ rest, x ≤ 9 := fun x hx => (p.posDiffs_bounds x (by rw [hpd]; simp [hx])).2
    have h1 : (diffDigits (d0 :: rest) p.m9).count d.val =
        (if 10 - d0 = d.val then 1 else 0) + rest.count (9 - d.val) +
        (if 9 = d.val then p.m9 else 0) +
        (if (d0 :: rest).getLast (by simp) - 1 = d.val then 1 else 0) +
        (d0 :: rest).dropLast.count d.val := by
      unfold diffDigits
      simp only [List.count_append, List.count_cons, List.count_replicate, List.count_reverse,
        beq_iff_eq, count_map_nine_sub rest hrb d.val (by omega)]
      ring
    rw [h1, hdlast, hd0]
    have h_hi : 1 ≤ p.hi ∧ p.hi ≤ 9 := by
      have := p.posDiffs_bounds d0 (by rw [hpd]; simp); omega
    have h_lo : 1 ≤ p.lo ∧ p.lo ≤ 9 := by
      have := p.posDiffs_bounds _ (by rw [hpd]; exact List.getLast_mem (by simp)); omega
    have hr1 := hcnt_rest (9 - d.val)
    have hr2 := hcnt_dl d.val
    rw [hdlast] at hr2; rw [hd0] at hr1
    rw [p.posDiffs_count] at hr1 hr2
    have hbase1 : (if p.hi = 9 - d.val then 1 else 0) = (if d.val = 9 - p.hi then 1 else 0) := by
      by_cases h : p.hi = 9 - d.val <;> simp [h] <;> omega
    have hbase2 : (if p.lo = d.val then 1 else 0) = (if d.val = p.lo then 1 else 0) := by
      by_cases h : p.lo = d.val <;> simp [h] <;> omega
    have hbase3 : (if 10 - p.hi = d.val then 1 else 0) = (if d.val = 10 - p.hi then 1 else 0) := by
      by_cases h : 10 - p.hi = d.val <;> simp [h] <;> omega
    have hbase4 : (if p.lo - 1 = d.val then 1 else 0) = (if d.val = p.lo - 1 then 1 else 0) := by
      by_cases h : p.lo - 1 = d.val <;> simp [h] <;> omega
    rw [hbase1] at hr1; rw [hbase2] at hr2
    rw [hbase3, hbase4]
    unfold DC.dC DC.A8 DC.A7 DC.A6 DC.A5
    rw [hd0] at hr2
    have hhi0 : 9 - p.hi ≠ 9 := by omega
    have hlo0 : p.lo ≠ 0 := by omega
    fin_cases d <;> norm_num at hr1 hr2 ⊢ <;> simp only [hhi0, hlo0, Ne.symm hhi0, Ne.symm hlo0, ↓reduceIte] at * <;> omega

private theorem DC.nT_nC {p : DC} (hr : 1 ≤ p.r) :
    p.nextT = nCnt p.dC := by
  have hsort : (diffDigits p.pD p.m9).insertionSort (· ≤ ·) = sCnt p.dC := by
    have hperm : ((diffDigits p.pD p.m9).insertionSort (· ≤ ·)).Perm (sCnt p.dC) := by
      rw [List.perm_iff_count]
      intro d
      rw [(List.perm_insertionSort (· ≤ ·) _).count_eq, sortedOfCounts_count]
      by_cases hd : d < 10
      · rw [dif_pos hd]
        exact diffDigits_count_eq hr ⟨d, hd⟩
      · rw [dif_neg hd]
        exact List.count_eq_zero.mpr (fun h => by
          have := diffDigits_lt_ten _ p.posDiffs_bounds p.m9 d h; omega)
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (List.pairwise_insertionSort _ _) (sortedOfCounts_pairwise _)
  unfold DC.nextT
  rw [hsort, diffCountOfSorted_sortedOfCounts]

/-! ## Section 4: Family A and Family B soundness and canonical cycle counting -/

private def famA0 (c1 c2 c3 : ℕ) : DC := ⟨0, 0, 0, 1, c1, 1, c2 + 1, 0, c3 + 1, 0⟩
private def famA1 (c1 c2 c3 : ℕ) : DC := ⟨0, 1, c3, 0, 0, 0, c2 + 1, 1, c1 + 1, 0⟩
private def famA2 (c1 c2 c3 : ℕ) : DC := ⟨0, 1, c1, 1, c3 + 1, 0, c2 + 1, 0, 0, 0⟩

private def famB (c9 u v w c3 D : ℕ) : DC :=
  ⟨c9 + 1, D, u + 1, D, v + 1, D, c3, D, w + 1, D⟩

private def mkC (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) : Fin 10 → ℕ :=
  fun d => match d.val with
    | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4
    | 5 => c5 | 6 => c6 | 7 => c7 | 8 => c8 | _ => c9

private theorem mC0 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) : mkC c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 0 = c0 := rfl
private theorem mC1 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) : mkC c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 1 = c1 := rfl
private theorem mC2 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) : mkC c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 2 = c2 := rfl
private theorem mC3 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) : mkC c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 3 = c3 := rfl
private theorem mC4 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) : mkC c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 4 = c4 := rfl
private theorem mC5 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) : mkC c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 5 = c5 := rfl
private theorem mC6 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) : mkC c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 6 = c6 := rfl
private theorem mC7 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) : mkC c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 7 = c7 := rfl
private theorem mC8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) : mkC c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 8 = c8 := rfl
private theorem mC9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) : mkC c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 9 = c9 := rfl

private theorem nextFromCounts_eq (c : Fin 10 → ℕ) (q : DC)
    (h9 : pOv c 0 9 = q.c9)
    (h8 : pOv c 0 8 + pOv c 1 9 = q.c8)
    (h7 : pOv c 0 7 + pOv c 1 8 + pOv c 2 9 = q.c7)
    (h6 : pOv c 0 6 + pOv c 1 7 + pOv c 2 8 + pOv c 3 9 = q.c6)
    (h5 : pOv c 0 5 + pOv c 1 6 + pOv c 2 7 + pOv c 3 8 + pOv c 4 9 = q.c5)
    (h4 : pOv c 0 4 + pOv c 1 5 + pOv c 2 6 + pOv c 3 7 + pOv c 4 8 + pOv c 5 9 = q.c4)
    (h3 : pOv c 0 3 + pOv c 1 4 + pOv c 2 5 + pOv c 3 6 + pOv c 4 7 + pOv c 5 8 + pOv c 6 9 = q.c3)
    (h2 : pOv c 0 2 + pOv c 1 3 + pOv c 2 4 + pOv c 3 5 + pOv c 4 6 + pOv c 5 7 + pOv c 6 8 + pOv c 7 9 = q.c2)
    (h1 : pOv c 0 1 + pOv c 1 2 + pOv c 2 3 + pOv c 3 4 + pOv c 4 5 + pOv c 5 6 + pOv c 6 7 + pOv c 7 8 + pOv c 8 9 = q.c1)
    (hm : pL c 10 - 2 * q.r = q.m9) :
    nCnt c = q := by
  rcases q with ⟨q9, q8, q7, q6, q5, q4, q3, q2, q1, qm⟩
  unfold nCnt
  simp only [DC.r] at hm
  dsimp only
  rw [h9, h8, h7, h6, h5, h4, h3, h2, h1, hm]

private theorem famA0_nextT (c1 c2 c3 : ℕ) :
    (famA0 c1 c2 c3).nextT = famA1 c1 c2 c3 := by
  rw [DC.nT_nC (by simp [famA0, DC.r]; omega)]
  have hhi : (famA0 c1 c2 c3).hi = 6 := by simp [famA0, DC.hi]
  have hlo : (famA0 c1 c2 c3).lo = 1 := by simp [famA0, DC.lo]
  have hdc : (famA0 c1 c2 c3).dC =
      mkC 1 c3 0 (c2 + 1) (c1 + 2) (c1 + 1) (c2 + 2) 0 (c3 + 1) 0 := by
    funext d; unfold DC.dC
    rw [hhi, hlo]
    simp only [famA0, DC.A8, DC.A7, DC.A6, DC.A5, mkC]
    fin_cases d <;> norm_num <;> omega
  rw [hdc]
  set c := mkC 1 c3 0 (c2 + 1) (c1 + 2) (c1 + 1) (c2 + 2) 0 (c3 + 1) 0
  have hpov : ∀ a b, a < b → b ≤ 9 → pOv c a b =
      if (a, b) = (0, 8) then 1
      else if (a, b) = (1, 8) then c3
      else if (a, b) = (3, 6) then c2 + 1
      else if (a, b) = (4, 6) then 1
      else if (a, b) = (4, 5) then c1 + 1
      else 0 := by
    intro a b hab hb
    have ha : a < 9 := by omega
    interval_cases a <;> interval_cases b <;>
      simp only [pOv, ov, pL, sR, c, mC0, mC1, mC2, mC3,
        mC4, mC5, mC6, mC7, mC8, mC9,
        Prod.mk.injEq, and_self, and_false, false_and, ↓reduceIte, Nat.reduceEqDiff] <;> omega
  apply nextFromCounts_eq <;>
    simp [famA1, DC.r, hpov, pL, c,
      mC0, mC1, mC2, mC3, mC4,
      mC5, mC6, mC7, mC8, mC9] <;> omega

private theorem famA1_nextT (c1 c2 c3 : ℕ) :
    (famA1 c1 c2 c3).nextT = famA2 c1 c2 c3 := by
  rw [DC.nT_nC (by simp [famA1, DC.r]; omega)]
  have hhi : (famA1 c1 c2 c3).hi = 8 := by simp [famA1, DC.hi]
  have hlo : (famA1 c1 c2 c3).lo = 1 := by simp [famA1, DC.lo]
  have hdc : (famA1 c1 c2 c3).dC =
      mkC 1 c1 (c3 + 2) (c2 + 1) 0 0 (c2 + 1) (c3 + 1) (c1 + 2) 0 := by
    funext d; unfold DC.dC
    rw [hhi, hlo]
    simp only [famA1, DC.A8, DC.A7, DC.A6, DC.A5, mkC]
    fin_cases d <;> norm_num <;> omega
  rw [hdc]
  set c := mkC 1 c1 (c3 + 2) (c2 + 1) 0 0 (c2 + 1) (c3 + 1) (c1 + 2) 0
  have hpov : ∀ a b, a < b → b ≤ 9 → pOv c a b =
      if (a, b) = (0, 8) then 1
      else if (a, b) = (1, 8) then c1
      else if (a, b) = (2, 8) then 1
      else if (a, b) = (2, 7) then c3 + 1
      else if (a, b) = (3, 6) then c2 + 1
      else 0 := by
    intro a b hab hb
    have ha : a < 9 := by omega
    interval_cases a <;> interval_cases b <;>
      simp only [pOv, ov, pL, sR, c, mC0, mC1, mC2, mC3,
        mC4, mC5, mC6, mC7, mC8, mC9,
        Prod.mk.injEq, and_self, and_false, false_and, ↓reduceIte, Nat.reduceEqDiff] <;> omega
  apply nextFromCounts_eq <;>
    simp [famA2, DC.r, hpov, pL, c,
      mC0, mC1, mC2, mC3, mC4,
      mC5, mC6, mC7, mC8, mC9] <;> omega

private theorem famA2_nextT (c1 c2 c3 : ℕ) :
    (famA2 c1 c2 c3).nextT = famA0 c1 c2 c3 := by
  rw [DC.nT_nC (by simp [famA2, DC.r]; omega)]
  have hhi : (famA2 c1 c2 c3).hi = 8 := by simp [famA2, DC.hi]
  have hlo : (famA2 c1 c2 c3).lo = 3 := by simp [famA2, DC.lo]
  have hdc : (famA2 c1 c2 c3).dC =
      mkC 0 0 (c1 + 2) (c2 + 1) (c3 + 1) (c3 + 1) (c2 + 2) c1 1 0 := by
    funext d; unfold DC.dC
    rw [hhi, hlo]
    simp only [famA2, DC.A8, DC.A7, DC.A6, DC.A5, mkC]
    fin_cases d <;> norm_num <;> omega
  rw [hdc]
  set c := mkC 0 0 (c1 + 2) (c2 + 1) (c3 + 1) (c3 + 1) (c2 + 2) c1 1 0
  have hpov : ∀ a b, a < b → b ≤ 9 → pOv c a b =
      if (a, b) = (2, 8) then 1
      else if (a, b) = (2, 7) then c1
      else if (a, b) = (2, 6) then 1
      else if (a, b) = (3, 6) then c2 + 1
      else if (a, b) = (4, 5) then c3 + 1
      else 0 := by
    intro a b hab hb
    have ha : a < 9 := by omega
    interval_cases a <;> interval_cases b <;>
      simp only [pOv, ov, pL, sR, c, mC0, mC1, mC2, mC3,
        mC4, mC5, mC6, mC7, mC8, mC9,
        Prod.mk.injEq, and_self, and_false, false_and, ↓reduceIte, Nat.reduceEqDiff] <;> omega
  apply nextFromCounts_eq <;>
    simp [famA0, DC.r, hpov, pL, c,
      mC0, mC1, mC2, mC3, mC4,
      mC5, mC6, mC7, mC8, mC9] <;> omega

private theorem pL_m (c : Fin 10 → ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 10) :
    pL c i ≤ pL c j := by
  have hi : i ≤ 10 := by omega
  interval_cases i <;> interval_cases j <;> simp [pL] <;> omega

private theorem sR_a (c : Fin 10 → ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 10) :
    sR c j ≤ sR c i := by
  unfold sR
  have := pL_m c hij hj
  omega

private theorem pairOv_zero_of_pref_ge_half {c : Fin 10 → ℕ} {a b : ℕ}
    (ha : pL c 10 / 2 ≤ pL c a) : pOv c a b = 0 := by
  unfold pOv ov; omega

private theorem pOv0_h {c : Fin 10 → ℕ} {a b : ℕ}
    (hb : pL c 10 / 2 ≤ sR c (b + 1)) : pOv c a b = 0 := by
  unfold pOv ov; omega

private theorem pairOv_zero_of_suff_le_pref {c : Fin 10 → ℕ} {a b : ℕ}
    (h : sR c b ≤ pL c a) : pOv c a b = 0 := by
  unfold pOv ov; omega

private theorem pairOv_zero_of_pref_le_suff {c : Fin 10 → ℕ} {a b : ℕ}
    (h : pL c (a + 1) ≤ sR c (b + 1)) : pOv c a b = 0 := by
  unfold pOv ov; omega

private theorem pairOv_eq_ov {c : Fin 10 → ℕ} {a b : ℕ}
    (ha : pL c (a + 1) ≤ pL c 10 / 2) (hb : sR c b ≤ pL c 10 / 2) :
    pOv c a b = ov (pL c a) (pL c (a + 1)) (sR c (b + 1)) (sR c b) := by
  unfold pOv; rw [min_eq_left ha, min_eq_left hb]

private theorem pairOv_eq_ov_right {c : Fin 10 → ℕ} {a b : ℕ}
    (ha : pL c (a + 1) ≤ pL c 10 / 2) (hb : pL c 10 / 2 ≤ sR c b) :
    pOv c a b = ov (pL c a) (pL c (a + 1)) (sR c (b + 1)) (pL c 10 / 2) := by
  unfold pOv; rw [min_eq_left ha, min_eq_right hb]

private theorem sortedOfCounts_getElem_le_nine (c : Fin 10 → ℕ) {i : ℕ}
    (hi : i < (sCnt c).length) : (sCnt c)[i]'hi ≤ 9 := by
  have hm := List.getElem_mem (l := sCnt c) hi
  generalize hx : (sCnt c)[i]'hi = x at hm ⊢
  unfold sCnt at hm
  simp only [List.mem_append, List.mem_replicate] at hm
  rcases hm with ((((((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) |
    ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega

private theorem nextFromCounts_unperturbed_hi (c : Fin 10 → ℕ) (a9 A8 A7 A6 A5 D : ℕ)
    (h8 : D ≤ A8) (h7 : D ≤ A7) (h6 : D ≤ A6) (h5 : D ≤ A5)
    (hL0 : pL c 0 = 0) (hL1 : pL c 1 = a9) (hL2 : pL c 2 = a9 + A8)
    (hL3 : pL c 3 = a9 + A8 + A7) (hL4 : pL c 4 = a9 + A8 + A7 + A6)
    (hL5 : pL c 5 = a9 + A8 + A7 + A6 + A5)
    (hL10 : pL c 10 = 2 * (a9 + A8 + A7 + A6 + A5) + D)
    (hR10 : sR c 10 = 0) (hR9 : sR c 9 = a9 + D) (hR8 : sR c 8 = a9 + A8 + D)
    (hR7 : sR c 7 = a9 + A8 + A7 + D) (hR6 : sR c 6 = a9 + A8 + A7 + A6 + D) :
    (nCnt c).c9 = a9 ∧ (nCnt c).c8 = D ∧
    (nCnt c).c7 = A8 - D ∧ (nCnt c).c6 = D ∧
    (nCnt c).c5 = A7 - D := by
  have p09 : pOv c 0 9 = a9 := by
    rw [pairOv_eq_ov (by rw [hL1, hL10]; clear * -; omega) (by rw [hR9, hL10]; clear * - h8 h7 h6 h5; omega)]
    unfold ov; rw [hL0, hL1, hR10, hR9]; clear * -; omega
  have p19 : pOv c 1 9 = D := by
    rw [pairOv_eq_ov (by rw [hL2, hL10]; clear * -; omega) (by rw [hR9, hL10]; clear * - h8 h7 h6 h5; omega)]
    unfold ov; rw [hL1, hL2, hR10, hR9]; clear * - h8; omega
  have p18 : pOv c 1 8 = A8 - D := by
    rw [pairOv_eq_ov (by rw [hL2, hL10]; clear * -; omega) (by rw [hR8, hL10]; clear * - h8 h7 h6 h5; omega)]
    unfold ov; rw [hL1, hL2, hR9, hR8]; clear * - h8; omega
  have p28 : pOv c 2 8 = D := by
    rw [pairOv_eq_ov (by rw [hL3, hL10]; clear * -; omega) (by rw [hR8, hL10]; clear * - h8 h7 h6 h5; omega)]
    unfold ov; rw [hL2, hL3, hR9, hR8]; clear * - h7 h8; omega
  have p27 : pOv c 2 7 = A7 - D := by
    rw [pairOv_eq_ov (by rw [hL3, hL10]; clear * -; omega) (by rw [hR7, hL10]; clear * - h8 h7 h6 h5; omega)]
    unfold ov; rw [hL2, hL3, hR8, hR7]; clear * - h7; omega
  have z08 : pOv c 0 8 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL1, hR9]; omega)
  have z07 : pOv c 0 7 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL1, hR8]; omega)
  have z06 : pOv c 0 6 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL1, hR7]; omega)
  have z05 : pOv c 0 5 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL1, hR6]; omega)
  have z17 : pOv c 1 7 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL2, hR8]; omega)
  have z16 : pOv c 1 6 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL2, hR7]; omega)
  have z29 : pOv c 2 9 = 0 := pairOv_zero_of_suff_le_pref (by rw [hL2, hR9]; omega)
  have z39 : pOv c 3 9 = 0 := pairOv_zero_of_suff_le_pref (by rw [hL3, hR9]; omega)
  have z38 : pOv c 3 8 = 0 := pairOv_zero_of_suff_le_pref (by rw [hL3, hR8]; omega)
  have z49 : pOv c 4 9 = 0 := pairOv_zero_of_suff_le_pref (by rw [hL4, hR9]; omega)
  dsimp only [nCnt]
  refine ⟨p09, ?_, ?_, ?_, ?_⟩
  · rw [z08, p19]; simp only [zero_add]
  · rw [z07, p18, z29]; simp only [zero_add, add_zero]
  · rw [z06, z17, p28, z39]; simp only [zero_add, add_zero]
  · rw [z05, z16, p27, z38, z49]; simp only [zero_add, add_zero]

private theorem nextFromCounts_unperturbed_lo (c : Fin 10 → ℕ) (a9 A8 A7 A6 A5 D : ℕ)
    (h8 : D ≤ A8) (h7 : D ≤ A7) (h6 : D ≤ A6) (h5 : D ≤ A5)
    (hL2 : pL c 2 = a9 + A8) (hL3 : pL c 3 = a9 + A8 + A7)
    (hL4 : pL c 4 = a9 + A8 + A7 + A6) (hL5 : pL c 5 = a9 + A8 + A7 + A6 + A5)
    (hL10 : pL c 10 = 2 * (a9 + A8 + A7 + A6 + A5) + D)
    (hR8 : sR c 8 = a9 + A8 + D) (hR7 : sR c 7 = a9 + A8 + A7 + D)
    (hR6 : sR c 6 = a9 + A8 + A7 + A6 + D) (hR5 : sR c 5 = a9 + A8 + A7 + A6 + A5 + D) :
    (nCnt c).c4 = D ∧ (nCnt c).c3 = A6 - D ∧
    (nCnt c).c2 = D ∧ (nCnt c).c1 = A5 - D := by
  have hhi0 {a b : ℕ} (ha : 5 ≤ a) (ha10 : a ≤ 10) (hb : 6 ≤ b) (hb9 : b ≤ 9) : pOv c a b = 0 :=
    pairOv_zero_of_suff_le_pref (by
      have := pL_m c ha ha10; have := sR_a c hb (by omega); omega)
  have hlo0 {a b : ℕ} (hb : b ≤ 4) : pOv c a b = 0 :=
    pOv0_h (by
      have := sR_a c (show b + 1 ≤ 5 by omega) (by omega); omega)
  have p37 : pOv c 3 7 = D := by
    rw [pairOv_eq_ov (by rw [hL4, hL10]; clear * -; omega) (by rw [hR7, hL10]; clear * - h8 h7 h6 h5; omega)]
    unfold ov; rw [hL3, hL4, hR8, hR7]; clear * - h6 h7; omega
  have p36 : pOv c 3 6 = A6 - D := by
    rw [pairOv_eq_ov (by rw [hL4, hL10]; clear * -; omega) (by rw [hR6, hL10]; clear * - h8 h7 h6 h5; omega)]
    unfold ov; rw [hL3, hL4, hR7, hR6]; clear * - h6; omega
  have p46 : pOv c 4 6 = D := by
    rw [pairOv_eq_ov (by rw [hL5, hL10]; clear * -; omega) (by rw [hR6, hL10]; clear * - h8 h7 h6 h5; omega)]
    unfold ov; rw [hL4, hL5, hR7, hR6]; clear * - h5 h6; omega
  have p45 : pOv c 4 5 = A5 - D := by
    rw [pairOv_eq_ov_right (by rw [hL5, hL10]; clear * -; omega) (by rw [hR5, hL10]; clear * -; omega)]
    unfold ov; rw [hL4, hL5, hR6, hL10]; clear * - h5; omega
  have z15 : pOv c 1 5 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL2, hR6]; omega)
  have z26 : pOv c 2 6 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL3, hR7]; omega)
  have z25 : pOv c 2 5 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL3, hR6]; omega)
  have z35 : pOv c 3 5 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL4, hR6]; omega)
  have z48 : pOv c 4 8 = 0 := pairOv_zero_of_suff_le_pref (by rw [hL4, hR8]; omega)
  have z47 : pOv c 4 7 = 0 := pairOv_zero_of_suff_le_pref (by rw [hL4, hR7]; omega)
  dsimp only [nCnt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlo0 (by decide), z15, z26, p37, z48, hhi0 (by decide) (by decide) (by decide) (by decide)]
    simp only [zero_add, add_zero]
  · rw [hlo0 (by decide), hlo0 (by decide), z25, p36, z47,
      hhi0 (by decide) (by decide) (by decide) (by decide),
      hhi0 (by decide) (by decide) (by decide) (by decide)]
    simp only [zero_add, add_zero]
  · rw [hlo0 (by decide), hlo0 (by decide), hlo0 (by decide), z35, p46,
      hhi0 (by decide) (by decide) (by decide) (by decide),
      hhi0 (by decide) (by decide) (by decide) (by decide),
      hhi0 (by decide) (by decide) (by decide) (by decide)]
    simp only [zero_add, add_zero]
  · rw [hlo0 (by decide), hlo0 (by decide), hlo0 (by decide), hlo0 (by decide), p45,
      hhi0 (by decide) (by decide) (by decide) (by decide),
      hhi0 (by decide) (by decide) (by decide) (by decide),
      hhi0 (by decide) (by decide) (by decide) (by decide),
      hhi0 (by decide) (by decide) (by decide) (by decide)]
    simp only [zero_add, add_zero]

private theorem nextFromCounts_unperturbed (a9 A8 A7 A6 A5 D : ℕ)
    (h8 : D ≤ A8) (h7 : D ≤ A7) (h6 : D ≤ A6) (h5 : D ≤ A5) :
    nCnt (mkC a9 A8 A7 A6 A5 A5 A6 A7 A8 (a9 + D)) =
      ⟨a9, D, A8 - D, D, A7 - D, D, A6 - D, D, A5 - D, D⟩ := by
  set c := mkC a9 A8 A7 A6 A5 A5 A6 A7 A8 (a9 + D)
  have hL10 : pL c 10 = 2 * (a9 + A8 + A7 + A6 + A5) + D := by
    change a9 + A8 + A7 + A6 + A5 + A5 + A6 + A7 + A8 + (a9 + D) = _; omega
  have hR10 : sR c 10 = 0 := by unfold sR; omega
  have hR9 : sR c 9 = a9 + D := by
    unfold sR; rw [hL10]; change _ - (a9 + A8 + A7 + A6 + A5 + A5 + A6 + A7 + A8) = _; omega
  have hR8 : sR c 8 = a9 + A8 + D := by
    unfold sR; rw [hL10]; change _ - (a9 + A8 + A7 + A6 + A5 + A5 + A6 + A7) = _; omega
  have hR7 : sR c 7 = a9 + A8 + A7 + D := by
    unfold sR; rw [hL10]; change _ - (a9 + A8 + A7 + A6 + A5 + A5 + A6) = _; omega
  have hR6 : sR c 6 = a9 + A8 + A7 + A6 + D := by
    unfold sR; rw [hL10]; change _ - (a9 + A8 + A7 + A6 + A5 + A5) = _; omega
  have hR5 : sR c 5 = a9 + A8 + A7 + A6 + A5 + D := by
    unfold sR; rw [hL10]; change _ - (a9 + A8 + A7 + A6 + A5) = _; omega
  have hhi := nextFromCounts_unperturbed_hi c a9 A8 A7 A6 A5 D h8 h7 h6 h5
    rfl rfl rfl rfl rfl rfl hL10 hR10 hR9 hR8 hR7 hR6
  have hlo := nextFromCounts_unperturbed_lo c a9 A8 A7 A6 A5 D h8 h7 h6 h5
    rfl rfl rfl rfl hL10 hR8 hR7 hR6 hR5
  apply nextFromCounts_eq
  · exact hhi.1
  · exact hhi.2.1
  · exact hhi.2.2.1
  · exact hhi.2.2.2.1
  · exact hhi.2.2.2.2
  · exact hlo.1
  · exact hlo.2.1
  · exact hlo.2.2.1
  · exact hlo.2.2.2
  · simp only [hL10, DC.r]; clear * - h8 h7 h6 h5; omega

private theorem famB_nextT (c9 u v w c3 D : ℕ) :
    (famB c9 u v w c3 D).nextT = famB c9 w u v c3 D := by
  rw [DC.nT_nC (by simp [famB, DC.r]; omega)]
  have hhi : (famB c9 u v w c3 D).hi = 9 := by simp [famB, DC.hi]
  have hlo : (famB c9 u v w c3 D).lo = 1 := by simp [famB, DC.lo]
  have hdc : (famB c9 u v w c3 D).dC =
      mkC (c9 + 1) (D + w + 1) (D + u + 1) (D + c3) (D + v + 1)
        (D + v + 1) (D + c3) (D + u + 1) (D + w + 1) (c9 + 1 + D) := by
    funext d; unfold DC.dC
    rw [hhi, hlo]
    simp only [famB, DC.A8, DC.A7, DC.A6, DC.A5, mkC]
    fin_cases d <;> norm_num <;> omega
  rw [hdc, nextFromCounts_unperturbed _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  unfold famB
  congr 1 <;> omega

private def InFamA (p : DC) : Prop :=
  ∃ c1 c2 c3, p = famA0 c1 c2 c3 ∨ p = famA1 c1 c2 c3 ∨ p = famA2 c1 c2 c3

private def InFamB (p : DC) : Prop :=
  ∃ c9 u v w c3 D, p = famB c9 u v w c3 D ∧ ¬(u = v ∧ v = w)

/-! ## Section 5: Completeness Case 1 (c9 >= 1 at all 3 steps -> Family B) -/

private theorem prefL_digitCount_ten {p : DC} (hr : 1 ≤ p.r) :
    pL p.dC 10 = p.len := by
  have hsort : (diffDigits p.pD p.m9).length = (sCnt p.dC).length := by
    have hperm : (diffDigits p.pD p.m9).Perm (sCnt p.dC) := by
      rw [List.perm_iff_count]
      intro d
      rw [sortedOfCounts_count]
      by_cases hd : d < 10
      · rw [dif_pos hd]; exact diffDigits_count_eq hr ⟨d, hd⟩
      · rw [dif_neg hd]
        exact List.count_eq_zero.mpr (fun h => by
          have := diffDigits_lt_ten _ p.posDiffs_bounds p.m9 d h; omega)
    exact hperm.length_eq
  rw [diffDigits_length _ (p.posDiffs_ne_nil hr), p.posDiffs_length, sortedOfCounts_length] at hsort
  simpa [pL, DC.len] using hsort.symm

private theorem nextT_c9_eq {p : DC} (hr : 1 ≤ p.r) :
    p.nextT.c9 = min (p.dC 0) (p.dC 9) := by
  rw [p.nT_nC hr]
  unfold nCnt pOv ov sR
  dsimp only
  have h10 := prefL_digitCount_ten hr
  have h09 : p.dC 0 + p.dC 9 ≤ pL p.dC 10 := by
    simp only [pL]; omega
  simp only [pL] at h09 ⊢
  omega

private theorem hi_eq_nine_of_c9_pos {p : DC} (hc9 : 1 ≤ p.c9) : p.hi = 9 := by
  unfold DC.hi; rw [if_pos (by omega)]

private theorem hi_le_eight_of_c9_zero {p : DC} (hc9 : p.c9 = 0) : p.hi ≤ 8 := by
  unfold DC.hi
  rw [if_neg (by omega)]
  split_ifs <;> omega

private theorem lo1 {p : DC} : 1 ≤ p.lo := by
  unfold DC.lo; split_ifs <;> omega

private theorem lo_le_nine {p : DC} : p.lo ≤ 9 := by
  unfold DC.lo; split_ifs <;> omega

private theorem hi_ge_one {p : DC} : 1 ≤ p.hi := by
  unfold DC.hi; split_ifs <;> omega

private theorem hi9 {p : DC} : p.hi ≤ 9 := by
  unfold DC.hi; split_ifs <;> omega

private theorem nextT_c9_le_of_pos {p : DC} (hc9 : 1 ≤ p.c9) :
    p.nextT.c9 ≤ p.c9 ∧ (p.nextT.c9 = p.c9 → p.lo = 1) := by
  have hr : 1 ≤ p.r := by unfold DC.r; omega
  rw [nextT_c9_eq hr]
  have hhi : p.hi = 9 := hi_eq_nine_of_c9_pos hc9
  have hlo : 1 ≤ p.lo := lo1
  have hc0 : p.dC 0 = p.c9 + (if p.lo = 1 then 1 else 0) - 1 := by
    unfold DC.dC
    rw [hhi]
    norm_num
    split_ifs <;> omega
  rw [hc0]; split_ifs <;> omega

private theorem nextT_c9_le_one_of_zero {p : DC} (hr : 1 ≤ p.r) (hc9 : p.c9 = 0) :
    p.nextT.c9 ≤ 1 := by
  rw [nextT_c9_eq hr]
  have hhi := hi_le_eight_of_c9_zero hc9
  have hlo := lo1 (p := p)
  have hc0 : p.dC 0 = if p.lo = 1 then 1 else 0 := by
    unfold DC.dC
    rw [hc9]
    have h10 : 10 - p.hi ≠ 0 := by omega
    have h9 : 9 - p.hi ≠ 0 := by omega
    have hlo0 : p.lo ≠ 0 := by omega
    norm_num
    split_ifs <;> omega
  rw [hc0]; split_ifs <;> omega

private theorem count_pos_le_length (l : List ℕ) :
    l.count 9 + l.count 8 + l.count 7 + l.count 6 + l.count 5 +
      l.count 4 + l.count 3 + l.count 2 + l.count 1 ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq]
    rcases a with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | a <;> simp <;> omega

private theorem filter_pos_length_eq_sum_count (l : List ℕ) (hl : ∀ x ∈ l, x ≤ 9) :
    (l.filter (fun x => decide (0 < x))).length =
      l.count 9 + l.count 8 + l.count 7 + l.count 6 + l.count 5 +
      l.count 4 + l.count 3 + l.count 2 + l.count 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hl a (by simp)
    have ht := ih (fun x hx => hl x (by simp [hx]))
    by_cases ha0 : 0 < a
    · rw [List.filter_cons_of_pos (by simpa using ha0), List.length_cons, ht]
      simp only [List.count_cons, beq_iff_eq]
      interval_cases a <;> simp <;> omega
    · rw [List.filter_cons_of_neg (by simpa using ha0), ht]
      have : a = 0 := by omega
      subst this; simp

private theorem card_range_filter_pos (l : List ℕ) :
    ((Finset.range l.length).filter (fun i => 0 < l[i]!)).card =
      (l.filter (fun x => decide (0 < x))).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons]
    have hshift : ((Finset.range (t.length + 1)).filter (fun i => 0 < (a :: t)[i]!)).card =
        (if 0 < a then 1 else 0) + ((Finset.range t.length).filter (fun i => 0 < t[i]!)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_range_succ',
        Finset.card_eq_sum_ones, Finset.sum_filter]
      simp [add_comm]
    rw [hshift, ih]
    by_cases ha : 0 < a
    · rw [List.filter_cons_of_pos (by simpa using ha), List.length_cons, if_pos ha]; omega
    · rw [List.filter_cons_of_neg (by simpa using ha), if_neg ha]; omega

private theorem nT_len {p : DC} (hr : 1 ≤ p.r) : p.nextT.len = p.len := by
  rw [p.nT_nC hr, ← diffCountOfSorted_sortedOfCounts p.dC]
  have h10 := prefL_digitCount_ten hr
  have hlen_s : (sCnt p.dC).length = p.len := by
    rw [sortedOfCounts_length]; simpa [pL] using h10
  have hfilt := count_pos_le_length (dLst (sCnt p.dC))
  have hlen_d : (dLst (sCnt p.dC)).length = p.len / 2 := by
    simp [dLst, hlen_s]
  rw [hlen_d] at hfilt
  have hr_eq : (dCnt (sCnt p.dC)).r =
      (dLst (sCnt p.dC)).count 9 +
      (dLst (sCnt p.dC)).count 8 +
      (dLst (sCnt p.dC)).count 7 +
      (dLst (sCnt p.dC)).count 6 +
      (dLst (sCnt p.dC)).count 5 +
      (dLst (sCnt p.dC)).count 4 +
      (dLst (sCnt p.dC)).count 3 +
      (dLst (sCnt p.dC)).count 2 +
      (dLst (sCnt p.dC)).count 1 := rfl
  have hm9_eq : (dCnt (sCnt p.dC)).m9 =
      (sCnt p.dC).length -
        2 * (dCnt (sCnt p.dC)).r := rfl
  change 2 * (dCnt (sCnt p.dC)).r +
    (dCnt (sCnt p.dC)).m9 = p.len
  rw [hm9_eq, hlen_s, hr_eq]
  clear * - hfilt
  omega

private theorem digitCount_of_hi9_lo1 {p : DC} (hhi : p.hi = 9) (hlo : p.lo = 1) :
    p.dC = mkC p.c9 p.A8 p.A7 p.A6 p.A5 p.A5 p.A6 p.A7 p.A8 (p.c9 + p.m9) := by
  funext d
  unfold DC.dC
  rw [hhi, hlo]
  fin_cases d <;> norm_num <;> rfl

private theorem unperturbed_step_basic {p : DC} (hhi : p.hi = 9) (hlo : p.lo = 1)
    (hc9 : 1 ≤ p.c9) :
    let q := p.nextT
    q.m9 ≤ p.m9 ∧
    (q.m9 = p.m9 → q.lo = 1 → p.m9 + 1 ≤ p.A5) := by
  have hr : 1 ≤ p.r := by unfold DC.r; omega
  have hdc := digitCount_of_hi9_lo1 hhi hlo
  set c := mkC p.c9 p.A8 p.A7 p.A6 p.A5 p.A5 p.A6 p.A7 p.A8 (p.c9 + p.m9)
  have hq : p.nextT = nCnt c := by rw [p.nT_nC hr, hdc]
  have hlen : pL c 10 = 2 * p.r + p.m9 := by
    simp only [pL, c, mC0, mC1, mC2, mC3, mC4,
      mC5, mC6, mC7, mC8, mC9, DC.r,
      DC.A8, DC.A7, DC.A6, DC.A5]
    omega
  have hp5 : pL c 5 = p.r := by
    simp only [pL, c, mC0, mC1, mC2, mC3, mC4,
      DC.r, DC.A8, DC.A7, DC.A6, DC.A5]
    omega
  have hqr_ge : p.r ≤ p.nextT.r := by
    rw [hq, ← diffCountOfSorted_sortedOfCounts c]
    set s := sCnt c
    have hslen : s.length = 2 * p.r + p.m9 := by rw [sortedOfCounts_length]; simpa [pL] using hlen
    have hslen' : (sCnt c).length = 2 * p.r + p.m9 := hslen
    have hlt5 : ∀ i (hi : i < p.r), s[i]'(by omega) ≤ 4 := by
      intro i hi
      by_contra hge
      have hge5 : 5 ≤ s[i]'(by omega) := by omega
      have hmem : s[i]'(by omega) < 10 := by
        have := sortedOfCounts_getElem_le_nine c (i := i) (by omega)
        exact Nat.lt_succ_of_le this
      have hiff := (sortedOfCounts_getElem_eq c (i := i) (by omega)
        ⟨s[i]'(by omega), hmem⟩).mp rfl
      dsimp only at hiff
      have hle5 : pL c 5 ≤ pL c (s[i]'(by omega)) := by
        set v := s[i]'(by omega)
        interval_cases v <;> simp [pL] <;> omega
      omega
    have hge5 : ∀ i (hi : i < p.r), 5 ≤ s[s.length - 1 - i]'(by omega) := by
      intro i hi
      by_contra hlt
      have hle4 : s[s.length - 1 - i]'(by omega) ≤ 4 := by omega
      have hiff := (sortedOfCounts_getElem_eq c (i := s.length - 1 - i) (by omega)
        ⟨s[s.length - 1 - i]'(by omega), by omega⟩).mp rfl
      dsimp only at hiff
      have hle5 : pL c (s[s.length - 1 - i]'(by omega) + 1) ≤ pL c 5 := by
        set v := s[s.length - 1 - i]'(by omega)
        interval_cases v <;> simp [pL] <;> omega
      omega
    have hpos_i : ∀ i (hi : i < p.r), 1 ≤ (dLst s)[i]'(by simp [dLst]; omega) ∧
        (dLst s)[i]'(by simp [dLst]; omega) ≤ 9 := by
      intro i hi
      simp only [dLst, List.getElem_map, List.getElem_range]
      rw [getElem!_pos s (s.length - 1 - i) (by omega), getElem!_pos s i (by omega)]
      have h1 := hlt5 i hi
      have h2 := hge5 i hi
      have h3 : s[s.length - 1 - i]'(by omega) ≤ 9 :=
        sortedOfCounts_getElem_le_nine c (by omega)
      omega
    have hcnt_ge : p.r ≤ ((dLst s).take p.r).length := by
      rw [List.length_take_of_le (by simp [dLst]; omega)]
    have hsum_take : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x ∧ x ≤ 9) →
        l.length = l.count 9 + l.count 8 + l.count 7 + l.count 6 + l.count 5 +
          l.count 4 + l.count 3 + l.count 2 + l.count 1 := by
      intro l hl; induction l with
      | nil => simp
      | cons a t ih =>
        have ⟨ha1, ha2⟩ := hl a (by simp)
        have ht := ih (fun x hx => hl x (by simp [hx]))
        simp only [List.length_cons, List.count_cons, beq_iff_eq]
        interval_cases a <;> simp <;> omega
    have htake_b : ∀ x ∈ (dLst s).take p.r, 1 ≤ x ∧ x ≤ 9 := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨i, hi, rfl⟩
      rw [List.length_take_of_le (by simp [dLst]; omega)] at hi
      rw [List.getElem_take]
      exact hpos_i i hi
    have hcle (v : ℕ) : ((dLst s).take p.r).count v ≤ (dLst s).count v := by
      have h := List.take_append_drop p.r (dLst s)
      conv_rhs => rw [← h, List.count_append]
      omega
    have hst := hsum_take _ htake_b
    have h1 := hcle 9; have h2 := hcle 8; have h3 := hcle 7; have h4 := hcle 6
    have h5 := hcle 5; have h6 := hcle 4; have h7 := hcle 3; have h8 := hcle 2; have h9 := hcle 1
    have hrr : (dCnt s).r =
        (dLst s).count 9 + (dLst s).count 8 +
        (dLst s).count 7 + (dLst s).count 6 +
        (dLst s).count 5 + (dLst s).count 4 +
        (dLst s).count 3 + (dLst s).count 2 +
        (dLst s).count 1 := rfl
    rw [hrr]
    clear * - hcnt_ge hst h1 h2 h3 h4 h5 h6 h7 h8 h9
    omega
  have hm9_le : p.nextT.m9 ≤ p.m9 := by
    have hlen_q := nT_len hr
    simp only [DC.len] at hlen_q
    omega
  refine ⟨hm9_le, ?_⟩
  intro hm9_eq hlo_eq
  have hc1_pos : 1 ≤ p.nextT.c1 := by
    unfold DC.lo at hlo_eq
    split_ifs at hlo_eq with h1 <;> omega
  have hp45_pos : 1 ≤ pOv c 4 5 := by
    by_contra h0
    have hp45 : pOv c 4 5 = 0 := by omega
    have hqr_eq : p.nextT.r = p.r := by
      have hlen_q := nT_len hr
      simp only [DC.len] at hlen_q
      omega
    have hpa : ∀ a, a ≤ 3 → pOv c a (a + 1) = 0 := by
      intro a ha
      apply pOv0_h
      have hs5 : sR c 5 = p.r + p.m9 := by
        unfold sR; simp only [pL, c, mC0, mC1, mC2, mC3,
          mC4, mC5, mC6, mC7, mC8, mC9,
          DC.r, DC.A8, DC.A7, DC.A6, DC.A5]; omega
      have hanti := sR_a c (show a + 1 + 1 ≤ 5 by omega) (by omega)
      omega
    have hpb : ∀ a, 5 ≤ a → a ≤ 8 → pOv c a (a + 1) = 0 := by
      intro a ha1 ha2
      by_contra hne
      have hpos : 1 ≤ pOv c a (a + 1) := by omega
      unfold pOv at hpos
      rw [← card_filter_Ico_inter] at hpos
      have hne_set : ((Finset.range (pL c 10 / 2)).filter
          (fun i => pL c a ≤ i ∧ i < pL c (a + 1) ∧ sR c (a + 1 + 1) ≤ i ∧ i < sR c (a + 1))).Nonempty :=
        Finset.card_pos.mp (by omega)
      rcases hne_set with ⟨i0, hi0⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hi0
      have hi0_ge : p.r ≤ i0 := by
        have hle5 : pL c 5 ≤ pL c a := pL_m c ha1 (by omega)
        omega
      have hslen : (sCnt c).length = 2 * p.r + p.m9 := by
        rw [sortedOfCounts_length]; simpa [pL] using hlen
      have hpos_i0 : 1 ≤ (dLst (sCnt c))[i0]'(by simp [dLst]; omega) := by
        simp only [dLst, List.getElem_map, List.getElem_range]
        rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
        have h1 := (sortedOfCounts_getElem_eq c (i := i0) (by omega) ⟨a, by omega⟩).mpr ⟨hi0.2.1, hi0.2.2.1⟩
        have h2 := (sortedOfCounts_getElem_eq c (i := (sCnt c).length - 1 - i0) (by omega) ⟨a + 1, by omega⟩).mpr (by
          dsimp only
          simp only [sR] at hi0
          have := pL_m c (show a + 1 + 1 ≤ 10 by omega) (le_refl 10)
          have := pL_m c (show a + 1 ≤ 10 by omega) (le_refl 10)
          omega)
        simp only at h1 h2; omega
      have hds_pos : p.r + 1 ≤ ((dLst (sCnt c)).filter (fun x => decide (0 < x))).length := by
        have hsub : (Finset.range p.r ∪ {i0}).card ≤
            ((Finset.range ((sCnt c).length / 2)).filter (fun i => 0 < (dLst (sCnt c))[i]!)).card := by
          apply Finset.card_le_card
          intro j hj
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_filter] at hj ⊢
          rcases hj with hj | rfl
          · refine ⟨by omega, ?_⟩
            rw [getElem!_pos _ _ (by simp [dLst]; omega)]
            simp only [dLst, List.getElem_map, List.getElem_range]
            rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
            have hlt5 : (sCnt c)[j]'(by omega) ≤ 4 := by
              by_contra hge
              have hmem : (sCnt c)[j]'(by omega) < 10 :=
                Nat.lt_succ_of_le (sortedOfCounts_getElem_le_nine c (by omega))
              have hiff := (sortedOfCounts_getElem_eq c (i := j) (by omega)
                ⟨(sCnt c)[j]'(by omega), hmem⟩).mp rfl
              dsimp only at hiff
              have hle5 : pL c 5 ≤ pL c ((sCnt c)[j]'(by omega)) :=
                pL_m c (by omega) (by omega)
              omega
            have hge5 : 5 ≤ (sCnt c)[(sCnt c).length - 1 - j]'(by omega) := by
              by_contra hlt
              have hiff := (sortedOfCounts_getElem_eq c (i := (sCnt c).length - 1 - j) (by omega)
                ⟨(sCnt c)[(sCnt c).length - 1 - j]'(by omega), by omega⟩).mp rfl
              dsimp only at hiff
              have hle5 : pL c ((sCnt c)[(sCnt c).length - 1 - j]'(by omega) + 1) ≤ pL c 5 :=
                pL_m c (by omega) (by omega)
              omega
            omega
          · refine ⟨by omega, ?_⟩
            rw [getElem!_pos _ _ (by simp [dLst]; omega)]; omega
        have hcard_u : (Finset.range p.r ∪ {i0}).card = p.r + 1 := by
          rw [Finset.card_union_of_disjoint (by simp; omega), Finset.card_range, Finset.card_singleton]
        have hlen_ds : (dLst (sCnt c)).length = (sCnt c).length / 2 := by
          simp [dLst]
        have hcard_f := card_range_filter_pos (dLst (sCnt c))
        rw [hlen_ds] at hcard_f
        omega
      have hqr_eq2 : ((dLst (sCnt c)).filter (fun x => decide (0 < x))).length = p.nextT.r := by
        rw [hq, ← diffCountOfSorted_sortedOfCounts c]
        have hlt_ds : ∀ x ∈ dLst (sCnt c), x ≤ 9 := by
          intro x hx; rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
          simp only [dLst, List.getElem_map, List.getElem_range]
          have hi2 : (sCnt c).length - 1 - i < (sCnt c).length := by
            simp [dLst] at hi; omega
          rw [getElem!_pos (sCnt c) _ hi2]
          have h9 := sortedOfCounts_getElem_le_nine c hi2
          omega
        exact filter_pos_length_eq_sum_count _ hlt_ds
      omega
    rw [hq] at hc1_pos
    simp only [nCnt] at hc1_pos
    rw [hpa 0 (by omega), hpa 1 (by omega), hpa 2 (by omega), hpa 3 (by omega),
      hp45, hpb 5 (by omega) (by omega), hpb 6 (by omega) (by omega),
      hpb 7 (by omega) (by omega), hpb 8 (by omega) (by omega)] at hc1_pos
    omega
  unfold pOv ov sR at hp45_pos
  simp only [pL, c, mC0, mC1, mC2, mC3, mC4,
    mC5, mC6, mC7, mC8, mC9] at hp45_pos
  omega

private theorem unperturbed_step_A5_ge {p : DC} (hhi : p.hi = 9) (hlo : p.lo = 1)
    (hc9 : 1 ≤ p.c9) (hA5 : p.m9 + 1 ≤ p.A5) (hA5' : p.m9 + 1 ≤ p.nextT.A5) :
    p.m9 + 1 ≤ p.A7 := by
  have hr : 1 ≤ p.r := by unfold DC.r; omega
  have hdc := digitCount_of_hi9_lo1 hhi hlo
  set c := mkC p.c9 p.A8 p.A7 p.A6 p.A5 p.A5 p.A6 p.A7 p.A8 (p.c9 + p.m9)
  have hq : p.nextT = nCnt c := by rw [p.nT_nC hr, hdc]
  by_contra hle
  have hA7 : p.A7 ≤ p.m9 := by omega
  have hL1 : pL c 1 = p.c9 := rfl
  have hL2 : pL c 2 = p.c9 + p.A8 := rfl
  have hL3 : pL c 3 = p.c9 + p.A8 + p.A7 := rfl
  have hL4 : pL c 4 = p.c9 + p.A8 + p.A7 + p.A6 := rfl
  have hL5 : pL c 5 = p.c9 + p.A8 + p.A7 + p.A6 + p.A5 := rfl
  have hL10 : pL c 10 = 2 * (p.c9 + p.A8 + p.A7 + p.A6 + p.A5) + p.m9 := by
    simp only [pL, c, mC0, mC1, mC2, mC3, mC4,
      mC5, mC6, mC7, mC8, mC9]; omega
  have hR10 : sR c 10 = 0 := by unfold sR; omega
  have hR9 : sR c 9 = p.c9 + p.m9 := by
    unfold sR; simp only [pL, c, mC0, mC1, mC2, mC3, mC4,
      mC5, mC6, mC7, mC8, mC9]; omega
  have hR8 : sR c 8 = p.c9 + p.A8 + p.m9 := by
    unfold sR; simp only [pL, c, mC0, mC1, mC2, mC3, mC4,
      mC5, mC6, mC7, mC8, mC9]; omega
  have hR7 : sR c 7 = p.c9 + p.A8 + p.A7 + p.m9 := by
    unfold sR; simp only [pL, c, mC0, mC1, mC2, mC3, mC4,
      mC5, mC6, mC7, mC8, mC9]; omega
  have hR6 : sR c 6 = p.c9 + p.A8 + p.A7 + p.A6 + p.m9 := by
    unfold sR; simp only [pL, c, mC0, mC1, mC2, mC3, mC4,
      mC5, mC6, mC7, mC8, mC9]; omega
  have hR5 : sR c 5 = p.c9 + p.A8 + p.A7 + p.A6 + p.A5 + p.m9 := by
    unfold sR; simp only [pL, c, mC0, mC1, mC2, mC3, mC4,
      mC5, mC6, mC7, mC8, mC9]; omega
  clear_value c
  have z05 : pOv c 0 5 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL1, hR6]; omega)
  have z16 : pOv c 1 6 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL2, hR7]; omega)
  have z27 : pOv c 2 7 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL3, hR8]; omega)
  have z04 : pOv c 0 4 = 0 := pOv0_h (by rw [hR5, hL10]; omega)
  have z15 : pOv c 1 5 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL2, hR6]; omega)
  have z26 : pOv c 2 6 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL3, hR7]; omega)
  have z59 : pOv c 5 9 = 0 := pairOv_zero_of_suff_le_pref (by rw [hL5, hR9]; omega)
  have hsum4 : pOv c 3 8 + pOv c 4 9 + pOv c 3 7 + pOv c 4 8 ≤ p.m9 := by
    have h38 : pOv c 3 8 = ov (pL c 3) (pL c 4) (sR c 9) (sR c 8) :=
      pairOv_eq_ov (by rw [hL4, hL10]; clear * -; omega) (by rw [hR8, hL10]; clear * - hA5; omega)
    have h49 : pOv c 4 9 = ov (pL c 4) (pL c 5) (sR c 10) (sR c 9) :=
      pairOv_eq_ov (by rw [hL5, hL10]; clear * -; omega) (by rw [hR9, hL10]; clear * - hA5; omega)
    have h37 : pOv c 3 7 = ov (pL c 3) (pL c 4) (sR c 8) (sR c 7) :=
      pairOv_eq_ov (by rw [hL4, hL10]; clear * -; omega) (by rw [hR7, hL10]; clear * - hA5; omega)
    have h48 : pOv c 4 8 = ov (pL c 4) (pL c 5) (sR c 9) (sR c 8) :=
      pairOv_eq_ov (by rw [hL5, hL10]; clear * -; omega) (by rw [hR8, hL10]; clear * - hA5; omega)
    have hb1 : ov (pL c 3) (pL c 4) (sR c 9) (sR c 8) +
        ov (pL c 4) (pL c 5) (sR c 9) (sR c 8) ≤
        sR c 8 - max (pL c 3) (sR c 9) := by
      unfold ov; rw [hL3, hL4, hL5, hR9, hR8]; clear * -; omega
    have hb2 : ov (pL c 4) (pL c 5) (sR c 10) (sR c 9) ≤ sR c 9 - pL c 3 := by
      unfold ov; rw [hL3, hL4, hL5, hR10, hR9]; clear * -; omega
    have hb3 : ov (pL c 3) (pL c 4) (sR c 8) (sR c 7) ≤
        sR c 7 - max (pL c 3) (sR c 8) := by
      unfold ov; rw [hL3, hL4, hR8, hR7]; clear * -; omega
    rw [h38, h49, h37, h48]
    simp only [hL3, hR9, hR8, hR7] at hb1 hb2 hb3 ⊢
    clear * - hb1 hb2 hb3 hA7
    omega
  rw [hq] at hA5'
  unfold DC.A5 nCnt at hA5'
  dsimp only at hA5'
  rw [z05, z16, z27, z04, z15, z26, z59] at hA5'
  omega

private theorem unperturbed_step_eqs {p : DC} (hhi : p.hi = 9) (hlo : p.lo = 1)
    (hc9 : 1 ≤ p.c9) (hA5 : p.m9 + 1 ≤ p.A5) (hA7 : p.m9 + 1 ≤ p.A7) :
    let q := p.nextT
    q.A8 = min p.A8 p.m9 + (p.A5 - p.m9) ∧
    q.A7 = (p.A8 - p.m9) + (p.m9 - p.A8) + min p.A6 p.m9 ∧
    q.A6 = min p.A8 p.m9 + (p.A6 - p.m9) + (p.m9 - p.A6) ∧
    q.A5 = (p.A7 - p.m9) + min p.A6 p.m9 := by
  have hr : 1 ≤ p.r := by unfold DC.r; omega
  have hdc := digitCount_of_hi9_lo1 hhi hlo
  set c := mkC p.c9 p.A8 p.A7 p.A6 p.A5 p.A5 p.A6 p.A7 p.A8 (p.c9 + p.m9)
  have hq : p.nextT = nCnt c := by rw [p.nT_nC hr, hdc]
  have hL0 : pL c 0 = 0 := rfl
  have hL1 : pL c 1 = p.c9 := rfl
  have hL2 : pL c 2 = p.c9 + p.A8 := rfl
  have hL3 : pL c 3 = p.c9 + p.A8 + p.A7 := rfl
  have hL4 : pL c 4 = p.c9 + p.A8 + p.A7 + p.A6 := rfl
  have hL5 : pL c 5 = p.c9 + p.A8 + p.A7 + p.A6 + p.A5 := rfl
  have hL10 : pL c 10 = 2 * (p.c9 + p.A8 + p.A7 + p.A6 + p.A5) + p.m9 := by
    simp only [pL, c, mC0, mC1, mC2, mC3, mC4,
      mC5, mC6, mC7, mC8, mC9]; omega
  have hR10 : sR c 10 = 0 := by unfold sR; omega
  have hR9 : sR c 9 = p.c9 + p.m9 := by
    unfold sR; simp only [pL, c, mC0, mC1, mC2, mC3, mC4,
      mC5, mC6, mC7, mC8, mC9]; omega
  have hR8 : sR c 8 = p.c9 + p.A8 + p.m9 := by
    unfold sR; simp only [pL, c, mC0, mC1, mC2, mC3, mC4,
      mC5, mC6, mC7, mC8, mC9]; omega
  have hR7 : sR c 7 = p.c9 + p.A8 + p.A7 + p.m9 := by
    unfold sR; simp only [pL, c, mC0, mC1, mC2, mC3, mC4,
      mC5, mC6, mC7, mC8, mC9]; omega
  have hR6 : sR c 6 = p.c9 + p.A8 + p.A7 + p.A6 + p.m9 := by
    unfold sR; simp only [pL, c, mC0, mC1, mC2, mC3, mC4,
      mC5, mC6, mC7, mC8, mC9]; omega
  have hR5 : sR c 5 = p.c9 + p.A8 + p.A7 + p.A6 + p.A5 + p.m9 := by
    unfold sR; simp only [pL, c, mC0, mC1, mC2, mC3, mC4,
      mC5, mC6, mC7, mC8, mC9]; omega
  clear_value c
  have hhi0 {a b : ℕ} (ha : 5 ≤ a) (ha10 : a ≤ 10) (hb : 6 ≤ b) (hb9 : b ≤ 9) : pOv c a b = 0 :=
    pairOv_zero_of_suff_le_pref (by
      have := pL_m c ha ha10; have := sR_a c hb (by omega); omega)
  have hlo0 {a b : ℕ} (hb : b ≤ 4) : pOv c a b = 0 :=
    pOv0_h (by
      have := sR_a c (show b + 1 ≤ 5 by omega) (by omega); omega)
  have p19 : pOv c 1 9 = min p.A8 p.m9 := by
    rw [pairOv_eq_ov (by rw [hL2, hL10]; clear * -; omega) (by rw [hR9, hL10]; clear * - hA5; omega)]
    unfold ov; rw [hL1, hL2, hR10, hR9]; clear * -; omega
  have p18 : pOv c 1 8 = p.A8 - p.m9 := by
    rw [pairOv_eq_ov (by rw [hL2, hL10]; clear * -; omega) (by rw [hR8, hL10]; clear * - hA5; omega)]
    unfold ov; rw [hL1, hL2, hR9, hR8]; clear * -; omega
  have p29 : pOv c 2 9 = p.m9 - p.A8 := by
    rw [pairOv_eq_ov (by rw [hL3, hL10]; clear * -; omega) (by rw [hR9, hL10]; clear * - hA5; omega)]
    unfold ov; rw [hL2, hL3, hR10, hR9]; clear * - hA7; omega
  have p28 : pOv c 2 8 = min p.A8 p.m9 := by
    rw [pairOv_eq_ov (by rw [hL3, hL10]; clear * -; omega) (by rw [hR8, hL10]; clear * - hA5; omega)]
    unfold ov; rw [hL2, hL3, hR9, hR8]; clear * - hA7; omega
  have p27 : pOv c 2 7 = p.A7 - p.m9 := by
    rw [pairOv_eq_ov (by rw [hL3, hL10]; clear * -; omega) (by rw [hR7, hL10]; clear * - hA5; omega)]
    unfold ov; rw [hL2, hL3, hR8, hR7]; clear * - hA7; omega
  have p37 : pOv c 3 7 = min p.A6 p.m9 := by
    rw [pairOv_eq_ov (by rw [hL4, hL10]; clear * -; omega) (by rw [hR7, hL10]; clear * - hA5; omega)]
    unfold ov; rw [hL3, hL4, hR8, hR7]; clear * - hA7; omega
  have p36 : pOv c 3 6 = p.A6 - p.m9 := by
    rw [pairOv_eq_ov (by rw [hL4, hL10]; clear * -; omega) (by rw [hR6, hL10]; clear * - hA5; omega)]
    unfold ov; rw [hL3, hL4, hR7, hR6]; clear * -; omega
  have p47 : pOv c 4 7 = p.m9 - p.A6 := by
    rw [pairOv_eq_ov (by rw [hL5, hL10]; clear * -; omega) (by rw [hR7, hL10]; clear * - hA5; omega)]
    unfold ov; rw [hL4, hL5, hR8, hR7]; clear * - hA5 hA7; omega
  have p46 : pOv c 4 6 = min p.A6 p.m9 := by
    rw [pairOv_eq_ov (by rw [hL5, hL10]; clear * -; omega) (by rw [hR6, hL10]; clear * - hA5; omega)]
    unfold ov; rw [hL4, hL5, hR7, hR6]; clear * - hA5; omega
  have p45 : pOv c 4 5 = p.A5 - p.m9 := by
    rw [pairOv_eq_ov_right (by rw [hL5, hL10]; clear * -; omega) (by rw [hR5, hL10]; clear * -; omega)]
    unfold ov; rw [hL4, hL5, hR6, hL10]; clear * - hA5; omega
  have z08 : pOv c 0 8 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL1, hR9]; omega)
  have z07 : pOv c 0 7 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL1, hR8]; omega)
  have z06 : pOv c 0 6 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL1, hR7]; omega)
  have z05 : pOv c 0 5 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL1, hR6]; omega)
  have z17 : pOv c 1 7 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL2, hR8]; omega)
  have z16 : pOv c 1 6 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL2, hR7]; omega)
  have z15 : pOv c 1 5 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL2, hR6]; omega)
  have z26 : pOv c 2 6 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL3, hR7]; omega)
  have z25 : pOv c 2 5 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL3, hR6]; omega)
  have z39 : pOv c 3 9 = 0 := pairOv_zero_of_suff_le_pref (by rw [hL3, hR9]; omega)
  have z38 : pOv c 3 8 = 0 := pairOv_zero_of_suff_le_pref (by rw [hL3, hR8]; omega)
  have z35 : pOv c 3 5 = 0 := pairOv_zero_of_pref_le_suff (by rw [hL4, hR6]; omega)
  have z49 : pOv c 4 9 = 0 := pairOv_zero_of_suff_le_pref (by rw [hL4, hR9]; omega)
  have z48 : pOv c 4 8 = 0 := pairOv_zero_of_suff_le_pref (by rw [hL4, hR8]; omega)
  dsimp only
  rw [hq]
  change (nCnt c).c8 + (nCnt c).c1 = _ ∧
    (nCnt c).c7 + (nCnt c).c2 = _ ∧
    (nCnt c).c6 + (nCnt c).c3 = _ ∧
    (nCnt c).c5 + (nCnt c).c4 = _
  unfold nCnt
  dsimp only
  rw [z08, p19, z07, p18, p29, z06, z17, p28, z39, z05, z16, p27, z38, z49,
    z15, z26, p37, z48, z25, p36, p47, z35, p46, p45]
  repeat (first | rw [hlo0 (by omega)] | rw [hhi0 (by omega) (by omega) (by omega) (by omega)])
  omega

private theorem comp_1 {p0 : DC}
    (hcyc : p0.nextT.nextT.nextT = p0) (hne1 : p0.nextT ≠ p0)
    (hc9_0 : 1 ≤ p0.c9) (hc9_1 : 1 ≤ p0.nextT.c9) (hc9_2 : 1 ≤ p0.nextT.nextT.c9) :
    InFamB p0 := by
  set p1 := p0.nextT with hp1
  set p2 := p1.nextT with hp2
  have hstep2 : p2.nextT = p0 := hcyc
  clear_value p1 p2
  have hle0 := nextT_c9_le_of_pos hc9_0
  have hle1 := nextT_c9_le_of_pos hc9_1
  have hle2 := nextT_c9_le_of_pos hc9_2
  rw [← hp1] at hle0; rw [← hp2] at hle1; rw [hstep2] at hle2
  have hc9_eq1 : p1.c9 = p0.c9 := by omega
  have hc9_eq2 : p2.c9 = p0.c9 := by omega
  have hhi0 : p0.hi = 9 := hi_eq_nine_of_c9_pos hc9_0
  have hhi1 : p1.hi = 9 := hi_eq_nine_of_c9_pos hc9_1
  have hhi2 : p2.hi = 9 := hi_eq_nine_of_c9_pos hc9_2
  have hlo0 : p0.lo = 1 := hle0.2 hc9_eq1
  have hlo1 : p1.lo = 1 := hle1.2 (by omega)
  have hlo2 : p2.lo = 1 := hle2.2 (by omega)
  have hb0 := unperturbed_step_basic hhi0 hlo0 hc9_0
  have hb1 := unperturbed_step_basic hhi1 hlo1 hc9_1
  have hb2 := unperturbed_step_basic hhi2 hlo2 hc9_2
  dsimp only at hb0 hb1 hb2
  rw [← hp1] at hb0; rw [← hp2] at hb1; rw [hstep2] at hb2
  have hm9_1 : p1.m9 = p0.m9 := by omega
  have hm9_2 : p2.m9 = p0.m9 := by omega
  have hA5_0 : p0.m9 + 1 ≤ p0.A5 := hb0.2 hm9_1 hlo1
  have hA5_1 : p0.m9 + 1 ≤ p1.A5 := by rw [← hm9_1]; exact hb1.2 (by omega) hlo2
  have hA5_2 : p0.m9 + 1 ≤ p2.A5 := by rw [← hm9_2]; exact hb2.2 (by omega) hlo0
  have hA7_0 : p0.m9 + 1 ≤ p0.A7 := unperturbed_step_A5_ge hhi0 hlo0 hc9_0 hA5_0 (by rwa [← hp1])
  have hA7_1 : p0.m9 + 1 ≤ p1.A7 := by
    rw [← hm9_1]; exact unperturbed_step_A5_ge hhi1 hlo1 hc9_1 (by omega) (by rw [← hp2]; omega)
  have hA7_2 : p0.m9 + 1 ≤ p2.A7 := by
    rw [← hm9_2]; exact unperturbed_step_A5_ge hhi2 hlo2 hc9_2 (by omega) (by rw [hstep2]; omega)
  have he0 := unperturbed_step_eqs hhi0 hlo0 hc9_0 hA5_0 hA7_0
  have he1 := unperturbed_step_eqs hhi1 hlo1 hc9_1 (by omega) (by omega)
  have he2 := unperturbed_step_eqs hhi2 hlo2 hc9_2 (by omega) (by omega)
  dsimp only at he0 he1 he2
  rw [← hp1] at he0; rw [← hp2, hm9_1] at he1; rw [hm9_2, hstep2] at he2
  have hge_all : p0.m9 ≤ p0.A8 ∧ p0.m9 ≤ p0.A6 ∧ p0.m9 ≤ p1.A8 ∧ p0.m9 ≤ p1.A6 ∧
      p0.m9 ≤ p2.A8 ∧ p0.m9 ≤ p2.A6 := by
    have hstep_min (a8 a6 a5 a8' a7' a6' D : ℕ)
        (h5 : D + 1 ≤ a5) (h7 : D + 1 ≤ a7')
        (he8 : a8' = min a8 D + (a5 - D))
        (he7 : a7' = (a8 - D) + (D - a8) + min a6 D)
        (he6 : a6' = min a8 D + (a6 - D) + (D - a6)) :
        min (min a8 D) a6 ≤ min (min a8' D) a6' ∧
        (min (min a8 D) a6 = min (min a8' D) a6' → min (min a8 D) a6 < D →
          a6 = D ∧ a8 < D ∧ a6' = a8 ∧ a8 + 1 ≤ a8') := by
      omega
    have hm0 := hstep_min p0.A8 p0.A6 p0.A5 p1.A8 p1.A7 p1.A6 p0.m9 hA5_0 hA7_1 he0.1 he0.2.1 he0.2.2.1
    have hm1 := hstep_min p1.A8 p1.A6 p1.A5 p2.A8 p2.A7 p2.A6 p0.m9 hA5_1 hA7_2 he1.1 he1.2.1 he1.2.2.1
    have hm2 := hstep_min p2.A8 p2.A6 p2.A5 p0.A8 p0.A7 p0.A6 p0.m9 hA5_2 hA7_0 he2.1 he2.2.1 he2.2.2.1
    clear * - hm0 hm1 hm2
    omega
  have hp0_eq : p0 = ⟨p0.c9, p0.m9, p2.A8 - p0.m9, p0.m9, p2.A7 - p0.m9, p0.m9,
      p2.A6 - p0.m9, p0.m9, p2.A5 - p0.m9, p0.m9⟩ := by
    rw [← hstep2, p2.nT_nC (by unfold DC.r; omega),
      digitCount_of_hi9_lo1 hhi2 hlo2, hc9_eq2, hm9_2,
      nextFromCounts_unperturbed _ _ _ _ _ _ hge_all.2.2.2.2.1 (by omega) hge_all.2.2.2.2.2 (by omega)]
  have hA8_2 : p0.m9 + 1 ≤ p2.A8 := by omega
  have hA7_2' : p0.m9 + 1 ≤ p2.A7 := hA7_2
  have hA5_2' : p0.m9 + 1 ≤ p2.A5 := hA5_2
  refine ⟨p0.c9 - 1, p2.A8 - p0.m9 - 1, p2.A7 - p0.m9 - 1, p2.A5 - p0.m9 - 1, p2.A6 - p0.m9, p0.m9, ?_, ?_⟩
  · conv_lhs => rw [hp0_eq]
    unfold famB; congr 1 <;> (clear * - hc9_0 hA8_2 hA7_2' hA5_2'; omega)
  · rintro ⟨huv, hvw⟩
    have hp0_fam : p0 = famB (p0.c9 - 1) (p2.A8 - p0.m9 - 1) (p2.A7 - p0.m9 - 1)
        (p2.A5 - p0.m9 - 1) (p2.A6 - p0.m9) p0.m9 := by
      conv_lhs => rw [hp0_eq]
      unfold famB; congr 1 <;> (clear * - hc9_0 hA8_2 hA7_2' hA5_2'; omega)
    have hfix : (famB (p0.c9 - 1) (p2.A8 - p0.m9 - 1) (p2.A7 - p0.m9 - 1)
        (p2.A5 - p0.m9 - 1) (p2.A6 - p0.m9) p0.m9).nextT =
        famB (p0.c9 - 1) (p2.A8 - p0.m9 - 1) (p2.A7 - p0.m9 - 1)
        (p2.A5 - p0.m9 - 1) (p2.A6 - p0.m9) p0.m9 := by
      rw [famB_nextT, huv, hvw]
    rw [← hp0_fam, ← hp1] at hfix
    exact hne1 hfix

/-! ## Section 6: Universal Prefix/Suffix Identities & Completeness Case 2A (m9 = 0 -> Family A) -/

private theorem hi_ge_lo {p : DC} (hr : 1 ≤ p.r) : p.lo ≤ p.hi := by
  unfold DC.hi DC.lo DC.r at *
  split_ifs <;> omega

private theorem c_hi {p : DC} (hr : 1 ≤ p.r) :
    (p.hi = 9 → 1 ≤ p.c9) ∧ (p.hi = 8 → 1 ≤ p.c8) ∧ (p.hi = 7 → 1 ≤ p.c7) ∧
    (p.hi = 6 → 1 ≤ p.c6) ∧ (p.hi = 5 → 1 ≤ p.c5) ∧ (p.hi = 4 → 1 ≤ p.c4) ∧
    (p.hi = 3 → 1 ≤ p.c3) ∧ (p.hi = 2 → 1 ≤ p.c2) ∧ (p.hi = 1 → 1 ≤ p.c1) := by
  unfold DC.hi DC.r at *
  split_ifs <;> omega

private theorem c_lo {p : DC} (hr : 1 ≤ p.r) :
    (p.lo = 9 → 1 ≤ p.c9) ∧ (p.lo = 8 → 1 ≤ p.c8) ∧ (p.lo = 7 → 1 ≤ p.c7) ∧
    (p.lo = 6 → 1 ≤ p.c6) ∧ (p.lo = 5 → 1 ≤ p.c5) ∧ (p.lo = 4 → 1 ≤ p.c4) ∧
    (p.lo = 3 → 1 ≤ p.c3) ∧ (p.lo = 2 → 1 ≤ p.c2) ∧ (p.lo = 1 → 1 ≤ p.c1) := by
  unfold DC.lo DC.r at *
  split_ifs <;> omega

private theorem c0_hi {p : DC} :
    (p.hi < 9 → p.c9 = 0) ∧ (p.hi < 8 → p.c8 = 0) ∧ (p.hi < 7 → p.c7 = 0) ∧
    (p.hi < 6 → p.c6 = 0) ∧ (p.hi < 5 → p.c5 = 0) ∧ (p.hi < 4 → p.c4 = 0) ∧
    (p.hi < 3 → p.c3 = 0) ∧ (p.hi < 2 → p.c2 = 0) := by
  unfold DC.hi
  split_ifs <;> omega

private theorem c0_lo {p : DC} :
    (1 < p.lo → p.c1 = 0) ∧ (2 < p.lo → p.c2 = 0) ∧ (3 < p.lo → p.c3 = 0) ∧
    (4 < p.lo → p.c4 = 0) ∧ (5 < p.lo → p.c5 = 0) ∧ (6 < p.lo → p.c6 = 0) ∧
    (7 < p.lo → p.c7 = 0) ∧ (8 < p.lo → p.c8 = 0) := by
  unfold DC.lo
  split_ifs <;> omega

private def baseDigitCount (p : DC) : Fin 10 → ℕ
  | ⟨0, _⟩ => p.c9
  | ⟨1, _⟩ => p.A8
  | ⟨2, _⟩ => p.A7
  | ⟨3, _⟩ => p.A6
  | ⟨4, _⟩ => p.A5
  | ⟨5, _⟩ => p.A5
  | ⟨6, _⟩ => p.A6
  | ⟨7, _⟩ => p.A7
  | ⟨8, _⟩ => p.A8
  | ⟨9, _⟩ => p.c9 + p.m9

private theorem digitCount_add_eq {p : DC} (hr : 1 ≤ p.r) (d : Fin 10) :
    p.dC d + (if 9 - p.hi = d.val then 1 else 0) + (if p.lo = d.val then 1 else 0) =
      baseDigitCount p d + (if 10 - p.hi = d.val then 1 else 0) + (if p.lo - 1 = d.val then 1 else 0) := by
  have hhi := c_hi hr
  have hlo := c_lo hr
  have hhi1 := hi_ge_one (p := p); have hhi9 := hi9 (p := p)
  have hlo1 := lo1 (p := p); have hlo9 := lo_le_nine (p := p)
  have hge : (if 9 - p.hi = d.val then 1 else 0) + (if p.lo = d.val then 1 else 0) ≤ baseDigitCount p d := by
    fin_cases d <;> dsimp only [baseDigitCount, DC.A8, DC.A7, DC.A6, DC.A5]
    · have h1 := hhi.1; clear * - h1 hhi1 hhi9 hlo1; split_ifs <;> omega
    · have h1 := hhi.2.1; have h2 := hlo.2.2.2.2.2.2.2.2; clear * - h1 h2 hhi1 hhi9; split_ifs <;> omega
    · have h1 := hhi.2.2.1; have h2 := hlo.2.2.2.2.2.2.2.1; clear * - h1 h2 hhi1 hhi9; split_ifs <;> omega
    · have h1 := hhi.2.2.2.1; have h2 := hlo.2.2.2.2.2.2.1; clear * - h1 h2 hhi1 hhi9; split_ifs <;> omega
    · have h1 := hhi.2.2.2.2.1; have h2 := hlo.2.2.2.2.2.1; clear * - h1 h2 hhi1 hhi9; split_ifs <;> omega
    · have h1 := hhi.2.2.2.2.2.1; have h2 := hlo.2.2.2.2.1; clear * - h1 h2 hhi1 hhi9; split_ifs <;> omega
    · have h1 := hhi.2.2.2.2.2.2.1; have h2 := hlo.2.2.2.1; clear * - h1 h2 hhi1 hhi9; split_ifs <;> omega
    · have h1 := hhi.2.2.2.2.2.2.2.1; have h2 := hlo.2.2.1; clear * - h1 h2 hhi1 hhi9; split_ifs <;> omega
    · have h1 := hhi.2.2.2.2.2.2.2.2; have h2 := hlo.2.1; clear * - h1 h2 hhi1 hhi9; split_ifs <;> omega
    · have h1 := hlo.1; clear * - h1 hhi1 hhi9 hlo9; split_ifs <;> omega
  have hdef : p.dC d =
      baseDigitCount p d + (if d.val = 10 - p.hi then 1 else 0) + (if d.val = p.lo - 1 then 1 else 0) -
        (if d.val = 9 - p.hi then 1 else 0) - (if d.val = p.lo then 1 else 0) := by
    unfold DC.dC
    fin_cases d <;> rfl
  have hge' : (if d.val = 9 - p.hi then 1 else 0) + (if d.val = p.lo then 1 else 0) ≤ baseDigitCount p d := by
    simpa only [eq_comm] using hge
  rw [hdef]
  simp only [eq_comm (b := d.val)]
  clear * - hge'; omega

private theorem prefL_digitCount {p : DC} (hr : 1 ≤ p.r) :
    let c := p.dC
    pL c 0 = 0 ∧
    pL c 1 + (if p.hi = 9 then 1 else 0) = p.c9 + (if p.lo = 1 then 1 else 0) ∧
    pL c 2 + (if p.hi = 8 then 1 else 0) = p.c9 + p.A8 + (if p.lo = 2 then 1 else 0) ∧
    pL c 3 + (if p.hi = 7 then 1 else 0) = p.c9 + p.A8 + p.A7 + (if p.lo = 3 then 1 else 0) ∧
    pL c 4 + (if p.hi = 6 then 1 else 0) = p.c9 + p.A8 + p.A7 + p.A6 + (if p.lo = 4 then 1 else 0) ∧
    pL c 5 + (if p.hi = 5 then 1 else 0) = p.r + (if p.lo = 5 then 1 else 0) ∧
    pL c 10 = 2 * p.r + p.m9 := by
  have d0 := digitCount_add_eq hr 0
  have d1 := digitCount_add_eq hr 1
  have d2 := digitCount_add_eq hr 2
  have d3 := digitCount_add_eq hr 3
  have d4 := digitCount_add_eq hr 4
  dsimp only [baseDigitCount] at d0 d1 d2 d3 d4
  simp only [show (0 : Fin 10).val = 0 from rfl, show (1 : Fin 10).val = 1 from rfl,
    show (2 : Fin 10).val = 2 from rfl, show (3 : Fin 10).val = 3 from rfl,
    show (4 : Fin 10).val = 4 from rfl] at d0 d1 d2 d3 d4
  have hhi1 := hi_ge_one (p := p); have hhi9 := hi9 (p := p)
  have hlo1 := lo1 (p := p); have hlo9 := lo_le_nine (p := p)
  have hsumr : p.c9 + p.A8 + p.A7 + p.A6 + p.A5 = p.r := by
    unfold DC.r DC.A8 DC.A7 DC.A6 DC.A5; omega
  have h10 : pL p.dC 10 = 2 * p.r + p.m9 := by
    have := prefL_digitCount_ten hr; simpa [DC.len] using this
  have hiff (a b : Prop) [Decidable a] [Decidable b] (h : a ↔ b) :
      (if a then (1 : ℕ) else 0) = if b then 1 else 0 := by simp [h]
  have hL1 : pL p.dC 1 + (if p.hi = 9 then 1 else 0) = p.c9 + (if p.lo = 1 then 1 else 0) := by
    change p.dC 0 + _ = _
    rw [hiff (9 - p.hi = 0) (p.hi = 9) (by omega), hiff (10 - p.hi = 0) False ⟨by omega, False.elim⟩,
      hiff (p.lo = 0) False ⟨by omega, False.elim⟩, hiff (p.lo - 1 = 0) (p.lo = 1) (by omega)] at d0
    simp only [↓reduceIte] at d0; omega
  have hL2 : pL p.dC 2 + (if p.hi = 8 then 1 else 0) = p.c9 + p.A8 + (if p.lo = 2 then 1 else 0) := by
    change pL p.dC 1 + p.dC 1 + _ = _
    rw [hiff (9 - p.hi = 1) (p.hi = 8) (by omega), hiff (10 - p.hi = 1) (p.hi = 9) (by omega),
      hiff (p.lo - 1 = 1) (p.lo = 2) (by omega)] at d1
    clear * - hL1 d1; omega
  have hL3 : pL p.dC 3 + (if p.hi = 7 then 1 else 0) = p.c9 + p.A8 + p.A7 + (if p.lo = 3 then 1 else 0) := by
    change pL p.dC 2 + p.dC 2 + _ = _
    rw [hiff (9 - p.hi = 2) (p.hi = 7) (by omega), hiff (10 - p.hi = 2) (p.hi = 8) (by omega),
      hiff (p.lo - 1 = 2) (p.lo = 3) (by omega)] at d2
    clear * - hL2 d2; omega
  have hL4 : pL p.dC 4 + (if p.hi = 6 then 1 else 0) = p.c9 + p.A8 + p.A7 + p.A6 + (if p.lo = 4 then 1 else 0) := by
    change pL p.dC 3 + p.dC 3 + _ = _
    rw [hiff (9 - p.hi = 3) (p.hi = 6) (by omega), hiff (10 - p.hi = 3) (p.hi = 7) (by omega),
      hiff (p.lo - 1 = 3) (p.lo = 4) (by omega)] at d3
    clear * - hL3 d3; omega
  have hL5 : pL p.dC 5 + (if p.hi = 5 then 1 else 0) = p.r + (if p.lo = 5 then 1 else 0) := by
    change pL p.dC 4 + p.dC 4 + _ = _
    rw [hiff (9 - p.hi = 4) (p.hi = 5) (by omega), hiff (10 - p.hi = 4) (p.hi = 6) (by omega),
      hiff (p.lo - 1 = 4) (p.lo = 5) (by omega)] at d4
    clear * - hL4 d4 hsumr; omega
  exact ⟨rfl, hL1, hL2, hL3, hL4, hL5, h10⟩

private theorem suffR_digitCount {p : DC} (hr : 1 ≤ p.r) :
    let c := p.dC
    sR c 10 = 0 ∧
    sR c 9 + (if p.lo = 9 then 1 else 0) = p.c9 + p.m9 + (if p.hi = 1 then 1 else 0) ∧
    sR c 8 + (if p.lo = 8 then 1 else 0) = p.c9 + p.A8 + p.m9 + (if p.hi = 2 then 1 else 0) ∧
    sR c 7 + (if p.lo = 7 then 1 else 0) = p.c9 + p.A8 + p.A7 + p.m9 + (if p.hi = 3 then 1 else 0) ∧
    sR c 6 + (if p.lo = 6 then 1 else 0) = p.c9 + p.A8 + p.A7 + p.A6 + p.m9 + (if p.hi = 4 then 1 else 0) ∧
    sR c 5 + (if p.lo = 5 then 1 else 0) = p.r + p.m9 + (if p.hi = 5 then 1 else 0) := by
  have d5 := digitCount_add_eq hr 5
  have d6 := digitCount_add_eq hr 6
  have d7 := digitCount_add_eq hr 7
  have d8 := digitCount_add_eq hr 8
  have d9 := digitCount_add_eq hr 9
  dsimp only [baseDigitCount] at d5 d6 d7 d8 d9
  simp only [show (5 : Fin 10).val = 5 from rfl, show (6 : Fin 10).val = 6 from rfl,
    show (7 : Fin 10).val = 7 from rfl, show (8 : Fin 10).val = 8 from rfl,
    show (9 : Fin 10).val = 9 from rfl] at d5 d6 d7 d8 d9
  have hhi1 := hi_ge_one (p := p); have hhi9 := hi9 (p := p)
  have hlo1 := lo1 (p := p); have hlo9 := lo_le_nine (p := p)
  have hsumr : p.c9 + p.A8 + p.A7 + p.A6 + p.A5 = p.r := by
    unfold DC.r DC.A8 DC.A7 DC.A6 DC.A5; omega
  have hiff (a b : Prop) [Decidable a] [Decidable b] (h : a ↔ b) :
      (if a then (1 : ℕ) else 0) = if b then 1 else 0 := by simp [h]
  have hR9 : sR p.dC 9 + (if p.lo = 9 then 1 else 0) = p.c9 + p.m9 + (if p.hi = 1 then 1 else 0) := by
    have hs : sR p.dC 9 = p.dC 9 := by simp only [sR, pL]; omega
    rw [hs]
    rw [hiff (9 - p.hi = 9) False ⟨by omega, False.elim⟩, hiff (10 - p.hi = 9) (p.hi = 1) (by omega),
      hiff (p.lo - 1 = 9) False ⟨by omega, False.elim⟩] at d9
    simp only [↓reduceIte] at d9; clear * - d9; omega
  have hR8 : sR p.dC 8 + (if p.lo = 8 then 1 else 0) = p.c9 + p.A8 + p.m9 + (if p.hi = 2 then 1 else 0) := by
    have hs : sR p.dC 8 = sR p.dC 9 + p.dC 8 := by simp only [sR, pL]; omega
    rw [hs]
    rw [hiff (9 - p.hi = 8) (p.hi = 1) (by omega), hiff (10 - p.hi = 8) (p.hi = 2) (by omega),
      hiff (p.lo - 1 = 8) (p.lo = 9) (by omega)] at d8
    clear * - hR9 d8; omega
  have hR7 : sR p.dC 7 + (if p.lo = 7 then 1 else 0) = p.c9 + p.A8 + p.A7 + p.m9 + (if p.hi = 3 then 1 else 0) := by
    have hs : sR p.dC 7 = sR p.dC 8 + p.dC 7 := by simp only [sR, pL]; omega
    rw [hs]
    rw [hiff (9 - p.hi = 7) (p.hi = 2) (by omega), hiff (10 - p.hi = 7) (p.hi = 3) (by omega),
      hiff (p.lo - 1 = 7) (p.lo = 8) (by omega)] at d7
    clear * - hR8 d7; omega
  have hR6 : sR p.dC 6 + (if p.lo = 6 then 1 else 0) = p.c9 + p.A8 + p.A7 + p.A6 + p.m9 + (if p.hi = 4 then 1 else 0) := by
    have hs : sR p.dC 6 = sR p.dC 7 + p.dC 6 := by simp only [sR, pL]; omega
    rw [hs]
    rw [hiff (9 - p.hi = 6) (p.hi = 3) (by omega), hiff (10 - p.hi = 6) (p.hi = 4) (by omega),
      hiff (p.lo - 1 = 6) (p.lo = 7) (by omega)] at d6
    clear * - hR7 d6; omega
  have hR5 : sR p.dC 5 + (if p.lo = 5 then 1 else 0) = p.r + p.m9 + (if p.hi = 5 then 1 else 0) := by
    have hs : sR p.dC 5 = sR p.dC 6 + p.dC 5 := by simp only [sR, pL]; omega
    rw [hs]
    rw [hiff (9 - p.hi = 5) (p.hi = 4) (by omega), hiff (10 - p.hi = 5) (p.hi = 5) (by omega),
      hiff (p.lo - 1 = 5) (p.lo = 6) (by omega)] at d5
    clear * - hR6 d5 hsumr; omega
  exact ⟨by unfold sR; omega, hR9, hR8, hR7, hR6, hR5⟩

private theorem psDC {p : DC} (hr : 1 ≤ p.r) :
    let c := p.dC
    pL c 0 = 0 ∧
    pL c 1 + (if p.hi = 9 then 1 else 0) = p.c9 + (if p.lo = 1 then 1 else 0) ∧
    pL c 2 + (if p.hi = 8 then 1 else 0) = p.c9 + p.A8 + (if p.lo = 2 then 1 else 0) ∧
    pL c 3 + (if p.hi = 7 then 1 else 0) = p.c9 + p.A8 + p.A7 + (if p.lo = 3 then 1 else 0) ∧
    pL c 4 + (if p.hi = 6 then 1 else 0) = p.c9 + p.A8 + p.A7 + p.A6 + (if p.lo = 4 then 1 else 0) ∧
    pL c 5 + (if p.hi = 5 then 1 else 0) = p.r + (if p.lo = 5 then 1 else 0) ∧
    pL c 10 = 2 * p.r + p.m9 ∧
    sR c 10 = 0 ∧
    sR c 9 + (if p.lo = 9 then 1 else 0) = p.c9 + p.m9 + (if p.hi = 1 then 1 else 0) ∧
    sR c 8 + (if p.lo = 8 then 1 else 0) = p.c9 + p.A8 + p.m9 + (if p.hi = 2 then 1 else 0) ∧
    sR c 7 + (if p.lo = 7 then 1 else 0) = p.c9 + p.A8 + p.A7 + p.m9 + (if p.hi = 3 then 1 else 0) ∧
    sR c 6 + (if p.lo = 6 then 1 else 0) = p.c9 + p.A8 + p.A7 + p.A6 + p.m9 + (if p.hi = 4 then 1 else 0) ∧
    sR c 5 + (if p.lo = 5 then 1 else 0) = p.r + p.m9 + (if p.hi = 5 then 1 else 0) := by
  have hL := prefL_digitCount hr
  have hR := suffR_digitCount hr
  exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2,
    hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2⟩

private theorem hi_five_iff_lo_five_of_m9_zero {p : DC} (hr : 1 ≤ p.r)
    (hm0 : p.m9 = 0) (hm1 : p.nextT.m9 = 0) : p.hi = 5 ↔ p.lo = 5 := by
  have hps := psDC hr
  dsimp only at hps
  rcases hps with ⟨_, _, _, _, hL4, hL5, hL10, _, _, _, _, hR6, hR5⟩
  set c := p.dC
  have hslen : (sCnt c).length = 2 * p.r := by
    rw [sortedOfCounts_length]; have : pL c 10 = 2 * p.r := by omega
    simpa [pL] using this
  have hlen_d : (dLst (sCnt c)).length = p.r := by
    simp [dLst, hslen]
  have hqr : p.nextT.r = p.r := by
    have := nT_len hr; simp only [DC.len] at this; omega
  have hpos_all : ∀ i (hi : i < p.r), 0 < (dLst (sCnt c))[i]'(by omega) := by
    intro i hi
    by_contra h0
    have hzero : (dLst (sCnt c))[i]'(by omega) = 0 := by omega
    have hlt_ds : ∀ x ∈ dLst (sCnt c), x ≤ 9 := by
      intro x hx; rw [List.mem_iff_getElem] at hx; rcases hx with ⟨j, hj, rfl⟩
      simp only [dLst, List.getElem_map, List.getElem_range]
      have hj2 : (sCnt c).length - 1 - j < (sCnt c).length := by
        simp [dLst] at hj; omega
      rw [getElem!_pos (sCnt c) _ hj2]
      have := sortedOfCounts_getElem_le_nine c hj2; omega
    have hf := filter_pos_length_eq_sum_count (dLst (sCnt c)) hlt_ds
    have hqr2 : ((dLst (sCnt c)).filter (fun x => decide (0 < x))).length = p.nextT.r := by
      rw [p.nT_nC hr, ← diffCountOfSorted_sortedOfCounts c]; exact hf
    have hcard := card_range_filter_pos (dLst (sCnt c))
    have hlt_card : ((Finset.range (dLst (sCnt c)).length).filter
        (fun j => 0 < (dLst (sCnt c))[j]!)).card <
        (Finset.range (dLst (sCnt c)).length).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hmem : i ∈ (Finset.range (dLst (sCnt c)).length).filter
          (fun j => 0 < (dLst (sCnt c))[j]!) := by
        rw [heq, Finset.mem_range]; omega
      simp only [Finset.mem_filter] at hmem
      rw [getElem!_pos _ _ (by omega)] at hmem
      omega
    rw [Finset.card_range, hlen_d] at hlt_card
    rw [hlen_d] at hcard
    clear * - hlt_card hcard hqr2 hqr; omega
  have hmid := hpos_all (p.r - 1) (by omega)
  simp only [dLst, List.getElem_map, List.getElem_range] at hmid
  rw [getElem!_pos (sCnt c) _ (by omega), getElem!_pos (sCnt c) _ (by omega)] at hmid
  have hsumr : p.c9 + p.A8 + p.A7 + p.A6 + p.A5 = p.r := by
    unfold DC.r DC.A8 DC.A7 DC.A6 DC.A5; omega
  have hhi_pos := c_hi hr
  have hlo_pos := c_lo hr
  have hA5_hi5 : p.hi = 5 → 1 ≤ p.A5 := fun h => by unfold DC.A5; have := hhi_pos.2.2.2.2.1 h; omega
  have hA5_lo5 : p.lo = 5 → 1 ≤ p.A5 := fun h => by unfold DC.A5; have := hlo_pos.2.2.2.2.1 h; omega
  constructor
  · intro hhi5
    by_contra hlo5
    have hL5' : pL c 5 = p.r - 1 := by rw [if_pos hhi5, if_neg hlo5] at hL5; omega
    have hR5' : sR c 5 = p.r + 1 := by rw [if_pos hhi5, if_neg hlo5] at hR5; omega
    have hL6' : p.r + 1 ≤ pL c 6 := by
      have h5 := hA5_hi5 hhi5
      have : sR c 6 = pL c 10 - pL c 6 := rfl
      have h6lt : sR c 6 ≤ p.r - 1 := by
        split_ifs at hR6 <;> omega
      have hle10 := pL_m c (show 6 ≤ 10 by decide) (le_refl 10)
      omega
    have hs1 : (sCnt c)[p.r - 1]'(by omega) = 5 :=
      (sortedOfCounts_getElem_eq c (by omega) ⟨5, by decide⟩).mpr (by
        change pL c 5 ≤ p.r - 1 ∧ p.r - 1 < pL c 6; clear * - hL5' hL6' hr; omega)
    have hs2 : (sCnt c)[(sCnt c).length - 1 - (p.r - 1)]'(by omega) = 5 :=
      (sortedOfCounts_getElem_eq c (by omega) ⟨5, by decide⟩).mpr (by
        change pL c 5 ≤ _ ∧ _ < pL c 6; clear * - hL5' hL6' hslen hr; omega)
    clear * - hmid hs1 hs2; omega
  · intro hlo5
    by_contra hhi5
    have hL5' : pL c 5 = p.r + 1 := by rw [if_neg hhi5, if_pos hlo5] at hL5; omega
    have hL4' : pL c 4 ≤ p.r - 1 := by
      have h5 := hA5_lo5 hlo5
      clear * - hL4 h5 hsumr hlo5; split_ifs at hL4 <;> omega
    have hs1 : (sCnt c)[p.r - 1]'(by omega) = 4 :=
      (sortedOfCounts_getElem_eq c (by omega) ⟨4, by decide⟩).mpr (by
        change pL c 4 ≤ p.r - 1 ∧ p.r - 1 < pL c 5; clear * - hL4' hL5' hr; omega)
    have hs2 : (sCnt c)[(sCnt c).length - 1 - (p.r - 1)]'(by omega) = 4 :=
      (sortedOfCounts_getElem_eq c (by omega) ⟨4, by decide⟩).mpr (by
        change pL c 4 ≤ _ ∧ _ < pL c 5; clear * - hL4' hL5' hslen hr; omega)
    clear * - hmid hs1 hs2; omega

private def dAlpha (hi lo k : ℕ) : ℤ :=
  (if lo = k then 1 else 0) - (if hi = 10 - k then 1 else 0)

private def dBeta (hi lo k : ℕ) : ℤ :=
  (if hi = k then 1 else 0) - (if lo = 10 - k then 1 else 0)

private def dZ (hi lo : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  let a1 := dAlpha hi lo 1; let b1 := dBeta hi lo 1
  let a2 := dAlpha hi lo 2; let b2 := dBeta hi lo 2
  let a3 := dAlpha hi lo 3; let b3 := dBeta hi lo 3
  let a4 := dAlpha hi lo 4; let b4 := dBeta hi lo 4
  (min a1 b1, max (a1 - b1) (b1 - a1), min a2 b2 - max a1 b1, max (a2 - b2) (b2 - a2),
   min a3 b3 - max a2 b2, max (a3 - b3) (b3 - a3), min a4 b4 - max a3 b3, max (a4 - b4) (b4 - a4), -max a4 b4)

private theorem nextT_of_m9_zero_aux (c : Fin 10 → ℕ) (hi lo c9 A8 A7 A6 A5 : ℕ)
    (hL0 : pL c 0 = 0)
    (hL1 : (pL c 1 : ℤ) = c9 + dAlpha hi lo 1)
    (hL2 : (pL c 2 : ℤ) = c9 + A8 + dAlpha hi lo 2)
    (hL3 : (pL c 3 : ℤ) = c9 + A8 + A7 + dAlpha hi lo 3)
    (hL4 : (pL c 4 : ℤ) = c9 + A8 + A7 + A6 + dAlpha hi lo 4)
    (hL5 : pL c 5 = c9 + A8 + A7 + A6 + A5)
    (hL10 : pL c 10 = 2 * (c9 + A8 + A7 + A6 + A5))
    (hR10 : sR c 10 = 0)
    (hR9 : (sR c 9 : ℤ) = c9 + dBeta hi lo 1)
    (hR8 : (sR c 8 : ℤ) = c9 + A8 + dBeta hi lo 2)
    (hR7 : (sR c 7 : ℤ) = c9 + A8 + A7 + dBeta hi lo 3)
    (hR6 : (sR c 6 : ℤ) = c9 + A8 + A7 + A6 + dBeta hi lo 4)
    (hR5 : sR c 5 = c9 + A8 + A7 + A6 + A5)
    (h18 : pL c 1 ≤ sR c 8) (h29 : sR c 9 ≤ pL c 2)
    (h27 : pL c 2 ≤ sR c 7) (h38 : sR c 8 ≤ pL c 3)
    (h36 : pL c 3 ≤ sR c 6) (h47 : sR c 7 ≤ pL c 4) :
    let q := nCnt c
    let d := dZ hi lo
    (q.c9 : ℤ) = c9 + d.1 ∧ (q.c8 : ℤ) = d.2.1 ∧ (q.c7 : ℤ) = A8 + d.2.2.1 ∧
    (q.c6 : ℤ) = d.2.2.2.1 ∧ (q.c5 : ℤ) = A7 + d.2.2.2.2.1 ∧ (q.c4 : ℤ) = d.2.2.2.2.2.1 ∧
    (q.c3 : ℤ) = A6 + d.2.2.2.2.2.2.1 ∧ (q.c2 : ℤ) = d.2.2.2.2.2.2.2.1 ∧
    (q.c1 : ℤ) = A5 + d.2.2.2.2.2.2.2.2 := by
  have hhi0 {a b : ℕ} (ha : 5 ≤ a) (ha10 : a ≤ 10) : pOv c a b = 0 :=
    pairOv_zero_of_pref_ge_half (by have := pL_m c ha ha10; omega)
  have hlo0 {a b : ℕ} (hb : b ≤ 4) : pOv c a b = 0 :=
    pOv0_h (by have := sR_a c (show b + 1 ≤ 5 by omega) (by omega); omega)
  have hLle (k : ℕ) (hk : k ≤ 5) : pL c k ≤ pL c 10 / 2 := by
    have := pL_m c hk (by decide); omega
  have hRle (k : ℕ) (hk1 : 5 ≤ k) (hk2 : k ≤ 10) : sR c k ≤ pL c 10 / 2 := by
    have := sR_a c hk1 hk2; omega
  have z07 : pOv c 0 7 = 0 := pairOv_zero_of_pref_le_suff h18
  have z06 : pOv c 0 6 = 0 := pairOv_zero_of_pref_le_suff (le_trans h18 (sR_a c (by decide) (by decide)))
  have z05 : pOv c 0 5 = 0 := pairOv_zero_of_pref_le_suff (le_trans h18 (sR_a c (by decide) (by decide)))
  have z16 : pOv c 1 6 = 0 := pairOv_zero_of_pref_le_suff h27
  have z15 : pOv c 1 5 = 0 := pairOv_zero_of_pref_le_suff (le_trans h27 (sR_a c (by decide) (by decide)))
  have z25 : pOv c 2 5 = 0 := pairOv_zero_of_pref_le_suff h36
  have z29 : pOv c 2 9 = 0 := pairOv_zero_of_suff_le_pref h29
  have z39 : pOv c 3 9 = 0 := pairOv_zero_of_suff_le_pref (le_trans h29 (pL_m c (by decide) (by decide)))
  have z49 : pOv c 4 9 = 0 := pairOv_zero_of_suff_le_pref (le_trans h29 (pL_m c (by decide) (by decide)))
  have z38 : pOv c 3 8 = 0 := pairOv_zero_of_suff_le_pref h38
  have z48 : pOv c 4 8 = 0 := pairOv_zero_of_suff_le_pref (le_trans h38 (pL_m c (by decide) (by decide)))
  have z47 : pOv c 4 7 = 0 := pairOv_zero_of_suff_le_pref h47
  have h09 : pOv c 0 9 = min (pL c 1) (sR c 9) := by
    rw [pairOv_eq_ov (hLle 1 (by decide)) (hRle 9 (by decide) (by decide))]; unfold ov; simp only [Nat.reduceAdd]; rw [hL0, hR10]; omega
  have h08 : pOv c 0 8 = pL c 1 - sR c 9 := by
    rw [pairOv_eq_ov (hLle 1 (by decide)) (hRle 8 (by decide) (by decide))]; unfold ov; simp only [Nat.reduceAdd]; rw [hL0]; clear * - h18; omega
  have h19 : pOv c 1 9 = sR c 9 - pL c 1 := by
    rw [pairOv_eq_ov (hLle 2 (by decide)) (hRle 9 (by decide) (by decide))]; unfold ov; simp only [Nat.reduceAdd]; rw [hR10]; clear * - h29; omega
  have h18p : pOv c 1 8 = min (pL c 2) (sR c 8) - max (pL c 1) (sR c 9) := by
    rw [pairOv_eq_ov (hLle 2 (by decide)) (hRle 8 (by decide) (by decide))]; rfl
  have h17 : pOv c 1 7 = pL c 2 - sR c 8 := by
    rw [pairOv_eq_ov (hLle 2 (by decide)) (hRle 7 (by decide) (by decide))]; unfold ov; simp only [Nat.reduceAdd]; clear * - h18 h27; omega
  have h28 : pOv c 2 8 = sR c 8 - pL c 2 := by
    rw [pairOv_eq_ov (hLle 3 (by decide)) (hRle 8 (by decide) (by decide))]; unfold ov; simp only [Nat.reduceAdd]; clear * - h29 h38; omega
  have h27p : pOv c 2 7 = min (pL c 3) (sR c 7) - max (pL c 2) (sR c 8) := by
    rw [pairOv_eq_ov (hLle 3 (by decide)) (hRle 7 (by decide) (by decide))]; rfl
  have h26 : pOv c 2 6 = pL c 3 - sR c 7 := by
    rw [pairOv_eq_ov (hLle 3 (by decide)) (hRle 6 (by decide) (by decide))]; unfold ov; simp only [Nat.reduceAdd]; clear * - h27 h36; omega
  have h37 : pOv c 3 7 = sR c 7 - pL c 3 := by
    rw [pairOv_eq_ov (hLle 4 (by decide)) (hRle 7 (by decide) (by decide))]; unfold ov; simp only [Nat.reduceAdd]; clear * - h38 h47; omega
  have h36p : pOv c 3 6 = min (pL c 4) (sR c 6) - max (pL c 3) (sR c 7) := by
    rw [pairOv_eq_ov (hLle 4 (by decide)) (hRle 6 (by decide) (by decide))]; rfl
  have h35 : pOv c 3 5 = pL c 4 - sR c 6 := by
    rw [pairOv_eq_ov (hLle 4 (by decide)) (hRle 5 (by decide) (by decide))]; unfold ov; simp only [Nat.reduceAdd]
    have := pL_m c (show 4 ≤ 5 by decide) (by decide); clear * - h36 this hL5 hR5; omega
  have h46 : pOv c 4 6 = sR c 6 - pL c 4 := by
    rw [pairOv_eq_ov (hLle 5 (by decide)) (hRle 6 (by decide) (by decide))]; unfold ov; simp only [Nat.reduceAdd]
    have := sR_a c (show 5 ≤ 6 by decide) (by decide); clear * - h47 this hL5 hR5; omega
  have h45 : pOv c 4 5 = pL c 5 - max (pL c 4) (sR c 6) := by
    rw [pairOv_eq_ov (hLle 5 (by decide)) (hRle 5 (by decide) (by decide))]; unfold ov; simp only [Nat.reduceAdd]; rw [hL5, hR5]; omega
  have hL12 : pL c 1 ≤ pL c 2 := pL_m c (by decide) (by decide)
  have hL23 : pL c 2 ≤ pL c 3 := pL_m c (by decide) (by decide)
  have hL34 : pL c 3 ≤ pL c 4 := pL_m c (by decide) (by decide)
  have hR98 : sR c 9 ≤ sR c 8 := sR_a c (by decide) (by decide)
  have hR87 : sR c 8 ≤ sR c 7 := sR_a c (by decide) (by decide)
  have hR76 : sR c 7 ≤ sR c 6 := sR_a c (by decide) (by decide)
  dsimp only [nCnt, dZ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h09]; clear * - hL1 hR9; omega
  · rw [h08, h19]; clear * - hL1 hR9; omega
  · rw [z07, h18p, z29]; clear * - hL1 hL2 hR9 hR8 h18 h29 hL12 hR98; omega
  · rw [z06, h17, h28, z39]; clear * - hL2 hR8; omega
  · rw [z05, z16, h27p, z38, z49]; clear * - hL2 hL3 hR8 hR7 h27 h38 hL23 hR87; omega
  · rw [hlo0 (by decide), z15, h26, h37, z48, hhi0 (by decide) (by decide)]; clear * - hL3 hR7; omega
  · rw [hlo0 (by decide), hlo0 (by decide), z25, h36p, z47,
      hhi0 (by decide) (by decide), hhi0 (by decide) (by decide)]
    clear * - hL3 hL4 hR7 hR6 h36 h47 hL34 hR76; omega
  · rw [hlo0 (by decide), hlo0 (by decide), hlo0 (by decide), h35, h46,
      hhi0 (by decide) (by decide), hhi0 (by decide) (by decide), hhi0 (by decide) (by decide)]
    clear * - hL4 hR6; omega
  · rw [hlo0 (by decide), hlo0 (by decide), hlo0 (by decide), hlo0 (by decide), h45,
      hhi0 (by decide) (by decide), hhi0 (by decide) (by decide),
      hhi0 (by decide) (by decide), hhi0 (by decide) (by decide)]
    have hL4le : pL c 4 ≤ pL c 5 := pL_m c (by decide) (by decide)
    have hR6le : sR c 6 ≤ sR c 5 := sR_a c (by decide) (by decide)
    clear * - hL4 hL5 hR6 hR5 hL4le hR6le; omega

private theorem nextT_of_m9_zero {p : DC} (hr : 1 ≤ p.r)
    (hm0 : p.m9 = 0) (hm1 : p.nextT.m9 = 0) :
    let q := p.nextT
    let d := dZ p.hi p.lo
    (q.c9 : ℤ) = p.c9 + d.1 ∧ (q.c8 : ℤ) = d.2.1 ∧ (q.c7 : ℤ) = p.A8 + d.2.2.1 ∧
    (q.c6 : ℤ) = d.2.2.2.1 ∧ (q.c5 : ℤ) = p.A7 + d.2.2.2.2.1 ∧ (q.c4 : ℤ) = d.2.2.2.2.2.1 ∧
    (q.c3 : ℤ) = p.A6 + d.2.2.2.2.2.2.1 ∧ (q.c2 : ℤ) = d.2.2.2.2.2.2.2.1 ∧
    (q.c1 : ℤ) = p.A5 + d.2.2.2.2.2.2.2.2 := by
  have h5 := hi_five_iff_lo_five_of_m9_zero hr hm0 hm1
  have hps := psDC hr
  dsimp only at hps
  rcases hps with ⟨hL0, hL1, hL2, hL3, hL4, hL5, hL10, hR10, hR9, hR8, hR7, hR6, hR5⟩
  have hsumr : p.c9 + p.A8 + p.A7 + p.A6 + p.A5 = p.r := by
    unfold DC.r DC.A8 DC.A7 DC.A6 DC.A5; omega
  have hhi_pos := c_hi hr
  have hlo_pos := c_lo hr
  have hA8_hi1 : p.hi = 1 → 1 ≤ p.A8 := fun h => by unfold DC.A8; have := hhi_pos.2.2.2.2.2.2.2.2 h; omega
  have hA8_lo1 : p.lo = 1 → 1 ≤ p.A8 := fun h => by unfold DC.A8; have := hlo_pos.2.2.2.2.2.2.2.2 h; omega
  have hA8_hi8 : p.hi = 8 → 1 ≤ p.A8 := fun h => by unfold DC.A8; have := hhi_pos.2.1 h; omega
  have hA8_lo8 : p.lo = 8 → 1 ≤ p.A8 := fun h => by unfold DC.A8; have := hlo_pos.2.1 h; omega
  have hA7_hi2 : p.hi = 2 → 1 ≤ p.A7 := fun h => by unfold DC.A7; have := hhi_pos.2.2.2.2.2.2.2.1 h; omega
  have hA7_lo2 : p.lo = 2 → 1 ≤ p.A7 := fun h => by unfold DC.A7; have := hlo_pos.2.2.2.2.2.2.2.1 h; omega
  have hA7_hi7 : p.hi = 7 → 1 ≤ p.A7 := fun h => by unfold DC.A7; have := hhi_pos.2.2.1 h; omega
  have hA7_lo7 : p.lo = 7 → 1 ≤ p.A7 := fun h => by unfold DC.A7; have := hlo_pos.2.2.1 h; omega
  have hA6_hi3 : p.hi = 3 → 1 ≤ p.A6 := fun h => by unfold DC.A6; have := hhi_pos.2.2.2.2.2.2.1 h; omega
  have hA6_lo3 : p.lo = 3 → 1 ≤ p.A6 := fun h => by unfold DC.A6; have := hlo_pos.2.2.2.2.2.2.1 h; omega
  have hA6_hi6 : p.hi = 6 → 1 ≤ p.A6 := fun h => by unfold DC.A6; have := hhi_pos.2.2.2.1 h; omega
  have hA6_lo6 : p.lo = 6 → 1 ≤ p.A6 := fun h => by unfold DC.A6; have := hlo_pos.2.2.2.1 h; omega
  have hL5' : pL p.dC 5 = p.c9 + p.A8 + p.A7 + p.A6 + p.A5 := by
    by_cases h : p.hi = 5
    · rw [if_pos h, if_pos (h5.mp h)] at hL5; omega
    · rw [if_neg h, if_neg (fun hl => h (h5.mpr hl))] at hL5; omega
  have hR5' : sR p.dC 5 = p.c9 + p.A8 + p.A7 + p.A6 + p.A5 := by
    by_cases h : p.hi = 5
    · rw [if_pos h, if_pos (h5.mp h)] at hR5; omega
    · rw [if_neg h, if_neg (fun hl => h (h5.mpr hl))] at hR5; omega
  rw [p.nT_nC hr]
  exact nextT_of_m9_zero_aux p.dC p.hi p.lo p.c9 p.A8 p.A7 p.A6 p.A5 hL0
    (by unfold dAlpha; clear * - hL1; split_ifs at hL1 ⊢ <;> omega)
    (by unfold dAlpha; clear * - hL2; split_ifs at hL2 ⊢ <;> omega)
    (by unfold dAlpha; clear * - hL3; split_ifs at hL3 ⊢ <;> omega)
    (by unfold dAlpha; clear * - hL4; split_ifs at hL4 ⊢ <;> omega)
    hL5' (by clear * - hL10 hm0 hsumr; omega) hR10
    (by unfold dBeta; clear * - hR9 hm0; split_ifs at hR9 ⊢ <;> omega)
    (by unfold dBeta; clear * - hR8 hm0; split_ifs at hR8 ⊢ <;> omega)
    (by unfold dBeta; clear * - hR7 hm0; split_ifs at hR7 ⊢ <;> omega)
    (by unfold dBeta; clear * - hR6 hm0; split_ifs at hR6 ⊢ <;> omega)
    hR5'
    (by clear * - hL1 hR8 hm0 hA8_lo1 hA8_lo8; split_ifs at hL1 hR8 <;> (try have := hA8_lo1 ‹_›) <;> (try have := hA8_lo8 ‹_›) <;> omega)
    (by clear * - hR9 hL2 hm0 hA8_hi1 hA8_hi8; split_ifs at hR9 hL2 <;> (try have := hA8_hi1 ‹_›) <;> (try have := hA8_hi8 ‹_›) <;> omega)
    (by clear * - hL2 hR7 hm0 hA7_lo2 hA7_lo7; split_ifs at hL2 hR7 <;> (try have := hA7_lo2 ‹_›) <;> (try have := hA7_lo7 ‹_›) <;> omega)
    (by clear * - hR8 hL3 hm0 hA7_hi2 hA7_hi7; split_ifs at hR8 hL3 <;> (try have := hA7_hi2 ‹_›) <;> (try have := hA7_hi7 ‹_›) <;> omega)
    (by clear * - hL3 hR6 hm0 hA6_lo3 hA6_lo6; split_ifs at hL3 hR6 <;> (try have := hA6_lo3 ‹_›) <;> (try have := hA6_lo6 ‹_›) <;> omega)
    (by clear * - hR7 hL4 hm0 hA6_hi3 hA6_hi6; split_ifs at hR7 hL4 <;> (try have := hA6_hi3 ‹_›) <;> (try have := hA6_hi6 ‹_›) <;> omega)

private def canHaveHL (h l h' l' : ℕ) : Bool :=
  let d := dZ h l
  let okPos (k : ℕ) (v : ℤ) : Bool := decide (v ≤ 0) || (decide (l' ≤ k) && decide (k ≤ h'))
  okPos 9 d.1 && okPos 8 d.2.1 && okPos 7 d.2.2.1 && okPos 6 d.2.2.2.1 &&
  okPos 5 d.2.2.2.2.1 && okPos 4 d.2.2.2.2.2.1 && okPos 3 d.2.2.2.2.2.2.1 &&
  okPos 2 d.2.2.2.2.2.2.2.1 && okPos 1 d.2.2.2.2.2.2.2.2 &&
  (decide (h' ≠ 8) || decide (0 < d.2.1)) &&
  (decide (h' ≠ 6) || decide (0 < d.2.2.2.1)) &&
  (decide (h' ≠ 4) || decide (0 < d.2.2.2.2.2.1)) &&
  (decide (h' ≠ 2) || decide (0 < d.2.2.2.2.2.2.2.1)) &&
  (decide (l' ≠ 8) || decide (0 < d.2.1)) &&
  (decide (l' ≠ 6) || decide (0 < d.2.2.2.1)) &&
  (decide (l' ≠ 4) || decide (0 < d.2.2.2.2.2.1)) &&
  (decide (l' ≠ 2) || decide (0 < d.2.2.2.2.2.2.2.1))

private def validPairZero (h l : ℕ) : Bool :=
  decide (1 ≤ l) && decide (l ≤ h) && decide (h ≤ 9) && decide (h = 5 ↔ l = 5)

private def validTripleZero (h0 l0 h1 l1 h2 l2 : ℕ) : Bool :=
  validPairZero h0 l0 && validPairZero h1 l1 && validPairZero h2 l2 &&
  decide (h0 ≤ 8) &&
  canHaveHL h0 l0 h1 l1 && canHaveHL h1 l1 h2 l2 && canHaveHL h2 l2 h0 l0 &&
  let d0 := dZ h0 l0; let d1 := dZ h1 l1; let d2 := dZ h2 l2
  let c9_1 := d0.1; let c9_2 := c9_1 + d1.1
  decide (0 ≤ c9_1 ∧ c9_1 ≤ 1) && decide (0 ≤ c9_2 ∧ c9_2 ≤ 1) &&
  decide (c9_2 + d2.1 = 0) &&
  decide (h1 = 9 ↔ c9_1 = 1) && decide (h2 = 9 ↔ c9_2 = 1) &&
  decide ((d0.2.2.2.1 + d0.2.2.2.2.2.2.1) + (d1.2.2.2.1 + d1.2.2.2.2.2.2.1) +
    (d2.2.2.2.1 + d2.2.2.2.2.2.2.1) = 0) &&
  decide ((d0.2.1 + d0.2.2.2.2.2.2.2.2) + (d1.2.2.1 + d1.2.2.2.2.2.2.2.1) +
    (d2.2.2.2.2.1 + d2.2.2.2.2.2.1) = 0) &&
  decide ((d0.2.2.1 + d0.2.2.2.2.2.2.2.1) + (d1.2.2.2.2.1 + d1.2.2.2.2.2.1) +
    (d2.2.1 + d2.2.2.2.2.2.2.2.2) = 0) &&
  decide ((d0.2.2.2.2.1 + d0.2.2.2.2.2.1) + (d1.2.1 + d1.2.2.2.2.2.2.2.2) +
    (d2.2.2.1 + d2.2.2.2.2.2.2.2.1) = 0)

private def allValidPairsZero : List (ℕ × ℕ) :=
  [(1,1),(2,1),(2,2),(3,1),(3,2),(3,3),(4,1),(4,2),(4,3),(4,4),(5,5),
   (6,1),(6,2),(6,3),(6,4),(6,6),(7,1),(7,2),(7,3),(7,4),(7,6),(7,7),
   (8,1),(8,2),(8,3),(8,4),(8,6),(8,7),(8,8),
   (9,1),(9,2),(9,3),(9,4),(9,6),(9,7),(9,8),(9,9)]

private theorem mem_allValidPairsZero (h l : Fin 10) (hv : validPairZero h.val l.val = true) :
    (h.val, l.val) ∈ allValidPairsZero := by
  revert h l hv; decide

private def isClassifiedTriple (p0 p1 p2 : ℕ × ℕ) : Bool :=
  (p0 == (6,1) && p1 == (8,1) && p2 == (8,3)) ||
  (p0 == (8,1) && p1 == (8,3) && p2 == (6,1)) ||
  (p0 == (8,3) && p1 == (6,1) && p2 == (8,1)) ||
  ((p0 == (5,5) || p0 == (7,3)) && (p1 == (5,5) || p1 == (7,3)) && (p2 == (5,5) || p2 == (7,3))) ||
  (p0 == (6,2) && p1 == (6,2) && p2 == (6,2)) ||
  (p0 == (4,2) && p1 == (7,2) && p2 == (6,3)) ||
  (p0 == (7,2) && p1 == (6,3) && p2 == (4,2)) ||
  (p0 == (6,3) && p1 == (4,2) && p2 == (7,2)) ||
  (p0 == (7,1) && p1 == (8,3) && (p2 == (6,4) || p2 == (7,3))) ||
  (p0 == (8,3) && (p1 == (6,4) || p1 == (7,3)) && p2 == (7,1)) ||
  ((p0 == (6,4) || p0 == (7,3)) && p1 == (7,1) && p2 == (8,3))

private theorem allValidPairsZero_check :
    ((allValidPairsZero.filter (fun p0 => decide (p0.1 ≤ 8))).all (fun p0 =>
      (allValidPairsZero.filter (fun p1 => canHaveHL p0.1 p0.2 p1.1 p1.2)).all (fun p1 =>
        (allValidPairsZero.filter (fun p2 => canHaveHL p1.1 p1.2 p2.1 p2.2)).all (fun p2 =>
          !validTripleZero p0.1 p0.2 p1.1 p1.2 p2.1 p2.2 || isClassifiedTriple p0 p1 p2)))) = true := by
  decide

private theorem validTripleZero_classify (h0 l0 h1 l1 h2 l2 : Fin 10)
    (hv : validTripleZero h0.val l0.val h1.val l1.val h2.val l2.val = true) :
    isClassifiedTriple (h0.val, l0.val) (h1.val, l1.val) (h2.val, l2.val) = true := by
  have hvp : validPairZero h0.val l0.val = true ∧ validPairZero h1.val l1.val = true ∧
      validPairZero h2.val l2.val = true ∧ h0.val ≤ 8 ∧
      canHaveHL h0.val l0.val h1.val l1.val = true ∧
      canHaveHL h1.val l1.val h2.val l2.val = true := by
    unfold validTripleZero at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    tauto
  have hm0 : (h0.val, l0.val) ∈ allValidPairsZero.filter (fun p0 => decide (p0.1 ≤ 8)) := by
    simp [List.mem_filter, mem_allValidPairsZero h0 l0 hvp.1, hvp.2.2.2.1]
  have hm1 : (h1.val, l1.val) ∈ allValidPairsZero.filter (fun p1 => canHaveHL h0.val l0.val p1.1 p1.2) := by
    simp [List.mem_filter, mem_allValidPairsZero h1 l1 hvp.2.1, hvp.2.2.2.2.1]
  have hm2 : (h2.val, l2.val) ∈ allValidPairsZero.filter (fun p2 => canHaveHL h1.val l1.val p2.1 p2.2) := by
    simp [List.mem_filter, mem_allValidPairsZero h2 l2 hvp.2.2.1, hvp.2.2.2.2.2]
  have h1 := List.all_eq_true.mp allValidPairsZero_check _ hm0
  have h2 := List.all_eq_true.mp h1 _ hm1
  have h3 := List.all_eq_true.mp h2 _ hm2
  simp only [hv, Bool.not_true, Bool.false_or] at h3
  exact h3

private theorem canHaveHL_of_step {a b : DC} (hrb : 1 ≤ b.r)
    (e9 : (b.c9 : ℤ) = a.c9 + (dZ a.hi a.lo).1)
    (e8 : (b.c8 : ℤ) = (dZ a.hi a.lo).2.1)
    (e7 : (b.c7 : ℤ) = a.A8 + (dZ a.hi a.lo).2.2.1)
    (e6 : (b.c6 : ℤ) = (dZ a.hi a.lo).2.2.2.1)
    (e5 : (b.c5 : ℤ) = a.A7 + (dZ a.hi a.lo).2.2.2.2.1)
    (e4 : (b.c4 : ℤ) = (dZ a.hi a.lo).2.2.2.2.2.1)
    (e3 : (b.c3 : ℤ) = a.A6 + (dZ a.hi a.lo).2.2.2.2.2.2.1)
    (e2 : (b.c2 : ℤ) = (dZ a.hi a.lo).2.2.2.2.2.2.2.1)
    (e1 : (b.c1 : ℤ) = a.A5 + (dZ a.hi a.lo).2.2.2.2.2.2.2.2) :
    canHaveHL a.hi a.lo b.hi b.lo = true := by
  have hhi_p := c_hi hrb
  have hlo_p := c_lo hrb
  have hhi_z := c0_hi (p := b)
  have hlo_z := c0_lo (p := b)
  have hhi9 := hi9 (p := b)
  have hlo1 := lo1 (p := b)
  have hlo9 := lo_le_nine (p := b)
  unfold canHaveHL
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  generalize dZ a.hi a.lo = d at *
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · have h1 := hhi_z.1; clear * - e9 h1 hlo9; omega
  · have h1 := hhi_z.2.1; have h2 := hlo_z.2.2.2.2.2.2.2; clear * - e8 h1 h2; omega
  · have h1 := hhi_z.2.2.1; have h2 := hlo_z.2.2.2.2.2.2.1; clear * - e7 h1 h2; omega
  · have h1 := hhi_z.2.2.2.1; have h2 := hlo_z.2.2.2.2.2.1; clear * - e6 h1 h2; omega
  · have h1 := hhi_z.2.2.2.2.1; have h2 := hlo_z.2.2.2.2.1; clear * - e5 h1 h2; omega
  · have h1 := hhi_z.2.2.2.2.2.1; have h2 := hlo_z.2.2.2.1; clear * - e4 h1 h2; omega
  · have h1 := hhi_z.2.2.2.2.2.2.1; have h2 := hlo_z.2.2.1; clear * - e3 h1 h2; omega
  · have h1 := hhi_z.2.2.2.2.2.2.2; have h2 := hlo_z.2.1; clear * - e2 h1 h2; omega
  · have h2 := hlo_z.1; have hhi1 := hi_ge_one (p := b); clear * - e1 hhi1 hhi9 h2 hlo1; omega
  · have h1 := hhi_p.2.1; clear * - e8 h1; omega
  · have h1 := hhi_p.2.2.2.1; clear * - e6 h1; omega
  · have h1 := hhi_p.2.2.2.2.2.1; clear * - e4 h1; omega
  · have h1 := hhi_p.2.2.2.2.2.2.2.1; clear * - e2 h1; omega
  · have h1 := hlo_p.2.1; clear * - e8 h1; omega
  · have h1 := hlo_p.2.2.2.1; clear * - e6 h1; omega
  · have h1 := hlo_p.2.2.2.2.2.1; clear * - e4 h1; omega
  · have h1 := hlo_p.2.2.2.2.2.2.2.1; clear * - e2 h1; omega

private theorem completeness_case2A_aux {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hcyc : p0.nextT.nextT.nextT = p0) (hne1 : p0.nextT ≠ p0)
    (hc9_0 : p0.c9 = 0)
    (hm0 : p0.m9 = 0) (hm1 : p0.nextT.m9 = 0) (hm2 : p0.nextT.nextT.m9 = 0) :
    InFamA p0 := by
  set p1 := p0.nextT with hp1
  set p2 := p1.nextT with hp2
  have hstep2 : p2.nextT = p0 := hcyc
  clear_value p1 p2
  have hr1 : 1 ≤ p1.r := by
    have := nT_len hr0; rw [← hp1] at this; unfold DC.len at this; omega
  have hr2 : 1 ≤ p2.r := by
    have := nT_len hr1; rw [← hp2] at this; unfold DC.len at this; omega
  have hs0 := nextT_of_m9_zero hr0 hm0 (by rw [← hp1]; exact hm1)
  have hs1 := nextT_of_m9_zero hr1 hm1 (by rw [← hp2]; exact hm2)
  have hs2 := nextT_of_m9_zero hr2 hm2 (by rw [hstep2]; exact hm0)
  dsimp only at hs0 hs1 hs2
  rw [← hp1] at hs0; rw [← hp2] at hs1; rw [hstep2] at hs2
  have hv : validTripleZero p0.hi p0.lo p1.hi p1.lo p2.hi p2.lo = true := by
    have h50 := hi_five_iff_lo_five_of_m9_zero hr0 hm0 (by rw [← hp1]; exact hm1)
    have h51 := hi_five_iff_lo_five_of_m9_zero hr1 hm1 (by rw [← hp2]; exact hm2)
    have h52 := hi_five_iff_lo_five_of_m9_zero hr2 hm2 (by rw [hstep2]; exact hm0)
    have hc1 := canHaveHL_of_step hr1 hs0.1 hs0.2.1 hs0.2.2.1 hs0.2.2.2.1 hs0.2.2.2.2.1
      hs0.2.2.2.2.2.1 hs0.2.2.2.2.2.2.1 hs0.2.2.2.2.2.2.2.1 hs0.2.2.2.2.2.2.2.2
    have hc2 := canHaveHL_of_step hr2 hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 hs1.2.2.2.2.1
      hs1.2.2.2.2.2.1 hs1.2.2.2.2.2.2.1 hs1.2.2.2.2.2.2.2.1 hs1.2.2.2.2.2.2.2.2
    have hc3 := canHaveHL_of_step hr0 hs2.1 hs2.2.1 hs2.2.2.1 hs2.2.2.2.1 hs2.2.2.2.2.1
      hs2.2.2.2.2.2.1 hs2.2.2.2.2.2.2.1 hs2.2.2.2.2.2.2.2.1 hs2.2.2.2.2.2.2.2.2
    have hhl0 := hi_ge_lo hr0; have hhl1 := hi_ge_lo hr1; have hhl2 := hi_ge_lo hr2
    have hhi0_le := hi_le_eight_of_c9_zero hc9_0
    have hc9_1_le : p1.c9 ≤ 1 := by rw [hp1]; exact nextT_c9_le_one_of_zero hr0 hc9_0
    have hc9_2_le : p2.c9 ≤ 1 := by
      by_cases h : p1.c9 = 0
      · rw [hp2]; exact nextT_c9_le_one_of_zero hr1 h
      · have := (nextT_c9_le_of_pos (p := p1) (by omega)).1; rw [← hp2] at this; omega
    have hhi1_9 : p1.hi = 9 ↔ (p1.c9 : ℤ) = 1 := by
      have h1 := (c_hi hr1).1; have h2 := hi_eq_nine_of_c9_pos (p := p1)
      clear * - h1 h2 hc9_1_le; omega
    have hhi2_9 : p2.hi = 9 ↔ (p2.c9 : ℤ) = 1 := by
      have h1 := (c_hi hr2).1; have h2 := hi_eq_nine_of_c9_pos (p := p2)
      clear * - h1 h2 hc9_2_le; omega
    unfold validTripleZero
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hA : (p0.A8 : ℤ) = p0.c8 + p0.c1 ∧ (p0.A7 : ℤ) = p0.c7 + p0.c2 ∧
        (p0.A6 : ℤ) = p0.c6 + p0.c3 ∧ (p0.A5 : ℤ) = p0.c5 + p0.c4 ∧
        (p1.A8 : ℤ) = p1.c8 + p1.c1 ∧ (p1.A7 : ℤ) = p1.c7 + p1.c2 ∧
        (p1.A6 : ℤ) = p1.c6 + p1.c3 ∧ (p1.A5 : ℤ) = p1.c5 + p1.c4 ∧
        (p2.A8 : ℤ) = p2.c8 + p2.c1 ∧ (p2.A7 : ℤ) = p2.c7 + p2.c2 ∧
        (p2.A6 : ℤ) = p2.c6 + p2.c3 ∧ (p2.A5 : ℤ) = p2.c5 + p2.c4 := by
      simp [DC.A8, DC.A7, DC.A6, DC.A5]
    generalize dZ p0.hi p0.lo = d0 at hs0 ⊢
    generalize dZ p1.hi p1.lo = d1 at hs1 ⊢
    generalize dZ p2.hi p2.lo = d2 at hs2 ⊢
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · unfold validPairZero; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨lo1, hhl0⟩, hi9⟩, h50⟩
    · unfold validPairZero; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨lo1, hhl1⟩, hi9⟩, h51⟩
    · unfold validPairZero; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨lo1, hhl2⟩, hi9⟩, h52⟩
    · exact hhi0_le
    · exact hc1
    · exact hc2
    · exact hc3
    · clear * - hs0 hc9_0 hc9_1_le; omega
    · clear * - hs0 hs1 hc9_0 hc9_2_le; omega
    · clear * - hs0 hs1 hs2 hc9_0; omega
    · clear * - hs0 hc9_0 hhi1_9; omega
    · clear * - hs0 hs1 hc9_0 hhi2_9; omega
    · clear * - hs0 hs1 hs2 hA; omega
    · clear * - hs0 hs1 hs2 hA; omega
    · clear * - hs0 hs1 hs2 hA; omega
    · clear * - hs0 hs1 hs2 hA; omega
  have hcls := validTripleZero_classify
    ⟨p0.hi, by have := hi9 (p := p0); omega⟩
    ⟨p0.lo, by have := lo_le_nine (p := p0); omega⟩
    ⟨p1.hi, by have := hi9 (p := p1); omega⟩
    ⟨p1.lo, by have := lo_le_nine (p := p1); omega⟩
    ⟨p2.hi, by have := hi9 (p := p2); omega⟩
    ⟨p2.lo, by have := lo_le_nine (p := p2); omega⟩ hv
  unfold isClassifiedTriple at hcls
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at hcls
  have hmkA0 : ∀ (q0 q1 q2 : DC),
      1 ≤ q0.r → 1 ≤ q1.r → 1 ≤ q2.r →
      q0.m9 = 0 → q1.m9 = 0 → q2.m9 = 0 →
      q0.nextT = q1 → q1.nextT = q2 → q2.nextT = q0 →
      q0.hi = 6 → q0.lo = 1 → q1.hi = 8 → q1.lo = 1 → q2.hi = 8 → q2.lo = 3 →
      ∃ c1 c2 c3, q0 = famA0 c1 c2 c3 := by
    intro q0 q1 q2 ha0 ha1 ha2 zm0 zm1 zm2 st0 st1 st2 hh0 hl0 hh1 hl1 hh2 hl2
    have e0 := nextT_of_m9_zero ha0 zm0 (by rw [st0]; exact zm1)
    have e1 := nextT_of_m9_zero ha1 zm1 (by rw [st1]; exact zm2)
    have e2 := nextT_of_m9_zero ha2 zm2 (by rw [st2]; exact zm0)
    dsimp only at e0 e1 e2
    rw [st0, hh0, hl0] at e0; rw [st1, hh1, hl1] at e1; rw [st2, hh2, hl2] at e2
    have hd0 : dZ 6 1 = (0, 1, -1, 0, 0, 0, -1, 1, 0) := rfl
    have hd1 : dZ 8 1 = (0, 1, -2, 1, 0, 0, 0, 0, 0) := rfl
    have hd2 : dZ 8 3 = (0, 0, -1, 1, 0, 1, -1, 0, 0) := rfl
    rw [hd0] at e0; rw [hd1] at e1; rw [hd2] at e2
    dsimp only at e0 e1 e2
    have hz0 := c0_hi (p := q0)
    have hz2 := c0_lo (p := q2)
    have hp0 := c_lo ha0
    have hp2 := c_lo ha2
    have hc9_0' : q0.c9 = 0 := hz0.1 (by omega)
    have hc7_0' : q0.c7 = 0 := hz0.2.2.1 (by omega)
    have hc1_0' : 1 ≤ q0.c1 := hp0.2.2.2.2.2.2.2.2 hl0
    have hc3_2' : 1 ≤ q2.c3 := hp2.2.2.2.2.2.2.1 hl2
    have hA : (q0.A6 : ℤ) = q0.c6 + q0.c3 ∧ (q1.A6 : ℤ) = q1.c6 + q1.c3 ∧ (q2.A6 : ℤ) = q2.c6 + q2.c3 := by
      simp [DC.A6]
    have hc3_0' : 1 ≤ q0.c3 := by omega
    refine ⟨q0.c5, q0.c3 - 1, q0.c1 - 1, ?_⟩
    cases q0; unfold famA0; simp only at *; congr 1 <;> omega
  rcases hcls with ((((((((((⟨⟨⟨h0, l0⟩, ⟨h1, l1⟩⟩, ⟨h2, l2⟩⟩ | ⟨⟨⟨h0, l0⟩, ⟨h1, l1⟩⟩, ⟨h2, l2⟩⟩) |
    ⟨⟨⟨h0, l0⟩, ⟨h1, l1⟩⟩, ⟨h2, l2⟩⟩) | hFixed57) | hFixed62) |
    ⟨⟨⟨h0, l0⟩, ⟨h1, l1⟩⟩, ⟨h2, l2⟩⟩) | ⟨⟨⟨h0, l0⟩, ⟨h1, l1⟩⟩, ⟨h2, l2⟩⟩) |
    ⟨⟨⟨h0, l0⟩, ⟨h1, l1⟩⟩, ⟨h2, l2⟩⟩) | ⟨⟨⟨h0, l0⟩, ⟨h1, l1⟩⟩, h2⟩) |
    ⟨⟨⟨h0, l0⟩, h1⟩, ⟨h2, l2⟩⟩) | ⟨⟨h0, ⟨h1, l1⟩⟩, ⟨h2, l2⟩⟩)
  · rcases hmkA0 p0 p1 p2 hr0 hr1 hr2 hm0 hm1 hm2 hp1.symm hp2.symm hstep2 h0 l0 h1 l1 h2 l2 with ⟨c1, c2, c3, h⟩
    exact ⟨c1, c2, c3, Or.inl h⟩
  · rcases hmkA0 p2 p0 p1 hr2 hr0 hr1 hm2 hm0 hm1 hstep2 hp1.symm hp2.symm h2 l2 h0 l0 h1 l1 with ⟨c1, c2, c3, h⟩
    exact ⟨c1, c2, c3, Or.inr (Or.inl (by rw [← hstep2, h, famA0_nextT]))⟩
  · rcases hmkA0 p1 p2 p0 hr1 hr2 hr0 hm1 hm2 hm0 hp2.symm hstep2 hp1.symm h1 l1 h2 l2 h0 l0 with ⟨c1, c2, c3, h⟩
    exact ⟨c1, c2, c3, Or.inr (Or.inr (by rw [← hstep2, hp2, h, famA0_nextT, famA1_nextT]))⟩
  · have hzd : ∀ h l, (h = 5 ∧ l = 5 ∨ h = 7 ∧ l = 3) → dZ h l = (0, 0, 0, 0, 0, 0, 0, 0, 0) := by
      rintro h l (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
    rw [hzd _ _ hFixed57.1.1] at hs0; rw [hzd _ _ hFixed57.1.2] at hs1; rw [hzd _ _ hFixed57.2] at hs2
    dsimp only at hs0 hs1 hs2
    have hlo0' : 1 < p0.lo := by rcases hFixed57.1.1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hlo1' : 1 < p1.lo := by rcases hFixed57.1.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hlo2' : 1 < p2.lo := by rcases hFixed57.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hc1_0 := (c0_lo (p := p0)).1 hlo0'
    have hc1_1 := (c0_lo (p := p1)).1 hlo1'
    have hc1_2 := (c0_lo (p := p2)).1 hlo2'
    have hA : p0.A8 = p0.c8 + p0.c1 ∧ p0.A7 = p0.c7 + p0.c2 ∧ p0.A6 = p0.c6 + p0.c3 ∧ p0.A5 = p0.c5 + p0.c4 ∧
        p1.A8 = p1.c8 + p1.c1 ∧ p1.A7 = p1.c7 + p1.c2 ∧ p1.A6 = p1.c6 + p1.c3 ∧ p1.A5 = p1.c5 + p1.c4 ∧
        p2.A8 = p2.c8 + p2.c1 ∧ p2.A7 = p2.c7 + p2.c2 ∧ p2.A6 = p2.c6 + p2.c3 ∧ p2.A5 = p2.c5 + p2.c4 := by
      simp [DC.A8, DC.A7, DC.A6, DC.A5]
    exfalso; apply hne1
    cases p0; cases p1; simp only at *; congr 1 <;> omega
  · rcases hFixed62 with ⟨⟨⟨h0, l0⟩, ⟨h1, l1⟩⟩, ⟨h2, l2⟩⟩
    rw [h0, l0] at hs0; rw [h1, l1] at hs1; rw [h2, l2] at hs2
    have hd62 : dZ 6 2 = (0, 0, 0, 1, -1, 0, -1, 1, 0) := rfl
    rw [hd62] at hs0 hs1 hs2
    dsimp only at hs0 hs1 hs2
    have hc7_0 := (c0_hi (p := p0)).2.2.1 (by omega)
    have hc7_1 := (c0_hi (p := p1)).2.2.1 (by omega)
    have hc7_2 := (c0_hi (p := p2)).2.2.1 (by omega)
    have hA : p0.A8 = p0.c8 + p0.c1 ∧ p0.A7 = p0.c7 + p0.c2 ∧ p0.A6 = p0.c6 + p0.c3 ∧ p0.A5 = p0.c5 + p0.c4 ∧
        p1.A8 = p1.c8 + p1.c1 ∧ p1.A7 = p1.c7 + p1.c2 ∧ p1.A6 = p1.c6 + p1.c3 ∧ p1.A5 = p1.c5 + p1.c4 ∧
        p2.A8 = p2.c8 + p2.c1 ∧ p2.A7 = p2.c7 + p2.c2 ∧ p2.A6 = p2.c6 + p2.c3 ∧ p2.A5 = p2.c5 + p2.c4 := by
      simp [DC.A8, DC.A7, DC.A6, DC.A5]
    exfalso; apply hne1
    cases p0; cases p1; simp only at *; congr 1 <;> omega
  · exfalso
    have e := nextT_of_m9_zero hr0 hm0 (by rw [← hp1]; exact hm1)
    dsimp only at e; rw [← hp1, h0, l0] at e
    have hd42 : dZ 4 2 = (0, 0, 0, 1, -1, 0, 0, 1, -1) := rfl
    rw [hd42] at e; dsimp only at e
    have hc8 := (c0_hi (p := p0)).2.1 (by omega)
    have hc1 := (c0_lo (p := p0)).1 (by omega)
    have hc7 := (c_hi hr1).2.2.1 h1
    unfold DC.A8 at e; omega
  · exfalso
    have e := nextT_of_m9_zero hr2 hm2 (by rw [hstep2]; exact hm0)
    dsimp only at e; rw [hstep2, h2, l2] at e
    have hd42 : dZ 4 2 = (0, 0, 0, 1, -1, 0, 0, 1, -1) := rfl
    rw [hd42] at e; dsimp only at e
    have hc8 := (c0_hi (p := p2)).2.1 (by omega)
    have hc1 := (c0_lo (p := p2)).1 (by omega)
    have hc7 := (c_hi hr0).2.2.1 h0
    unfold DC.A8 at e; omega
  · exfalso
    have e := nextT_of_m9_zero hr1 hm1 (by rw [← hp2]; exact hm2)
    dsimp only at e; rw [← hp2, h1, l1] at e
    have hd42 : dZ 4 2 = (0, 0, 0, 1, -1, 0, 0, 1, -1) := rfl
    rw [hd42] at e; dsimp only at e
    have hc8 := (c0_hi (p := p1)).2.1 (by omega)
    have hc1 := (c0_lo (p := p1)).1 (by omega)
    have hc7 := (c_hi hr2).2.2.1 h2
    unfold DC.A8 at e; omega
  · exfalso
    rw [h1, l1] at hs1
    have hd83 : dZ 8 3 = (0, 0, -1, 1, 0, 1, -1, 0, 0) := rfl
    have hd2 : dZ p2.hi p2.lo = (0, 0, 0, 0, 0, 0, 0, 0, 0) := by
      rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> rfl
    rw [hd83] at hs1; rw [hd2] at hs2; dsimp only at hs1 hs2
    have hc1_2 := (c0_lo (p := p2)).1 (by rcases h2 with ⟨_, b⟩ | ⟨_, b⟩ <;> omega)
    have hc7_0 := (c_hi hr0).2.2.1 h0
    unfold DC.A8 at hs2; omega
  · exfalso
    rw [h0, l0] at hs0
    have hd83 : dZ 8 3 = (0, 0, -1, 1, 0, 1, -1, 0, 0) := rfl
    have hd1 : dZ p1.hi p1.lo = (0, 0, 0, 0, 0, 0, 0, 0, 0) := by
      rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> rfl
    rw [hd83] at hs0; rw [hd1] at hs1; dsimp only at hs0 hs1
    have hc1_1 := (c0_lo (p := p1)).1 (by rcases h1 with ⟨_, b⟩ | ⟨_, b⟩ <;> omega)
    have hc7_2 := (c_hi hr2).2.2.1 h2
    unfold DC.A8 at hs1; omega
  · exfalso
    rw [h2, l2] at hs2
    have hd83 : dZ 8 3 = (0, 0, -1, 1, 0, 1, -1, 0, 0) := rfl
    have hd0 : dZ p0.hi p0.lo = (0, 0, 0, 0, 0, 0, 0, 0, 0) := by
      rcases h0 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> rfl
    rw [hd83] at hs2; rw [hd0] at hs0; dsimp only at hs2 hs0
    have hc1_0 := (c0_lo (p := p0)).1 (by rcases h0 with ⟨_, b⟩ | ⟨_, b⟩ <;> omega)
    have hc7_1 := (c_hi hr1).2.2.1 h1
    unfold DC.A8 at hs0; omega

private theorem comp_2A {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hcyc : p0.nextT.nextT.nextT = p0) (hne1 : p0.nextT ≠ p0)
    (hc9_some : p0.c9 = 0 ∨ p0.nextT.c9 = 0 ∨ p0.nextT.nextT.c9 = 0)
    (hm0 : p0.m9 = 0) (hm1 : p0.nextT.m9 = 0) (hm2 : p0.nextT.nextT.m9 = 0) :
    InFamA p0 := by
  have hr1 : 1 ≤ p0.nextT.r := by
    have := nT_len hr0; unfold DC.len at this; omega
  have hr2 : 1 ≤ p0.nextT.nextT.r := by
    have := nT_len hr1; unfold DC.len at this; omega
  have hnextA : ∀ p, InFamA p → InFamA p.nextT := by
    rintro p ⟨c1, c2, c3, rfl | rfl | rfl⟩
    · exact ⟨c1, c2, c3, Or.inr (Or.inl (famA0_nextT c1 c2 c3))⟩
    · exact ⟨c1, c2, c3, Or.inr (Or.inr (famA1_nextT c1 c2 c3))⟩
    · exact ⟨c1, c2, c3, Or.inl (famA2_nextT c1 c2 c3)⟩
  rcases hc9_some with h0 | h1 | h2
  · exact completeness_case2A_aux hr0 hcyc hne1 h0 hm0 hm1 hm2
  · have hA1 : InFamA p0.nextT := completeness_case2A_aux hr1 (by rw [hcyc])
      (fun h => hne1 (by
        have h1' := congrArg DC.nextT h
        rw [hcyc] at h1'
        have h2' := congrArg DC.nextT h1'
        rw [hcyc] at h2'
        exact h2'))
      h1 hm1 hm2 (by rw [hcyc]; exact hm0)
    have := hnextA _ (hnextA _ hA1); rwa [hcyc] at this
  · have hA2 : InFamA p0.nextT.nextT := completeness_case2A_aux hr2 (by rw [hcyc])
      (fun h => hne1 (by
        have h1' := congrArg DC.nextT h
        rw [hcyc] at h1'
        exact h1'))
      h2 hm2 (by rw [hcyc]; exact hm0) (by rw [hcyc]; exact hm1)
    have := hnextA _ hA2; rwa [hcyc] at this

/-! ## Section 7a: Universal m9 Bounds & Ruling Out hi <= 5 (when m9 >= 1) -/

private theorem nextT_r_ge_min_L5_R5 {p : DC} (hr : 1 ≤ p.r) :
    min (pL p.dC 5) (sR p.dC 5) ≤ p.nextT.r := by
  rw [p.nT_nC hr, ← diffCountOfSorted_sortedOfCounts p.dC]
  set c := p.dC
  set M := min (pL c 5) (sR c 5)
  have h10 := prefL_digitCount_ten hr
  have hslen : (sCnt c).length = pL c 10 := by
    rw [sortedOfCounts_length]; rfl
  have hM_le : M ≤ (sCnt c).length / 2 := by
    have hsum : pL c 5 + sR c 5 = pL c 10 := by
      unfold sR; have := pL_m c (show 5 ≤ 10 by decide) (le_refl 10); omega
    omega
  have hpos_i : ∀ i (hi : i < M), 1 ≤ (dLst (sCnt c))[i]'(by simp [dLst]; omega) ∧
      (dLst (sCnt c))[i]'(by simp [dLst]; omega) ≤ 9 := by
    intro i hi
    simp only [dLst, List.getElem_map, List.getElem_range]
    rw [getElem!_pos (sCnt c) _ (by omega), getElem!_pos (sCnt c) _ (by omega)]
    have hlt5 : (sCnt c)[i]'(by omega) ≤ 4 := by
      by_contra hge
      have hmem : (sCnt c)[i]'(by omega) < 10 :=
        Nat.lt_succ_of_le (sortedOfCounts_getElem_le_nine c (by omega))
      have hiff := (sortedOfCounts_getElem_eq c (i := i) (by omega)
        ⟨(sCnt c)[i]'(by omega), hmem⟩).mp rfl
      dsimp only at hiff
      have hle5 : pL c 5 ≤ pL c ((sCnt c)[i]'(by omega)) :=
        pL_m c (by omega) (by omega)
      omega
    have hge5 : 5 ≤ (sCnt c)[(sCnt c).length - 1 - i]'(by omega) := by
      by_contra hlt
      have hiff := (sortedOfCounts_getElem_eq c (i := (sCnt c).length - 1 - i) (by omega)
        ⟨(sCnt c)[(sCnt c).length - 1 - i]'(by omega), by omega⟩).mp rfl
      dsimp only at hiff
      have hle5 : pL c ((sCnt c)[(sCnt c).length - 1 - i]'(by omega) + 1) ≤ pL c 5 :=
        pL_m c (by omega) (by omega)
      have hR5 : sR c 5 = pL c 10 - pL c 5 := rfl
      have hle10 := pL_m c (show 5 ≤ 10 by decide) (le_refl 10)
      omega
    have h9 := sortedOfCounts_getElem_le_nine c (i := (sCnt c).length - 1 - i) (by omega)
    omega
  have hlt_ds : ∀ x ∈ dLst (sCnt c), x ≤ 9 := by
    intro x hx; rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
    simp only [dLst, List.getElem_map, List.getElem_range]
    have hi2 : (sCnt c).length - 1 - i < (sCnt c).length := by
      simp [dLst] at hi; omega
    rw [getElem!_pos (sCnt c) _ hi2]
    have := sortedOfCounts_getElem_le_nine c hi2; omega
  have hf := filter_pos_length_eq_sum_count (dLst (sCnt c)) hlt_ds
  have hcard := card_range_filter_pos (dLst (sCnt c))
  have hlen_d : (dLst (sCnt c)).length = (sCnt c).length / 2 := by
    simp [dLst]
  have hsub : M ≤ ((Finset.range (dLst (sCnt c)).length).filter
      (fun i => 0 < (dLst (sCnt c))[i]!)).card := by
    have h1 : (Finset.range M).card ≤ ((Finset.range (dLst (sCnt c)).length).filter
        (fun i => 0 < (dLst (sCnt c))[i]!)).card := by
      apply Finset.card_le_card
      intro j hj
      simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢
      refine ⟨by omega, ?_⟩
      rw [getElem!_pos _ _ (by omega)]
      exact (hpos_i j hj).1
    simpa [Finset.card_range] using h1
  have hr_eq : (dCnt (sCnt c)).r =
      ((dLst (sCnt c)).filter (fun x => decide (0 < x))).length := hf.symm
  omega

private theorem nextT_m9_bound {p : DC} (hr : 1 ≤ p.r) :
    (p.hi = 5 ∧ p.lo < 5 → p.nextT.m9 ≤ p.m9 + 2) ∧
    (p.lo = 5 ∧ 5 < p.hi →
      (p.m9 = 0 → p.nextT.m9 ≤ 2) ∧ (p.m9 = 1 → p.nextT.m9 ≤ 1) ∧
      (2 ≤ p.m9 → p.nextT.m9 ≤ p.m9 - 2)) ∧
    ((p.hi = 5 ↔ p.lo = 5) → p.nextT.m9 ≤ p.m9) := by
  have hmin := nextT_r_ge_min_L5_R5 hr
  have hlen := nT_len hr
  have hps := psDC hr
  dsimp only at hps
  have hL5 := hps.2.2.2.2.2.1
  have hR5 := hps.2.2.2.2.2.2.2.2.2.2.2.2
  unfold DC.len at hlen
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    rw [if_pos h1, if_neg (show p.lo ≠ 5 by omega)] at hL5 hR5
    clear * - hmin hlen hL5 hR5; omega
  · rintro ⟨h1, h2⟩
    rw [if_neg (show p.hi ≠ 5 by omega), if_pos h1] at hL5 hR5
    clear * - hmin hlen hL5 hR5; omega
  · intro hiff
    by_cases h5 : p.hi = 5
    · rw [if_pos h5, if_pos (hiff.mp h5)] at hL5 hR5
      clear * - hmin hlen hL5 hR5; omega
    · rw [if_neg h5, if_neg (fun hl => h5 (hiff.mpr hl))] at hL5 hR5
      clear * - hmin hlen hL5 hR5; omega

private theorem nextT_hi_ge_of_digitCount {p : DC} (hr : 1 ≤ p.r) {a b : ℕ}
    (ha : a < 10) (hb : b < 10) (hab : a < b)
    (hca : 1 ≤ p.dC ⟨a, ha⟩) (hcb : 1 ≤ p.dC ⟨b, hb⟩) :
    b - a ≤ p.nextT.hi := by
  rw [p.nT_nC hr, ← diffCountOfSorted_sortedOfCounts p.dC]
  have hslen : (sCnt p.dC).length = pL p.dC 10 := by
    rw [sortedOfCounts_length]; rfl
  have hlen2 : 2 ≤ (sCnt p.dC).length := by
    have := prefL_digitCount_ten hr; unfold DC.len at this; omega
  have hs0_le : (sCnt p.dC)[0]'(by omega) ≤ a := by
    have hmem : a ∈ sCnt p.dC := by
      rw [← List.count_pos_iff, sortedOfCounts_count, dif_pos ha]; omega
    have hpw := sortedOfCounts_pairwise p.dC
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨i, hi, rfl⟩
    cases i with
    | zero => exact le_refl _
    | succ k => exact (List.pairwise_iff_getElem.mp hpw) 0 (k + 1) (by omega) hi (by omega)
  have hsn_ge : b ≤ (sCnt p.dC)[(sCnt p.dC).length - 1]'(by omega) := by
    have hmem : b ∈ sCnt p.dC := by
      rw [← List.count_pos_iff, sortedOfCounts_count, dif_pos hb]; omega
    have hpw := sortedOfCounts_pairwise p.dC
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨i, hi, rfl⟩
    by_cases hlast : i = (sCnt p.dC).length - 1
    · subst hlast; exact le_refl _
    · exact (List.pairwise_iff_getElem.mp hpw) i ((sCnt p.dC).length - 1) hi (by omega) (by omega)
  have hd0 : b - a ≤ (dLst (sCnt p.dC))[0]'(by simp [dLst]; omega) := by
    simp only [dLst, List.getElem_map, List.getElem_range]
    rw [getElem!_pos (sCnt p.dC) _ (by omega),
      getElem!_pos (sCnt p.dC) _ (by omega)]
    have hidx : (sCnt p.dC).length - 1 - 0 = (sCnt p.dC).length - 1 := by omega
    simp only [hidx]
    omega
  have hd0_le9 : (dLst (sCnt p.dC))[0]'(by simp [dLst]; omega) ≤ 9 := by
    simp only [dLst, List.getElem_map, List.getElem_range]
    rw [getElem!_pos (sCnt p.dC) _ (by omega)]
    have := sortedOfCounts_getElem_le_nine p.dC
      (i := (sCnt p.dC).length - 1 - 0) (by omega)
    omega
  set v := (dLst (sCnt p.dC))[0]'(by simp [dLst]; omega)
  have hcnt : 1 ≤ (dLst (sCnt p.dC)).count v :=
    List.count_pos_iff.mpr (List.getElem_mem (by simp [dLst]; omega))
  have hv_hi : v ≤ (dCnt (sCnt p.dC)).hi := by
    have hv1 : 1 ≤ v := by omega
    have hv9 : v ≤ 9 := hd0_le9
    have hhi_ge : ∀ q : DC,
        (1 ≤ q.c9 → 9 ≤ q.hi) ∧ (1 ≤ q.c8 → 8 ≤ q.hi) ∧ (1 ≤ q.c7 → 7 ≤ q.hi) ∧
        (1 ≤ q.c6 → 6 ≤ q.hi) ∧ (1 ≤ q.c5 → 5 ≤ q.hi) ∧ (1 ≤ q.c4 → 4 ≤ q.hi) ∧
        (1 ≤ q.c3 → 3 ≤ q.hi) ∧ (1 ≤ q.c2 → 2 ≤ q.hi) ∧ (1 ≤ q.c1 → 1 ≤ q.hi) := by
      intro q; unfold DC.hi; split_ifs <;> omega
    have hq := hhi_ge (dCnt (sCnt p.dC))
    clear_value v
    interval_cases v
    · exact hq.2.2.2.2.2.2.2.2 hcnt
    · exact hq.2.2.2.2.2.2.2.1 hcnt
    · exact hq.2.2.2.2.2.2.1 hcnt
    · exact hq.2.2.2.2.2.1 hcnt
    · exact hq.2.2.2.2.1 hcnt
    · exact hq.2.2.2.1 hcnt
    · exact hq.2.2.1 hcnt
    · exact hq.2.1 hcnt
    · exact hq.1 hcnt
  omega

private theorem nextT_hi_ge_seven_of_c9_pos {p : DC} (hc9 : 1 ≤ p.c9) :
    7 ≤ p.nextT.hi := by
  have hr : 1 ≤ p.r := by unfold DC.r; omega
  have hhi : p.hi = 9 := hi_eq_nine_of_c9_pos hc9
  by_cases hlo1 : p.lo = 1
  · have hc9' : 1 ≤ p.nextT.c9 := by
      rw [nextT_c9_eq hr, digitCount_of_hi9_lo1 hhi hlo1]
      simp [mC0, mC9]; omega
    have := hi_eq_nine_of_c9_pos hc9'; omega
  · by_cases h1 : p.c9 = 1 ∧ p.m9 = 0 ∧ p.lo = 9
    · rcases h1 with ⟨hc9_1, hm0, hlo9⟩
      have hz := c0_lo (p := p)
      have hp_eq : p = ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
        cases p; simp only at *; congr 1 <;> omega
      rw [hp_eq]
      have hval : (⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : DC).nextT =
          ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩ := by
        rw [DC.nT_nC (by decide)]
        have hdc : (⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : DC).dC =
            mkC 0 1 0 0 0 0 0 0 1 0 := by
          funext d; fin_cases d <;> decide
        rw [hdc]; decide
      rw [hval]; decide
    · have hd1 : 1 ≤ p.dC 1 := by
        have h := digitCount_add_eq hr 1
        dsimp only [baseDigitCount] at h
        rw [show (1 : Fin 10).val = 1 from rfl, hhi] at h
        norm_num at h
        split_ifs at h <;> omega
      have hd9 : 1 ≤ p.dC 9 := by
        have h := digitCount_add_eq hr 9
        dsimp only [baseDigitCount] at h
        rw [show (9 : Fin 10).val = 9 from rfl, hhi] at h
        norm_num at h
        split_ifs at h <;> omega
      have := nextT_hi_ge_of_digitCount hr (a := 1) (b := 9) (by decide) (by decide) (by decide) hd1 hd9
      omega

private theorem digitCount_nine_pos_of_m9_pos {p : DC} (hr : 1 ≤ p.r) (hm : 1 ≤ p.m9) :
    1 ≤ p.dC 9 := by
  have h := digitCount_add_eq hr 9
  dsimp only [baseDigitCount] at h
  rw [show (9 : Fin 10).val = 9 from rfl] at h
  have hlo := (c_lo hr).1
  have hhi1 := hi_ge_one (p := p); have hhi9 := hi9 (p := p)
  have hlo9 := lo_le_nine (p := p)
  split_ifs at h <;> omega

private theorem nextT_of_c5_only (k D : ℕ) (hk : 1 ≤ k) (hD : 1 ≤ D) :
    nCnt (mkC 0 0 0 0 k k 0 0 0 D) =
      ⟨0, 0, 0, 0, min k D, min k (D - k), 0, 0, k - D,
        2 * k + D - 2 * (min k D + min k (D - k) + (k - D))⟩ := by
  set c := mkC 0 0 0 0 k k 0 0 0 D
  have hL0 : pL c 0 = 0 := rfl
  have hL1 : pL c 1 = 0 := rfl
  have hL2 : pL c 2 = 0 := rfl
  have hL3 : pL c 3 = 0 := rfl
  have hL4 : pL c 4 = 0 := rfl
  have hL5 : pL c 5 = k := by change 0 + 0 + 0 + 0 + k = k; omega
  have hL6 : pL c 6 = 2 * k := by change 0 + 0 + 0 + 0 + k + k = 2 * k; omega
  have hL7 : pL c 7 = 2 * k := by change 0 + 0 + 0 + 0 + k + k + 0 = 2 * k; omega
  have hL8 : pL c 8 = 2 * k := by change 0 + 0 + 0 + 0 + k + k + 0 + 0 = 2 * k; omega
  have hL9 : pL c 9 = 2 * k := by change 0 + 0 + 0 + 0 + k + k + 0 + 0 + 0 = 2 * k; omega
  have hL10 : pL c 10 = 2 * k + D := by change 0 + 0 + 0 + 0 + k + k + 0 + 0 + 0 + D = _; omega
  have hR10 : sR c 10 = 0 := by unfold sR; omega
  have hR9 : sR c 9 = D := by unfold sR; rw [hL10, hL9]; omega
  have hR8 : sR c 8 = D := by unfold sR; rw [hL10, hL8]; omega
  have hR7 : sR c 7 = D := by unfold sR; rw [hL10, hL7]; omega
  have hR6 : sR c 6 = D := by unfold sR; rw [hL10, hL6]; omega
  have hR5 : sR c 5 = k + D := by unfold sR; rw [hL10, hL5]; omega
  clear_value c
  have za0 {a b : ℕ} (ha : a ≤ 3) : pOv c a b = 0 := by
    have h0 : pL c (a + 1) = 0 := by interval_cases a <;> assumption
    unfold pOv ov; rw [h0]; omega
  have za68 {a b : ℕ} (ha1 : 6 ≤ a) (ha2 : a ≤ 8) : pOv c a b = 0 := by
    have heq : pL c (a + 1) = pL c a := by interval_cases a <;> simp only [Nat.reduceAdd] <;> omega
    unfold pOv ov; rw [heq]; omega
  have zb68 {a b : ℕ} (hb1 : 6 ≤ b) (hb2 : b ≤ 8) : pOv c a b = 0 := by
    have heq : sR c (b + 1) = sR c b := by interval_cases b <;> simp only [Nat.reduceAdd] <;> omega
    unfold pOv ov; rw [heq]; omega
  have zb4 {a b : ℕ} (hb : b ≤ 4) : pOv c a b = 0 :=
    pOv0_h (by have := sR_a c (show b + 1 ≤ 5 by omega) (by omega); omega)
  have p49 : pOv c 4 9 = min k D := by
    unfold pOv ov; rw [hL4, hL5, hL10, hR10, hR9]; clear * - hk hD; omega
  have p59 : pOv c 5 9 = min k (D - k) := by
    unfold pOv ov; rw [hL5, hL6, hL10, hR10, hR9]; clear * - hk hD; omega
  have p45 : pOv c 4 5 = k - D := by
    unfold pOv ov; rw [hL4, hL5, hL10, hR6, hR5]; clear * - hk hD; omega
  apply nextFromCounts_eq
  · exact za0 (by decide)
  · rw [za0 (by decide), za0 (by decide)]
  · rw [za0 (by decide), za0 (by decide), za0 (by decide)]
  · rw [za0 (by decide), za0 (by decide), za0 (by decide), za0 (by decide)]
  · rw [za0 (by decide), za0 (by decide), za0 (by decide), za0 (by decide), p49]; simp
  · rw [zb4 (by decide), za0 (by decide), za0 (by decide), za0 (by decide), zb68 (by decide) (by decide), p59]; simp
  · rw [zb4 (by decide), zb4 (by decide), za0 (by decide), za0 (by decide), zb68 (by decide) (by decide),
      zb68 (by decide) (by decide), za68 (by decide) (by decide)]
  · rw [zb4 (by decide), zb4 (by decide), zb4 (by decide), za0 (by decide), zb68 (by decide) (by decide),
      zb68 (by decide) (by decide), zb68 (by decide) (by decide), za68 (by decide) (by decide)]
  · rw [zb4 (by decide), zb4 (by decide), zb4 (by decide), zb4 (by decide), p45,
      zb68 (by decide) (by decide), zb68 (by decide) (by decide), zb68 (by decide) (by decide), za68 (by decide) (by decide)]; simp
  · simp only [hL10, DC.r]; omega

private theorem nextT_of_c6_c5 (k D : ℕ) (hk : 1 ≤ k) (hD : 1 ≤ D) :
    nCnt (mkC 0 0 0 0 (k + 2) (k - 1) 1 0 0 D) =
      ⟨0, 0, 0, 0, min (k + 2) D, min (k - 1) (D - (k + 2)),
        if 2 * k + 2 ≤ D then 1 else 0,
        if D ≤ k + 1 then 1 else 0,
        min (k - 1) (k + 1 - D) + (if k + 2 ≤ D ∧ D ≤ 2 * k then 1 else 0),
        2 * k + 2 + D - 2 * (min (k + 2) D + min (k - 1) (D - (k + 2)) +
          (if 2 * k + 2 ≤ D then 1 else 0) + (if D ≤ k + 1 then 1 else 0) +
          (min (k - 1) (k + 1 - D) + (if k + 2 ≤ D ∧ D ≤ 2 * k then 1 else 0)))⟩ := by
  set c := mkC 0 0 0 0 (k + 2) (k - 1) 1 0 0 D
  have hL0 : pL c 0 = 0 := rfl
  have hL1 : pL c 1 = 0 := rfl
  have hL2 : pL c 2 = 0 := rfl
  have hL3 : pL c 3 = 0 := rfl
  have hL4 : pL c 4 = 0 := rfl
  have hL5 : pL c 5 = k + 2 := by change 0 + 0 + 0 + 0 + (k + 2) = _; omega
  have hL6 : pL c 6 = 2 * k + 1 := by change 0 + 0 + 0 + 0 + (k + 2) + (k - 1) = _; omega
  have hL7 : pL c 7 = 2 * k + 2 := by change 0 + 0 + 0 + 0 + (k + 2) + (k - 1) + 1 = _; omega
  have hL8 : pL c 8 = 2 * k + 2 := by change 0 + 0 + 0 + 0 + (k + 2) + (k - 1) + 1 + 0 = _; omega
  have hL9 : pL c 9 = 2 * k + 2 := by change 0 + 0 + 0 + 0 + (k + 2) + (k - 1) + 1 + 0 + 0 = _; omega
  have hL10 : pL c 10 = 2 * k + 2 + D := by change 0 + 0 + 0 + 0 + (k + 2) + (k - 1) + 1 + 0 + 0 + D = _; omega
  have hR10 : sR c 10 = 0 := by unfold sR; omega
  have hR9 : sR c 9 = D := by unfold sR; rw [hL10, hL9]; omega
  have hR8 : sR c 8 = D := by unfold sR; rw [hL10, hL8]; omega
  have hR7 : sR c 7 = D := by unfold sR; rw [hL10, hL7]; omega
  have hR6 : sR c 6 = 1 + D := by unfold sR; rw [hL10, hL6]; omega
  have hR5 : sR c 5 = k + D := by unfold sR; rw [hL10, hL5]; omega
  clear_value c
  have za0 {a b : ℕ} (ha : a ≤ 3) : pOv c a b = 0 := by
    have h0 : pL c (a + 1) = 0 := by interval_cases a <;> assumption
    unfold pOv ov; rw [h0]; omega
  have za78 {a b : ℕ} (ha1 : 7 ≤ a) (ha2 : a ≤ 8) : pOv c a b = 0 := by
    have heq : pL c (a + 1) = pL c a := by interval_cases a <;> simp only [Nat.reduceAdd] <;> omega
    unfold pOv ov; rw [heq]; omega
  have zb78 {a b : ℕ} (hb1 : 7 ≤ b) (hb2 : b ≤ 8) : pOv c a b = 0 := by
    have heq : sR c (b + 1) = sR c b := by interval_cases b <;> simp only [Nat.reduceAdd] <;> omega
    unfold pOv ov; rw [heq]; omega
  have zb4 {a b : ℕ} (hb : b ≤ 4) : pOv c a b = 0 :=
    pOv0_h (by have := sR_a c (show b + 1 ≤ 5 by omega) (by omega); omega)
  have p49 : pOv c 4 9 = min (k + 2) D := by
    unfold pOv ov; rw [hL4, hL5, hL10, hR10, hR9]; clear * - hk hD; omega
  have p59 : pOv c 5 9 = min (k - 1) (D - (k + 2)) := by
    unfold pOv ov; rw [hL5, hL6, hL10, hR10, hR9]; clear * - hk hD; omega
  have p69 : pOv c 6 9 = if 2 * k + 2 ≤ D then 1 else 0 := by
    unfold pOv ov; rw [hL6, hL7, hL10, hR10, hR9]; clear * - hk hD; split_ifs <;> omega
  have p46 : pOv c 4 6 = if D ≤ k + 1 then 1 else 0 := by
    unfold pOv ov; rw [hL4, hL5, hL10, hR7, hR6]; clear * - hk hD; split_ifs <;> omega
  have p45 : pOv c 4 5 = min (k - 1) (k + 1 - D) := by
    unfold pOv ov; rw [hL4, hL5, hL10, hR6, hR5]; clear * - hk hD; omega
  have p56 : pOv c 5 6 = if k + 2 ≤ D ∧ D ≤ 2 * k then 1 else 0 := by
    unfold pOv ov; rw [hL5, hL6, hL10, hR7, hR6]; clear * - hk hD; split_ifs <;> omega
  apply nextFromCounts_eq
  · exact za0 (by decide)
  · rw [za0 (by decide), za0 (by decide)]
  · rw [za0 (by decide), za0 (by decide), za0 (by decide)]
  · rw [za0 (by decide), za0 (by decide), za0 (by decide), za0 (by decide)]
  · rw [za0 (by decide), za0 (by decide), za0 (by decide), za0 (by decide), p49]; simp
  · rw [zb4 (by decide), za0 (by decide), za0 (by decide), za0 (by decide), zb78 (by decide) (by decide), p59]; simp
  · rw [zb4 (by decide), zb4 (by decide), za0 (by decide), za0 (by decide), zb78 (by decide) (by decide),
      zb78 (by decide) (by decide), p69]; simp
  · rw [zb4 (by decide), zb4 (by decide), zb4 (by decide), za0 (by decide), p46,
      zb78 (by decide) (by decide), zb78 (by decide) (by decide), za78 (by decide) (by decide)]; simp
  · rw [zb4 (by decide), zb4 (by decide), zb4 (by decide), zb4 (by decide), p45, p56,
      zb78 (by decide) (by decide), zb78 (by decide) (by decide), za78 (by decide) (by decide)]; simp
  · simp only [hL10, DC.r]; omega

private theorem digitCount_zero_pos_of_lo_one {p : DC} (hr : 1 ≤ p.r)
    (hc9 : p.c9 = 0) (hlo : p.lo = 1) : 1 ≤ p.dC 0 := by
  have h := digitCount_add_eq hr 0
  have h8 := hi_le_eight_of_c9_zero hc9
  rw [show (0 : Fin 10).val = 0 from rfl, hlo] at h
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)] at h
  omega

private theorem no_cycle3_of_c5_only {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hcyc : p0.nextT.nextT.nextT = p0) (hne1 : p0.nextT ≠ p0)
    (hm0 : 1 ≤ p0.m9) (hc9_0 : p0.c9 = 0) (hhi0 : p0.hi ≤ 6)
    (k : ℕ) (hk : 1 ≤ k) (hdc : p0.dC = mkC 0 0 0 0 k k 0 0 0 p0.m9) : False := by
  have hp1 : p0.nextT = ⟨0, 0, 0, 0, min k p0.m9, min k (p0.m9 - k), 0, 0, k - p0.m9,
      2 * k + p0.m9 - 2 * (min k p0.m9 + min k (p0.m9 - k) + (k - p0.m9))⟩ := by
    rw [p0.nT_nC hr0, hdc, nextT_of_c5_only k p0.m9 hk hm0]
  by_cases hDk : p0.m9 < k
  · have hr1 : 1 ≤ p0.nextT.r := by rw [hp1]; unfold DC.r; dsimp only; omega
    have hlo1 : p0.nextT.lo = 1 := by rw [hp1]; unfold DC.lo; dsimp only; split_ifs <;> omega
    have hm1 : 1 ≤ p0.nextT.m9 := by rw [hp1]; dsimp only; omega
    have hc9_1 : p0.nextT.c9 = 0 := by rw [hp1]
    have hd0_1 : 1 ≤ p0.nextT.dC 0 := digitCount_zero_pos_of_lo_one hr1 hc9_1 hlo1
    have hd9_1 : 1 ≤ p0.nextT.dC 9 := digitCount_nine_pos_of_m9_pos hr1 hm1
    have hc9_2 : 1 ≤ p0.nextT.nextT.c9 := by rw [nextT_c9_eq hr1]; clear * - hd0_1 hd9_1; omega
    have hhi3 := nextT_hi_ge_seven_of_c9_pos hc9_2
    rw [hcyc] at hhi3; omega
  · by_cases hDeq : p0.m9 = k
    · have hp1_eq : p0.nextT = ⟨0, 0, 0, 0, k, 0, 0, 0, 0, k⟩ := by
        rw [hp1]; congr 1 <;> omega
      have hfix : (⟨0, 0, 0, 0, k, 0, 0, 0, 0, k⟩ : DC).nextT =
          ⟨0, 0, 0, 0, k, 0, 0, 0, 0, k⟩ := by
        rw [DC.nT_nC (by unfold DC.r; dsimp only; omega)]
        have hdc' : (⟨0, 0, 0, 0, k, 0, 0, 0, 0, k⟩ : DC).dC =
            mkC 0 0 0 0 k k 0 0 0 k := by
          funext d; unfold DC.dC
          have h1 : (⟨0, 0, 0, 0, k, 0, 0, 0, 0, k⟩ : DC).hi = 5 := by
            unfold DC.hi; dsimp only; split_ifs <;> omega
          have h2 : (⟨0, 0, 0, 0, k, 0, 0, 0, 0, k⟩ : DC).lo = 5 := by
            unfold DC.lo; dsimp only; split_ifs <;> omega
          rw [h1, h2]; fin_cases d <;> dsimp only [DC.A8, DC.A7, DC.A6, DC.A5, mkC] <;> norm_num <;> try omega
        rw [hdc', nextT_of_c5_only k k hk hk]; congr 1 <;> omega
      have hp2 : p0.nextT.nextT = p0.nextT := by rw [hp1_eq, hfix]
      have hp3 : p0.nextT.nextT.nextT = p0.nextT := by rw [hp2, hp1_eq, hfix]
      rw [hcyc] at hp3; exact hne1 hp3.symm
    · have hDk' : k < p0.m9 := by omega
      have hr1 : 1 ≤ p0.nextT.r := by rw [hp1]; unfold DC.r; dsimp only; omega
      have hhi1' : p0.nextT.hi = 5 := by rw [hp1]; unfold DC.hi; dsimp only; split_ifs <;> omega
      have hlo1' : p0.nextT.lo = 4 := by rw [hp1]; unfold DC.lo; dsimp only; split_ifs <;> omega
      by_cases hD2k : p0.m9 = 2 * k
      · have hp1_eq : p0.nextT = ⟨0, 0, 0, 0, k, k, 0, 0, 0, 0⟩ := by rw [hp1]; congr 1 <;> omega
        have hdc1 : (⟨0, 0, 0, 0, k, k, 0, 0, 0, 0⟩ : DC).dC =
            mkC 0 0 0 1 (2 * k - 2) (2 * k + 1) 0 0 0 0 := by
          funext d; unfold DC.dC
          have ha : (⟨0, 0, 0, 0, k, k, 0, 0, 0, 0⟩ : DC).hi = 5 := by
            unfold DC.hi; dsimp only; split_ifs <;> omega
          have hb : (⟨0, 0, 0, 0, k, k, 0, 0, 0, 0⟩ : DC).lo = 4 := by
            unfold DC.lo; dsimp only; split_ifs <;> omega
          rw [ha, hb]; fin_cases d <;> dsimp only [DC.A8, DC.A7, DC.A6, DC.A5, mkC] <;> norm_num <;> try omega
        by_cases hk1 : k = 1
        · subst hk1
          have hp1_1 : p0.nextT = ⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 0⟩ := hp1_eq
          have hp2_1 : p0.nextT.nextT = ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 2⟩ := by
            rw [hp1_1, DC.nT_nC (by decide), hdc1]; decide
          have hp3_1 : p0.nextT.nextT.nextT = ⟨0, 1, 0, 0, 0, 0, 0, 0, 1, 0⟩ := by
            rw [hp2_1, DC.nT_nC (by decide)]
            have : (⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 2⟩ : DC).dC = mkC 0 1 0 0 0 0 0 0 1 2 := by
              funext d; fin_cases d <;> decide
            rw [this]; decide
          rw [hcyc] at hp3_1; rw [hp3_1] at hhi0; exact absurd hhi0 (by decide)
        · have hk2 : 2 ≤ k := by omega
          have hp2_c1 : 1 ≤ p0.nextT.nextT.c1 := by
            rw [hp1_eq, DC.nT_nC (by unfold DC.r; dsimp only; omega), hdc1]
            have h45 : 1 ≤ pOv (mkC 0 0 0 1 (2 * k - 2) (2 * k + 1) 0 0 0 0) 4 5 := by
              unfold pOv ov sR
              simp only [pL, mC0, mC1, mC2, mC3, mC4,
                mC5, mC6, mC7, mC8, mC9]; omega
            unfold nCnt; dsimp only; omega
          have hp2_m9 : 1 ≤ p0.nextT.nextT.m9 := by
            by_contra h0
            have hm2_0 : p0.nextT.nextT.m9 = 0 := by omega
            have := hi_five_iff_lo_five_of_m9_zero hr1 (by rw [hp1_eq]) hm2_0
            omega
          have hr2 : 1 ≤ p0.nextT.nextT.r := by unfold DC.r; omega
          have hlo2 : p0.nextT.nextT.lo = 1 := by unfold DC.lo; rw [if_pos (by omega)]
          have hc9_2 : p0.nextT.nextT.c9 = 0 := by
            rw [hp1_eq, DC.nT_nC (by unfold DC.r; dsimp only; omega), hdc1]
            unfold nCnt pOv ov sR; simp only [pL, mC0]; omega
          have hd0_2 : 1 ≤ p0.nextT.nextT.dC 0 := digitCount_zero_pos_of_lo_one hr2 hc9_2 hlo2
          have hd9_2 : 1 ≤ p0.nextT.nextT.dC 9 := digitCount_nine_pos_of_m9_pos hr2 hp2_m9
          have hc9_3 : 1 ≤ p0.nextT.nextT.nextT.c9 := by rw [nextT_c9_eq hr2]; clear * - hd0_2 hd9_2; omega
          rw [hcyc] at hc9_3; omega
      · have hm1 : 1 ≤ p0.nextT.m9 := by rw [hp1]; dsimp only; omega
        have hd3_1 : 1 ≤ p0.nextT.dC 3 := by
          have h := digitCount_add_eq hr1 3; dsimp only [baseDigitCount] at h
          rw [show (3 : Fin 10).val = 3 from rfl, hhi1', hlo1'] at h; norm_num at h; omega
        have hd9_1 : 1 ≤ p0.nextT.dC 9 := digitCount_nine_pos_of_m9_pos hr1 hm1
        have hhi2 : 6 ≤ p0.nextT.nextT.hi := by
          have h := nextT_hi_ge_of_digitCount hr1 (a := 3) (b := 9) (by decide) (by decide) (by decide) hd3_1 hd9_1
          change 9 - 3 ≤ _ at h; omega
        have hm2_le : p0.nextT.nextT.m9 ≤ p0.nextT.m9 + 2 := (nextT_m9_bound hr1).1 ⟨hhi1', by omega⟩
        have hr2 : 1 ≤ p0.nextT.nextT.r := by
          by_contra h0; have : p0.nextT.nextT.r = 0 := by omega
          have : p0.nextT.nextT.hi = 1 := by
            unfold DC.hi DC.r at *
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          omega
        have hm3_le : p0.m9 ≤ p0.nextT.nextT.m9 := by
          have hbd := nextT_m9_bound hr2
          rw [hcyc] at hbd
          by_cases hlo2 : p0.nextT.nextT.lo = 5
          · have := hbd.2.1 ⟨hlo2, by omega⟩
            by_cases h0 : p0.nextT.nextT.m9 = 0
            · omega
            · by_cases h1 : p0.nextT.nextT.m9 = 1 <;> omega
          · exact hbd.2.2 (by omega)
        have hm1_eq : p0.nextT.m9 = 2 * k + p0.m9 - 2 * (min k p0.m9 + min k (p0.m9 - k) + (k - p0.m9)) := by rw [hp1]
        have hk_or : k = 1 ∨ (2 ≤ k ∧ p0.m9 = k + 1) := by clear * - hk hm0 hDk' hD2k hm2_le hm3_le hm1_eq; omega
        rcases hk_or with rfl | ⟨hk2, hDk1⟩
        · have hp1_eq : p0.nextT = ⟨0, 0, 0, 0, 1, 1, 0, 0, 0, p0.m9 - 2⟩ := by rw [hp1]; congr 1 <;> omega
          have hdc1 : (⟨0, 0, 0, 0, 1, 1, 0, 0, 0, p0.m9 - 2⟩ : DC).dC =
              mkC 0 0 0 1 0 3 0 0 0 (p0.m9 - 2) := by
            funext d; unfold DC.dC
            have ha : (⟨0, 0, 0, 0, 1, 1, 0, 0, 0, p0.m9 - 2⟩ : DC).hi = 5 := by
              unfold DC.hi; dsimp only; split_ifs <;> omega
            have hb : (⟨0, 0, 0, 0, 1, 1, 0, 0, 0, p0.m9 - 2⟩ : DC).lo = 4 := by
              unfold DC.lo; dsimp only; split_ifs <;> omega
            rw [ha, hb]; fin_cases d <;> dsimp only [DC.A8, DC.A7, DC.A6, DC.A5, mkC] <;> norm_num <;> try omega
          by_cases hD3 : p0.m9 = 3
          · have hp1_3 : p0.nextT = ⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 1⟩ := by rw [hp1_eq, hD3]
            have hp2_3 : p0.nextT.nextT = ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 3⟩ := by
              rw [hp1_3, DC.nT_nC (by decide)]
              have : (⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 1⟩ : DC).dC = mkC 0 0 0 1 0 3 0 0 0 1 := by
                funext d; fin_cases d <;> decide
              rw [this]; decide
            have hp3_3 : p0.nextT.nextT.nextT = ⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 1⟩ := by
              rw [hp2_3, DC.nT_nC (by decide)]
              have : (⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 3⟩ : DC).dC = mkC 0 0 0 0 1 1 0 0 0 3 := by
                funext d; fin_cases d <;> decide
              rw [this]; decide
            rw [hcyc] at hp3_3; exact hne1 (hp1_3.trans hp3_3.symm)
          · have hD4 : 4 ≤ p0.m9 := by omega
            have hr2_ge : 2 ≤ p0.nextT.nextT.r := by
              rw [hp1_eq, DC.nT_nC (by unfold DC.r; dsimp only; omega), hdc1]
              have h39 : 1 ≤ pOv (mkC 0 0 0 1 0 3 0 0 0 (p0.m9 - 2)) 3 9 := by
                unfold pOv ov sR
                simp only [pL, mC0, mC1, mC2, mC3, mC4,
                  mC5, mC6, mC7, mC8, mC9]; omega
              have h59 : 1 ≤ pOv (mkC 0 0 0 1 0 3 0 0 0 (p0.m9 - 2)) 5 9 := by
                unfold pOv ov sR
                simp only [pL, mC0, mC1, mC2, mC3, mC4,
                  mC5, mC6, mC7, mC8, mC9]; omega
              unfold DC.r nCnt; dsimp only; omega
            have hlen2 : p0.nextT.nextT.len = p0.nextT.len := nT_len hr1
            have hlen1 : p0.nextT.len = p0.m9 + 2 := by rw [hp1_eq]; unfold DC.len DC.r; dsimp only; omega
            rw [hlen1] at hlen2; unfold DC.len at hlen2; omega
        · have hp1_eq : p0.nextT = ⟨0, 0, 0, 0, k, 1, 0, 0, 0, k - 1⟩ := by rw [hp1]; congr 1 <;> omega
          have hdc1 : (⟨0, 0, 0, 0, k, 1, 0, 0, 0, k - 1⟩ : DC).dC =
              mkC 0 0 0 1 (k - 1) (k + 2) 0 0 0 (k - 1) := by
            funext d; unfold DC.dC
            have ha : (⟨0, 0, 0, 0, k, 1, 0, 0, 0, k - 1⟩ : DC).hi = 5 := by
              unfold DC.hi; dsimp only; split_ifs <;> omega
            have hb : (⟨0, 0, 0, 0, k, 1, 0, 0, 0, k - 1⟩ : DC).lo = 4 := by
              unfold DC.lo; dsimp only; split_ifs <;> omega
            rw [ha, hb]; fin_cases d <;> dsimp only [DC.A8, DC.A7, DC.A6, DC.A5, mkC] <;> norm_num <;> try omega
          have hp2_c1 : 1 ≤ p0.nextT.nextT.c1 := by
            rw [hp1_eq, DC.nT_nC (by unfold DC.r; dsimp only; omega), hdc1]
            have h45 : 1 ≤ pOv (mkC 0 0 0 1 (k - 1) (k + 2) 0 0 0 (k - 1)) 4 5 := by
              unfold pOv ov sR
              simp only [pL, mC0, mC1, mC2, mC3, mC4,
                mC5, mC6, mC7, mC8, mC9]; omega
            unfold nCnt; dsimp only; omega
          have hlo2 : p0.nextT.nextT.lo = 1 := by unfold DC.lo; rw [if_pos (by omega)]
          have hc9_2 : p0.nextT.nextT.c9 = 0 := by
            rw [hp1_eq, DC.nT_nC (by unfold DC.r; dsimp only; omega), hdc1]
            unfold nCnt pOv ov sR; simp only [pL, mC0]; omega
          have hd0_2 : 1 ≤ p0.nextT.nextT.dC 0 := digitCount_zero_pos_of_lo_one hr2 hc9_2 hlo2
          have hd9_2 : 1 ≤ p0.nextT.nextT.dC 9 := digitCount_nine_pos_of_m9_pos hr2 (by omega)
          have hc9_3 : 1 ≤ p0.nextT.nextT.nextT.c9 := by rw [nextT_c9_eq hr2]; clear * - hd0_2 hd9_2; omega
          rw [hcyc] at hc9_3; omega

private theorem hi_eq_five_of_zero {p : DC}
    (h9 : p.c9 = 0) (h8 : p.c8 = 0) (h7 : p.c7 = 0) (h6 : p.c6 = 0) (h5 : 1 ≤ p.c5) : p.hi = 5 := by
  unfold DC.hi; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

private theorem lo_eq_one_of_pos {p : DC} (h1 : 1 ≤ p.c1) : p.lo = 1 := by
  unfold DC.lo; rw [if_pos (by omega)]

private theorem no_cycle3_of_c6_c5 {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hcyc : p0.nextT.nextT.nextT = p0)
    (hm0 : 1 ≤ p0.m9) (hc9_0 : p0.c9 = 0) (hc8_0 : p0.c8 = 0) (hc7_0 : p0.c7 = 0)
    (hc6_1 : p0.c6 = 1) (hk : 1 ≤ p0.c5) (hc4_0 : p0.c4 = 0) (hc3_0 : p0.c3 = 0)
    (hc2_0 : p0.c2 = 0) (hc1_0 : p0.c1 = 0) : False := by
  set k := p0.c5; set D := p0.m9
  have hhi0 : p0.hi = 6 := by
    unfold DC.hi; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hlo0 : p0.lo = 5 := by
    unfold DC.lo
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hdc0 : p0.dC = mkC 0 0 0 0 (k + 2) (k - 1) 1 0 0 D := by
    funext d; unfold DC.dC; rw [hhi0, hlo0]
    fin_cases d <;> simp only [DC.A8, DC.A7, DC.A6, DC.A5,
      hc9_0, hc8_0, hc7_0, hc6_1, hc4_0, hc3_0, hc2_0, hc1_0, k, D] <;> dsimp only [mkC] <;> norm_num <;> try omega
  have hp1 : p0.nextT = ⟨0, 0, 0, 0, min (k + 2) D, min (k - 1) (D - (k + 2)),
      if 2 * k + 2 ≤ D then 1 else 0,
      if D ≤ k + 1 then 1 else 0,
      min (k - 1) (k + 1 - D) + (if k + 2 ≤ D ∧ D ≤ 2 * k then 1 else 0),
      2 * k + 2 + D - 2 * (min (k + 2) D + min (k - 1) (D - (k + 2)) +
        (if 2 * k + 2 ≤ D then 1 else 0) + (if D ≤ k + 1 then 1 else 0) +
        (min (k - 1) (k + 1 - D) + (if k + 2 ≤ D ∧ D ≤ 2 * k then 1 else 0)))⟩ := by
    rw [p0.nT_nC hr0, hdc0, nextT_of_c6_c5 k D hk hm0]
  have hr1 : 1 ≤ p0.nextT.r := by rw [hp1]; unfold DC.r; dsimp only; omega
  have hhi1_5 : p0.nextT.hi = 5 := by
    rw [hp1]; exact hi_eq_five_of_zero rfl rfl rfl rfl (by dsimp only; omega)
  have hkill_lo1_m1 : p0.nextT.lo = 1 → 1 ≤ p0.nextT.m9 → False := by
    intro hlo1 hm1
    have hc9_1 : p0.nextT.c9 = 0 := by rw [hp1]
    have hd0_1 : 1 ≤ p0.nextT.dC 0 := digitCount_zero_pos_of_lo_one hr1 hc9_1 hlo1
    have hd9_1 : 1 ≤ p0.nextT.dC 9 := digitCount_nine_pos_of_m9_pos hr1 hm1
    have hc9_2 : 1 ≤ p0.nextT.nextT.c9 := by rw [nextT_c9_eq hr1]; clear * - hd0_1 hd9_1; omega
    have hhi3 := nextT_hi_ge_seven_of_c9_pos hc9_2
    rw [hcyc] at hhi3; clear * - hhi3 hhi0; omega
  have hkill_p2_lo1 : 1 ≤ p0.nextT.nextT.c1 → 1 ≤ p0.nextT.nextT.m9 → p0.nextT.nextT.c9 = 0 → False := by
    intro hc1_2 hm2 hc9_2
    have hr2 : 1 ≤ p0.nextT.nextT.r := by unfold DC.r; clear * - hc1_2; omega
    have hlo2 : p0.nextT.nextT.lo = 1 := lo_eq_one_of_pos hc1_2
    have hd0_2 : 1 ≤ p0.nextT.nextT.dC 0 := digitCount_zero_pos_of_lo_one hr2 hc9_2 hlo2
    have hd9_2 : 1 ≤ p0.nextT.nextT.dC 9 := digitCount_nine_pos_of_m9_pos hr2 hm2
    have hc9_3 : 1 ≤ p0.nextT.nextT.nextT.c9 := by rw [nextT_c9_eq hr2]; clear * - hd0_2 hd9_2; omega
    rw [hcyc] at hc9_3; clear * - hc9_3 hc9_0; omega
  by_cases h1 : k = 1 ∧ D ≤ 2
  · rcases h1 with ⟨hk1, hD2⟩
    have hp0_eq : p0 = ⟨0, 0, 0, 1, 1, 0, 0, 0, 0, D⟩ := by
      cases p0; simp only [k, D] at *; congr 1 <;> omega
    have hD12 : D = 1 ∨ D = 2 := by omega
    rcases hD12 with hD1 | hD2'
    · rw [hD1] at hp0_eq
      have h1' : (⟨0, 0, 0, 1, 1, 0, 0, 0, 0, 1⟩ : DC).nextT = ⟨0, 0, 0, 0, 1, 0, 0, 1, 0, 1⟩ := by
        rw [DC.nT_nC (by decide)]
        have : (⟨0, 0, 0, 1, 1, 0, 0, 0, 0, 1⟩ : DC).dC = mkC 0 0 0 0 3 0 1 0 0 1 := by
          funext d; fin_cases d <;> decide
        rw [this]; decide
      have h2' : (⟨0, 0, 0, 0, 1, 0, 0, 1, 0, 1⟩ : DC).nextT = ⟨0, 1, 0, 0, 0, 0, 0, 1, 0, 1⟩ := by
        rw [DC.nT_nC (by decide)]
        have : (⟨0, 0, 0, 0, 1, 0, 0, 1, 0, 1⟩ : DC).dC = mkC 0 1 0 0 0 2 0 1 0 1 := by
          funext d; fin_cases d <;> decide
        rw [this]; decide
      have h3' : (⟨0, 1, 0, 0, 0, 0, 0, 1, 0, 1⟩ : DC).nextT = ⟨0, 1, 0, 1, 0, 0, 0, 0, 0, 1⟩ := by
        rw [DC.nT_nC (by decide)]
        have : (⟨0, 1, 0, 0, 0, 0, 0, 1, 0, 1⟩ : DC).dC = mkC 0 1 1 0 0 0 0 1 1 1 := by
          funext d; fin_cases d <;> decide
        rw [this]; decide
      rw [hp0_eq, h1', h2', h3'] at hcyc; exact absurd hcyc (by decide)
    · rw [hD2'] at hp0_eq
      have h1' : (⟨0, 0, 0, 1, 1, 0, 0, 0, 0, 2⟩ : DC).nextT = ⟨0, 0, 0, 0, 2, 0, 0, 1, 0, 0⟩ := by
        rw [DC.nT_nC (by decide)]
        have : (⟨0, 0, 0, 1, 1, 0, 0, 0, 0, 2⟩ : DC).dC = mkC 0 0 0 0 3 0 1 0 0 2 := by
          funext d; fin_cases d <;> decide
        rw [this]; decide
      have h2' : (⟨0, 0, 0, 0, 2, 0, 0, 1, 0, 0⟩ : DC).nextT = ⟨0, 0, 0, 1, 0, 0, 0, 0, 1, 2⟩ := by
        rw [DC.nT_nC (by decide)]
        have : (⟨0, 0, 0, 0, 2, 0, 0, 1, 0, 0⟩ : DC).dC = mkC 0 1 0 0 1 3 0 1 0 0 := by
          funext d; fin_cases d <;> decide
        rw [this]; decide
      have h3' : (⟨0, 0, 0, 1, 0, 0, 0, 0, 1, 2⟩ : DC).nextT = ⟨1, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩ := by
        rw [DC.nT_nC (by decide)]
        have : (⟨0, 0, 0, 1, 0, 0, 0, 0, 1, 2⟩ : DC).dC = mkC 1 0 0 0 1 0 1 0 1 2 := by
          funext d; fin_cases d <;> decide
        rw [this]; decide
      rw [hp0_eq, h1', h2', h3'] at hcyc; exact absurd hcyc (by decide)
  · by_cases h2 : 2 ≤ k ∧ D = 2
    · rcases h2 with ⟨hk2, hD2⟩
      have hp1_eq : p0.nextT = ⟨0, 0, 0, 0, 2, 0, 0, 1, k - 1, 0⟩ := by
        rw [hp1, hD2]; congr 1 <;> (try split_ifs) <;> omega
      have hdc1 : (⟨0, 0, 0, 0, 2, 0, 0, 1, k - 1, 0⟩ : DC).dC =
          mkC 1 (k - 2) 1 0 1 3 0 1 (k - 1) 0 := by
        funext d; unfold DC.dC
        have ha : (⟨0, 0, 0, 0, 2, 0, 0, 1, k - 1, 0⟩ : DC).hi = 5 :=
          hi_eq_five_of_zero rfl rfl rfl rfl (by dsimp only; omega)
        have hb : (⟨0, 0, 0, 0, 2, 0, 0, 1, k - 1, 0⟩ : DC).lo = 1 :=
          lo_eq_one_of_pos (by dsimp only; omega)
        rw [ha, hb]; fin_cases d <;> dsimp only [DC.A8, DC.A7, DC.A6, DC.A5, mkC] <;> norm_num <;> try omega
      have hp2_c1 : 1 ≤ p0.nextT.nextT.c1 := by
        rw [hp1_eq, DC.nT_nC (by unfold DC.r; dsimp only; omega), hdc1]
        have h45 : 1 ≤ pOv (mkC 1 (k - 2) 1 0 1 3 0 1 (k - 1) 0) 4 5 := by
          unfold pOv ov sR
          simp only [pL, mC0, mC1, mC2, mC3, mC4,
            mC5, mC6, mC7, mC8, mC9]; omega
        unfold nCnt; dsimp only; omega
      have hp2_m9 : 1 ≤ p0.nextT.nextT.m9 := by
        by_contra h0
        have := hi_five_iff_lo_five_of_m9_zero hr1 (by rw [hp1_eq]) (by omega)
        have hlo1 : p0.nextT.lo = 1 := by rw [hp1_eq]; exact lo_eq_one_of_pos (by dsimp only; omega)
        omega
      have hp2_c9 : p0.nextT.nextT.c9 = 0 := by
        rw [hp1_eq, DC.nT_nC (by unfold DC.r; dsimp only; omega), hdc1]
        unfold nCnt pOv ov sR; simp only [pL, mC0, mC9]; omega
      exact hkill_p2_lo1 hp2_c1 hp2_m9 hp2_c9
    · by_cases h3 : 2 ≤ k ∧ D ≤ k
      · rcases h3 with ⟨hk2, hDk⟩
        have hlo1 : p0.nextT.lo = 1 := by
          rw [hp1]; exact lo_eq_one_of_pos (by dsimp only; split_ifs <;> omega)
        have hm1 : 1 ≤ p0.nextT.m9 := by rw [hp1]; dsimp only; split_ifs <;> omega
        exact hkill_lo1_m1 hlo1 hm1
      · by_cases h4 : 2 ≤ k ∧ D = k + 1
        · rcases h4 with ⟨hk2, hDk1⟩
          have hp1_eq : p0.nextT = ⟨0, 0, 0, 0, k + 1, 0, 0, 1, 0, k - 1⟩ := by
            rw [hp1, hDk1]; congr 1 <;> (try split_ifs) <;> omega
          have hdc1 : (⟨0, 0, 0, 0, k + 1, 0, 0, 1, 0, k - 1⟩ : DC).dC =
              mkC 0 1 0 0 k (k + 2) 0 1 0 (k - 1) := by
            funext d; unfold DC.dC
            have ha : (⟨0, 0, 0, 0, k + 1, 0, 0, 1, 0, k - 1⟩ : DC).hi = 5 :=
              hi_eq_five_of_zero rfl rfl rfl rfl (by dsimp only; omega)
            have hb : (⟨0, 0, 0, 0, k + 1, 0, 0, 1, 0, k - 1⟩ : DC).lo = 2 := by
              unfold DC.lo; dsimp only; rw [if_neg (by decide), if_pos (by decide)]
            rw [ha, hb]; fin_cases d <;> dsimp only [DC.A8, DC.A7, DC.A6, DC.A5, mkC] <;> norm_num <;> try omega
          have hp2_c1 : 1 ≤ p0.nextT.nextT.c1 := by
            rw [hp1_eq, DC.nT_nC (by unfold DC.r; dsimp only; omega), hdc1]
            have h45 : 1 ≤ pOv (mkC 0 1 0 0 k (k + 2) 0 1 0 (k - 1)) 4 5 := by
              unfold pOv ov sR
              simp only [pL, mC0, mC1, mC2, mC3, mC4,
                mC5, mC6, mC7, mC8, mC9]; omega
            unfold nCnt; dsimp only; omega
          have hp2_c9 : p0.nextT.nextT.c9 = 0 := by
            rw [hp1_eq, DC.nT_nC (by unfold DC.r; dsimp only; omega), hdc1]
            unfold nCnt pOv ov sR; simp only [pL, mC0]; omega
          have hp2_m9 : 1 ≤ p0.nextT.nextT.m9 := by
            by_contra h0
            have hm2_0 : p0.nextT.nextT.m9 = 0 := by omega
            have hr2 : 1 ≤ p0.nextT.nextT.r := by unfold DC.r; omega
            have hbd := nextT_m9_bound hr2
            rw [hcyc] at hbd
            by_cases h5 : p0.nextT.nextT.hi = 5
            · by_cases hl5 : p0.nextT.nextT.lo = 5
              · have := hbd.2.2 (by omega); omega
              · have := hbd.1 ⟨h5, by have := hi_ge_lo hr2; omega⟩; omega
            · by_cases hl5 : p0.nextT.nextT.lo = 5
              · have := hbd.2.1 ⟨hl5, by have := hi_ge_lo hr2; omega⟩; omega
              · have := hbd.2.2 (by omega); omega
          exact hkill_p2_lo1 hp2_c1 hp2_m9 hp2_c9
        · by_cases h5 : k + 2 ≤ D ∧ D ≤ 2 * k
          · rcases h5 with ⟨hDlo, hDhi⟩
            by_cases hDeq : D = 2 * k
            · have hp1_eq : p0.nextT = ⟨0, 0, 0, 0, k + 2, k - 2, 0, 0, 1, 0⟩ := by
                rw [hp1, hDeq]; congr 1 <;> (try split_ifs) <;> omega
              have hdc1 : (⟨0, 0, 0, 0, k + 2, k - 2, 0, 0, 1, 0⟩ : DC).dC =
                  mkC 1 0 0 0 (2 * k - 1) (2 * k + 1) 0 0 1 0 := by
                funext d; unfold DC.dC
                have ha : (⟨0, 0, 0, 0, k + 2, k - 2, 0, 0, 1, 0⟩ : DC).hi = 5 :=
                  hi_eq_five_of_zero rfl rfl rfl rfl (by dsimp only; omega)
                have hb : (⟨0, 0, 0, 0, k + 2, k - 2, 0, 0, 1, 0⟩ : DC).lo = 1 :=
                  lo_eq_one_of_pos (by dsimp only; omega)
                rw [ha, hb]; fin_cases d <;> dsimp only [DC.A8, DC.A7, DC.A6, DC.A5, mkC] <;> norm_num <;> try omega
              have hp2_c1 : 1 ≤ p0.nextT.nextT.c1 := by
                rw [hp1_eq, DC.nT_nC (by unfold DC.r; dsimp only; omega), hdc1]
                have h45 : 1 ≤ pOv (mkC 1 0 0 0 (2 * k - 1) (2 * k + 1) 0 0 1 0) 4 5 := by
                  unfold pOv ov sR
                  simp only [pL, mC0, mC1, mC2, mC3, mC4,
                    mC5, mC6, mC7, mC8, mC9]; omega
                unfold nCnt; dsimp only; omega
              have hp2_c9 : p0.nextT.nextT.c9 = 0 := by
                rw [hp1_eq, DC.nT_nC (by unfold DC.r; dsimp only; omega), hdc1]
                unfold nCnt pOv ov sR; simp only [pL, mC0, mC9]; omega
              have hp2_m9 : 1 ≤ p0.nextT.nextT.m9 := by
                by_contra h0
                have := hi_five_iff_lo_five_of_m9_zero hr1 (by rw [hp1_eq]) (by omega)
                have hlo1 : p0.nextT.lo = 1 := by rw [hp1_eq]; exact lo_eq_one_of_pos (by dsimp only; omega)
                omega
              exact hkill_p2_lo1 hp2_c1 hp2_m9 hp2_c9
            · have hlo1 : p0.nextT.lo = 1 := by
                rw [hp1]; exact lo_eq_one_of_pos (by dsimp only; split_ifs <;> omega)
              have hm1 : 1 ≤ p0.nextT.m9 := by rw [hp1]; dsimp only; split_ifs <;> omega
              exact hkill_lo1_m1 hlo1 hm1
          · by_cases h5' : k = 1 ∧ D = 3
            · rcases h5' with ⟨hk1, hD3⟩
              have hp0_eq : p0 = ⟨0, 0, 0, 1, 1, 0, 0, 0, 0, 3⟩ := by
                cases p0; simp only [k, D] at *; congr 1 <;> omega
              have h1' : (⟨0, 0, 0, 1, 1, 0, 0, 0, 0, 3⟩ : DC).nextT = ⟨0, 0, 0, 0, 3, 0, 0, 0, 0, 1⟩ := by
                rw [DC.nT_nC (by decide)]
                have : (⟨0, 0, 0, 1, 1, 0, 0, 0, 0, 3⟩ : DC).dC = mkC 0 0 0 0 3 0 1 0 0 3 := by
                  funext d; fin_cases d <;> decide
                rw [this]; decide
              have h2' : (⟨0, 0, 0, 0, 3, 0, 0, 0, 0, 1⟩ : DC).nextT = ⟨0, 0, 0, 0, 1, 0, 0, 0, 2, 1⟩ := by
                rw [DC.nT_nC (by decide)]
                have : (⟨0, 0, 0, 0, 3, 0, 0, 0, 0, 1⟩ : DC).dC = mkC 0 0 0 0 3 3 0 0 0 1 := by
                  funext d; fin_cases d <;> decide
                rw [this]; decide
              have h3' : (⟨0, 0, 0, 0, 1, 0, 0, 0, 2, 1⟩ : DC).nextT = ⟨1, 0, 1, 0, 0, 0, 1, 0, 0, 1⟩ := by
                rw [DC.nT_nC (by decide)]
                have : (⟨0, 0, 0, 0, 1, 0, 0, 0, 2, 1⟩ : DC).dC = mkC 1 1 0 0 0 2 0 0 2 1 := by
                  funext d; fin_cases d <;> decide
                rw [this]; decide
              rw [hp0_eq, h1', h2', h3'] at hcyc; exact absurd hcyc (by decide)
            · by_cases h6 : D = 2 * k + 2
              · have hp1_eq : p0.nextT = ⟨0, 0, 0, 0, k + 2, k - 1, 1, 0, 0, 0⟩ := by
                  rw [hp1, h6]; congr 1 <;> (try split_ifs) <;> omega
                have hdc1 : (⟨0, 0, 0, 0, k + 2, k - 1, 1, 0, 0, 0⟩ : DC).dC =
                    mkC 0 0 1 0 (2 * k) (2 * k + 2) 1 0 0 0 := by
                  funext d; unfold DC.dC
                  have ha : (⟨0, 0, 0, 0, k + 2, k - 1, 1, 0, 0, 0⟩ : DC).hi = 5 :=
                    hi_eq_five_of_zero rfl rfl rfl rfl (by dsimp only; omega)
                  have hb : (⟨0, 0, 0, 0, k + 2, k - 1, 1, 0, 0, 0⟩ : DC).lo = 3 := by
                    unfold DC.lo; dsimp only; rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
                  rw [ha, hb]; fin_cases d <;> dsimp only [DC.A8, DC.A7, DC.A6, DC.A5, mkC] <;> norm_num <;> try omega
                have hp2_c1 : 1 ≤ p0.nextT.nextT.c1 := by
                  rw [hp1_eq, DC.nT_nC (by unfold DC.r; dsimp only; omega), hdc1]
                  have h45 : 1 ≤ pOv (mkC 0 0 1 0 (2 * k) (2 * k + 2) 1 0 0 0) 4 5 := by
                    unfold pOv ov sR
                    simp only [pL, mC0, mC1, mC2, mC3, mC4,
                      mC5, mC6, mC7, mC8, mC9]; omega
                  unfold nCnt; dsimp only; omega
                have hp2_c9 : p0.nextT.nextT.c9 = 0 := by
                  rw [hp1_eq, DC.nT_nC (by unfold DC.r; dsimp only; omega), hdc1]
                  unfold nCnt pOv ov sR; simp only [pL, mC0]; omega
                have hp2_m9 : 1 ≤ p0.nextT.nextT.m9 := by
                  by_contra h0
                  have := hi_five_iff_lo_five_of_m9_zero hr1 (by rw [hp1_eq]) (by omega)
                  have hlo1 : p0.nextT.lo = 3 := by
                    rw [hp1_eq]; unfold DC.lo; dsimp only; rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
                  omega
                exact hkill_p2_lo1 hp2_c1 hp2_m9 hp2_c9
              · have hDbig : 2 * k + 1 ≤ D := by omega
                have hm1_pos : 1 ≤ p0.nextT.m9 := by rw [hp1]; dsimp only; split_ifs <;> omega
                have hm1_le : p0.nextT.m9 ≤ D - 4 := by rw [hp1]; dsimp only; split_ifs <;> omega
                have hlo1_34 : p0.nextT.lo = 3 ∨ p0.nextT.lo = 4 := by
                  rw [hp1]; unfold DC.lo; dsimp only
                  rw [if_neg (by split_ifs <;> omega), if_neg (by split_ifs <;> omega)]
                  by_cases h3' : 2 * k + 2 ≤ D
                  · rw [if_pos (by simp [h3'])]; exact Or.inl rfl
                  · rw [if_neg (by simp [h3']), if_pos (by omega)]; exact Or.inr rfl
                have hm2_le : p0.nextT.nextT.m9 ≤ p0.nextT.m9 + 2 :=
                  (nextT_m9_bound hr1).1 ⟨hhi1_5, by omega⟩
                have hd9_1 : 1 ≤ p0.nextT.dC 9 := digitCount_nine_pos_of_m9_pos hr1 hm1_pos
                have hhi2 : 6 ≤ p0.nextT.nextT.hi := by
                  rcases hlo1_34 with hl3 | hl4
                  · have hd2_1 : 1 ≤ p0.nextT.dC 2 := by
                      have h := digitCount_add_eq hr1 2; dsimp only [baseDigitCount] at h
                      rw [show (2 : Fin 10).val = 2 from rfl, hhi1_5, hl3] at h; norm_num at h; omega
                    have h := nextT_hi_ge_of_digitCount hr1 (a := 2) (b := 9) (by decide) (by decide) (by decide) hd2_1 hd9_1
                    change 9 - 2 ≤ _ at h; omega
                  · have hd3_1 : 1 ≤ p0.nextT.dC 3 := by
                      have h := digitCount_add_eq hr1 3; dsimp only [baseDigitCount] at h
                      rw [show (3 : Fin 10).val = 3 from rfl, hhi1_5, hl4] at h; norm_num at h; omega
                    have h := nextT_hi_ge_of_digitCount hr1 (a := 3) (b := 9) (by decide) (by decide) (by decide) hd3_1 hd9_1
                    change 9 - 3 ≤ _ at h; omega
                have hr2 : 1 ≤ p0.nextT.nextT.r := by
                  by_contra h0; have : p0.nextT.nextT.r = 0 := by omega
                  have : p0.nextT.nextT.hi = 1 := by
                    unfold DC.hi DC.r at *
                    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                  omega
                have hbd2 := nextT_m9_bound hr2
                rw [hcyc] at hbd2
                by_cases hlo2 : p0.nextT.nextT.lo = 5
                · have := hbd2.2.1 ⟨hlo2, by omega⟩
                  by_cases h0 : p0.nextT.nextT.m9 = 0
                  · omega
                  · by_cases h1' : p0.nextT.nextT.m9 = 1 <;> omega
                · have := hbd2.2.2 (by omega); omega

private theorem no_cycle3_of_hi_le_five {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hcyc : p0.nextT.nextT.nextT = p0) (hne1 : p0.nextT ≠ p0)
    (hm0 : 1 ≤ p0.m9) (hhi1 : p0.nextT.hi ≤ 5) : False := by
  have hd9 : 1 ≤ p0.dC 9 := digitCount_nine_pos_of_m9_pos hr0 hm0
  have hd0 : p0.dC 0 = 0 := by
    by_contra h; have h' := nextT_hi_ge_of_digitCount hr0 (a := 0) (b := 9) (by decide) (by decide) (by decide) (by change 1 ≤ p0.dC 0; omega) hd9; change 9 - 0 ≤ _ at h'; omega
  have hd1 : p0.dC 1 = 0 := by
    by_contra h; have h' := nextT_hi_ge_of_digitCount hr0 (a := 1) (b := 9) (by decide) (by decide) (by decide) (by change 1 ≤ p0.dC 1; omega) hd9; change 9 - 1 ≤ _ at h'; omega
  have hd2 : p0.dC 2 = 0 := by
    by_contra h; have h' := nextT_hi_ge_of_digitCount hr0 (a := 2) (b := 9) (by decide) (by decide) (by decide) (by change 1 ≤ p0.dC 2; omega) hd9; change 9 - 2 ≤ _ at h'; omega
  have hd3 : p0.dC 3 = 0 := by
    by_contra h; have h' := nextT_hi_ge_of_digitCount hr0 (a := 3) (b := 9) (by decide) (by decide) (by decide) (by change 1 ≤ p0.dC 3; omega) hd9; change 9 - 3 ≤ _ at h'; omega
  have hL4_zero : pL p0.dC 4 = 0 := by simp [pL, hd0, hd1, hd2, hd3]
  have hps0 := prefL_digitCount hr0
  dsimp only at hps0
  have hL4 := hps0.2.2.2.2.1
  rw [hL4_zero] at hL4
  simp only [DC.A8, DC.A7, DC.A6] at hL4
  have hhi6_c6 : p0.hi = 6 → 1 ≤ p0.c6 := (c_hi hr0).2.2.2.1
  have hrest_zero : p0.c9 = 0 ∧ p0.c8 = 0 ∧ p0.c7 = 0 ∧ p0.c1 = 0 ∧ p0.c2 = 0 ∧ p0.c3 = 0 ∧ p0.c6 ≤ 1 := by
    by_cases h6 : p0.hi = 6
    · have := hhi6_c6 h6; clear * - hL4 h6 this; rw [if_pos h6] at hL4; split_ifs at hL4 <;> omega
    · clear * - hL4 h6; rw [if_neg h6] at hL4; split_ifs at hL4 <;> omega
  rcases hrest_zero with ⟨hc9_0, hc8_0, hc7_0, hc1_0, hc2_0, hc3_0, hc6_le⟩
  have hc4_0 : p0.c4 = 0 := by
    by_contra h4
    have hlo4 : p0.lo = 4 := by unfold DC.lo; split_ifs <;> omega
    rw [if_pos hlo4] at hL4
    by_cases h6 : p0.hi = 6
    · have := hhi6_c6 h6; clear * - hL4 h6 this; rw [if_pos h6] at hL4; omega
    · clear * - hL4 h6; rw [if_neg h6] at hL4; omega
  by_cases hc6_0 : p0.c6 = 0
  · have hc5_pos : 1 ≤ p0.c5 := by unfold DC.r at hr0; omega
    have hhi0 : p0.hi = 5 := by
      unfold DC.hi
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hlo0 : p0.lo = 5 := by
      unfold DC.lo
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hdc0 : p0.dC = mkC 0 0 0 0 p0.c5 p0.c5 0 0 0 p0.m9 := by
      funext d; unfold DC.dC; rw [hhi0, hlo0]
      fin_cases d <;> simp only [DC.A8, DC.A7, DC.A6, DC.A5,
        hc9_0, hc8_0, hc7_0, hc6_0, hc4_0, hc3_0, hc2_0, hc1_0] <;> dsimp only [mkC] <;> norm_num <;> try omega
    exact no_cycle3_of_c5_only hr0 hcyc hne1 hm0 hc9_0 (by omega) p0.c5 hc5_pos hdc0
  · have hc6_1 : p0.c6 = 1 := by omega
    by_cases hc5_0 : p0.c5 = 0
    · have hhi0 : p0.hi = 6 := by
        unfold DC.hi
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have hlo0 : p0.lo = 6 := by
        unfold DC.lo
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_pos (by omega)]
      have hdc0 : p0.dC = mkC 0 0 0 0 1 1 0 0 0 p0.m9 := by
        funext d; unfold DC.dC; rw [hhi0, hlo0]
        fin_cases d <;> simp only [DC.A8, DC.A7, DC.A6, DC.A5,
          hc9_0, hc8_0, hc7_0, hc6_1, hc5_0, hc4_0, hc3_0, hc2_0, hc1_0] <;> dsimp only [mkC] <;> norm_num <;> try omega
      exact no_cycle3_of_c5_only hr0 hcyc hne1 hm0 hc9_0 (by omega) 1 (by decide) hdc0
    · exact no_cycle3_of_c6_c5 hr0 hcyc hm0 hc9_0 hc8_0 hc7_0 hc6_1 (by omega) hc4_0 hc3_0 hc2_0 hc1_0

/-! ### Section 7b: Ruling out non-constant `m9` (`m9_const_of_cycle3`) -/

private theorem deltaZero_sum_eq_zero (hi lo : ℕ) :
    (dZ hi lo).1 + (dZ hi lo).2.1 + (dZ hi lo).2.2.1 +
    (dZ hi lo).2.2.2.1 + (dZ hi lo).2.2.2.2.1 + (dZ hi lo).2.2.2.2.2.1 +
    (dZ hi lo).2.2.2.2.2.2.1 + (dZ hi lo).2.2.2.2.2.2.2.1 +
    (dZ hi lo).2.2.2.2.2.2.2.2 = 0 := by
  dsimp only [dZ]
  generalize dAlpha hi lo 1 = a1; generalize dAlpha hi lo 2 = a2
  generalize dAlpha hi lo 3 = a3; generalize dAlpha hi lo 4 = a4
  generalize dBeta hi lo 1 = b1; generalize dBeta hi lo 2 = b2
  generalize dBeta hi lo 3 = b3; generalize dBeta hi lo 4 = b4
  omega

private theorem nextT_of_m9_zero_to_two_aux (c : Fin 10 → ℕ)
    (c9 A8 A7 A6 A5 hi lo : ℕ)
    (hL0 : pL c 0 = 0) (hR10 : sR c 10 = 0)
    (hL10 : pL c 10 = 2 * (c9 + A8 + A7 + A6 + A5))
    (hL1 : (pL c 1 : ℤ) = c9 + dAlpha hi lo 1)
    (hL2 : (pL c 2 : ℤ) = c9 + A8 + dAlpha hi lo 2)
    (hL3 : (pL c 3 : ℤ) = c9 + A8 + A7 + dAlpha hi lo 3)
    (hL4 : (pL c 4 : ℤ) = c9 + A8 + A7 + A6 + dAlpha hi lo 4)
    (hR9 : (sR c 9 : ℤ) = c9 + dBeta hi lo 1)
    (hR8 : (sR c 8 : ℤ) = c9 + A8 + dBeta hi lo 2)
    (hR7 : (sR c 7 : ℤ) = c9 + A8 + A7 + dBeta hi lo 3)
    (hR6 : (sR c 6 : ℤ) = c9 + A8 + A7 + A6 + dBeta hi lo 4)
    (h5case : (pL c 5 = c9 + A8 + A7 + A6 + A5 - 1 ∧ sR c 5 = c9 + A8 + A7 + A6 + A5 + 1) ∨
              (pL c 5 = c9 + A8 + A7 + A6 + A5 + 1 ∧ sR c 5 = c9 + A8 + A7 + A6 + A5 - 1))
    (h18 : pL c 1 ≤ sR c 8) (h27 : pL c 2 ≤ sR c 7) (h36 : pL c 3 ≤ sR c 6)
    (h29 : sR c 9 ≤ pL c 2) (h38 : sR c 8 ≤ pL c 3) (h47 : sR c 7 ≤ pL c 4)
    (hL4le : pL c 4 ≤ c9 + A8 + A7 + A6 + A5 - 1)
    (hR6le : sR c 6 ≤ c9 + A8 + A7 + A6 + A5 - 1)
    (hr1 : 1 ≤ c9 + A8 + A7 + A6 + A5) :
    let q := nCnt c
    let d := dZ hi lo
    (q.c9 : ℤ) = c9 + d.1 ∧ (q.c8 : ℤ) = d.2.1 ∧ (q.c7 : ℤ) = A8 + d.2.2.1 ∧
    (q.c6 : ℤ) = d.2.2.2.1 ∧ (q.c5 : ℤ) = A7 + d.2.2.2.2.1 ∧ (q.c4 : ℤ) = d.2.2.2.2.2.1 ∧
    (q.c3 : ℤ) = A6 + d.2.2.2.2.2.2.1 ∧ (q.c2 : ℤ) = d.2.2.2.2.2.2.2.1 ∧
    (q.c1 : ℤ) = A5 + d.2.2.2.2.2.2.2.2 - 1 ∧ q.m9 = 2 := by
  set r := c9 + A8 + A7 + A6 + A5
  have hhalf : pL c 10 / 2 = r := by omega
  have hLle (k : ℕ) (hk : k ≤ 4) : pL c k ≤ pL c 10 / 2 := by
    have := pL_m c hk (by decide); omega
  have hRle (k : ℕ) (hk1 : 6 ≤ k) (hk2 : k ≤ 10) : sR c k ≤ pL c 10 / 2 := by
    have := sR_a c hk1 hk2; omega
  have hhi0 {a b : ℕ} (ha : 5 ≤ a) (ha10 : a ≤ 10) (hb : b ≤ 9) (hab : a < b) : pOv c a b = 0 := by
    rcases h5case with ⟨hL5, hR5⟩ | ⟨hL5, hR5⟩
    · have hLge : pL c 5 ≤ pL c a := pL_m c ha ha10
      have hRle' : sR c b ≤ sR c 6 := sR_a c (by omega) (by omega)
      exact pairOv_zero_of_suff_le_pref (by omega)
    · exact pairOv_zero_of_pref_ge_half (by have := pL_m c ha ha10; omega)
  have hlo0 {a b : ℕ} (hb : b ≤ 4) (hab : a < b) : pOv c a b = 0 := by
    rcases h5case with ⟨hL5, hR5⟩ | ⟨hL5, hR5⟩
    · exact pOv0_h (by have := sR_a c (show b + 1 ≤ 5 by omega) (by omega); omega)
    · have hLle' : pL c (a + 1) ≤ pL c 4 := pL_m c (by omega) (by decide)
      have hRge : sR c 5 ≤ sR c (b + 1) := sR_a c (by omega) (by omega)
      exact pairOv_zero_of_pref_le_suff (by omega)
  have z07 : pOv c 0 7 = 0 := pairOv_zero_of_pref_le_suff h18
  have z06 : pOv c 0 6 = 0 := pairOv_zero_of_pref_le_suff (le_trans h18 (sR_a c (by decide) (by decide)))
  have z05 : pOv c 0 5 = 0 := pairOv_zero_of_pref_le_suff (le_trans h18 (sR_a c (by decide) (by decide)))
  have z16 : pOv c 1 6 = 0 := pairOv_zero_of_pref_le_suff h27
  have z15 : pOv c 1 5 = 0 := pairOv_zero_of_pref_le_suff (le_trans h27 (sR_a c (by decide) (by decide)))
  have z25 : pOv c 2 5 = 0 := pairOv_zero_of_pref_le_suff h36
  have z29 : pOv c 2 9 = 0 := pairOv_zero_of_suff_le_pref h29
  have z39 : pOv c 3 9 = 0 := pairOv_zero_of_suff_le_pref (le_trans h29 (pL_m c (by decide) (by decide)))
  have z49 : pOv c 4 9 = 0 := pairOv_zero_of_suff_le_pref (le_trans h29 (pL_m c (by decide) (by decide)))
  have z38 : pOv c 3 8 = 0 := pairOv_zero_of_suff_le_pref h38
  have z48 : pOv c 4 8 = 0 := pairOv_zero_of_suff_le_pref (le_trans h38 (pL_m c (by decide) (by decide)))
  have z47 : pOv c 4 7 = 0 := pairOv_zero_of_suff_le_pref h47
  have h09 : pOv c 0 9 = min (pL c 1) (sR c 9) := by
    rw [pairOv_eq_ov (hLle 1 (by decide)) (hRle 9 (by decide) (by decide))]; unfold ov; simp only [Nat.reduceAdd]; rw [hL0, hR10]; omega
  have h08 : pOv c 0 8 = pL c 1 - sR c 9 := by
    rw [pairOv_eq_ov (hLle 1 (by decide)) (hRle 8 (by decide) (by decide))]; unfold ov; simp only [Nat.reduceAdd]; rw [hL0]; clear * - h18; omega
  have h19 : pOv c 1 9 = sR c 9 - pL c 1 := by
    rw [pairOv_eq_ov (hLle 2 (by decide)) (hRle 9 (by decide) (by decide))]; unfold ov; simp only [Nat.reduceAdd]; rw [hR10]; clear * - h29; omega
  have h18p : pOv c 1 8 = min (pL c 2) (sR c 8) - max (pL c 1) (sR c 9) := by
    rw [pairOv_eq_ov (hLle 2 (by decide)) (hRle 8 (by decide) (by decide))]; rfl
  have h17 : pOv c 1 7 = pL c 2 - sR c 8 := by
    rw [pairOv_eq_ov (hLle 2 (by decide)) (hRle 7 (by decide) (by decide))]; unfold ov; simp only [Nat.reduceAdd]; clear * - h18 h27; omega
  have h28 : pOv c 2 8 = sR c 8 - pL c 2 := by
    rw [pairOv_eq_ov (hLle 3 (by decide)) (hRle 8 (by decide) (by decide))]; unfold ov; simp only [Nat.reduceAdd]; clear * - h29 h38; omega
  have h27p : pOv c 2 7 = min (pL c 3) (sR c 7) - max (pL c 2) (sR c 8) := by
    rw [pairOv_eq_ov (hLle 3 (by decide)) (hRle 7 (by decide) (by decide))]; rfl
  have h26 : pOv c 2 6 = pL c 3 - sR c 7 := by
    rw [pairOv_eq_ov (hLle 3 (by decide)) (hRle 6 (by decide) (by decide))]; unfold ov; simp only [Nat.reduceAdd]; clear * - h27 h36; omega
  have h37 : pOv c 3 7 = sR c 7 - pL c 3 := by
    rw [pairOv_eq_ov (hLle 4 (by decide)) (hRle 7 (by decide) (by decide))]; unfold ov; simp only [Nat.reduceAdd]; clear * - h38 h47; omega
  have h36p : pOv c 3 6 = min (pL c 4) (sR c 6) - max (pL c 3) (sR c 7) := by
    rw [pairOv_eq_ov (hLle 4 (by decide)) (hRle 6 (by decide) (by decide))]; rfl
  have h35 : pOv c 3 5 = pL c 4 - sR c 6 := by
    unfold pOv ov; simp only [Nat.reduceAdd]; rw [hhalf]
    rcases h5case with ⟨hL5, hR5⟩ | ⟨hL5, hR5⟩ <;> clear * - h36 hL4le hR6le hL5 hR5 hr1 <;> omega
  have h46 : pOv c 4 6 = sR c 6 - pL c 4 := by
    unfold pOv ov; simp only [Nat.reduceAdd]; rw [hhalf]
    rcases h5case with ⟨hL5, hR5⟩ | ⟨hL5, hR5⟩ <;> clear * - h47 hL4le hR6le hL5 hR5 hr1 <;> omega
  have h45 : pOv c 4 5 = (r - 1) - max (pL c 4) (sR c 6) := by
    unfold pOv ov; simp only [Nat.reduceAdd]; rw [hhalf]
    rcases h5case with ⟨hL5, hR5⟩ | ⟨hL5, hR5⟩ <;> clear * - hL4le hR6le hL5 hR5 hr1 <;> omega
  have hL12 : pL c 1 ≤ pL c 2 := pL_m c (by decide) (by decide)
  have hL23 : pL c 2 ≤ pL c 3 := pL_m c (by decide) (by decide)
  have hL34 : pL c 3 ≤ pL c 4 := pL_m c (by decide) (by decide)
  have hR98 : sR c 9 ≤ sR c 8 := sR_a c (by decide) (by decide)
  have hR87 : sR c 8 ≤ sR c 7 := sR_a c (by decide) (by decide)
  have hR76 : sR c 7 ≤ sR c 6 := sR_a c (by decide) (by decide)
  have hq :
      ((nCnt c).c9 : ℤ) = c9 + (dZ hi lo).1 ∧
      ((nCnt c).c8 : ℤ) = (dZ hi lo).2.1 ∧
      ((nCnt c).c7 : ℤ) = A8 + (dZ hi lo).2.2.1 ∧
      ((nCnt c).c6 : ℤ) = (dZ hi lo).2.2.2.1 ∧
      ((nCnt c).c5 : ℤ) = A7 + (dZ hi lo).2.2.2.2.1 ∧
      ((nCnt c).c4 : ℤ) = (dZ hi lo).2.2.2.2.2.1 ∧
      ((nCnt c).c3 : ℤ) = A6 + (dZ hi lo).2.2.2.2.2.2.1 ∧
      ((nCnt c).c2 : ℤ) = (dZ hi lo).2.2.2.2.2.2.2.1 ∧
      ((nCnt c).c1 : ℤ) = A5 + (dZ hi lo).2.2.2.2.2.2.2.2 - 1 := by
    dsimp only [nCnt, dZ]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h09]; clear * - hL1 hR9; omega
    · rw [h08, h19]; clear * - hL1 hR9; omega
    · rw [z07, h18p, z29]; clear * - hL1 hL2 hR9 hR8 h18 h29 hL12 hR98; omega
    · rw [z06, h17, h28, z39]; clear * - hL2 hR8; omega
    · rw [z05, z16, h27p, z38, z49]; clear * - hL2 hL3 hR8 hR7 h27 h38 hL23 hR87; omega
    · rw [hlo0 (by decide) (by decide), z15, h26, h37, z48, hhi0 (by decide) (by decide) (by decide) (by decide)]; clear * - hL3 hR7; omega
    · rw [hlo0 (by decide) (by decide), hlo0 (by decide) (by decide), z25, h36p, z47,
        hhi0 (by decide) (by decide) (by decide) (by decide), hhi0 (by decide) (by decide) (by decide) (by decide)]
      clear * - hL3 hL4 hR7 hR6 h36 h47 hL34 hR76; omega
    · rw [hlo0 (by decide) (by decide), hlo0 (by decide) (by decide), hlo0 (by decide) (by decide), h35, h46,
        hhi0 (by decide) (by decide) (by decide) (by decide), hhi0 (by decide) (by decide) (by decide) (by decide),
        hhi0 (by decide) (by decide) (by decide) (by decide)]
      clear * - hL4 hR6; omega
    · rw [hlo0 (by decide) (by decide), hlo0 (by decide) (by decide), hlo0 (by decide) (by decide),
        hlo0 (by decide) (by decide), h45,
        hhi0 (by decide) (by decide) (by decide) (by decide), hhi0 (by decide) (by decide) (by decide) (by decide),
        hhi0 (by decide) (by decide) (by decide) (by decide), hhi0 (by decide) (by decide) (by decide) (by decide)]
      clear * - hL4 hR6 hL4le hR6le hr1; omega
  refine ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1,
    hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2, ?_⟩
  have hsum_d := deltaZero_sum_eq_zero hi lo
  have hr_eq : (nCnt c).r = r - 1 := by
    unfold DC.r; clear * - hq hsum_d hr1; omega
  have hm9_def : (nCnt c).m9 = pL c 10 - 2 * (nCnt c).r := by
    unfold nCnt DC.r; rfl
  clear * - hr_eq hm9_def hL10 hr1; omega

private theorem nextT_of_m9_zero_to_two {p : DC} (hr : 1 ≤ p.r)
    (hm0 : p.m9 = 0) (h5 : (p.hi = 5 ∧ p.lo < 5) ∨ (p.lo = 5 ∧ 5 < p.hi)) :
    let q := p.nextT
    let d := dZ p.hi p.lo
    (q.c9 : ℤ) = p.c9 + d.1 ∧ (q.c8 : ℤ) = d.2.1 ∧ (q.c7 : ℤ) = p.A8 + d.2.2.1 ∧
    (q.c6 : ℤ) = d.2.2.2.1 ∧ (q.c5 : ℤ) = p.A7 + d.2.2.2.2.1 ∧ (q.c4 : ℤ) = d.2.2.2.2.2.1 ∧
    (q.c3 : ℤ) = p.A6 + d.2.2.2.2.2.2.1 ∧ (q.c2 : ℤ) = d.2.2.2.2.2.2.2.1 ∧
    (q.c1 : ℤ) = p.A5 + d.2.2.2.2.2.2.2.2 - 1 ∧ q.m9 = 2 := by
  have hps := psDC hr
  dsimp only at hps
  rcases hps with ⟨hL0, hL1, hL2, hL3, hL4, hL5, hL10, hR10, hR9, hR8, hR7, hR6, hR5⟩
  have hsumr : p.c9 + p.A8 + p.A7 + p.A6 + p.A5 = p.r := by
    unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hhi_pos := c_hi hr
  have hlo_pos := c_lo hr
  have hhi_ge := hi_ge_lo hr
  have hhi_le := hi9 (p := p)
  have hlo_ge := lo1 (p := p)
  have hA8_hi1 : p.hi = 1 → 1 ≤ p.A8 := fun h => by unfold DC.A8; have := hhi_pos.2.2.2.2.2.2.2.2 h; omega
  have hA8_lo1 : p.lo = 1 → 1 ≤ p.A8 := fun h => by unfold DC.A8; have := hlo_pos.2.2.2.2.2.2.2.2 h; omega
  have hA8_hi8 : p.hi = 8 → 1 ≤ p.A8 := fun h => by unfold DC.A8; have := hhi_pos.2.1 h; omega
  have hA8_lo8 : p.lo = 8 → 1 ≤ p.A8 := fun h => by unfold DC.A8; have := hlo_pos.2.1 h; omega
  have hA7_hi2 : p.hi = 2 → 1 ≤ p.A7 := fun h => by unfold DC.A7; have := hhi_pos.2.2.2.2.2.2.2.1 h; omega
  have hA7_lo2 : p.lo = 2 → 1 ≤ p.A7 := fun h => by unfold DC.A7; have := hlo_pos.2.2.2.2.2.2.2.1 h; omega
  have hA7_hi7 : p.hi = 7 → 1 ≤ p.A7 := fun h => by unfold DC.A7; have := hhi_pos.2.2.1 h; omega
  have hA7_lo7 : p.lo = 7 → 1 ≤ p.A7 := fun h => by unfold DC.A7; have := hlo_pos.2.2.1 h; omega
  have hA6_hi3 : p.hi = 3 → 1 ≤ p.A6 := fun h => by unfold DC.A6; have := hhi_pos.2.2.2.2.2.2.1 h; omega
  have hA6_lo3 : p.lo = 3 → 1 ≤ p.A6 := fun h => by unfold DC.A6; have := hlo_pos.2.2.2.2.2.2.1 h; omega
  have hA6_hi6 : p.hi = 6 → 1 ≤ p.A6 := fun h => by unfold DC.A6; have := hhi_pos.2.2.2.1 h; omega
  have hA6_lo6 : p.lo = 6 → 1 ≤ p.A6 := fun h => by unfold DC.A6; have := hlo_pos.2.2.2.1 h; omega
  have hA5_ge : p.hi = 5 ∨ p.lo = 5 → 1 ≤ p.A5 := by
    rintro (h | h) <;> unfold DC.A5 <;> [have := hhi_pos.2.2.2.2.1 h; have := hlo_pos.2.2.2.2.1 h] <;> omega
  have hA5_ge2 : p.hi = 5 ∧ p.lo = 4 → 2 ≤ p.A5 := by
    rintro ⟨h1, h2⟩; unfold DC.A5; have := hhi_pos.2.2.2.2.1 h1; have := hlo_pos.2.2.2.2.2.1 h2; omega
  rw [p.nT_nC hr]
  apply nextT_of_m9_zero_to_two_aux p.dC p.c9 p.A8 p.A7 p.A6 p.A5 p.hi p.lo
    hL0 hR10 (by omega)
    (by clear * - hL1; unfold dAlpha; split_ifs at hL1 ⊢ <;> omega)
    (by clear * - hL2; unfold dAlpha; split_ifs at hL2 ⊢ <;> omega)
    (by clear * - hL3; unfold dAlpha; split_ifs at hL3 ⊢ <;> omega)
    (by clear * - hL4; unfold dAlpha; split_ifs at hL4 ⊢ <;> omega)
    (by clear * - hR9 hm0; unfold dBeta; split_ifs at hR9 ⊢ <;> omega)
    (by clear * - hR8 hm0; unfold dBeta; split_ifs at hR8 ⊢ <;> omega)
    (by clear * - hR7 hm0; unfold dBeta; split_ifs at hR7 ⊢ <;> omega)
    (by clear * - hR6 hm0; unfold dBeta; split_ifs at hR6 ⊢ <;> omega)
    (by clear * - h5 hL5 hR5 hm0 hsumr; rcases h5 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;> (split_ifs at hL5 hR5 <;> omega))
    (by clear * - hL1 hR8 hm0 hA8_lo1 hA8_lo8; split_ifs at hL1 hR8 <;> (try have := hA8_lo1 ‹_›) <;> (try have := hA8_lo8 ‹_›) <;> omega)
    (by clear * - hL2 hR7 hm0 hA7_lo2 hA7_lo7; split_ifs at hL2 hR7 <;> (try have := hA7_lo2 ‹_›) <;> (try have := hA7_lo7 ‹_›) <;> omega)
    (by clear * - hL3 hR6 hm0 hA6_lo3 hA6_lo6; split_ifs at hL3 hR6 <;> (try have := hA6_lo3 ‹_›) <;> (try have := hA6_lo6 ‹_›) <;> omega)
    (by clear * - hR9 hL2 hm0 hA8_hi1 hA8_hi8; split_ifs at hR9 hL2 <;> (try have := hA8_hi1 ‹_›) <;> (try have := hA8_hi8 ‹_›) <;> omega)
    (by clear * - hR8 hL3 hm0 hA7_hi2 hA7_hi7; split_ifs at hR8 hL3 <;> (try have := hA7_hi2 ‹_›) <;> (try have := hA7_hi7 ‹_›) <;> omega)
    (by clear * - hR7 hL4 hm0 hA6_hi3 hA6_hi6; split_ifs at hR7 hL4 <;> (try have := hA6_hi3 ‹_›) <;> (try have := hA6_hi6 ‹_›) <;> omega)
    (by clear * - h5 hL4 hA5_ge hA5_ge2; rcases h5 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := hA5_ge (Or.inl h1)
          by_cases h4 : p.lo = 4
          · have := hA5_ge2 ⟨h1, h4⟩; split_ifs at hL4 <;> omega
          · split_ifs at hL4 <;> omega
        · have := hA5_ge (Or.inr h1); split_ifs at hL4 <;> omega)
    (by clear * - h5 hR6 hm0 hA5_ge; rcases h5 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := hA5_ge (Or.inl h1); split_ifs at hR6 <;> omega
        · have := hA5_ge (Or.inr h1); split_ifs at hR6 <;> omega)
    (by omega)

private theorem deltaZero_of_lo5 (h l : Fin 10) :
    1 ≤ l.val → l.val ≤ h.val → (h.val = 5 ↔ l.val = 5) →
      (dZ h.val l.val).2.2.2.2.2.1 = 0 → (dZ h.val l.val).2.2.2.2.2.2.2.1 = 0 →
      ((dZ h.val l.val).2.1 ≤ 1 ∧ (dZ h.val l.val).2.2.2.1 ≤ 1 ∧
       ((dZ h.val l.val).2.2.2.2.2.2.2.2 < 0 → h.val = 4 ∧ l.val = 4) ∧
       ((dZ h.val l.val).2.2.2.2.2.2.1 < 0 → (h.val = 3 ∧ l.val = 3) ∨ (h.val = 6 ∧ l.val = 6)) ∧
       (h.val = 9 → (dZ h.val l.val).1 ≤ 0) ∧
       (h.val < 9 → (dZ h.val l.val).1 ≤ 0 ∨ (h.val = 1 ∧ l.val = 1))) := by
  fin_cases h <;> fin_cases l <;> decide

private theorem deltaZero_of_hi5 (h l : Fin 10) :
    1 ≤ l.val → l.val ≤ h.val → (h.val = 5 ↔ l.val = 5) →
      (dZ h.val l.val).2.1 = 0 → (dZ h.val l.val).2.2.2.1 = 0 →
      ((dZ h.val l.val).2.2.2.2.2.1 ≤ 1 ∧ (dZ h.val l.val).2.2.2.2.2.2.2.1 ≤ 1 ∧
       ((dZ h.val l.val).1 < 0 → h.val = 9 ∧ l.val = 9) ∧
       ((dZ h.val l.val).2.2.1 < 0 → (h.val = 1 ∧ l.val = 1) ∨ (h.val = 8 ∧ l.val = 8))) := by
  fin_cases h <;> fin_cases l <;> (dsimp only [Fin.val_mk, dZ, dAlpha, dBeta]; omega)

private theorem DC.ext' {p : DC} {a9 a8 a7 a6 a5 a4 a3 a2 a1 am : ℕ}
    (h9 : p.c9 = a9) (h8 : p.c8 = a8) (h7 : p.c7 = a7) (h6 : p.c6 = a6)
    (h5 : p.c5 = a5) (h4 : p.c4 = a4) (h3 : p.c3 = a3) (h2 : p.c2 = a2)
    (h1 : p.c1 = a1) (hm : p.m9 = am) : p = ⟨a9, a8, a7, a6, a5, a4, a3, a2, a1, am⟩ := by
  cases p; dsimp only at *; congr 1

private theorem nT_r0 {q : DC} (hq : q.r = 0) : q.nextT.r = 0 := by
  have hpd : q.pD = [] := by
    unfold DC.pD; unfold DC.r at hq
    have : q.c9 = 0 ∧ q.c8 = 0 ∧ q.c7 = 0 ∧ q.c6 = 0 ∧ q.c5 = 0 ∧ q.c4 = 0 ∧ q.c3 = 0 ∧ q.c2 = 0 ∧ q.c1 = 0 := by omega
    simp [this]
  unfold DC.nextT
  rw [hpd, show diffDigits [] q.m9 = [] from rfl]; decide

private theorem no_cycle3_of_m9_zero_to_two_ge_aux {c2 : Fin 10 → ℕ} {p0 p2 : DC}
    (hc14_0 : p0.c1 = 0 ∧ p0.c2 = 0 ∧ p0.c3 = 0 ∧ p0.c4 = 0)
    (hnext2 : p0 = nCnt c2)
    (hL0_2 : pL c2 0 = 0) (hR10_2 : sR c2 10 = 0) :
    p0.r ≤ pL c2 4 + pOv c2 4 9 := by
  have hov_add : ∀ a1 a2 b1 b2 b3 h : ℕ, b1 ≤ b2 → b2 ≤ b3 →
      ov a1 a2 b1 (min b2 h) + ov a1 a2 b2 (min b3 h) ≤ ov a1 a2 b1 (min b3 h) := by
    intro a1 a2 b1 b2 b3 h h12 h23; unfold ov; omega
  have hRmono : sR c2 10 ≤ sR c2 9 ∧ sR c2 9 ≤ sR c2 8 ∧ sR c2 8 ≤ sR c2 7 ∧
      sR c2 7 ≤ sR c2 6 ∧ sR c2 6 ≤ sR c2 5 :=
    ⟨sR_a c2 (by decide) (by decide), sR_a c2 (by decide) (by decide),
     sR_a c2 (by decide) (by decide), sR_a c2 (by decide) (by decide),
     sR_a c2 (by decide) (by decide)⟩
  have hLmono : pL c2 0 ≤ pL c2 1 ∧ pL c2 1 ≤ pL c2 2 ∧ pL c2 2 ≤ pL c2 3 ∧
      pL c2 3 ≤ pL c2 4 ∧ pL c2 4 ≤ pL c2 5 :=
    ⟨pL_m c2 (by decide) (by decide), pL_m c2 (by decide) (by decide),
     pL_m c2 (by decide) (by decide), pL_m c2 (by decide) (by decide),
     pL_m c2 (by decide) (by decide)⟩
  have ha0 : pOv c2 0 9 + pOv c2 0 8 + pOv c2 0 7 + pOv c2 0 6 + pOv c2 0 5 ≤ pL c2 1 - pL c2 0 := by
    unfold pOv; simp only [Nat.reduceAdd]
    have s1 := hov_add (pL c2 0) (min (pL c2 1) (pL c2 10 / 2)) (sR c2 10) (sR c2 9) (sR c2 8) (pL c2 10 / 2) hRmono.1 hRmono.2.1
    have s2 := hov_add (pL c2 0) (min (pL c2 1) (pL c2 10 / 2)) (sR c2 10) (sR c2 8) (sR c2 7) (pL c2 10 / 2) (le_trans hRmono.1 hRmono.2.1) hRmono.2.2.1
    have s3 := hov_add (pL c2 0) (min (pL c2 1) (pL c2 10 / 2)) (sR c2 10) (sR c2 7) (sR c2 6) (pL c2 10 / 2) (le_trans (le_trans hRmono.1 hRmono.2.1) hRmono.2.2.1) hRmono.2.2.2.1
    have s4 := hov_add (pL c2 0) (min (pL c2 1) (pL c2 10 / 2)) (sR c2 10) (sR c2 6) (sR c2 5) (pL c2 10 / 2) (le_trans (le_trans (le_trans hRmono.1 hRmono.2.1) hRmono.2.2.1) hRmono.2.2.2.1) hRmono.2.2.2.2
    have s5 : ov (pL c2 0) (min (pL c2 1) (pL c2 10 / 2)) (sR c2 10) (min (sR c2 5) (pL c2 10 / 2)) ≤ pL c2 1 - pL c2 0 := by clear * -; unfold ov; omega
    clear * - s1 s2 s3 s4 s5; linarith
  have ha1 : pOv c2 1 9 + pOv c2 1 8 + pOv c2 1 7 + pOv c2 1 6 ≤ pL c2 2 - pL c2 1 := by
    unfold pOv; simp only [Nat.reduceAdd]
    have s1 := hov_add (pL c2 1) (min (pL c2 2) (pL c2 10 / 2)) (sR c2 10) (sR c2 9) (sR c2 8) (pL c2 10 / 2) hRmono.1 hRmono.2.1
    have s2 := hov_add (pL c2 1) (min (pL c2 2) (pL c2 10 / 2)) (sR c2 10) (sR c2 8) (sR c2 7) (pL c2 10 / 2) (le_trans hRmono.1 hRmono.2.1) hRmono.2.2.1
    have s3 := hov_add (pL c2 1) (min (pL c2 2) (pL c2 10 / 2)) (sR c2 10) (sR c2 7) (sR c2 6) (pL c2 10 / 2) (le_trans (le_trans hRmono.1 hRmono.2.1) hRmono.2.2.1) hRmono.2.2.2.1
    have s4 : ov (pL c2 1) (min (pL c2 2) (pL c2 10 / 2)) (sR c2 10) (min (sR c2 6) (pL c2 10 / 2)) ≤ pL c2 2 - pL c2 1 := by clear * -; unfold ov; omega
    clear * - s1 s2 s3 s4; linarith
  have ha2 : pOv c2 2 9 + pOv c2 2 8 + pOv c2 2 7 ≤ pL c2 3 - pL c2 2 := by
    unfold pOv; simp only [Nat.reduceAdd]
    have s1 := hov_add (pL c2 2) (min (pL c2 3) (pL c2 10 / 2)) (sR c2 10) (sR c2 9) (sR c2 8) (pL c2 10 / 2) hRmono.1 hRmono.2.1
    have s2 := hov_add (pL c2 2) (min (pL c2 3) (pL c2 10 / 2)) (sR c2 10) (sR c2 8) (sR c2 7) (pL c2 10 / 2) (le_trans hRmono.1 hRmono.2.1) hRmono.2.2.1
    have s3 : ov (pL c2 2) (min (pL c2 3) (pL c2 10 / 2)) (sR c2 10) (min (sR c2 7) (pL c2 10 / 2)) ≤ pL c2 3 - pL c2 2 := by clear * -; unfold ov; omega
    clear * - s1 s2 s3; linarith
  have ha3 : pOv c2 3 9 + pOv c2 3 8 ≤ pL c2 4 - pL c2 3 := by
    unfold pOv; simp only [Nat.reduceAdd]
    have s1 := hov_add (pL c2 3) (min (pL c2 4) (pL c2 10 / 2)) (sR c2 10) (sR c2 9) (sR c2 8) (pL c2 10 / 2) hRmono.1 hRmono.2.1
    have s2 : ov (pL c2 3) (min (pL c2 4) (pL c2 10 / 2)) (sR c2 10) (min (sR c2 8) (pL c2 10 / 2)) ≤ pL c2 4 - pL c2 3 := by clear * -; unfold ov; omega
    clear * - s1 s2; linarith
  have h5sum : p0.r = p0.c9 + p0.c8 + p0.c7 + p0.c6 + p0.c5 := by unfold DC.r; clear * - hc14_0; omega
  rw [h5sum, hnext2]; unfold nCnt; dsimp only; clear * - ha0 ha1 ha2 ha3 hLmono hL0_2; omega

private theorem nextFromCounts_mkCounts_c9_1_2 {k : ℕ} (hk : 1 ≤ k) :
    nCnt (mkC (k - 1) 1 0 0 2 0 0 0 0 (k + 2)) =
      ⟨k - 1, 1, 0, 0, 2, 0, 0, 0, 0, 0⟩ := by
  set cm := mkC (k - 1) 1 0 0 2 0 0 0 0 (k + 2)
  have hL10 : pL cm 10 = 2 * k + 4 := by
    simp only [pL, cm, mC0, mC1, mC2, mC3, mC4,
      mC5, mC6, mC7, mC8, mC9]; omega
  have hR9 : sR cm 9 = k + 2 := by
    unfold sR; simp only [pL, cm, mC0, mC1, mC2, mC3, mC4,
      mC5, mC6, mC7, mC8, mC9]; omega
  have hb_le8 : ∀ a b, b ≤ 8 → pOv cm a b = 0 := fun a b hb =>
    pOv0_h (by have := sR_a cm (show b + 1 ≤ 9 by omega) (by decide); omega)
  have hp9 : ∀ a (ha : a ≤ 8), pOv cm a 9 = cm ⟨a, by omega⟩ := by
    intro a ha
    have hLa : pL cm (a + 1) ≤ pL cm 9 := pL_m cm (by omega) (by decide)
    have hL9 : pL cm 9 = k + 2 := by
      simp only [pL, cm, mC0, mC1, mC2, mC3, mC4,
        mC5, mC6, mC7, mC8, mC9]; omega
    have hR10 : sR cm 10 = 0 := by unfold sR; omega
    have hstep : pL cm (a + 1) = pL cm a + cm ⟨a, by omega⟩ := by interval_cases a <;> simp [pL]
    unfold pOv ov; rw [hR10, hR9]; omega
  apply nextFromCounts_eq
  · rw [hp9 0 (by decide)]; rfl
  · rw [hb_le8 0 8 (by decide), hp9 1 (by decide)]; rfl
  · rw [hb_le8 0 7 (by decide), hb_le8 1 8 (by decide), hp9 2 (by decide)]; rfl
  · rw [hb_le8 0 6 (by decide), hb_le8 1 7 (by decide), hb_le8 2 8 (by decide), hp9 3 (by decide)]; rfl
  · rw [hb_le8 0 5 (by decide), hb_le8 1 6 (by decide), hb_le8 2 7 (by decide), hb_le8 3 8 (by decide), hp9 4 (by decide)]; rfl
  · rw [hb_le8 0 4 (by decide), hb_le8 1 5 (by decide), hb_le8 2 6 (by decide), hb_le8 3 7 (by decide), hb_le8 4 8 (by decide), hp9 5 (by decide)]; rfl
  · rw [hb_le8 0 3 (by decide), hb_le8 1 4 (by decide), hb_le8 2 5 (by decide), hb_le8 3 6 (by decide), hb_le8 4 7 (by decide), hb_le8 5 8 (by decide), hp9 6 (by decide)]; rfl
  · rw [hb_le8 0 2 (by decide), hb_le8 1 3 (by decide), hb_le8 2 4 (by decide), hb_le8 3 5 (by decide), hb_le8 4 6 (by decide), hb_le8 5 7 (by decide), hb_le8 6 8 (by decide), hp9 7 (by decide)]; rfl
  · rw [hb_le8 0 1 (by decide), hb_le8 1 2 (by decide), hb_le8 2 3 (by decide), hb_le8 3 4 (by decide), hb_le8 4 5 (by decide), hb_le8 5 6 (by decide), hb_le8 6 7 (by decide), hb_le8 7 8 (by decide), hp9 8 (by decide)]; rfl
  · unfold DC.r; rw [hL10]; dsimp only; omega

private theorem no_cycle3_of_m9_zero_to_two_ge_tail {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hr1 : 1 ≤ p0.nextT.r) (hm0 : p0.m9 = 0)
    (hlo0 : p0.lo = 5) (hhi0 : 5 < p0.hi) (hc9_2 : 2 ≤ p0.nextT.nextT.c9)
    (hp0_eq : p0 = ⟨p0.nextT.nextT.c9 - 1, 1, 0, 0, 2, 0, 0, 0, 0, 0⟩) : False := by
  have hhi0_9 : p0.hi = 9 := by rw [hp0_eq]; unfold DC.hi; dsimp only; rw [if_pos (by clear * - hc9_2; omega)]
  have h1 := nextT_of_m9_zero_to_two hr0 hm0 (Or.inr ⟨hlo0, hhi0⟩)
  dsimp only at h1
  rw [hhi0_9, hlo0] at h1
  have hd95 : dZ 9 5 = (-1, 1, 0, 0, 0, 0, 0, 0, 0) := rfl
  rw [hd95] at h1; dsimp only at h1
  have hp1_c9 : p0.nextT.c9 = p0.nextT.nextT.c9 - 2 := by
    have : p0.c9 = p0.nextT.nextT.c9 - 1 := congrArg DC.c9 hp0_eq
    clear * - this h1 hc9_2; omega
  have hp1_c1 : p0.nextT.c1 = 1 := by
    have : p0.A5 = 2 := by rw [hp0_eq]; rfl
    clear * - this h1; omega
  have hp1_lo : p0.nextT.lo = 1 := lo_eq_one_of_pos (by clear * - hp1_c1; omega)
  have hc9_2_le : p0.nextT.nextT.c9 ≤ p0.nextT.dC 0 := by
    have h := nextT_c9_eq hr1; clear * - h; omega
  have hd0_1 : p0.nextT.dC 0 ≤ p0.nextT.c9 + 1 := by
    have h := digitCount_add_eq hr1 0
    rw [show (0 : Fin 10).val = 0 from rfl, hp1_lo] at h
    dsimp only [baseDigitCount] at h
    split_ifs at h <;> omega
  omega

private theorem no_cycle3_of_m9_zero_to_two_ge {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hcyc : p0.nextT.nextT.nextT = p0) (hne1 : p0.nextT ≠ p0)
    (hm0 : p0.m9 = 0) (h5 : (p0.hi = 5 ∧ p0.lo < 5) ∨ (p0.lo = 5 ∧ 5 < p0.hi))
    (hm2 : 1 ≤ p0.nextT.nextT.m9) : False := by
  have hr1 : 1 ≤ p0.nextT.r := by
    by_contra h0; have : p0.nextT.r = 0 := by omega
    have h1 := nextT_of_m9_zero_to_two hr0 hm0 h5
    have hlen1 := nT_len hr0
    unfold DC.len at hlen1
    have hr0_1 : p0.r = 1 := by omega
    have hhl : p0.hi = p0.lo := by
      have hhi := c_hi hr0; have hlo := c_lo hr0
      unfold DC.r at hr0_1
      have h1' := hi9 (p := p0); have h2' := lo1 (p := p0); have h3' := hi_ge_lo hr0
      interval_cases p0.hi <;> interval_cases p0.lo <;> simp_all <;> omega
    omega
  have hr2 : 1 ≤ p0.nextT.nextT.r := by
    by_contra h0
    have hzero := nT_r0 (by omega : p0.nextT.nextT.r = 0)
    rw [hcyc] at hzero; omega
  rcases h5 with ⟨hhi0, hlo0⟩ | ⟨hlo0, hhi0⟩
  · have hcyc2 : p0.nextT.nextT.nextT.nextT.nextT = p0.nextT.nextT := by rw [hcyc]
    have hne2 : p0.nextT.nextT.nextT ≠ p0.nextT.nextT := by
      intro heq; rw [hcyc] at heq
      have : p0.nextT.nextT.nextT = p0.nextT := by rw [← heq]
      rw [hcyc] at this; exact hne1 this.symm
    exact no_cycle3_of_hi_le_five hr2 hcyc2 hne2 hm2 (by rw [hcyc]; omega)
  · set p2 := p0.nextT.nextT
    have hp2_next : p2.nextT = p0 := hcyc
    have hlen2 : p2.len = p0.len := (nT_len hr1).trans (nT_len hr0)
    have hm2_ge2 : 2 ≤ p2.m9 := by unfold DC.len at hlen2; omega
    have hc14_0 : p0.c1 = 0 ∧ p0.c2 = 0 ∧ p0.c3 = 0 ∧ p0.c4 = 0 := by
      have h := c0_lo (p := p0)
      refine ⟨h.1 (by omega), h.2.1 (by omega), h.2.2.1 (by omega), h.2.2.2.1 (by omega)⟩
    have hps2 := psDC hr2
    dsimp only at hps2
    rcases hps2 with ⟨hL0_2, hL1_2, _, _, hL4_2, hL5_2, hL10_2, hR10_2, hR9_2, _, _, _, hR5_2⟩
    set c2 := p2.dC
    have hhalf2 : pL c2 10 / 2 = p2.r + p2.m9 / 2 := by omega
    have hnext2 : p0 = nCnt c2 := by rw [← hp2_next, p2.nT_nC hr2]
    have ha4 : pOv c2 4 9 ≤ pL c2 5 - pL c2 4 ∧ pOv c2 4 9 ≤ sR c2 9 - pL c2 4 := by
      clear * - hR10_2; unfold pOv ov; simp only [Nat.reduceAdd]; rw [hR10_2]; omega
    have hp0_r : p0.r = p2.r + p2.m9 / 2 := by unfold DC.len at hlen2; omega
    have hp0_r_le : p0.r ≤ pL c2 4 + pOv c2 4 9 :=
      no_cycle3_of_m9_zero_to_two_ge_aux (p2 := p2) hc14_0 hnext2 hL0_2 hR10_2
    have hL45 : pL c2 4 ≤ pL c2 5 := pL_m c2 (by decide) (by decide)
    have hL5_ge : p2.r + p2.m9 / 2 ≤ pL c2 5 := by clear * - hp0_r hp0_r_le ha4 hL45; omega
    have hR9_ge : p2.r + p2.m9 / 2 ≤ sR c2 9 := by
      by_cases h4 : pL c2 4 ≤ sR c2 9
      · clear * - h4 hp0_r hp0_r_le ha4; omega
      · have h0 : pOv c2 4 9 = 0 := by clear * - h4 ha4; omega
        have hge : p2.r + p2.m9 / 2 ≤ pL c2 4 := by clear * - hp0_r hp0_r_le h0; omega
        have hsumr2 : p2.c9 + p2.A8 + p2.A7 + p2.A6 + p2.A5 = p2.r := by
          unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
        have hlo2_4 : p2.lo = 4 → 1 ≤ p2.A5 := by
          intro h4'; unfold DC.A5; have := (c_lo hr2).2.2.2.2.2.1 h4'; omega
        clear * - hL4_2 hge hsumr2 hlo2_4 hm2_ge2
        split_ifs at hL4_2 <;> (try have := hlo2_4 (by assumption)) <;> omega
    have hm2_even : p2.m9 % 2 = 0 := by unfold DC.len at hlen2; omega
    have hm2_2 : p2.m9 = 2 := by clear * - hL5_ge hL5_2 hm2_ge2 hm2_even; split_ifs at hL5_2 <;> omega
    have hlo2_5 : p2.lo = 5 := by clear * - hL5_ge hL5_2 hm2_2; split_ifs at hL5_2 <;> omega
    have hhi2_ne5 : p2.hi ≠ 5 := by clear * - hL5_ge hL5_2 hm2_2; split_ifs at hL5_2 <;> omega
    have hsumr2 : p2.c9 + p2.A8 + p2.A7 + p2.A6 + p2.A5 = p2.r := by
      unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
    have hA5_2 : 1 ≤ p2.A5 := by
      unfold DC.A5; have := (c_lo hr2).2.2.2.2.1 hlo2_5; omega
    have hhi2_ne1 : p2.hi ≠ 1 := fun h => by
      have h1 := (c_lo hr2).2.2.2.2.1 hlo2_5
      have h2 := (c0_hi (p := p2)).2.2.2.2.1 (by omega)
      omega
    have hA_vals : p2.A5 = 1 ∧ p2.A6 = 0 ∧ p2.A7 = 0 ∧ p2.A8 = 0 := by
      clear * - hR9_ge hR9_2 hm2_2 hlo2_5 hhi2_ne1 hsumr2 hA5_2; split_ifs at hR9_2 <;> omega
    rcases hA_vals with ⟨hA5_2_1, hA6_2_0, hA7_2_0, hA8_2_0⟩
    have hc9_2_pos : 1 ≤ p2.c9 := by
      by_contra h0
      have hc5_2 : 1 ≤ p2.c5 := (c_lo hr2).2.2.2.2.1 hlo2_5
      have hhi5 : p2.hi = 5 := by
        unfold DC.hi
        unfold DC.A8 at hA8_2_0; unfold DC.A7 at hA7_2_0
        unfold DC.A6 at hA6_2_0; unfold DC.A5 at hA5_2_1
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact hhi2_ne5 hhi5
    have hhi2_9 : p2.hi = 9 := by unfold DC.hi; rw [if_pos (by clear * - hc9_2_pos; omega)]
    have hdc2 : p2.dC = mkC (p2.c9 - 1) 1 0 0 2 0 0 0 0 (p2.c9 + 2) := by
      funext d; unfold DC.dC; rw [hhi2_9, hlo2_5, hA8_2_0, hA7_2_0, hA6_2_0, hA5_2_1, hm2_2]
      fin_cases d <;> (simp only [mkC, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte]; try (clear * - hc9_2_pos; omega))
    have hp0_eq : p0 = ⟨p2.c9 - 1, 1, 0, 0, 2, 0, 0, 0, 0, 0⟩ := by
      rw [hnext2]; change nCnt p2.dC = _; rw [hdc2]
      exact nextFromCounts_mkCounts_c9_1_2 hc9_2_pos
    by_cases hc9_1 : p2.c9 = 1
    · have : p2.m9 = 0 := by change p0.nextT.nextT.m9 = 0; rw [hp0_eq, hc9_1]; decide
      omega
    · have hc9_2 : 2 ≤ p2.c9 := by clear * - hc9_2_pos hc9_1; omega
      exact no_cycle3_of_m9_zero_to_two_ge_tail hr0 hr1 hm0 hlo0 hhi0 hc9_2 hp0_eq

private theorem sortedOfCounts_getElem_of_prefL (c : Fin 10 → ℕ) (d : ℕ) (hd : d < 10)
    (k : ℕ) (hk : k < (sCnt c).length)
    (h1 : pL c d ≤ k) (h2 : k < pL c (d + 1)) :
    (sCnt c)[k]'hk = d := by
  have hrep : ∀ (l₁ l₂ : List ℕ) (m v j : ℕ) (hj : j < (l₁ ++ List.replicate m v ++ l₂).length),
      l₁.length ≤ j → j < l₁.length + m → (l₁ ++ List.replicate m v ++ l₂)[j]'hj = v := by
    intro l₁ l₂ m v j hj hlo hhi
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_replicate]; omega)]
    rw [List.getElem_append_right hlo, List.getElem_replicate]
  have hassoc : ∀ (l₁ l₂ : List ℕ) (m v j : ℕ) (hj : j < (l₁ ++ List.replicate m v ++ l₂).length)
      (s : List ℕ) (hs : s = l₁ ++ List.replicate m v ++ l₂) (hk' : j < s.length),
      l₁.length ≤ j → j < l₁.length + m → s[j]'hk' = v := by
    intro l₁ l₂ m v j hj s hs hk' hlo hhi; subst hs; exact hrep l₁ l₂ m v j hk' hlo hhi
  interval_cases d <;> simp only [pL] at h1 h2
  · exact hassoc [] _ (c 0) 0 k (by unfold sCnt at hk; simpa only [List.nil_append, List.append_assoc] using hk)
      (sCnt c) (by unfold sCnt; simp only [List.nil_append, List.append_assoc]) hk (by simp) (by simp; omega)
  · exact hassoc (List.replicate (c 0) 0) _ (c 1) 1 k (by unfold sCnt at hk; simpa only [List.append_assoc] using hk)
      (sCnt c) (by unfold sCnt; simp only [List.append_assoc]) hk (by simp; omega) (by simp; omega)
  · exact hassoc (List.replicate (c 0) 0 ++ List.replicate (c 1) 1) _ (c 2) 2 k
      (by unfold sCnt at hk; simpa only [List.append_assoc] using hk)
      (sCnt c) (by unfold sCnt; simp only [List.append_assoc]) hk (by simp; omega) (by simp; omega)
  · exact hassoc (List.replicate (c 0) 0 ++ List.replicate (c 1) 1 ++ List.replicate (c 2) 2) _ (c 3) 3 k
      (by unfold sCnt at hk; simpa only [List.append_assoc] using hk)
      (sCnt c) (by unfold sCnt; simp only [List.append_assoc]) hk (by simp; omega) (by simp; omega)
  · exact hassoc (List.replicate (c 0) 0 ++ List.replicate (c 1) 1 ++ List.replicate (c 2) 2 ++ List.replicate (c 3) 3) _ (c 4) 4 k
      (by unfold sCnt at hk; simpa only [List.append_assoc] using hk)
      (sCnt c) (by unfold sCnt; simp only [List.append_assoc]) hk (by simp; omega) (by simp; omega)
  · exact hassoc (List.replicate (c 0) 0 ++ List.replicate (c 1) 1 ++ List.replicate (c 2) 2 ++ List.replicate (c 3) 3 ++ List.replicate (c 4) 4) _ (c 5) 5 k
      (by unfold sCnt at hk; simpa only [List.append_assoc] using hk)
      (sCnt c) (by unfold sCnt; simp only [List.append_assoc]) hk (by simp; omega) (by simp; omega)
  · exact hassoc (List.replicate (c 0) 0 ++ List.replicate (c 1) 1 ++ List.replicate (c 2) 2 ++ List.replicate (c 3) 3 ++ List.replicate (c 4) 4 ++ List.replicate (c 5) 5) _ (c 6) 6 k
      (by unfold sCnt at hk; simpa only [List.append_assoc] using hk)
      (sCnt c) (by unfold sCnt; simp only [List.append_assoc]) hk (by simp; omega) (by simp; omega)
  · exact hassoc (List.replicate (c 0) 0 ++ List.replicate (c 1) 1 ++ List.replicate (c 2) 2 ++ List.replicate (c 3) 3 ++ List.replicate (c 4) 4 ++ List.replicate (c 5) 5 ++ List.replicate (c 6) 6) _ (c 7) 7 k
      (by unfold sCnt at hk; simpa only [List.append_assoc] using hk)
      (sCnt c) (by unfold sCnt; simp only [List.append_assoc]) hk (by simp; omega) (by simp; omega)
  · exact hassoc (List.replicate (c 0) 0 ++ List.replicate (c 1) 1 ++ List.replicate (c 2) 2 ++ List.replicate (c 3) 3 ++ List.replicate (c 4) 4 ++ List.replicate (c 5) 5 ++ List.replicate (c 6) 6 ++ List.replicate (c 7) 7) _ (c 8) 8 k
      (by unfold sCnt at hk; simpa only [List.append_assoc] using hk)
      (sCnt c) (by unfold sCnt; simp only [List.append_assoc]) hk (by simp; omega) (by simp; omega)
  · exact hassoc (List.replicate (c 0) 0 ++ List.replicate (c 1) 1 ++ List.replicate (c 2) 2 ++ List.replicate (c 3) 3 ++ List.replicate (c 4) 4 ++ List.replicate (c 5) 5 ++ List.replicate (c 6) 6 ++ List.replicate (c 7) 7 ++ List.replicate (c 8) 8) [] (c 9) 9 k
      (by unfold sCnt at hk; simpa only [List.append_nil, List.append_assoc] using hk)
      (sCnt c) (by unfold sCnt; simp only [List.append_nil, List.append_assoc]) hk (by simp; omega) (by simp; omega)

private theorem m9_pos_of_lt_half {c : Fin 10 → ℕ} {d : ℕ} (hd : d < 10)
    (heven : pL c 10 % 2 = 0)
    (hlt1 : pL c d < pL c 10 / 2) (hlt2 : pL c 10 / 2 < pL c (d + 1)) :
    1 ≤ (nCnt c).m9 := by
  set h := pL c 10 / 2
  have hL10 : pL c 10 = 2 * h := by omega
  rw [← diffCountOfSorted_sortedOfCounts c]
  set s := sCnt c
  have hslen : s.length = 2 * h := by
    have hlen : (sCnt c).length = pL c 10 := by
      unfold sCnt pL
      simp only [List.length_append, List.length_replicate]
    exact hlen.trans hL10
  have hslen' : (sCnt c).length = 2 * h := hslen
  have hi_lt : h - 1 < h := by omega
  have hs1 : s[h - 1]'(by omega) = d := sortedOfCounts_getElem_of_prefL c d hd (h - 1) (by omega) (by omega) (by omega)
  have hs2 : s[2 * h - 1 - (h - 1)]'(by omega) = d := sortedOfCounts_getElem_of_prefL c d hd (2 * h - 1 - (h - 1)) (by omega) (by omega) (by omega)
  have hlt_ds : ∀ x ∈ dLst s, x ≤ 9 := by
    intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨i, hi, rfl⟩
    simp only [dLst, List.getElem_map, List.getElem_range]
    have hi2 : s.length - 1 - i < s.length := by simp [dLst] at hi; omega
    rw [getElem!_pos s _ hi2]
    have hle : s[s.length - 1 - i]'hi2 ≤ 9 := sortedOfCounts_getElem_le_nine c hi2
    omega
  have hf := filter_pos_length_eq_sum_count (dLst s) hlt_ds
  have hcard := card_range_filter_pos (dLst s)
  have hlen_d : (dLst s).length = h := by simp [dLst, hslen]
  have hcard_lt : ((Finset.range (dLst s).length).filter
      (fun i => 0 < (dLst s)[i]!)).card < h := by
    have hss : (Finset.range (dLst s).length).filter
        (fun i => 0 < (dLst s)[i]!) ⊂ Finset.range (dLst s).length := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hmem : h - 1 ∈ (Finset.range (dLst s).length).filter
          (fun i => 0 < (dLst s)[i]!) := by
        rw [heq]; exact Finset.mem_range.mpr (by omega)
      rw [Finset.mem_filter] at hmem
      have hget : (dLst s)[h - 1]! = s[s.length - 1 - (h - 1)]! - s[h - 1]! := by
        rw [getElem!_pos (dLst s) (h - 1) (by omega)]
        simp [dLst]
      have h1' : s[h - 1]! = d := by rw [getElem!_pos s (h - 1) (by omega)]; exact hs1
      have h2' : s[s.length - 1 - (h - 1)]! = d := by
        rw [getElem!_pos s (s.length - 1 - (h - 1)) (by omega)]
        simpa only [hslen] using hs2
      rw [hget, h1', h2'] at hmem; omega
    calc ((Finset.range (dLst s).length).filter _).card
        < (Finset.range (dLst s).length).card := Finset.card_lt_card hss
      _ = h := by rw [Finset.card_range, hlen_d]
  have hr_eq : (dCnt s).r =
      ((dLst s).filter (fun x => decide (0 < x))).length := hf.symm
  have hm9_eq : (dCnt s).m9 = s.length - 2 * (dCnt s).r := by
    unfold dCnt DC.r; rfl
  omega

private theorem ov_pair_sum_pos {c : Fin 10 → ℕ} (h1 : pL c 3 < min (pL c 5) (sR c 8))
    (h2 : min (pL c 5) (sR c 8) ≤ pL c 10 / 2) :
    1 ≤ pOv c 3 8 + pOv c 3 9 + pOv c 4 8 + pOv c 4 9 := by
  have hR : sR c 10 ≤ sR c 9 ∧ sR c 9 ≤ sR c 8 :=
    ⟨sR_a c (by decide) (by decide), sR_a c (by decide) (by decide)⟩
  have hL : pL c 3 ≤ pL c 4 ∧ pL c 4 ≤ pL c 5 :=
    ⟨pL_m c (by decide) (by decide), pL_m c (by decide) (by decide)⟩
  have hR10 : sR c 10 = 0 := by unfold sR; omega
  unfold pOv ov; simp only [Nat.reduceAdd]; rw [hR10]; omega

private theorem no_cycle3_of_m9_zero_to_two_zero_lo5_hi9 {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hr1 : 1 ≤ p0.nextT.r)
    (hm0 : p0.m9 = 0) (hm2 : p0.nextT.nextT.m9 = 0)
    (hlo0 : p0.lo = 5) (h9 : p0.hi = 9)
    (hc5_pos : 1 ≤ p0.c5) (hp0_c8_le : p0.c8 ≤ 1) (hp0_c9_le : p0.c9 ≤ p0.nextT.nextT.c9)
    (hp2_c3456 : p0.nextT.nextT.c3 = 0 ∧ p0.nextT.nextT.c4 = 0 ∧ p0.nextT.nextT.c5 = 0 ∧ p0.nextT.nextT.c6 = 0)
    (hA0 : p0.A5 = p0.c5 ∧ p0.A6 = p0.c6 ∧ p0.A7 = p0.c7 ∧ p0.A8 = p0.c8) : False := by
  set p1 := p0.nextT
  set p2 := p1.nextT
  have h1 := nextT_of_m9_zero_to_two hr0 hm0 (Or.inr ⟨hlo0, by omega⟩)
  dsimp only at h1; rw [show p0.nextT = p1 from rfl] at h1
  have hc9_pos : 1 ≤ p0.c9 := (c_hi hr0).1 h9
  have hdz : dZ 9 5 = (-1, 1, 0, 0, 0, 0, 0, 0, 0) := rfl
  rw [h9, hlo0, hdz] at h1; dsimp only at h1
  have hp1_c9_eq : p1.c9 = p0.c9 - 1 := by omega
  have hc9_2_le : p2.c9 ≤ p1.dC 0 := by
    change p1.nextT.c9 ≤ _; rw [nextT_c9_eq hr1]; omega
  have hd0_1 : p1.dC 0 + (if 9 - p1.hi = 0 then 1 else 0) = p1.c9 + (if p1.lo = 1 then 1 else 0) := by
    have h := digitCount_add_eq hr1 0
    rw [show (0 : Fin 10).val = 0 from rfl] at h; dsimp only [baseDigitCount] at h
    have hhi1 := hi_ge_one (p := p1); have hhi9 := hi9 (p := p1)
    have hlo1 := lo1 (p := p1)
    clear * - h hhi1 hhi9 hlo1; split_ifs at h ⊢ <;> omega
  have hp1_lo1 : p1.lo = 1 := by clear * - hd0_1 hc9_2_le hp0_c9_le hp1_c9_eq hc9_pos; split_ifs at hd0_1 <;> omega
  have hp1_hi_lt9 : p1.hi < 9 := by clear * - hd0_1 hc9_2_le hp0_c9_le hp1_c9_eq hc9_pos; split_ifs at hd0_1 <;> omega
  have hp1_c9_0 : p1.c9 = 0 := by
    by_contra hne; have : p1.hi = 9 := by unfold DC.hi; rw [if_pos (by omega)]
    omega
  have hc9_0_1 : p0.c9 = 1 := by omega
  have hc5_ge2 : 2 ≤ p0.c5 := by have := (c_lo hr1).2.2.2.2.2.2.2.2 hp1_lo1; omega
  have hp1_eq : p1 = ⟨0, 1, p0.c8, 0, p0.c7, 0, p0.c6, 0, p0.c5 - 1, 2⟩ :=
    DC.ext' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hhi1 : p1.hi = 8 := by
    rw [hp1_eq]; unfold DC.hi; dsimp only; rw [if_neg (by decide), if_pos (by decide)]
  have hps1 := psDC hr1
  dsimp only at hps1
  rcases hps1 with ⟨_, _, hL2_1, hL3_1, _, hL5_1, hL10_1, _, _, hR8_1, hR7_1, _, _⟩
  have hA1 : p1.A8 = p0.c5 ∧ p1.A7 = p0.c8 ∧ p1.A6 = p0.c6 ∧ p1.A5 = p0.c7 ∧
      p1.r = p0.c5 + p0.c8 + p0.c6 + p0.c7 := by
    rw [hp1_eq]; unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; dsimp only; omega
  by_cases h67 : 1 ≤ p0.c6 + p0.c7
  · have hL3_val : pL p1.dC 3 = p0.c5 + p0.c8 := by
      clear * - hL3_1 hA1 hhi1 hp1_lo1 hp1_c9_0; split_ifs at hL3_1 <;> omega
    have hL5_val : pL p1.dC 5 = p0.c5 + p0.c8 + p0.c6 + p0.c7 := by
      clear * - hL5_1 hA1 hhi1 hp1_lo1; split_ifs at hL5_1 <;> omega
    have hR8_val : sR p1.dC 8 = p0.c5 + 2 := by
      clear * - hR8_1 hA1 hhi1 hp1_lo1 hp1_c9_0 h1; split_ifs at hR8_1 <;> omega
    have hov := ov_pair_sum_pos (c := p1.dC) (by clear * - hL3_val hL5_val hR8_val h67 hp0_c8_le; omega)
      (by clear * - hL5_val hR8_val hL10_1 h1 hA1; omega)
    have : 1 ≤ p2.c4 + p2.c5 + p2.c6 := by
      change 1 ≤ p1.nextT.c4 + p1.nextT.c5 + p1.nextT.c6
      rw [p1.nT_nC hr1]; unfold nCnt; dsimp only; clear * - hov; omega
    omega
  · have hc6_0 : p0.c6 = 0 := by omega
    have hc7_0 : p0.c7 = 0 := by omega
    by_cases hc8_0 : p0.c8 = 0
    · have hdc1 : p1.dC = mkC 1 (p0.c5 - 2) 1 0 0 0 0 0 p0.c5 2 := by
        funext d; unfold DC.dC; rw [hhi1, hp1_lo1, hp1_c9_0, hA1.1, hA1.2.1, hA1.2.2.1, hA1.2.2.2.1, h1.2.2.2.2.2.2.2.2.2, hc8_0, hc6_0, hc7_0]
        fin_cases d <;> dsimp only [mkC] <;> norm_num <;> try omega
      have hm2_pos : 1 ≤ p2.m9 := by
        change 1 ≤ p1.nextT.m9; rw [p1.nT_nC hr1, hdc1]
        exact m9_pos_of_lt_half (d := 8) (by decide)
          (by clear * - hc5_ge2; simp only [pL, mC0, mC1, mC2, mC3, mC4,
            mC5, mC6, mC7, mC8, mC9]; omega)
          (by clear * - hc5_ge2; simp only [pL, mC0, mC1, mC2, mC3, mC4,
            mC5, mC6, mC7, mC8, mC9]; omega)
          (by clear * - hc5_ge2; simp only [pL, mC0, mC1, mC2, mC3, mC4,
            mC5, mC6, mC7, mC8, mC9]; omega)
      omega
    · have hc8_1 : p0.c8 = 1 := by omega
      have hdc1 : p1.dC = mkC 1 (p0.c5 - 2) 2 0 0 0 0 1 p0.c5 2 := by
        funext d; unfold DC.dC; rw [hhi1, hp1_lo1, hp1_c9_0, hA1.1, hA1.2.1, hA1.2.2.1, hA1.2.2.2.1, h1.2.2.2.2.2.2.2.2.2, hc8_1, hc6_0, hc7_0]
        fin_cases d <;> dsimp only [mkC] <;> norm_num <;> try omega
      have hp2_c6 : 1 ≤ p2.c6 := by
        change 1 ≤ p1.nextT.c6; rw [p1.nT_nC hr1, hdc1]
        have h28 : 1 ≤ pOv (mkC 1 (p0.c5 - 2) 2 0 0 0 0 1 p0.c5 2) 2 8 := by
          clear * - hc5_ge2; unfold pOv ov sR
          simp only [Nat.reduceAdd, pL, mC0, mC1, mC2, mC3, mC4,
            mC5, mC6, mC7, mC8, mC9]; omega
        unfold nCnt; dsimp only; clear * - h28; omega
      omega

private theorem no_cycle3_of_m9_zero_to_two_zero_lo5 {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hcyc : p0.nextT.nextT.nextT = p0)
    (hm0 : p0.m9 = 0) (hlo0 : p0.lo = 5) (hhi0 : 5 < p0.hi)
    (hm2 : p0.nextT.nextT.m9 = 0) : False := by
  have hr1 : 1 ≤ p0.nextT.r := by
    have h1 := nextT_of_m9_zero_to_two hr0 hm0 (Or.inr ⟨hlo0, hhi0⟩)
    have hlen1 := nT_len hr0
    unfold DC.len at hlen1
    by_contra h0
    have hr0_1 : p0.r = 1 := by omega
    have hhi := c_hi hr0; have hlo := c_lo hr0
    unfold DC.r at hr0_1
    have h1' := hi9 (p := p0); have h2' := lo1 (p := p0)
    interval_cases p0.hi <;> simp_all <;> omega
  have hr2 : 1 ≤ p0.nextT.nextT.r := by
    have hlen2 : p0.nextT.nextT.len = p0.len := (nT_len hr1).trans (nT_len hr0)
    unfold DC.len at hlen2; omega
  set p1 := p0.nextT
  set p2 := p1.nextT
  have h1 := nextT_of_m9_zero_to_two hr0 hm0 (Or.inr ⟨hlo0, hhi0⟩)
  dsimp only at h1
  rw [show p0.nextT = p1 from rfl] at h1
  have h2 := nextT_of_m9_zero hr2 hm2 (by rw [show p2.nextT = p0 from hcyc]; exact hm0)
  dsimp only at h2
  rw [show p2.nextT = p0 from hcyc] at h2
  have hc14_0 : p0.c1 = 0 ∧ p0.c2 = 0 ∧ p0.c3 = 0 ∧ p0.c4 = 0 := by
    have h := c0_lo (p := p0)
    refine ⟨h.1 (by omega), h.2.1 (by omega), h.2.2.1 (by omega), h.2.2.2.1 (by omega)⟩
  have hc5_pos : 1 ≤ p0.c5 := (c_lo hr0).2.2.2.2.1 hlo0
  have hA0 : p0.A5 = p0.c5 ∧ p0.A6 = p0.c6 ∧ p0.A7 = p0.c7 ∧ p0.A8 = p0.c8 := by
    unfold DC.A5 DC.A6 DC.A7 DC.A8; omega
  have h5_2 := hi_five_iff_lo_five_of_m9_zero hr2 hm2 (by rw [show p2.nextT = p0 from hcyc]; exact hm0)
  have hhi2_lt : p2.hi < 10 := by have := hi9 (p := p2); omega
  have hlo2_lt : p2.lo < 10 := by have := hi_ge_lo hr2; omega
  have hd2 := deltaZero_of_lo5 ⟨p2.hi, hhi2_lt⟩ ⟨p2.lo, hlo2_lt⟩ (lo1 (p := p2)) (hi_ge_lo hr2) h5_2
    (by change (dZ p2.hi p2.lo).2.2.2.2.2.1 = 0; omega)
    (by change (dZ p2.hi p2.lo).2.2.2.2.2.2.2.1 = 0; omega)
  dsimp only at hd2
  have hp0_c8_le : p0.c8 ≤ 1 := by omega
  have hp0_c6_le : p0.c6 ≤ 1 := by omega
  have hp2_c3456 : p2.c3 = 0 ∧ p2.c4 = 0 ∧ p2.c5 = 0 ∧ p2.c6 = 0 := by
    have hA5_2 : p2.A5 = 0 := by
      by_contra hne
      have hneg : (dZ p2.hi p2.lo).2.2.2.2.2.2.2.2 < 0 := by omega
      have h44 := hd2.2.2.1 hneg
      have hdz : dZ 4 4 = (0, 0, 0, 0, 0, 0, 1, 0, -1) := rfl
      rw [h44.1, h44.2, hdz] at h2; dsimp only at h2; omega
    have hA6_2 : p2.A6 = 0 := by
      by_contra hne
      have hneg : (dZ p2.hi p2.lo).2.2.2.2.2.2.1 < 0 := by omega
      rcases hd2.2.2.2.1 hneg with ⟨h3, l3⟩ | ⟨h6, l6⟩
      · have hdz : dZ 3 3 = (0, 0, 0, 0, 1, 0, -1, 0, 0) := rfl
        rw [h3, l3, hdz] at h2; dsimp only at h2
        have : p2.c9 = 0 ∧ p2.c8 = 0 ∧ p2.c7 = 0 ∧ p2.c6 = 0 ∧ p2.c1 = 0 ∧ p2.c2 = 0 := by
          have hz := c0_hi (p := p2); have hl := c0_lo (p := p2)
          exact ⟨hz.1 (by omega), hz.2.1 (by omega), hz.2.2.1 (by omega), hz.2.2.2.1 (by omega),
                 hl.1 (by omega), hl.2.1 (by omega)⟩
        have hA8_0 : p2.A8 = 0 := by unfold DC.A8; omega
        have : p0.c9 = 0 ∧ p0.c8 = 0 ∧ p0.c7 = 0 ∧ p0.c6 = 0 := by omega
        have : p0.hi = 5 := hi_eq_five_of_zero this.1 this.2.1 this.2.2.1 this.2.2.2 hc5_pos
        omega
      · have hdz : dZ 6 6 = (0, 0, 0, 0, 0, 0, -1, 0, 1) := rfl
        rw [h6, l6, hdz] at h2; dsimp only at h2; omega
    unfold DC.A5 at hA5_2; unfold DC.A6 at hA6_2; omega
  have hp0_c9_le : p0.c9 ≤ p2.c9 := by
    by_cases h9 : p2.hi = 9
    · have := hd2.2.2.2.2.1 h9; omega
    · rcases hd2.2.2.2.2.2 (by omega) with hle | ⟨h1', l1'⟩
      · omega
      · have hdz : dZ 1 1 = (1, 0, -1, 0, 0, 0, 0, 0, 0) := rfl
        rw [h1', l1', hdz] at h2; dsimp only at h2
        have hA7_0 : p2.A7 = 0 := by
          have hz := c0_hi (p := p2); unfold DC.A7
          have := hz.2.2.1 (by omega); have := hz.2.2.2.2.2.2.2 (by omega); omega
        omega
  have hhi0_le : p0.hi ≤ 9 := hi9 (p := p0)
  have hhi0_cases : p0.hi = 6 ∨ p0.hi = 7 ∨ p0.hi = 8 ∨ p0.hi = 9 := by omega
  rcases hhi0_cases with h6 | h7 | h8 | h9
  · have hz := c0_hi (p := p0)
    have hc6_1 : p0.c6 = 1 := by have := (c_hi hr0).2.2.2.1 h6; omega
    have hdz : dZ 6 5 = (0, 0, 0, 0, 0, 0, -1, 1, 0) := rfl
    rw [h6, hlo0, hdz] at h1; dsimp only at h1
    by_cases hc5_1 : p0.c5 = 1
    · have hp0_eq : p0 = ⟨0, 0, 0, 1, 1, 0, 0, 0, 0, 0⟩ := by
        have := hz.1 (by omega); have := hz.2.1 (by omega); have := hz.2.2.1 (by omega)
        cases p0; dsimp only at *; congr 1 <;> omega
      have hs1 : (⟨0, 0, 0, 1, 1, 0, 0, 0, 0, 0⟩ : DC).nextT = ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 2⟩ := by
        rw [DC.nT_nC (by decide)]
        have : (⟨0, 0, 0, 1, 1, 0, 0, 0, 0, 0⟩ : DC).dC = mkC 0 0 0 0 3 0 1 0 0 0 := by
          funext d; fin_cases d <;> decide
        rw [this]; decide
      have hs2 : (⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 2⟩ : DC).nextT = ⟨0, 1, 0, 0, 0, 0, 0, 0, 1, 0⟩ := by
        rw [DC.nT_nC (by decide)]
        have : (⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 2⟩ : DC).dC = mkC 0 1 0 0 0 0 0 0 1 2 := by
          funext d; fin_cases d <;> decide
        rw [this]; decide
      have hs3 : (⟨0, 1, 0, 0, 0, 0, 0, 0, 1, 0⟩ : DC).nextT = ⟨0, 1, 0, 1, 0, 0, 0, 0, 0, 0⟩ := by
        rw [DC.nT_nC (by decide)]
        have : (⟨0, 1, 0, 0, 0, 0, 0, 0, 1, 0⟩ : DC).dC = mkC 1 0 1 0 0 0 0 0 2 0 := by
          funext d; fin_cases d <;> decide
        rw [this]; decide
      change p0.nextT.nextT.nextT = p0 at hcyc
      rw [hp0_eq, hs1, hs2, hs3] at hcyc; exact absurd hcyc (by decide)
    · have hp1_lo : p1.lo = 1 := lo_eq_one_of_pos (by omega)
      have hp1_c9 : p1.c9 = 0 := by have := hz.1 (by omega); omega
      have hd0_1 := digitCount_zero_pos_of_lo_one hr1 hp1_c9 hp1_lo
      have hd9_1 := digitCount_nine_pos_of_m9_pos hr1 (by omega)
      have hc9_2 : 1 ≤ p2.c9 := by change 1 ≤ p1.nextT.c9; rw [nextT_c9_eq hr1]; omega
      have hhi3 := nextT_hi_ge_seven_of_c9_pos hc9_2
      rw [show p2.nextT = p0 from hcyc] at hhi3; omega
  · have hz := c0_hi (p := p0)
    have hc9_0 : p0.c9 = 0 := hz.1 (by omega)
    have hc8_0 : p0.c8 = 0 := hz.2.1 (by omega)
    have hc7_pos : 1 ≤ p0.c7 := (c_hi hr0).2.2.1 h7
    have hdz : dZ 7 5 = (0, 0, 0, 0, -1, 1, 0, 0, 0) := rfl
    rw [h7, hlo0, hdz] at h1; dsimp only at h1
    have hp1_eq : p1 = ⟨0, 0, 0, 0, p0.c7 - 1, 1, p0.c6, 0, p0.c5 - 1, 2⟩ :=
      DC.ext' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hps1 := psDC hr1
    dsimp only at hps1
    rcases hps1 with ⟨_, _, hL2_1, hL3_1, hL4_1, hL5_1, hL10_1, _, _, hR8_1, _, _, _⟩
    have hA1 : p1.c9 = 0 ∧ p1.A8 = p0.c5 - 1 ∧ p1.A7 = 0 ∧ p1.A6 = p0.c6 ∧ p1.A5 = p0.c7 ∧ p1.r = p0.c5 + p0.c6 + p0.c7 - 1 := by
      rw [hp1_eq]; unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; dsimp only; omega
    by_cases hc7_2 : 2 ≤ p0.c7
    · have hhi1 : p1.hi = 5 := by rw [hp1_eq]; exact hi_eq_five_of_zero rfl rfl rfl rfl (by dsimp only; omega)
      have hlo1_lt5 : p1.lo ≤ 4 := by
        have := hi_ge_lo hr1; rw [hp1_eq]; unfold DC.lo; dsimp only
        by_cases h1' : 0 < p0.c5 - 1
        · rw [if_pos h1']; omega
        · rw [if_neg h1', if_neg (by decide)]
          by_cases h3' : 0 < p0.c6
          · rw [if_pos h3']; omega
          · rw [if_neg h3', if_pos (by decide)]
      have hd5_1 : p0.c7 + 1 ≤ p1.dC 5 := by
        have h := digitCount_add_eq hr1 5
        rw [show (5 : Fin 10).val = 5 from rfl, hhi1] at h; dsimp only [baseDigitCount] at h
        clear * - h hA1 hlo1_lt5; split_ifs at h <;> omega
      have hL5_val : pL p1.dC 5 = p1.r - 1 := by
        clear * - hL5_1 hhi1 hlo1_lt5 hA1; split_ifs at hL5_1 <;> omega
      have hL6_val : pL p1.dC 6 = pL p1.dC 5 + p1.dC 5 := rfl
      have hm2_pos : 1 ≤ p2.m9 := by
        change 1 ≤ p1.nextT.m9; rw [p1.nT_nC hr1]
        exact m9_pos_of_lt_half (d := 5) (by decide)
          (by clear * - hL10_1 h1; omega)
          (by clear * - hL10_1 hL5_val h1 hA1; omega)
          (by show pL p1.dC 10 / 2 < pL p1.dC 6; clear * - hL10_1 hL5_val hL6_val hd5_1 hc7_2 h1; omega)
      omega
    · have hc7_1 : p0.c7 = 1 := by omega
      have hhi1 : p1.hi = 4 := by
        rw [hp1_eq, hc7_1]; unfold DC.hi; dsimp only
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
            if_neg (by decide), if_pos (by decide)]
      have hlo1_le4 : p1.lo ≤ 4 := by have := hi_ge_lo hr1; omega
      have hL3_le : pL p1.dC 3 ≤ p0.c5 - 1 + (if p1.lo = 3 then 1 else 0) := by
        clear * - hL3_1 hA1 hhi1 hlo1_le4; split_ifs at hL3_1 ⊢ <;> omega
      have hL5_val : pL p1.dC 5 = p0.c5 + p0.c6 := by
        clear * - hL5_1 hA1 hhi1 hlo1_le4 hc7_1; split_ifs at hL5_1 <;> omega
      have hR8_val : sR p1.dC 8 = p0.c5 + 1 := by
        clear * - hR8_1 hA1 hhi1 hlo1_le4 h1 hc5_pos; split_ifs at hR8_1 <;> omega
      have hlo1_3 : p1.lo = 3 → p0.c6 = 1 := by
        intro h3'; have := (c_lo hr1).2.2.2.2.2.2.1 h3'; rw [hp1_eq] at this; dsimp only at this; omega
      have hlt : pL p1.dC 3 < min (pL p1.dC 5) (sR p1.dC 8) := by
        by_cases h3' : p1.lo = 3
        · have := hlo1_3 h3'; rw [if_pos h3'] at hL3_le; clear * - hL3_le hL5_val hR8_val this hc5_pos; omega
        · rw [if_neg h3'] at hL3_le; clear * - hL3_le hL5_val hR8_val hc5_pos; omega
      have hov := ov_pair_sum_pos hlt (by clear * - hL5_val hR8_val hL10_1 h1 hA1 hc7_1; omega)
      have : 1 ≤ p2.c4 + p2.c5 + p2.c6 := by
        change 1 ≤ p1.nextT.c4 + p1.nextT.c5 + p1.nextT.c6
        rw [p1.nT_nC hr1]; unfold nCnt; dsimp only; clear * - hov; omega
      omega
  · have hz := c0_hi (p := p0)
    have hc9_0 : p0.c9 = 0 := hz.1 (by omega)
    have hc8_1 : p0.c8 = 1 := by have := (c_hi hr0).2.1 h8; omega
    have hdz : dZ 8 5 = (0, 0, -1, 1, 0, 0, 0, 0, 0) := rfl
    rw [h8, hlo0, hdz] at h1; dsimp only at h1
    have hp1_eq : p1 = ⟨0, 0, 0, 1, p0.c7, 0, p0.c6, 0, p0.c5 - 1, 2⟩ :=
      DC.ext' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hhi1 : p1.hi = 6 := by
      rw [hp1_eq]; unfold DC.hi; dsimp only
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    have hps1 := psDC hr1
    dsimp only at hps1
    rcases hps1 with ⟨_, _, _, hL3_1, _, hL5_1, hL10_1, _, _, hR8_1, _, _, _⟩
    have hA1 : p1.c9 = 0 ∧ p1.A8 = p0.c5 - 1 ∧ p1.A7 = 0 ∧ p1.A6 = p0.c6 + 1 ∧ p1.A5 = p0.c7 ∧
        p1.r = p0.c5 + p0.c6 + p0.c7 := by
      rw [hp1_eq]; unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; dsimp only; omega
    have hlo1_le6 : p1.lo ≤ 6 := by have := hi_ge_lo hr1; omega
    have hlo1_3 : p1.lo = 3 → p0.c6 = 1 := by
      intro h3'; have := (c_lo hr1).2.2.2.2.2.2.1 h3'; rw [hp1_eq] at this; dsimp only at this; omega
    have hL3_le : pL p1.dC 3 ≤ p0.c5 - 1 + (if p1.lo = 3 then 1 else 0) := by
      clear * - hL3_1 hA1 hhi1 hlo1_le6; split_ifs at hL3_1 ⊢ <;> omega
    have hL5_ge : p0.c5 + p0.c6 + p0.c7 ≤ pL p1.dC 5 := by
      clear * - hL5_1 hA1 hhi1 hlo1_le6; split_ifs at hL5_1 <;> omega
    have hR8_val : sR p1.dC 8 = p0.c5 + 1 := by
      clear * - hR8_1 hA1 hhi1 hlo1_le6 h1 hc5_pos; split_ifs at hR8_1 <;> omega
    have hlt : pL p1.dC 3 < min (pL p1.dC 5) (sR p1.dC 8) := by
      by_cases h3' : p1.lo = 3
      · have := hlo1_3 h3'; rw [if_pos h3'] at hL3_le; clear * - hL3_le hL5_ge hR8_val this hc5_pos; omega
      · rw [if_neg h3'] at hL3_le; clear * - hL3_le hL5_ge hR8_val hc5_pos; omega
    have hov := ov_pair_sum_pos hlt (by clear * - hL5_ge hR8_val hL10_1 h1 hA1; omega)
    have : 1 ≤ p2.c4 + p2.c5 + p2.c6 := by
      change 1 ≤ p1.nextT.c4 + p1.nextT.c5 + p1.nextT.c6
      rw [p1.nT_nC hr1]; unfold nCnt; dsimp only; clear * - hov; omega
    omega
  · exact no_cycle3_of_m9_zero_to_two_zero_lo5_hi9 hr0 hr1 hm0 hm2 hlo0 h9 hc5_pos hp0_c8_le hp0_c9_le hp2_c3456 hA0

private theorem no_cycle3_of_m9_zero_to_two_zero_hi5_lo1 {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hr1 : 1 ≤ p0.nextT.r) (hr2 : 1 ≤ p0.nextT.nextT.r)
    (hcyc : p0.nextT.nextT.nextT = p0)
    (hm0 : p0.m9 = 0) (hm2 : p0.nextT.nextT.m9 = 0)
    (hhi0 : p0.hi = 5) (hlo1 : p0.lo = 1)
    (hc69_0 : p0.c9 = 0 ∧ p0.c8 = 0 ∧ p0.c7 = 0 ∧ p0.c6 = 0)
    (hp0_c2_le : p0.c2 ≤ 1)
    (hp2_c981 : p0.nextT.nextT.c9 = 0 ∧ p0.nextT.nextT.c8 = 0 ∧ p0.nextT.nextT.c1 = 0)
    (hp1_c1 : p0.nextT.c1 = 0) : False := by
  set p1 := p0.nextT
  set p2 := p1.nextT
  have h1 := nextT_of_m9_zero_to_two hr0 hm0 (Or.inl ⟨hhi0, by omega⟩)
  dsimp only at h1
  rw [show p0.nextT = p1 from rfl] at h1
  have h2 := nextT_of_m9_zero hr2 hm2 (by rw [show p2.nextT = p0 from hcyc]; exact hm0)
  dsimp only at h2; rw [show p2.nextT = p0 from hcyc] at h2
  have hc5_pos : 1 ≤ p0.c5 := (c_hi hr0).2.2.2.2.1 hhi0
  have hA0 : p0.A5 = p0.c5 + p0.c4 ∧ p0.A6 = p0.c3 ∧ p0.A7 = p0.c2 ∧ p0.A8 = p0.c1 := by
    unfold DC.A5 DC.A6 DC.A7 DC.A8; omega
  have hc1_pos : 1 ≤ p0.c1 := (c_lo hr0).2.2.2.2.2.2.2.2 hlo1
  have hdz : dZ 5 1 = (0, 1, -1, 0, 0, 0, 0, 0, 0) := rfl
  rw [hhi0, hlo1, hdz] at h1; dsimp only at h1
  have hc5_1 : p0.c5 = 1 := by omega
  have hc4_0 : p0.c4 = 0 := by omega
  have hp1_eq : p1 = ⟨0, 1, p0.c1 - 1, 0, p0.c2, 0, p0.c3, 0, 0, 2⟩ :=
    DC.ext' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hhi1 : p1.hi = 8 := by
    rw [hp1_eq]; unfold DC.hi; dsimp only; rw [if_neg (by decide), if_pos (by decide)]
  by_cases hc3_pos : 1 ≤ p0.c3
  · have hlo1_3 : p1.lo = 3 := by
      rw [hp1_eq]; unfold DC.lo; dsimp only
      rw [if_neg (by decide), if_neg (by decide), if_pos (by omega)]
    have hdc1 : p1.dC = mkC 0 0 (p0.c1 + 1) (p0.c3 - 1) p0.c2 p0.c2 p0.c3 (p0.c1 - 1) 1 2 := by
      funext d; unfold DC.dC; rw [hhi1, hlo1_3, hp1_eq]
      fin_cases d <;> dsimp only [DC.A8, DC.A7, DC.A6, DC.A5, mkC] <;> norm_num <;> try omega
    by_cases hc2_0 : p0.c2 = 0
    · by_cases hc3_2 : 2 ≤ p0.c3
      · have hm2_pos : 1 ≤ p2.m9 := by
          change 1 ≤ p1.nextT.m9; rw [p1.nT_nC hr1, hdc1, hc2_0]
          exact m9_pos_of_lt_half (d := 6) (by decide)
            (by simp only [pL, mC0, mC1, mC2, mC3, mC4,
              mC5, mC6, mC7, mC8, mC9]; omega)
            (by simp only [pL, mC0, mC1, mC2, mC3, mC4,
              mC5, mC6, mC7, mC8, mC9]; omega)
            (by simp only [pL, mC0, mC1, mC2, mC3, mC4,
              mC5, mC6, mC7, mC8, mC9]; omega)
        omega
      · have hc3_1 : p0.c3 = 1 := by omega
        by_cases hc1_1 : p0.c1 = 1
        · have hp0_eq : p0 = ⟨0, 0, 0, 0, 1, 0, 1, 0, 1, 0⟩ := by
            cases p0; dsimp only at *; congr 1 <;> omega
          have hs1 : (⟨0, 0, 0, 0, 1, 0, 1, 0, 1, 0⟩ : DC).nextT = ⟨0, 1, 0, 0, 0, 0, 1, 0, 0, 2⟩ := by
            rw [DC.nT_nC (by decide)]
            have : (⟨0, 0, 0, 0, 1, 0, 1, 0, 1, 0⟩ : DC).dC = mkC 1 0 0 1 0 2 1 0 1 0 := by
              funext d; fin_cases d <;> decide
            rw [this]; decide
          have hs2 : (⟨0, 1, 0, 0, 0, 0, 1, 0, 0, 2⟩ : DC).nextT = ⟨0, 0, 2, 0, 0, 0, 0, 1, 0, 0⟩ := by
            rw [DC.nT_nC (by decide)]
            have : (⟨0, 1, 0, 0, 0, 0, 1, 0, 0, 2⟩ : DC).dC = mkC 0 0 2 0 0 0 1 0 1 2 := by
              funext d; fin_cases d <;> decide
            rw [this]; decide
          have hs3 : (⟨0, 0, 2, 0, 0, 0, 0, 1, 0, 0⟩ : DC).nextT = ⟨0, 0, 0, 1, 1, 1, 0, 0, 0, 0⟩ := by
            rw [DC.nT_nC (by decide)]
            have : (⟨0, 0, 2, 0, 0, 0, 0, 1, 0, 0⟩ : DC).dC = mkC 0 1 1 1 0 0 0 3 0 0 := by
              funext d; fin_cases d <;> decide
            rw [this]; decide
          change p0.nextT.nextT.nextT = p0 at hcyc
          rw [hp0_eq, hs1, hs2, hs3] at hcyc; exact absurd hcyc (by decide)
        · have hp2_c1 : 1 ≤ p2.c1 := by
            change 1 ≤ p1.nextT.c1; rw [p1.nT_nC hr1, hdc1, hc2_0, hc3_1]
            simp only [Nat.sub_self]
            have h67 : 1 ≤ pOv (mkC 0 0 (p0.c1 + 1) 0 0 0 1 (p0.c1 - 1) 1 2) 6 7 := by
              unfold pOv ov sR
              simp only [pL, mC0, mC1, mC2, mC3, mC4,
                mC5, mC6, mC7, mC8, mC9]; omega
            unfold nCnt; dsimp only; omega
          omega
    · have hc2_1 : p0.c2 = 1 := by omega
      have hp2_c1 : 1 ≤ p2.c1 := by
        change 1 ≤ p1.nextT.c1; rw [p1.nT_nC hr1, hdc1, hc2_1]
        have h56 : 1 ≤ pOv (mkC 0 0 (p0.c1 + 1) (p0.c3 - 1) 1 1 p0.c3 (p0.c1 - 1) 1 2) 5 6 := by
          unfold pOv ov sR
          simp only [pL, mC0, mC1, mC2, mC3, mC4,
            mC5, mC6, mC7, mC8, mC9]; omega
        unfold nCnt; dsimp only; omega
      omega
  · have hc3_0 : p0.c3 = 0 := by omega
    by_cases hc2_0 : p0.c2 = 0
    · by_cases hc1_le2 : p0.c1 ≤ 2
      · have hc1_12 : p0.c1 = 1 ∨ p0.c1 = 2 := by omega
        rcases hc1_12 with hc1_1 | hc1_2
        · have hp0_eq : p0 = ⟨0, 0, 0, 0, 1, 0, 0, 0, 1, 0⟩ := by
            cases p0; dsimp only at *; congr 1 <;> omega
          have hs1 : (⟨0, 0, 0, 0, 1, 0, 0, 0, 1, 0⟩ : DC).nextT = ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 2⟩ := by
            rw [DC.nT_nC (by decide)]
            have : (⟨0, 0, 0, 0, 1, 0, 0, 0, 1, 0⟩ : DC).dC = mkC 1 0 0 0 0 2 0 0 1 0 := by
              funext d; fin_cases d <;> decide
            rw [this]; decide
          have hs2 : (⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 2⟩ : DC).nextT = ⟨0, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩ := by
            rw [DC.nT_nC (by decide)]
            have : (⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 2⟩ : DC).dC = mkC 0 0 1 0 0 0 0 1 0 2 := by
              funext d; fin_cases d <;> decide
            rw [this]; decide
          have hs3 : (⟨0, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩ : DC).nextT = ⟨0, 0, 0, 1, 0, 1, 0, 0, 0, 0⟩ := by
            rw [DC.nT_nC (by decide)]
            have : (⟨0, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩ : DC).dC = mkC 0 1 0 1 0 0 0 2 0 0 := by
              funext d; fin_cases d <;> decide
            rw [this]; decide
          change p0.nextT.nextT.nextT = p0 at hcyc
          rw [hp0_eq, hs1, hs2, hs3] at hcyc; exact absurd hcyc (by decide)
        · have hp0_eq : p0 = ⟨0, 0, 0, 0, 1, 0, 0, 0, 2, 0⟩ := by
            cases p0; dsimp only at *; congr 1 <;> omega
          have hs1 : (⟨0, 0, 0, 0, 1, 0, 0, 0, 2, 0⟩ : DC).nextT = ⟨0, 1, 1, 0, 0, 0, 0, 0, 0, 2⟩ := by
            rw [DC.nT_nC (by decide)]
            have : (⟨0, 0, 0, 0, 1, 0, 0, 0, 2, 0⟩ : DC).dC = mkC 1 1 0 0 0 2 0 0 2 0 := by
              funext d; fin_cases d <;> decide
            rw [this]; decide
          have hs2 : (⟨0, 1, 1, 0, 0, 0, 0, 0, 0, 2⟩ : DC).nextT = ⟨0, 0, 2, 0, 0, 0, 0, 1, 0, 0⟩ := by
            rw [DC.nT_nC (by decide)]
            have : (⟨0, 1, 1, 0, 0, 0, 0, 0, 0, 2⟩ : DC).dC = mkC 0 0 2 0 0 0 1 0 1 2 := by
              funext d; fin_cases d <;> decide
            rw [this]; decide
          have hs3 : (⟨0, 0, 2, 0, 0, 0, 0, 1, 0, 0⟩ : DC).nextT = ⟨0, 0, 0, 1, 1, 1, 0, 0, 0, 0⟩ := by
            rw [DC.nT_nC (by decide)]
            have : (⟨0, 0, 2, 0, 0, 0, 0, 1, 0, 0⟩ : DC).dC = mkC 0 1 1 1 0 0 0 3 0 0 := by
              funext d; fin_cases d <;> decide
            rw [this]; decide
          change p0.nextT.nextT.nextT = p0 at hcyc
          rw [hp0_eq, hs1, hs2, hs3] at hcyc; exact absurd hcyc (by decide)
      · have hlo1_7 : p1.lo = 7 := by
          rw [hp1_eq, hc2_0, hc3_0]; unfold DC.lo; dsimp only
          rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
              if_neg (by decide), if_neg (by decide), if_pos (by omega)]
        have hdc1 : p1.dC = mkC 0 0 p0.c1 0 0 0 1 (p0.c1 - 2) 1 2 := by
          funext d; unfold DC.dC; rw [hhi1, hlo1_7, hp1_eq, hc2_0, hc3_0]
          fin_cases d <;> dsimp only [DC.A8, DC.A7, DC.A6, DC.A5, mkC] <;> norm_num <;> try omega
        have hp2_c1 : 1 ≤ p2.c1 := by
          change 1 ≤ p1.nextT.c1; rw [p1.nT_nC hr1, hdc1]
          have h67 : 1 ≤ pOv (mkC 0 0 p0.c1 0 0 0 1 (p0.c1 - 2) 1 2) 6 7 := by
            unfold pOv ov sR
            simp only [pL, mC0, mC1, mC2, mC3, mC4,
              mC5, mC6, mC7, mC8, mC9]; omega
          unfold nCnt; dsimp only; omega
        omega
    · have hc2_1 : p0.c2 = 1 := by omega
      by_cases hc1_le2 : p0.c1 ≤ 2
      · have hc1_12 : p0.c1 = 1 ∨ p0.c1 = 2 := by omega
        rcases hc1_12 with hc1_1 | hc1_2
        · have hp0_eq : p0 = ⟨0, 0, 0, 0, 1, 0, 0, 1, 1, 0⟩ := by
            cases p0; dsimp only at *; congr 1 <;> omega
          have hs1 : (⟨0, 0, 0, 0, 1, 0, 0, 1, 1, 0⟩ : DC).nextT = ⟨0, 1, 0, 0, 1, 0, 0, 0, 0, 2⟩ := by
            rw [DC.nT_nC (by decide)]
            have : (⟨0, 0, 0, 0, 1, 0, 0, 1, 1, 0⟩ : DC).dC = mkC 1 0 1 0 0 2 0 1 1 0 := by
              funext d; fin_cases d <;> decide
            rw [this]; decide
          have hs2 : (⟨0, 1, 0, 0, 1, 0, 0, 0, 0, 2⟩ : DC).nextT = ⟨0, 0, 1, 0, 1, 1, 0, 0, 0, 0⟩ := by
            rw [DC.nT_nC (by decide)]
            have : (⟨0, 1, 0, 0, 1, 0, 0, 0, 0, 2⟩ : DC).dC = mkC 0 0 1 0 2 0 0 0 1 2 := by
              funext d; fin_cases d <;> decide
            rw [this]; decide
          have hs3 : (⟨0, 0, 1, 0, 1, 1, 0, 0, 0, 0⟩ : DC).nextT = ⟨0, 0, 0, 0, 0, 1, 0, 1, 1, 0⟩ := by
            rw [DC.nT_nC (by decide)]
            have : (⟨0, 0, 1, 0, 1, 1, 0, 0, 0, 0⟩ : DC).dC = mkC 0 0 0 2 1 2 0 1 0 0 := by
              funext d; fin_cases d <;> decide
            rw [this]; decide
          change p0.nextT.nextT.nextT = p0 at hcyc
          rw [hp0_eq, hs1, hs2, hs3] at hcyc; exact absurd hcyc (by decide)
        · have hp0_eq : p0 = ⟨0, 0, 0, 0, 1, 0, 0, 1, 2, 0⟩ := by
            cases p0; dsimp only at *; congr 1 <;> omega
          have hs1 : (⟨0, 0, 0, 0, 1, 0, 0, 1, 2, 0⟩ : DC).nextT = ⟨0, 1, 1, 0, 1, 0, 0, 0, 0, 2⟩ := by
            rw [DC.nT_nC (by decide)]
            have : (⟨0, 0, 0, 0, 1, 0, 0, 1, 2, 0⟩ : DC).dC = mkC 1 1 1 0 0 2 0 1 2 0 := by
              funext d; fin_cases d <;> decide
            rw [this]; decide
          have hs2 : (⟨0, 1, 1, 0, 1, 0, 0, 0, 0, 2⟩ : DC).nextT = ⟨0, 0, 2, 0, 0, 1, 1, 0, 0, 0⟩ := by
            rw [DC.nT_nC (by decide)]
            have : (⟨0, 1, 1, 0, 1, 0, 0, 0, 0, 2⟩ : DC).dC = mkC 0 0 2 0 2 0 0 1 1 2 := by
              funext d; fin_cases d <;> decide
            rw [this]; decide
          have hs3 : (⟨0, 0, 2, 0, 0, 1, 1, 0, 0, 0⟩ : DC).nextT = ⟨0, 0, 0, 0, 2, 0, 1, 0, 1, 0⟩ := by
            rw [DC.nT_nC (by decide)]
            have : (⟨0, 0, 2, 0, 0, 1, 1, 0, 0, 0⟩ : DC).dC = mkC 0 0 2 1 1 1 1 2 0 0 := by
              funext d; fin_cases d <;> decide
            rw [this]; decide
          change p0.nextT.nextT.nextT = p0 at hcyc
          rw [hp0_eq, hs1, hs2, hs3] at hcyc; exact absurd hcyc (by decide)
      · have hlo1_5 : p1.lo = 5 := by
          rw [hp1_eq, hc2_1, hc3_0]; unfold DC.lo; dsimp only
          rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
        have hdc1 : p1.dC = mkC 0 0 p0.c1 0 2 0 0 (p0.c1 - 1) 1 2 := by
          funext d; unfold DC.dC; rw [hhi1, hlo1_5, hp1_eq, hc2_1, hc3_0]
          fin_cases d <;> dsimp only [DC.A8, DC.A7, DC.A6, DC.A5, mkC] <;> norm_num <;> try omega
        have hp2_c : p2.c9 = 0 ∧ p2.c8 = 0 ∧ p2.c7 = 2 ∧ p2.c3 = 2 ∧ p2.c2 = 0 ∧ p2.c1 = 0 := by
          set c := mkC 0 0 p0.c1 0 2 0 0 (p0.c1 - 1) 1 2
          have hp2_n : p2 = nCnt c := by
            change p1.nextT = _; rw [p1.nT_nC hr1, hdc1]
          have hv : ∀ a b, pOv c a b = ov (pL c a) (min (pL c (a + 1)) (pL c 10 / 2))
              (sR c (b + 1)) (min (sR c b) (pL c 10 / 2)) := fun _ _ => rfl
          have hp_eval : ∀ a b, pOv c a b =
              ov (pL c a) (min (pL c (a + 1)) (pL c 10 / 2))
                (sR c (b + 1)) (min (sR c b) (pL c 10 / 2)) := hv
          have hc_calc :
              pOv c 0 9 = 0 ∧ pOv c 0 8 = 0 ∧ pOv c 1 9 = 0 ∧
              pOv c 0 7 = 0 ∧ pOv c 1 8 = 0 ∧ pOv c 2 9 = 2 ∧
              pOv c 4 7 = 2 ∧ pOv c 3 6 = 0 ∧ pOv c 2 5 = 0 ∧
              pOv c 1 4 = 0 ∧ pOv c 0 3 = 0 ∧ pOv c 5 8 = 0 ∧ pOv c 6 9 = 0 ∧
              pOv c 0 2 = 0 ∧ pOv c 1 3 = 0 ∧ pOv c 2 4 = 0 ∧ pOv c 3 5 = 0 ∧
              pOv c 4 6 = 0 ∧ pOv c 5 7 = 0 ∧ pOv c 6 8 = 0 ∧ pOv c 7 9 = 0 ∧
              pOv c 0 1 = 0 ∧ pOv c 1 2 = 0 ∧ pOv c 2 3 = 0 ∧ pOv c 3 4 = 0 ∧
              pOv c 4 5 = 0 ∧ pOv c 5 6 = 0 ∧ pOv c 6 7 = 0 ∧ pOv c 7 8 = 0 ∧ pOv c 8 9 = 0 := by
            refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
              (clear * - hc1_le2; unfold pOv ov sR; simp only [c, pL, mC0, mC1, mC2, mC3,
                mC4, mC5, mC6, mC7, mC8, mC9]; omega)
          rw [hp2_n]; unfold nCnt; dsimp only; clear * - hc_calc; omega
        have hhi2_7 : p2.hi = 7 := by
          unfold DC.hi; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have hlo2_3 : p2.lo = 3 := by
          unfold DC.lo; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have hdz73 : dZ 7 3 = (0, 0, 0, 0, 0, 0, 0, 0, 0) := rfl
        rw [hhi2_7, hlo2_3, hdz73] at h2; dsimp only at h2
        have hA7_2 : p2.A7 = 2 := by unfold DC.A7; omega
        omega

private theorem no_cycle3_of_m9_zero_to_two_zero_hi5 {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hcyc : p0.nextT.nextT.nextT = p0)
    (hm0 : p0.m9 = 0) (hhi0 : p0.hi = 5) (hlo0 : p0.lo < 5)
    (hm2 : p0.nextT.nextT.m9 = 0) : False := by
  have hr1 : 1 ≤ p0.nextT.r := by
    have h1 := nextT_of_m9_zero_to_two hr0 hm0 (Or.inl ⟨hhi0, hlo0⟩)
    have hlen1 := nT_len hr0
    unfold DC.len at hlen1
    by_contra h0
    have hr0_1 : p0.r = 1 := by omega
    have hhi := c_hi hr0; have hlo := c_lo hr0
    unfold DC.r at hr0_1
    have h2' := lo1 (p := p0)
    interval_cases p0.lo <;> simp_all <;> omega
  have hr2 : 1 ≤ p0.nextT.nextT.r := by
    have hlen2 : p0.nextT.nextT.len = p0.len := (nT_len hr1).trans (nT_len hr0)
    unfold DC.len at hlen2; omega
  set p1 := p0.nextT
  set p2 := p1.nextT
  have h1 := nextT_of_m9_zero_to_two hr0 hm0 (Or.inl ⟨hhi0, hlo0⟩)
  dsimp only at h1
  rw [show p0.nextT = p1 from rfl] at h1
  have h2 := nextT_of_m9_zero hr2 hm2 (by rw [show p2.nextT = p0 from hcyc]; exact hm0)
  dsimp only at h2
  rw [show p2.nextT = p0 from hcyc] at h2
  have hc69_0 : p0.c9 = 0 ∧ p0.c8 = 0 ∧ p0.c7 = 0 ∧ p0.c6 = 0 := by
    have hz := c0_hi (p := p0)
    exact ⟨hz.1 (by omega), hz.2.1 (by omega), hz.2.2.1 (by omega), hz.2.2.2.1 (by omega)⟩
  have hc5_pos : 1 ≤ p0.c5 := (c_hi hr0).2.2.2.2.1 hhi0
  have hA0 : p0.A5 = p0.c5 + p0.c4 ∧ p0.A6 = p0.c3 ∧ p0.A7 = p0.c2 ∧ p0.A8 = p0.c1 := by
    unfold DC.A5 DC.A6 DC.A7 DC.A8; omega
  have h5_2 := hi_five_iff_lo_five_of_m9_zero hr2 hm2 (by rw [show p2.nextT = p0 from hcyc]; exact hm0)
  have hhi2_lt : p2.hi < 10 := by have := hi9 (p := p2); omega
  have hlo2_lt : p2.lo < 10 := by have := hi_ge_lo hr2; omega
  have hd2 := deltaZero_of_hi5 ⟨p2.hi, hhi2_lt⟩ ⟨p2.lo, hlo2_lt⟩ (lo1 (p := p2)) (hi_ge_lo hr2) h5_2
    (by change (dZ p2.hi p2.lo).2.1 = 0; omega)
    (by change (dZ p2.hi p2.lo).2.2.2.1 = 0; omega)
  dsimp only at hd2
  have hp0_c4_le : p0.c4 ≤ 1 := by omega
  have hp0_c2_le : p0.c2 ≤ 1 := by omega
  have hp2_c981 : p2.c9 = 0 ∧ p2.c8 = 0 ∧ p2.c1 = 0 := by
    have hc9_2 : p2.c9 = 0 := by
      by_contra hne
      have hneg : (dZ p2.hi p2.lo).1 < 0 := by omega
      have h99 := hd2.2.2.1 hneg
      have hdz : dZ 9 9 = (-1, 0, 1, 0, 0, 0, 0, 0, 0) := rfl
      rw [h99.1, h99.2, hdz] at h2; dsimp only at h2; omega
    have hA8_2 : p2.A8 = 0 := by
      by_contra hne
      have hneg : (dZ p2.hi p2.lo).2.2.1 < 0 := by omega
      rcases hd2.2.2.2 hneg with ⟨h1', l1'⟩ | ⟨h8', l8'⟩
      · have hdz : dZ 1 1 = (1, 0, -1, 0, 0, 0, 0, 0, 0) := rfl
        rw [h1', l1', hdz] at h2; dsimp only at h2; omega
      · have hdz : dZ 8 8 = (0, 0, -1, 0, 1, 0, 0, 0, 0) := rfl
        rw [h8', l8', hdz] at h2; dsimp only at h2
        have hlo2_c : p2.c1 = 0 ∧ p2.c2 = 0 ∧ p2.c3 = 0 ∧ p2.c4 = 0 ∧ p2.c5 = 0 ∧ p2.c6 = 0 ∧ p2.c7 = 0 := by
          have hl := c0_lo (p := p2)
          exact ⟨hl.1 (by omega), hl.2.1 (by omega), hl.2.2.1 (by omega), hl.2.2.2.1 (by omega),
                 hl.2.2.2.2.1 (by omega), hl.2.2.2.2.2.1 (by omega), hl.2.2.2.2.2.2.1 (by omega)⟩
        have hA56 : p2.A5 = 0 ∧ p2.A6 = 0 := by unfold DC.A5 DC.A6; omega
        have : p0.c1 = 0 ∧ p0.c2 = 0 ∧ p0.c3 = 0 ∧ p0.c4 = 0 := by omega
        have : p0.lo = 5 := by
          unfold DC.lo
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        omega
    unfold DC.A8 at hA8_2; omega
  have hp1_c9 : p1.c9 = 0 := by
    have hlo1 := lo1 (p := p0)
    have hcases : p0.lo = 1 ∨ p0.lo = 2 ∨ p0.lo = 3 ∨ p0.lo = 4 := by omega
    rcases hcases with h | h | h | h <;> rw [hhi0, h] at h1 <;>
      (dsimp only [dZ, dAlpha, dBeta] at h1; omega)
  have hp1_c1 : p1.c1 = 0 := by
    by_contra hne
    have hlo1 : p1.lo = 1 := lo_eq_one_of_pos (by omega)
    have hd0_1 := digitCount_zero_pos_of_lo_one hr1 hp1_c9 hlo1
    have hd9_1 := digitCount_nine_pos_of_m9_pos hr1 (by omega)
    have hc9_2 : 1 ≤ p2.c9 := by change 1 ≤ p1.nextT.c9; rw [nextT_c9_eq hr1]; omega
    omega
  have hlo0_ge : 1 ≤ p0.lo := lo1 (p := p0)
  have hlo0_cases : p0.lo = 1 ∨ p0.lo = 2 ∨ p0.lo = 3 ∨ p0.lo = 4 := by omega
  rcases hlo0_cases with hlo1 | hlo2 | hlo3 | hlo4
  · exact no_cycle3_of_m9_zero_to_two_zero_hi5_lo1 hr0 hr1 hr2 hcyc hm0 hm2 hhi0 hlo1
      hc69_0 hp0_c2_le hp2_c981 hp1_c1
  · have hc1_0 : p0.c1 = 0 := (c0_lo (p := p0)).1 (by omega)
    have hc2_1 : p0.c2 = 1 := by have := (c_lo hr0).2.2.2.2.2.2.2.1 hlo2; omega
    have hdz : dZ 5 2 = (0, 0, 0, 1, -1, 0, 0, 0, 0) := rfl
    rw [hhi0, hlo2, hdz] at h1; dsimp only at h1
    have hc5_1 : p0.c5 = 1 := by omega
    have hc4_0 : p0.c4 = 0 := by omega
    have hp1_eq : p1 = ⟨0, 0, 0, 1, 0, 0, p0.c3, 0, 0, 2⟩ :=
      DC.ext' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases hc3_0 : p0.c3 = 0
    · have hp0_eq : p0 = ⟨0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩ := by
        cases p0; dsimp only at *; congr 1 <;> omega
      have hs1 : (⟨0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩ : DC).nextT = ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 2⟩ := by
        rw [DC.nT_nC (by decide)]
        have : (⟨0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩ : DC).dC = mkC 0 1 0 0 0 2 0 1 0 0 := by
          funext d; fin_cases d <;> decide
        rw [this]; decide
      have hs2 : (⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 2⟩ : DC).nextT = ⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 0⟩ := by
        rw [DC.nT_nC (by decide)]
        have : (⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 2⟩ : DC).dC = mkC 0 0 0 0 1 1 0 0 0 2 := by
          funext d; fin_cases d <;> decide
        rw [this]; decide
      have hs3 : (⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 0⟩ : DC).nextT = ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 2⟩ := by
        rw [DC.nT_nC (by decide)]
        have : (⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 0⟩ : DC).dC = mkC 0 0 0 1 0 3 0 0 0 0 := by
          funext d; fin_cases d <;> decide
        rw [this]; decide
      change p0.nextT.nextT.nextT = p0 at hcyc
      rw [hp0_eq, hs1, hs2, hs3] at hcyc; exact absurd hcyc (by decide)
    · have hc3_pos : 1 ≤ p0.c3 := by omega
      have hhi1 : p1.hi = 6 := by
        rw [hp1_eq]; unfold DC.hi; dsimp only
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      have hlo1_3 : p1.lo = 3 := by
        rw [hp1_eq]; unfold DC.lo; dsimp only
        rw [if_neg (by decide), if_neg (by decide), if_pos (by omega)]
      have hdc1 : p1.dC = mkC 0 0 1 (p0.c3 - 1) 1 0 (p0.c3 + 1) 0 0 2 := by
        funext d; unfold DC.dC; rw [hhi1, hlo1_3, hp1_eq]
        fin_cases d <;> dsimp only [DC.A8, DC.A7, DC.A6, DC.A5, mkC] <;> norm_num <;> try omega
      have hm2_pos : 1 ≤ p2.m9 := by
        change 1 ≤ p1.nextT.m9; rw [p1.nT_nC hr1, hdc1]
        exact m9_pos_of_lt_half (d := 6) (by decide)
          (by simp only [pL, mC0, mC1, mC2, mC3, mC4,
            mC5, mC6, mC7, mC8, mC9]; omega)
          (by simp only [pL, mC0, mC1, mC2, mC3, mC4,
            mC5, mC6, mC7, mC8, mC9]; omega)
          (by simp only [pL, mC0, mC1, mC2, mC3, mC4,
            mC5, mC6, mC7, mC8, mC9]; omega)
      omega
  · have hc12_0 : p0.c1 = 0 ∧ p0.c2 = 0 := ⟨(c0_lo (p := p0)).1 (by omega), (c0_lo (p := p0)).2.1 (by omega)⟩
    have hc3_pos : 1 ≤ p0.c3 := (c_lo hr0).2.2.2.2.2.2.1 hlo3
    have hdz : dZ 5 3 = (0, 0, 0, 0, 0, 1, -1, 0, 0) := rfl
    rw [hhi0, hlo3, hdz] at h1; dsimp only at h1
    have hc5_1 : p0.c5 = 1 := by omega
    have hc4_0 : p0.c4 = 0 := by omega
    have hp1_eq : p1 = ⟨0, 0, 0, 0, 0, 1, p0.c3 - 1, 0, 0, 2⟩ :=
      DC.ext' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases hc3_1 : p0.c3 = 1
    · have hp0_eq : p0 = ⟨0, 0, 0, 0, 1, 0, 1, 0, 0, 0⟩ := by
        cases p0; dsimp only at *; congr 1 <;> omega
      have hs1 : (⟨0, 0, 0, 0, 1, 0, 1, 0, 0, 0⟩ : DC).nextT = ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 2⟩ := by
        rw [DC.nT_nC (by decide)]
        have : (⟨0, 0, 0, 0, 1, 0, 1, 0, 0, 0⟩ : DC).dC = mkC 0 0 1 0 0 2 1 0 0 0 := by
          funext d; fin_cases d <;> decide
        rw [this]; decide
      have hs2 : (⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 2⟩ : DC).nextT = ⟨0, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩ := by
        rw [DC.nT_nC (by decide)]
        have : (⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 2⟩ : DC).dC = mkC 0 0 0 1 0 0 1 0 0 2 := by
          funext d; fin_cases d <;> decide
        rw [this]; decide
      have hs3 : (⟨0, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩ : DC).nextT = ⟨0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩ := by
        rw [DC.nT_nC (by decide)]
        have : (⟨0, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩ : DC).dC = mkC 0 0 1 0 1 0 2 0 0 0 := by
          funext d; fin_cases d <;> decide
        rw [this]; decide
      change p0.nextT.nextT.nextT = p0 at hcyc
      rw [hp0_eq, hs1, hs2, hs3] at hcyc; exact absurd hcyc (by decide)
    · have hc3_ge2 : 2 ≤ p0.c3 := by omega
      have hhi1 : p1.hi = 4 := by
        rw [hp1_eq]; unfold DC.hi; dsimp only
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
            if_neg (by decide), if_pos (by decide)]
      have hlo1_3 : p1.lo = 3 := by
        rw [hp1_eq]; unfold DC.lo; dsimp only
        rw [if_neg (by decide), if_neg (by decide), if_pos (by omega)]
      have hdc1 : p1.dC = mkC 0 0 1 (p0.c3 - 2) 1 0 p0.c3 0 0 2 := by
        funext d; unfold DC.dC; rw [hhi1, hlo1_3, hp1_eq]
        fin_cases d <;> dsimp only [DC.A8, DC.A7, DC.A6, DC.A5, mkC] <;> norm_num <;> try omega
      have hm2_pos : 1 ≤ p2.m9 := by
        change 1 ≤ p1.nextT.m9; rw [p1.nT_nC hr1, hdc1]
        exact m9_pos_of_lt_half (d := 6) (by decide)
          (by simp only [pL, mC0, mC1, mC2, mC3, mC4,
            mC5, mC6, mC7, mC8, mC9]; omega)
          (by simp only [pL, mC0, mC1, mC2, mC3, mC4,
            mC5, mC6, mC7, mC8, mC9]; omega)
          (by simp only [pL, mC0, mC1, mC2, mC3, mC4,
            mC5, mC6, mC7, mC8, mC9]; omega)
      omega
  · have hc13_0 : p0.c1 = 0 ∧ p0.c2 = 0 ∧ p0.c3 = 0 :=
      ⟨(c0_lo (p := p0)).1 (by omega), (c0_lo (p := p0)).2.1 (by omega), (c0_lo (p := p0)).2.2.1 (by omega)⟩
    have hc4_1 : p0.c4 = 1 := by have := (c_lo hr0).2.2.2.2.2.1 hlo4; omega
    have hdz : dZ 5 4 = (0, 0, 0, 0, 0, 0, 0, 1, -1) := rfl
    rw [hhi0, hlo4, hdz] at h1; dsimp only at h1
    have hp0_eq : p0 = ⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 0⟩ := by
      cases p0; dsimp only at *; congr 1 <;> omega
    have hs1 : (⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 0⟩ : DC).nextT = ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 2⟩ := by
      rw [DC.nT_nC (by decide)]
      have : (⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 0⟩ : DC).dC = mkC 0 0 0 1 0 3 0 0 0 0 := by
        funext d; fin_cases d <;> decide
      rw [this]; decide
    have hs2 : (⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 2⟩ : DC).nextT = ⟨0, 1, 0, 0, 0, 0, 0, 0, 1, 0⟩ := by
      rw [DC.nT_nC (by decide)]
      have : (⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 2⟩ : DC).dC = mkC 0 1 0 0 0 0 0 0 1 2 := by
        funext d; fin_cases d <;> decide
      rw [this]; decide
    have hs3 : (⟨0, 1, 0, 0, 0, 0, 0, 0, 1, 0⟩ : DC).nextT = ⟨0, 1, 0, 1, 0, 0, 0, 0, 0, 0⟩ := by
      rw [DC.nT_nC (by decide)]
      have : (⟨0, 1, 0, 0, 0, 0, 0, 0, 1, 0⟩ : DC).dC = mkC 1 0 1 0 0 0 0 0 2 0 := by
        funext d; fin_cases d <;> decide
      rw [this]; decide
    change p0.nextT.nextT.nextT = p0 at hcyc
    rw [hp0_eq, hs1, hs2, hs3] at hcyc; exact absurd hcyc (by decide)

private theorem no_cycle3_of_m9_inc {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hcyc : p0.nextT.nextT.nextT = p0) (hne1 : p0.nextT ≠ p0)
    (hinc : p0.m9 < p0.nextT.m9) : False := by
  have hbd := nextT_m9_bound hr0
  have h5 : (p0.hi = 5 ∧ p0.lo < 5) ∨ (p0.lo = 5 ∧ 5 < p0.hi) := by
    by_contra hnot
    have h1 : ¬ (p0.hi = 5 ∧ p0.lo < 5) := fun h => hnot (Or.inl h)
    have h2 : ¬ (p0.lo = 5 ∧ 5 < p0.hi) := fun h => hnot (Or.inr h)
    have hle := hbd.2.2 ⟨by intro h; have := hi_ge_lo hr0; omega, by intro h; have := hi_ge_lo hr0; omega⟩
    omega
  have hr_all : 1 ≤ p0.nextT.r ∧ 1 ≤ p0.nextT.nextT.r := by
    constructor
    · by_contra h0
      have h1 := nT_r0 (by omega : p0.nextT.r = 0)
      have h2 := nT_r0 h1
      rw [hcyc] at h2; omega
    · by_contra h0
      have h1 := nT_r0 (by omega : p0.nextT.nextT.r = 0)
      rw [hcyc] at h1; omega
  have hkill_zero : ∀ q : DC, 1 ≤ q.r → q.nextT.nextT.nextT = q → q.nextT ≠ q →
      q.m9 = 0 → 1 ≤ q.nextT.m9 → False := by
    intro q hrq hcycq hneq hmq0 hmq1
    have hbdq := nextT_m9_bound hrq
    have h5q : (q.hi = 5 ∧ q.lo < 5) ∨ (q.lo = 5 ∧ 5 < q.hi) := by
      by_contra hnot
      have := hbdq.2.2 ⟨by intro h; have := hi_ge_lo hrq; omega, by intro h; have := hi_ge_lo hrq; omega⟩
      omega
    by_cases hm2 : 1 ≤ q.nextT.nextT.m9
    · exact no_cycle3_of_m9_zero_to_two_ge hrq hcycq hneq hmq0 h5q hm2
    · rcases h5q with ⟨hhi, hlo⟩ | ⟨hlo, hhi⟩
      · exact no_cycle3_of_m9_zero_to_two_zero_hi5 hrq hcycq hmq0 hhi hlo (by omega)
      · exact no_cycle3_of_m9_zero_to_two_zero_lo5 hrq hcycq hmq0 hlo hhi (by omega)
  by_cases hm0 : p0.m9 = 0
  · exact hkill_zero p0 hr0 hcyc hne1 hm0 (by omega)
  · rcases h5 with ⟨hhi0, hlo0⟩ | ⟨hlo0, hhi0⟩
    · by_cases hm2 : 1 ≤ p0.nextT.nextT.m9
      · have hcyc2 : p0.nextT.nextT.nextT.nextT.nextT = p0.nextT.nextT := by rw [hcyc]
        have hne2 : p0.nextT.nextT.nextT ≠ p0.nextT.nextT := by
          intro heq; rw [hcyc] at heq
          have : p0.nextT.nextT.nextT = p0.nextT := by rw [← heq]
          rw [hcyc] at this; exact hne1 this.symm
        exact no_cycle3_of_hi_le_five hr_all.2 hcyc2 hne2 hm2 (by rw [hcyc]; omega)
      · have hcyc2 : p0.nextT.nextT.nextT.nextT.nextT = p0.nextT.nextT := by rw [hcyc]
        have hne2 : p0.nextT.nextT.nextT ≠ p0.nextT.nextT := by
          intro heq; rw [hcyc] at heq
          have : p0.nextT.nextT.nextT = p0.nextT := by rw [← heq]
          rw [hcyc] at this; exact hne1 this.symm
        exact hkill_zero p0.nextT.nextT hr_all.2 hcyc2 hne2 (by omega) (by rw [hcyc]; omega)
    · have := hbd.2.1 ⟨hlo0, hhi0⟩
      by_cases h1 : p0.m9 = 1 <;> simp [hm0, h1] at this <;> omega

private theorem m9_const_of_cycle3 {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hcyc : p0.nextT.nextT.nextT = p0) (hne1 : p0.nextT ≠ p0) :
    p0.m9 = p0.nextT.m9 ∧ p0.nextT.m9 = p0.nextT.nextT.m9 := by
  have hr_all : 1 ≤ p0.nextT.r ∧ 1 ≤ p0.nextT.nextT.r := by
    constructor
    · by_contra h0
      have h2 := nT_r0 (nT_r0 (by omega : p0.nextT.r = 0))
      rw [hcyc] at h2; omega
    · by_contra h0
      have h1 := nT_r0 (by omega : p0.nextT.nextT.r = 0)
      rw [hcyc] at h1; omega
  have h1 : ¬ (p0.m9 < p0.nextT.m9) := fun h => no_cycle3_of_m9_inc hr0 hcyc hne1 h
  have h2 : ¬ (p0.nextT.m9 < p0.nextT.nextT.m9) := by
    intro h
    have hcyc1 : p0.nextT.nextT.nextT.nextT = p0.nextT := by rw [hcyc]
    have hne1' : p0.nextT.nextT ≠ p0.nextT := by
      intro heq
      have h3 : p0.nextT.nextT.nextT = p0.nextT := by rw [heq, heq]
      rw [hcyc] at h3; exact hne1 h3.symm
    exact no_cycle3_of_m9_inc hr_all.1 hcyc1 hne1' h
  have h3 : ¬ (p0.nextT.nextT.m9 < p0.m9) := by
    intro h
    have hcyc2 : p0.nextT.nextT.nextT.nextT.nextT = p0.nextT.nextT := by rw [hcyc]
    have hne2 : p0.nextT.nextT.nextT ≠ p0.nextT.nextT := by
      intro heq; rw [hcyc] at heq
      have : p0.nextT.nextT.nextT = p0.nextT := by rw [← heq]
      rw [hcyc] at this; exact hne1 this.symm
    exact no_cycle3_of_m9_inc hr_all.2 hcyc2 hne2 (by rw [hcyc]; exact h)
  omega

/-! ## Section 7c: Ruling Out Constant m9 = 1 with c9 = 0 and hi >= 6 -/

private def nLR (L1 L2 L3 L4 L5 R9 R8 R7 R6 R5 h : ℕ) : DC :=
  let o09 := ov 0 (min L1 h) 0 (min R9 h)
  let o08 := ov 0 (min L1 h) R9 (min R8 h)
  let o19 := ov L1 (min L2 h) 0 (min R9 h)
  let o07 := ov 0 (min L1 h) R8 (min R7 h)
  let o18 := ov L1 (min L2 h) R9 (min R8 h)
  let o29 := ov L2 (min L3 h) 0 (min R9 h)
  let o06 := ov 0 (min L1 h) R7 (min R6 h)
  let o17 := ov L1 (min L2 h) R8 (min R7 h)
  let o28 := ov L2 (min L3 h) R9 (min R8 h)
  let o39 := ov L3 (min L4 h) 0 (min R9 h)
  let o05 := ov 0 (min L1 h) R6 (min R5 h)
  let o16 := ov L1 (min L2 h) R7 (min R6 h)
  let o27 := ov L2 (min L3 h) R8 (min R7 h)
  let o38 := ov L3 (min L4 h) R9 (min R8 h)
  let o49 := ov L4 (min L5 h) 0 (min R9 h)
  let o15 := ov L1 (min L2 h) R6 (min R5 h)
  let o26 := ov L2 (min L3 h) R7 (min R6 h)
  let o37 := ov L3 (min L4 h) R8 (min R7 h)
  let o48 := ov L4 (min L5 h) R9 (min R8 h)
  let o25 := ov L2 (min L3 h) R6 (min R5 h)
  let o36 := ov L3 (min L4 h) R7 (min R6 h)
  let o47 := ov L4 (min L5 h) R8 (min R7 h)
  let o35 := ov L3 (min L4 h) R6 (min R5 h)
  let o46 := ov L4 (min L5 h) R7 (min R6 h)
  let o45 := ov L4 (min L5 h) R6 (min R5 h)
  let q9 := o09
  let q8 := o08 + o19
  let q7 := o07 + o18 + o29
  let q6 := o06 + o17 + o28 + o39
  let q5 := o05 + o16 + o27 + o38 + o49
  let q4 := o15 + o26 + o37 + o48
  let q3 := o25 + o36 + o47
  let q2 := o35 + o46
  let q1 := o45
  let r' := q9 + q8 + q7 + q6 + q5 + q4 + q3 + q2 + q1
  ⟨q9, q8, q7, q6, q5, q4, q3, q2, q1, 2 * h + 1 - 2 * r'⟩

private theorem nextFromCounts_eq_nextFromLR {c : Fin 10 → ℕ} {h : ℕ}
    (hL0 : pL c 0 = 0) (hR10 : sR c 10 = 0)
    (hL10 : pL c 10 = 2 * h + 1) (hL5 : h ≤ pL c 5) (hR5 : h ≤ sR c 5) :
    nCnt c = nLR (pL c 1) (pL c 2) (pL c 3) (pL c 4) (pL c 5)
      (sR c 9) (sR c 8) (sR c 7) (sR c 6) (sR c 5) h := by
  have hdiv : pL c 10 / 2 = h := by omega
  have hhi0 (a b : ℕ) (ha : 5 ≤ a) (ha10 : a ≤ 10) : pOv c a b = 0 :=
    pairOv_zero_of_pref_ge_half (by have := pL_m c ha ha10; omega)
  have hlo0 (a b : ℕ) (hb : b ≤ 4) : pOv c a b = 0 :=
    pOv0_h (by have := sR_a c (show b + 1 ≤ 5 by omega) (by omega); omega)
  have hz : pOv c 0 4 = 0 ∧ pOv c 5 9 = 0 ∧ pOv c 0 3 = 0 ∧ pOv c 1 4 = 0 ∧
      pOv c 5 8 = 0 ∧ pOv c 6 9 = 0 ∧ pOv c 0 2 = 0 ∧ pOv c 1 3 = 0 ∧
      pOv c 2 4 = 0 ∧ pOv c 5 7 = 0 ∧ pOv c 6 8 = 0 ∧ pOv c 7 9 = 0 ∧
      pOv c 0 1 = 0 ∧ pOv c 1 2 = 0 ∧ pOv c 2 3 = 0 ∧ pOv c 3 4 = 0 ∧
      pOv c 5 6 = 0 ∧ pOv c 6 7 = 0 ∧ pOv c 7 8 = 0 ∧ pOv c 8 9 = 0 :=
    ⟨hlo0 0 4 (by decide), hhi0 5 9 (by decide) (by decide), hlo0 0 3 (by decide), hlo0 1 4 (by decide),
     hhi0 5 8 (by decide) (by decide), hhi0 6 9 (by decide) (by decide), hlo0 0 2 (by decide), hlo0 1 3 (by decide),
     hlo0 2 4 (by decide), hhi0 5 7 (by decide) (by decide), hhi0 6 8 (by decide) (by decide), hhi0 7 9 (by decide) (by decide),
     hlo0 0 1 (by decide), hlo0 1 2 (by decide), hlo0 2 3 (by decide), hlo0 3 4 (by decide),
     hhi0 5 6 (by decide) (by decide), hhi0 6 7 (by decide) (by decide), hhi0 7 8 (by decide) (by decide), hhi0 8 9 (by decide) (by decide)⟩
  have hpair : ∀ a b, pOv c a b = ov (pL c a) (min (pL c (a + 1)) h)
      (sR c (b + 1)) (min (sR c b) h) := fun a b => by unfold pOv; rw [hdiv]
  unfold nCnt nLR
  simp only [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.1, hz.2.2.2.2.2.2.1,
    hz.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.1,
    hz.2.2.2.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    Nat.add_zero, Nat.zero_add, hpair, hL0, hR10, hL10, Nat.reduceAdd]

private def capD1 (hi lo a8 a7 a6 a5 : ℕ) : DC :=
  let c9 := if hi = 9 then 1 else 0
  let r := c9 + a8 + a7 + a6 + a5
  let L1 := c9 + (if lo = 1 then 1 else 0) - (if hi = 9 then 1 else 0)
  let L2 := c9 + a8 + (if lo = 2 then 1 else 0) - (if hi = 8 then 1 else 0)
  let L3 := c9 + a8 + a7 + (if lo = 3 then 1 else 0) - (if hi = 7 then 1 else 0)
  let L4 := c9 + a8 + a7 + a6 + (if lo = 4 then 1 else 0) - (if hi = 6 then 1 else 0)
  let L5 := r + (if lo = 5 then 1 else 0)
  let R9 := c9 + 1 - (if lo = 9 then 1 else 0)
  let R8 := c9 + a8 + 1 - (if lo = 8 then 1 else 0)
  let R7 := c9 + a8 + a7 + 1 - (if lo = 7 then 1 else 0)
  let R6 := c9 + a8 + a7 + a6 + 1 - (if lo = 6 then 1 else 0)
  let R5 := r + 1 - (if lo = 5 then 1 else 0)
  nLR L1 L2 L3 L4 L5 R9 R8 R7 R6 R5 r

private theorem ov_zero_eq {a1 a2 b1 b2 h a1c a2c b1c b2c hc : ℕ}
    (h1 : a2 ≤ b1 ∨ b2 ≤ a1) (h2 : a2c ≤ b1c ∨ b2c ≤ a1c) :
    ov a1 (min a2 h) b1 (min b2 h) = ov a1c (min a2c hc) b1c (min b2c hc) := by
  unfold ov; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

private theorem ov_diag_shift {a1 a2 b1 b2 h a1c a2c b1c b2c hc s d : ℕ}
    (ha1 : a1 = a1c + s) (ha2 : a2 = a2c + s + d) (hb1 : b1 = b1c + s) (hb2 : b2 = b2c + s + d)
    (h_case : (d = 0 ∧ (h = hc + s ∨ (a2 ≤ h ∧ b2 ≤ h ∧ a2c ≤ hc ∧ b2c ≤ hc))) ∨
      (a1c ≤ a2c ∧ a1c ≤ b2c ∧ b1c ≤ a2c ∧ b1c ≤ b2c ∧ a1c ≤ hc ∧ b1c ≤ hc ∧
        (h = hc + s + d ∨ (a2 ≤ h ∧ b2 ≤ h ∧ a2c ≤ hc ∧ b2c ≤ hc)))) :
    ov a1 (min a2 h) b1 (min b2 h) = ov a1c (min a2c hc) b1c (min b2c hc) + d := by
  unfold ov
  rcases h_case with ⟨hd, hh | ⟨_, _, _, _⟩⟩ | ⟨_, _, _, _, _, _, hh | ⟨_, _, _, _⟩⟩ <;> omega

private theorem ov_upper_shift {a1 a2 b1 b2 h a1c a2c b1c b2c hc s : ℕ}
    (h_case : (a2 ≤ b1 ∧ a2c ≤ b1c) ∨
      ((a1 ≤ b1 ∧ a1c ≤ b1c ∨ a1 = a1c + s) ∧ a2 = a2c + s ∧ b1 = b1c + s ∧
        ((b2 = b2c + s ∧ (h = hc + s ∨ (a2 ≤ h ∧ b2 ≤ h ∧ a2c ≤ hc ∧ b2c ≤ hc))) ∨
         (a2 ≤ b2 ∧ a2 ≤ h ∧ a2c ≤ b2c ∧ a2c ≤ hc)))) :
    ov a1 (min a2 h) b1 (min b2 h) = ov a1c (min a2c hc) b1c (min b2c hc) := by
  unfold ov
  rcases h_case with ⟨_, _⟩ | ⟨ha1, _, _, ⟨_, hh | ⟨_, _, _, _⟩⟩ | ⟨_, _, _, _⟩⟩
  · omega
  · rcases ha1 with ⟨_, _⟩ | _ <;> omega
  · rcases ha1 with ⟨_, _⟩ | _ <;> omega
  · rcases ha1 with ⟨_, _⟩ | _ <;> omega

private theorem ov_lower_shift {a1 a2 b1 b2 h a1c a2c b1c b2c hc s : ℕ}
    (h_case : (b2 ≤ a1 ∧ b2c ≤ a1c) ∨
      ((b1 ≤ a1 ∧ b1c ≤ a1c ∨ b1 = b1c + s) ∧ a1 = a1c + s ∧ b2 = b2c + s ∧
        ((a2 = a2c + s ∧ (h = hc + s ∨ (a2 ≤ h ∧ b2 ≤ h ∧ a2c ≤ hc ∧ b2c ≤ hc))) ∨
         (b2 ≤ a2 ∧ b2 ≤ h ∧ b2c ≤ a2c ∧ b2c ≤ hc)))) :
    ov a1 (min a2 h) b1 (min b2 h) = ov a1c (min a2c hc) b1c (min b2c hc) := by
  unfold ov
  rcases h_case with ⟨h1, h2⟩ | ⟨hb1, ha1, hb2, ⟨ha2, hh | ⟨h1, h2, h3, h4⟩⟩ | ⟨h1, h2, h3, h4⟩⟩
  · omega
  · subst ha1; subst ha2; subst hb2; subst hh
    rcases hb1 with ⟨h1, h2⟩ | h1
    · rw [max_eq_left h1, max_eq_left h2]; omega
    · subst h1; omega
  · rw [min_eq_left h1, min_eq_left h2, min_eq_left h3, min_eq_left h4]
    subst ha1; subst ha2; subst hb2
    rcases hb1 with ⟨h5, h6⟩ | h5
    · rw [max_eq_left h5, max_eq_left h6]; omega
    · subst h5; omega
  · have m1 : min b2 h = b2 := min_eq_left h2
    have m2 : min b2c hc = b2c := min_eq_left h4
    have m3 : b2 ≤ min a2 h := by omega
    have m4 : b2c ≤ min a2c hc := by omega
    rw [m1, m2, min_eq_right m3, min_eq_right m4]
    subst ha1; subst hb2
    rcases hb1 with ⟨h5, h6⟩ | h5
    · rw [max_eq_left h5, max_eq_left h6]; omega
    · subst h5; omega

section D1Shift
variable (c9 c9c A8 a8 A7 a7 A6 a6 A5 a5 : ℕ)
  (L1 L2 L3 L4 L5 R9 R8 R7 R6 R5 L1c L2c L3c L4c L5c R9c R8c R7c R6c R5c : ℕ)
  (e1 e2 e3 e4 e5 f1 f2 f3 f4 f5 : ℤ)
  (hrc : 1 ≤ c9c + a8 + a7 + a6 + a5)
  (he : -1 ≤ e1 ∧ e1 ≤ 1 ∧ -1 ≤ e2 ∧ e2 ≤ 1 ∧ -1 ≤ e3 ∧ e3 ≤ 1 ∧ -1 ≤ e4 ∧ e4 ≤ 1 ∧ 0 ≤ e5 ∧ e5 ≤ 1)
  (hf : 0 ≤ f1 ∧ f1 ≤ 1 ∧ 0 ≤ f2 ∧ f2 ≤ 1 ∧ 0 ≤ f3 ∧ f3 ≤ 1 ∧ 0 ≤ f4 ∧ f4 ≤ 1 ∧ 0 ≤ f5 ∧ f5 ≤ 1 ∧
    e1 ≤ f1 ∧ e1 ≤ f2 ∧ e1 ≤ f3 ∧ e1 ≤ f4)
  (hcap : c9c ≤ c9 ∧ (A8 = a8 ∨ (2 ≤ a8 ∧ a8 ≤ A8)) ∧ (A7 = a7 ∨ (2 ≤ a7 ∧ a7 ≤ A7)) ∧
    (A6 = a6 ∨ (2 ≤ a6 ∧ a6 ≤ A6)) ∧ (A5 = a5 ∨ (2 ≤ a5 ∧ a5 ≤ A5)))
  (hL : (L1 : ℤ) = c9 + e1 ∧ (L2 : ℤ) = c9 + A8 + e2 ∧ (L3 : ℤ) = c9 + A8 + A7 + e3 ∧
    (L4 : ℤ) = c9 + A8 + A7 + A6 + e4 ∧ (L5 : ℤ) = c9 + A8 + A7 + A6 + A5 + e5)
  (hR : (R9 : ℤ) = c9 + f1 ∧ (R8 : ℤ) = c9 + A8 + f2 ∧ (R7 : ℤ) = c9 + A8 + A7 + f3 ∧
    (R6 : ℤ) = c9 + A8 + A7 + A6 + f4 ∧ (R5 : ℤ) = c9 + A8 + A7 + A6 + A5 + f5)
  (hLc : (L1c : ℤ) = c9c + e1 ∧ (L2c : ℤ) = c9c + a8 + e2 ∧ (L3c : ℤ) = c9c + a8 + a7 + e3 ∧
    (L4c : ℤ) = c9c + a8 + a7 + a6 + e4 ∧ (L5c : ℤ) = c9c + a8 + a7 + a6 + a5 + e5)
  (hRc : (R9c : ℤ) = c9c + f1 ∧ (R8c : ℤ) = c9c + a8 + f2 ∧ (R7c : ℤ) = c9c + a8 + a7 + f3 ∧
    (R6c : ℤ) = c9c + a8 + a7 + a6 + f4 ∧ (R5c : ℤ) = c9c + a8 + a7 + a6 + a5 + f5)

include hrc he hf hcap hL hR hLc hRc

private theorem nLR_s1_hi_c987 :
    let q := nLR L1 L2 L3 L4 L5 R9 R8 R7 R6 R5 (c9 + A8 + A7 + A6 + A5)
    let qc := nLR L1c L2c L3c L4c L5c R9c R8c R7c R6c R5c (c9c + a8 + a7 + a6 + a5)
    q.c9 = qc.c9 + (c9 - c9c) ∧ q.c8 = qc.c8 ∧ q.c7 = qc.c7 + (A8 - a8) := by
  rcases hcap with ⟨hc9, h8, h7, h6, h5⟩
  rcases hL with ⟨hL1, hL2, hL3, hL4, hL5⟩
  rcases hR with ⟨hR9, hR8, hR7, hR6, hR5⟩
  rcases hLc with ⟨hL1c, hL2c, hL3c, hL4c, hL5c⟩
  rcases hRc with ⟨hR9c, hR8c, hR7c, hR6c, hR5c⟩
  have hle : a8 ≤ A8 ∧ a7 ≤ A7 ∧ a6 ≤ A6 ∧ a5 ≤ A5 :=
    ⟨by clear * - h8; rcases h8 with rfl | ⟨_, _⟩ <;> omega,
     by clear * - h7; rcases h7 with rfl | ⟨_, _⟩ <;> omega,
     by clear * - h6; rcases h6 with rfl | ⟨_, _⟩ <;> omega,
     by clear * - h5; rcases h5 with rfl | ⟨_, _⟩ <;> omega⟩
  have h_sp0 : c9 + A8 + A7 + A6 + A5 = c9c + a8 + a7 + a6 + a5 + (c9 - c9c) ∨
      c9c + 2 ≤ c9c + a8 + a7 + a6 + a5 := by
    clear * - hc9 h8 h7 h6 h5
    rcases h8 with rfl | ⟨_, _⟩ <;> rcases h7 with rfl | ⟨_, _⟩ <;>
      rcases h6 with rfl | ⟨_, _⟩ <;> rcases h5 with rfl | ⟨_, _⟩ <;> omega
  have h_sp1 : c9 + A8 + A7 + A6 + A5 = c9c + a8 + a7 + a6 + a5 + (c9 - c9c) + (A8 - a8) ∨
      c9c + a8 + 2 ≤ c9c + a8 + a7 + a6 + a5 := by
    clear * - hc9 hle h7 h6 h5
    rcases h7 with rfl | ⟨_, _⟩ <;> rcases h6 with rfl | ⟨_, _⟩ <;> rcases h5 with rfl | ⟨_, _⟩ <;> omega
  have h_sp2 : c9 + A8 + A7 + A6 + A5 = c9c + a8 + a7 + a6 + a5 + (c9 - c9c) + (A8 - a8) + (A7 - a7) ∨
      c9c + a8 + a7 + 2 ≤ c9c + a8 + a7 + a6 + a5 := by
    clear * - hc9 hle h6 h5
    rcases h6 with rfl | ⟨_, _⟩ <;> rcases h5 with rfl | ⟨_, _⟩ <;> omega
  have o09 : ov 0 (min L1 (c9 + A8 + A7 + A6 + A5)) 0 (min R9 (c9 + A8 + A7 + A6 + A5)) =
      ov 0 (min L1c (c9c + a8 + a7 + a6 + a5)) 0 (min R9c (c9c + a8 + a7 + a6 + a5)) + (c9 - c9c) := by
    apply ov_diag_shift (s := 0) (d := c9 - c9c) rfl (by clear * - hL1 hL1c hc9; omega) rfl (by clear * - hR9 hR9c hc9; omega)
    refine Or.inr ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rcases h_sp0 with h | h
    · exact Or.inl (by clear * - h; omega)
    · exact Or.inr ⟨by clear * - he hc9 hle h hL1; omega, by clear * - hf hc9 hle h hR9; omega,
        by clear * - he h hL1c; omega, by clear * - hf h hR9c; omega⟩
  have o08 : ov 0 (min L1 (c9 + A8 + A7 + A6 + A5)) R9 (min R8 (c9 + A8 + A7 + A6 + A5)) =
      ov 0 (min L1c (c9c + a8 + a7 + a6 + a5)) R9c (min R8c (c9c + a8 + a7 + a6 + a5)) :=
    ov_zero_eq (Or.inl (by clear * - he hf hL1 hR9; omega)) (Or.inl (by clear * - he hf hL1c hR9c; omega))
  have o19 : ov L1 (min L2 (c9 + A8 + A7 + A6 + A5)) 0 (min R9 (c9 + A8 + A7 + A6 + A5)) =
      ov L1c (min L2c (c9c + a8 + a7 + a6 + a5)) 0 (min R9c (c9c + a8 + a7 + a6 + a5)) := by
    apply ov_lower_shift (s := c9 - c9c)
    refine Or.inr ⟨Or.inl ⟨by omega, by omega⟩, by clear * - hL1 hL1c hc9; omega, by clear * - hR9 hR9c hc9; omega, ?_⟩
    rcases h8 with rfl | ⟨h8a, h8b⟩
    · refine Or.inl ⟨by clear * - hL2 hL2c hc9; omega, ?_⟩
      rcases h_sp1 with h | h
      · exact Or.inl (by clear * - h; omega)
      · exact Or.inr ⟨by clear * - he hc9 hle h hL2; omega, by clear * - hf hc9 hle h hR9; omega,
          by clear * - he h hL2c; omega, by clear * - hf h hR9c; omega⟩
    · exact Or.inr ⟨by clear * - he hf h8a h8b hL2 hR9; omega, by clear * - hf h8a h8b hR9; omega,
        by clear * - he hf h8a hL2c hR9c; omega, by clear * - hf h8a hR9c; omega⟩
  have o07 : ov 0 (min L1 (c9 + A8 + A7 + A6 + A5)) R8 (min R7 (c9 + A8 + A7 + A6 + A5)) =
      ov 0 (min L1c (c9c + a8 + a7 + a6 + a5)) R8c (min R7c (c9c + a8 + a7 + a6 + a5)) :=
    ov_zero_eq (Or.inl (by clear * - he hf hL1 hR8; omega)) (Or.inl (by clear * - he hf hL1c hR8c; omega))
  have o18 : ov L1 (min L2 (c9 + A8 + A7 + A6 + A5)) R9 (min R8 (c9 + A8 + A7 + A6 + A5)) =
      ov L1c (min L2c (c9c + a8 + a7 + a6 + a5)) R9c (min R8c (c9c + a8 + a7 + a6 + a5)) + (A8 - a8) := by
    apply ov_diag_shift (s := c9 - c9c) (d := A8 - a8)
      (by clear * - hL1 hL1c hc9; omega) (by clear * - hL2 hL2c hc9 hle; omega)
      (by clear * - hR9 hR9c hc9; omega) (by clear * - hR8 hR8c hc9 hle; omega)
    rcases h8 with rfl | ⟨h8a, h8b⟩
    · refine Or.inl ⟨by omega, ?_⟩
      rcases h_sp1 with h | h
      · exact Or.inl (by clear * - h; omega)
      · exact Or.inr ⟨by clear * - he hc9 hle h hL2; omega, by clear * - hf hc9 hle h hR8; omega,
          by clear * - he h hL2c; omega, by clear * - hf h hR8c; omega⟩
    · refine Or.inr ⟨by clear * - he h8a hL1c hL2c; omega, by clear * - he hf h8a hL1c hR8c; omega,
        by clear * - he hf h8a hL2c hR9c; omega, by clear * - hf h8a hR9c hR8c; omega,
        by clear * - he h8a hL1c; omega, by clear * - hf h8a hR9c; omega, ?_⟩
      rcases h_sp1 with h | h
      · exact Or.inl (by clear * - h; omega)
      · exact Or.inr ⟨by clear * - he hc9 hle h hL2; omega, by clear * - hf hc9 hle h hR8; omega,
          by clear * - he h hL2c; omega, by clear * - hf h hR8c; omega⟩
  have o29 : ov L2 (min L3 (c9 + A8 + A7 + A6 + A5)) 0 (min R9 (c9 + A8 + A7 + A6 + A5)) =
      ov L2c (min L3c (c9c + a8 + a7 + a6 + a5)) 0 (min R9c (c9c + a8 + a7 + a6 + a5)) := by
    apply ov_lower_shift (s := c9 - c9c)
    rcases h8 with rfl | ⟨h8a, h8b⟩
    · refine Or.inr ⟨Or.inl ⟨by omega, by omega⟩, by clear * - hL2 hL2c hc9; omega, by clear * - hR9 hR9c hc9; omega, ?_⟩
      rcases h7 with rfl | ⟨h7a, h7b⟩
      · refine Or.inl ⟨by clear * - hL3 hL3c hc9; omega, ?_⟩
        rcases h_sp2 with h | h
        · exact Or.inl (by clear * - h; omega)
        · exact Or.inr ⟨by clear * - he hc9 hle h hL3; omega, by clear * - hf hc9 hle h hR9; omega,
            by clear * - he h hL3c; omega, by clear * - hf h hR9c; omega⟩
      · exact Or.inr ⟨by clear * - he hf h7a h7b hL3 hR9; omega, by clear * - hf h7a h7b hR9; omega,
          by clear * - he hf h7a hL3c hR9c; omega, by clear * - hf h7a hR9c; omega⟩
    · exact Or.inl ⟨by clear * - he hf h8a h8b hL2 hR9; omega, by clear * - he hf h8a hL2c hR9c; omega⟩
  dsimp only [nLR]
  exact ⟨by clear * - o09; omega, by clear * - o08 o19; omega, by clear * - o07 o18 o29; omega⟩

private theorem nLR_s1_hi_c65 :
    let q := nLR L1 L2 L3 L4 L5 R9 R8 R7 R6 R5 (c9 + A8 + A7 + A6 + A5)
    let qc := nLR L1c L2c L3c L4c L5c R9c R8c R7c R6c R5c (c9c + a8 + a7 + a6 + a5)
    q.c6 = qc.c6 ∧ q.c5 = qc.c5 + (A7 - a7) := by
  rcases hcap with ⟨hc9, h8, h7, h6, h5⟩
  rcases hL with ⟨hL1, hL2, hL3, hL4, hL5⟩
  rcases hR with ⟨hR9, hR8, hR7, hR6, hR5⟩
  rcases hLc with ⟨hL1c, hL2c, hL3c, hL4c, hL5c⟩
  rcases hRc with ⟨hR9c, hR8c, hR7c, hR6c, hR5c⟩
  have hle : a8 ≤ A8 ∧ a7 ≤ A7 ∧ a6 ≤ A6 ∧ a5 ≤ A5 :=
    ⟨by clear * - h8; rcases h8 with rfl | ⟨_, _⟩ <;> omega,
     by clear * - h7; rcases h7 with rfl | ⟨_, _⟩ <;> omega,
     by clear * - h6; rcases h6 with rfl | ⟨_, _⟩ <;> omega,
     by clear * - h5; rcases h5 with rfl | ⟨_, _⟩ <;> omega⟩
  have h_sp2 : c9 + A8 + A7 + A6 + A5 = c9c + a8 + a7 + a6 + a5 + (c9 - c9c) + (A8 - a8) + (A7 - a7) ∨
      c9c + a8 + a7 + 2 ≤ c9c + a8 + a7 + a6 + a5 := by
    clear * - hc9 hle h6 h5
    rcases h6 with rfl | ⟨_, _⟩ <;> rcases h5 with rfl | ⟨_, _⟩ <;> omega
  have o06 : ov 0 (min L1 (c9 + A8 + A7 + A6 + A5)) R7 (min R6 (c9 + A8 + A7 + A6 + A5)) =
      ov 0 (min L1c (c9c + a8 + a7 + a6 + a5)) R7c (min R6c (c9c + a8 + a7 + a6 + a5)) :=
    ov_zero_eq (Or.inl (by clear * - he hf hL1 hR7; omega)) (Or.inl (by clear * - he hf hL1c hR7c; omega))
  have o17 : ov L1 (min L2 (c9 + A8 + A7 + A6 + A5)) R8 (min R7 (c9 + A8 + A7 + A6 + A5)) =
      ov L1c (min L2c (c9c + a8 + a7 + a6 + a5)) R8c (min R7c (c9c + a8 + a7 + a6 + a5)) := by
    apply ov_upper_shift (s := (c9 - c9c) + (A8 - a8))
    refine Or.inr ⟨Or.inl ⟨by clear * - he hf hL1 hR8; omega, by clear * - he hf hL1c hR8c; omega⟩,
      by clear * - hL2 hL2c hc9 hle; omega, by clear * - hR8 hR8c hc9 hle; omega, ?_⟩
    rcases h7 with rfl | ⟨h7a, h7b⟩
    · refine Or.inl ⟨by clear * - hR7 hR7c hc9 hle; omega, ?_⟩
      rcases h_sp2 with h | h
      · exact Or.inl (by clear * - h; omega)
      · exact Or.inr ⟨by clear * - he hc9 hle h hL2; omega, by clear * - hf hc9 hle h hR7; omega,
          by clear * - he h hL2c; omega, by clear * - hf h hR7c; omega⟩
    · exact Or.inr ⟨by clear * - he hf h7a h7b hL2 hR7; omega, by clear * - he h7a h7b hL2; omega,
        by clear * - he hf h7a hL2c hR7c; omega, by clear * - he h7a hL2c; omega⟩
  have o28 : ov L2 (min L3 (c9 + A8 + A7 + A6 + A5)) R9 (min R8 (c9 + A8 + A7 + A6 + A5)) =
      ov L2c (min L3c (c9c + a8 + a7 + a6 + a5)) R9c (min R8c (c9c + a8 + a7 + a6 + a5)) := by
    apply ov_lower_shift (s := (c9 - c9c) + (A8 - a8))
    have hb1 : R9 ≤ L2 ∧ R9c ≤ L2c ∨ R9 = R9c + ((c9 - c9c) + (A8 - a8)) := by
      by_cases ha8 : 2 ≤ a8
      · exact Or.inl ⟨by clear * - he hf ha8 hle hL2 hR9; omega, by clear * - he hf ha8 hL2c hR9c; omega⟩
      · have h8e : A8 = a8 := by clear * - h8 ha8; rcases h8 with rfl | ⟨_, _⟩ <;> omega
        exact Or.inr (by clear * - hR9 hR9c hc9 h8e; omega)
    refine Or.inr ⟨hb1, by clear * - hL2 hL2c hc9 hle; omega, by clear * - hR8 hR8c hc9 hle; omega, ?_⟩
    rcases h7 with rfl | ⟨h7a, h7b⟩
    · refine Or.inl ⟨by clear * - hL3 hL3c hc9 hle; omega, ?_⟩
      rcases h_sp2 with h | h
      · exact Or.inl (by clear * - h; omega)
      · exact Or.inr ⟨by clear * - he hc9 hle h hL3; omega, by clear * - hf hc9 hle h hR8; omega,
          by clear * - he h hL3c; omega, by clear * - hf h hR8c; omega⟩
    · exact Or.inr ⟨by clear * - he hf h7a h7b hL3 hR8; omega, by clear * - hf h7a h7b hR8; omega,
        by clear * - he hf h7a hL3c hR8c; omega, by clear * - hf h7a hR8c; omega⟩
  have o39 : ov L3 (min L4 (c9 + A8 + A7 + A6 + A5)) 0 (min R9 (c9 + A8 + A7 + A6 + A5)) =
      ov L3c (min L4c (c9c + a8 + a7 + a6 + a5)) 0 (min R9c (c9c + a8 + a7 + a6 + a5)) := by
    apply ov_lower_shift (s := c9 - c9c)
    by_cases h87 : 2 ≤ a8 + a7
    · exact Or.inl ⟨by clear * - he hf h87 hle hL3 hR9; omega, by clear * - he hf h87 hL3c hR9c; omega⟩
    · have h8e : A8 = a8 := by clear * - h8 h87; rcases h8 with rfl | ⟨_, _⟩ <;> omega
      have h7e : A7 = a7 := by clear * - h7 h87; rcases h7 with rfl | ⟨_, _⟩ <;> omega
      refine Or.inr ⟨Or.inl ⟨by omega, by omega⟩, by clear * - hL3 hL3c hc9 h8e h7e; omega, by clear * - hR9 hR9c hc9; omega, ?_⟩
      rcases h6 with rfl | ⟨h6a, h6b⟩
      · rcases h5 with rfl | ⟨h5a, h5b⟩
        · exact Or.inl ⟨by clear * - hL4 hL4c hc9 h8e h7e; omega, Or.inl (by clear * - hc9 h8e h7e; omega)⟩
        · exact Or.inl ⟨by clear * - hL4 hL4c hc9 h8e h7e; omega, Or.inr ⟨by clear * - he h5a h5b hL4; omega,
            by clear * - hf h5a h5b hR9; omega, by clear * - he h5a hL4c; omega, by clear * - hf h5a hR9c; omega⟩⟩
      · exact Or.inr ⟨by clear * - he hf h6a h6b hL4 hR9; omega, by clear * - hf h6a h6b hR9; omega,
          by clear * - he hf h6a hL4c hR9c; omega, by clear * - hf h6a hR9c; omega⟩
  have o05 : ov 0 (min L1 (c9 + A8 + A7 + A6 + A5)) R6 (min R5 (c9 + A8 + A7 + A6 + A5)) =
      ov 0 (min L1c (c9c + a8 + a7 + a6 + a5)) R6c (min R5c (c9c + a8 + a7 + a6 + a5)) :=
    ov_zero_eq (Or.inl (by clear * - he hf hL1 hR6; omega)) (Or.inl (by clear * - he hf hL1c hR6c; omega))
  have o16 : ov L1 (min L2 (c9 + A8 + A7 + A6 + A5)) R7 (min R6 (c9 + A8 + A7 + A6 + A5)) =
      ov L1c (min L2c (c9c + a8 + a7 + a6 + a5)) R7c (min R6c (c9c + a8 + a7 + a6 + a5)) := by
    apply ov_upper_shift (s := (c9 - c9c) + (A8 - a8))
    by_cases h7p : 1 ≤ a7
    · exact Or.inl ⟨by clear * - he hf h7p hle hL2 hR7; omega, by clear * - he hf h7p hL2c hR7c; omega⟩
    · have h70 : A7 = 0 ∧ a7 = 0 := by clear * - h7 h7p; rcases h7 with rfl | ⟨_, _⟩ <;> omega
      refine Or.inr ⟨Or.inl ⟨by clear * - he hf hL1 hR7; omega, by clear * - he hf hL1c hR7c; omega⟩,
        by clear * - hL2 hL2c hc9 hle; omega, by clear * - hR7 hR7c hc9 hle h70; omega, ?_⟩
      rcases h6 with rfl | ⟨h6a, h6b⟩
      · rcases h5 with rfl | ⟨h5a, h5b⟩
        · exact Or.inl ⟨by clear * - hR6 hR6c hc9 hle h70; omega, Or.inl (by clear * - hc9 hle h70; omega)⟩
        · exact Or.inl ⟨by clear * - hR6 hR6c hc9 hle h70; omega, Or.inr ⟨by clear * - he h5a h5b hL2; omega,
            by clear * - hf h5a h5b hR6; omega, by clear * - he h5a hL2c; omega, by clear * - hf h5a hR6c; omega⟩⟩
      · exact Or.inr ⟨by clear * - he hf h6a h6b hL2 hR6; omega, by clear * - he h6a h6b hL2; omega,
          by clear * - he hf h6a hL2c hR6c; omega, by clear * - he h6a hL2c; omega⟩
  have o27 : ov L2 (min L3 (c9 + A8 + A7 + A6 + A5)) R8 (min R7 (c9 + A8 + A7 + A6 + A5)) =
      ov L2c (min L3c (c9c + a8 + a7 + a6 + a5)) R8c (min R7c (c9c + a8 + a7 + a6 + a5)) + (A7 - a7) := by
    apply ov_diag_shift (s := (c9 - c9c) + (A8 - a8)) (d := A7 - a7)
      (by clear * - hL2 hL2c hc9 hle; omega) (by clear * - hL3 hL3c hc9 hle; omega)
      (by clear * - hR8 hR8c hc9 hle; omega) (by clear * - hR7 hR7c hc9 hle; omega)
    rcases h7 with rfl | ⟨h7a, h7b⟩
    · refine Or.inl ⟨by omega, ?_⟩
      rcases h_sp2 with h | h
      · exact Or.inl (by clear * - h; omega)
      · exact Or.inr ⟨by clear * - he hc9 hle h hL3; omega, by clear * - hf hc9 hle h hR7; omega,
          by clear * - he h hL3c; omega, by clear * - hf h hR7c; omega⟩
    · refine Or.inr ⟨by clear * - he h7a hL2c hL3c; omega, by clear * - he hf h7a hL2c hR7c; omega,
        by clear * - he hf h7a hL3c hR8c; omega, by clear * - hf h7a hR8c hR7c; omega,
        by clear * - he h7a hL2c; omega, by clear * - hf h7a hR8c; omega, ?_⟩
      rcases h_sp2 with h | h
      · exact Or.inl (by clear * - h; omega)
      · exact Or.inr ⟨by clear * - he hc9 hle h hL3; omega, by clear * - hf hc9 hle h hR7; omega,
          by clear * - he h hL3c; omega, by clear * - hf h hR7c; omega⟩
  have o38 : ov L3 (min L4 (c9 + A8 + A7 + A6 + A5)) R9 (min R8 (c9 + A8 + A7 + A6 + A5)) =
      ov L3c (min L4c (c9c + a8 + a7 + a6 + a5)) R9c (min R8c (c9c + a8 + a7 + a6 + a5)) := by
    apply ov_lower_shift (s := (c9 - c9c) + (A8 - a8))
    by_cases h7p : 2 ≤ a7
    · exact Or.inl ⟨by clear * - he hf h7p hle hL3 hR8; omega, by clear * - he hf h7p hL3c hR8c; omega⟩
    · have h7e : A7 = a7 := by clear * - h7 h7p; rcases h7 with rfl | ⟨_, _⟩ <;> omega
      have hb1 : R9 ≤ L3 ∧ R9c ≤ L3c ∨ R9 = R9c + ((c9 - c9c) + (A8 - a8)) := by
        by_cases ha8 : 2 ≤ a8
        · exact Or.inl ⟨by clear * - he hf ha8 hle hL3 hR9; omega, by clear * - he hf ha8 hL3c hR9c; omega⟩
        · have h8e : A8 = a8 := by clear * - h8 ha8; rcases h8 with rfl | ⟨_, _⟩ <;> omega
          exact Or.inr (by clear * - hR9 hR9c hc9 h8e; omega)
      refine Or.inr ⟨hb1, by clear * - hL3 hL3c hc9 hle h7e; omega, by clear * - hR8 hR8c hc9 hle; omega, ?_⟩
      rcases h6 with rfl | ⟨h6a, h6b⟩
      · rcases h5 with rfl | ⟨h5a, h5b⟩
        · exact Or.inl ⟨by clear * - hL4 hL4c hc9 hle h7e; omega, Or.inl (by clear * - hc9 hle h7e; omega)⟩
        · exact Or.inl ⟨by clear * - hL4 hL4c hc9 hle h7e; omega, Or.inr ⟨by clear * - he h5a h5b hL4; omega,
            by clear * - hf h5a h5b hR8; omega, by clear * - he h5a hL4c; omega, by clear * - hf h5a hR8c; omega⟩⟩
      · exact Or.inr ⟨by clear * - he hf h6a h6b hL4 hR8; omega, by clear * - hf h6a h6b hR8; omega,
          by clear * - he hf h6a hL4c hR8c; omega, by clear * - hf h6a hR8c; omega⟩
  have o49 : ov L4 (min L5 (c9 + A8 + A7 + A6 + A5)) 0 (min R9 (c9 + A8 + A7 + A6 + A5)) =
      ov L4c (min L5c (c9c + a8 + a7 + a6 + a5)) 0 (min R9c (c9c + a8 + a7 + a6 + a5)) := by
    apply ov_lower_shift (s := c9 - c9c)
    by_cases h876 : 2 ≤ a8 + a7 + a6
    · exact Or.inl ⟨by clear * - he hf h876 hle hL4 hR9; omega, by clear * - he hf h876 hL4c hR9c; omega⟩
    · have h8e : A8 = a8 := by clear * - h8 h876; rcases h8 with rfl | ⟨_, _⟩ <;> omega
      have h7e : A7 = a7 := by clear * - h7 h876; rcases h7 with rfl | ⟨_, _⟩ <;> omega
      have h6e : A6 = a6 := by clear * - h6 h876; rcases h6 with rfl | ⟨_, _⟩ <;> omega
      refine Or.inr ⟨Or.inl ⟨by omega, by omega⟩, by clear * - hL4 hL4c hc9 h8e h7e h6e; omega, by clear * - hR9 hR9c hc9; omega, ?_⟩
      rcases h5 with rfl | ⟨h5a, h5b⟩
      · exact Or.inl ⟨by clear * - hL5 hL5c hc9 h8e h7e h6e; omega, Or.inl (by clear * - hc9 h8e h7e h6e; omega)⟩
      · exact Or.inr ⟨by clear * - he hf h5a h5b hL5 hR9; omega, by clear * - hf h5a h5b hR9; omega,
          by clear * - he hf h5a hL5c hR9c; omega, by clear * - hf h5a hR9c; omega⟩
  dsimp only [nLR]
  exact ⟨by clear * - o06 o17 o28 o39; omega, by clear * - o05 o16 o27 o38 o49; omega⟩

private theorem nLR_s1_lo_c4 :
    let q := nLR L1 L2 L3 L4 L5 R9 R8 R7 R6 R5 (c9 + A8 + A7 + A6 + A5)
    let qc := nLR L1c L2c L3c L4c L5c R9c R8c R7c R6c R5c (c9c + a8 + a7 + a6 + a5)
    q.c4 = qc.c4 := by
  rcases hcap with ⟨hc9, h8, h7, h6, h5⟩
  rcases hL with ⟨hL1, hL2, hL3, hL4, hL5⟩
  rcases hR with ⟨hR9, hR8, hR7, hR6, hR5⟩
  rcases hLc with ⟨hL1c, hL2c, hL3c, hL4c, hL5c⟩
  rcases hRc with ⟨hR9c, hR8c, hR7c, hR6c, hR5c⟩
  have hle : a8 ≤ A8 ∧ a7 ≤ A7 ∧ a6 ≤ A6 ∧ a5 ≤ A5 :=
    ⟨by clear * - h8; rcases h8 with rfl | ⟨_, _⟩ <;> omega,
     by clear * - h7; rcases h7 with rfl | ⟨_, _⟩ <;> omega,
     by clear * - h6; rcases h6 with rfl | ⟨_, _⟩ <;> omega,
     by clear * - h5; rcases h5 with rfl | ⟨_, _⟩ <;> omega⟩
  have o15 : ov L1 (min L2 (c9 + A8 + A7 + A6 + A5)) R6 (min R5 (c9 + A8 + A7 + A6 + A5)) =
      ov L1c (min L2c (c9c + a8 + a7 + a6 + a5)) R6c (min R5c (c9c + a8 + a7 + a6 + a5)) := by
    apply ov_upper_shift (s := (c9 - c9c) + (A8 - a8))
    by_cases h76 : 1 ≤ a7 + a6
    · exact Or.inl ⟨by clear * - he hf h76 hle hL2 hR6; omega, by clear * - he hf h76 hL2c hR6c; omega⟩
    · have h70 : A7 = 0 ∧ a7 = 0 := by clear * - h7 h76; rcases h7 with rfl | ⟨_, _⟩ <;> omega
      have h60 : A6 = 0 ∧ a6 = 0 := by clear * - h6 h76; rcases h6 with rfl | ⟨_, _⟩ <;> omega
      refine Or.inr ⟨Or.inl ⟨by clear * - he hf hL1 hR6; omega, by clear * - he hf hL1c hR6c; omega⟩,
        by clear * - hL2 hL2c hc9 hle; omega, by clear * - hR6 hR6c hc9 hle h70 h60; omega, ?_⟩
      rcases h5 with rfl | ⟨h5a, h5b⟩
      · exact Or.inl ⟨by clear * - hR5 hR5c hc9 hle h70 h60; omega, Or.inl (by clear * - hc9 hle h70 h60; omega)⟩
      · exact Or.inr ⟨by clear * - he hf h5a h5b hL2 hR5; omega, by clear * - he h5a h5b hL2; omega,
          by clear * - he hf h5a hL2c hR5c; omega, by clear * - he h5a hL2c; omega⟩
  have o26 : ov L2 (min L3 (c9 + A8 + A7 + A6 + A5)) R7 (min R6 (c9 + A8 + A7 + A6 + A5)) =
      ov L2c (min L3c (c9c + a8 + a7 + a6 + a5)) R7c (min R6c (c9c + a8 + a7 + a6 + a5)) := by
    apply ov_upper_shift (s := (c9 - c9c) + (A8 - a8) + (A7 - a7))
    have ha1 : L2 ≤ R7 ∧ L2c ≤ R7c ∨ L2 = L2c + ((c9 - c9c) + (A8 - a8) + (A7 - a7)) := by
      by_cases h7p : 1 ≤ a7
      · exact Or.inl ⟨by clear * - he hf h7p hle hL2 hR7; omega, by clear * - he hf h7p hL2c hR7c; omega⟩
      · have h70 : A7 = 0 ∧ a7 = 0 := by clear * - h7 h7p; rcases h7 with rfl | ⟨_, _⟩ <;> omega
        exact Or.inr (by clear * - hL2 hL2c hc9 hle h70; omega)
    refine Or.inr ⟨ha1, by clear * - hL3 hL3c hc9 hle; omega, by clear * - hR7 hR7c hc9 hle; omega, ?_⟩
    rcases h6 with rfl | ⟨h6a, h6b⟩
    · rcases h5 with rfl | ⟨h5a, h5b⟩
      · exact Or.inl ⟨by clear * - hR6 hR6c hc9 hle; omega, Or.inl (by clear * - hc9 hle; omega)⟩
      · exact Or.inl ⟨by clear * - hR6 hR6c hc9 hle; omega, Or.inr ⟨by clear * - he h5a h5b hL3; omega,
          by clear * - hf h5a h5b hR6; omega, by clear * - he h5a hL3c; omega, by clear * - hf h5a hR6c; omega⟩⟩
    · exact Or.inr ⟨by clear * - he hf h6a h6b hL3 hR6; omega, by clear * - he h6a h6b hL3; omega,
        by clear * - he hf h6a hL3c hR6c; omega, by clear * - he h6a hL3c; omega⟩
  have o37 : ov L3 (min L4 (c9 + A8 + A7 + A6 + A5)) R8 (min R7 (c9 + A8 + A7 + A6 + A5)) =
      ov L3c (min L4c (c9c + a8 + a7 + a6 + a5)) R8c (min R7c (c9c + a8 + a7 + a6 + a5)) := by
    apply ov_lower_shift (s := (c9 - c9c) + (A8 - a8) + (A7 - a7))
    have hb1 : R8 ≤ L3 ∧ R8c ≤ L3c ∨ R8 = R8c + ((c9 - c9c) + (A8 - a8) + (A7 - a7)) := by
      by_cases h7p : 2 ≤ a7
      · exact Or.inl ⟨by clear * - he hf h7p hle hL3 hR8; omega, by clear * - he hf h7p hL3c hR8c; omega⟩
      · have h7e : A7 = a7 := by clear * - h7 h7p; rcases h7 with rfl | ⟨_, _⟩ <;> omega
        exact Or.inr (by clear * - hR8 hR8c hc9 hle h7e; omega)
    refine Or.inr ⟨hb1, by clear * - hL3 hL3c hc9 hle; omega, by clear * - hR7 hR7c hc9 hle; omega, ?_⟩
    rcases h6 with rfl | ⟨h6a, h6b⟩
    · rcases h5 with rfl | ⟨h5a, h5b⟩
      · exact Or.inl ⟨by clear * - hL4 hL4c hc9 hle; omega, Or.inl (by clear * - hc9 hle; omega)⟩
      · exact Or.inl ⟨by clear * - hL4 hL4c hc9 hle; omega, Or.inr ⟨by clear * - he h5a h5b hL4; omega,
          by clear * - hf h5a h5b hR7; omega, by clear * - he h5a hL4c; omega, by clear * - hf h5a hR7c; omega⟩⟩
    · exact Or.inr ⟨by clear * - he hf h6a h6b hL4 hR7; omega, by clear * - hf h6a h6b hR7; omega,
        by clear * - he hf h6a hL4c hR7c; omega, by clear * - hf h6a hR7c; omega⟩
  have o48 : ov L4 (min L5 (c9 + A8 + A7 + A6 + A5)) R9 (min R8 (c9 + A8 + A7 + A6 + A5)) =
      ov L4c (min L5c (c9c + a8 + a7 + a6 + a5)) R9c (min R8c (c9c + a8 + a7 + a6 + a5)) := by
    apply ov_lower_shift (s := (c9 - c9c) + (A8 - a8))
    by_cases h76 : 2 ≤ a7 + a6
    · exact Or.inl ⟨by clear * - he hf h76 hle hL4 hR8; omega, by clear * - he hf h76 hL4c hR8c; omega⟩
    · have h7e : A7 = a7 := by clear * - h7 h76; rcases h7 with rfl | ⟨_, _⟩ <;> omega
      have h6e : A6 = a6 := by clear * - h6 h76; rcases h6 with rfl | ⟨_, _⟩ <;> omega
      have hb1 : R9 ≤ L4 ∧ R9c ≤ L4c ∨ R9 = R9c + ((c9 - c9c) + (A8 - a8)) := by
        by_cases h8p : 2 ≤ a8
        · exact Or.inl ⟨by clear * - he hf h8p hle hL4 hR9; omega, by clear * - he hf h8p hL4c hR9c; omega⟩
        · have h8e : A8 = a8 := by clear * - h8 h8p; rcases h8 with rfl | ⟨_, _⟩ <;> omega
          exact Or.inr (by clear * - hR9 hR9c hc9 h8e; omega)
      refine Or.inr ⟨hb1, by clear * - hL4 hL4c hc9 hle h7e h6e; omega, by clear * - hR8 hR8c hc9 hle; omega, ?_⟩
      rcases h5 with rfl | ⟨h5a, h5b⟩
      · exact Or.inl ⟨by clear * - hL5 hL5c hc9 hle h7e h6e; omega, Or.inl (by clear * - hc9 hle h7e h6e; omega)⟩
      · exact Or.inr ⟨by clear * - he hf h5a h5b hL5 hR8; omega, by clear * - hf h5a h5b hR8; omega,
          by clear * - he hf h5a hL5c hR8c; omega, by clear * - hf h5a hR8c; omega⟩
  dsimp only [nLR]; clear * - o15 o26 o37 o48; omega

private theorem nLR_s1_lo_c321 :
    let q := nLR L1 L2 L3 L4 L5 R9 R8 R7 R6 R5 (c9 + A8 + A7 + A6 + A5)
    let qc := nLR L1c L2c L3c L4c L5c R9c R8c R7c R6c R5c (c9c + a8 + a7 + a6 + a5)
    q.c3 = qc.c3 + (A6 - a6) ∧ q.c2 = qc.c2 ∧ q.c1 = qc.c1 + (A5 - a5) := by
  rcases hcap with ⟨hc9, h8, h7, h6, h5⟩
  rcases hL with ⟨hL1, hL2, hL3, hL4, hL5⟩
  rcases hR with ⟨hR9, hR8, hR7, hR6, hR5⟩
  rcases hLc with ⟨hL1c, hL2c, hL3c, hL4c, hL5c⟩
  rcases hRc with ⟨hR9c, hR8c, hR7c, hR6c, hR5c⟩
  have hle : a8 ≤ A8 ∧ a7 ≤ A7 ∧ a6 ≤ A6 ∧ a5 ≤ A5 :=
    ⟨by clear * - h8; rcases h8 with rfl | ⟨_, _⟩ <;> omega,
     by clear * - h7; rcases h7 with rfl | ⟨_, _⟩ <;> omega,
     by clear * - h6; rcases h6 with rfl | ⟨_, _⟩ <;> omega,
     by clear * - h5; rcases h5 with rfl | ⟨_, _⟩ <;> omega⟩
  have o25 : ov L2 (min L3 (c9 + A8 + A7 + A6 + A5)) R6 (min R5 (c9 + A8 + A7 + A6 + A5)) =
      ov L2c (min L3c (c9c + a8 + a7 + a6 + a5)) R6c (min R5c (c9c + a8 + a7 + a6 + a5)) := by
    apply ov_upper_shift (s := (c9 - c9c) + (A8 - a8) + (A7 - a7))
    by_cases h6p : 1 ≤ a6
    · exact Or.inl ⟨by clear * - he hf h6p hle hL3 hR6; omega, by clear * - he hf h6p hL3c hR6c; omega⟩
    · have h60 : A6 = 0 ∧ a6 = 0 := by clear * - h6 h6p; rcases h6 with rfl | ⟨_, _⟩ <;> omega
      have ha1 : L2 ≤ R6 ∧ L2c ≤ R6c ∨ L2 = L2c + ((c9 - c9c) + (A8 - a8) + (A7 - a7)) := by
        by_cases h7p : 1 ≤ a7
        · exact Or.inl ⟨by clear * - he hf h7p hle hL2 hR6; omega, by clear * - he hf h7p hL2c hR6c; omega⟩
        · have h70 : A7 = 0 ∧ a7 = 0 := by clear * - h7 h7p; rcases h7 with rfl | ⟨_, _⟩ <;> omega
          exact Or.inr (by clear * - hL2 hL2c hc9 hle h70; omega)
      refine Or.inr ⟨ha1, by clear * - hL3 hL3c hc9 hle; omega, by clear * - hR6 hR6c hc9 hle h60; omega, ?_⟩
      rcases h5 with rfl | ⟨h5a, h5b⟩
      · exact Or.inl ⟨by clear * - hR5 hR5c hc9 hle h60; omega, Or.inl (by clear * - hc9 hle h60; omega)⟩
      · exact Or.inr ⟨by clear * - he hf h5a h5b hL3 hR5; omega, by clear * - he h5a h5b hL3; omega,
          by clear * - he hf h5a hL3c hR5c; omega, by clear * - he h5a hL3c; omega⟩
  have o36 : ov L3 (min L4 (c9 + A8 + A7 + A6 + A5)) R7 (min R6 (c9 + A8 + A7 + A6 + A5)) =
      ov L3c (min L4c (c9c + a8 + a7 + a6 + a5)) R7c (min R6c (c9c + a8 + a7 + a6 + a5)) + (A6 - a6) := by
    apply ov_diag_shift (s := (c9 - c9c) + (A8 - a8) + (A7 - a7)) (d := A6 - a6)
      (by clear * - hL3 hL3c hc9 hle; omega) (by clear * - hL4 hL4c hc9 hle; omega)
      (by clear * - hR7 hR7c hc9 hle; omega) (by clear * - hR6 hR6c hc9 hle; omega)
    rcases h6 with rfl | ⟨h6a, h6b⟩
    · refine Or.inl ⟨by omega, ?_⟩
      rcases h5 with rfl | ⟨h5a, h5b⟩
      · exact Or.inl (by clear * - hc9 hle; omega)
      · exact Or.inr ⟨by clear * - he h5a h5b hL4; omega, by clear * - hf h5a h5b hR6; omega,
          by clear * - he h5a hL4c; omega, by clear * - hf h5a hR6c; omega⟩
    · refine Or.inr ⟨by clear * - he h6a hL3c hL4c; omega, by clear * - he hf h6a hL3c hR6c; omega,
        by clear * - he hf h6a hL4c hR7c; omega, by clear * - hf h6a hR7c hR6c; omega,
        by clear * - he h6a hL3c; omega, by clear * - hf h6a hR7c; omega, ?_⟩
      rcases h5 with rfl | ⟨h5a, h5b⟩
      · exact Or.inl (by clear * - hc9 hle; omega)
      · exact Or.inr ⟨by clear * - he h5a h5b hL4; omega, by clear * - hf h5a h5b hR6; omega,
          by clear * - he h5a hL4c; omega, by clear * - hf h5a hR6c; omega⟩
  have o47 : ov L4 (min L5 (c9 + A8 + A7 + A6 + A5)) R8 (min R7 (c9 + A8 + A7 + A6 + A5)) =
      ov L4c (min L5c (c9c + a8 + a7 + a6 + a5)) R8c (min R7c (c9c + a8 + a7 + a6 + a5)) := by
    apply ov_lower_shift (s := (c9 - c9c) + (A8 - a8) + (A7 - a7))
    by_cases h6p : 2 ≤ a6
    · exact Or.inl ⟨by clear * - he hf h6p hle hL4 hR7; omega, by clear * - he hf h6p hL4c hR7c; omega⟩
    · have h6e : A6 = a6 := by clear * - h6 h6p; rcases h6 with rfl | ⟨_, _⟩ <;> omega
      have hb1 : R8 ≤ L4 ∧ R8c ≤ L4c ∨ R8 = R8c + ((c9 - c9c) + (A8 - a8) + (A7 - a7)) := by
        by_cases h7p : 2 ≤ a7
        · exact Or.inl ⟨by clear * - he hf h7p hle hL4 hR8; omega, by clear * - he hf h7p hL4c hR8c; omega⟩
        · have h7e : A7 = a7 := by clear * - h7 h7p; rcases h7 with rfl | ⟨_, _⟩ <;> omega
          exact Or.inr (by clear * - hR8 hR8c hc9 hle h7e; omega)
      refine Or.inr ⟨hb1, by clear * - hL4 hL4c hc9 hle h6e; omega, by clear * - hR7 hR7c hc9 hle; omega, ?_⟩
      rcases h5 with rfl | ⟨h5a, h5b⟩
      · exact Or.inl ⟨by clear * - hL5 hL5c hc9 hle h6e; omega, Or.inl (by clear * - hc9 hle h6e; omega)⟩
      · exact Or.inr ⟨by clear * - he hf h5a h5b hL5 hR7; omega, by clear * - hf h5a h5b hR7; omega,
          by clear * - he hf h5a hL5c hR7c; omega, by clear * - hf h5a hR7c; omega⟩
  have o35 : ov L3 (min L4 (c9 + A8 + A7 + A6 + A5)) R6 (min R5 (c9 + A8 + A7 + A6 + A5)) =
      ov L3c (min L4c (c9c + a8 + a7 + a6 + a5)) R6c (min R5c (c9c + a8 + a7 + a6 + a5)) := by
    apply ov_upper_shift (s := (c9 - c9c) + (A8 - a8) + (A7 - a7) + (A6 - a6))
    have ha1 : L3 ≤ R6 ∧ L3c ≤ R6c ∨ L3 = L3c + ((c9 - c9c) + (A8 - a8) + (A7 - a7) + (A6 - a6)) := by
      by_cases h6p : 1 ≤ a6
      · exact Or.inl ⟨by clear * - he hf h6p hle hL3 hR6; omega, by clear * - he hf h6p hL3c hR6c; omega⟩
      · have h60 : A6 = 0 ∧ a6 = 0 := by clear * - h6 h6p; rcases h6 with rfl | ⟨_, _⟩ <;> omega
        exact Or.inr (by clear * - hL3 hL3c hc9 hle h60; omega)
    refine Or.inr ⟨ha1, by clear * - hL4 hL4c hc9 hle; omega, by clear * - hR6 hR6c hc9 hle; omega, ?_⟩
    rcases h5 with rfl | ⟨h5a, h5b⟩
    · exact Or.inl ⟨by clear * - hR5 hR5c hc9 hle; omega, Or.inl (by clear * - hc9 hle; omega)⟩
    · exact Or.inr ⟨by clear * - he hf h5a h5b hL4 hR5; omega, by clear * - he h5a h5b hL4; omega,
        by clear * - he hf h5a hL4c hR5c; omega, by clear * - he h5a hL4c; omega⟩
  have o46 : ov L4 (min L5 (c9 + A8 + A7 + A6 + A5)) R7 (min R6 (c9 + A8 + A7 + A6 + A5)) =
      ov L4c (min L5c (c9c + a8 + a7 + a6 + a5)) R7c (min R6c (c9c + a8 + a7 + a6 + a5)) := by
    apply ov_lower_shift (s := (c9 - c9c) + (A8 - a8) + (A7 - a7) + (A6 - a6))
    have hb1 : R7 ≤ L4 ∧ R7c ≤ L4c ∨ R7 = R7c + ((c9 - c9c) + (A8 - a8) + (A7 - a7) + (A6 - a6)) := by
      by_cases h6p : 2 ≤ a6
      · exact Or.inl ⟨by clear * - he hf h6p hle hL4 hR7; omega, by clear * - he hf h6p hL4c hR7c; omega⟩
      · have h6e : A6 = a6 := by clear * - h6 h6p; rcases h6 with rfl | ⟨_, _⟩ <;> omega
        exact Or.inr (by clear * - hR7 hR7c hc9 hle h6e; omega)
    refine Or.inr ⟨hb1, by clear * - hL4 hL4c hc9 hle; omega, by clear * - hR6 hR6c hc9 hle; omega, ?_⟩
    rcases h5 with rfl | ⟨h5a, h5b⟩
    · exact Or.inl ⟨by clear * - hL5 hL5c hc9 hle; omega, Or.inl (by clear * - hc9 hle; omega)⟩
    · exact Or.inr ⟨by clear * - he hf h5a h5b hL5 hR6; omega, by clear * - hf h5a h5b hR6; omega,
        by clear * - he hf h5a hL5c hR6c; omega, by clear * - hf h5a hR6c; omega⟩
  have o45 : ov L4 (min L5 (c9 + A8 + A7 + A6 + A5)) R6 (min R5 (c9 + A8 + A7 + A6 + A5)) =
      ov L4c (min L5c (c9c + a8 + a7 + a6 + a5)) R6c (min R5c (c9c + a8 + a7 + a6 + a5)) + (A5 - a5) := by
    apply ov_diag_shift (s := (c9 - c9c) + (A8 - a8) + (A7 - a7) + (A6 - a6)) (d := A5 - a5)
      (by clear * - hL4 hL4c hc9 hle; omega) (by clear * - hL5 hL5c hc9 hle; omega)
      (by clear * - hR6 hR6c hc9 hle; omega) (by clear * - hR5 hR5c hc9 hle; omega)
    rcases h5 with rfl | ⟨h5a, h5b⟩
    · exact Or.inl ⟨by omega, Or.inl (by clear * - hc9 hle; omega)⟩
    · exact Or.inr ⟨by clear * - he h5a hL4c hL5c; omega, by clear * - he hf h5a hL4c hR5c; omega,
        by clear * - he hf h5a hL5c hR6c; omega, by clear * - hf h5a hR6c hR5c; omega,
        by clear * - he h5a hL4c; omega, by clear * - hf h5a hR6c; omega, Or.inl (by clear * - hc9 hle; omega)⟩
  dsimp only [nLR]
  exact ⟨by clear * - o25 o36 o47; omega, by clear * - o35 o46; omega, by clear * - o45; omega⟩

private theorem nextFromLR_shift_D1 :
    let q := nLR L1 L2 L3 L4 L5 R9 R8 R7 R6 R5 (c9 + A8 + A7 + A6 + A5)
    let qc := nLR L1c L2c L3c L4c L5c R9c R8c R7c R6c R5c (c9c + a8 + a7 + a6 + a5)
    q.c9 = qc.c9 + (c9 - c9c) ∧ q.c8 = qc.c8 ∧ q.c7 = qc.c7 + (A8 - a8) ∧ q.c6 = qc.c6 ∧
    q.c5 = qc.c5 + (A7 - a7) ∧ q.c4 = qc.c4 ∧ q.c3 = qc.c3 + (A6 - a6) ∧ q.c2 = qc.c2 ∧
    q.c1 = qc.c1 + (A5 - a5) ∧ q.m9 = qc.m9 := by
  have h1 := nLR_s1_hi_c987 c9 c9c A8 a8 A7 a7 A6 a6 A5 a5
    L1 L2 L3 L4 L5 R9 R8 R7 R6 R5 L1c L2c L3c L4c L5c R9c R8c R7c R6c R5c
    e1 e2 e3 e4 e5 f1 f2 f3 f4 f5 hrc he hf hcap hL hR hLc hRc
  have h2 := nLR_s1_hi_c65 c9 c9c A8 a8 A7 a7 A6 a6 A5 a5
    L1 L2 L3 L4 L5 R9 R8 R7 R6 R5 L1c L2c L3c L4c L5c R9c R8c R7c R6c R5c
    e1 e2 e3 e4 e5 f1 f2 f3 f4 f5 hrc he hf hcap hL hR hLc hRc
  have h3 := nLR_s1_lo_c4 c9 c9c A8 a8 A7 a7 A6 a6 A5 a5
    L1 L2 L3 L4 L5 R9 R8 R7 R6 R5 L1c L2c L3c L4c L5c R9c R8c R7c R6c R5c
    e1 e2 e3 e4 e5 f1 f2 f3 f4 f5 hrc he hf hcap hL hR hLc hRc
  have h4 := nLR_s1_lo_c321 c9 c9c A8 a8 A7 a7 A6 a6 A5 a5
    L1 L2 L3 L4 L5 R9 R8 R7 R6 R5 L1c L2c L3c L4c L5c R9c R8c R7c R6c R5c
    e1 e2 e3 e4 e5 f1 f2 f3 f4 f5 hrc he hf hcap hL hR hLc hRc
  dsimp only at h1 h2 h3 h4 ⊢
  refine ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2, h3, h4.1, h4.2.1, h4.2.2, ?_⟩
  rcases hcap with ⟨hc9, h8, h7, h6, h5⟩
  have hle : a8 ≤ A8 ∧ a7 ≤ A7 ∧ a6 ≤ A6 ∧ a5 ≤ A5 :=
    ⟨by clear * - h8; rcases h8 with rfl | ⟨_, _⟩ <;> omega,
     by clear * - h7; rcases h7 with rfl | ⟨_, _⟩ <;> omega,
     by clear * - h6; rcases h6 with rfl | ⟨_, _⟩ <;> omega,
     by clear * - h5; rcases h5 with rfl | ⟨_, _⟩ <;> omega⟩
  have hm_eq : ∀ (a b c d e f g i j r : ℕ),
      (nLR a b c d e f g i j r (c9 + A8 + A7 + A6 + A5)).m9 =
      2 * (c9 + A8 + A7 + A6 + A5) + 1 - 2 *
        ((nLR a b c d e f g i j r (c9 + A8 + A7 + A6 + A5)).c9 +
         (nLR a b c d e f g i j r (c9 + A8 + A7 + A6 + A5)).c8 +
         (nLR a b c d e f g i j r (c9 + A8 + A7 + A6 + A5)).c7 +
         (nLR a b c d e f g i j r (c9 + A8 + A7 + A6 + A5)).c6 +
         (nLR a b c d e f g i j r (c9 + A8 + A7 + A6 + A5)).c5 +
         (nLR a b c d e f g i j r (c9 + A8 + A7 + A6 + A5)).c4 +
         (nLR a b c d e f g i j r (c9 + A8 + A7 + A6 + A5)).c3 +
         (nLR a b c d e f g i j r (c9 + A8 + A7 + A6 + A5)).c2 +
         (nLR a b c d e f g i j r (c9 + A8 + A7 + A6 + A5)).c1) := fun _ _ _ _ _ _ _ _ _ _ => rfl
  have hmc_eq : ∀ (a b c d e f g i j r : ℕ),
      (nLR a b c d e f g i j r (c9c + a8 + a7 + a6 + a5)).m9 =
      2 * (c9c + a8 + a7 + a6 + a5) + 1 - 2 *
        ((nLR a b c d e f g i j r (c9c + a8 + a7 + a6 + a5)).c9 +
         (nLR a b c d e f g i j r (c9c + a8 + a7 + a6 + a5)).c8 +
         (nLR a b c d e f g i j r (c9c + a8 + a7 + a6 + a5)).c7 +
         (nLR a b c d e f g i j r (c9c + a8 + a7 + a6 + a5)).c6 +
         (nLR a b c d e f g i j r (c9c + a8 + a7 + a6 + a5)).c5 +
         (nLR a b c d e f g i j r (c9c + a8 + a7 + a6 + a5)).c4 +
         (nLR a b c d e f g i j r (c9c + a8 + a7 + a6 + a5)).c3 +
         (nLR a b c d e f g i j r (c9c + a8 + a7 + a6 + a5)).c2 +
         (nLR a b c d e f g i j r (c9c + a8 + a7 + a6 + a5)).c1) := fun _ _ _ _ _ _ _ _ _ _ => rfl
  rw [hm_eq, hmc_eq]; clear * - h1 h2 h3 h4 hc9 hle; omega

end D1Shift

private theorem nextT_of_m9_one {p : DC} (hr : 1 ≤ p.r) (hm : p.m9 = 1) (hhi : 6 ≤ p.hi) :
    let q := p.nextT
    let qc := capD1 p.hi p.lo (min p.A8 2) (min p.A7 2) (min p.A6 2) (min p.A5 2)
    let c9c := if p.hi = 9 then 1 else 0
    q.c9 = qc.c9 + (p.c9 - c9c) ∧ q.c8 = qc.c8 ∧ q.c7 = qc.c7 + (p.A8 - min p.A8 2) ∧ q.c6 = qc.c6 ∧
    q.c5 = qc.c5 + (p.A7 - min p.A7 2) ∧ q.c4 = qc.c4 ∧ q.c3 = qc.c3 + (p.A6 - min p.A6 2) ∧ q.c2 = qc.c2 ∧
    q.c1 = qc.c1 + (p.A5 - min p.A5 2) ∧ q.m9 = qc.m9 := by
  have hps := psDC hr
  dsimp only at hps
  rcases hps with ⟨hL0, hL1, hL2, hL3, hL4, hL5, hL10, hR10, hR9, hR8, hR7, hR6, hR5⟩
  have hsumr : p.c9 + p.A8 + p.A7 + p.A6 + p.A5 = p.r := by
    unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hhi_pos := c_hi hr
  have hlo_pos := c_lo hr
  have hA8_lo8 : p.lo = 8 → 1 ≤ p.A8 := fun h => by unfold DC.A8; have := hlo_pos.2.1 h; omega
  have hA8_hi8 : p.hi = 8 → 1 ≤ p.A8 := fun h => by unfold DC.A8; have := hhi_pos.2.1 h; omega
  have hA7_lo7 : p.lo = 7 → 1 ≤ p.A7 := fun h => by unfold DC.A7; have := hlo_pos.2.2.1 h; omega
  have hA7_hi7 : p.hi = 7 → 1 ≤ p.A7 := fun h => by unfold DC.A7; have := hhi_pos.2.2.1 h; omega
  have hA6_lo6 : p.lo = 6 → 1 ≤ p.A6 := fun h => by unfold DC.A6; have := hlo_pos.2.2.2.1 h; omega
  have hA6_hi6 : p.hi = 6 → 1 ≤ p.A6 := fun h => by unfold DC.A6; have := hhi_pos.2.2.2.1 h; omega
  have hc9_9 : p.hi = 9 → 1 ≤ p.c9 := hhi_pos.1
  have hlo_le : p.lo ≤ p.hi := hi_ge_lo hr
  have hhi_le : p.hi ≤ 9 := hi9 (p := p)
  have hL5_ge : p.r ≤ pL p.dC 5 := by clear * - hL5 hhi; split_ifs at hL5 <;> omega
  have hR5_ge : p.r ≤ sR p.dC 5 := by clear * - hR5 hm hhi; split_ifs at hR5 <;> omega
  have hnext : p.nextT = nLR (pL p.dC 1) (pL p.dC 2) (pL p.dC 3)
      (pL p.dC 4) (pL p.dC 5) (sR p.dC 9) (sR p.dC 8)
      (sR p.dC 7) (sR p.dC 6) (sR p.dC 5) p.r := by
    rw [p.nT_nC hr]
    exact nextFromCounts_eq_nextFromLR hL0 hR10 (by omega) hL5_ge hR5_ge
  dsimp only [capD1]
  rw [hnext, ← hsumr]
  exact nextFromLR_shift_D1 p.c9 (if p.hi = 9 then 1 else 0)
    p.A8 (min p.A8 2) p.A7 (min p.A7 2) p.A6 (min p.A6 2) p.A5 (min p.A5 2)
    (pL p.dC 1) (pL p.dC 2) (pL p.dC 3) (pL p.dC 4) (pL p.dC 5)
    (sR p.dC 9) (sR p.dC 8) (sR p.dC 7) (sR p.dC 6) (sR p.dC 5)
    _ _ _ _ _ _ _ _ _ _
    ((if p.lo = 1 then 1 else 0) - (if p.hi = 9 then 1 else 0))
    ((if p.lo = 2 then 1 else 0) - (if p.hi = 8 then 1 else 0))
    ((if p.lo = 3 then 1 else 0) - (if p.hi = 7 then 1 else 0))
    ((if p.lo = 4 then 1 else 0) - (if p.hi = 6 then 1 else 0))
    (if p.lo = 5 then 1 else 0)
    (1 - (if p.lo = 9 then 1 else 0))
    (1 - (if p.lo = 8 then 1 else 0))
    (1 - (if p.lo = 7 then 1 else 0))
    (1 - (if p.lo = 6 then 1 else 0))
    (1 - (if p.lo = 5 then 1 else 0))
    (by clear * - hhi hhi_le hA8_hi8 hA7_hi7 hA6_hi6; split_ifs <;>
        (try have := hA8_hi8 (by omega)) <;> (try have := hA7_hi7 (by omega)) <;>
        (try have := hA6_hi6 (by omega)) <;> omega)
    (by clear * -; omega)
    (by clear * -; omega)
    (by clear * - hc9_9; split_ifs <;> (try have := hc9_9 ‹_›) <;> omega)
    (by exact ⟨by clear * - hL1; split_ifs at hL1 ⊢ <;> omega,
               by clear * - hL2; split_ifs at hL2 ⊢ <;> omega,
               by clear * - hL3; split_ifs at hL3 ⊢ <;> omega,
               by clear * - hL4; split_ifs at hL4 ⊢ <;> omega,
               by clear * - hL5 hsumr hhi; split_ifs at hL5 ⊢ <;> omega⟩)
    (by exact ⟨by clear * - hR9 hm hhi; split_ifs at hR9 ⊢ <;> omega,
               by clear * - hR8 hm hhi; split_ifs at hR8 ⊢ <;> omega,
               by clear * - hR7 hm hhi; split_ifs at hR7 ⊢ <;> omega,
               by clear * - hR6 hm hhi; split_ifs at hR6 ⊢ <;> omega,
               by clear * - hR5 hsumr hm hhi; split_ifs at hR5 ⊢ <;> omega⟩)
    (by exact ⟨by clear * -; split_ifs <;> omega,
               by clear * - hA8_hi8; split_ifs <;> (try have := hA8_hi8 ‹_›) <;> omega,
               by clear * - hA7_hi7; split_ifs <;> (try have := hA7_hi7 ‹_›) <;> omega,
               by clear * - hA6_hi6; split_ifs <;> (try have := hA6_hi6 ‹_›) <;> omega,
               by clear * - hhi hlo_le; split_ifs <;> omega⟩)
    (by exact ⟨by clear * -; split_ifs <;> omega,
               by clear * - hA8_lo8; split_ifs <;> (try have := hA8_lo8 ‹_›) <;> omega,
               by clear * - hA7_lo7; split_ifs <;> (try have := hA7_lo7 ‹_›) <;> omega,
               by clear * - hA6_lo6; split_ifs <;> (try have := hA6_lo6 ‹_›) <;> omega,
               by clear * - hhi hlo_le; split_ifs <;> omega⟩)

private abbrev D1State := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def isValidD1 (s : D1State) : Bool :=
  let (hi, lo, a8, a7, a6, a5) := s
  6 ≤ hi && hi ≤ 9 && 1 ≤ lo && lo ≤ hi && a8 ≤ 2 && a7 ≤ 2 && a6 ≤ 2 && a5 ≤ 2 &&
  (!(hi == 8 || lo == 1 || lo == 8) || 1 ≤ a8) &&
  (!(hi < 8 && 1 < lo) || a8 == 0) &&
  (!(hi == 7 || lo == 2 || lo == 7) || 1 ≤ a7) &&
  (!(hi < 7 && 2 < lo) || a7 == 0) &&
  (!(hi == 6 || lo == 3 || lo == 6) || 1 ≤ a6) &&
  (!(hi < 6 && 3 < lo) || a6 == 0) &&
  (!(lo == 4 || lo == 5) || 1 ≤ a5) &&
  (!(5 < lo) || a5 == 0) &&
  (capD1 hi lo a8 a7 a6 a5).m9 == 1

private def canStepD1 (s1 s2 : D1State) : Bool :=
  let (hi1, lo1, a8, a7, a6, a5) := s1
  let (hi2, lo2, b8, b7, b6, b5) := s2
  let q := capD1 hi1 lo1 a8 a7 a6 a5
  let loB : ℕ → ℕ
    | 1 => q.c1 | 2 => q.c2 | 3 => q.c3 | 4 => q.c4 | 5 => q.c5
    | 6 => q.c6 | 7 => q.c7 | 8 => q.c8 | 9 => q.c9 | _ => 0
  let hiB : ℕ → ℕ
    | 1 => if a5 == 2 then 99 else q.c1 | 2 => q.c2
    | 3 => if a6 == 2 then 99 else q.c3 | 4 => q.c4
    | 5 => if a7 == 2 then 99 else q.c5 | 6 => q.c6
    | 7 => if a8 == 2 then 99 else q.c7 | 8 => q.c8
    | 9 => if hi1 == 9 then 99 else q.c9 | _ => 0
  let chk (b k1 k2 : ℕ) : Bool :=
    let mn := loB k1 + loB k2
    let mx := hiB k1 + hiB k2
    if b < 2 then mn ≤ b && b ≤ mx else 2 ≤ mx
  (1 ≤ hiB hi2) &&
  ([6, 7, 8, 9].all fun k => k ≤ hi2 || loB k == 0) &&
  (1 ≤ hiB lo2) &&
  ([1, 2, 3, 4, 5, 6, 7, 8].all fun k => lo2 ≤ k || loB k == 0) &&
  chk b8 8 1 && chk b7 7 2 && chk b6 6 3 && chk b5 5 4

private def nextStatesD1 (s1 : D1State) : List D1State :=
  let (hi1, lo1, a8, a7, a6, a5) := s1
  let q := capD1 hi1 lo1 a8 a7 a6 a5
  let loB : ℕ → ℕ
    | 1 => q.c1 | 2 => q.c2 | 3 => q.c3 | 4 => q.c4 | 5 => q.c5
    | 6 => q.c6 | 7 => q.c7 | 8 => q.c8 | 9 => q.c9 | _ => 0
  let hiB : ℕ → ℕ
    | 1 => if a5 == 2 then 99 else q.c1 | 2 => q.c2
    | 3 => if a6 == 2 then 99 else q.c3 | 4 => q.c4
    | 5 => if a7 == 2 then 99 else q.c5 | 6 => q.c6
    | 7 => if a8 == 2 then 99 else q.c7 | 8 => q.c8
    | 9 => if hi1 == 9 then 99 else q.c9 | _ => 0
  let hi2s := [6, 7, 8, 9].filter fun hi2 =>
    1 ≤ hiB hi2 && ([6, 7, 8, 9].all fun k => k ≤ hi2 || loB k == 0)
  let lo2s := [1, 2, 3, 4, 5, 6, 7, 8, 9].filter fun lo2 =>
    1 ≤ hiB lo2 && ([1, 2, 3, 4, 5, 6, 7, 8].all fun k => lo2 ≤ k || loB k == 0)
  let rng (mn : ℕ) (free : Bool) : List ℕ :=
    if free then ([0, 1, 2].filter fun b => min mn 2 ≤ b) else [min mn 2]
  let b8s := rng (q.c8 + q.c1) (a5 == 2)
  let b7s := rng (q.c7 + q.c2) (a8 == 2)
  let b6s := rng (q.c6 + q.c3) (a6 == 2)
  let b5s := rng (q.c5 + q.c4) (a7 == 2)
  hi2s.flatMap fun hi2 =>
    (lo2s.filter (· ≤ hi2)).flatMap fun lo2 =>
      b8s.flatMap fun b8 => b7s.flatMap fun b7 => b6s.flatMap fun b6 => b5s.flatMap fun b5 =>
        let s2 := (hi2, lo2, b8, b7, b6, b5)
        if isValidD1 s2 && canStepD1 s1 s2 then [s2] else []

private def checkD1_for_hi_lo (hi lo : ℕ) : Bool :=
  ([0, 1, 2].all fun a8 => [0, 1, 2].all fun a7 => [0, 1, 2].all fun a6 => [0, 1, 2].all fun a5 =>
    let s0 := (hi, lo, a8, a7, a6, a5)
    !isValidD1 s0 ||
      (nextStatesD1 s0).all fun s1 =>
        (nextStatesD1 s1).all fun s2 =>
          !canStepD1 s2 s0 || s0 == (8, 2, 1, 1, 1, 1) || s0 == (8, 2, 1, 1, 2, 1))

private theorem checkD1_hi6 : ([1, 2, 3, 4, 5, 6].all fun lo => checkD1_for_hi_lo 6 lo) = true := by decide
private theorem checkD1_hi7 : ([1, 2, 3, 4, 5, 6, 7].all fun lo => checkD1_for_hi_lo 7 lo) = true := by decide
private theorem checkD1_hi8a : ([1, 2, 3, 4].all fun lo => checkD1_for_hi_lo 8 lo) = true := by decide
private theorem checkD1_hi8b : ([5, 6, 7, 8].all fun lo => checkD1_for_hi_lo 8 lo) = true := by decide

private theorem checkD1_triples {hi lo : ℕ} (hhi : 6 ≤ hi ∧ hi ≤ 8) (hlo : 1 ≤ lo ∧ lo ≤ hi) :
    checkD1_for_hi_lo hi lo = true := by
  have h6 := checkD1_hi6; have h7 := checkD1_hi7; have h8a := checkD1_hi8a; have h8b := checkD1_hi8b
  rw [List.all_eq_true] at h6 h7 h8a h8b
  have : hi = 6 ∨ hi = 7 ∨ (hi = 8 ∧ lo ≤ 4) ∨ (hi = 8 ∧ 5 ≤ lo) := by omega
  rcases this with rfl | rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact h6 lo (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · exact h7 lo (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · exact h8a lo (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · exact h8b lo (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

private theorem mem_nextStatesD1 {s1 s2 : D1State} (hv2 : isValidD1 s2 = true) (hstep : canStepD1 s1 s2 = true) :
    s2 ∈ nextStatesD1 s1 := by
  rcases s1 with ⟨hi1, lo1, a8, a7, a6, a5⟩
  rcases s2 with ⟨hi2, lo2, b8, b7, b6, b5⟩
  have h2 : 6 ≤ hi2 ∧ hi2 ≤ 9 ∧ 1 ≤ lo2 ∧ lo2 ≤ hi2 ∧ b8 ≤ 2 ∧ b7 ≤ 2 ∧ b6 ≤ 2 ∧ b5 ≤ 2 := by
    simp only [isValidD1, Bool.and_eq_true, decide_eq_true_eq] at hv2; omega
  have hst := hstep
  unfold canStepD1 at hst
  simp only [Bool.and_eq_true] at hst
  rcases hst with ⟨⟨⟨⟨⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩, hs8⟩
  unfold nextStatesD1
  simp only [List.mem_flatMap, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hi2, ⟨by omega, by simpa only [decide_eq_true_eq] using hs1, hs2⟩,
    lo2, ⟨⟨by omega, by simpa only [decide_eq_true_eq] using hs3, hs4⟩, by omega⟩,
    b8, ?_, b7, ?_, b6, ?_, b5, ?_, by simp [hv2, hstep]⟩
  · cases ha : (a5 == 2) <;> simp only [ha, Bool.false_eq_true, ↓reduceIte, List.mem_filter,
      List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq, Bool.and_eq_true] at hs5 ⊢ <;>
      split_ifs at hs5 <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at hs5 <;> omega
  · cases ha : (a8 == 2) <;> simp only [ha, Bool.false_eq_true, ↓reduceIte, List.mem_filter,
      List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq, Bool.and_eq_true] at hs6 ⊢ <;>
      split_ifs at hs6 <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at hs6 <;> omega
  · cases ha : (a6 == 2) <;> simp only [ha, Bool.false_eq_true, ↓reduceIte, List.mem_filter,
      List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq, Bool.and_eq_true] at hs7 ⊢ <;>
      split_ifs at hs7 <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at hs7 <;> omega
  · cases ha : (a7 == 2) <;> simp only [ha, Bool.false_eq_true, ↓reduceIte, List.mem_filter,
      List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq, Bool.and_eq_true] at hs8 ⊢ <;>
      split_ifs at hs8 <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at hs8 <;> omega

private theorem stateD1_valid {p : DC} (hr : 1 ≤ p.r) (hm : p.m9 = 1) (hm' : p.nextT.m9 = 1) (hhi : 6 ≤ p.hi) :
    isValidD1 (p.hi, p.lo, min p.A8 2, min p.A7 2, min p.A6 2, min p.A5 2) = true := by
  have hnt := nextT_of_m9_one hr hm hhi
  have hhi_le := hi9 (p := p); have hlo_ge := lo1 (p := p); have hlo_le := hi_ge_lo hr
  have hhi_pos := c_hi hr; have hlo_pos := c_lo hr
  have hz_hi := c0_hi (p := p); have hz_lo := c0_lo (p := p)
  have hA8_def : p.A8 = p.c8 + p.c1 := rfl
  have hA7_def : p.A7 = p.c7 + p.c2 := rfl
  have hA6_def : p.A6 = p.c6 + p.c3 := rfl
  have hA5_def : p.A5 = p.c5 + p.c4 := rfl
  unfold isValidD1
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Bool.or_eq_false_iff, beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩,
    by by_cases h : p.hi = 8 ∨ p.lo = 1 ∨ p.lo = 8
       · right; rcases h with h | h | h
         · have := hhi_pos.2.1 h; omega
         · have := hlo_pos.2.2.2.2.2.2.2.2 h; omega
         · have := hlo_pos.2.1 h; omega
       · left; push_neg at h; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩,
    by by_cases h : p.hi < 8 ∧ 1 < p.lo
       · right; have := hz_hi.2.1 h.1; have := hz_lo.1 h.2; omega
       · left; by_cases h1 : p.hi < 8 <;> [right; left] <;> omega⟩,
    by by_cases h : p.hi = 7 ∨ p.lo = 2 ∨ p.lo = 7
       · right; rcases h with h | h | h
         · have := hhi_pos.2.2.1 h; omega
         · have := hlo_pos.2.2.2.2.2.2.2.1 h; omega
         · have := hlo_pos.2.2.1 h; omega
       · left; push_neg at h; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩,
    by by_cases h : p.hi < 7 ∧ 2 < p.lo
       · right; have := hz_hi.2.2.1 h.1; have := hz_lo.2.1 h.2; omega
       · left; by_cases h1 : p.hi < 7 <;> [right; left] <;> omega⟩,
    by by_cases h : p.hi = 6 ∨ p.lo = 3 ∨ p.lo = 6
       · right; rcases h with h | h | h
         · have := hhi_pos.2.2.2.1 h; omega
         · have := hlo_pos.2.2.2.2.2.2.1 h; omega
         · have := hlo_pos.2.2.2.1 h; omega
       · left; push_neg at h; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩,
    by by_cases h : p.hi < 6 ∧ 3 < p.lo
       · right; omega
       · left; left; omega⟩,
    by by_cases h : p.lo = 4 ∨ p.lo = 5
       · right; rcases h with h | h
         · have := hlo_pos.2.2.2.2.2.1 h; omega
         · have := hlo_pos.2.2.2.2.1 h; omega
       · left; push_neg at h; exact h⟩,
    by by_cases h : 5 < p.lo
       · right; have := hz_lo.2.2.2.1 (by omega); have := hz_lo.2.2.2.2.1 (by omega); omega
       · left; omega⟩,
    by omega⟩

private theorem stateD1_step {p : DC} (hr : 1 ≤ p.r) (hr' : 1 ≤ p.nextT.r)
    (hm : p.m9 = 1) (hhi : 6 ≤ p.hi) :
    canStepD1 (p.hi, p.lo, min p.A8 2, min p.A7 2, min p.A6 2, min p.A5 2)
      (p.nextT.hi, p.nextT.lo, min p.nextT.A8 2, min p.nextT.A7 2, min p.nextT.A6 2, min p.nextT.A5 2) = true := by
  have hnt := nextT_of_m9_one hr hm hhi
  dsimp only at hnt
  set q := p.nextT
  have hhi_pos := c_hi hr'; have hlo_pos := c_lo hr'
  have hz_hi := c0_hi (p := q); have hz_lo := c0_lo (p := q)
  have hhi_le := hi9 (p := q); have hlo_ge := lo1 (p := q); have hlo_le := hi_ge_lo hr'
  have hc9_0 : p.hi < 9 → p.c9 = 0 := (c0_hi (p := p)).1
  have hhi_p := hi9 (p := p)
  have hA8 : q.A8 = q.c8 + q.c1 := rfl
  have hA7 : q.A7 = q.c7 + q.c2 := rfl
  have hA6 : q.A6 = q.c6 + q.c3 := rfl
  have hA5 : q.A5 = q.c5 + q.c4 := rfl
  have hhiB_ok : ∀ k, (k = 9 → 1 ≤ q.c9) → (k = 8 → 1 ≤ q.c8) → (k = 7 → 1 ≤ q.c7) →
      (k = 6 → 1 ≤ q.c6) → (k = 5 → 1 ≤ q.c5) → (k = 4 → 1 ≤ q.c4) →
      (k = 3 → 1 ≤ q.c3) → (k = 2 → 1 ≤ q.c2) → (k = 1 → 1 ≤ q.c1) →
      1 ≤ k → k ≤ 9 →
      1 ≤ (match k with
        | 1 => if min p.A5 2 = 2 then 99 else (capD1 p.hi p.lo (min p.A8 2) (min p.A7 2) (min p.A6 2) (min p.A5 2)).c1
        | 2 => (capD1 p.hi p.lo (min p.A8 2) (min p.A7 2) (min p.A6 2) (min p.A5 2)).c2
        | 3 => if min p.A6 2 = 2 then 99 else (capD1 p.hi p.lo (min p.A8 2) (min p.A7 2) (min p.A6 2) (min p.A5 2)).c3
        | 4 => (capD1 p.hi p.lo (min p.A8 2) (min p.A7 2) (min p.A6 2) (min p.A5 2)).c4
        | 5 => if min p.A7 2 = 2 then 99 else (capD1 p.hi p.lo (min p.A8 2) (min p.A7 2) (min p.A6 2) (min p.A5 2)).c5
        | 6 => (capD1 p.hi p.lo (min p.A8 2) (min p.A7 2) (min p.A6 2) (min p.A5 2)).c6
        | 7 => if min p.A8 2 = 2 then 99 else (capD1 p.hi p.lo (min p.A8 2) (min p.A7 2) (min p.A6 2) (min p.A5 2)).c7
        | 8 => (capD1 p.hi p.lo (min p.A8 2) (min p.A7 2) (min p.A6 2) (min p.A5 2)).c8
        | 9 => if p.hi = 9 then 99 else (capD1 p.hi p.lo (min p.A8 2) (min p.A7 2) (min p.A6 2) (min p.A5 2)).c9
        | _ => 0) := by
    intro k h9 h8 h7 h6 h5 h4 h3 h2 h1 hk1 hk9
    have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change 1 ≤ if min p.A5 2 = 2 then 99 else (capD1 p.hi p.lo (min p.A8 2) (min p.A7 2) (min p.A6 2) (min p.A5 2)).c1
      have := h1 rfl; clear * - this hnt; split_ifs <;> omega
    · change 1 ≤ (capD1 p.hi p.lo (min p.A8 2) (min p.A7 2) (min p.A6 2) (min p.A5 2)).c2
      have := h2 rfl; clear * - this hnt; omega
    · change 1 ≤ if min p.A6 2 = 2 then 99 else (capD1 p.hi p.lo (min p.A8 2) (min p.A7 2) (min p.A6 2) (min p.A5 2)).c3
      have := h3 rfl; clear * - this hnt; split_ifs <;> omega
    · change 1 ≤ (capD1 p.hi p.lo (min p.A8 2) (min p.A7 2) (min p.A6 2) (min p.A5 2)).c4
      have := h4 rfl; clear * - this hnt; omega
    · change 1 ≤ if min p.A7 2 = 2 then 99 else (capD1 p.hi p.lo (min p.A8 2) (min p.A7 2) (min p.A6 2) (min p.A5 2)).c5
      have := h5 rfl; clear * - this hnt; split_ifs <;> omega
    · change 1 ≤ (capD1 p.hi p.lo (min p.A8 2) (min p.A7 2) (min p.A6 2) (min p.A5 2)).c6
      have := h6 rfl; clear * - this hnt; omega
    · change 1 ≤ if min p.A8 2 = 2 then 99 else (capD1 p.hi p.lo (min p.A8 2) (min p.A7 2) (min p.A6 2) (min p.A5 2)).c7
      have := h7 rfl; clear * - this hnt; split_ifs <;> omega
    · change 1 ≤ (capD1 p.hi p.lo (min p.A8 2) (min p.A7 2) (min p.A6 2) (min p.A5 2)).c8
      have := h8 rfl; clear * - this hnt; omega
    · change 1 ≤ if p.hi = 9 then 99 else (capD1 p.hi p.lo (min p.A8 2) (min p.A7 2) (min p.A6 2) (min p.A5 2)).c9
      have := h9 rfl; clear * - this hnt hc9_0 hhi_p; split_ifs <;> (try have := hc9_0 (by omega)) <;> omega
  unfold canStepD1
  dsimp only
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact hhiB_ok q.hi hhi_pos.1 hhi_pos.2.1 hhi_pos.2.2.1 hhi_pos.2.2.2.1 hhi_pos.2.2.2.2.1
      hhi_pos.2.2.2.2.2.1 hhi_pos.2.2.2.2.2.2.1 hhi_pos.2.2.2.2.2.2.2.1 hhi_pos.2.2.2.2.2.2.2.2
      (by omega) (by omega)
  · refine ⟨by by_cases h : 6 ≤ q.hi; exact Or.inl h; exact Or.inr (by have := hz_hi.2.2.2.1 (by omega); omega),
      by by_cases h : 7 ≤ q.hi; exact Or.inl h; exact Or.inr (by have := hz_hi.2.2.1 (by omega); omega),
      by by_cases h : 8 ≤ q.hi; exact Or.inl h; exact Or.inr (by have := hz_hi.2.1 (by omega); omega),
      by by_cases h : 9 ≤ q.hi; exact Or.inl h; exact Or.inr (by have := hz_hi.1 (by omega); omega)⟩
  · exact hhiB_ok q.lo hlo_pos.1 hlo_pos.2.1 hlo_pos.2.2.1 hlo_pos.2.2.2.1 hlo_pos.2.2.2.2.1
      hlo_pos.2.2.2.2.2.1 hlo_pos.2.2.2.2.2.2.1 hlo_pos.2.2.2.2.2.2.2.1 hlo_pos.2.2.2.2.2.2.2.2
      (by omega) (by omega)
  · refine ⟨by by_cases h : q.lo ≤ 1; exact Or.inl h; exact Or.inr (by have := hz_lo.1 (by omega); omega),
      by by_cases h : q.lo ≤ 2; exact Or.inl h; exact Or.inr (by have := hz_lo.2.1 (by omega); omega),
      by by_cases h : q.lo ≤ 3; exact Or.inl h; exact Or.inr (by have := hz_lo.2.2.1 (by omega); omega),
      by by_cases h : q.lo ≤ 4; exact Or.inl h; exact Or.inr (by have := hz_lo.2.2.2.1 (by omega); omega),
      by by_cases h : q.lo ≤ 5; exact Or.inl h; exact Or.inr (by have := hz_lo.2.2.2.2.1 (by omega); omega),
      by by_cases h : q.lo ≤ 6; exact Or.inl h; exact Or.inr (by have := hz_lo.2.2.2.2.2.1 (by omega); omega),
      by by_cases h : q.lo ≤ 7; exact Or.inl h; exact Or.inr (by have := hz_lo.2.2.2.2.2.2.1 (by omega); omega),
      by by_cases h : q.lo ≤ 8; exact Or.inl h; exact Or.inr (by have := hz_lo.2.2.2.2.2.2.2 (by omega); omega)⟩
  · clear * - hnt hA8; split_ifs <;> simp only [Bool.and_eq_true, decide_eq_true_eq] <;> omega
  · clear * - hnt hA7; split_ifs <;> simp only [Bool.and_eq_true, decide_eq_true_eq] <;> omega
  · clear * - hnt hA6; split_ifs <;> simp only [Bool.and_eq_true, decide_eq_true_eq] <;> omega
  · clear * - hnt hA5; split_ifs <;> simp only [Bool.and_eq_true, decide_eq_true_eq] <;> omega

private theorem no_cycle3_of_m9_one {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hcyc : p0.nextT.nextT.nextT = p0) (hne1 : p0.nextT ≠ p0)
    (hm0 : p0.m9 = 1) (hm1 : p0.nextT.m9 = 1) (hm2 : p0.nextT.nextT.m9 = 1)
    (hc9_0 : p0.c9 = 0)
    (hhi0 : 6 ≤ p0.hi) (hhi1 : 6 ≤ p0.nextT.hi) (hhi2 : 6 ≤ p0.nextT.nextT.hi) : False := by
  have hr1 : 1 ≤ p0.nextT.r := by
    by_contra h0
    have h2 := nT_r0 (nT_r0 (by omega : p0.nextT.r = 0))
    rw [hcyc] at h2; omega
  have hr2 : 1 ≤ p0.nextT.nextT.r := by
    by_contra h0
    have h1 := nT_r0 (by omega : p0.nextT.nextT.r = 0)
    rw [hcyc] at h1; omega
  set p1 := p0.nextT
  set p2 := p1.nextT
  let s0 : D1State := (p0.hi, p0.lo, min p0.A8 2, min p0.A7 2, min p0.A6 2, min p0.A5 2)
  let s1 : D1State := (p1.hi, p1.lo, min p1.A8 2, min p1.A7 2, min p1.A6 2, min p1.A5 2)
  let s2 : D1State := (p2.hi, p2.lo, min p2.A8 2, min p2.A7 2, min p2.A6 2, min p2.A5 2)
  have hhi0_le8 : p0.hi ≤ 8 := by
    have := hi9 (p := p0); by_contra h; have := (c_hi hr0).1 (by omega); omega
  have hv0 : isValidD1 s0 = true := stateD1_valid hr0 hm0 hm1 hhi0
  have hv1 : isValidD1 s1 = true := stateD1_valid hr1 hm1 hm2 hhi1
  have hv2 : isValidD1 s2 = true := stateD1_valid hr2 hm2 (by rw [show p2.nextT = p0 from hcyc]; exact hm0) hhi2
  have hst01 : canStepD1 s0 s1 = true := stateD1_step hr0 hr1 hm0 hhi0
  have hst12 : canStepD1 s1 s2 = true := stateD1_step hr1 hr2 hm1 hhi1
  have hst20 : canStepD1 s2 s0 = true := by
    have := stateD1_step hr2 (by rw [show p2.nextT = p0 from hcyc]; exact hr0) hm2 hhi2
    simpa only [show p2.nextT = p0 from hcyc] using this
  have hlo0_ge : 1 ≤ p0.lo := lo1 (p := p0)
  have hlo0_le : p0.lo ≤ p0.hi := hi_ge_lo hr0
  have hlo' := checkD1_triples ⟨hhi0, hhi0_le8⟩ ⟨hlo0_ge, hlo0_le⟩
  unfold checkD1_for_hi_lo at hlo'
  rw [List.all_eq_true] at hlo'
  have ha8' := hlo' (min p0.A8 2) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rw [List.all_eq_true] at ha8'
  have ha7' := ha8' (min p0.A7 2) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rw [List.all_eq_true] at ha7'
  have ha6' := ha7' (min p0.A6 2) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rw [List.all_eq_true] at ha6'
  have ha5' := ha6' (min p0.A5 2) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  change (!isValidD1 s0 || _) = true at ha5'
  rw [hv0, Bool.not_true, Bool.false_or, List.all_eq_true] at ha5'
  have h1' := ha5' s1 (mem_nextStatesD1 hv1 hst01)
  rw [List.all_eq_true] at h1'
  have h2' := h1' s2 (mem_nextStatesD1 hv2 hst12)
  rw [hst20] at h2'
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at h2'
  have hnt0 := nextT_of_m9_one hr0 hm0 hhi0
  dsimp only at hnt0
  rw [show p0.nextT = p1 from rfl] at hnt0
  have hs0_cases : s0 = (8, 2, 1, 1, 1, 1) ∨ s0 = (8, 2, 1, 1, 2, 1) := h2'
  have hq0 : p1 = ⟨0, 1, 0, 1, 0, 1, p0.A6 - 1, 1, 0, 1⟩ := by
    rcases hs0_cases with h | h <;> (simp only [s0, Prod.mk.injEq] at h)
    · rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] at hnt0
      have hcap : capD1 8 2 1 1 1 1 = ⟨0, 1, 0, 1, 0, 1, 0, 1, 0, 1⟩ := by decide
      rw [hcap] at hnt0; dsimp only at hnt0
      exact DC.ext' (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] at hnt0
      have hcap : capD1 8 2 1 1 2 1 = ⟨0, 1, 0, 1, 0, 1, 1, 1, 0, 1⟩ := by decide
      rw [hcap] at hnt0; dsimp only at hnt0
      exact DC.ext' (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
  have hp1_fix : p1.nextT = p1 := by
    have hnt1 := nextT_of_m9_one hr1 hm1 hhi1
    dsimp only at hnt1
    have hA1 : p1.c9 = 0 ∧ p1.hi = 8 ∧ p1.lo = 2 ∧ p1.A8 = 1 ∧ p1.A7 = 1 ∧ p1.A6 = p0.A6 ∧ p1.A5 = 1 := by
      have hA6_ge1 : 1 ≤ p0.A6 := by rcases hs0_cases with h | h <;> (simp only [s0, Prod.mk.injEq] at h; omega)
      refine ⟨by rw [hq0], ?_, ?_, by rw [hq0]; rfl, by rw [hq0]; rfl,
        by change p1.c6 + p1.c3 = p0.A6; rw [hq0]; dsimp only; clear * - hA6_ge1; omega, by rw [hq0]; rfl⟩
      · rw [hq0]; unfold DC.hi; dsimp only; rw [if_neg (by decide), if_pos (by decide)]
      · rw [hq0]; unfold DC.lo; dsimp only; rw [if_neg (by decide), if_pos (by decide)]
    rw [hA1.2.1, hA1.2.2.1, hA1.2.2.2.1, hA1.2.2.2.2.1, hA1.2.2.2.2.2.1, hA1.2.2.2.2.2.2] at hnt1
    by_cases hA6_1 : p0.A6 = 1
    · rw [hA6_1] at hnt1
      have hm12 : min 1 2 = 1 := rfl
      rw [hm12] at hnt1
      have hcap' : capD1 8 2 1 1 1 1 = ⟨0, 1, 0, 1, 0, 1, 0, 1, 0, 1⟩ := by decide
      rw [hcap'] at hnt1; dsimp only at hnt1
      have hne_rhs : p1.nextT = ⟨0, 1, 0, 1, 0, 1, 0, 1, 0, 1⟩ :=
        DC.ext' (by clear * - hnt1 hA1; omega) (by clear * - hnt1; omega) (by clear * - hnt1; omega)
          (by clear * - hnt1; omega) (by clear * - hnt1; omega) (by clear * - hnt1; omega)
          (by clear * - hnt1; omega) (by clear * - hnt1; omega) (by clear * - hnt1; omega) (by clear * - hnt1; omega)
      rw [hne_rhs, hq0, hA6_1]
    · have hA6_2 : 2 ≤ p0.A6 := by rcases hs0_cases with h | h <;> (simp only [s0, Prod.mk.injEq] at h; omega)
      have hmin2 : min p0.A6 2 = 2 := by omega
      have hm12 : min 1 2 = 1 := rfl
      rw [hmin2, hm12] at hnt1
      have hcap' : capD1 8 2 1 1 2 1 = ⟨0, 1, 0, 1, 0, 1, 1, 1, 0, 1⟩ := by decide
      rw [hcap'] at hnt1; dsimp only at hnt1
      have hne_rhs : p1.nextT = ⟨0, 1, 0, 1, 0, 1, p0.A6 - 1, 1, 0, 1⟩ :=
        DC.ext' (by clear * - hnt1 hA1; omega) (by clear * - hnt1; omega) (by clear * - hnt1; omega)
          (by clear * - hnt1; omega) (by clear * - hnt1; omega) (by clear * - hnt1; omega)
          (by clear * - hnt1 hA6_2; omega) (by clear * - hnt1; omega) (by clear * - hnt1; omega) (by clear * - hnt1; omega)
      rw [hne_rhs, hq0]
  have : p0 = p1 := by rw [← hcyc]; change p1.nextT.nextT = p1; rw [hp1_fix, hp1_fix]
  exact hne1 this.symm

/-! ## Section 7d: Ruling Out Constant m9 >= 2 with c9 = 0 and hi >= 6, and Completeness -/

private theorem nextFromCounts_r_ge_of_gt {c : Fin 10 → ℕ} {M : ℕ}
    (hM : M ≤ pL c 10 / 2)
    (hgt : ∀ i (hi : i < M),
      (sCnt c)[i]'(by
        have hlen : (sCnt c).length = pL c 10 := by
          unfold sCnt pL; simp only [List.length_append, List.length_replicate]
        clear * - hM hi hlen; omega) <
      (sCnt c)[(sCnt c).length - 1 - i]'(by
        have hlen : (sCnt c).length = pL c 10 := by
          unfold sCnt pL; simp only [List.length_append, List.length_replicate]
        clear * - hM hi hlen; omega)) :
    M ≤ (nCnt c).r := by
  rw [← diffCountOfSorted_sortedOfCounts c]
  set s := sCnt c
  have hslen : s.length = pL c 10 := by
    unfold s sCnt pL; simp only [List.length_append, List.length_replicate]
  have hslen' : (sCnt c).length = pL c 10 := hslen
  have hlt_ds : ∀ x ∈ dLst s, x ≤ 9 := by
    intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨i, hi, rfl⟩
    simp only [dLst, List.getElem_map, List.getElem_range]
    have hi2 : s.length - 1 - i < s.length := by simp [dLst] at hi; omega
    rw [getElem!_pos s _ hi2]
    have hle : s[s.length - 1 - i]'hi2 ≤ 9 := sortedOfCounts_getElem_le_nine c hi2
    omega
  have hf := filter_pos_length_eq_sum_count (dLst s) hlt_ds
  have hcard := card_range_filter_pos (dLst s)
  have hlen_d : (dLst s).length = s.length / 2 := by simp [dLst]
  have hsub : M ≤ ((Finset.range (dLst s).length).filter
      (fun i => 0 < (dLst s)[i]!)).card := by
    have h1 : (Finset.range M).card ≤ ((Finset.range (dLst s).length).filter
        (fun i => 0 < (dLst s)[i]!)).card := by
      apply Finset.card_le_card
      intro j hj
      simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢
      refine ⟨by omega, ?_⟩
      rw [getElem!_pos (dLst s) j (by omega)]
      simp only [dLst, List.getElem_map, List.getElem_range]
      rw [getElem!_pos s _ (by omega), getElem!_pos s _ (by omega)]
      have hgtj := hgt j hj
      change s[j]'(by omega) < s[s.length - 1 - j]'(by omega) at hgtj
      omega
    simpa [Finset.card_range] using h1
  have hr_eq : (dCnt s).r =
      ((dLst s).filter (fun x => decide (0 < x))).length := hf.symm
  omega

private theorem sortedOfCounts_getElem_lt_of_lt_prefL (c : Fin 10 → ℕ) (d k : ℕ) (hd : d ≤ 10)
    (hk : k < (sCnt c).length) (hlt : k < pL c d) :
    (sCnt c)[k]'hk < d := by
  have hfind : ∃ u < d, pL c u ≤ k ∧ k < pL c (u + 1) := by
    clear hk
    induction d with
    | zero => change k < 0 at hlt; omega
    | succ m ih =>
      by_cases hm : k < pL c m
      · rcases ih (by omega) hm with ⟨u, hu, h1, h2⟩
        exact ⟨u, by omega, h1, h2⟩
      · exact ⟨m, by omega, by omega, hlt⟩
  rcases hfind with ⟨u, hu, h1, h2⟩
  have hget := sortedOfCounts_getElem_of_prefL c u (by omega) k hk h1 h2
  omega

private theorem sortedOfCounts_getElem_ge_of_lt_suffR (c : Fin 10 → ℕ) (d i : ℕ) (hd : d ≤ 10)
    (hi : (sCnt c).length - 1 - i < (sCnt c).length)
    (hi2 : i < sR c d) :
    d ≤ (sCnt c)[(sCnt c).length - 1 - i]'hi := by
  have hslen : (sCnt c).length = pL c 10 := by
    unfold sCnt pL; simp only [List.length_append, List.length_replicate]
  have hsuff : sR c d = pL c 10 - pL c d := rfl
  have hge : pL c d ≤ (sCnt c).length - 1 - i := by omega
  have hfind : ∃ u < 10, pL c u ≤ (sCnt c).length - 1 - i ∧
      (sCnt c).length - 1 - i < pL c (u + 1) := by
    have hk_lt : (sCnt c).length - 1 - i < pL c 10 := by omega
    have haux : ∀ m ≤ 10, (sCnt c).length - 1 - i < pL c m →
        ∃ u < m, pL c u ≤ (sCnt c).length - 1 - i ∧
          (sCnt c).length - 1 - i < pL c (u + 1) := by
      intro m hm hltm
      induction m with
      | zero => change (sCnt c).length - 1 - i < 0 at hltm; omega
      | succ n ih =>
        by_cases hn : (sCnt c).length - 1 - i < pL c n
        · rcases ih (by omega) hn with ⟨u, hu, h1, h2⟩; exact ⟨u, by omega, h1, h2⟩
        · exact ⟨n, by omega, by omega, hltm⟩
    exact haux 10 (le_refl 10) hk_lt
  rcases hfind with ⟨u, hu, h1, h2⟩
  have hget := sortedOfCounts_getElem_of_prefL c u hu _ hi h1 h2
  by_contra hlt
  have hu_lt : u < d := by omega
  have hmono := pL_m c (show u + 1 ≤ d by omega) hd
  omega

private theorem nT_lo4 {p : DC}
    (hr : 1 ≤ p.r) (hm : 2 ≤ p.m9) (hm_eq : p.nextT.m9 = p.m9) (hhi : 6 ≤ p.hi) :
    p.lo ≤ 4 := by
  by_contra hgt
  by_cases h5 : p.lo = 5
  · have := (nextT_m9_bound hr).2.1 ⟨h5, by omega⟩
    have := this.2.2 hm; omega
  · have hlo6 : 6 ≤ p.lo := by omega
    have hlo_le : p.lo ≤ 9 := le_trans (hi_ge_lo hr) (hi9 (p := p))
    have hps := psDC hr
    dsimp only at hps
    rcases hps with ⟨_, _, _, _, _, hL5, hL10, _, hR9, hR8, hR7, hR6, hR5⟩
    have hsumr : p.c9 + p.A8 + p.A7 + p.A6 + p.A5 = p.r := by
      unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
    have hz_lo := c0_lo (p := p)
    have hA5_0 : p.A5 = 0 := by
      unfold DC.A5; have := hz_lo.2.2.2.1 (by omega); have := hz_lo.2.2.2.2.1 (by omega); omega
    have hL5_eq : pL p.dC 5 = p.r := by clear * - hL5 hhi hlo6; split_ifs at hL5 <;> omega
    have hR5_eq : sR p.dC 5 = p.r + p.m9 := by clear * - hR5 hhi hlo6; split_ifs at hR5 <;> omega
    have hlo_vals : pL p.dC (p.lo - 1) = p.r ∧ pL p.dC p.lo = p.r + 1 ∧
        p.r + 1 ≤ sR p.dC p.lo := by
      have hA6_0 : p.lo ≥ 7 → p.A6 = 0 := fun h => by
        unfold DC.A6; have := hz_lo.2.2.1 (by omega); have := hz_lo.2.2.2.2.2.1 (by omega); omega
      have hA7_0 : p.lo ≥ 8 → p.A7 = 0 := fun h => by
        unfold DC.A7; have := hz_lo.2.1 (by omega); have := hz_lo.2.2.2.2.2.2.1 (by omega); omega
      have hA8_0 : p.lo ≥ 9 → p.A8 = 0 := fun h => by
        unfold DC.A8; have := hz_lo.1 (by omega); have := hz_lo.2.2.2.2.2.2.2 (by omega); omega
      have hR_eq : ∀ d ≤ 10, pL p.dC d + sR p.dC d = pL p.dC 10 := fun d hd => by
        have h1 : sR p.dC d = pL p.dC 10 - pL p.dC d := rfl
        have h2 := pL_m p.dC hd (le_refl 10); omega
      have hcases : p.lo = 6 ∨ p.lo = 7 ∨ p.lo = 8 ∨ p.lo = 9 := by omega
      rcases hcases with hl | hl | hl | hl
      · have hR6' : sR p.dC 6 = p.r + p.m9 - 1 := by
          clear * - hR6 hsumr hA5_0 hhi hl hm; split_ifs at hR6 <;> omega
        have hL6' : pL p.dC 6 = p.r + 1 := by
          have := hR_eq 6 (by decide); clear * - this hL10 hR6' hm; omega
        rw [hl]; exact ⟨by simpa using hL5_eq, hL6', by clear * - hR6' hm; omega⟩
      · have h60 := hA6_0 (by omega)
        have hR6' : sR p.dC 6 = p.r + p.m9 := by
          clear * - hR6 hsumr hA5_0 hhi hl; split_ifs at hR6 <;> omega
        have hR7' : sR p.dC 7 = p.r + p.m9 - 1 := by
          clear * - hR7 hsumr hA5_0 h60 hhi hl hm; split_ifs at hR7 <;> omega
        have hL6' : pL p.dC 6 = p.r := by
          have := hR_eq 6 (by decide); clear * - this hL10 hR6'; omega
        have hL7' : pL p.dC 7 = p.r + 1 := by
          have := hR_eq 7 (by decide); clear * - this hL10 hR7' hm; omega
        rw [hl]; exact ⟨hL6', hL7', by clear * - hR7' hm; omega⟩
      · have h60 := hA6_0 (by omega); have h70 := hA7_0 (by omega)
        have hR7' : sR p.dC 7 = p.r + p.m9 := by
          clear * - hR7 hsumr hA5_0 h60 hhi hl; split_ifs at hR7 <;> omega
        have hR8' : sR p.dC 8 = p.r + p.m9 - 1 := by
          clear * - hR8 hsumr hA5_0 h60 h70 hhi hl hm; split_ifs at hR8 <;> omega
        have hL7' : pL p.dC 7 = p.r := by
          have := hR_eq 7 (by decide); clear * - this hL10 hR7'; omega
        have hL8' : pL p.dC 8 = p.r + 1 := by
          have := hR_eq 8 (by decide); clear * - this hL10 hR8' hm; omega
        rw [hl]; exact ⟨hL7', hL8', by clear * - hR8' hm; omega⟩
      · have h60 := hA6_0 (by omega); have h70 := hA7_0 (by omega); have h80 := hA8_0 (by omega)
        have hR8' : sR p.dC 8 = p.r + p.m9 := by
          clear * - hR8 hsumr hA5_0 h60 h70 hhi hl; split_ifs at hR8 <;> omega
        have hR9' : sR p.dC 9 = p.r + p.m9 - 1 := by
          clear * - hR9 hsumr hA5_0 h60 h70 h80 hhi hl hm; split_ifs at hR9 <;> omega
        have hL8' : pL p.dC 8 = p.r := by
          have := hR_eq 8 (by decide); clear * - this hL10 hR8'; omega
        have hL9' : pL p.dC 9 = p.r + 1 := by
          have := hR_eq 9 (by decide); clear * - this hL10 hR9' hm; omega
        rw [hl]; exact ⟨hL8', hL9', by clear * - hR9' hm; omega⟩
    have hslen : (sCnt p.dC).length = pL p.dC 10 := by
      unfold sCnt pL; simp only [List.length_append, List.length_replicate]
    have hr_ge : p.r + 1 ≤ p.nextT.r := by
      rw [p.nT_nC hr]
      apply nextFromCounts_r_ge_of_gt (by omega)
      intro i hi
      by_cases hir : i < p.r
      · have h1 := sortedOfCounts_getElem_lt_of_lt_prefL p.dC 5 i (by decide)
          (by clear * - hi hL10 hm hslen; omega) (by clear * - hir hL5_eq; omega)
        have h2 := sortedOfCounts_getElem_ge_of_lt_suffR p.dC 5 i (by decide)
          (by clear * - hi hL10 hm hslen; omega) (by clear * - hir hR5_eq; omega)
        omega
      · have hir' : i = p.r := by omega
        subst hir'
        have h1 := sortedOfCounts_getElem_of_prefL p.dC (p.lo - 1) (by clear * - hlo6 hlo_le; omega) p.r
          (by clear * - hi hL10 hm hslen; omega) (by clear * - hlo_vals; omega)
          (by rw [show p.lo - 1 + 1 = p.lo by clear * - hlo6; omega]; clear * - hlo_vals; omega)
        have h2 := sortedOfCounts_getElem_ge_of_lt_suffR p.dC p.lo p.r (by clear * - hlo_le; omega)
          (by clear * - hi hL10 hm hslen; omega) (by clear * - hlo_vals; omega)
        omega
    have hlen := nT_len hr
    unfold DC.len at hlen; omega

private theorem nT_A5_0D {p : DC}
    (hr : 1 ≤ p.r) (hm : 2 ≤ p.m9) (hm_eq : p.nextT.m9 = p.m9) (hhi : 6 ≤ p.hi) (hlo : p.lo ≤ 4) :
    p.A5 = 0 ∨ p.m9 ≤ p.A5 := by
  by_contra hnot
  have h1 : 1 ≤ p.A5 := by omega
  have h2 : p.A5 < p.m9 := by omega
  have hps := psDC hr
  dsimp only at hps
  rcases hps with ⟨_, _, _, _, _, hL5, hL10, _, _, _, _, hR6, hR5⟩
  have hsumr : p.c9 + p.A8 + p.A7 + p.A6 + p.A5 = p.r := by
    unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hL5_eq : pL p.dC 5 = p.r := by clear * - hL5 hhi hlo; split_ifs at hL5 <;> omega
  have hR5_eq : sR p.dC 5 = p.r + p.m9 := by clear * - hR5 hhi hlo; split_ifs at hR5 <;> omega
  have hR6_eq : sR p.dC 6 = p.r - p.A5 + p.m9 := by
    clear * - hR6 hsumr hhi hlo; split_ifs at hR6 <;> omega
  have hL6_eq : pL p.dC 6 = p.r + p.A5 := by
    have : sR p.dC 6 = pL p.dC 10 - pL p.dC 6 := rfl
    have := pL_m p.dC (by decide : 6 ≤ 10) (le_refl 10); omega
  have hslen : (sCnt p.dC).length = pL p.dC 10 := by
    unfold sCnt pL; simp only [List.length_append, List.length_replicate]
  have hr_ge : p.r + 1 ≤ p.nextT.r := by
    rw [p.nT_nC hr]
    apply nextFromCounts_r_ge_of_gt (by omega)
    intro i hi
    by_cases hir : i < p.r
    · have ha := sortedOfCounts_getElem_lt_of_lt_prefL p.dC 5 i (by decide) (by omega) (by omega)
      have hb := sortedOfCounts_getElem_ge_of_lt_suffR p.dC 5 i (by decide) (by omega) (by omega)
      omega
    · have hir' : i = p.r := by omega
      subst hir'
      have ha := sortedOfCounts_getElem_of_prefL p.dC 5 (by decide) p.r (by omega) (by omega)
        (by rw [show (5 : ℕ) + 1 = 6 from rfl]; clear * - hL6_eq h1; omega)
      have hb := sortedOfCounts_getElem_ge_of_lt_suffR p.dC 6 p.r (by decide) (by omega) (by omega)
      omega
  have hlen := nT_len hr
  unfold DC.len at hlen; omega

private theorem nextFromCounts_r_ge_of_pairOv {c : Fin 10 → ℕ} {r m a b : ℕ}
    (hL5 : pL c 5 = r) (hR5 : sR c 5 = r + m) (hL10 : pL c 10 = 2 * r + m)
    (hba : a < b) (hb9 : b ≤ 9) (hLa : r ≤ pL c a) (hpos : 1 ≤ pOv c a b) :
    r + 1 ≤ (nCnt c).r := by
  unfold pOv ov at hpos
  set i0 := max (pL c a) (sR c (b + 1))
  have hi0_ge : r ≤ i0 := by omega
  have hi0_lt : i0 < pL c 10 / 2 := by omega
  have hhalf : r ≤ pL c 10 / 2 := by omega
  rw [← diffCountOfSorted_sortedOfCounts c]
  set s := sCnt c
  have hslen : s.length = pL c 10 := by
    unfold s sCnt pL; simp only [List.length_append, List.length_replicate]
  have hslen' : (sCnt c).length = pL c 10 := hslen
  have hlt_ds : ∀ x ∈ dLst s, x ≤ 9 := by
    intro x hx; rw [List.mem_iff_getElem] at hx; rcases hx with ⟨j, hj, rfl⟩
    simp only [dLst, List.getElem_map, List.getElem_range]
    have hj2 : s.length - 1 - j < s.length := by simp [dLst] at hj; omega
    rw [getElem!_pos s _ hj2]
    have hle : s[s.length - 1 - j]'hj2 ≤ 9 := sortedOfCounts_getElem_le_nine c hj2
    omega
  have hf := filter_pos_length_eq_sum_count (dLst s) hlt_ds
  have hcard := card_range_filter_pos (dLst s)
  have hlen_d : (dLst s).length = s.length / 2 := by simp [dLst]
  have hsub : (insert i0 (Finset.range r)).card ≤ ((Finset.range (dLst s).length).filter
      (fun j => 0 < (dLst s)[j]!)).card := by
    apply Finset.card_le_card; intro j hj
    simp only [Finset.mem_insert, Finset.mem_range, Finset.mem_filter] at hj ⊢
    refine ⟨by omega, ?_⟩
    rw [getElem!_pos (dLst s) j (by omega)]
    simp only [dLst, List.getElem_map, List.getElem_range]
    rw [getElem!_pos s _ (by omega), getElem!_pos s _ (by omega)]
    rcases hj with rfl | hjr
    · have h1 := sortedOfCounts_getElem_of_prefL c a (by omega) i0 (by omega) (by omega) (by omega)
      have h2 := sortedOfCounts_getElem_ge_of_lt_suffR c b i0 (by omega) (by omega) (by omega)
      change s[i0]'(by omega) = a at h1
      change b ≤ s[s.length - 1 - i0]'(by omega) at h2
      omega
    · have h1 := sortedOfCounts_getElem_lt_of_lt_prefL c 5 j (by decide) (by omega) (by omega)
      have h2 := sortedOfCounts_getElem_ge_of_lt_suffR c 5 j (by decide) (by omega) (by omega)
      change s[j]'(by omega) < 5 at h1
      change 5 ≤ s[s.length - 1 - j]'(by omega) at h2
      omega
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_range] at hsub
  have hr_eq : (dCnt s).r = ((dLst s).filter (fun x => decide (0 < x))).length := hf.symm
  omega

private theorem pOv0_r {p : DC}
    (hr : 1 ≤ p.r) (hm_eq : p.nextT.m9 = p.m9) (hhi : 6 ≤ p.hi) (hlo : p.lo ≤ 4)
    (a b : ℕ) (hba : a < b) (hb9 : b ≤ 9) (hLa : p.r ≤ pL p.dC a) :
    pOv p.dC a b = 0 := by
  have hps := psDC hr
  dsimp only at hps
  rcases hps with ⟨_, _, _, _, _, hL5, hL10, _, _, _, _, _, hR5⟩
  have hL5' : pL p.dC 5 = p.r := by clear * - hL5 hhi hlo; split_ifs at hL5 <;> omega
  have hR5' : sR p.dC 5 = p.r + p.m9 := by clear * - hR5 hhi hlo; split_ifs at hR5 <;> omega
  by_contra hne
  have hr_ge : p.r + 1 ≤ p.nextT.r := by
    rw [p.nT_nC hr]
    exact nextFromCounts_r_ge_of_pairOv hL5' hR5' hL10 hba hb9 hLa (by omega)
  have hlen := nT_len hr; unfold DC.len at hlen; clear * - hr_ge hlen hm_eq; omega

private theorem nD2_eqs {p : DC}
    (hr : 1 ≤ p.r) (hm : 2 ≤ p.m9) (hm_eq : p.nextT.m9 = p.m9) (hhi : 6 ≤ p.hi) (hlo : p.lo ≤ 4) :
    let q := p.nextT
    let c := p.dC
    let L1 := pL c 1; let L2 := pL c 2; let L3 := pL c 3; let L4 := pL c 4
    let R9 := sR c 9; let R8 := sR c 8; let R7 := sR c 7; let R6 := sR c 6
    (L1 : ℤ) = p.c9 + (if p.lo = 1 then 1 else 0) - (if p.hi = 9 then 1 else 0) ∧
    (L2 : ℤ) = p.c9 + p.A8 + (if p.lo = 2 then 1 else 0) - (if p.hi = 8 then 1 else 0) ∧
    (L3 : ℤ) = p.c9 + p.A8 + p.A7 + (if p.lo = 3 then 1 else 0) - (if p.hi = 7 then 1 else 0) ∧
    (L4 : ℤ) = p.c9 + p.A8 + p.A7 + p.A6 + (if p.lo = 4 then 1 else 0) - (if p.hi = 6 then 1 else 0) ∧
    R9 = p.c9 + p.m9 ∧ R8 = p.c9 + p.A8 + p.m9 ∧ R7 = p.c9 + p.A8 + p.A7 + p.m9 ∧
    R6 = p.c9 + p.A8 + p.A7 + p.A6 + p.m9 ∧
    q.c9 = L1 ∧
    q.c8 = min L2 (min R9 p.r) - L1 ∧
    q.c7 = ov L1 (min L2 p.r) R9 (min R8 p.r) + ov L2 (min L3 p.r) 0 (min R9 p.r) ∧
    q.c2 = ov L4 p.r R7 (min R6 p.r) ∧
    q.c1 = p.A5 - p.m9 ∧
    q.A5 = ov L2 (min L3 p.r) R8 (min R7 p.r) + ov L3 (min L4 p.r) R9 (min R8 p.r) +
      ov L4 p.r 0 (min R9 p.r) + ov L3 (min L4 p.r) R8 (min R7 p.r) + ov L4 p.r R9 (min R8 p.r) := by
  have hps := psDC hr
  dsimp only at hps
  rcases hps with ⟨hL0, hL1, hL2, hL3, hL4, hL5, hL10, hR10, hR9, hR8, hR7, hR6, hR5⟩
  have hsumr : p.c9 + p.A8 + p.A7 + p.A6 + p.A5 = p.r := by
    unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hL1' : (pL p.dC 1 : ℤ) = p.c9 + (if p.lo = 1 then 1 else 0) - (if p.hi = 9 then 1 else 0) := by
    clear * - hL1 hhi hlo; split_ifs at hL1 ⊢ <;> omega
  have hL2' : (pL p.dC 2 : ℤ) = p.c9 + p.A8 + (if p.lo = 2 then 1 else 0) - (if p.hi = 8 then 1 else 0) := by
    clear * - hL2 hhi hlo; split_ifs at hL2 ⊢ <;> omega
  have hL3' : (pL p.dC 3 : ℤ) = p.c9 + p.A8 + p.A7 + (if p.lo = 3 then 1 else 0) - (if p.hi = 7 then 1 else 0) := by
    clear * - hL3 hhi hlo; split_ifs at hL3 ⊢ <;> omega
  have hL4' : (pL p.dC 4 : ℤ) = p.c9 + p.A8 + p.A7 + p.A6 + (if p.lo = 4 then 1 else 0) - (if p.hi = 6 then 1 else 0) := by
    clear * - hL4 hhi hlo; split_ifs at hL4 ⊢ <;> omega
  have hL5' : pL p.dC 5 = p.r := by clear * - hL5 hhi hlo; split_ifs at hL5 <;> omega
  have hR9' : sR p.dC 9 = p.c9 + p.m9 := by clear * - hR9 hhi hlo; split_ifs at hR9 <;> omega
  have hR8' : sR p.dC 8 = p.c9 + p.A8 + p.m9 := by clear * - hR8 hhi hlo; split_ifs at hR8 <;> omega
  have hR7' : sR p.dC 7 = p.c9 + p.A8 + p.A7 + p.m9 := by clear * - hR7 hhi hlo; split_ifs at hR7 <;> omega
  have hR6' : sR p.dC 6 = p.c9 + p.A8 + p.A7 + p.A6 + p.m9 := by clear * - hR6 hhi hlo; split_ifs at hR6 <;> omega
  have hR5' : sR p.dC 5 = p.r + p.m9 := by clear * - hR5 hhi hlo; split_ifs at hR5 <;> omega
  have hLR : pL p.dC 1 ≤ sR p.dC 9 ∧ pL p.dC 2 ≤ sR p.dC 8 ∧
      pL p.dC 3 ≤ sR p.dC 7 ∧ pL p.dC 4 ≤ sR p.dC 6 :=
    ⟨by clear * - hL1' hR9' hm; omega, by clear * - hL2' hR8' hm; omega,
     by clear * - hL3' hR7' hm; omega, by clear * - hL4' hR6' hm; omega⟩
  have hLmono : pL p.dC 1 ≤ pL p.dC 2 ∧ pL p.dC 2 ≤ pL p.dC 3 ∧
      pL p.dC 3 ≤ pL p.dC 4 ∧ pL p.dC 4 ≤ pL p.dC 5 :=
    ⟨pL_m _ (by decide) (by decide), pL_m _ (by decide) (by decide),
     pL_m _ (by decide) (by decide), pL_m _ (by decide) (by decide)⟩
  have hhalf : p.r ≤ pL p.dC 10 / 2 := by clear * - hL10; omega
  have hhi0' (a b : ℕ) (ha : 5 ≤ a) (hba : a < b) (hb9 : b ≤ 9) : pOv p.dC a b = 0 :=
    pOv0_r hr hm_eq hhi hlo a b hba hb9 (by rw [← hL5']; exact pL_m _ ha (by omega))
  have hlo0 (a b : ℕ) (hb : b ≤ 4) : pOv p.dC a b = 0 :=
    pOv0_h (by have := sR_a p.dC (show b + 1 ≤ 5 by omega) (by omega); clear * - this hR5' hL10; omega)
  have hclip (a b : ℕ) (ha : a ≤ 4) : pOv p.dC a b =
      ov (pL p.dC a) (min (pL p.dC (a + 1)) p.r)
        (sR p.dC (b + 1)) (min (sR p.dC b) p.r) := by
    unfold pOv ov
    have hLa : pL p.dC (a + 1) ≤ p.r := by rw [← hL5']; exact pL_m _ (by omega) (by decide)
    clear * - hLa hhalf; omega
  have hzero_ab (a b : ℕ) (ha : a ≤ 4) (hb : 5 ≤ b) (hab : a + b ≤ 8) : pOv p.dC a b = 0 := by
    apply pairOv_zero_of_pref_le_suff
    have h1 : pL p.dC (a + 1) ≤ pL p.dC (9 - b) := pL_m _ (by omega) (by omega)
    have h2 : pL p.dC (9 - b) ≤ sR p.dC (b + 1) := by
      have : b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> (simp only [Nat.reduceSub, Nat.reduceAdd]; clear * - hLR; omega)
    exact le_trans h1 h2
  have hnext := p.nT_nC hr
  refine ⟨hL1', hL2', hL3', hL4', hR9', hR8', hR7', hR6', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnext]; unfold nCnt; dsimp only
    rw [hclip 0 9 (by decide), hL0, hR10]; simp only [Nat.reduceAdd]; unfold ov; clear * - hLmono hL5' hLR; omega
  · rw [hnext]; unfold nCnt; dsimp only
    rw [hzero_ab 0 8 (by decide) (by decide) (by decide), Nat.zero_add, hclip 1 9 (by decide), hR10]
    simp only [Nat.reduceAdd]; unfold ov; clear * - hLR hLmono hL5'; omega
  · rw [hnext]; unfold nCnt; dsimp only
    rw [hzero_ab 0 7 (by decide) (by decide) (by decide), Nat.zero_add,
      hclip 1 8 (by decide), hclip 2 9 (by decide), hR10]
  · rw [hnext]; unfold nCnt; dsimp only
    rw [hlo0 0 2 (by decide), hlo0 1 3 (by decide), hlo0 2 4 (by decide),
      hzero_ab 3 5 (by decide) (by decide) (by decide),
      hhi0' 5 7 (by decide) (by decide) (by decide), hhi0' 6 8 (by decide) (by decide) (by decide),
      hhi0' 7 9 (by decide) (by decide) (by decide), hclip 4 6 (by decide), hL5']
    simp only [Nat.zero_add, Nat.add_zero, min_self]
  · rw [hnext]; unfold nCnt; dsimp only
    rw [hlo0 0 1 (by decide), hlo0 1 2 (by decide), hlo0 2 3 (by decide), hlo0 3 4 (by decide),
      hhi0' 5 6 (by decide) (by decide) (by decide), hhi0' 6 7 (by decide) (by decide) (by decide),
      hhi0' 7 8 (by decide) (by decide) (by decide), hhi0' 8 9 (by decide) (by decide) (by decide),
      hclip 4 5 (by decide)]; simp only [Nat.reduceAdd]; rw [hL5', hR5']
    simp only [Nat.zero_add, Nat.add_zero]
    unfold ov; clear * - hL4' hR6' hR5' hsumr hm hLmono hL5'; split_ifs at hL4' <;> omega
  · unfold DC.A5; rw [hnext]; unfold nCnt; dsimp only
    rw [hzero_ab 0 5 (by decide) (by decide) (by decide), hzero_ab 1 6 (by decide) (by decide) (by decide),
      hlo0 0 4 (by decide), hzero_ab 1 5 (by decide) (by decide) (by decide),
      hzero_ab 2 6 (by decide) (by decide) (by decide), hhi0' 5 9 (by decide) (by decide) (by decide),
      hclip 2 7 (by decide), hclip 3 8 (by decide), hclip 4 9 (by decide),
      hclip 3 7 (by decide), hclip 4 8 (by decide), hR10, hL5']
    simp only [Nat.reduceAdd, Nat.zero_add, Nat.add_zero, min_self]; ring

private theorem nD2_lin {p : DC}
    (hr : 1 ≤ p.r) (hm : 2 ≤ p.m9) (hm_eq : p.nextT.m9 = p.m9) (hhi : 6 ≤ p.hi) (hlo : p.lo ≤ 4) :
    (pL p.dC 1 : ℤ) = p.c9 + (if p.lo = 1 then 1 else 0) - (if p.hi = 9 then 1 else 0) ∧
    (pL p.dC 2 : ℤ) = p.c9 + p.A8 + (if p.lo = 2 then 1 else 0) - (if p.hi = 8 then 1 else 0) ∧
    (pL p.dC 3 : ℤ) = p.c9 + p.A8 + p.A7 + (if p.lo = 3 then 1 else 0) - (if p.hi = 7 then 1 else 0) ∧
    (pL p.dC 4 : ℤ) = p.c9 + p.A8 + p.A7 + p.A6 + (if p.lo = 4 then 1 else 0) - (if p.hi = 6 then 1 else 0) ∧
    sR p.dC 9 = p.c9 + p.m9 ∧
    sR p.dC 8 = p.c9 + p.A8 + p.m9 ∧
    sR p.dC 7 = p.c9 + p.A8 + p.A7 + p.m9 ∧
    sR p.dC 6 = p.c9 + p.A8 + p.A7 + p.A6 + p.m9 ∧
    p.nextT.c9 = pL p.dC 1 ∧
    p.nextT.c8 = min (pL p.dC 2) (min (sR p.dC 9) p.r) - pL p.dC 1 ∧
    p.nextT.c1 = p.A5 - p.m9 := by
  have he := nD2_eqs hr hm hm_eq hhi hlo
  exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1, he.2.2.2.2.2.2.1,
    he.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

private theorem nD2_c9 {p : DC}
    (hr : 1 ≤ p.r) (hm : 2 ≤ p.m9) (hm_eq : p.nextT.m9 = p.m9) (hhi : 6 ≤ p.hi) (hlo : p.lo ≤ 4) :
    (p.nextT.c9 : ℤ) = p.c9 + (if p.lo = 1 then 1 else 0) - (if p.hi = 9 then 1 else 0) := by
  have hl := nD2_lin hr hm hm_eq hhi hlo
  have h1 := hl.1; have h9 := hl.2.2.2.2.2.2.2.2.1
  clear * - h1 h9; omega

private theorem nD2_c7 {p : DC}
    (hr : 1 ≤ p.r) (hm : 2 ≤ p.m9) (hm_eq : p.nextT.m9 = p.m9) (hhi : 6 ≤ p.hi) (hlo : p.lo ≤ 4) :
    p.nextT.c7 =
      (min (pL p.dC 2) (sR p.dC 8) - max (pL p.dC 1) (sR p.dC 9)) +
      (min (pL p.dC 3) (sR p.dC 9) - pL p.dC 2) := by
  have h7 := (nD2_eqs hr hm hm_eq hhi hlo).2.2.2.2.2.2.2.2.2.2.1
  have hL5 : pL p.dC 5 = p.r := by
    have := (psDC hr).2.2.2.2.2.1; clear * - this hhi hlo; split_ifs at this <;> omega
  have hL2r : pL p.dC 2 ≤ p.r := by rw [← hL5]; exact pL_m _ (by decide) (by decide)
  have hL3r : pL p.dC 3 ≤ p.r := by rw [← hL5]; exact pL_m _ (by decide) (by decide)
  rw [h7]; unfold ov; clear * - hL2r hL3r; omega

private theorem nD2_c2 {p : DC}
    (hr : 1 ≤ p.r) (hm : 2 ≤ p.m9) (hm_eq : p.nextT.m9 = p.m9) (hhi : 6 ≤ p.hi) (hlo : p.lo ≤ 4) :
    p.nextT.c2 = min (sR p.dC 6) p.r - max (pL p.dC 4) (sR p.dC 7) := by
  have h2 := (nD2_eqs hr hm hm_eq hhi hlo).2.2.2.2.2.2.2.2.2.2.2.1
  rw [h2]; unfold ov; clear * -; omega

private theorem nD2_A5 {p : DC}
    (hr : 1 ≤ p.r) (hm : 2 ≤ p.m9) (hm_eq : p.nextT.m9 = p.m9) (hhi : 6 ≤ p.hi) (hlo : p.lo ≤ 4) :
    p.nextT.A5 =
      (min (pL p.dC 4) (sR p.dC 7) - max (pL p.dC 2) (sR p.dC 8)) +
      (min (sR p.dC 8) p.r - max (pL p.dC 3) (sR p.dC 9)) +
      (min (sR p.dC 9) p.r - pL p.dC 4) := by
  have h5 := (nD2_eqs hr hm hm_eq hhi hlo).2.2.2.2.2.2.2.2.2.2.2.2.2
  have hL23 : pL p.dC 2 ≤ pL p.dC 3 := pL_m _ (by decide) (by decide)
  have hL34 : pL p.dC 3 ≤ pL p.dC 4 := pL_m _ (by decide) (by decide)
  have hL4r : pL p.dC 4 ≤ p.r := by
    have hL5 : pL p.dC 5 = p.r := by
      have := (psDC hr).2.2.2.2.2.1; clear * - this hhi hlo; split_ifs at this <;> omega
    rw [← hL5]; exact pL_m _ (by decide) (by decide)
  rw [h5]; unfold ov
  have h1 : (min (min (pL p.dC 3) p.r) (min (sR p.dC 7) p.r) -
      max (pL p.dC 2) (sR p.dC 8)) +
      (min (min (pL p.dC 4) p.r) (min (sR p.dC 7) p.r) -
      max (pL p.dC 3) (sR p.dC 8)) =
      min (pL p.dC 4) (sR p.dC 7) -
      max (pL p.dC 2) (sR p.dC 8) := by
    clear * - hL23 hL34 hL4r; omega
  have h2 : (min (min (pL p.dC 4) p.r) (min (sR p.dC 8) p.r) -
      max (pL p.dC 3) (sR p.dC 9)) +
      (min p.r (min (sR p.dC 8) p.r) -
      max (pL p.dC 4) (sR p.dC 9)) =
      min (sR p.dC 8) p.r -
      max (pL p.dC 3) (sR p.dC 9) := by
    clear * - hL34 hL4r; omega
  have h3 : min p.r (min (sR p.dC 9) p.r) - max (pL p.dC 4) 0 =
      min (sR p.dC 9) p.r - pL p.dC 4 := by
    clear * - hL4r; omega
  clear * - h1 h2 h3; omega

private theorem nextT_A6_zero_hi7_false {p : DC}
    (hr : 1 ≤ p.r) (hm : 2 ≤ p.m9) (hm_eq : p.nextT.m9 = p.m9) (hm_eq2 : p.nextT.nextT.m9 = p.m9)
    (hhi_7 : p.hi = 7) (hlo_2 : p.lo = 2) (hA5 : p.A5 = 0) (hA6_0 : p.A6 = 0) (hA8_0 : p.A8 = 0)
    (hc9 : p.c9 = 0) (hc9' : p.nextT.c9 = 0) (hc13 : p.nextT.c1 = 0 ∧ p.nextT.c2 = 0 ∧ p.nextT.c3 = 0)
    (hc4_pos : 1 ≤ p.nextT.c4) (hA5'_le : p.nextT.A5 ≤ p.m9)
    (hA5''_or : p.nextT.nextT.A5 = 0 ∨ p.m9 ≤ p.nextT.nextT.A5) : False := by
  have hsumr : p.c9 + p.A8 + p.A7 + p.A6 + p.A5 = p.r := by
    unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hlin := nD2_lin hr hm hm_eq (by omega) (by omega)
  have hA5'_pos : 1 ≤ p.nextT.A5 := by unfold DC.A5; omega
  have hr' : 1 ≤ p.nextT.r := by have := nT_len hr; unfold DC.len at this; omega
  have hlo'_4 : p.nextT.lo = 4 := by
    unfold DC.lo; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hc8'_1 : p.nextT.c8 = 1 := by
    rcases hlin with ⟨_, hL2, _, _, hR9, _, _, _, hc9_eq, hc8', _⟩
    clear * - hL2 hR9 hc8' hc9_eq hc9 hc9' hA8_0 hhi_7 hlo_2 hr hm; omega
  have hhi'_8 : p.nextT.hi = 8 := by
    unfold DC.hi; rw [if_neg (by omega), if_pos (by omega)]
  have hA5'_eq_D : p.nextT.A5 = p.m9 := by
    have h := nT_A5_0D hr' (by omega) (by omega) (by omega) (by omega)
    clear * - h hA5'_pos hA5'_le hm_eq; omega
  have hA7_2D : p.A7 = 2 * p.m9 := by
    have hA5' := nD2_A5 hr hm hm_eq (by omega) (by omega)
    rcases hlin with ⟨_, hL2, hL3, hL4, hR9, hR8, hR7, _, _, _, _⟩
    rw [hhi_7, hlo_2] at hL2 hL3 hL4
    simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL2 hL3 hL4
    have hL2n : pL p.dC 2 = 1 := by clear * - hL2 hc9 hA8_0; omega
    have hL3n : pL p.dC 3 = p.A7 - 1 := by clear * - hL3 hc9 hA8_0; omega
    have hL4n : pL p.dC 4 = p.A7 := by clear * - hL4 hc9 hA8_0 hA6_0; omega
    have hR9n : sR p.dC 9 = p.m9 := by clear * - hR9 hc9; omega
    have hR8n : sR p.dC 8 = p.m9 := by clear * - hR8 hc9 hA8_0; omega
    have hR7n : sR p.dC 7 = p.A7 + p.m9 := by clear * - hR7 hc9 hA8_0; omega
    have hrn : p.r = p.A7 := by clear * - hsumr hc9 hA8_0 hA6_0 hA5; omega
    rw [hL2n, hL3n, hL4n, hR9n, hR8n, hR7n, hrn] at hA5'
    clear * - hA5' hA5'_eq_D hm; omega
  have hA8'_1 : p.nextT.A8 = 1 := by unfold DC.A8; omega
  have hA7'_val : p.nextT.A7 = p.m9 - 1 := by
    have hc7' := nD2_c7 hr hm hm_eq (by omega) (by omega)
    have hdef : p.nextT.A7 = p.nextT.c7 + p.nextT.c2 := rfl
    rcases hlin with ⟨hL1, hL2, hL3, _, hR9, hR8, _, _, _, _, _⟩
    rw [hhi_7, hlo_2] at hL1 hL2 hL3
    simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL1 hL2 hL3
    have hL1n : pL p.dC 1 = 0 := by clear * - hL1 hc9; omega
    have hL2n : pL p.dC 2 = 1 := by clear * - hL2 hc9 hA8_0; omega
    have hL3n : pL p.dC 3 = 2 * p.m9 - 1 := by clear * - hL3 hc9 hA8_0 hA7_2D; omega
    rw [hL1n, hL2n, hL3n, hR9, hR8] at hc7'
    clear * - hdef hc7' hc13 hc9 hA8_0 hm; omega
  have hA6'_0 : p.nextT.A6 = 0 := by
    have hr_eq : p.nextT.r = p.r := by have := nT_len hr; unfold DC.len at this; omega
    have hsumr' : p.nextT.c9 + p.nextT.A8 + p.nextT.A7 + p.nextT.A6 + p.nextT.A5 = p.nextT.r := by
      unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
    clear * - hsumr hsumr' hr_eq hc9 hc9' hA8_0 hA7_2D hA6_0 hA5 hA8'_1 hA7'_val hA5'_eq_D hm; omega
  have hA5''_1 : p.nextT.nextT.A5 = 1 := by
    have hA5'' := nD2_A5 hr' (by omega) (by omega) (by omega) (by omega)
    have hlin2 := nD2_lin hr' (by omega) (by omega) (by omega) (by omega)
    rcases hlin2 with ⟨_, hL2, hL3, hL4, hR9, hR8, hR7, _, _, _, _⟩
    rw [hhi'_8, hlo'_4] at hL2 hL3 hL4
    simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL2 hL3 hL4
    have hsumr' : p.nextT.c9 + p.nextT.A8 + p.nextT.A7 + p.nextT.A6 + p.nextT.A5 = p.nextT.r := by
      unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
    have hL2n : pL p.nextT.dC 2 = 0 := by clear * - hL2 hc9' hA8'_1; omega
    have hL3n : pL p.nextT.dC 3 = p.m9 := by clear * - hL3 hc9' hA8'_1 hA7'_val hm; omega
    have hL4n : pL p.nextT.dC 4 = p.m9 + 1 := by clear * - hL4 hc9' hA8'_1 hA7'_val hA6'_0 hm; omega
    have hR9n : sR p.nextT.dC 9 = p.m9 := by clear * - hR9 hc9' hm_eq; omega
    have hR8n : sR p.nextT.dC 8 = p.m9 + 1 := by clear * - hR8 hc9' hA8'_1 hm_eq; omega
    have hR7n : sR p.nextT.dC 7 = 2 * p.m9 := by clear * - hR7 hc9' hA8'_1 hA7'_val hm_eq hm; omega
    have hrn : p.nextT.r = 2 * p.m9 := by clear * - hsumr' hc9' hA8'_1 hA7'_val hA6'_0 hA5'_eq_D hm; omega
    rw [hL2n, hL3n, hL4n, hR9n, hR8n, hR7n, hrn] at hA5''
    clear * - hA5'' hm; omega
  clear * - hA5''_1 hA5''_or hm; omega

private theorem nextT_A6_zero_imp_false {p : DC}
    (hr : 1 ≤ p.r) (hm : 2 ≤ p.m9) (hm_eq : p.nextT.m9 = p.m9) (hm_eq2 : p.nextT.nextT.m9 = p.m9)
    (hhi : 6 ≤ p.hi) (hlo : p.lo ≤ 4) (hlo' : p.nextT.lo ≤ 4) (hA5 : p.A5 = 0)
    (hc9 : p.c9 = 0) (hc9' : p.nextT.c9 = 0) (hA5'_le : p.nextT.A5 ≤ p.m9)
    (hA5''_or : p.nextT.nextT.A5 = 0 ∨ p.m9 ≤ p.nextT.nextT.A5) (hA6_0 : p.A6 = 0) : False := by
  have hps := psDC hr
  dsimp only at hps
  rcases hps with ⟨_, _, _, hL3, hL4, _, hL10, _, _, _, hR7, _, _⟩
  have hsumr : p.c9 + p.A8 + p.A7 + p.A6 + p.A5 = p.r := by
    unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hR7_eq : sR p.dC 7 = p.r - p.A6 + p.m9 := by clear * - hR7 hsumr hA5 hhi hlo; split_ifs at hR7 <;> omega
  have hc6_0 : p.c6 = 0 := by unfold DC.A6 at hA6_0; omega
  have hc3_0 : p.c3 = 0 := by unfold DC.A6 at hA6_0; omega
  have hc4_0 : p.c4 = 0 := by unfold DC.A5 at hA5; omega
  have hhi_ne6 : p.hi ≠ 6 := fun h => by have := (c_hi hr).2.2.2.1 h; omega
  have hlo_ne3 : p.lo ≠ 3 := fun h => by have := (c_lo hr).2.2.2.2.2.2.1 h; omega
  have hlo_ne4 : p.lo ≠ 4 := fun h => by have := (c_lo hr).2.2.2.2.2.1 h; omega
  have hL4_eq : pL p.dC 4 = p.r := by
    clear * - hL4 hsumr hA5 hA6_0 hhi_ne6 hlo_ne4; split_ifs at hL4 <;> omega
  have hpair3 : ∀ a b, a < b → b - a ≤ 3 → b ≤ 9 → pOv p.dC a b = 0 := by
    intro a b hab hba hb
    by_cases ha4 : 4 ≤ a
    · exact pOv0_r hr hm_eq hhi hlo a b hab hb
        (by rw [← hL4_eq]; exact pL_m p.dC ha4 (by omega))
    · exact pOv0_h (by
        have : b + 1 ≤ 7 := by omega
        have := sR_a p.dC this (by omega)
        clear * - this hR7_eq hA6_0 hL10; omega)
  have hnext := p.nT_nC hr
  have hc13 : p.nextT.c1 = 0 ∧ p.nextT.c2 = 0 ∧ p.nextT.c3 = 0 := by
    rw [hnext]; unfold nCnt; dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [hpair3 0 1 (by decide) (by decide) (by decide), hpair3 1 2 (by decide) (by decide) (by decide),
          hpair3 2 3 (by decide) (by decide) (by decide), hpair3 3 4 (by decide) (by decide) (by decide),
          hpair3 4 5 (by decide) (by decide) (by decide), hpair3 5 6 (by decide) (by decide) (by decide),
          hpair3 6 7 (by decide) (by decide) (by decide), hpair3 7 8 (by decide) (by decide) (by decide),
          hpair3 8 9 (by decide) (by decide) (by decide)]
    · rw [hpair3 0 2 (by decide) (by decide) (by decide), hpair3 1 3 (by decide) (by decide) (by decide),
          hpair3 2 4 (by decide) (by decide) (by decide), hpair3 3 5 (by decide) (by decide) (by decide),
          hpair3 4 6 (by decide) (by decide) (by decide), hpair3 5 7 (by decide) (by decide) (by decide),
          hpair3 6 8 (by decide) (by decide) (by decide), hpair3 7 9 (by decide) (by decide) (by decide)]
    · rw [hpair3 0 3 (by decide) (by decide) (by decide), hpair3 1 4 (by decide) (by decide) (by decide),
          hpair3 2 5 (by decide) (by decide) (by decide), hpair3 3 6 (by decide) (by decide) (by decide),
          hpair3 4 7 (by decide) (by decide) (by decide), hpair3 5 8 (by decide) (by decide) (by decide),
          hpair3 6 9 (by decide) (by decide) (by decide)]
  have hc4_pos : 1 ≤ p.nextT.c4 := by
    by_contra h0
    have : 5 ≤ p.nextT.lo := by
      unfold DC.lo
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      split_ifs <;> omega
    omega
  have hhi_7 : p.hi = 7 := by
    by_contra hne7
    have hL3_eq : pL p.dC 3 = p.r := by
      clear * - hL3 hsumr hA5 hA6_0 hne7 hlo_ne3; split_ifs at hL3 <;> omega
    have hpair4 : ∀ a b, a < b → b - a = 4 → b ≤ 9 → pOv p.dC a b = 0 := by
      intro a b hab hba hb
      by_cases ha3 : 3 ≤ a
      · exact pOv0_r hr hm_eq hhi hlo a b hab hb
          (by rw [← hL3_eq]; exact pL_m p.dC ha3 (by omega))
      · exact pOv0_h (by
          have : b + 1 ≤ 7 := by omega
          have := sR_a p.dC this (by omega)
          clear * - this hR7_eq hA6_0 hL10; omega)
    have hc4_0' : p.nextT.c4 = 0 := by
      rw [hnext]; unfold nCnt; dsimp only
      rw [hpair4 0 4 (by decide) (by decide) (by decide), hpair4 1 5 (by decide) (by decide) (by decide),
          hpair4 2 6 (by decide) (by decide) (by decide), hpair4 3 7 (by decide) (by decide) (by decide),
          hpair4 4 8 (by decide) (by decide) (by decide), hpair4 5 9 (by decide) (by decide) (by decide)]
    omega
  have hlo_2 : p.lo = 2 := by
    have hlo_ge := lo1 (p := p)
    have hlin := nD2_lin hr hm hm_eq hhi hlo
    have h1 := hlin.1; have h9 := hlin.2.2.2.2.2.2.2.2.1
    clear * - h1 h9 hc9 hc9' hhi_7 hlo hlo_ge hlo_ne3 hlo_ne4; split_ifs at h1 <;> omega
  have hA8_0 : p.A8 = 0 := by
    unfold DC.A8
    have h8 := (c0_hi (p := p)).2.1 (by omega)
    have h1 := (c0_lo (p := p)).1 (by omega)
    omega
  exact nextT_A6_zero_hi7_false hr hm hm_eq hm_eq2 hhi_7 hlo_2 hA5 hA6_0 hA8_0 hc9 hc9' hc13 hc4_pos hA5'_le hA5''_or

private theorem nT_A6D {p : DC}
    (hr : 1 ≤ p.r) (hm : 2 ≤ p.m9) (hm_eq : p.nextT.m9 = p.m9) (hm_eq2 : p.nextT.nextT.m9 = p.m9)
    (hhi : 6 ≤ p.hi) (hlo : p.lo ≤ 4) (hlo' : p.nextT.lo ≤ 4) (hA5 : p.A5 = 0)
    (hc9 : p.c9 = 0) (hc9' : p.nextT.c9 = 0) (hA5'_le : p.nextT.A5 ≤ p.m9)
    (hA5''_or : p.nextT.nextT.A5 = 0 ∨ p.m9 ≤ p.nextT.nextT.A5) :
    p.m9 ≤ p.A6 := by
  by_cases hA6_0 : p.A6 = 0
  · exact False.elim (nextT_A6_zero_imp_false hr hm hm_eq hm_eq2 hhi hlo hlo' hA5 hc9 hc9' hA5'_le hA5''_or hA6_0)
  · have hps := psDC hr
    dsimp only at hps
    rcases hps with ⟨_, _, _, _, _, hL5, hL10, _, _, _, hR7, hR6, hR5⟩
    have hsumr : p.c9 + p.A8 + p.A7 + p.A6 + p.A5 = p.r := by
      unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
    have hL5_eq : pL p.dC 5 = p.r := by clear * - hL5 hhi hlo; split_ifs at hL5 <;> omega
    have hR5_eq : sR p.dC 5 = p.r + p.m9 := by clear * - hR5 hhi hlo; split_ifs at hR5 <;> omega
    have hR6_eq : sR p.dC 6 = p.r + p.m9 := by clear * - hR6 hsumr hA5 hhi hlo; split_ifs at hR6 <;> omega
    have hR7_eq : sR p.dC 7 = p.r - p.A6 + p.m9 := by clear * - hR7 hsumr hA5 hhi hlo; split_ifs at hR7 <;> omega
    have hL6_eq : pL p.dC 6 = p.r := by
      have h1 : sR p.dC 6 = pL p.dC 10 - pL p.dC 6 := rfl
      have h2 := pL_m p.dC (by decide : 6 ≤ 10) (le_refl 10)
      clear * - h1 h2 hL10 hR6_eq; omega
    have hL7_eq : pL p.dC 7 = p.r + p.A6 := by
      have h1 : sR p.dC 7 = pL p.dC 10 - pL p.dC 7 := rfl
      have h2 := pL_m p.dC (by decide : 7 ≤ 10) (le_refl 10)
      clear * - h1 h2 hL10 hR7_eq hsumr; omega
    by_contra hlt
    have hslen : (sCnt p.dC).length = pL p.dC 10 := by
      unfold sCnt pL; simp only [List.length_append, List.length_replicate]
    have hr_ge : p.r + 1 ≤ p.nextT.r := by
      rw [p.nT_nC hr]
      apply nextFromCounts_r_ge_of_gt (by clear * - hL10 hm; omega)
      intro i hi
      by_cases hir : i < p.r
      · have ha := sortedOfCounts_getElem_lt_of_lt_prefL p.dC 5 i (by decide)
          (by rw [hslen]; clear * - hi hL10 hm; omega) (by clear * - hir hL5_eq; omega)
        have hb := sortedOfCounts_getElem_ge_of_lt_suffR p.dC 5 i (by decide)
          (by rw [hslen]; clear * - hi hL10 hm; omega) (by clear * - hir hR5_eq; omega)
        clear * - ha hb; omega
      · have hir' : i = p.r := by clear * - hi hir; omega
        subst hir'
        have ha := sortedOfCounts_getElem_of_prefL p.dC 6 (by decide) p.r
          (by rw [hslen]; clear * - hi hL10 hm; omega) (by clear * - hL6_eq; omega)
          (by rw [show (6 : ℕ) + 1 = 7 from rfl]; clear * - hL7_eq hA6_0; omega)
        have hb := sortedOfCounts_getElem_ge_of_lt_suffR p.dC 7 p.r (by decide)
          (by rw [hslen]; clear * - hi hL10 hm; omega) (by clear * - hR7_eq hlt hsumr; omega)
        clear * - ha hb; omega
    have hlen := nT_len hr
    unfold DC.len at hlen; omega

private theorem nD2_A5_h9 {p : DC}
    (hr : 1 ≤ p.r) (hm : 2 ≤ p.m9) (hm_eq : p.nextT.m9 = p.m9)
    (hhi : p.hi = 9) (hlo : p.lo ≤ 4) (hA8 : p.A8 ≤ p.m9) :
    p.nextT.A5 ≤ max p.A7 p.m9 + (if p.lo = 4 ∧ 1 ≤ p.A7 then 1 else 0) := by
  have he := nD2_eqs hr hm hm_eq (by omega) hlo
  dsimp only at he
  rcases he with ⟨hL1, hL2, hL3, hL4, hR9, hR8, hR7, hR6, _, _, _, _, _, hA5⟩
  have hsumr : p.c9 + p.A8 + p.A7 + p.A6 + p.A5 = p.r := by
    unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hLmono : pL p.dC 2 ≤ pL p.dC 3 ∧ pL p.dC 3 ≤ pL p.dC 4 ∧
      pL p.dC 4 ≤ p.r := by
    have hL5 : pL p.dC 5 = p.r := by
      have := (psDC hr).2.2.2.2.2.1; clear * - this hhi hlo; split_ifs at this <;> omega
    exact ⟨pL_m _ (by decide) (by decide), pL_m _ (by decide) (by decide),
      by rw [← hL5]; exact pL_m _ (by decide) (by decide)⟩
  rw [hhi] at hL2 hL3 hL4
  simp only [Nat.reduceEqDiff, ↓reduceIte, sub_zero] at hL2 hL3 hL4
  set L2 := pL p.dC 2; set L3 := pL p.dC 3; set L4 := pL p.dC 4
  set R9 := sR p.dC 9; set R8 := sR p.dC 8; set R7 := sR p.dC 7
  have h1 : ov L2 (min L3 p.r) R8 (min R7 p.r) + ov L3 (min L4 p.r) R8 (min R7 p.r) ≤ min R7 p.r - max L2 R8 := by
    unfold ov; clear * - hLmono; omega
  have h2 : ov L3 (min L4 p.r) R9 (min R8 p.r) + ov L4 p.r R9 (min R8 p.r) ≤ min R8 p.r - max L3 R9 := by
    unfold ov; clear * - hLmono; omega
  have h3 : ov L4 p.r 0 (min R9 p.r) ≤ min R9 p.r - L4 := by
    unfold ov; clear * -; omega
  rw [hA5]
  have hlo_cases : p.lo = 1 ∨ p.lo = 2 ∨ p.lo = 3 ∨ p.lo = 4 := by
    have := lo1 (p := p); omega
  rcases hlo_cases with hl | hl | hl | hl <;>
    (rw [hl] at hL2 hL3 hL4 ⊢; simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, true_and, false_and] at hL2 hL3 hL4 ⊢;
     clear * - h1 h2 h3 hL2 hL3 hL4 hR9 hR8 hR7 hsumr hA8 hm hLmono; omega)

private theorem nextT_D2_A7_le_of_hi9_lo1 {p1 : DC}
    (hr1 : 1 ≤ p1.r) (hm1 : 2 ≤ p1.m9) (hm2 : p1.nextT.m9 = p1.m9)
    (hhi1 : p1.hi = 9) (hlo1 : p1.lo = 1) (hc9_1 : p1.c9 = 1)
    (hA5_1 : p1.A5 ≤ p1.m9) (hA8_1 : p1.m9 ≤ p1.A8) :
    p1.nextT.A7 ≤ p1.A8 ∧ (p1.nextT.lo = 4 → p1.nextT.A7 ≤ p1.A8 - p1.m9) := by
  have he1 := nD2_eqs hr1 hm1 hm2 (by omega) (by omega)
  have hl1 := nD2_lin hr1 hm1 hm2 (by omega) (by omega)
  dsimp only at he1
  have hsumr1 : p1.c9 + p1.A8 + p1.A7 + p1.A6 + p1.A5 = p1.r := by
    unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hA7_def : p1.nextT.A7 = p1.nextT.c7 + p1.nextT.c2 := rfl
  have hc2_le : p1.nextT.c2 ≤ p1.m9 := by
    have h := he1.2.2.2.2.2.2.2.2.2.2.2.1; unfold ov at h
    have hL4 := hl1.2.2.2.1; have hR7 := hl1.2.2.2.2.2.2.1; have hR6 := hl1.2.2.2.2.2.2.2.1
    rw [hhi1, hlo1] at hL4
    simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL4
    clear * - h hL4 hR7 hR6 hsumr1 hA5_1 hm1; omega
  have hc2_0 : p1.nextT.lo = 4 → p1.nextT.c2 = 0 := fun h => (c0_lo (p := p1.nextT)).2.1 (by omega)
  have hc7_le : p1.nextT.c7 ≤ p1.A8 - p1.m9 := by
    have h := he1.2.2.2.2.2.2.2.2.2.2.1; unfold ov at h
    have hL1 := hl1.1; have hL2 := hl1.2.1; have hL3 := hl1.2.2.1
    have hR9 := hl1.2.2.2.2.1; have hR8 := hl1.2.2.2.2.2.1
    rw [hhi1, hlo1] at hL1 hL2 hL3
    simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL1 hL2 hL3
    clear * - h hL1 hL2 hL3 hR9 hR8 hc9_1 hA8_1 hm1; omega
  exact ⟨by clear * - hA7_def hc7_le hc2_le hA8_1; omega,
         fun h => by have hc20 := hc2_0 h; clear * - hA7_def hc7_le hc20; omega⟩

private theorem nc3_D2_3 {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hr1 : 1 ≤ p0.nextT.r) (hr2 : 1 ≤ p0.nextT.nextT.r)
    (hcyc : p0.nextT.nextT.nextT = p0)
    (hm : 2 ≤ p0.m9) (hm1 : p0.nextT.m9 = p0.m9) (hm2 : p0.nextT.nextT.m9 = p0.m9)
    (hhi0 : 6 ≤ p0.hi) (hhi1 : 6 ≤ p0.nextT.hi) (hhi2 : 6 ≤ p0.nextT.nextT.hi)
    (hlo0 : p0.lo ≤ 4) (hlo1 : p0.nextT.lo ≤ 4) (hlo2 : p0.nextT.nextT.lo ≤ 4)
    (hc9_0 : p0.c9 = 0) (hc9_1 : p0.nextT.c9 = 1) (hc9_2 : p0.nextT.nextT.c9 = 1) : False := by
  set D := p0.m9
  set p1 := p0.nextT
  set p2 := p1.nextT
  have hl0 := nD2_lin hr0 hm hm1 hhi0 hlo0
  have hl1 := nD2_lin hr1 (by omega) (by change p2.m9 = p1.m9; omega) hhi1 hlo1
  have hl2 := nD2_lin hr2 (by omega) (by rw [show p2.nextT = p0 from hcyc]; omega) hhi2 hlo2
  rw [show p0.nextT = p1 from rfl] at hl0
  rw [show p1.nextT = p2 from rfl] at hl1
  rw [show p2.nextT = p0 from hcyc] at hl2
  have hhi0_lt9 : p0.hi < 9 := by
    by_contra h; have := hi9 (p := p0); have := (c_hi hr0).1 (by omega); omega
  have hhi1_9 : p1.hi = 9 := by unfold DC.hi; rw [if_pos (by omega)]
  have hhi2_9 : p2.hi = 9 := by unfold DC.hi; rw [if_pos (by omega)]
  have hlo2_ge : 1 ≤ p2.lo := lo1 (p := p2)
  have hlo0_1 : p0.lo = 1 := by
    have h1 := hl0.1; have h9 := hl0.2.2.2.2.2.2.2.2.1; clear * - h1 h9 hc9_0 hc9_1 hhi0_lt9; split_ifs at h1 <;> omega
  have hlo1_1 : p1.lo = 1 := by
    have h1 := hl1.1; have h9 := hl1.2.2.2.2.2.2.2.2.1; clear * - h1 h9 hc9_1 hc9_2 hhi1_9; split_ifs at h1 <;> omega
  have hlo2_ge2 : 2 ≤ p2.lo := by
    have h1 := hl2.1; have h9 := hl2.2.2.2.2.2.2.2.2.1; clear * - h1 h9 hc9_2 hc9_0 hhi2_9 hlo2_ge; split_ifs at h1 <;> omega
  have hc1_0 : 1 ≤ p0.c1 := (c_lo hr0).2.2.2.2.2.2.2.2 hlo0_1
  have hc1_1 : 1 ≤ p1.c1 := (c_lo hr1).2.2.2.2.2.2.2.2 hlo1_1
  have hc1_2 : p2.c1 = 0 := (c0_lo (p := p2)).1 (by omega)
  have hA5_0 : D + 1 ≤ p0.A5 := by have := hl0.2.2.2.2.2.2.2.2.2.2; clear * - this hc1_1; omega
  have hA5_2 : D + 1 ≤ p2.A5 := by have := hl2.2.2.2.2.2.2.2.2.2.2; clear * - this hc1_0 hm2; omega
  have hA5_1 : p1.A5 ≤ D := by have := hl1.2.2.2.2.2.2.2.2.2.2; clear * - this hc1_2 hm1; omega
  have hlen1 : p1.r = p0.r := by
    have := nT_len hr0; unfold DC.len at this; change 2 * p1.r + p1.m9 = 2 * p0.r + p0.m9 at this
    clear * - this hm1; omega
  have hlen2 : p2.r = p0.r := by
    have := nT_len hr1; unfold DC.len at this; change 2 * p2.r + p2.m9 = 2 * p1.r + p1.m9 at this
    clear * - this hlen1 hm1 hm2; omega
  have hsumr0 : p0.c9 + p0.A8 + p0.A7 + p0.A6 + p0.A5 = p0.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hsumr1 : p1.c9 + p1.A8 + p1.A7 + p1.A6 + p1.A5 = p1.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hsumr2 : p2.c9 + p2.A8 + p2.A7 + p2.A6 + p2.A5 = p2.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hA8_2 : p2.A8 = min p1.A8 D := by
    have : p2.A8 = p2.c8 + p2.c1 := rfl
    have hL2 := hl1.2.1; have hR9 := hl1.2.2.2.2.1; have hc9 := hl1.2.2.2.2.2.2.2.2.1; have hc8 := hl1.2.2.2.2.2.2.2.2.2.1
    clear * - this hc1_2 hL2 hR9 hc9 hc8 hc9_1 hc9_2 hhi1_9 hlo1_1 hsumr1 hm hm1; split_ifs at hL2 <;> omega
  have hc8_0 : p0.c8 = min (1 + p2.A8 + (if p2.lo = 2 then 1 else 0)) (D + 1) := by
    have hL2 := hl2.2.1; have hR9 := hl2.2.2.2.2.1; have hc9 := hl2.2.2.2.2.2.2.2.2.1; have hc8 := hl2.2.2.2.2.2.2.2.2.2.1
    clear * - hL2 hR9 hc9 hc8 hc9_2 hc9_0 hhi2_9 hlo2_ge2 hsumr2 hA5_2 hm hm2; split_ifs at hL2 ⊢ <;> omega
  have hhi0_8 : p0.hi = 8 := by
    have hc8_pos : 1 ≤ p0.c8 := by clear * - hc8_0 hm; split_ifs at hc8_0 <;> omega
    unfold DC.hi; rw [if_neg (by omega), if_pos (by omega)]
  have hA8_0 : p0.A8 = p0.c8 + (p2.A5 - D) := by
    have hc1 := hl2.2.2.2.2.2.2.2.2.2.2; unfold DC.A8; clear * - hc1 hm2; omega
  have hA8_1 : p1.A8 = min (p0.A8 - 1) D - 1 + (p0.A5 - D) := by
    have : p1.A8 = p1.c8 + p1.c1 := rfl
    have hL2 := hl0.2.1; have hR9 := hl0.2.2.2.2.1; have hc9 := hl0.2.2.2.2.2.2.2.2.1
    have hc8 := hl0.2.2.2.2.2.2.2.2.2.1; have hc1 := hl0.2.2.2.2.2.2.2.2.2.2
    clear * - this hL2 hR9 hc9 hc8 hc1 hc9_0 hc9_1 hhi0_8 hlo0_1 hsumr0 hA5_0 hm; split_ifs at hL2 <;> omega
  by_cases hA8_le : p0.A8 ≤ D
  ·
    clear * - hA8_le hA8_0 hA8_1 hA8_2 hc8_0 hA5_0 hA5_2 hm; split_ifs at hc8_0 <;> omega
  · have hA8_ge : D + 1 ≤ p0.A8 := by omega
    have hA8_1_eq : p1.A8 = p0.A5 - 1 := by clear * - hA8_ge hA8_1 hA5_0 hm; omega
    have hA8_2_eq : p2.A8 = D := by clear * - hA8_2 hA8_1_eq hA5_0 hm; omega
    have hc8_0_eq : p0.c8 = D + 1 := by clear * - hc8_0 hA8_2_eq hm; split_ifs at hc8_0 <;> omega
    have hA8_0_eq : p0.A8 = p2.A5 + 1 := by clear * - hA8_0 hc8_0_eq hA5_2; omega
    have hA7_2_le : p2.A7 ≤ p0.A5 - 1 ∧ (p2.lo = 4 → p2.A7 ≤ p0.A5 - 1 - D) := by
      have h := nextT_D2_A7_le_of_hi9_lo1 hr1 (by clear * - hm hm1; omega)
        (by change p2.m9 = p1.m9; clear * - hm1 hm2; omega) hhi1_9 hlo1_1 hc9_1
        (by clear * - hA5_1 hm1; omega) (by clear * - hA8_1_eq hA5_0 hm hm1; omega)
      change p2.A7 ≤ p1.A8 ∧ (p2.lo = 4 → p2.A7 ≤ p1.A8 - p1.m9) at h
      exact ⟨by clear * - h hA8_1_eq; omega, fun h4 => by have := h.2 h4; clear * - this hA8_1_eq hm1; omega⟩
    have hA5_0_le := nD2_A5_h9 hr2 (by clear * - hm hm2; omega)
      (by rw [show p2.nextT = p0 from hcyc]; clear * - hm2; omega)
      hhi2_9 hlo2 (by clear * - hA8_2_eq hm2; omega)
    rw [show p2.nextT = p0 from hcyc] at hA5_0_le
    by_cases hlo2_4 : p2.lo = 4
    · have := hA7_2_le.2 hlo2_4
      clear * - hA5_0_le hA5_0 this hlo2_4 hm hm2; split_ifs at hA5_0_le <;> omega
    · clear * - hA5_0_le hA5_0 hA7_2_le hlo2_4 hm hm2; split_ifs at hA5_0_le <;> omega

private theorem nc3_D2_2s {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hr1 : 1 ≤ p0.nextT.r)
    (hm : 2 ≤ p0.m9) (hm1 : p0.nextT.m9 = p0.m9) (hm2 : p0.nextT.nextT.m9 = p0.m9)
    (hhi0 : 6 ≤ p0.hi) (hhi1 : 6 ≤ p0.nextT.hi) (hhi0_8 : p0.hi = 8) (hhi1_9 : p0.nextT.hi = 9)
    (hlo0 : p0.lo ≤ 4) (hlo1 : p0.nextT.lo ≤ 4) (hlo0_1 : p0.lo = 1) (hlo1_2 : p0.nextT.lo = 2)
    (hlo2_ge3 : 3 ≤ p0.nextT.nextT.lo)
    (hc9_0 : p0.c9 = 0) (hc9_1 : p0.nextT.c9 = 1)
    (hA8_le_D : p0.A8 ≤ p0.m9) (hA8_1_le : p0.nextT.A8 ≤ p0.m9 - 1)
    (hA5_0 : p0.A5 ≤ p0.m9) (hA5_1 : p0.nextT.A5 ≤ p0.m9) (hA5_2 : p0.m9 + 1 ≤ p0.nextT.nextT.A5)
    (hA8_0 : p0.A8 = p0.c8 + (p0.nextT.nextT.A5 - p0.m9))
    (hc7_1_le : p0.nextT.c7 ≤ p0.m9 - (p0.A8 - 1)) (hc2_1_le : p0.nextT.c2 ≤ p0.m9)
    (hA7_1_ge : p0.m9 + 1 ≤ p0.nextT.A7) : False := by
  set D := p0.m9; set p1 := p0.nextT; set p2 := p1.nextT
  have hl0 := nD2_lin hr0 hm hm1 hhi0 hlo0; rw [show p0.nextT = p1 from rfl] at hl0
  have hl1 := nD2_lin hr1 (by omega) (by change p2.m9 = p1.m9; omega) hhi1 hlo1; rw [show p1.nextT = p2 from rfl] at hl1
  have hsumr0 : p0.c9 + p0.A8 + p0.A7 + p0.A6 + p0.A5 = p0.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hsumr1 : p1.c9 + p1.A8 + p1.A7 + p1.A6 + p1.A5 = p1.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hc2_2_0 : p2.c2 = 0 := (c0_lo (p := p2)).2.1 (by omega)
  have hA51_or_A61 : p1.A5 = 0 ∨ p1.A6 = 0 := by
    have hA51_c := nT_A5_0D hr1 (by omega) (by change p2.m9 = p1.m9; omega) hhi1 hlo1
    rcases hA51_c with h0 | hge
    · exact Or.inl h0
    · right
      have h := nD2_c2 hr1 (by omega) (by change p2.m9 = p1.m9; omega) hhi1 hlo1
      change p2.c2 = _ at h
      rcases hl1 with ⟨_, _, _, hL4, _, _, hR7, hR6, _, _, _⟩
      rw [hhi1_9, hlo1_2] at hL4; simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL4
      have hL4n : pL p1.dC 4 = 1 + p1.A8 + p1.A7 + p1.A6 := by clear * - hL4 hc9_1; omega
      rw [hL4n, hR7, hR6] at h
      clear * - h hc2_2_0 hsumr1 hge hA5_1 hc9_1 hm hm1; omega
  have hA8_ge2 : 2 ≤ p0.A8 := by
    have : 1 ≤ p0.c8 := (c_hi hr0).2.1 hhi0_8; clear * - this hA8_0 hA5_2 hm; omega
  rcases hA51_or_A61 with hA51_0 | hA61_0
  · have hA5_1_eq := nD2_A5 hr0 hm hm1 hhi0 hlo0; change p1.A5 = _ at hA5_1_eq
    have hc7_1_eq := nD2_c7 hr0 hm hm1 hhi0 hlo0; change p1.c7 = _ at hc7_1_eq
    have hc2_1_eq := nD2_c2 hr0 hm hm1 hhi0 hlo0; change p1.c2 = _ at hc2_1_eq
    have hA7_def : p1.A7 = p1.c7 + p1.c2 := rfl
    rcases hl0 with ⟨hL1, hL2, hL3, hL4, hR9, hR8, hR7, hR6, _, _, _⟩
    rw [hhi0_8, hlo0_1] at hL1 hL2 hL3 hL4
    simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL1 hL2 hL3 hL4
    have hL1n : pL p0.dC 1 = 1 := by clear * - hL1 hc9_0; omega
    have hL2n : pL p0.dC 2 = p0.A8 - 1 := by clear * - hL2 hc9_0 hA8_ge2; omega
    have hL3n : pL p0.dC 3 = p0.A8 + p0.A7 := by clear * - hL3 hc9_0; omega
    have hL4n : pL p0.dC 4 = p0.A8 + p0.A7 + p0.A6 := by clear * - hL4 hc9_0; omega
    have hrn : p0.r = p0.A8 + p0.A7 + p0.A6 + p0.A5 := by clear * - hsumr0 hc9_0; omega
    rw [hL2n, hL3n, hL4n, hR9, hR8, hR7, hrn] at hA5_1_eq
    rw [hL1n, hL2n, hL3n, hR9, hR8] at hc7_1_eq
    rw [hL4n, hR7, hR6, hrn] at hc2_1_eq
    clear * - hA5_1_eq hc7_1_eq hc2_1_eq hA7_def hA51_0 hA7_1_ge hA8_ge2 hA8_le_D hA5_0 hc9_0 hm; omega
  · have hA7_1_ub : p1.A7 ≤ 2 * D - 1 := by
      have : p1.A7 = p1.c7 + p1.c2 := rfl; clear * - this hc7_1_le hc2_1_le hA8_ge2 hA8_le_D hm; omega
    have hA5_2_eq := nD2_A5 hr1 (by omega) (by change p2.m9 = p1.m9; omega) hhi1 hlo1
    change p2.A5 = _ at hA5_2_eq
    rcases hl1 with ⟨_, hL2, hL3, hL4, hR9, hR8, hR7, _, _, _, _⟩
    rw [hhi1_9, hlo1_2] at hL2 hL3 hL4
    simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL2 hL3 hL4
    have hL2n : pL p1.dC 2 = 1 + p1.A8 + 1 := by clear * - hL2 hc9_1; omega
    have hL3n : pL p1.dC 3 = 1 + p1.A8 + p1.A7 := by clear * - hL3 hc9_1; omega
    have hL4n : pL p1.dC 4 = 1 + p1.A8 + p1.A7 := by clear * - hL4 hc9_1 hA61_0; omega
    have hrn : p1.r = 1 + p1.A8 + p1.A7 + p1.A5 := by clear * - hsumr1 hc9_1 hA61_0; omega
    rw [hL2n, hL3n, hL4n, hR9, hR8, hR7, hrn] at hA5_2_eq
    clear * - hA5_2_eq hA7_1_ge hA7_1_ub hA8_1_le hA5_1 hA5_2 hc9_1 hm hm1; omega

private theorem nc3_D2_2 {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hr1 : 1 ≤ p0.nextT.r) (hr2 : 1 ≤ p0.nextT.nextT.r)
    (hcyc : p0.nextT.nextT.nextT = p0)
    (hm : 2 ≤ p0.m9) (hm1 : p0.nextT.m9 = p0.m9) (hm2 : p0.nextT.nextT.m9 = p0.m9)
    (hhi0 : 6 ≤ p0.hi) (hhi1 : 6 ≤ p0.nextT.hi) (hhi2 : 6 ≤ p0.nextT.nextT.hi)
    (hlo0 : p0.lo ≤ 4) (hlo1 : p0.nextT.lo ≤ 4) (hlo2 : p0.nextT.nextT.lo ≤ 4)
    (hc9_0 : p0.c9 = 0) (hc9_1 : p0.nextT.c9 = 1) (hc9_2 : p0.nextT.nextT.c9 = 0) : False := by
  set D := p0.m9
  set p1 := p0.nextT
  set p2 := p1.nextT
  have hl0 := nD2_lin hr0 hm hm1 hhi0 hlo0
  have hl1 := nD2_lin hr1 (by omega) (by change p2.m9 = p1.m9; omega) hhi1 hlo1
  have hl2 := nD2_lin hr2 (by omega) (by rw [show p2.nextT = p0 from hcyc]; omega) hhi2 hlo2
  rw [show p0.nextT = p1 from rfl] at hl0
  rw [show p1.nextT = p2 from rfl] at hl1
  rw [show p2.nextT = p0 from hcyc] at hl2
  have hhi0_lt9 : p0.hi < 9 := by
    by_contra h; have := hi9 (p := p0); have := (c_hi hr0).1 (by omega); omega
  have hhi1_9 : p1.hi = 9 := by unfold DC.hi; rw [if_pos (by omega)]
  have hhi2_lt9 : p2.hi < 9 := by
    by_contra h; have := hi9 (p := p2); have := (c_hi hr2).1 (by omega); omega
  have hlo1_ge : 1 ≤ p1.lo := lo1 (p := p1)
  have hlo2_ge : 1 ≤ p2.lo := lo1 (p := p2)
  have hlo0_1 : p0.lo = 1 := by
    have h1 := hl0.1; have h9 := hl0.2.2.2.2.2.2.2.2.1; clear * - h1 h9 hc9_0 hc9_1 hhi0_lt9; split_ifs at h1 <;> omega
  have hlo1_ge2 : 2 ≤ p1.lo := by
    have h1 := hl1.1; have h9 := hl1.2.2.2.2.2.2.2.2.1; clear * - h1 h9 hc9_1 hc9_2 hhi1_9 hlo1_ge; split_ifs at h1 <;> omega
  have hlo2_ge2 : 2 ≤ p2.lo := by
    have h1 := hl2.1; have h9 := hl2.2.2.2.2.2.2.2.2.1; clear * - h1 h9 hc9_2 hc9_0 hhi2_lt9 hlo2_ge; split_ifs at h1 <;> omega
  have hc1_0 : 1 ≤ p0.c1 := (c_lo hr0).2.2.2.2.2.2.2.2 hlo0_1
  have hc1_1 : p1.c1 = 0 := (c0_lo (p := p1)).1 (by omega)
  have hc1_2 : p2.c1 = 0 := (c0_lo (p := p2)).1 (by omega)
  have hA5_2 : D + 1 ≤ p2.A5 := by have := hl2.2.2.2.2.2.2.2.2.2.2; clear * - this hc1_0 hm2; omega
  have hA5_0 : p0.A5 ≤ D := by have := hl0.2.2.2.2.2.2.2.2.2.2; clear * - this hc1_1; omega
  have hA5_1 : p1.A5 ≤ D := by have := hl1.2.2.2.2.2.2.2.2.2.2; clear * - this hc1_2 hm1; omega
  have hsumr0 : p0.c9 + p0.A8 + p0.A7 + p0.A6 + p0.A5 = p0.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hsumr1 : p1.c9 + p1.A8 + p1.A7 + p1.A6 + p1.A5 = p1.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hsumr2 : p2.c9 + p2.A8 + p2.A7 + p2.A6 + p2.A5 = p2.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hA8_1 : p1.A8 = min (p0.A8 - (if p0.hi = 8 then 1 else 0)) D - 1 := by
    have : p1.A8 = p1.c8 + p1.c1 := rfl
    have hL2 := hl0.2.1; have hR9 := hl0.2.2.2.2.1; have hc9 := hl0.2.2.2.2.2.2.2.2.1; have hc8 := hl0.2.2.2.2.2.2.2.2.2.1
    clear * - this hc1_1 hL2 hR9 hc9 hc8 hc9_0 hc9_1 hhi0_lt9 hlo0_1 hsumr0 hm; split_ifs at hL2 ⊢ <;> omega
  have hA8_1_le : p1.A8 ≤ D - 1 := by clear * - hA8_1 hm; omega
  have hA8_2 : p2.A8 = 1 + p1.A8 + (if p1.lo = 2 then 1 else 0) := by
    have : p2.A8 = p2.c8 + p2.c1 := rfl
    have hR9_1 : sR p1.dC 9 = 1 + D := by have h := hl1.2.2.2.2.1; clear * - h hc9_1 hm1; omega
    have hL2_1 : pL p1.dC 2 = 1 + p1.A8 + (if p1.lo = 2 then 1 else 0) := by
      have hL2 := hl1.2.1; clear * - hL2 hc9_1 hhi1_9 hlo1_ge2; split_ifs at hL2 ⊢ <;> omega
    have hL2_le_r : pL p1.dC 2 ≤ p1.r := by
      have hL5 : pL p1.dC 5 = p1.r := by
        have := (psDC hr1).2.2.2.2.2.1; clear * - this hhi1_9 hlo1; split_ifs at this <;> omega
      rw [← hL5]; exact pL_m _ (by decide) (by decide)
    have hc9 := hl1.2.2.2.2.2.2.2.2.1; have hc8 := hl1.2.2.2.2.2.2.2.2.2.1
    clear * - this hc1_2 hc9 hc8 hR9_1 hL2_1 hL2_le_r hA8_1_le hm hc9_2; split_ifs at hL2_1 ⊢ <;> omega
  have hhi2_8 : p2.hi = 8 := by
    have hc8_2 : 1 ≤ p2.c8 := by unfold DC.A8 at hA8_2; clear * - hA8_2 hc1_2; split_ifs at hA8_2 <;> omega
    unfold DC.hi; rw [if_neg (by omega), if_pos (by omega)]
  have hc8_0 : p0.c8 = min (p1.A8 + (if p1.lo = 2 then 1 else 0) + (if p2.lo = 2 then 1 else 0)) D := by
    rcases hl2 with ⟨_, hL2, _, _, hR9, _, _, _, hc9, hc8, _⟩
    clear * - hL2 hR9 hc9 hc8 hc9_2 hc9_0 hhi2_8 hlo2_ge2 hA8_2 hsumr2 hA5_2 hm hm2; split_ifs at hL2 hA8_2 ⊢ <;> omega
  have hA8_0 : p0.A8 = p0.c8 + (p2.A5 - D) := by
    have hc1 := hl2.2.2.2.2.2.2.2.2.2.2; unfold DC.A8; clear * - hc1 hm2; omega
  have hA5_2_le := nD2_A5_h9 hr1 (by clear * - hm hm1; omega)
    (by change p2.m9 = p1.m9; clear * - hm1 hm2; omega) hhi1_9 hlo1 (by clear * - hA8_1_le hm1; omega)
  rw [show p1.nextT = p2 from rfl] at hA5_2_le
  have hc2_1_le : p0.hi = 8 → p1.c2 ≤ D := by
    intro hhi0_8
    have h := nD2_c2 hr0 hm hm1 hhi0 hlo0; change p1.c2 = _ at h
    have hL4 := hl0.2.2.2.1; have hR7 := hl0.2.2.2.2.2.2.1; have hR6 := hl0.2.2.2.2.2.2.2.1
    clear * - h hL4 hR7 hR6 hhi0_8 hlo0_1 hsumr0 hA5_0 hm; split_ifs at hL4 <;> omega
  by_cases hA8_big : D + 1 + (if p0.hi = 8 then 1 else 0) ≤ p0.A8
  · have hA8_1_eq : p1.A8 = D - 1 := by clear * - hA8_big hA8_1 hm; split_ifs at hA8_big hA8_1 <;> omega
    have hc8_0_pos : 1 ≤ p0.c8 := by clear * - hc8_0 hA8_1_eq hm; split_ifs at hc8_0 <;> omega
    have hhi0_8 : p0.hi = 8 := by unfold DC.hi; rw [if_neg (by omega), if_pos (by omega)]
    have hc7_1_le : p1.c7 ≤ p0.A8 - 1 - D := by
      have h := nD2_c7 hr0 hm hm1 hhi0 hlo0; change p1.c7 = _ at h
      have hL1 := hl0.1; have hL2 := hl0.2.1; have hL3 := hl0.2.2.1
      have hR9 := hl0.2.2.2.2.1; have hR8 := hl0.2.2.2.2.2.1
      rw [hhi0_8] at hA8_big
      rw [hhi0_8, hlo0_1] at hL1 hL2 hL3
      simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL1 hL2 hL3 hA8_big
      clear * - h hL1 hL2 hL3 hR9 hR8 hc9_0 hA8_big hm; omega
    have hA7_1_le : p1.A7 ≤ p0.A8 - 1 ∧ (p1.lo = 4 → p1.A7 ≤ p0.A8 - 1 - D) := by
      have : p1.A7 = p1.c7 + p1.c2 := rfl
      have h2 := hc2_1_le hhi0_8
      refine ⟨by clear * - this hc7_1_le h2 hA8_big hhi0_8; split_ifs at hA8_big <;> omega,
              fun h => by have hc20 : p1.c2 = 0 := (c0_lo (p := p1)).2.1 (by omega); clear * - this hc7_1_le hc20; omega⟩
    have hA8_0_le : p0.A8 ≤ p2.A5 := by clear * - hA8_0 hc8_0 hA5_2 hm; omega
    by_cases hlo1_4 : p1.lo = 4
    · have := hA7_1_le.2 hlo1_4
      clear * - hA5_2_le hA5_2 hA8_0_le this hlo1_4 hm hm1; split_ifs at hA5_2_le <;> omega
    · clear * - hA5_2_le hA5_2 hA8_0_le hA7_1_le hlo1_4 hm hm1; split_ifs at hA5_2_le <;> omega
  · have hc7_1_le : p1.c7 ≤ D - (p0.A8 - (if p0.hi = 8 then 1 else 0)) := by
      have h := nD2_c7 hr0 hm hm1 hhi0 hlo0; change p1.c7 = _ at h
      have hL1 := hl0.1; have hL2 := hl0.2.1; have hL3 := hl0.2.2.1
      have hR9 := hl0.2.2.2.2.1; have hR8 := hl0.2.2.2.2.2.1
      have hhi_cases : p0.hi = 6 ∨ p0.hi = 7 ∨ p0.hi = 8 := by clear * - hhi0 hhi0_lt9; omega
      rcases hhi_cases with hhi | hhi | hhi <;>
        (rw [hhi] at hA8_big ⊢; rw [hhi, hlo0_1] at hL1 hL2 hL3
         simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL1 hL2 hL3 hA8_big ⊢
         clear * - h hL1 hL2 hL3 hR9 hR8 hc9_0 hA8_big hm; omega)
    have hA8_1_eq : p1.A8 = p0.A8 - (if p0.hi = 8 then 1 else 0) - 1 := by
      clear * - hA8_big hA8_1 hm; split_ifs at hA8_big hA8_1 ⊢ <;> omega
    have hA7_1_le_D_if_lo1 : 3 ≤ p1.lo → p1.A7 ≤ D - 1 := by
      intro h3
      have hc2_0 : p1.c2 = 0 := (c0_lo (p := p1)).2.1 (by omega)
      have hA7_def : p1.A7 = p1.c7 + p1.c2 := rfl
      have hL2_ge : 1 ≤ p0.A8 - (if p0.hi = 8 then 1 else 0) := by
        by_cases h8 : p0.hi = 8
        · have h8p : 1 ≤ p0.c8 := (c_hi hr0).2.1 h8
          clear * - h8 h8p hc1_0; unfold DC.A8; rw [if_pos h8]; omega
        · clear * - h8 hc1_0; unfold DC.A8; rw [if_neg h8]; omega
      clear * - hc7_1_le hc2_0 hA7_def hL2_ge; split_ifs at hc7_1_le hL2_ge <;> omega
    have hlo1_2 : p1.lo = 2 := by
      by_contra hne
      have h3 : 3 ≤ p1.lo := by omega
      have hA7_lt : p1.A7 ≤ D - 1 := hA7_1_le_D_if_lo1 h3
      have hA5_2_bd : p2.A5 ≤ D := by
        have h := nD2_A5 hr1 (by omega) (by change p2.m9 = p1.m9; omega) hhi1 hlo1
        change p2.A5 = _ at h
        have hLmono : pL p1.dC 2 ≤ pL p1.dC 3 ∧ pL p1.dC 3 ≤ pL p1.dC 4 ∧
            pL p1.dC 4 ≤ p1.r := by
          have hL5 : pL p1.dC 5 = p1.r := by
            have := (psDC hr1).2.2.2.2.2.1; clear * - this hhi1_9 hlo1; split_ifs at this <;> omega
          exact ⟨pL_m _ (by decide) (by decide), pL_m _ (by decide) (by decide),
            by rw [← hL5]; exact pL_m _ (by decide) (by decide)⟩
        rw [h]
        rcases hl1 with ⟨_, hL2, hL3, hL4, hR9, hR8, hR7, _, _, _, _⟩
        have hlo_cases : p1.lo = 3 ∨ p1.lo = 4 := by omega
        rcases hlo_cases with hlo | hlo <;>
          (rw [hhi1_9, hlo] at hL2 hL3 hL4
           simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL2 hL3 hL4
           have hL2n : pL p1.dC 2 = 1 + p1.A8 := by clear * - hL2 hc9_1; omega
           have hL3n : pL p1.dC 3 = 1 + p1.A8 + p1.A7 + (if p1.lo = 3 then 1 else 0) := by clear * - hL3 hc9_1 hlo; split_ifs <;> omega
           have hL4n : pL p1.dC 4 = 1 + p1.A8 + p1.A7 + p1.A6 + (if p1.lo = 4 then 1 else 0) := by clear * - hL4 hc9_1 hlo; split_ifs <;> omega
           rw [hL2n, hL3n, hL4n, hR9, hR8, hR7]
           clear * - hc9_1 hA8_1_le hA7_lt hsumr1 hA5_1 hm hm1 hlo; split_ifs <;> omega)
      omega
    have hhi0_8 : p0.hi = 8 := by
      have hc8_pos : 1 ≤ p0.c8 := by clear * - hc8_0 hlo1_2 hm; split_ifs at hc8_0 <;> omega
      unfold DC.hi; rw [if_neg (by omega), if_pos (by omega)]
    rw [if_pos hhi0_8] at hA8_1_eq hA8_big hc7_1_le
    by_cases hD1 : p0.A8 = D + 1
    · have h2 := hc2_1_le hhi0_8
      have : p1.A7 ≤ D := by clear * - hc7_1_le h2 hD1 hm; unfold DC.A7; omega
      clear * - hA5_2_le hA5_2 this hlo1_2 hm hm1; split_ifs at hA5_2_le <;> omega
    · have hA8_le_D : p0.A8 ≤ D := by clear * - hA8_big hD1; omega
      have hlo2_ge3 : 3 ≤ p2.lo := by
        clear * - hc8_0 hA8_0 hA8_1_eq hlo1_2 hA8_le_D hA5_2 hlo2 hlo2_ge2 hm; split_ifs at hc8_0 <;> omega
      have hA7_1_ge : D + 1 ≤ p1.A7 := by clear * - hA5_2_le hA5_2 hlo1_2 hm hm1; split_ifs at hA5_2_le <;> omega
      exact nc3_D2_2s hr0 hr1 hm hm1 hm2 hhi0 hhi1 hhi0_8 hhi1_9 hlo0 hlo1 hlo0_1 hlo1_2 hlo2_ge3
        hc9_0 hc9_1 hA8_le_D hA8_1_le hA5_0 hA5_1 hA5_2 hA8_0 hc7_1_le (hc2_1_le hhi0_8) hA7_1_ge

private theorem case1a_step_A7 (D A8 : ℕ) (hm : 2 ≤ D) (hA8_le_D : A8 ≤ D)
    (q q' : DC)
    (hrq : 1 ≤ q.r) (hmq : q.m9 = D) (hmq' : q'.m9 = D) (hc9q : q.c9 = 0)
    (hhiq : q.hi = 8) (hloq : q.lo = 2)
    (hA8q : q.A8 = A8) (hA5q : q.A5 = D) (hA5q' : q'.A5 = D) (hqq' : q' = q.nextT) :
    q'.A7 = (D - A8) + min D q.A6 := by
  have hlq := nD2_lin hrq (by omega) (by rw [← hqq']; omega) (by omega) (by omega); rw [← hqq'] at hlq
  have hsumrq : q.c9 + q.A8 + q.A7 + q.A6 + q.A5 = q.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hA7q' : q'.A7 = q'.c7 + q'.c2 := rfl
  have hA5_eq := nD2_A5 hrq (by omega) (by rw [← hqq']; omega) (by omega) (by omega); rw [← hqq'] at hA5_eq
  have hc7_eq := nD2_c7 hrq (by omega) (by rw [← hqq']; omega) (by omega) (by omega); rw [← hqq'] at hc7_eq
  have hc2_eq := nD2_c2 hrq (by omega) (by rw [← hqq']; omega) (by omega) (by omega); rw [← hqq'] at hc2_eq
  rcases hlq with ⟨hL1, hL2, hL3, hL4, hR9, hR8, hR7, hR6, _, _, _⟩
  rw [hhiq, hloq] at hL1 hL2 hL3 hL4
  simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL1 hL2 hL3 hL4
  have hL1n : pL q.dC 1 = 0 := by clear * - hL1 hc9q; omega
  have hL2n : pL q.dC 2 = q.A8 := by clear * - hL2 hc9q; omega
  have hL3n : pL q.dC 3 = q.A8 + q.A7 := by clear * - hL3 hc9q; omega
  have hL4n : pL q.dC 4 = q.A8 + q.A7 + q.A6 := by clear * - hL4 hc9q; omega
  have hR9n : sR q.dC 9 = D := by clear * - hR9 hc9q hmq; omega
  have hR8n : sR q.dC 8 = q.A8 + D := by clear * - hR8 hc9q hmq; omega
  have hR7n : sR q.dC 7 = q.A8 + q.A7 + D := by clear * - hR7 hc9q hmq; omega
  have hR6n : sR q.dC 6 = q.A8 + q.A7 + q.A6 + D := by clear * - hR6 hc9q hmq; omega
  have hrn : q.r = q.A8 + q.A7 + q.A6 + D := by clear * - hsumrq hc9q hA5q; omega
  rw [hL2n, hL3n, hL4n, hR9n, hR8n, hR7n, hrn] at hA5_eq
  rw [hL1n, hL2n, hL3n, hR9n, hR8n] at hc7_eq
  rw [hL4n, hR7n, hR6n, hrn] at hc2_eq
  have hA7_pos : 1 ≤ q.A7 := by have := (c_lo hrq).2.2.2.2.2.2.2.1 hloq; unfold DC.A7; omega
  have hA7_ge : D ≤ q.A8 + q.A7 := by clear * - hA5_eq hA5q' hA8q hA8_le_D hA7_pos hm; omega
  clear * - hA7q' hc7_eq hc2_eq hA7_ge hA8q hA8_le_D hm; omega

private theorem nc3_D2_1a {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hr1 : 1 ≤ p0.nextT.r) (hr2 : 1 ≤ p0.nextT.nextT.r)
    (hcyc : p0.nextT.nextT.nextT = p0) (hne1 : p0.nextT ≠ p0)
    (hm : 2 ≤ p0.m9) (hm1 : p0.nextT.m9 = p0.m9) (hm2 : p0.nextT.nextT.m9 = p0.m9)
    (hhi0 : 6 ≤ p0.hi) (hhi1 : 6 ≤ p0.nextT.hi) (hhi2 : 6 ≤ p0.nextT.nextT.hi)
    (hlo0 : p0.lo ≤ 4) (hlo1 : p0.nextT.lo ≤ 4) (hlo2 : p0.nextT.nextT.lo ≤ 4)
    (hc9_0 : p0.c9 = 0) (hc9_1 : p0.nextT.c9 = 0) (hc9_2 : p0.nextT.nextT.c9 = 0)
    (hA8_0 : 1 ≤ p0.A8) (hA8_1 : 1 ≤ p0.nextT.A8) (hA8_2 : 1 ≤ p0.nextT.nextT.A8) : False := by
  set D := p0.m9
  set p1 := p0.nextT
  set p2 := p1.nextT
  have hl0 := nD2_lin hr0 hm hm1 hhi0 hlo0
  have hl1 := nD2_lin hr1 (by omega) (by change p2.m9 = p1.m9; omega) hhi1 hlo1
  have hl2 := nD2_lin hr2 (by omega) (by rw [show p2.nextT = p0 from hcyc]; omega) hhi2 hlo2
  rw [show p0.nextT = p1 from rfl] at hl0
  rw [show p1.nextT = p2 from rfl] at hl1
  rw [show p2.nextT = p0 from hcyc] at hl2
  have hlo0_ge : 1 ≤ p0.lo := lo1 (p := p0)
  have hlo1_ge : 1 ≤ p1.lo := lo1 (p := p1)
  have hlo2_ge : 1 ≤ p2.lo := lo1 (p := p2)
  have hhi_lt9 : p0.hi < 9 ∧ p1.hi < 9 ∧ p2.hi < 9 :=
    ⟨by by_contra h; have := hi9 (p := p0); have := (c_hi hr0).1 (by omega); omega,
     by by_contra h; have := hi9 (p := p1); have := (c_hi hr1).1 (by omega); omega,
     by by_contra h; have := hi9 (p := p2); have := (c_hi hr2).1 (by omega); omega⟩
  have hlo_ge2 : 2 ≤ p0.lo ∧ 2 ≤ p1.lo ∧ 2 ≤ p2.lo :=
    ⟨by have h1 := hl0.1; have h9 := hl0.2.2.2.2.2.2.2.2.1; clear * - h1 h9 hc9_0 hc9_1 hhi_lt9 hlo0_ge; split_ifs at h1 <;> omega,
     by have h1 := hl1.1; have h9 := hl1.2.2.2.2.2.2.2.2.1; clear * - h1 h9 hc9_1 hc9_2 hhi_lt9 hlo1_ge; split_ifs at h1 <;> omega,
     by have h1 := hl2.1; have h9 := hl2.2.2.2.2.2.2.2.2.1; clear * - h1 h9 hc9_2 hc9_0 hhi_lt9 hlo2_ge; split_ifs at h1 <;> omega⟩
  have hc1_0 : p0.c1 = 0 ∧ p1.c1 = 0 ∧ p2.c1 = 0 :=
    ⟨(c0_lo (p := p0)).1 (by omega), (c0_lo (p := p1)).1 (by omega), (c0_lo (p := p2)).1 (by omega)⟩
  have hhi_8 : p0.hi = 8 ∧ p1.hi = 8 ∧ p2.hi = 8 := by
    have hc8_0 : 1 ≤ p0.c8 := by unfold DC.A8 at hA8_0; omega
    have hc8_1 : 1 ≤ p1.c8 := by unfold DC.A8 at hA8_1; omega
    have hc8_2 : 1 ≤ p2.c8 := by unfold DC.A8 at hA8_2; omega
    exact ⟨by unfold DC.hi; rw [if_neg (by omega), if_pos (by omega)],
           by unfold DC.hi; rw [if_neg (by omega), if_pos (by omega)],
           by unfold DC.hi; rw [if_neg (by omega), if_pos (by omega)]⟩
  have hA8_step : p1.A8 ≤ p0.A8 ∧ p2.A8 ≤ p1.A8 ∧ p0.A8 ≤ p2.A8 ∧
      (p1.A8 = p0.A8 → p0.lo = 2 ∧ p0.A8 ≤ D) ∧
      (p2.A8 = p1.A8 → p1.lo = 2 ∧ p1.A8 ≤ D) ∧
      (p0.A8 = p2.A8 → p2.lo = 2 ∧ p2.A8 ≤ D) := by
    have h0 : p1.A8 = p1.c8 := by unfold DC.A8; omega
    have h1 : p2.A8 = p2.c8 := by unfold DC.A8; omega
    have h2 : p0.A8 = p0.c8 := by unfold DC.A8; omega
    have hsumr0 : p0.c9 + p0.A8 + p0.A7 + p0.A6 + p0.A5 = p0.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
    have hsumr1 : p1.c9 + p1.A8 + p1.A7 + p1.A6 + p1.A5 = p1.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
    have hsumr2 : p2.c9 + p2.A8 + p2.A7 + p2.A6 + p2.A5 = p2.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · clear * - h0 hl0 hc9_0 hc9_1 hhi_8 hlo_ge2 hA8_0; omega
    · clear * - h1 hl1 hc9_1 hc9_2 hhi_8 hlo_ge2 hA8_1 hm1; omega
    · clear * - h2 hl2 hc9_2 hc9_0 hhi_8 hlo_ge2 hA8_2 hm2; omega
    · intro heq; clear * - heq h0 hl0 hc9_0 hc9_1 hhi_8 hlo_ge2 hA8_0; omega
    · intro heq; clear * - heq h1 hl1 hc9_1 hc9_2 hhi_8 hlo_ge2 hA8_1 hm1; omega
    · intro heq; clear * - heq h2 hl2 hc9_2 hc9_0 hhi_8 hlo_ge2 hA8_2 hm2; omega
  have hA8_eq : p0.A8 = p1.A8 ∧ p1.A8 = p2.A8 := by omega
  have hlo_2 : p0.lo = 2 ∧ p1.lo = 2 ∧ p2.lo = 2 :=
    ⟨(hA8_step.2.2.2.1 hA8_eq.1.symm).1, (hA8_step.2.2.2.2.1 hA8_eq.2.symm).1,
     (hA8_step.2.2.2.2.2 (hA8_eq.1.trans hA8_eq.2)).1⟩
  have hA8_le_D : p0.A8 ≤ D := (hA8_step.2.2.2.1 hA8_eq.1.symm).2
  have hA5_D : p0.A5 = D ∧ p1.A5 = D ∧ p2.A5 = D := by
    have hc2_0 : 1 ≤ p0.c2 := (c_lo hr0).2.2.2.2.2.2.2.1 hlo_2.1
    have hc2_1 : 1 ≤ p1.c2 := (c_lo hr1).2.2.2.2.2.2.2.1 hlo_2.2.1
    have hc2_2 : 1 ≤ p2.c2 := (c_lo hr2).2.2.2.2.2.2.2.1 hlo_2.2.2
    have h0 := nT_A5_0D hr0 hm hm1 hhi0 hlo0
    have h1 := nT_A5_0D hr1 (by clear * - hm hm1; omega) (by change p2.m9 = p1.m9; clear * - hm1 hm2; omega) hhi1 hlo1
    have h2 := nT_A5_0D hr2 (by clear * - hm hm2; omega) (by rw [show p2.nextT = p0 from hcyc]; clear * - hm2; omega) hhi2 hlo2
    have hsumr0 : p0.c9 + p0.A8 + p0.A7 + p0.A6 + p0.A5 = p0.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
    have hsumr1 : p1.c9 + p1.A8 + p1.A7 + p1.A6 + p1.A5 = p1.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
    have hsumr2 : p2.c9 + p2.A8 + p2.A7 + p2.A6 + p2.A5 = p2.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
    have hc1_0' := hl0.2.2.2.2.2.2.2.2.2.2
    have hc1_1' := hl1.2.2.2.2.2.2.2.2.2.2
    have hc1_2' := hl2.2.2.2.2.2.2.2.2.2.2
    refine ⟨?_, ?_, ?_⟩
    · rcases h0 with h0 | h0
      · have h := nD2_c2 hr0 hm hm1 hhi0 hlo0; change p1.c2 = _ at h
        rcases hl0 with ⟨_, _, _, hL4, _, _, hR7, hR6, _, _, _⟩
        rw [hhi_8.1, hlo_2.1] at hL4; simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL4
        clear * - h hL4 hR7 hR6 hc2_1 h0 hsumr0 hc9_0; omega
      · clear * - h0 hc1_0 hc1_0'; omega
    · rcases h1 with h1 | h1
      · have h := nD2_c2 hr1 (by omega) (by change p2.m9 = p1.m9; omega) hhi1 hlo1
        change p2.c2 = _ at h
        rcases hl1 with ⟨_, _, _, hL4, _, _, hR7, hR6, _, _, _⟩
        rw [hhi_8.2.1, hlo_2.2.1] at hL4; simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL4
        clear * - h hL4 hR7 hR6 hc2_2 h1 hsumr1 hc9_1; omega
      · clear * - h1 hc1_0 hc1_1' hm1; omega
    · rcases h2 with h2 | h2
      · have h := nD2_c2 hr2 (by omega) (by rw [show p2.nextT = p0 from hcyc]; omega) hhi2 hlo2
        rw [show p2.nextT = p0 from hcyc] at h
        rcases hl2 with ⟨_, _, _, hL4, _, _, hR7, hR6, _, _, _⟩
        rw [hhi_8.2.2, hlo_2.2.2] at hL4; simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL4
        clear * - h hL4 hR7 hR6 hc2_0 h2 hsumr2 hc9_2; omega
      · clear * - h2 hc1_0 hc1_2' hm2; omega
  have hlen1 : p1.r = p0.r := by
    have := nT_len hr0; unfold DC.len at this; change 2 * p1.r + p1.m9 = 2 * p0.r + p0.m9 at this
    clear * - this hm1; omega
  have hlen2 : p2.r = p0.r := by
    have := nT_len hr1; unfold DC.len at this; change 2 * p2.r + p2.m9 = 2 * p1.r + p1.m9 at this
    clear * - this hlen1 hm1 hm2; omega
  have hS : p0.A7 + p0.A6 = p1.A7 + p1.A6 ∧ p1.A7 + p1.A6 = p2.A7 + p2.A6 := by
    have hsumr0 : p0.c9 + p0.A8 + p0.A7 + p0.A6 + p0.A5 = p0.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
    have hsumr1 : p1.c9 + p1.A8 + p1.A7 + p1.A6 + p1.A5 = p1.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
    have hsumr2 : p2.c9 + p2.A8 + p2.A7 + p2.A6 + p2.A5 = p2.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
    clear * - hsumr0 hsumr1 hsumr2 hlen1 hlen2 hc9_0 hc9_1 hc9_2 hA8_eq hA5_D; omega
  have ha0 := case1a_step_A7 D p0.A8 hm hA8_le_D p0 p1 hr0 rfl hm1 hc9_0 hhi_8.1 hlo_2.1 rfl hA5_D.1 hA5_D.2.1 rfl
  have ha1 := case1a_step_A7 D p0.A8 hm hA8_le_D p1 p2 hr1 hm1 hm2 hc9_1 hhi_8.2.1 hlo_2.2.1 hA8_eq.1.symm hA5_D.2.1 hA5_D.2.2 rfl
  have ha2 := case1a_step_A7 D p0.A8 hm hA8_le_D p2 p0 hr2 hm2 rfl hc9_2 hhi_8.2.2 hlo_2.2.2 (hA8_eq.1.trans hA8_eq.2).symm hA5_D.2.2 hA5_D.1 hcyc.symm
  have hA7_eq : p0.A7 = p1.A7 ∧ p1.A7 = p2.A7 := by clear * - ha0 ha1 ha2 hS; omega
  have hA6_eq : p0.A6 = p1.A6 := by clear * - hA7_eq hS; omega
  have hdc_eq : p0.dC = p1.dC := by
    have hhi0_8 := hhi_8.1; have hhi1_8 := hhi_8.2.1
    have hlo0_2 := hlo_2.1; have hlo1_2 := hlo_2.2.1
    have hA8_01 := hA8_eq.1; have hA7_01 := hA7_eq.1
    have hA5_0D := hA5_D.1; have hA5_1D := hA5_D.2.1
    clear * - hc9_0 hc9_1 hhi0_8 hhi1_8 hlo0_2 hlo1_2 hA8_01 hA7_01 hA6_eq hA5_0D hA5_1D hm1
    funext d; fin_cases d <;>
      simp only [DC.dC, hc9_0, hc9_1, hhi0_8, hhi1_8, hlo0_2, hlo1_2, hA8_01, hA7_01, hA6_eq, hA5_0D, hA5_1D, hm1] <;> rfl
  have hstep_eq : p1 = p2 := by
    change p0.nextT = p1.nextT
    rw [p0.nT_nC hr0, p1.nT_nC hr1, hdc_eq]
  have h01 : p0 = p1 := by
    have h1 : p2.nextT = p0 := hcyc
    have h2 : p2.nextT = p1.nextT := congrArg DC.nextT hstep_eq.symm
    exact h1.symm.trans (h2.trans hstep_eq.symm)
  exact hne1 h01.symm

private theorem c1b_123 (D : ℕ) (hm : 2 ≤ D) (q q' : DC)
    (hrq : 1 ≤ q.r) (hmq : q.m9 = D) (hmq' : q'.m9 = D) (hc9q : q.c9 = 0)
    (hhiq : 6 ≤ q.hi) (hhiq8 : q.hi ≤ 8) (hloq2 : 2 ≤ q.lo) (hloq4 : q.lo ≤ 4)
    (hA8q : q.A8 ≤ 1) (hhi8q : q.hi = 8 ↔ q.A8 = 1)
    (hA5q : q.A5 = 0 ∨ q.A5 = D) (hA6q : q.A5 = 0 → D ≤ q.A6)
    (hA5q' : q'.A5 = 0 ∨ q'.A5 = D) (hqq' : q' = q.nextT) :
    (3 ≤ q'.lo → q'.A7 ≤ D - (if q.lo = 2 then 1 else 0)) ∧
    (q.A5 = 0 → q.A8 = 1 → q.lo = 2 → q'.A5 = D) ∧
    (3 ≤ q.lo → q.A5 = 0 → q.A7 ≤ D - 1 → (q.hi = 8 ∨ 1 ≤ q.A7) → False) := by
  have hlq := nD2_lin hrq (by omega) (by rw [← hqq']; omega) (by omega) (by omega); rw [← hqq'] at hlq
  have hsumrq : q.c9 + q.A8 + q.A7 + q.A6 + q.A5 = q.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hA7q' : q'.A7 = q'.c7 + q'.c2 := rfl
  have hc7_eq := nD2_c7 hrq (by omega) (by rw [← hqq']; omega) hhiq hloq4; rw [← hqq'] at hc7_eq
  have hA5_eq := nD2_A5 hrq (by omega) (by rw [← hqq']; omega) hhiq hloq4; rw [← hqq'] at hA5_eq
  rcases hlq with ⟨hL1, hL2, hL3, hL4, hR9, hR8, hR7, _, _, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h3
    have hc2_0 : q'.c2 = 0 := (c0_lo (p := q')).2.1 (by omega)
    have hhi_cases : q.hi = 6 ∨ q.hi = 7 ∨ q.hi = 8 := by omega
    have hlo_cases : q.lo = 2 ∨ q.lo = 3 ∨ q.lo = 4 := by omega
    rcases hhi_cases with hhi | hhi | hhi <;> rcases hlo_cases with hlo | hlo | hlo <;>
      (rw [hhi] at hhi8q; rw [hlo] at ⊢; rw [hhi, hlo] at hL1 hL2 hL3
       simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero, true_iff, false_iff] at hL1 hL2 hL3 hhi8q ⊢
       have hL1n : pL q.dC 1 = 0 := by clear * - hL1 hc9q; omega
       have hL2n : pL q.dC 2 = if hlo_eq : q.lo = 2 then 1 else 0 := by clear * - hL2 hc9q hA8q hhi8q hlo; split_ifs <;> omega
       rw [hL1n, hL2n, hR9, hR8] at hc7_eq
       clear * - hA7q' hc7_eq hc2_0 hc9q hA8q hhi8q hmq hm hlo; split_ifs at hc7_eq <;> omega)
  · intro h0 h81 hl2
    have hA6 := hA6q h0
    have hh8 : q.hi = 8 := hhi8q.mpr h81
    rw [hh8, hl2] at hL2 hL3 hL4
    simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL2 hL3 hL4
    have hL2n : pL q.dC 2 = 1 := by clear * - hL2 hc9q h81; omega
    have hL3n : pL q.dC 3 = 1 + q.A7 := by clear * - hL3 hc9q h81; omega
    have hL4n : pL q.dC 4 = 1 + q.A7 + q.A6 := by clear * - hL4 hc9q h81; omega
    have hrn : q.r = 1 + q.A7 + q.A6 := by clear * - hsumrq hc9q h81 h0; omega
    rw [hL2n, hL3n, hL4n, hR9, hR8, hR7, hrn] at hA5_eq
    clear * - hA5_eq h81 hA6 hA5q' hc9q hmq hm; omega
  · intro hlo3 h0 h7lt hor
    have hA6 := hA6q h0
    have hlo_ne4 : q.lo ≠ 4 := fun h => by have := (c_lo hrq).2.2.2.2.2.1 h; unfold DC.A5 at h0; omega
    have hlo : q.lo = 3 := by omega
    have hhi_ne6_if : 1 ≤ q.A7 → q.hi = 6 → False := by
      intro h7p h6
      have hc7_0 : q.c7 = 0 := (c0_hi (p := q)).2.2.1 (by omega)
      have hc2_0 : q.c2 = 0 := (c0_lo (p := q)).2.1 (by omega)
      unfold DC.A7 at h7p; omega
    have hhi_cases : q.hi = 6 ∨ q.hi = 7 ∨ q.hi = 8 := by omega
    rcases hhi_cases with hhi | hhi | hhi
    · have h7p : 1 ≤ q.A7 := by omega
      exact hhi_ne6_if h7p hhi
    · rw [hhi] at hhi8q hor; rw [hhi, hlo] at hL2 hL3 hL4
      simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero, false_iff, false_or] at hL2 hL3 hL4 hhi8q hor
      have hL2n : pL q.dC 2 = 0 := by clear * - hL2 hc9q hA8q hhi8q; omega
      have hL3n : pL q.dC 3 = q.A7 := by clear * - hL3 hc9q hA8q hhi8q; omega
      have hL4n : pL q.dC 4 = q.A7 + q.A6 := by clear * - hL4 hc9q hA8q hhi8q; omega
      have hrn : q.r = q.A7 + q.A6 := by clear * - hsumrq hc9q hA8q hhi8q h0; omega
      rw [hL2n, hL3n, hL4n, hR9, hR8, hR7, hrn] at hA5_eq
      clear * - hA5_eq h7lt hor hA6 hA5q' hc9q hA8q hhi8q hmq hm; omega
    · rw [hhi] at hhi8q hor; rw [hhi, hlo] at hL2 hL3 hL4
      simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero, true_iff] at hL2 hL3 hL4 hhi8q
      have hL2n : pL q.dC 2 = 0 := by clear * - hL2 hc9q hhi8q; omega
      have hL3n : pL q.dC 3 = 2 + q.A7 := by clear * - hL3 hc9q hhi8q; omega
      have hL4n : pL q.dC 4 = 1 + q.A7 + q.A6 := by clear * - hL4 hc9q hhi8q; omega
      have hrn : q.r = 1 + q.A7 + q.A6 := by clear * - hsumrq hc9q hhi8q h0; omega
      rw [hL2n, hL3n, hL4n, hR9, hR8, hR7, hrn] at hA5_eq
      clear * - hA5_eq h7lt hA6 hA5q' hc9q hhi8q hmq hm; omega

private theorem c1b_4 (D : ℕ) (hm : 2 ≤ D) (q q' : DC)
    (hrq : 1 ≤ q.r) (hmq : q.m9 = D) (hmq' : q'.m9 = D) (hc9q : q.c9 = 0)
    (hhiq : 6 ≤ q.hi) (hhiq8 : q.hi ≤ 8) (hloq2 : 2 ≤ q.lo) (hloq4 : q.lo ≤ 4)
    (hA8q : q.A8 ≤ 1) (hhi8q : q.hi = 8 ↔ q.A8 = 1)
    (hA5q' : q'.A5 = 0 ∨ q'.A5 = D) (hqq' : q' = q.nextT)
    (hD : q.A5 = D) (h60 : q.A6 = 0) (h7le : q.A7 ≤ D) :
    q'.A5 = 0 ∧ q'.A7 ≤ D - 1 ∧ (q.A8 = 1 → q.lo = 2) := by
  have hlq := nD2_lin hrq (by omega) (by rw [← hqq']; omega) (by omega) (by omega); rw [← hqq'] at hlq
  have hsumrq : q.c9 + q.A8 + q.A7 + q.A6 + q.A5 = q.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hA7q' : q'.A7 = q'.c7 + q'.c2 := rfl
  have hc7_eq := nD2_c7 hrq (by omega) (by rw [← hqq']; omega) hhiq hloq4; rw [← hqq'] at hc7_eq
  have hc2_eq := nD2_c2 hrq (by omega) (by rw [← hqq']; omega) hhiq hloq4; rw [← hqq'] at hc2_eq
  have hA5_eq := nD2_A5 hrq (by omega) (by rw [← hqq']; omega) hhiq hloq4; rw [← hqq'] at hA5_eq
  rcases hlq with ⟨hL1, hL2, hL3, hL4, hR9, hR8, hR7, hR6, _, _, _⟩
  have hhi_ne6 : q.hi ≠ 6 := fun h => by have := (c_hi hrq).2.2.2.1 h; unfold DC.A6 at h60; omega
  have hlo_ne3 : q.lo ≠ 3 := fun h => by have := (c_lo hrq).2.2.2.2.2.2.1 h; unfold DC.A6 at h60; omega
  have h7pos : q.hi = 7 → 1 ≤ q.A7 := fun h => by have := (c_hi hrq).2.2.1 h; unfold DC.A7; omega
  have h7pos2 : q.lo = 2 → 1 ≤ q.A7 := fun h => by have := (c_lo hrq).2.2.2.2.2.2.2.1 h; unfold DC.A7; omega
  have hhi_cases : q.hi = 7 ∨ q.hi = 8 := by omega
  have hlo_cases : q.lo = 2 ∨ q.lo = 4 := by omega
  rcases hhi_cases with hhi | hhi <;> rcases hlo_cases with hlo | hlo <;>
    (have h7p : q.hi = 7 → 1 ≤ q.A7 := h7pos
     have h7p2 : q.lo = 2 → 1 ≤ q.A7 := h7pos2
     rw [hhi] at hhi8q h7p; rw [hlo] at h7p2; rw [hhi, hlo] at hL1 hL2 hL3 hL4
     simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero, eq_self, true_iff, false_iff] at hL1 hL2 hL3 hL4 hhi8q
     have hL1n : pL q.dC 1 = 0 := by clear * - hL1 hc9q; omega
     have hL2n : pL q.dC 2 = if q.lo = 2 then 1 else 0 := by clear * - hL2 hc9q hA8q hhi8q hlo; split_ifs <;> omega
     have hL3n : pL q.dC 3 = q.A8 + q.A7 - (if q.hi = 7 then 1 else 0) := by clear * - hL3 hc9q hA8q hhi8q hhi h7p; split_ifs <;> omega
     have hL4n : pL q.dC 4 = q.A8 + q.A7 + (if q.lo = 4 then 1 else 0) := by clear * - hL4 hc9q h60 hlo; split_ifs <;> omega
     have hrn : q.r = q.A8 + q.A7 + D := by clear * - hsumrq hc9q h60 hD; omega
     rw [hL4n, hR7, hR6, hrn] at hc2_eq
     rw [hL2n, hL3n, hL4n, hR9, hR8, hR7, hrn] at hA5_eq
     rw [hL1n, hL2n, hL3n, hR9, hR8] at hc7_eq
     simp only [hhi, hlo, eq_self, Nat.reduceEqDiff, ↓reduceIte, add_zero] at hc2_eq hA5_eq hc7_eq
     have hc2_0 : q'.c2 = 0 := by clear * - hc2_eq hD h60 hc9q hA8q hhi8q hmq hm; omega
     have hq5 : q'.A5 = 0 := by
       clear * - hA5_eq hD h60 h7le hA5q' hc9q hA8q hhi8q hmq hm hhi hlo h7p h7p2; omega
     have hA8_lo : q.A8 ≠ 1 ∨ q.lo = 2 := by
       clear * - hA5_eq hD h60 h7le hA5q' hc9q hA8q hhi8q hmq hm hhi hlo h7p h7p2; omega
     rcases hA8_lo with h80 | hl2
     · refine ⟨hq5, ?_, fun h => absurd h h80⟩
       clear * - hA7q' hc7_eq hc2_0 h80 hD h60 h7le hc9q hA8q hhi8q hmq hm hhi hlo h7p h7p2; omega
     · refine ⟨hq5, ?_, fun _ => hl2⟩
       clear * - hA7q' hc7_eq hc2_0 hl2 hD h60 h7le hc9q hA8q hhi8q hmq hm hhi hlo h7p h7p2; omega)

private theorem c1b_57 (D : ℕ) (hm : 2 ≤ D) (q q' : DC)
    (hrq : 1 ≤ q.r) (hmq : q.m9 = D) (hmq' : q'.m9 = D) (hc9q : q.c9 = 0)
    (hhiq : 6 ≤ q.hi) (hhiq8 : q.hi ≤ 8) (hloq2 : 2 ≤ q.lo) (hloq4 : q.lo ≤ 4)
    (hA8q : q.A8 ≤ 1) (hhi8q : q.hi = 8 ↔ q.A8 = 1)
    (hA5q : q.A5 = 0 ∨ q.A5 = D) (hA6q : q.A5 = 0 → D ≤ q.A6)
    (hA5q' : q'.A5 = 0 ∨ q'.A5 = D) (hqq' : q' = q.nextT) :
    (3 ≤ q'.lo → q'.A7 ≤ D - (if q.lo = 2 then 1 else 0)) ∧
    (q.A5 = 0 → q.A8 = 1 → q.lo = 2 → q'.A5 = D) ∧
    (3 ≤ q.lo → q.A5 = 0 → q.A7 ≤ D - 1 → (q.hi = 8 ∨ 1 ≤ q.A7) → False) ∧
    (q.A5 = D → q.A6 = 0 → q.A7 ≤ D → q'.A5 = 0 ∧ q'.A7 ≤ D - 1 ∧ (q.A8 = 1 → q.lo = 2)) := by
  have h123 := c1b_123 D hm q q' hrq hmq hmq' hc9q hhiq hhiq8 hloq2 hloq4 hA8q hhi8q hA5q hA6q hA5q' hqq'
  exact ⟨h123.1, h123.2.1, h123.2.2, fun hD h60 h7le =>
    c1b_4 D hm q q' hrq hmq hmq' hc9q hhiq hhiq8 hloq2 hloq4 hA8q hhi8q hA5q' hqq' hD h60 h7le⟩

private theorem c1b_011z_end {p0 p2 : DC} (h20 : p0 = p2.nextT)
    (hr2 : 1 ≤ p2.r) (hm : 2 ≤ p0.m9) (hm2 : p2.m9 = p0.m9)
    (hhi2 : 6 ≤ p2.hi) (hlo2 : p2.lo ≤ 4) (hlo2_ge3 : 3 ≤ p2.lo)
    (hc9_2 : p2.c9 = 0) (hA8_2 : p2.A8 = 1) (hh2_8 : p2.hi = 8)
    (hA50_D : p0.A5 = p0.m9) (hA52_D : p2.A5 = p0.m9)
    (hA7_2_lt : p2.A7 ≤ p0.m9 - 1) (hA62_bd : p0.m9 - 1 ≤ p2.A7 + p2.A6 ∧ p2.A7 + p2.A6 ≤ p0.m9)
    (hA70_ub : p0.A7 ≤ p0.m9) : False := by
  have hl2 := nD2_lin hr2 (by clear * - hm hm2; omega) (by rw [← h20]; clear * - hm2; omega) hhi2 hlo2; rw [← h20] at hl2
  have hA52_eq := nD2_A5 hr2 (by clear * - hm hm2; omega) (by rw [← h20]; clear * - hm2; omega) hhi2 hlo2; rw [← h20] at hA52_eq
  have hc7_0_eq := nD2_c7 hr2 (by clear * - hm hm2; omega) (by rw [← h20]; clear * - hm2; omega) hhi2 hlo2; rw [← h20] at hc7_0_eq
  have hc2_0_eq := nD2_c2 hr2 (by clear * - hm hm2; omega) (by rw [← h20]; clear * - hm2; omega) hhi2 hlo2; rw [← h20] at hc2_0_eq
  have hsumr2 : p2.c9 + p2.A8 + p2.A7 + p2.A6 + p2.A5 = p2.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hA70_def : p0.A7 = p0.c7 + p0.c2 := rfl
  rcases hl2 with ⟨hL1, hL2, hL3, hL4, hR9, hR8, hR7, hR6, _, _, _⟩
  have hlo2_cases : p2.lo = 3 ∨ p2.lo = 4 := by clear * - hlo2_ge3 hlo2; omega
  rcases hlo2_cases with hlo | hlo <;>
    (rw [hh2_8, hlo] at hL1 hL2 hL3 hL4; simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL1 hL2 hL3 hL4
     have hL1n : pL p2.dC 1 = 0 := by clear * - hL1 hc9_2; omega
     have hL2n : pL p2.dC 2 = 0 := by clear * - hL2 hc9_2 hA8_2; omega
     have hL3n : pL p2.dC 3 = 1 + p2.A7 + (if p2.lo = 3 then 1 else 0) := by clear * - hL3 hc9_2 hA8_2 hlo; split_ifs <;> omega
     have hL4n : pL p2.dC 4 = 1 + p2.A7 + p2.A6 + (if p2.lo = 4 then 1 else 0) := by clear * - hL4 hc9_2 hA8_2 hlo; split_ifs <;> omega
     have hrn2 : p2.r = 1 + p2.A7 + p2.A6 + p0.m9 := by clear * - hsumr2 hc9_2 hA8_2 hA52_D; omega
     rw [hL2n, hL3n, hL4n, hR9, hR8, hR7, hrn2] at hA52_eq
     rw [hL1n, hL2n, hL3n, hR9, hR8] at hc7_0_eq
     rw [hL4n, hR7, hR6, hrn2] at hc2_0_eq
     simp only [hlo, Nat.reduceEqDiff, ↓reduceIte, add_zero] at hA52_eq hc7_0_eq hc2_0_eq
     have h27 : 1 ≤ p2.A7 ∧ p2.A7 + p2.A6 = p0.m9 ∧ p2.lo = 4 := by
       clear * - hA52_eq hA50_D hA52_D hA8_2 hA7_2_lt hA62_bd hc9_2 hm hm2 hlo; omega
     clear * - hc7_0_eq hc2_0_eq hA70_def hA70_ub h27 hA8_2 hA7_2_lt hc9_2 hm hm2; omega)

private theorem c1b_011z {p0 p1 p2 : DC} (h01 : p1 = p0.nextT) (h12 : p2 = p1.nextT) (h20 : p0 = p2.nextT)
    (hr0 : 1 ≤ p0.r) (hr1 : 1 ≤ p1.r) (hr2 : 1 ≤ p2.r)
    (hm : 2 ≤ p0.m9) (hm1 : p1.m9 = p0.m9) (hm2 : p2.m9 = p0.m9)
    (hhi0 : 6 ≤ p0.hi) (hhi0_lt8 : p0.hi ≤ 7) (hhi1 : 6 ≤ p1.hi) (hhi2 : 6 ≤ p2.hi)
    (hlo0 : p0.lo ≤ 4) (hlo1 : p1.lo ≤ 4) (hlo2 : p2.lo ≤ 4)
    (hc9_0 : p0.c9 = 0) (hc9_1 : p1.c9 = 0) (hc9_2 : p2.c9 = 0)
    (hA8_0 : p0.A8 = 0) (hA8_1 : p1.A8 = 1) (hA8_2 : p2.A8 = 1)
    (hh1_8 : p1.hi = 8) (hh2_8 : p2.hi = 8)
    (hlo0_2 : p0.lo = 2) (hlo1_2 : p1.lo = 2) (hlo2_ge3 : 3 ≤ p2.lo)
    (hA5_or0 : p0.A5 = 0 ∨ p0.A5 = p0.m9) (hA51_0 : p1.A5 = 0) (hA52_D : p2.A5 = p0.m9)
    (hA6_ge0 : p0.A5 = 0 → p0.m9 ≤ p0.A6) (hA6_ge1 : p1.A5 = 0 → p0.m9 ≤ p1.A6)
    (hA7_2_lt : p2.A7 ≤ p0.m9 - 1) : False := by
  have hl0 := nD2_lin hr0 hm (by rw [← h01]; exact hm1) hhi0 hlo0; rw [← h01] at hl0
  have hl1 := nD2_lin hr1 (by clear * - hm hm1; omega) (by rw [← h12]; clear * - hm1 hm2; omega) hhi1 hlo1; rw [← h12] at hl1
  have hsumr2 : p2.c9 + p2.A8 + p2.A7 + p2.A6 + p2.A5 = p2.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hsumr0 : p0.c9 + p0.A8 + p0.A7 + p0.A6 + p0.A5 = p0.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hsumr1 : p1.c9 + p1.A8 + p1.A7 + p1.A6 + p1.A5 = p1.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hlen1 : p1.r = p0.r := by
    have := nT_len hr0; rw [← h01] at this; unfold DC.len at this; clear * - this hm1; omega
  have hlen2 : p2.r = p0.r := by
    have := nT_len hr1; rw [← h12] at this; unfold DC.len at this; clear * - this hlen1 hm1 hm2; omega
  have hA71_eq : p1.A7 = p0.m9 - 1 ∨ p1.A7 = p0.m9 := by
    have h := nD2_A5 hr1 (by clear * - hm hm1; omega) (by rw [← h12]; clear * - hm1 hm2; omega) hhi1 hlo1; rw [← h12] at h
    have hA61 := hA6_ge1 hA51_0
    rcases hl1 with ⟨_, hL2, hL3, hL4, hR9, hR8, hR7, _, _, _, _⟩
    rw [hh1_8, hlo1_2] at hL2 hL3 hL4; simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL2 hL3 hL4
    have hL2n : pL p1.dC 2 = 1 := by clear * - hL2 hc9_1 hA8_1; omega
    have hL3n : pL p1.dC 3 = 1 + p1.A7 := by clear * - hL3 hc9_1 hA8_1; omega
    have hL4n : pL p1.dC 4 = 1 + p1.A7 + p1.A6 := by clear * - hL4 hc9_1 hA8_1; omega
    have hrn : p1.r = 1 + p1.A7 + p1.A6 := by clear * - hsumr1 hc9_1 hA8_1 hA51_0; omega
    rw [hL2n, hL3n, hL4n, hR9, hR8, hR7, hrn] at h
    clear * - h hA52_D hA8_1 hA61 hc9_1 hm hm1; omega
  have hA50_eq := nD2_A5 hr0 hm (by rw [← h01]; exact hm1) hhi0 hlo0; rw [← h01] at hA50_eq
  have hA70_ge1 : 1 ≤ p0.A7 := by have := (c_lo hr0).2.2.2.2.2.2.2.1 hlo0_2; unfold DC.A7; omega
  have hA70_lt : p0.A7 + p0.A6 ≤ p0.m9 + 1 := by
    rcases hl0 with ⟨_, hL2, hL3, hL4, hR9, hR8, hR7, _, _, _, _⟩
    have hhi_cases : p0.hi = 6 ∨ p0.hi = 7 := by clear * - hhi0 hhi0_lt8; omega
    rcases hhi_cases with hhi | hhi <;>
      (rw [hhi, hlo0_2] at hL2 hL3 hL4; simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL2 hL3 hL4
       have hL2n : pL p0.dC 2 = 1 := by clear * - hL2 hc9_0 hA8_0; omega
       have hL3n : pL p0.dC 3 = p0.A7 - (if p0.hi = 7 then 1 else 0) := by clear * - hL3 hc9_0 hA8_0 hhi hA70_ge1; split_ifs <;> omega
       have hL4n : pL p0.dC 4 = p0.A7 + p0.A6 - (if p0.hi = 6 then 1 else 0) := by clear * - hL4 hc9_0 hA8_0 hhi hA70_ge1; split_ifs <;> omega
       rw [hL2n, hL3n, hL4n, hR9, hR8, hR7] at hA50_eq
       simp only [hhi, Nat.reduceEqDiff, ↓reduceIte] at hA50_eq
       rcases hA5_or0 with h0 | hD
       · have hA60 := hA6_ge0 h0
         have hrn : p0.r = p0.A7 + p0.A6 := by clear * - hsumr0 hc9_0 hA8_0 h0; omega
         rw [hrn] at hA50_eq
         clear * - hA50_eq hA51_0 hA8_0 hA60 hA70_ge1 hc9_0 hm; omega
       · have hrn : p0.r = p0.A7 + p0.A6 + p0.m9 := by clear * - hsumr0 hc9_0 hA8_0 hD; omega
         rw [hrn] at hA50_eq
         clear * - hA50_eq hA51_0 hA8_0 hA70_ge1 hc9_0 hm; omega)
  have hA50_D : p0.A5 = p0.m9 := by have hA61 := hA6_ge1 hA51_0; clear * - hA5_or0 hA61 hA51_0 hA71_eq hA8_0 hA8_1 hc9_0 hc9_1 hsumr0 hsumr1 hlen1 hA70_lt hm; omega
  have hA62_bd : p0.m9 - 1 ≤ p2.A7 + p2.A6 ∧ p2.A7 + p2.A6 ≤ p0.m9 := by
    have hA61 := hA6_ge1 hA51_0; clear * - hA61 hA51_0 hA71_eq hA8_0 hA8_1 hA8_2 hc9_0 hc9_1 hc9_2 hA50_D hA52_D hsumr0 hsumr1 hsumr2 hlen1 hlen2 hA70_lt hm; omega
  have hA60_pos : p0.hi = 6 → 1 ≤ p0.A6 := fun h => by have := (c_hi hr0).2.2.2.1 h; unfold DC.A6; omega
  have hA70_ub : p0.A7 ≤ p0.m9 := by
    rcases hl0 with ⟨_, hL2, hL3, hL4, hR9, hR8, hR7, _, _, _, _⟩
    have hhi_cases : p0.hi = 6 ∨ p0.hi = 7 := by clear * - hhi0 hhi0_lt8; omega
    rcases hhi_cases with hhi | hhi <;>
      (rw [hhi, hlo0_2] at hL2 hL3 hL4; simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL2 hL3 hL4
       have hL2n : pL p0.dC 2 = 1 := by clear * - hL2 hc9_0 hA8_0; omega
       have hL3n : pL p0.dC 3 = p0.A7 - (if p0.hi = 7 then 1 else 0) := by clear * - hL3 hc9_0 hA8_0 hhi hA70_ge1; split_ifs <;> omega
       have hL4n : pL p0.dC 4 = p0.A7 + p0.A6 - (if p0.hi = 6 then 1 else 0) := by clear * - hL4 hc9_0 hA8_0 hhi hA70_ge1; split_ifs <;> omega
       have hrn : p0.r = p0.A7 + p0.A6 + p0.m9 := by clear * - hsumr0 hc9_0 hA8_0 hA50_D; omega
       rw [hL2n, hL3n, hL4n, hR9, hR8, hR7, hrn] at hA50_eq
       simp only [hhi, Nat.reduceEqDiff, ↓reduceIte] at hA50_eq
       have h6p : p0.hi = 6 → 1 ≤ p0.A6 := hA60_pos
       clear * - hA50_eq hA51_0 hA8_0 hA70_ge1 h6p hc9_0 hm hhi; omega)
  exact c1b_011z_end h20 hr2 hm hm2 hhi2 hlo2 hlo2_ge3 hc9_2 hA8_2 hh2_8 hA50_D hA52_D hA7_2_lt hA62_bd hA70_ub

private theorem c1b_011D {p0 p1 p2 : DC} (h01 : p1 = p0.nextT) (h12 : p2 = p1.nextT) (h20 : p0 = p2.nextT)
    (hr0 : 1 ≤ p0.r) (hr1 : 1 ≤ p1.r) (hr2 : 1 ≤ p2.r)
    (hm : 2 ≤ p0.m9) (hm1 : p1.m9 = p0.m9) (hm2 : p2.m9 = p0.m9)
    (hhi0 : 6 ≤ p0.hi) (hhi0_lt8 : p0.hi ≤ 7) (hhi1 : 6 ≤ p1.hi) (hhi2 : 6 ≤ p2.hi)
    (hlo0 : p0.lo ≤ 4) (hlo1 : p1.lo ≤ 4) (hlo2 : p2.lo ≤ 4)
    (hc9_0 : p0.c9 = 0) (hc9_1 : p1.c9 = 0) (hc9_2 : p2.c9 = 0)
    (hA8_0 : p0.A8 = 0) (hA8_1 : p1.A8 = 1) (hA8_2 : p2.A8 = 1)
    (hh1_8 : p1.hi = 8) (hh2_8 : p2.hi = 8)
    (hlo0_2 : p0.lo = 2) (hlo1_2 : p1.lo = 2) (hlo2_ge3 : 3 ≤ p2.lo)
    (hA5_or : (p0.A5 = 0 ∨ p0.A5 = p0.m9) ∧ (p1.A5 = 0 ∨ p1.A5 = p0.m9) ∧ (p2.A5 = 0 ∨ p2.A5 = p0.m9))
    (hA51_D : p1.A5 = p0.m9) (hA61_0 : p1.A6 = 0)
    (hA7_2_lt : p2.A7 ≤ p0.m9 - 1) (h71 : ¬p1.A7 ≤ p0.m9) : False := by
  have hl0 := nD2_lin hr0 hm (by rw [← h01]; exact hm1) hhi0 hlo0; rw [← h01] at hl0
  have hl1 := nD2_lin hr1 (by clear * - hm hm1; omega) (by rw [← h12]; clear * - hm1 hm2; omega) hhi1 hlo1; rw [← h12] at hl1
  have hl2 := nD2_lin hr2 (by clear * - hm hm2; omega) (by rw [← h20]; clear * - hm2; omega) hhi2 hlo2; rw [← h20] at hl2
  have hA71_ub : p1.A7 ≤ 2 * p0.m9 ∧ (p1.A7 = 2 * p0.m9 → p0.m9 ≤ p0.A7 ∧ p0.m9 + 1 ≤ p0.A6 ∧ p0.A5 = p0.m9) := by
    have h1 := nD2_c7 hr0 hm (by rw [← h01]; exact hm1) hhi0 hlo0; rw [← h01] at h1
    have h2 := nD2_c2 hr0 hm (by rw [← h01]; exact hm1) hhi0 hlo0; rw [← h01] at h2
    have hdef : p1.A7 = p1.c7 + p1.c2 := rfl
    have hsumr0 : p0.c9 + p0.A8 + p0.A7 + p0.A6 + p0.A5 = p0.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
    have hA70_ge1 : 1 ≤ p0.A7 := by have := (c_lo hr0).2.2.2.2.2.2.2.1 hlo0_2; unfold DC.A7; omega
    rcases hl0 with ⟨hL1, hL2, hL3, hL4, hR9, hR8, hR7, hR6, _, _, _⟩
    have hhi_cases : p0.hi = 6 ∨ p0.hi = 7 := by clear * - hhi0 hhi0_lt8; omega
    rcases hhi_cases with hhi | hhi <;>
      (rw [hhi, hlo0_2] at hL1 hL2 hL3 hL4; simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL1 hL2 hL3 hL4
       have hL1n : pL p0.dC 1 = 0 := by clear * - hL1 hc9_0; omega
       have hL2n : pL p0.dC 2 = 1 := by clear * - hL2 hc9_0 hA8_0; omega
       have hL3n : pL p0.dC 3 = p0.A7 - (if p0.hi = 7 then 1 else 0) := by clear * - hL3 hc9_0 hA8_0 hhi hA70_ge1; split_ifs <;> omega
       have hL4n : pL p0.dC 4 = p0.A7 + p0.A6 - (if p0.hi = 6 then 1 else 0) := by clear * - hL4 hc9_0 hA8_0 hhi hA70_ge1; split_ifs <;> omega
       have hR9n : sR p0.dC 9 = p0.m9 := by clear * - hR9 hc9_0; omega
       have hR8n : sR p0.dC 8 = p0.m9 := by clear * - hR8 hc9_0 hA8_0; omega
       have hR7n : sR p0.dC 7 = p0.A7 + p0.m9 := by clear * - hR7 hc9_0 hA8_0; omega
       have hR6n : sR p0.dC 6 = p0.A7 + p0.A6 + p0.m9 := by clear * - hR6 hc9_0 hA8_0; omega
       have hrn : p0.r = p0.A7 + p0.A6 + p0.A5 := by clear * - hsumr0 hc9_0 hA8_0; omega
       rw [hL1n, hL2n, hL3n, hR9n, hR8n] at h1
       rw [hL4n, hR7n, hR6n, hrn] at h2
       simp only [hhi, Nat.reduceEqDiff, ↓reduceIte] at h1 h2
       have hA50 := hA5_or.1
       clear * - h1 h2 hdef hA50 hm; omega)
  have hA52_eq := nD2_A5 hr1 (by clear * - hm hm1; omega) (by rw [← h12]; clear * - hm1 hm2; omega) hhi1 hlo1; rw [← h12] at hA52_eq
  have hsumr1 : p1.c9 + p1.A8 + p1.A7 + p1.A6 + p1.A5 = p1.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  rcases hl1 with ⟨_, hL2, hL3, hL4, hR9, hR8, hR7, _, _, _, _⟩
  rw [hh1_8, hlo1_2] at hL2 hL3 hL4; simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL2 hL3 hL4
  have hL2n : pL p1.dC 2 = 1 := by clear * - hL2 hc9_1 hA8_1; omega
  have hL3n : pL p1.dC 3 = 1 + p1.A7 := by clear * - hL3 hc9_1 hA8_1; omega
  have hL4n : pL p1.dC 4 = 1 + p1.A7 := by clear * - hL4 hc9_1 hA8_1 hA61_0; omega
  have hrn : p1.r = 1 + p1.A7 + p0.m9 := by clear * - hsumr1 hc9_1 hA8_1 hA61_0 hA51_D; omega
  rw [hL2n, hL3n, hL4n, hR9, hR8, hR7, hrn] at hA52_eq
  have h71_2D : p1.A7 = 2 * p0.m9 ∧ p2.A5 = p0.m9 := by clear * - hA52_eq h71 hA71_ub hA8_1 hA5_or hc9_1 hm hm1; omega
  have h0_vals := hA71_ub.2 h71_2D.1
  have hsumr0 : p0.c9 + p0.A8 + p0.A7 + p0.A6 + p0.A5 = p0.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hsumr2 : p2.c9 + p2.A8 + p2.A7 + p2.A6 + p2.A5 = p2.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hr01 : p1.r = p0.r := by
    have := nT_len hr0; rw [← h01] at this; unfold DC.len at this; clear * - this hm1; omega
  have hr12 : p2.r = p1.r := by
    have := nT_len hr1; rw [← h12] at this; unfold DC.len at this; clear * - this hm1 hm2; omega
  have hA70_D : p0.A7 = p0.m9 := by clear * - h0_vals hsumr0 hr01 hrn h71_2D hc9_0 hA8_0; omega
  have hA70_def : p0.A7 = p0.c7 + p0.c2 := rfl
  have hA50_2 := nD2_A5 hr2 (by clear * - hm hm2; omega) (by rw [← h20]; clear * - hm2; omega) hhi2 hlo2; rw [← h20] at hA50_2
  have hc70_2 := nD2_c7 hr2 (by clear * - hm hm2; omega) (by rw [← h20]; clear * - hm2; omega) hhi2 hlo2; rw [← h20] at hc70_2
  have hc20_2 := nD2_c2 hr2 (by clear * - hm hm2; omega) (by rw [← h20]; clear * - hm2; omega) hhi2 hlo2; rw [← h20] at hc20_2
  rcases hl2 with ⟨hL1, hL2, hL3, hL4, hR9, hR8, hR7, hR6, _, _, _⟩
  have hlo2_cases : p2.lo = 3 ∨ p2.lo = 4 := by clear * - hlo2_ge3 hlo2; omega
  rcases hlo2_cases with hlo | hlo <;>
    (rw [hh2_8, hlo] at hL1 hL2 hL3 hL4; simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL1 hL2 hL3 hL4
     have hL1n : pL p2.dC 1 = 0 := by clear * - hL1 hc9_2; omega
     have hL2n : pL p2.dC 2 = 0 := by clear * - hL2 hc9_2 hA8_2; omega
     have hL3n : pL p2.dC 3 = 1 + p2.A7 + (if p2.lo = 3 then 1 else 0) := by clear * - hL3 hc9_2 hA8_2 hlo; split_ifs <;> omega
     have hL4n : pL p2.dC 4 = 1 + 2 * p0.m9 + (if p2.lo = 4 then 1 else 0) := by clear * - hL4 hc9_2 hA8_2 hsumr2 hr12 hrn h71_2D hlo; split_ifs <;> omega
     have hrn2 : p2.r = 1 + 3 * p0.m9 := by clear * - hr12 hrn h71_2D; omega
     rw [hL2n, hL3n, hL4n, hR9, hR8, hR7, hrn2] at hA50_2
     rw [hL1n, hL2n, hL3n, hR9, hR8] at hc70_2
     rw [hL4n, hR7, hR6, hrn2] at hc20_2
     simp only [hlo, Nat.reduceEqDiff, ↓reduceIte, add_zero] at hA50_2 hc70_2 hc20_2
     have h2A7 : p2.A7 = p0.m9 - 1 ∧ p2.lo = 4 := by
       clear * - hA50_2 h0_vals hA8_2 hA7_2_lt hc9_2 hm hm2 hlo; omega
     clear * - hc70_2 hc20_2 hA70_def hA70_D h2A7 hA8_2 hsumr2 hrn2 h71_2D hc9_2 hm hm2; omega)

private theorem c1b_z7 (D : ℕ) (hm : 2 ≤ D) (q q' : DC)
    (hrq : 1 ≤ q.r) (hmq : q.m9 = D) (hmq' : q'.m9 = D) (hc9q : q.c9 = 0)
    (hhiq : 6 ≤ q.hi) (hhiq7 : q.hi ≤ 7) (hloq3 : 3 ≤ q.lo) (hloq4 : q.lo ≤ 4) (hloq'3 : 3 ≤ q'.lo)
    (hA8q : q.A8 = 0) (hA7q : q.A7 = 0) (hA5q : q.A5 = 0) (hA6q : D ≤ q.A6)
    (hA5q' : q'.A5 = 0 ∨ q'.A5 = D) (hqq' : q' = q.nextT) : q'.A5 = 0 ∧ q'.A7 = 1 := by
  have hlq := nD2_lin hrq (by omega) (by rw [← hqq']; omega) hhiq hloq4; rw [← hqq'] at hlq
  have hlo3 : q.lo = 3 := by
    have : q.c4 = 0 := by unfold DC.A5 at hA5q; omega
    have : q.lo ≠ 4 := fun h => by have := (c_lo hrq).2.2.2.2.2.1 h; omega
    omega
  have hhi6 : q.hi = 6 := by
    have : q.c7 = 0 := by unfold DC.A7 at hA7q; omega
    have : q.hi ≠ 7 := fun h => by have := (c_hi hrq).2.2.1 h; omega
    omega
  have hc2' : q'.c2 = 0 := (c0_lo (p := q')).2.1 (by omega)
  have hc7' := nD2_c7 hrq (by omega) (by rw [← hqq']; omega) hhiq hloq4; rw [← hqq'] at hc7'
  have hA5' := nD2_A5 hrq (by omega) (by rw [← hqq']; omega) hhiq hloq4; rw [← hqq'] at hA5'
  have hsumrq : q.c9 + q.A8 + q.A7 + q.A6 + q.A5 = q.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hdef : q'.A7 = q'.c7 + q'.c2 := rfl
  rcases hlq with ⟨hL1, hL2, hL3, hL4, hR9, hR8, hR7, _, _, _, _⟩
  rw [hhi6, hlo3] at hL1 hL2 hL3 hL4; simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL1 hL2 hL3 hL4
  have hL1n : pL q.dC 1 = 0 := by clear * - hL1 hc9q; omega
  have hL2n : pL q.dC 2 = 0 := by clear * - hL2 hc9q hA8q; omega
  have hL3n : pL q.dC 3 = 1 := by clear * - hL3 hc9q hA8q hA7q; omega
  have hL4n : pL q.dC 4 = q.A6 - 1 := by clear * - hL4 hc9q hA8q hA7q; omega
  have hrn : q.r = q.A6 := by clear * - hsumrq hc9q hA8q hA7q hA5q; omega
  rw [hL1n, hL2n, hL3n, hR9, hR8] at hc7'
  rw [hL2n, hL3n, hL4n, hR9, hR8, hR7, hrn] at hA5'
  exact ⟨by clear * - hA5' hA5q' hA6q hA8q hA7q hc9q hmq hm; omega,
         by clear * - hdef hc7' hc2' hA8q hc9q hmq hm; omega⟩

private theorem c1b_000 {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hr1 : 1 ≤ p0.nextT.r) (hr2 : 1 ≤ p0.nextT.nextT.r)
    (hcyc : p0.nextT.nextT.nextT = p0)
    (hm : 2 ≤ p0.m9) (hm1 : p0.nextT.m9 = p0.m9) (hm2 : p0.nextT.nextT.m9 = p0.m9)
    (hhi0 : 6 ≤ p0.hi) (hhi0_lt8 : p0.hi ≤ 7) (hhi1 : 6 ≤ p0.nextT.hi) (hhi1_lt9 : p0.nextT.hi < 9)
    (hhi2 : 6 ≤ p0.nextT.nextT.hi) (hhi2_lt9 : p0.nextT.nextT.hi < 9)
    (hlo0 : p0.lo ≤ 4) (hlo1 : p0.nextT.lo ≤ 4) (hlo2 : p0.nextT.nextT.lo ≤ 4)
    (hlo0_ge3 : 3 ≤ p0.lo) (hlo1_ge3 : 3 ≤ p0.nextT.lo) (hlo2_ge3 : 3 ≤ p0.nextT.nextT.lo)
    (hc9_0 : p0.c9 = 0) (hc9_1 : p0.nextT.c9 = 0) (hc9_2 : p0.nextT.nextT.c9 = 0)
    (hA8_0 : p0.A8 = 0) (hA8_1 : p0.nextT.A8 = 0) (hA8_2 : p0.nextT.nextT.A8 = 0)
    (hhi1_8 : p0.nextT.hi = 8 ↔ p0.nextT.A8 = 1) (hhi2_8 : p0.nextT.nextT.hi = 8 ↔ p0.nextT.nextT.A8 = 1)
    (hA5_or : (p0.A5 = 0 ∨ p0.A5 = p0.m9) ∧ (p0.nextT.A5 = 0 ∨ p0.nextT.A5 = p0.m9) ∧ (p0.nextT.nextT.A5 = 0 ∨ p0.nextT.nextT.A5 = p0.m9))
    (hA6_ge : (p0.A5 = 0 → p0.m9 ≤ p0.A6) ∧ (p0.nextT.A5 = 0 → p0.m9 ≤ p0.nextT.A6) ∧ (p0.nextT.nextT.A5 = 0 → p0.m9 ≤ p0.nextT.nextT.A6))
    (hs0 : (3 ≤ p0.nextT.lo → p0.nextT.A7 ≤ p0.m9 - (if p0.lo = 2 then 1 else 0)) ∧
           (p0.A5 = 0 → p0.A8 = 1 → p0.lo = 2 → p0.nextT.A5 = p0.m9) ∧
           (3 ≤ p0.lo → p0.A5 = 0 → p0.A7 ≤ p0.m9 - 1 → (p0.hi = 8 ∨ 1 ≤ p0.A7) → False) ∧
           (p0.A5 = p0.m9 → p0.A6 = 0 → p0.A7 ≤ p0.m9 → p0.nextT.A5 = 0 ∧ p0.nextT.A7 ≤ p0.m9 - 1 ∧ (p0.A8 = 1 → p0.lo = 2)))
    (hs1 : (3 ≤ p0.nextT.nextT.lo → p0.nextT.nextT.A7 ≤ p0.m9 - (if p0.nextT.lo = 2 then 1 else 0)) ∧
           (p0.nextT.A5 = 0 → p0.nextT.A8 = 1 → p0.nextT.lo = 2 → p0.nextT.nextT.A5 = p0.m9) ∧
           (3 ≤ p0.nextT.lo → p0.nextT.A5 = 0 → p0.nextT.A7 ≤ p0.m9 - 1 → (p0.nextT.hi = 8 ∨ 1 ≤ p0.nextT.A7) → False) ∧
           (p0.nextT.A5 = p0.m9 → p0.nextT.A6 = 0 → p0.nextT.A7 ≤ p0.m9 → p0.nextT.nextT.A5 = 0 ∧ p0.nextT.nextT.A7 ≤ p0.m9 - 1 ∧ (p0.nextT.A8 = 1 → p0.nextT.lo = 2)))
    (hs2 : (3 ≤ p0.lo → p0.A7 ≤ p0.m9 - (if p0.nextT.nextT.lo = 2 then 1 else 0)) ∧
           (p0.nextT.nextT.A5 = 0 → p0.nextT.nextT.A8 = 1 → p0.nextT.nextT.lo = 2 → p0.A5 = p0.m9) ∧
           (3 ≤ p0.nextT.nextT.lo → p0.nextT.nextT.A5 = 0 → p0.nextT.nextT.A7 ≤ p0.m9 - 1 → (p0.nextT.nextT.hi = 8 ∨ 1 ≤ p0.nextT.nextT.A7) → False) ∧
           (p0.nextT.nextT.A5 = p0.m9 → p0.nextT.nextT.A6 = 0 → p0.nextT.nextT.A7 ≤ p0.m9 → p0.A5 = 0 ∧ p0.A7 ≤ p0.m9 - 1 ∧ (p0.nextT.nextT.A8 = 1 → p0.nextT.nextT.lo = 2)))
    (hc2_zero_imp : ∀ (q q' : DC),
      1 ≤ q.r → q.m9 = p0.m9 → q'.m9 = p0.m9 → q.c9 = 0 → 6 ≤ q.hi → q.hi ≤ 8 → 2 ≤ q.lo → q.lo ≤ 4 →
      q.A5 = p0.m9 → 3 ≤ q'.lo → q' = q.nextT → q.A6 = 0) : False := by
  set D := p0.m9; set p1 := p0.nextT; set p2 := p1.nextT
  have hhi1_lt8 : p1.hi ≤ 7 := by have : p1.hi ≠ 8 := (fun h => by have := hhi1_8.mp h; omega); omega
  have hhi2_lt8 : p2.hi ≤ 7 := by have : p2.hi ≠ 8 := (fun h => by have := hhi2_8.mp h; omega); omega
  have hA7_le : p0.A7 ≤ D ∧ p1.A7 ≤ D ∧ p2.A7 ≤ D :=
    ⟨by have := hs2.1 hlo0_ge3; rw [if_neg (by omega)] at this; exact this,
     by have := hs0.1 hlo1_ge3; rw [if_neg (by omega)] at this; exact this,
     by have := hs1.1 hlo2_ge3; rw [if_neg (by omega)] at this; exact this⟩
  have hno_lt0 : p0.A5 = 0 → p0.A7 ≤ D - 1 → False := by
    intro h5 h7; by_cases hp : 1 ≤ p0.A7
    · exact hs0.2.2.1 hlo0_ge3 h5 h7 (Or.inr hp)
    · have hz := c1b_z7 D hm p0 p1 hr0 rfl hm1 hc9_0 hhi0 hhi0_lt8 hlo0_ge3 hlo0 hlo1_ge3 hA8_0 (by omega) h5 (hA6_ge.1 h5) hA5_or.2.1 rfl
      exact hs1.2.2.1 hlo1_ge3 hz.1 (by omega) (Or.inr (by omega))
  have hno_lt1 : p1.A5 = 0 → p1.A7 ≤ D - 1 → False := by
    intro h5 h7; by_cases hp : 1 ≤ p1.A7
    · exact hs1.2.2.1 hlo1_ge3 h5 h7 (Or.inr hp)
    · have hz := c1b_z7 D hm p1 p2 hr1 hm1 hm2 hc9_1 hhi1 hhi1_lt8 hlo1_ge3 hlo1 hlo2_ge3 hA8_1 (by omega) h5 (hA6_ge.2.1 h5) hA5_or.2.2 rfl
      exact hs2.2.2.1 hlo2_ge3 hz.1 (by omega) (Or.inr (by omega))
  have hno_lt2 : p2.A5 = 0 → p2.A7 ≤ D - 1 → False := by
    intro h5 h7; by_cases hp : 1 ≤ p2.A7
    · exact hs2.2.2.1 hlo2_ge3 h5 h7 (Or.inr hp)
    · have hz := c1b_z7 D hm p2 p0 hr2 hm2 rfl hc9_2 hhi2 hhi2_lt8 hlo2_ge3 hlo2 hlo0_ge3 hA8_2 (by omega) h5 (hA6_ge.2.2 h5) hA5_or.1 hcyc.symm
      exact hs0.2.2.1 hlo0_ge3 hz.1 (by omega) (Or.inr (by omega))
  have hA5_all0 : p0.A5 = 0 ∧ p1.A5 = 0 ∧ p2.A5 = 0 :=
    ⟨by rcases hA5_or.1 with h | h; exact h
        have h60 := hc2_zero_imp p0 p1 hr0 rfl hm1 hc9_0 hhi0 (by omega) (by omega) hlo0 h hlo1_ge3 rfl
        have hn := hs0.2.2.2 h h60 hA7_le.1; exact False.elim (hno_lt1 hn.1 hn.2.1),
     by rcases hA5_or.2.1 with h | h; exact h
        have h60 := hc2_zero_imp p1 p2 hr1 hm1 hm2 hc9_1 hhi1 (by omega) (by omega) hlo1 h hlo2_ge3 rfl
        have hn := hs1.2.2.2 h h60 hA7_le.2.1; exact False.elim (hno_lt2 hn.1 hn.2.1),
     by rcases hA5_or.2.2 with h | h; exact h
        have h60 := hc2_zero_imp p2 p0 hr2 hm2 rfl hc9_2 hhi2 (by omega) (by omega) hlo2 h hlo0_ge3 hcyc.symm
        have hn := hs2.2.2.2 h h60 hA7_le.2.2; exact False.elim (hno_lt0 hn.1 hn.2.1)⟩
  have hD : p0.A7 = D := by by_contra hne; exact hno_lt0 hA5_all0.1 (by omega)
  have hA60 := hA6_ge.1 hA5_all0.1
  have hA5_eq := nD2_A5 hr0 hm hm1 hhi0 hlo0; change p1.A5 = _ at hA5_eq
  have hl0 := nD2_lin hr0 hm hm1 hhi0 hlo0; rw [show p0.nextT = p1 from rfl] at hl0
  have hsumr0 : p0.c9 + p0.A8 + p0.A7 + p0.A6 + p0.A5 = p0.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
  have hlo0_3 : p0.lo = 3 := by
    have : p0.c4 = 0 := by unfold DC.A5 at hA5_all0; omega
    have : p0.lo ≠ 4 := fun h => by have := (c_lo hr0).2.2.2.2.2.1 h; omega
    omega
  rcases hl0 with ⟨_, hL2, hL3, hL4, hR9, hR8, hR7, _, _, _, _⟩
  have hhi_cases : p0.hi = 6 ∨ p0.hi = 7 := by omega
  rcases hhi_cases with hhi | hhi <;>
    (rw [hhi, hlo0_3] at hL2 hL3 hL4; simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hL2 hL3 hL4
     have hL2n : pL p0.dC 2 = 0 := by clear * - hL2 hc9_0 hA8_0; omega
     have hL3n : pL p0.dC 3 = D + (if p0.hi = 6 then 1 else 0) := by clear * - hL3 hc9_0 hA8_0 hD hhi; split_ifs <;> omega
     have hL4n : pL p0.dC 4 = D + p0.A6 - (if p0.hi = 6 then 1 else 0) := by clear * - hL4 hc9_0 hA8_0 hD hhi hm; split_ifs <;> omega
     have hrn : p0.r = D + p0.A6 := by clear * - hsumr0 hc9_0 hA8_0 hD hA5_all0; omega
     rw [hL2n, hL3n, hL4n, hR9, hR8, hR7, hrn] at hA5_eq
     simp only [hhi, Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hA5_eq
     clear * - hA5_eq hD hA60 hA5_all0 hA8_0 hc9_0 hm; omega)

private theorem nc3_D2_1b {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hr1 : 1 ≤ p0.nextT.r) (hr2 : 1 ≤ p0.nextT.nextT.r)
    (hcyc : p0.nextT.nextT.nextT = p0)
    (hm : 2 ≤ p0.m9) (hm1 : p0.nextT.m9 = p0.m9) (hm2 : p0.nextT.nextT.m9 = p0.m9)
    (hhi0 : 6 ≤ p0.hi) (hhi1 : 6 ≤ p0.nextT.hi) (hhi2 : 6 ≤ p0.nextT.nextT.hi)
    (hlo0 : p0.lo ≤ 4) (hlo1 : p0.nextT.lo ≤ 4) (hlo2 : p0.nextT.nextT.lo ≤ 4)
    (hc9_0 : p0.c9 = 0) (hc9_1 : p0.nextT.c9 = 0) (hc9_2 : p0.nextT.nextT.c9 = 0)
    (hA8_0 : p0.A8 = 0) : False := by
  set D := p0.m9
  set p1 := p0.nextT
  set p2 := p1.nextT
  have hl0 := nD2_lin hr0 hm hm1 hhi0 hlo0
  have hl1 := nD2_lin hr1 (by omega) (by change p2.m9 = p1.m9; omega) hhi1 hlo1
  have hl2 := nD2_lin hr2 (by omega) (by rw [show p2.nextT = p0 from hcyc]; omega) hhi2 hlo2
  rw [show p0.nextT = p1 from rfl] at hl0
  rw [show p1.nextT = p2 from rfl] at hl1
  rw [show p2.nextT = p0 from hcyc] at hl2
  have hlo0_ge : 1 ≤ p0.lo := lo1 (p := p0)
  have hlo1_ge : 1 ≤ p1.lo := lo1 (p := p1)
  have hlo2_ge : 1 ≤ p2.lo := lo1 (p := p2)
  have hhi_lt9 : p0.hi < 9 ∧ p1.hi < 9 ∧ p2.hi < 9 :=
    ⟨by by_contra h; have := hi9 (p := p0); have := (c_hi hr0).1 (by omega); omega,
     by by_contra h; have := hi9 (p := p1); have := (c_hi hr1).1 (by omega); omega,
     by by_contra h; have := hi9 (p := p2); have := (c_hi hr2).1 (by omega); omega⟩
  have hlo_ge2 : 2 ≤ p0.lo ∧ 2 ≤ p1.lo ∧ 2 ≤ p2.lo :=
    ⟨by have h1 := hl0.1; have h9 := hl0.2.2.2.2.2.2.2.2.1; clear * - h1 h9 hc9_0 hc9_1 hhi_lt9 hlo0_ge; split_ifs at h1 <;> omega,
     by have h1 := hl1.1; have h9 := hl1.2.2.2.2.2.2.2.2.1; clear * - h1 h9 hc9_1 hc9_2 hhi_lt9 hlo1_ge; split_ifs at h1 <;> omega,
     by have h1 := hl2.1; have h9 := hl2.2.2.2.2.2.2.2.2.1; clear * - h1 h9 hc9_2 hc9_0 hhi_lt9 hlo2_ge; split_ifs at h1 <;> omega⟩
  have hc1_0 : p0.c1 = 0 ∧ p1.c1 = 0 ∧ p2.c1 = 0 :=
    ⟨(c0_lo (p := p0)).1 (by omega), (c0_lo (p := p1)).1 (by omega), (c0_lo (p := p2)).1 (by omega)⟩
  have hA5_or : (p0.A5 = 0 ∨ p0.A5 = D) ∧ (p1.A5 = 0 ∨ p1.A5 = D) ∧ (p2.A5 = 0 ∨ p2.A5 = D) := by
    have h0 := nT_A5_0D hr0 hm hm1 hhi0 hlo0
    have h1 := nT_A5_0D hr1 (by clear * - hm hm1; omega) (by change p2.m9 = p1.m9; clear * - hm1 hm2; omega) hhi1 hlo1
    have h2 := nT_A5_0D hr2 (by clear * - hm hm2; omega) (by rw [show p2.nextT = p0 from hcyc]; clear * - hm2; omega) hhi2 hlo2
    have hc1_0' := hl0.2.2.2.2.2.2.2.2.2.2
    have hc1_1' := hl1.2.2.2.2.2.2.2.2.2.2
    have hc1_2' := hl2.2.2.2.2.2.2.2.2.2.2
    clear * - h0 h1 h2 hc1_0 hc1_0' hc1_1' hc1_2' hm1 hm2; omega
  have hA6_ge : (p0.A5 = 0 → D ≤ p0.A6) ∧ (p1.A5 = 0 → D ≤ p1.A6) ∧ (p2.A5 = 0 → D ≤ p2.A6) :=
    ⟨fun h => nT_A6D hr0 hm hm1 hm2 hhi0 hlo0 hlo1 h hc9_0 hc9_1
        (by change p1.A5 ≤ D; clear * - hA5_or; omega) (by change p2.A5 = 0 ∨ D ≤ p2.A5; clear * - hA5_or; omega),
     fun h => by
       have := nT_A6D hr1 (by clear * - hm hm1; omega)
         (by change p2.m9 = p1.m9; clear * - hm1 hm2; omega)
         (by rw [show p1.nextT.nextT = p0 from hcyc]; clear * - hm1; omega) hhi1 hlo1 hlo2 h hc9_1 hc9_2
         (by change p2.A5 ≤ p1.m9; clear * - hA5_or hm1; omega)
         (by rw [show p1.nextT.nextT = p0 from hcyc]; clear * - hA5_or hm1; omega)
       clear * - this hm1; omega,
     fun h => by
       have := nT_A6D hr2 (by clear * - hm hm2; omega)
         (by rw [show p2.nextT = p0 from hcyc]; clear * - hm2; omega)
         (by rw [show p2.nextT = p0 from hcyc]; change p1.m9 = p2.m9; clear * - hm1 hm2; omega) hhi2 hlo2
         (by rw [show p2.nextT = p0 from hcyc]; exact hlo0) h
         hc9_2 (by rw [show p2.nextT = p0 from hcyc]; exact hc9_0)
         (by rw [show p2.nextT = p0 from hcyc]; clear * - hA5_or hm2; omega)
         (by rw [show p2.nextT = p0 from hcyc]; change p1.A5 = 0 ∨ p2.m9 ≤ p1.A5; clear * - hA5_or hm2; omega)
       clear * - this hm2; omega⟩
  have hhi0_lt8 : p0.hi ≤ 7 := by
    by_contra h; have h8 : p0.hi = 8 := by clear * - h hhi_lt9; omega
    have h8p := (c_hi hr0).2.1 h8; clear * - h8p hA8_0; unfold DC.A8 at hA8_0; omega
  have hA8_step : p1.A8 = (if p0.lo = 2 then 1 else 0) ∧
      p2.A8 = (if p1.lo = 2 then 1 else 0) ∧
      p0.A8 = (if p2.lo = 2 then 1 else 0) := by
    have h1 : p1.A8 = p1.c8 := by clear * - hc1_0; unfold DC.A8; omega
    have h2 : p2.A8 = p2.c8 := by clear * - hc1_0; unfold DC.A8; omega
    have h0 : p0.A8 = p0.c8 := by clear * - hc1_0; unfold DC.A8; omega
    have hA8_1_eq : p1.A8 = (if p0.lo = 2 then 1 else 0) := by
      have hL2 := hl0.2.1; have hR9 := hl0.2.2.2.2.1; have hc9 := hl0.2.2.2.2.2.2.2.2.1; have hc8 := hl0.2.2.2.2.2.2.2.2.2.1
      clear * - h1 hL2 hR9 hc9 hc8 hc9_0 hc9_1 hA8_0 hhi0_lt8 hlo_ge2 hr0 hm; split_ifs at hL2 ⊢ <;> omega
    have hhi1_8 : p1.hi = 8 ↔ p1.A8 = 1 := by
      constructor
      · intro h; have h8p := (c_hi hr1).2.1 h
        have h1' : p1.A8 ≤ 1 := by clear * - hA8_1_eq; split_ifs at hA8_1_eq <;> omega
        clear * - h8p h1'; unfold DC.A8 at *; omega
      · intro h; have h8p : 1 ≤ p1.c8 := by clear * - h h1; omega
        unfold DC.hi; rw [if_neg (by clear * - hc9_1; omega), if_pos (by clear * - h8p; omega)]
    have hA8_2_eq : p2.A8 = (if p1.lo = 2 then 1 else 0) := by
      have hL2 := hl1.2.1; have hR9 := hl1.2.2.2.2.1; have hc9 := hl1.2.2.2.2.2.2.2.2.1; have hc8 := hl1.2.2.2.2.2.2.2.2.2.1
      clear * - h2 hL2 hR9 hc9 hc8 hc9_1 hc9_2 hA8_1_eq hhi1_8 hlo_ge2 hr1 hm hm1; split_ifs at hL2 hA8_1_eq ⊢ <;> omega
    have hhi2_8 : p2.hi = 8 ↔ p2.A8 = 1 := by
      constructor
      · intro h; have h8p := (c_hi hr2).2.1 h
        have h2' : p2.A8 ≤ 1 := by clear * - hA8_2_eq; split_ifs at hA8_2_eq <;> omega
        clear * - h8p h2'; unfold DC.A8 at *; omega
      · intro h; have h8p : 1 ≤ p2.c8 := by clear * - h h2; omega
        unfold DC.hi; rw [if_neg (by clear * - hc9_2; omega), if_pos (by clear * - h8p; omega)]
    have hA8_0_eq : p0.A8 = (if p2.lo = 2 then 1 else 0) := by
      rcases hl2 with ⟨_, hL2, _, _, hR9, _, _, _, hc9, hc8, _⟩
      clear * - h0 hL2 hR9 hc9 hc8 hc9_2 hc9_0 hA8_2_eq hhi2_8 hlo_ge2 hr2 hm hm2; split_ifs at hL2 hA8_2_eq ⊢ <;> omega
    exact ⟨hA8_1_eq, hA8_2_eq, hA8_0_eq⟩
  have hlo2_ge3 : 3 ≤ p2.lo := by clear * - hA8_0 hA8_step hlo_ge2; split_ifs at hA8_step <;> omega
  have hhi1_8 : p1.hi = 8 ↔ p1.A8 = 1 := by
    constructor
    · intro h; have h8p := (c_hi hr1).2.1 h
      have h1' : p1.A8 ≤ 1 := by clear * - hA8_step; split_ifs at hA8_step <;> omega
      clear * - h8p h1'; unfold DC.A8 at *; omega
    · intro h; have h8p : 1 ≤ p1.c8 := by clear * - h hc1_0; unfold DC.A8 at h; omega
      unfold DC.hi; rw [if_neg (by clear * - hc9_1; omega), if_pos (by clear * - h8p; omega)]
  have hhi2_8 : p2.hi = 8 ↔ p2.A8 = 1 := by
    constructor
    · intro h; have h8p := (c_hi hr2).2.1 h
      have h2' : p2.A8 ≤ 1 := by clear * - hA8_step; split_ifs at hA8_step <;> omega
      clear * - h8p h2'; unfold DC.A8 at *; omega
    · intro h; have h8p : 1 ≤ p2.c8 := by clear * - h hc1_0; unfold DC.A8 at h; omega
      unfold DC.hi; rw [if_neg (by clear * - hc9_2; omega), if_pos (by clear * - h8p; omega)]
  have hc2_zero_imp : ∀ (q q' : DC),
      1 ≤ q.r → q.m9 = D → q'.m9 = D → q.c9 = 0 → 6 ≤ q.hi → q.hi ≤ 8 → 2 ≤ q.lo → q.lo ≤ 4 →
      q.A5 = D → 3 ≤ q'.lo → q' = q.nextT → q.A6 = 0 := by
    intro q q' hrq hmq hmq' hc9q hhiq hhiq8 hloq2 hloq4 hA5q hloq' hqq'
    have hlq := nD2_lin hrq (by omega) (by rw [← hqq']; omega) (by omega) (by omega); rw [← hqq'] at hlq
    have hc2q' : q'.c2 = 0 := (c0_lo (p := q')).2.1 (by omega)
    have hsumrq : q.c9 + q.A8 + q.A7 + q.A6 + q.A5 = q.r := by unfold DC.A8 DC.A7 DC.A6 DC.A5 DC.r; omega
    have h := nD2_c2 hrq (by omega) (by rw [← hqq']; omega) hhiq hloq4; rw [← hqq'] at h
    rcases hlq with ⟨_, _, _, hL4, _, _, hR7, hR6, _, _, _⟩
    clear * - h hL4 hR7 hR6 hc2q' hc9q hhiq hhiq8 hloq2 hloq4 hA5q hsumrq hmq hm; split_ifs at hL4 <;> omega
  have hs0 := c1b_57 D hm p0 p1 hr0 rfl hm1 hc9_0 hhi0 (by clear * - hhi0_lt8; omega) hlo_ge2.1 hlo0 (by clear * - hA8_0; omega) (by clear * - hhi0_lt8 hA8_0; omega) hA5_or.1 hA6_ge.1 hA5_or.2.1 rfl
  have hs1 := c1b_57 D hm p1 p2 hr1 hm1 hm2 hc9_1 hhi1 (by clear * - hhi_lt9; omega) hlo_ge2.2.1 hlo1 (by clear * - hA8_step; split_ifs at hA8_step <;> omega) hhi1_8 hA5_or.2.1 hA6_ge.2.1 hA5_or.2.2 rfl
  have hs2 := c1b_57 D hm p2 p0 hr2 hm2 rfl hc9_2 hhi2 (by clear * - hhi_lt9; omega) hlo_ge2.2.2 hlo2 (by clear * - hA8_step; split_ifs at hA8_step <;> omega) hhi2_8 hA5_or.2.2 hA6_ge.2.2 hA5_or.1 hcyc.symm
  by_cases hlo0_2 : p0.lo = 2
  · have hA8_1 : p1.A8 = 1 := by rw [hA8_step.1, if_pos hlo0_2]
    have hh1_8 : p1.hi = 8 := hhi1_8.mpr hA8_1
    by_cases hlo1_2 : p1.lo = 2
    · have hA8_2 : p2.A8 = 1 := by rw [hA8_step.2.1, if_pos hlo1_2]
      have hh2_8 : p2.hi = 8 := hhi2_8.mpr hA8_2
      have hA7_2_lt : p2.A7 ≤ D - 1 := by have := hs1.1 hlo2_ge3; rw [if_pos hlo1_2] at this; exact this
      rcases hA5_or.2.1 with hA51_0 | hA51_D
      · have hA52_D : p2.A5 = D := hs1.2.1 hA51_0 hA8_1 hlo1_2
        exact c1b_011z rfl rfl hcyc.symm hr0 hr1 hr2 hm hm1 hm2 hhi0 hhi0_lt8 hhi1 hhi2 hlo0 hlo1 hlo2
          hc9_0 hc9_1 hc9_2 hA8_0 hA8_1 hA8_2 hh1_8 hh2_8 hlo0_2 hlo1_2 hlo2_ge3 hA5_or.1 hA51_0 hA52_D
          hA6_ge.1 hA6_ge.2.1 hA7_2_lt
      · have hA61_0 : p1.A6 = 0 := hc2_zero_imp p1 p2 hr1 hm1 hm2 hc9_1 hhi1 (by clear * - hhi_lt9; omega) hlo_ge2.2.1 hlo1 hA51_D hlo2_ge3 rfl
        by_cases h71 : p1.A7 ≤ D
        · have h := hs1.2.2.2 hA51_D hA61_0 h71
          exact hs2.2.2.1 hlo2_ge3 h.1 h.2.1 (Or.inl hh2_8)
        · exact c1b_011D rfl rfl hcyc.symm hr0 hr1 hr2 hm hm1 hm2 hhi0 hhi0_lt8 hhi1 hhi2 hlo0 hlo1 hlo2
            hc9_0 hc9_1 hc9_2 hA8_0 hA8_1 hA8_2 hh1_8 hh2_8 hlo0_2 hlo1_2 hlo2_ge3 hA5_or hA51_D hA61_0 hA7_2_lt h71
    · have hlo1_ge3 : 3 ≤ p1.lo := by clear * - hlo_ge2 hlo1_2; omega
      have hA8_2 : p2.A8 = 0 := by rw [hA8_step.2.1, if_neg hlo1_2]
      have hA7_1_lt : p1.A7 ≤ D - 1 := by have := hs0.1 hlo1_ge3; rw [if_pos hlo0_2] at this; exact this
      rcases hA5_or.2.1 with hA51_0 | hA51_D
      · exact hs1.2.2.1 hlo1_ge3 hA51_0 hA7_1_lt (Or.inl hh1_8)
      · have hA61_0 : p1.A6 = 0 := hc2_zero_imp p1 p2 hr1 hm1 hm2 hc9_1 hhi1 (by clear * - hhi_lt9; omega) hlo_ge2.2.1 hlo1 hA51_D hlo2_ge3 rfl
        exact absurd ((hs1.2.2.2 hA51_D hA61_0 (by clear * - hA7_1_lt; omega)).2.2 hA8_1) hlo1_2
  ·
    have hlo0_ge3 : 3 ≤ p0.lo := by clear * - hlo_ge2 hlo0_2; omega
    have hA8_1 : p1.A8 = 0 := by rw [hA8_step.1, if_neg hlo0_2]
    have hlo1_ge3 : 3 ≤ p1.lo := by
      by_contra h2; have hlo1_2 : p1.lo = 2 := by clear * - h2 hlo_ge2; omega
      have hA8_2 : p2.A8 = 1 := by rw [hA8_step.2.1, if_pos hlo1_2]
      have hh2_8 : p2.hi = 8 := hhi2_8.mpr hA8_2
      have hA7_2_lt : p2.A7 ≤ D - 1 := by have := hs1.1 hlo2_ge3; rw [if_pos hlo1_2] at this; exact this
      rcases hA5_or.2.2 with hA52_0 | hA52_D
      · exact hs2.2.2.1 hlo2_ge3 hA52_0 hA7_2_lt (Or.inl hh2_8)
      · have hA62_0 : p2.A6 = 0 := hc2_zero_imp p2 p0 hr2 hm2 rfl hc9_2 hhi2 (by clear * - hhi_lt9; omega) hlo_ge2.2.2 hlo2 hA52_D hlo0_ge3 hcyc.symm
        exact absurd ((hs2.2.2.2 hA52_D hA62_0 (by clear * - hA7_2_lt; omega)).2.2 hA8_2) (by clear * - hlo2_ge3; omega)
    have hA8_2 : p2.A8 = 0 := by rw [hA8_step.2.1, if_neg (by clear * - hlo1_ge3; omega)]
    exact c1b_000 hr0 hr1 hr2 hcyc hm hm1 hm2 hhi0 hhi0_lt8 hhi1 hhi_lt9.2.1 hhi2 hhi_lt9.2.2
      hlo0 hlo1 hlo2 hlo0_ge3 hlo1_ge3 hlo2_ge3 hc9_0 hc9_1 hc9_2 hA8_0 hA8_1 hA8_2 hhi1_8 hhi2_8
      hA5_or hA6_ge hs0 hs1 hs2 hc2_zero_imp

private theorem no_cycle3_of_m9_ge_two {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hcyc : p0.nextT.nextT.nextT = p0) (hne1 : p0.nextT ≠ p0)
    (hm : 2 ≤ p0.m9) (hm1 : p0.nextT.m9 = p0.m9) (hm2 : p0.nextT.nextT.m9 = p0.m9)
    (hc9_0 : p0.c9 = 0)
    (hhi0 : 6 ≤ p0.hi) (hhi1 : 6 ≤ p0.nextT.hi) (hhi2 : 6 ≤ p0.nextT.nextT.hi) : False := by
  have hr1 : 1 ≤ p0.nextT.r := by
    by_contra h0
    have h2 := nT_r0 (nT_r0 (by omega : p0.nextT.r = 0))
    rw [hcyc] at h2; omega
  have hr2 : 1 ≤ p0.nextT.nextT.r := by
    by_contra h0
    have h1 := nT_r0 (by omega : p0.nextT.nextT.r = 0)
    rw [hcyc] at h1; omega
  have hlo0 : p0.lo ≤ 4 := nT_lo4 hr0 hm hm1 hhi0
  have hlo1 : p0.nextT.lo ≤ 4 := nT_lo4 hr1 (by omega) (by omega) hhi1
  have hlo2 : p0.nextT.nextT.lo ≤ 4 := nT_lo4 hr2 (by omega) (by rw [hcyc]; omega) hhi2
  have he0 := nD2_c9 hr0 hm hm1 hhi0 hlo0
  have he1 := nD2_c9 hr1 (by omega) (by omega) hhi1 hlo1
  have he2 := nD2_c9 hr2 (by omega) (by rw [hcyc]; omega) hhi2 hlo2
  rw [hcyc] at he2
  have hhi0_lt9 : p0.hi < 9 := by
    by_contra h; have := hi9 (p := p0); have := (c_hi hr0).1 (by omega); omega
  have hc9_1_le : p0.nextT.c9 ≤ 1 := by clear * - he0 hc9_0 hhi0_lt9; split_ifs at he0 <;> omega
  by_cases hc9_1 : p0.nextT.c9 = 0
  · have hhi1_lt9 : p0.nextT.hi < 9 := by
      by_contra h; have := hi9 (p := p0.nextT); have := (c_hi hr1).1 (by omega); omega
    have hc9_2_le : p0.nextT.nextT.c9 ≤ 1 := by clear * - he1 hc9_1 hhi1_lt9; split_ifs at he1 <;> omega
    by_cases hc9_2 : p0.nextT.nextT.c9 = 0
    ·
      by_cases hA8_0 : p0.A8 = 0
      · exact nc3_D2_1b hr0 hr1 hr2 hcyc hm hm1 hm2 hhi0 hhi1 hhi2 hlo0 hlo1 hlo2 hc9_0 hc9_1 hc9_2 hA8_0
      · by_cases hA8_1 : p0.nextT.A8 = 0
        · have hcyc1 : p0.nextT.nextT.nextT.nextT = p0.nextT := by rw [hcyc]
          exact nc3_D2_1b hr1 hr2 (by rw [hcyc]; exact hr0) hcyc1 (by omega) (by omega) (by rw [hcyc]; omega)
            hhi1 hhi2 (by rw [hcyc]; exact hhi0) hlo1 hlo2 (by rw [hcyc]; exact hlo0) hc9_1 hc9_2 (by rw [hcyc]; exact hc9_0) hA8_1
        · by_cases hA8_2 : p0.nextT.nextT.A8 = 0
          · have hcyc2 : p0.nextT.nextT.nextT.nextT.nextT = p0.nextT.nextT := by rw [hcyc]
            exact nc3_D2_1b hr2 (by rw [hcyc]; exact hr0) (by rw [hcyc]; exact hr1) hcyc2 (by omega) (by rw [hcyc]; omega) (by rw [hcyc]; omega)
              hhi2 (by rw [hcyc]; exact hhi0) (by rw [hcyc]; exact hhi1) hlo2 (by rw [hcyc]; exact hlo0) (by rw [hcyc]; exact hlo1)
              hc9_2 (by rw [hcyc]; exact hc9_0) (by rw [hcyc]; exact hc9_1) hA8_2
          · exact nc3_D2_1a hr0 hr1 hr2 hcyc hne1 hm hm1 hm2 hhi0 hhi1 hhi2 hlo0 hlo1 hlo2 hc9_0 hc9_1 hc9_2 (by omega) (by omega) (by omega)
    ·
      have hc9_2_1 : p0.nextT.nextT.c9 = 1 := by omega
      have hcyc1 : p0.nextT.nextT.nextT.nextT = p0.nextT := by rw [hcyc]
      exact nc3_D2_2 hr1 hr2 (by rw [hcyc]; exact hr0) hcyc1 (by omega) (by omega) (by rw [hcyc]; omega)
        hhi1 hhi2 (by rw [hcyc]; exact hhi0) hlo1 hlo2 (by rw [hcyc]; exact hlo0) hc9_1 hc9_2_1 (by rw [hcyc]; exact hc9_0)
  · have hc9_1_1 : p0.nextT.c9 = 1 := by omega
    have hhi1_9 : p0.nextT.hi = 9 := by unfold DC.hi; rw [if_pos (by omega)]
    have hc9_2_le : p0.nextT.nextT.c9 ≤ 1 := by clear * - he1 hc9_1_1 hhi1_9; split_ifs at he1 <;> omega
    by_cases hc9_2 : p0.nextT.nextT.c9 = 0
    · exact nc3_D2_2 hr0 hr1 hr2 hcyc hm hm1 hm2 hhi0 hhi1 hhi2 hlo0 hlo1 hlo2 hc9_0 hc9_1_1 hc9_2
    · exact nc3_D2_3 hr0 hr1 hr2 hcyc hm hm1 hm2 hhi0 hhi1 hhi2 hlo0 hlo1 hlo2 hc9_0 hc9_1_1 (by omega)

private theorem completeness_cycle3 {p0 : DC}
    (hr0 : 1 ≤ p0.r) (hcyc : p0.nextT.nextT.nextT = p0) (hne1 : p0.nextT ≠ p0) :
    InFamA p0 ∨ InFamB p0 := by
  have hr1 : 1 ≤ p0.nextT.r := by
    by_contra h0
    have h2 := nT_r0 (nT_r0 (by omega : p0.nextT.r = 0))
    rw [hcyc] at h2; omega
  have hr2 : 1 ≤ p0.nextT.nextT.r := by
    by_contra h0
    have h1 := nT_r0 (by omega : p0.nextT.nextT.r = 0)
    rw [hcyc] at h1; omega
  by_cases hc9_all : 1 ≤ p0.c9 ∧ 1 ≤ p0.nextT.c9 ∧ 1 ≤ p0.nextT.nextT.c9
  · exact Or.inr (comp_1 hcyc hne1 hc9_all.1 hc9_all.2.1 hc9_all.2.2)
  · have hm_const := m9_const_of_cycle3 hr0 hcyc hne1
    by_cases hm0 : p0.m9 = 0
    · have hc9_some : p0.c9 = 0 ∨ p0.nextT.c9 = 0 ∨ p0.nextT.nextT.c9 = 0 := by omega
      exact Or.inl (comp_2A hr0 hcyc hne1 hc9_some hm0 (by omega) (by omega))
    ·
      have hne_all : p0.nextT.nextT ≠ p0.nextT ∧ p0.nextT.nextT.nextT ≠ p0.nextT.nextT := by
        refine ⟨fun h => hne1 (by have := hcyc; rw [h, h] at this; exact this),
                fun h => hne1 (by rw [hcyc] at h; have := hcyc; rw [← h] at this; exact this)⟩
      have hhi_all : 6 ≤ p0.hi ∧ 6 ≤ p0.nextT.hi ∧ 6 ≤ p0.nextT.nextT.hi := by
        refine ⟨?_, ?_, ?_⟩
        · by_contra h
          have hcyc2 : p0.nextT.nextT.nextT.nextT.nextT = p0.nextT.nextT := by rw [hcyc]
          exact no_cycle3_of_hi_le_five hr2 hcyc2 hne_all.2 (by omega) (by rw [hcyc]; omega)
        · by_contra h
          exact no_cycle3_of_hi_le_five hr0 hcyc hne1 (by omega) (by omega)
        · by_contra h
          have hcyc1 : p0.nextT.nextT.nextT.nextT = p0.nextT := by rw [hcyc]
          exact no_cycle3_of_hi_le_five hr1 hcyc1 hne_all.1 (by omega) (by omega)
      have hkill : ∀ q : DC, 1 ≤ q.r → q.nextT.nextT.nextT = q → q.nextT ≠ q →
          1 ≤ q.m9 → q.nextT.m9 = q.m9 → q.nextT.nextT.m9 = q.m9 → q.c9 = 0 →
          6 ≤ q.hi → 6 ≤ q.nextT.hi → 6 ≤ q.nextT.nextT.hi → False := by
        intro q hrq hcycq hneq hmq hmq1 hmq2 hqc9 hh0 hh1 hh2
        by_cases h1 : q.m9 = 1
        · exact no_cycle3_of_m9_one hrq hcycq hneq h1 (by omega) (by omega) hqc9 hh0 hh1 hh2
        · exact no_cycle3_of_m9_ge_two hrq hcycq hneq (by omega) hmq1 hmq2 hqc9 hh0 hh1 hh2
      by_cases h0 : p0.c9 = 0
      · exact False.elim (hkill p0 hr0 hcyc hne1 (by omega) hm_const.1.symm (hm_const.1.trans hm_const.2).symm h0 hhi_all.1 hhi_all.2.1 hhi_all.2.2)
      · by_cases h1 : p0.nextT.c9 = 0
        · have hcyc1 : p0.nextT.nextT.nextT.nextT = p0.nextT := by rw [hcyc]
          exact False.elim (hkill p0.nextT hr1 hcyc1 hne_all.1 (by omega) hm_const.2.symm (by rw [hcyc]; exact hm_const.1) h1 hhi_all.2.1 hhi_all.2.2 (by rw [hcyc]; exact hhi_all.1))
        · have h2 : p0.nextT.nextT.c9 = 0 := by omega
          have hcyc2 : p0.nextT.nextT.nextT.nextT.nextT = p0.nextT.nextT := by rw [hcyc]
          exact False.elim (hkill p0.nextT.nextT hr2 hcyc2 hne_all.2 (by omega) (by rw [hcyc]; exact hm_const.1.trans hm_const.2) (by rw [hcyc]; exact hm_const.2) h2 hhi_all.2.2 (by rw [hcyc]; exact hhi_all.1) (by rw [hcyc]; exact hhi_all.2.1))

/-! ## Section 8: Exact cycle counting (`a n = aTotal n`) and main theorem -/

private theorem DC.kaprekar_kapVal_of_nextT_r {p : DC} (hp : p.valid) (hr' : 1 ≤ p.nextT.r) :
    kaprekar p.kapVal = p.nextT.kapVal := by
  unfold kaprekar
  rw [p.digits_kapVal hp]
  set s := (diffDigits p.pD p.m9).insertionSort (· ≤ ·)
  have hs_sort : List.Pairwise (· ≤ ·) s := List.pairwise_insertionSort _ _
  have hs_lt : ∀ d ∈ s, d < 10 := fun d hd =>
    diffDigits_lt_ten _ p.posDiffs_bounds p.m9 d ((List.perm_insertionSort (· ≤ ·) _).subset hd)
  rcases ofDigits_sub_reverse_eq s hs_sort hs_lt with h | h
  · exact h
  · exact absurd h (by change p.nextT.r ≠ 0; omega)

private def IsCycle3Member (n x : ℕ) : Prop :=
  numDigits x = n ∧ kaprekar^[3] x = x ∧ kaprekar x ≠ x ∧
  numDigits (kaprekar x) = n ∧ numDigits (kaprekar^[2] x) = n

private instance (n x : ℕ) : Decidable (IsCycle3Member n x) := by
  unfold IsCycle3Member; infer_instance

private theorem cycle3_distinct {x : ℕ} (h3 : kaprekar^[3] x = x) (h1 : kaprekar x ≠ x) :
    x ≠ kaprekar x ∧ x ≠ kaprekar^[2] x ∧ kaprekar x ≠ kaprekar^[2] x := by
  have h12 : x ≠ kaprekar^[2] x := by
    intro h
    have : kaprekar x = x := by
      calc kaprekar x = kaprekar (kaprekar^[2] x) := by rw [← h]
        _ = kaprekar^[3] x := rfl
        _ = x := h3
    exact h1 this
  have h23 : kaprekar x ≠ kaprekar^[2] x := by
    intro h
    have : kaprekar^[2] x = x := by
      calc kaprekar^[2] x = kaprekar (kaprekar x) := rfl
        _ = kaprekar (kaprekar^[2] x) := by rw [h]
        _ = kaprekar^[3] x := rfl
        _ = x := h3
    exact h12 this.symm
  exact ⟨h1.symm, h12, h23⟩

private theorem isCycle3Member_kaprekar {n x : ℕ} (hx : IsCycle3Member n x) :
    IsCycle3Member n (kaprekar x) := by
  rcases hx with ⟨hnd0, h3, hne, hnd1, hnd2⟩
  have hdist := cycle3_distinct h3 hne
  refine ⟨hnd1, ?_, ?_, hnd2, ?_⟩
  · change kaprekar (kaprekar^[3] x) = kaprekar x; rw [h3]
  · exact hdist.2.2.symm
  · change numDigits (kaprekar^[3] x) = n; rw [h3]; exact hnd0

private theorem isRep_iff_member_min {n x : ℕ} :
    IsRep n x ↔ IsCycle3Member n x ∧ x ≤ kaprekar x ∧ x ≤ kaprekar^[2] x := by
  unfold IsRep IsCycle3Member
  constructor
  · rintro ⟨hnd0, h3, hne, hle⟩
    have h1 := hne 1 (by decide)
    have hl1 := hle 1 (by decide)
    have hl2 := hle 2 (by decide)
    exact ⟨⟨hnd0, h3, h1, hl1.1, hl2.1⟩, hl1.2, hl2.2⟩
  · rintro ⟨⟨hnd0, h3, hne, hnd1, hnd2⟩, hl1, hl2⟩
    have hdist := cycle3_distinct h3 hne
    refine ⟨hnd0, h3, ?_, ?_⟩
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      rcases hj with ⟨hj1, hj2⟩
      interval_cases j
      · exact hne
      · exact hdist.2.1.symm
    · intro j hj
      interval_cases j
      · exact ⟨hnd0, le_refl _⟩
      · exact ⟨hnd1, hl1⟩
      · exact ⟨hnd2, hl2⟩

private theorem lt_pow_of_numDigits {n x : ℕ} (h : numDigits x = n) : x < 10 ^ n := by
  unfold numDigits at h
  split_ifs at h with hx
  · subst hx; rw [← h]; norm_num
  · rw [← h]
    conv_lhs => rw [← Nat.ofDigits_digits 10 x]
    exact Nat.ofDigits_lt_base_pow_length (by omega) (fun d hd => Nat.digits_lt_base (by omega) hd)

private theorem three_mul_a_eq_card_members (n : ℕ) :
    3 * a n = ((Finset.range (10 ^ n)).filter (IsCycle3Member n)).card := by
  set reps := (Finset.range (10 ^ n)).filter (fun x => IsRep n x)
  set mems := (Finset.range (10 ^ n)).filter (IsCycle3Member n)
  let f : ℕ × Fin 3 → ℕ := fun p => kaprekar^[p.2.val] p.1
  have himg : (reps ×ˢ (Finset.univ : Finset (Fin 3))).image f = mems := by
    ext x
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
      reps, mems, Finset.mem_filter, Finset.mem_range, f]
    constructor
    · rintro ⟨⟨r, j⟩, ⟨_, hr⟩, rfl⟩
      have hm0 : IsCycle3Member n r := (isRep_iff_member_min.mp hr).1
      have hm1 : IsCycle3Member n (kaprekar r) := isCycle3Member_kaprekar hm0
      have hm2 : IsCycle3Member n (kaprekar^[2] r) := isCycle3Member_kaprekar hm1
      fin_cases j
      · exact ⟨lt_pow_of_numDigits hm0.1, hm0⟩
      · exact ⟨lt_pow_of_numDigits hm1.1, hm1⟩
      · exact ⟨lt_pow_of_numDigits hm2.1, hm2⟩
    · rintro ⟨_, hx⟩
      have hx1 : IsCycle3Member n (kaprekar x) := isCycle3Member_kaprekar hx
      have hx2 : IsCycle3Member n (kaprekar^[2] x) := isCycle3Member_kaprekar hx1
      have h3x : kaprekar^[3] x = x := hx.2.1
      by_cases h01 : x ≤ kaprekar x
      · by_cases h02 : x ≤ kaprekar^[2] x
        · refine ⟨⟨x, 0⟩, ⟨lt_pow_of_numDigits hx.1, isRep_iff_member_min.mpr ⟨hx, h01, h02⟩⟩, rfl⟩
        · refine ⟨⟨kaprekar^[2] x, 1⟩, ⟨lt_pow_of_numDigits hx2.1, isRep_iff_member_min.mpr ⟨hx2, ?_, ?_⟩⟩, h3x⟩
          · change kaprekar^[2] x ≤ kaprekar^[3] x; rw [h3x]; omega
          · change kaprekar^[2] x ≤ kaprekar (kaprekar^[3] x); rw [h3x]; omega
      · by_cases h12 : kaprekar x ≤ kaprekar^[2] x
        · refine ⟨⟨kaprekar x, 2⟩, ⟨lt_pow_of_numDigits hx1.1, isRep_iff_member_min.mpr ⟨hx1, h12, ?_⟩⟩, h3x⟩
          change kaprekar x ≤ kaprekar^[3] x; rw [h3x]; omega
        · refine ⟨⟨kaprekar^[2] x, 1⟩, ⟨lt_pow_of_numDigits hx2.1, isRep_iff_member_min.mpr ⟨hx2, ?_, ?_⟩⟩, h3x⟩
          · change kaprekar^[2] x ≤ kaprekar^[3] x; rw [h3x]; omega
          · change kaprekar^[2] x ≤ kaprekar (kaprekar^[3] x); rw [h3x]; omega
  have hinj : Set.InjOn f ↑(reps ×ˢ (Finset.univ : Finset (Fin 3))) := by
    rintro ⟨r1, i⟩ h1 ⟨r2, j⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true, reps,
      Finset.mem_filter, Finset.mem_range, f] at h1 h2 heq
    have hm1 := isRep_iff_member_min.mp h1.2
    have hm2 := isRep_iff_member_min.mp h2.2
    have hcyc_eq : ∀ (r : ℕ) (k : Fin 3), kaprekar^[3] r = r →
        kaprekar^[((3 - k.val) % 3)] (kaprekar^[k.val] r) = r := by
      intro r k h3; fin_cases k <;> simpa using h3
    have hr1_in : r1 = r2 ∨ r1 = kaprekar r2 ∨ r1 = kaprekar^[2] r2 := by
      have hback := congrArg (kaprekar^[((3 - i.val) % 3)]) heq
      rw [hcyc_eq r1 i hm1.1.2.1] at hback
      rw [hback]
      fin_cases i <;> fin_cases j <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (by exact hm2.1.2.1)
      · exact Or.inr (Or.inl (by change kaprekar (kaprekar^[3] r2) = kaprekar r2; rw [hm2.1.2.1]))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (by exact hm2.1.2.1)
    have hr2_in : r2 = r1 ∨ r2 = kaprekar r1 ∨ r2 = kaprekar^[2] r1 := by
      have hback := congrArg (kaprekar^[((3 - j.val) % 3)]) heq.symm
      rw [hcyc_eq r2 j hm2.1.2.1] at hback
      rw [hback]
      fin_cases j <;> fin_cases i <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (by exact hm1.1.2.1)
      · exact Or.inr (Or.inl (by change kaprekar (kaprekar^[3] r1) = kaprekar r1; rw [hm1.1.2.1]))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (by exact hm1.1.2.1)
    have hr_eq : r1 = r2 := by
      have hle1 : r2 ≤ r1 := by rcases hr1_in with rfl | rfl | rfl; exact le_refl _; exact hm2.2.1; exact hm2.2.2
      have hle2 : r1 ≤ r2 := by rcases hr2_in with rfl | rfl | rfl; exact le_refl _; exact hm1.2.1; exact hm1.2.2
      omega
    subst hr_eq
    have hdist := cycle3_distinct hm1.1.2.1 hm1.1.2.2.1
    have hij : i = j := by
      fin_cases i <;> fin_cases j <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at heq
      · rfl
      · exact absurd heq hdist.1
      · exact absurd heq hdist.2.1
      · exact absurd heq.symm hdist.1
      · rfl
      · exact absurd heq hdist.2.2
      · exact absurd heq.symm hdist.2.1
      · exact absurd heq.symm hdist.2.2
      · rfl
    subst hij; rfl
  have hcard := Finset.card_image_of_injOn hinj
  rw [himg, Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard
  change 3 * reps.card = mems.card
  omega

private theorem inFamA_or_B_props {p : DC} (h : InFamA p ∨ InFamB p) :
    p.valid ∧ p.nextT.valid ∧ p.nextT.nextT.valid ∧
    p.nextT.nextT.nextT = p ∧ p.nextT ≠ p ∧
    p.nextT.len = p.len ∧ p.nextT.nextT.len = p.len := by
  rcases h with ⟨c1, c2, c3, rfl | rfl | rfl⟩ | ⟨c9, u, v, w, c3, D, rfl, hne⟩
  · have hv0 : (famA0 c1 c2 c3).valid := ⟨by simp [famA0, DC.r]; omega, fun h => by simp [famA0, DC.r] at h; omega⟩
    have hv1 : (famA1 c1 c2 c3).valid := ⟨by simp [famA1, DC.r]; omega, fun h => by simp [famA1, DC.r] at h; omega⟩
    have hv2 : (famA2 c1 c2 c3).valid := ⟨by simp [famA2, DC.r]; omega, fun h => by simp [famA2, DC.r] at h; omega⟩
    rw [famA0_nextT, famA1_nextT, famA2_nextT]
    refine ⟨hv0, hv1, hv2, rfl, fun h => by have := congrArg DC.c8 h; simp [famA0, famA1] at this,
      by simp [famA0, famA1, DC.len, DC.r]; omega,
      by simp [famA0, famA2, DC.len, DC.r]; omega⟩
  · have hv0 : (famA0 c1 c2 c3).valid := ⟨by simp [famA0, DC.r]; omega, fun h => by simp [famA0, DC.r] at h; omega⟩
    have hv1 : (famA1 c1 c2 c3).valid := ⟨by simp [famA1, DC.r]; omega, fun h => by simp [famA1, DC.r] at h; omega⟩
    have hv2 : (famA2 c1 c2 c3).valid := ⟨by simp [famA2, DC.r]; omega, fun h => by simp [famA2, DC.r] at h; omega⟩
    rw [famA1_nextT, famA2_nextT, famA0_nextT]
    refine ⟨hv1, hv2, hv0, rfl, fun h => by have := congrArg DC.c6 h; simp [famA1, famA2] at this,
      by simp [famA1, famA2, DC.len, DC.r]; omega,
      by simp [famA1, famA0, DC.len, DC.r]; omega⟩
  · have hv0 : (famA0 c1 c2 c3).valid := ⟨by simp [famA0, DC.r]; omega, fun h => by simp [famA0, DC.r] at h; omega⟩
    have hv1 : (famA1 c1 c2 c3).valid := ⟨by simp [famA1, DC.r]; omega, fun h => by simp [famA1, DC.r] at h; omega⟩
    have hv2 : (famA2 c1 c2 c3).valid := ⟨by simp [famA2, DC.r]; omega, fun h => by simp [famA2, DC.r] at h; omega⟩
    rw [famA2_nextT, famA0_nextT, famA1_nextT]
    refine ⟨hv2, hv0, hv1, rfl, fun h => by have := congrArg DC.c8 h; simp [famA2, famA0] at this,
      by simp [famA2, famA0, DC.len, DC.r]; omega,
      by simp [famA2, famA1, DC.len, DC.r]; omega⟩
  · have hvb : ∀ a b c, (famB c9 a b c c3 D).valid := fun a b c =>
      ⟨by simp [famB, DC.r]; omega, fun h => by simp [famB, DC.r] at h; omega⟩
    rw [famB_nextT, famB_nextT, famB_nextT]
    refine ⟨hvb u v w, hvb w u v, hvb v w u, rfl, ?_,
      by simp [famB, DC.len, DC.r]; omega,
      by simp [famB, DC.len, DC.r]; omega⟩
    intro h
    have h1 := congrArg DC.c7 h
    have h2 := congrArg DC.c5 h
    simp [famB] at h1 h2
    exact hne ⟨by omega, by omega⟩

private theorem isCycle3Member_iff_exists_fam (n x : ℕ) :
    IsCycle3Member n x ↔ ∃ p : DC, p.len = n ∧ (InFamA p ∨ InFamB p) ∧ p.kapVal = x := by
  constructor
  · intro hx
    rcases hx with ⟨hnd0, h3, hne, hnd1, hnd2⟩
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hle1 : n ≤ 1 := by omega
      have hx10 : x < 10 := by
        have hltp := lt_pow_of_numDigits hnd0
        have : 10 ^ n ≤ 10 := by interval_cases n <;> norm_num
        omega
      have hk0 : kaprekar x = 0 := by
        unfold kaprekar
        by_cases hx0 : x = 0
        · subst hx0; simp
        · have hd : Nat.digits 10 x = [x] := Nat.digits_of_lt 10 x hx0 hx10
          rw [hd]; simp
      have hk00 : kaprekar 0 = 0 := by unfold kaprekar; simp
      have : x = 0 := by
        calc x = kaprekar^[3] x := h3.symm
          _ = kaprekar (kaprekar (kaprekar x)) := rfl
          _ = 0 := by rw [hk0, hk00, hk00]
      rw [this, hk00] at hne
      exact hne rfl
    have hstep2 := kaprekar_eq_kapVal hnd2 (by change numDigits (kaprekar^[3] x) = n; rw [h3]; exact hnd0) hn2
    set p := dCnt ((Nat.digits 10 (kaprekar^[2] x)).insertionSort (· ≤ ·))
    have hx_eq : x = p.kapVal := by rw [← h3]; exact hstep2.1
    have hpv : p.valid := hstep2.2.1
    have hplen : p.len = n := hstep2.2.2
    have h1 := p.kaprekar_kapVal hpv (by rw [← hx_eq, hplen]; exact hnd1)
    have h2 := p.nextT.kaprekar_kapVal h1.2.1 (by rw [← h1.1, ← hx_eq, h1.2.2, hplen]; exact hnd2)
    have h3' := p.nextT.nextT.kaprekar_kapVal h2.2.1 (by
      rw [← h2.1, ← h1.1, ← hx_eq, h2.2.2, h1.2.2, hplen]
      change numDigits (kaprekar^[3] x) = n; rw [h3]; exact hnd0)
    have hkv3 : p.nextT.nextT.nextT.kapVal = p.kapVal := by
      rw [← h3'.1, ← h2.1, ← h1.1, ← hx_eq]; exact h3
    have hcyc : p.nextT.nextT.nextT = p := DC.kapVal_injective h3'.2.1 hpv hkv3
    have hne1 : p.nextT ≠ p := by
      intro heq
      have : kaprekar x = x := by rw [hx_eq, h1.1, heq]
      exact hne this
    exact ⟨p, hplen, completeness_cycle3 hpv.1 hcyc hne1, hx_eq.symm⟩
  · rintro ⟨p, hlen, hfam, rfl⟩
    have ⟨hv0, hv1, hv2, hcyc, hne1, hlen1, hlen2⟩ := inFamA_or_B_props hfam
    have hk1 : kaprekar p.kapVal = p.nextT.kapVal := p.kaprekar_kapVal_of_nextT_r hv0 hv1.1
    have hk2 : kaprekar^[2] p.kapVal = p.nextT.nextT.kapVal := by
      change kaprekar (kaprekar p.kapVal) = _; rw [hk1]
      exact p.nextT.kaprekar_kapVal_of_nextT_r hv1 hv2.1
    have hk3 : kaprekar^[3] p.kapVal = p.kapVal := by
      change kaprekar (kaprekar^[2] p.kapVal) = _; rw [hk2]
      rw [p.nextT.nextT.kaprekar_kapVal_of_nextT_r hv2 (by rw [hcyc]; exact hv0.1), hcyc]
    refine ⟨by rw [p.numDigits_kapVal hv0, hlen], hk3, ?_,
      by rw [hk1, p.nextT.numDigits_kapVal hv1, hlen1, hlen],
      by rw [hk2, p.nextT.nextT.numDigits_kapVal hv2, hlen2, hlen]⟩
    intro heq
    rw [hk1] at heq
    exact hne1 (DC.kapVal_injective hv1 hv0 heq)

private def famAOf (j : Fin 3) (l : List ℕ) : DC :=
  match l with
  | [c1, c2, c3] =>
    match j.val with
    | 0 => famA0 c1 c2 c3
    | 1 => famA1 c1 c2 c3
    | _ => famA2 c1 c2 c3
  | _ => famA0 0 0 0

private def famBOf (j : Fin 3) (l : List ℕ) : DC :=
  match l with
  | [c9, dv, dw, c3, m, D] =>
    match j.val with
    | 0 => famB c9 m (m + dv) (m + dw + 1) c3 D
    | 1 => famB c9 (m + dw + 1) m (m + dv) c3 D
    | _ => famB c9 (m + dv) (m + dw + 1) m c3 D
  | _ => famB 0 0 0 1 0 0

private theorem famB_unique_shift (u v w : ℕ) (hne : ¬(u = v ∧ v = w)) :
    ∃ (j : Fin 3) (dv dw m : ℕ),
      (match j.val with
        | 0 => (m, m + dv, m + dw + 1)
        | 1 => (m + dw + 1, m, m + dv)
        | _ => (m + dv, m + dw + 1, m)) = (u, v, w) := by
  by_cases h1 : u ≤ v ∧ u < w
  · exact ⟨0, v - u, w - u - 1, u, by simp; omega⟩
  · by_cases h2 : v ≤ w ∧ v < u
    · exact ⟨1, w - v, u - v - 1, v, by simp; omega⟩
    · exact ⟨2, u - w, v - w - 1, w, by simp; omega⟩

private theorem a_eq_aTotal (n : ℕ) : a n = aTotal n := by
  have h3 := three_mul_a_eq_card_members n
  set mems := (Finset.range (10 ^ n)).filter (IsCycle3Member n)
  set domA : Finset (Fin 3 × List ℕ) :=
    (Finset.univ : Finset (Fin 3)) ×ˢ (if 8 ≤ n then solSet [2, 2, 2] (n - 8) else ∅)
  set domB : Finset (Fin 3 × List ℕ) :=
    (Finset.univ : Finset (Fin 3)) ×ˢ (if 10 ≤ n then solSet [2, 2, 2, 2, 6, 9] (n - 10) else ∅)
  let fA : Fin 3 × List ℕ → ℕ := fun p => (famAOf p.1 p.2).kapVal
  let fB : Fin 3 × List ℕ → ℕ := fun p => (famBOf p.1 p.2).kapVal
  have hA_props : ∀ p ∈ domA, (famAOf p.1 p.2).len = n ∧ InFamA (famAOf p.1 p.2) := by
    rintro ⟨j, l⟩ hp
    simp only [domA, Finset.mem_product, Finset.mem_univ, true_and] at hp
    split_ifs at hp with hn8
    · rw [mem_solSet (by decide)] at hp
      rcases hp with ⟨hlen, hsum⟩
      rcases l with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩ <;> simp at hlen
      simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil] at hsum
      fin_cases j <;>
        exact ⟨by simp [famAOf, famA0, famA1, famA2, DC.len, DC.r]; omega,
               ⟨c1, c2, c3, by simp [famAOf]⟩⟩
    · simp at hp
  have hB_props : ∀ p ∈ domB, (famBOf p.1 p.2).len = n ∧ InFamB (famBOf p.1 p.2) := by
    rintro ⟨j, l⟩ hp
    simp only [domB, Finset.mem_product, Finset.mem_univ, true_and] at hp
    split_ifs at hp with hn10
    · rw [mem_solSet (by decide)] at hp
      rcases hp with ⟨hlen, hsum⟩
      rcases l with _ | ⟨c9, _ | ⟨dv, _ | ⟨dw, _ | ⟨c3, _ | ⟨m, _ | ⟨D, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
      simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil] at hsum
      fin_cases j
      · exact ⟨by simp [famBOf, famB, DC.len, DC.r]; omega,
               ⟨c9, m, m + dv, m + dw + 1, c3, D, rfl, by omega⟩⟩
      · exact ⟨by simp [famBOf, famB, DC.len, DC.r]; omega,
               ⟨c9, m + dw + 1, m, m + dv, c3, D, rfl, by omega⟩⟩
      · exact ⟨by simp [famBOf, famB, DC.len, DC.r]; omega,
               ⟨c9, m + dv, m + dw + 1, m, c3, D, rfl, by omega⟩⟩
    · simp at hp
  have hunion : domA.image fA ∪ domB.image fB = mems := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, mems, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · have ⟨hlen, hfam⟩ := hA_props p hp
        have hmem : IsCycle3Member n (fA p) := (isCycle3Member_iff_exists_fam n (fA p)).mpr ⟨famAOf p.1 p.2, hlen, Or.inl hfam, rfl⟩
        exact ⟨lt_pow_of_numDigits hmem.1, hmem⟩
      · have ⟨hlen, hfam⟩ := hB_props p hp
        have hmem : IsCycle3Member n (fB p) := (isCycle3Member_iff_exists_fam n (fB p)).mpr ⟨famBOf p.1 p.2, hlen, Or.inr hfam, rfl⟩
        exact ⟨lt_pow_of_numDigits hmem.1, hmem⟩
    · rintro ⟨_, hx⟩
      rcases (isCycle3Member_iff_exists_fam n x).mp hx with ⟨q, hlen, ⟨c1, c2, c3, rfl | rfl | rfl⟩ | ⟨c9, u, v, w, c3, D, rfl, hne⟩, rfl⟩
      · left; refine ⟨(0, [c1, c2, c3]), ?_, rfl⟩
        simp only [domA, Finset.mem_product, Finset.mem_univ, true_and]
        simp only [famA0, DC.len, DC.r] at hlen
        rw [if_pos (by omega), mem_solSet (by decide)]; exact ⟨rfl, by simp; omega⟩
      · left; refine ⟨(1, [c1, c2, c3]), ?_, rfl⟩
        simp only [domA, Finset.mem_product, Finset.mem_univ, true_and]
        simp only [famA1, DC.len, DC.r] at hlen
        rw [if_pos (by omega), mem_solSet (by decide)]; exact ⟨rfl, by simp; omega⟩
      · left; refine ⟨(2, [c1, c2, c3]), ?_, rfl⟩
        simp only [domA, Finset.mem_product, Finset.mem_univ, true_and]
        simp only [famA2, DC.len, DC.r] at hlen
        rw [if_pos (by omega), mem_solSet (by decide)]; exact ⟨rfl, by simp; omega⟩
      · right
        rcases famB_unique_shift u v w hne with ⟨j, dv, dw, m, hsh⟩
        refine ⟨(j, [c9, dv, dw, c3, m, D]), ?_, ?_⟩
        · simp only [domB, Finset.mem_product, Finset.mem_univ, true_and]
          simp only [famB, DC.len, DC.r] at hlen
          have hsum_uvw : u + v + w = 3 * m + dv + dw + 1 := by
            fin_cases j <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Prod.mk.injEq] at hsh <;> omega
          rw [if_pos (by omega), mem_solSet (by decide)]; exact ⟨rfl, by simp; omega⟩
        · dsimp only [fB, famBOf]
          fin_cases j <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Prod.mk.injEq] at hsh ⊢ <;>
            rcases hsh with ⟨rfl, rfl, rfl⟩ <;> rfl
  have hdisj : Disjoint (domA.image fA) (domB.image fB) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_image] at h1 h2
    rcases h1 with ⟨p1, hp1, rfl⟩
    rcases h2 with ⟨p2, hp2, heq⟩
    have hv1 := (inFamA_or_B_props (Or.inl (hA_props p1 hp1).2)).1
    have hv2 := (inFamA_or_B_props (Or.inr (hB_props p2 hp2).2)).1
    have hpeq := DC.kapVal_injective hv1 hv2 heq.symm
    have hc9 := congrArg DC.c9 hpeq
    rcases (hA_props p1 hp1).2 with ⟨c1, c2, c3, hA | hA | hA⟩ <;>
      rcases (hB_props p2 hp2).2 with ⟨c9, u, v, w, c3', D, hB, _⟩ <;>
      (rw [hA, hB] at hc9; simp [famA0, famA1, famA2, famB] at hc9)
  have hinjA : Set.InjOn fA ↑domA := by
    rintro ⟨j1, l1⟩ h1 ⟨j2, l2⟩ h2 heq
    rw [Finset.mem_coe] at h1 h2
    have hv1 := (inFamA_or_B_props (Or.inl (hA_props _ h1).2)).1
    have hv2 := (inFamA_or_B_props (Or.inl (hA_props _ h2).2)).1
    have hpeq := DC.kapVal_injective hv1 hv2 heq
    simp only [domA, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
    split_ifs at h1 h2 with hn8
    · rw [mem_solSet (by decide)] at h1 h2
      rcases l1 with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩ <;> simp at h1
      rcases l2 with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩ <;> simp at h2
      fin_cases j1 <;> fin_cases j2 <;> simp [famAOf, famA0, famA1, famA2] at hpeq ⊢ <;>
        (try rcases hpeq with ⟨rfl, rfl, rfl⟩; try rfl) <;> omega
    · simp at h1
  have hinjB : Set.InjOn fB ↑domB := by
    rintro ⟨j1, l1⟩ h1 ⟨j2, l2⟩ h2 heq
    rw [Finset.mem_coe] at h1 h2
    have hv1 := (inFamA_or_B_props (Or.inr (hB_props _ h1).2)).1
    have hv2 := (inFamA_or_B_props (Or.inr (hB_props _ h2).2)).1
    have hpeq := DC.kapVal_injective hv1 hv2 heq
    simp only [domB, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
    split_ifs at h1 h2 with hn10
    · rw [mem_solSet (by decide)] at h1 h2
      rcases l1 with _ | ⟨c9a, _ | ⟨dva, _ | ⟨dwa, _ | ⟨c3a, _ | ⟨ma, _ | ⟨Da, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at h1
      rcases l2 with _ | ⟨c9b, _ | ⟨dvb, _ | ⟨dwb, _ | ⟨c3b, _ | ⟨mb, _ | ⟨Db, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at h2
      fin_cases j1 <;> fin_cases j2 <;> simp [famBOf, famB] at hpeq ⊢ <;> omega
    · simp at h1
  have hcard : mems.card = domA.card + domB.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hinjA, Finset.card_image_of_injOn hinjB]
  have hcardA : domA.card = 3 * aFamA n := by
    simp only [domA, Finset.card_product, Finset.card_univ, Fintype.card_fin, aFamA]
    split_ifs <;> simp
  have hcardB : domB.card = 3 * aFamB n := by
    simp only [domB, Finset.card_product, Finset.card_univ, Fintype.card_fin, aFamB]
    split_ifs <;> simp
  unfold aTotal
  omega

theorem main_proof : type_of% @OMA.S_oeis_a164735.main := by
  have hgf : mk (fun n => (a n : ℤ)) * D_wu = N_wu := by
    have hfun : (fun n => (a n : ℤ)) = (fun n => (aTotal n : ℤ)) := by
      funext n; rw [a_eq_aTotal n]
    rw [hfun]
    exact aTotal_gf
  exact ⟨recur_of_gf (fun n => (a n : ℤ)) hgf, hgf⟩

end OMA.P_oeis_a164735

theorem OMA.solution : type_of% @OMA.S_oeis_a164735.main :=
  OMA.P_oeis_a164735.main_proof
