import OMAStatements.S_oeis_a204609
import Mathlib

/-! Proof outline: an array is good iff every three consecutive rows satisfy `TriOK`, so arrays are
counted row by row from the first two rows; the number of completions by `t` further rows depends
only on the last two rows. This count is computed by `cntN` on the 4 row codes. The order-3
recurrence holds for every pair of last rows from `t = 3` on (checked by the kernel at `t = 3` and
propagated by linearity); summing gives Hardin's recurrence. The generating function and the closed
form (with roots `1` and `1 ± √3` of `x³ - 3x² + 2`) follow from the recurrence and the first values. -/

namespace OMA.P_a204609
open OMA.S_oeis_a204609 Finset

abbrev Row := Fin 2 → Fin 2

instance (u v w : Row) : Decidable (TriOK u v w) := by unfold TriOK; infer_instance

/-! ### Goodness row by row -/

def Gd (n : ℕ) (x : Fin n → Row) : Prop :=
  ∀ i (h : i + 2 < n), TriOK (x ⟨i, by omega⟩) (x ⟨i + 1, by omega⟩) (x ⟨i + 2, h⟩)

lemma good_iff {n : ℕ} (x : Fin n → Row) : Good x ↔ Gd n x := by
  constructor
  · intro h i hi
    exact h ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩ rfl rfl
  · intro h i j l hj hl
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj'⟩ := j
    obtain ⟨l, hl'⟩ := l
    simp only at hj hl
    subst hj
    subst hl
    exact h i hl'

lemma Gd_succ (t : ℕ) (x : Fin (t + 3) → Row) :
    Gd (t + 3) x ↔ TriOK (x 0) (x 1) (x 2) ∧ Gd (t + 2) (Fin.tail x) := by
  unfold Gd
  constructor
  · intro h
    exact ⟨h 0 (by omega), fun i hi => h (i + 1) (by omega)⟩
  · rintro ⟨a, h1⟩ i hi
    cases i with
    | zero => exact a
    | succ i => exact h1 i (by omega)

def OK : (t : ℕ) → Row → Row → (Fin t → Row) → Prop
  | 0, _, _, _ => True
  | t + 1, p, r, y => TriOK p r (y 0) ∧ OK t r (y 0) (Fin.tail y)

instance decOK : ∀ (t : ℕ) (p r : Row) (y : Fin t → Row), Decidable (OK t p r y)
  | 0, _, _, _ => instDecidableTrue
  | t + 1, _, _, _ => @instDecidableAnd _ _ _ (decOK t _ _ _)

lemma Gd_chain : ∀ (t : ℕ) (x : Fin (t + 2) → Row),
    Gd (t + 2) x ↔ OK t (x 0) (x 1) (Fin.tail (Fin.tail x)) := by
  intro t
  induction t with
  | zero =>
    intro x
    exact ⟨fun _ => trivial, fun _ i hi => absurd hi (by omega)⟩
  | succ t ih =>
    intro x
    rw [Gd_succ, ih]
    rfl

/-! ### Counting -/

lemma fib {m : ℕ} (R : Row → (Fin m → Row) → Prop) [∀ c y, Decidable (R c y)] :
    ((univ : Finset (Fin (m + 1) → Row)).filter (fun x => R (x 0) (Fin.tail x))).card =
      ∑ c : Row, ((univ : Finset (Fin m → Row)).filter (fun y => R c y)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (m + 1) → Row => x 0) (t := Finset.univ)
    (by simp)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.filter_filter]
  refine Finset.card_bij' (fun y _ => Fin.tail y) (fun y _ => Fin.cons c y) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [← hy.2]; exact hy.1
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simp only [Fin.cons_zero, Fin.tail_cons, and_true]
    exact hy
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [← hy.2]
    exact Fin.cons_self_tail y
  · intro y _
    exact Fin.tail_cons _ _

def C (t : ℕ) (p r : Row) : ℕ := ((univ : Finset (Fin t → Row)).filter (fun y => OK t p r y)).card

lemma C_zero (p r : Row) : C 0 p r = 1 := by
  unfold C
  rw [Finset.card_filter, Fintype.sum_unique]
  rfl

lemma C_succ (t : ℕ) (p r : Row) :
    C (t + 1) p r = ∑ y : Row, if TriOK p r y then C t r y else 0 := by
  unfold C
  refine (fib (fun y z => TriOK p r y ∧ OK t r y z)).trans ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  · congr 1
    ext z; simp [h]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro z _ ⟨h1, _⟩
    exact h h1

lemma a_eq (n : ℕ) : a (n + 1) = ∑ r0 : Row, ∑ r1 : Row, C n r0 r1 := by
  classical
  unfold a
  rw [Nat.card_eq_fintype_card]
  refine (Fintype.card_congr (Equiv.subtypeEquivRight
    (fun x => (good_iff x).trans (Gd_chain n x)))).trans ?_
  rw [Fintype.card_subtype]
  refine (fib (fun r0 z => OK n r0 (z 0) (Fin.tail z))).trans ?_
  refine Finset.sum_congr rfl fun r0 _ => ?_
  exact fib (fun r1 w => OK n r0 r1 w)

/-! ### Codes -/

def dec (k : Fin 4) : Row := fun j => ⟨(k.val / 2 ^ j.val) % 2, Nat.mod_lt _ (by norm_num)⟩

def code (r : Row) : Fin 4 := ⟨(r 0).val + 2 * (r 1).val, by omega⟩

lemma code_dec : ∀ k : Fin 4, code (dec k) = k := by decide

lemma dec_code (r : Row) : dec (code r) = r := by
  funext j
  apply Fin.ext
  have h0 := (r 0).isLt
  have h1 := (r 1).isLt
  fin_cases j <;> simp [dec, code] <;> omega

lemma dec_bij : Function.Bijective dec := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => by rw [← code_dec x, ← code_dec y, h], by simp⟩

lemma sum_row (f : Row → ℕ) : ∑ r : Row, f r = ∑ k : Fin 4, f (dec k) :=
  (Fintype.sum_bijective dec dec_bij _ _ (fun _ => rfl)).symm

def dg (k j : ℕ) : ℕ := k / 2 ^ j % 2

def triB (a b c : ℕ) : Bool :=
  decide ((dg a 0 : ℤ) * dg b 1 - (dg a 1 : ℤ) * dg b 0 ≤ (dg b 0 : ℤ) * dg c 1 - (dg b 1 : ℤ) * dg c 0)

lemma tri_B : ∀ x y z : Fin 4, TriOK (dec x) (dec y) (dec z) ↔ triB x y z = true := by decide

def cntN : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | t + 1, p, r => ((List.range 4).map (fun y => if triB p r y then cntN t r y else 0)).sum

lemma cnt_succ (t p r : ℕ) :
    cntN (t + 1) p r = (if triB p r 0 then cntN t r 0 else 0) + (if triB p r 1 then cntN t r 1 else 0) +
      (if triB p r 2 then cntN t r 2 else 0) + (if triB p r 3 then cntN t r 3 else 0) := by
  simp [cntN, List.range_succ, add_assoc]

lemma C_cnt : ∀ (t : ℕ) (x y : Fin 4), C t (dec x) (dec y) = cntN t x y := by
  intro t
  induction t with
  | zero => intro x y; rw [C_zero]; rfl
  | succ t ih =>
    intro x y
    rw [C_succ, sum_row, Fin.sum_univ_four, cnt_succ]
    simp only [ih, tri_B]
    rfl

lemma a_cnt (n : ℕ) : (a (n + 1) : ℤ) = ∑ x : Fin 4, ∑ y : Fin 4, (cntN n x y : ℤ) := by
  rw [a_eq, sum_row]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Nat.cast_sum, sum_row]
  push_cast
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [C_cnt]

/-! ### The recurrence -/

def W (t x y : ℕ) : ℤ := (cntN (t + 3) x y : ℤ) - 3 * cntN (t + 2) x y + 2 * cntN t x y

lemma lin4 (c0 c1 c2 c3 : Bool) (A B D : ℕ → ℤ) :
    ((if c0 then A 0 else 0) + (if c1 then A 1 else 0) + (if c2 then A 2 else 0) + (if c3 then A 3 else 0)) -
      3 * ((if c0 then B 0 else 0) + (if c1 then B 1 else 0) + (if c2 then B 2 else 0) +
        (if c3 then B 3 else 0)) +
      2 * ((if c0 then D 0 else 0) + (if c1 then D 1 else 0) + (if c2 then D 2 else 0) +
        (if c3 then D 3 else 0)) =
    (if c0 then A 0 - 3 * B 0 + 2 * D 0 else 0) + (if c1 then A 1 - 3 * B 1 + 2 * D 1 else 0) +
      (if c2 then A 2 - 3 * B 2 + 2 * D 2 else 0) + (if c3 then A 3 - 3 * B 3 + 2 * D 3 else 0) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> simp only [if_true, if_false, Bool.false_eq_true] <;> ring

lemma W_step (t x y : ℕ) :
    W (t + 1) x y = (if triB x y 0 then W t y 0 else 0) + (if triB x y 1 then W t y 1 else 0) +
      (if triB x y 2 then W t y 2 else 0) + (if triB x y 3 then W t y 3 else 0) := by
  have e1 : cntN (t + 1 + 3) x y = _ := cnt_succ (t + 3) x y
  have e2 : cntN (t + 1 + 2) x y = _ := cnt_succ (t + 2) x y
  have e3 := cnt_succ t x y
  show (cntN (t + 1 + 3) x y : ℤ) - 3 * cntN (t + 1 + 2) x y + 2 * cntN (t + 1) x y = _
  rw [e1, e2, e3]
  push_cast
  exact lin4 _ _ _ _ (fun k => (cntN (t + 3) y k : ℤ)) (fun k => (cntN (t + 2) y k : ℤ))
    (fun k => (cntN t y k : ℤ))

lemma W_base : ∀ x : Fin 4, ∀ y : Fin 4, W 3 x y = 0 := by decide +kernel

lemma W_zero : ∀ t : ℕ, ∀ x y : ℕ, x < 4 → y < 4 → W (t + 3) x y = 0 := by
  intro t
  induction t with
  | zero => intro x y hx hy; exact W_base ⟨x, hx⟩ ⟨y, hy⟩
  | succ t ih =>
    intro x y _ hy
    rw [show t + 1 + 3 = (t + 3) + 1 by omega, W_step, ih y 0 hy (by norm_num), ih y 1 hy (by norm_num),
      ih y 2 hy (by norm_num), ih y 3 hy (by norm_num)]
    simp

theorem recurrence (n : ℕ) (hn : 7 ≤ n) : (a n : ℤ) = 3 * (a (n - 1) : ℤ) - 2 * (a (n - 3) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  rw [show m + 7 - 1 = (m + 5) + 1 by omega, show m + 7 - 3 = (m + 3) + 1 by omega,
    show m + 7 = (m + 6) + 1 by omega, a_cnt, a_cnt, a_cnt, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := W_zero m x y x.isLt y.isLt
  unfold W at h
  rw [show m + 3 + 3 = m + 6 by omega, show m + 3 + 2 = m + 5 by omega] at h
  linarith

lemma vals : ((∑ x : Fin 4, ∑ y : Fin 4, (cntN 0 x y : ℤ)) = 16) ∧
    ((∑ x : Fin 4, ∑ y : Fin 4, (cntN 1 x y : ℤ)) = 47) ∧
    ((∑ x : Fin 4, ∑ y : Fin 4, (cntN 2 x y : ℤ)) = 125) ∧
    ((∑ x : Fin 4, ∑ y : Fin 4, (cntN 3 x y : ℤ)) = 335) ∧
    ((∑ x : Fin 4, ∑ y : Fin 4, (cntN 4 x y : ℤ)) = 907) ∧
    ((∑ x : Fin 4, ∑ y : Fin 4, (cntN 5 x y : ℤ)) = 2470) := by
  decide +kernel

lemma a1 : (a 1 : ℤ) = 16 := by rw [a_cnt]; exact vals.1
lemma a2 : (a 2 : ℤ) = 47 := by rw [a_cnt]; exact vals.2.1
lemma a3 : (a 3 : ℤ) = 125 := by rw [a_cnt]; exact vals.2.2.1
lemma a4 : (a 4 : ℤ) = 335 := by rw [a_cnt]; exact vals.2.2.2.1
lemma a5 : (a 5 : ℤ) = 907 := by rw [a_cnt]; exact vals.2.2.2.2.1
lemma a6 : (a 6 : ℤ) = 2470 := by rw [a_cnt]; exact vals.2.2.2.2.2

/-! ### The generating function -/

lemma brec (k : ℕ) (hk : 6 ≤ k) :
    (a (k + 1) : ℚ) = 3 * (a k : ℚ) - 2 * (a (k - 2) : ℚ) := by
  have h := recurrence (k + 1) (by omega)
  rw [show k + 1 - 1 = k by omega, show k + 1 - 3 = k - 2 by omega] at h
  exact_mod_cast h

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => (a (n + 1) : ℚ)) = G := by
  have q1 : (a 1 : ℚ) = 16 := by exact_mod_cast a1
  have q2 : (a 2 : ℚ) = 47 := by exact_mod_cast a2
  have q3 : (a 3 : ℚ) = 125 := by exact_mod_cast a3
  have q4 : (a 4 : ℚ) = 335 := by exact_mod_cast a4
  have q5 : (a 5 : ℚ) = 907 := by exact_mod_cast a5
  have q6 : (a 6 : ℚ) = 2470 := by exact_mod_cast a6
  unfold G
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  set A : PowerSeries ℚ := PowerSeries.mk (fun n => (a (n + 1) : ℚ)) with hA
  have hD : A * ((1 - X) * (1 - 2 * X - 2 * X ^ 2)) =
      A - PowerSeries.C (3 : ℚ) * (A * X ^ 1) + PowerSeries.C (2 : ℚ) * (A * X ^ 3) := by
    simp only [map_ofNat]; ring
  have hN : (16 - X - 16 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4 - X ^ 5 : PowerSeries ℚ) =
      PowerSeries.C (16 : ℚ) - PowerSeries.C (1 : ℚ) * X ^ 1 - PowerSeries.C (16 : ℚ) * X ^ 2 -
        PowerSeries.C (8 : ℚ) * X ^ 3 - PowerSeries.C (4 : ℚ) * X ^ 4 - PowerSeries.C (1 : ℚ) * X ^ 5 := by
    simp only [map_ofNat, map_one]; ring
  rw [hD, hN]
  ext k
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk, coeff_C]
  rcases Nat.lt_or_ge k 6 with h | h
  · interval_cases k <;> norm_num [q1, q2, q3, q4, q5, q6]
  · have r := brec k (by omega)
    simp only [show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega, show 4 ≤ k by omega,
      show 5 ≤ k by omega, if_true, show k ≠ 0 by omega, show k - 1 ≠ 0 by omega, show k - 2 ≠ 0 by omega,
      show k - 3 ≠ 0 by omega, show k - 4 ≠ 0 by omega, show k - 5 ≠ 0 by omega, if_false]
    rw [show k - 1 + 1 = k by omega, show k - 3 + 1 = k - 2 by omega]
    linear_combination r

/-! ### The closed form -/

noncomputable def F (n : ℕ) : ℝ :=
  (112 + (193 - 113 * Real.sqrt 3) * (1 - Real.sqrt 3) ^ n +
    (1 + Real.sqrt 3) ^ n * (193 + 113 * Real.sqrt 3)) / 24

lemma F_rec (n : ℕ) : F (n + 3) = 3 * F (n + 2) - 2 * F n := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (1 - Real.sqrt 3) ^ 3 - 3 * (1 - Real.sqrt 3) ^ 2 + 2 = 0 := by
    linear_combination (-Real.sqrt 3) * hs
  have h2 : (1 + Real.sqrt 3) ^ 3 - 3 * (1 + Real.sqrt 3) ^ 2 + 2 = 0 := by
    linear_combination (Real.sqrt 3) * hs
  unfold F
  linear_combination ((193 - 113 * Real.sqrt 3) * (1 - Real.sqrt 3) ^ n / 24) * h1 +
    ((1 + Real.sqrt 3) ^ n * (193 + 113 * Real.sqrt 3) / 24) * h2

lemma F0 : F 0 = 83 / 4 := by unfold F; ring
lemma F1 : F 1 = 49 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold F; linear_combination (226 / 24 : ℝ) * hs
lemma F2 : F 2 = 251 / 2 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold F; linear_combination (838 / 24 : ℝ) * hs

theorem closed (n : ℕ) (hn : 3 ≤ n) : (a (n + 1) : ℝ) = F n := by
  have r0 := F_rec 0
  have r1 := F_rec 1
  have r2 := F_rec 2
  simp only [zero_add, Nat.reduceAdd] at r0 r1 r2
  have e3 : F 3 = 335 := by rw [r0, F2, F0]; norm_num
  have e4 : F 4 = 907 := by rw [r1, e3, F1]; norm_num
  have e5 : F 5 = 2470 := by rw [r2, e4, F2]; norm_num
  have b4 : (a 4 : ℝ) = 335 := by exact_mod_cast a4
  have b5 : (a 5 : ℝ) = 907 := by exact_mod_cast a5
  have b6 : (a 6 : ℝ) = 2470 := by exact_mod_cast a6
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n
      · rw [e3]; exact b4
      · rw [e4]; exact b5
      · rw [e5]; exact b6
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have r := recurrence (m + 3 + 1) (by omega)
      rw [show m + 3 + 1 - 1 = (m + 2) + 1 by omega, show m + 3 + 1 - 3 = m + 1 by omega] at r
      have r' : (a (m + 3 + 1) : ℝ) = 3 * (a (m + 2 + 1) : ℝ) - 2 * (a (m + 1) : ℝ) := by exact_mod_cast r
      rw [r', ih (m + 2) (by omega) (by omega), ih m (by omega) (by omega), F_rec]

theorem result : type_of% @OMA.S_oeis_a204609.main :=
  ⟨recurrence, gf, fun n hn => closed n hn⟩

end OMA.P_a204609

theorem OMA.solution : type_of% @OMA.S_oeis_a204609.main := OMA.P_a204609.result
