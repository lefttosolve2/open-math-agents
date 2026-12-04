import OMAStatements.S_oeis_a005777
import Mathlib



open Finset PowerSeries

namespace OMA.A005777Fast

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def dAt : ℕ → ℤ
  | 0 => 1
  | 1 => -5
  | 2 => 7
  | 3 => -1
  | 4 => 2
  | 5 => -10
  | 6 => 2
  | 7 => 2
  | 8 => 5
  | 9 => -1
  | 10 => -1
  | 11 => -1
  | _ => 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def pAt : ℕ → ℤ
  | 1 => 1
  | 2 => 4
  | 3 => -15
  | _ => 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def rhsAt : ℕ → ℤ
  | 3 => 33
  | 4 => -69
  | 5 => 16
  | 6 => -14
  | 7 => 82
  | 8 => -8
  | 9 => -20
  | 10 => -38
  | 11 => 9
  | 12 => 9
  | 13 => 8
  | _ => 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def qAt (t : ℕ) : ℤ := if t ≤ 11 then dAt (11 - t) else 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def oneSub : ℕ → ℤ
  | 0 => 1
  | 1 => -1
  | _ => 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def trib : ℕ → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => -1
  | _ => 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def cMul (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ range (n + 1), a j * b (n - j)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def cPow (a : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ => 0
  | m + 1, n => cMul (cPow a m) a n

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma dAt_high {n : ℕ} (hn : 11 < n) : dAt n = 0 := by
  have hk : n = (n - 12) + 12 := by omega
  rw [hk]
  rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma pAt_high {n : ℕ} (hn : 3 < n) : pAt n = 0 := by
  have hk : n = (n - 4) + 4 := by omega
  rw [hk]
  rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma oneSub_high (i : ℕ) (hi : 1 < i) : oneSub i = 0 := by
  have hk : i = (i - 2) + 2 := by omega
  rw [hk]
  rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma trib_high (i : ℕ) (hi : 3 < i) : trib i = 0 := by
  have hk : i = (i - 4) + 4 := by omega
  rw [hk]
  rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma cMul_support {a b : ℕ → ℤ} {A B n : ℕ}
    (ha : ∀ i, A < i → a i = 0) (hb : ∀ i, B < i → b i = 0)
    (hn : A + B < n) : cMul a b n = 0 := by
  unfold cMul
  refine Finset.sum_eq_zero ?_
  intro j hj
  rw [mem_range] at hj
  by_cases hja : A < j
  · simp [ha j hja]
  · have hjb : B < n - j := by omega
    simp [hb (n - j) hjb]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma cPow_support (a : ℕ → ℤ) (A : ℕ) (ha : ∀ i, A < i → a i = 0) :
    ∀ m n, m * A < n → cPow a m n = 0 := by
  intro m
  induction m with
  | zero =>
    intro n hn
    cases n with
    | zero => omega
    | succ n => rfl
  | succ m ih =>
    intro n hn
    simp only [cPow]
    exact cMul_support (A := m * A) (B := A) (ha := fun i hi => ih i hi) ha
      (by rw [Nat.succ_mul] at hn; exact hn)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma coeff_one_sub (n : ℕ) : coeff n (1 - X : ℤ⟦X⟧) = oneSub n := by
  rw [sub_eq_add_neg]
  cases n with
  | zero => simp [oneSub, map_add, map_neg, coeff_one, coeff_X]
  | succ n =>
    cases n with
    | zero => simp [oneSub, map_add, map_neg, coeff_one, coeff_X]
    | succ n => simp [oneSub, map_add, map_neg, coeff_one, coeff_X]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma coeff_trib (n : ℕ) : coeff n (1 - X - X ^ 2 - X ^ 3 : ℤ⟦X⟧) = trib n := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  cases n with
  | zero => simp [trib, map_add, map_neg, coeff_one, coeff_X, coeff_X_pow]
  | succ n =>
    cases n with
    | zero => simp [trib, map_add, map_neg, coeff_one, coeff_X, coeff_X_pow]
    | succ n =>
      cases n with
      | zero => simp [trib, map_add, map_neg, coeff_one, coeff_X, coeff_X_pow]
      | succ n =>
        cases n with
        | zero => simp [trib, map_add, map_neg, coeff_one, coeff_X, coeff_X_pow]
        | succ n => simp [trib, map_add, map_neg, coeff_one, coeff_X, coeff_X_pow]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma coeff_mul_series {f g : ℤ⟦X⟧} {af ag : ℕ → ℤ}
    (hf : ∀ n, coeff n f = af n) (hg : ∀ n, coeff n g = ag n) (n : ℕ) :
    coeff n (f * g) = cMul af ag n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g)]
  simp [cMul, hf, hg]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma coeff_cpow {f : ℤ⟦X⟧} {af : ℕ → ℤ} (hf : ∀ n, coeff n f = af n) :
    ∀ m n, coeff n (f ^ m) = cPow af m n := by
  intro m
  induction m with
  | zero =>
    intro n
    cases n with
    | zero => simp [cPow, coeff_one]
    | succ n => simp [cPow, coeff_one]
  | succ m ih =>
    intro n
    rw [pow_succ]
    simpa [cPow] using coeff_mul_series ih hf n

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma coeff_den (n : ℕ) :
    coeff n (((1 - X) ^ 2 * (1 - X - X ^ 2 - X ^ 3) ^ 3 : ℤ⟦X⟧)) = dAt n := by
  have hsq : ∀ i, coeff i ((1 - X) ^ 2 : ℤ⟦X⟧) = cPow oneSub 2 i :=
    coeff_cpow coeff_one_sub 2
  have hcu : ∀ i, coeff i ((1 - X - X ^ 2 - X ^ 3) ^ 3 : ℤ⟦X⟧) = cPow trib 3 i :=
    coeff_cpow coeff_trib 3
  rw [coeff_mul_series hsq hcu]
  by_cases hn : n ≤ 11
  · interval_cases n <;> decide
  · have hn' : 11 < n := by omega
    have hzero : cMul (cPow oneSub 2) (cPow trib 3) n = 0 := by
      refine cMul_support (A := 2) (B := 9) ?_ ?_ hn'
      · intro i hi
        exact cPow_support oneSub 1 oneSub_high 2 i (by omega)
      · intro i hi
        exact cPow_support trib 3 trib_high 3 i (by omega)
    rw [hzero, dAt_high hn']

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma coeff_C_X (a : ℤ) (n : ℕ) : coeff n (C a * X) = if n = 1 then a else 0 := by
  rw [coeff_C_mul, coeff_X]
  split_ifs <;> simp

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma ps_mul_pow (a k : ℕ) : ((a : ℤ⟦X⟧) * X ^ k) = C (a : ℤ) * X ^ k := by
  have h : (a : ℤ⟦X⟧) = C (a : ℤ) := by simp
  rw [h]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma ps_mul_X (a : ℕ) : ((a : ℤ⟦X⟧) * X) = C (a : ℤ) * X := by
  have h : (a : ℤ⟦X⟧) = C (a : ℤ) := by simp
  rw [h]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma ps_const (a : ℕ) : (a : ℤ⟦X⟧) = C (a : ℤ) := by simp

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
noncomputable def pSeries : ℤ⟦X⟧ := X + 4 * X ^ 2 - 15 * X ^ 3

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma coeff_pSeries (n : ℕ) : coeff n pSeries = pAt n := by
  have h4 : (4 * X ^ 2 : ℤ⟦X⟧) = C (4 : ℤ) * X ^ 2 := by
    have h : (4 : ℤ⟦X⟧) = C (4 : ℤ) := by simp
    rw [show (4 * X ^ 2 : ℤ⟦X⟧) = (4 : ℤ⟦X⟧) * X ^ 2 from rfl, h]
  have h15 : (15 * X ^ 3 : ℤ⟦X⟧) = C (15 : ℤ) * X ^ 3 := by
    have h : (15 : ℤ⟦X⟧) = C (15 : ℤ) := by simp
    rw [show (15 * X ^ 3 : ℤ⟦X⟧) = (15 : ℤ⟦X⟧) * X ^ 3 from rfl, h]
  simp only [pSeries, sub_eq_add_neg, map_add, map_neg, h4, h15, coeff_X, coeff_C_mul_X_pow]
  by_cases hn : n ≤ 3
  · interval_cases n <;> simp [pAt]
  · simp only [pAt]
    have h1 : ¬ n = 1 := by omega
    have h2 : ¬ n = 2 := by omega
    have h3 : ¬ n = 3 := by omega
    simp [h1, h2, h3]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
noncomputable def rhsInner : ℤ⟦X⟧ :=
  33 - 69 * X + 16 * X ^ 2 - 14 * X ^ 3 + 82 * X ^ 4 - 8 * X ^ 5 -
    20 * X ^ 6 - 38 * X ^ 7 + 9 * X ^ 8 + 9 * X ^ 9 + 8 * X ^ 10

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def rhsAtInner : ℕ → ℤ
  | 0 => 33
  | 1 => -69
  | 2 => 16
  | 3 => -14
  | 4 => 82
  | 5 => -8
  | 6 => -20
  | 7 => -38
  | 8 => 9
  | 9 => 9
  | 10 => 8
  | _ => 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma rhsAtInner_high {n : ℕ} (hn : 10 < n) : rhsAtInner n = 0 := by
  have hk : n = (n - 11) + 11 := by omega
  rw [hk]
  rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma rhsAt_high {n : ℕ} (hn : 13 < n) : rhsAt n = 0 := by
  have hk : n = (n - 14) + 14 := by omega
  rw [hk]
  rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma coeff_rhsInner (n : ℕ) : coeff n rhsInner = rhsAtInner n := by
  have h33 : (33 : ℤ⟦X⟧) = C (33 : ℤ) := by simp
  have h69 : (69 * X : ℤ⟦X⟧) = C (69 : ℤ) * X := by
    have h : (69 : ℤ⟦X⟧) = C (69 : ℤ) := by simp
    rw [show (69 * X : ℤ⟦X⟧) = (69 : ℤ⟦X⟧) * X from rfl, h]
  have h16 : (16 * X ^ 2 : ℤ⟦X⟧) = C (16 : ℤ) * X ^ 2 := by
    have h : (16 : ℤ⟦X⟧) = C (16 : ℤ) := by simp
    rw [show (16 * X ^ 2 : ℤ⟦X⟧) = (16 : ℤ⟦X⟧) * X ^ 2 from rfl, h]
  have h14 : (14 * X ^ 3 : ℤ⟦X⟧) = C (14 : ℤ) * X ^ 3 := by
    have h : (14 : ℤ⟦X⟧) = C (14 : ℤ) := by simp
    rw [show (14 * X ^ 3 : ℤ⟦X⟧) = (14 : ℤ⟦X⟧) * X ^ 3 from rfl, h]
  have h82 : (82 * X ^ 4 : ℤ⟦X⟧) = C (82 : ℤ) * X ^ 4 := by
    have h : (82 : ℤ⟦X⟧) = C (82 : ℤ) := by simp
    rw [show (82 * X ^ 4 : ℤ⟦X⟧) = (82 : ℤ⟦X⟧) * X ^ 4 from rfl, h]
  have h8 : (8 * X ^ 5 : ℤ⟦X⟧) = C (8 : ℤ) * X ^ 5 := by
    have h : (8 : ℤ⟦X⟧) = C (8 : ℤ) := by simp
    rw [show (8 * X ^ 5 : ℤ⟦X⟧) = (8 : ℤ⟦X⟧) * X ^ 5 from rfl, h]
  have h20 : (20 * X ^ 6 : ℤ⟦X⟧) = C (20 : ℤ) * X ^ 6 := by
    have h : (20 : ℤ⟦X⟧) = C (20 : ℤ) := by simp
    rw [show (20 * X ^ 6 : ℤ⟦X⟧) = (20 : ℤ⟦X⟧) * X ^ 6 from rfl, h]
  have h38 : (38 * X ^ 7 : ℤ⟦X⟧) = C (38 : ℤ) * X ^ 7 := by
    have h : (38 : ℤ⟦X⟧) = C (38 : ℤ) := by simp
    rw [show (38 * X ^ 7 : ℤ⟦X⟧) = (38 : ℤ⟦X⟧) * X ^ 7 from rfl, h]
  have h9 : (9 * X ^ 8 : ℤ⟦X⟧) = C (9 : ℤ) * X ^ 8 := by
    have h : (9 : ℤ⟦X⟧) = C (9 : ℤ) := by simp
    rw [show (9 * X ^ 8 : ℤ⟦X⟧) = (9 : ℤ⟦X⟧) * X ^ 8 from rfl, h]
  have h9b : (9 * X ^ 9 : ℤ⟦X⟧) = C (9 : ℤ) * X ^ 9 := by
    have h : (9 : ℤ⟦X⟧) = C (9 : ℤ) := by simp
    rw [show (9 * X ^ 9 : ℤ⟦X⟧) = (9 : ℤ⟦X⟧) * X ^ 9 from rfl, h]
  have h8b : (8 * X ^ 10 : ℤ⟦X⟧) = C (8 : ℤ) * X ^ 10 := by
    have h : (8 : ℤ⟦X⟧) = C (8 : ℤ) := by simp
    rw [show (8 * X ^ 10 : ℤ⟦X⟧) = (8 : ℤ⟦X⟧) * X ^ 10 from rfl, h]
  simp only [rhsInner, sub_eq_add_neg, map_add, map_neg, h33, h69, h16, h14, h82, h8, h20, h38,
    h9, h9b, h8b, coeff_C, coeff_C_X, coeff_C_mul_X_pow]
  by_cases hn : n ≤ 10
  · interval_cases n <;> simp [rhsAtInner]
  · simp only [rhsAtInner]
    have h0 : ¬ n = 0 := by omega
    have h1 : ¬ n = 1 := by omega
    have h2 : ¬ n = 2 := by omega
    have h3 : ¬ n = 3 := by omega
    have h4 : ¬ n = 4 := by omega
    have h5 : ¬ n = 5 := by omega
    have h6 : ¬ n = 6 := by omega
    have h7 : ¬ n = 7 := by omega
    have h8n : ¬ n = 8 := by omega
    have h9n : ¬ n = 9 := by omega
    have h10 : ¬ n = 10 := by omega
    simp [h0, h1, h2, h3, h4, h5, h6, h7, h8n, h9n, h10]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma coeff_rhs (n : ℕ) :
    coeff n (X ^ 3 * rhsInner) = rhsAt n := by
  rw [coeff_X_pow_mul']
  by_cases hn : 3 ≤ n
  · rw [if_pos hn]
    by_cases hsmall : n ≤ 13
    · interval_cases n <;> simp [coeff_rhsInner, rhsAt, rhsAtInner]
    · rw [coeff_rhsInner, rhsAtInner_high (by omega : 10 < n - 3)]
      exact (rhsAt_high (by omega)).symm
  · rw [if_neg hn]
    have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def mulV (v : Fin 8 → ℤ) : Fin 8 → ℤ := fun i =>
  match i.1 with
  | 0 => v 0
  | 1 => v 0 + v 1 + v 2
  | 2 => v 0 + v 1 + v 4
  | 3 => v 2 + v 3 + v 4 + v 5 + v 6
  | 4 => v 0 + v 1
  | 5 => v 2 + v 3
  | 6 => v 4 + v 5
  | 7 => v 6 + v 7
  | _ => 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def mulVT (v : Fin 8 → ℤ) : Fin 8 → ℤ := fun i =>
  match i.1 with
  | 0 => v 0 + v 1 + v 2 + v 4
  | 1 => v 1 + v 2 + v 4
  | 2 => v 1 + v 3 + v 5
  | 3 => v 3 + v 5
  | 4 => v 2 + v 3 + v 6
  | 5 => v 3 + v 6
  | 6 => v 3 + v 7
  | 7 => v 7
  | _ => 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def dot8 (u v : Fin 8 → ℤ) : ℤ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 +
    u 4 * v 4 + u 5 * v 5 + u 6 * v 6 + u 7 * v 7

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mulV_zero (v : Fin 8 → ℤ) : mulV v 0 = v 0 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mulV_one (v : Fin 8 → ℤ) : mulV v 1 = v 0 + v 1 + v 2 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mulV_two (v : Fin 8 → ℤ) : mulV v 2 = v 0 + v 1 + v 4 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mulV_three (v : Fin 8 → ℤ) : mulV v 3 = v 2 + v 3 + v 4 + v 5 + v 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mulV_four (v : Fin 8 → ℤ) : mulV v 4 = v 0 + v 1 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mulV_five (v : Fin 8 → ℤ) : mulV v 5 = v 2 + v 3 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mulV_six (v : Fin 8 → ℤ) : mulV v 6 = v 4 + v 5 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mulV_seven (v : Fin 8 → ℤ) : mulV v 7 = v 6 + v 7 := rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mulVT_zero (v : Fin 8 → ℤ) : mulVT v 0 = v 0 + v 1 + v 2 + v 4 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mulVT_one (v : Fin 8 → ℤ) : mulVT v 1 = v 1 + v 2 + v 4 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mulVT_two (v : Fin 8 → ℤ) : mulVT v 2 = v 1 + v 3 + v 5 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mulVT_three (v : Fin 8 → ℤ) : mulVT v 3 = v 3 + v 5 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mulVT_four (v : Fin 8 → ℤ) : mulVT v 4 = v 2 + v 3 + v 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mulVT_five (v : Fin 8 → ℤ) : mulVT v 5 = v 3 + v 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mulVT_six (v : Fin 8 → ℤ) : mulVT v 6 = v 3 + v 7 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mulVT_seven (v : Fin 8 → ℤ) : mulVT v 7 = v 7 := rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma dot_mulV (u v : Fin 8 → ℤ) : dot8 u (mulV v) = dot8 (mulVT u) v := by
  simp only [dot8, mulV_zero, mulV_one, mulV_two, mulV_three, mulV_four, mulV_five, mulV_six,
    mulV_seven, mulVT_zero, mulVT_one, mulVT_two, mulVT_three, mulVT_four, mulVT_five, mulVT_six,
    mulVT_seven]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mulVT_add (u v : Fin 8 → ℤ) :
    mulVT (fun i => u i + v i) = fun i => mulVT u i + mulVT v i := by
  funext i
  fin_cases i <;> simp [mulVT] <;> ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma dot_add_left (u v w : Fin 8 → ℤ) :
    dot8 (fun i => u i + v i) w = dot8 u w + dot8 v w := by
  simp only [dot8]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma dot_add_right (u v w : Fin 8 → ℤ) :
    dot8 u (fun i => v i + w i) = dot8 u v + dot8 u w := by
  simp only [dot8]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma dot_smul_left (c : ℤ) (u v : Fin 8 → ℤ) :
    dot8 (fun i => c * u i) v = c * dot8 u v := by
  simp only [dot8]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma dot_smul_right (c : ℤ) (u v : Fin 8 → ℤ) :
    dot8 u (fun i => c * v i) = c * dot8 u v := by
  simp only [dot8]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def pair (lz ly z y : Fin 8 → ℤ) : ℤ := dot8 lz z + dot8 ly y

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma pair_add (lz ly az ay z y : Fin 8 → ℤ) :
    pair (fun i => lz i + az i) (fun i => ly i + ay i) z y =
      pair lz ly z y + pair az ay z y := by
  simp only [pair, dot_add_left]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma pair_coeff (c : ℤ) (e z y : Fin 8 → ℤ) :
    pair (fun i => c * 7 * e i) (fun i => c * e i) z y =
      c * pair (fun i => 7 * e i) e z y := by
  simp only [pair, dot_smul_left]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma pair_left (lz ly z y : Fin 8 → ℤ) :
    pair (mulVT (fun i => lz i + ly i)) (mulVT ly) z y =
      pair lz ly (mulV z) (mulV (fun i => y i + z i)) := by
  simp only [pair]
  rw [dot_mulV, dot_mulV, mulVT_add]
  rw [dot_add_left, dot_add_right]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def leftMul (lz ly : Fin 8 → ℤ) : (Fin 8 → ℤ) × (Fin 8 → ℤ) :=
  (mulVT (fun i => lz i + ly i), mulVT ly)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def hornerRec (e : Fin 8 → ℤ) : ℕ → (Fin 8 → ℤ) × (Fin 8 → ℤ)
  | 0 => (fun _ => 0, fun _ => 0)
  | n + 1 =>
    let prev := hornerRec e n
    let stepped := leftMul prev.1 prev.2
    let c := qAt (11 - n)
    (fun i => stepped.1 i + c * 7 * e i, fun i => stepped.2 i + c * e i)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def sAt (e : Fin 8 → ℤ) (z y : ℕ → Fin 8 → ℤ) (k : ℕ) : ℤ :=
  pair (fun i => 7 * e i) e (z k) (y k)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma horner_spec (e : Fin 8 → ℤ) (z y : ℕ → Fin 8 → ℤ)
    (hz : ∀ k, z (k + 1) = mulV (z k))
    (hy : ∀ k, y (k + 1) = mulV (fun i => y k i + z k i)) :
    ∀ n, n ≤ 12 → ∀ k,
      pair (hornerRec e n).1 (hornerRec e n).2 (z k) (y k) =
        ∑ j ∈ range n, qAt (11 - j) * sAt e z y (k + (n - 1 - j)) := by
  intro n
  induction n with
  | zero =>
    intro _ k
    simp [hornerRec, pair, dot8]
  | succ n ih =>
    intro hn k
    have ihn := ih (Nat.le_of_succ_le hn) (k + 1)
    simp only [hornerRec, leftMul]
    have hshift :
        pair (mulVT (fun i => (hornerRec e n).1 i + (hornerRec e n).2 i))
            (mulVT (hornerRec e n).2) (z k) (y k) =
          pair (hornerRec e n).1 (hornerRec e n).2 (z (k + 1)) (y (k + 1)) := by
      rw [pair_left]
      rw [← hz, ← hy]
    rw [pair_add, pair_coeff, hshift, ihn, Finset.sum_range_succ]
    refine congr_arg₂ HAdd.hAdd ?_ ?_
    · refine Finset.sum_congr rfl ?_
      intro j hj
      rw [mem_range] at hj
      have : (k + 1) + (n - 1 - j) = k + ((n + 1) - 1 - j) := by omega
      rw [this]
    · have hidx : k + ((n + 1) - 1 - n) = k := by omega
      rw [hidx]
      rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def vInit : Fin 4 → Fin 8 → ℤ
  | ⟨0, _⟩ => fun i =>
      match i.1 with
      | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 4 | 4 => 0 | 5 => 2 | 6 => 1 | 7 => 1 | _ => 0
  | ⟨1, _⟩ => fun i =>
      match i.1 with
      | 0 => 0 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 0 | _ => 0
  | ⟨2, _⟩ => fun i =>
      match i.1 with
      | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 3 | 4 => 2 | 5 => 2 | 6 => 1 | 7 => 0 | _ => 0
  | ⟨3, _⟩ => fun i =>
      match i.1 with
      | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 0 | 6 => 0 | 7 => 0 | _ => 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def eEnd : Fin 4 → Fin 8 → ℤ
  | ⟨0, _⟩ => fun i =>
      match i.1 with
      | 0 => 36 | 1 => 23 | 2 => 17 | 3 => 8 | 4 => 14 | 5 => 7 | 6 => 5 | 7 => 1 | _ => 0
  | ⟨1, _⟩ => fun i =>
      match i.1 with
      | 0 => 17 | 1 => 10 | 2 => 6 | 3 => 2 | 4 => 5 | 5 => 2 | 6 => 1 | 7 => 0 | _ => 0
  | ⟨2, _⟩ => fun i =>
      match i.1 with
      | 0 => 23 | 1 => 14 | 2 => 10 | 3 => 4 | 4 => 7 | 5 => 3 | 6 => 2 | 7 => 0 | _ => 0
  | ⟨3, _⟩ => fun i =>
      match i.1 with
      | 0 => 8 | 1 => 4 | 2 => 2 | 3 => 0 | 4 => 1 | 5 => 0 | 6 => 0 | 7 => 0 | _ => 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def zSt (w : Fin 4) : ℕ → Fin 8 → ℤ
  | 0 => vInit w
  | k + 1 => mulV (zSt w k)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def ySt (w : Fin 4) : ℕ → Fin 8 → ℤ
  | 0 => fun _ => 0
  | k + 1 => mulV (fun i => ySt w k i + zSt w k i)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma z_step (w : Fin 4) (k : ℕ) : zSt w (k + 1) = mulV (zSt w k) := rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma y_step (w : Fin 4) (k : ℕ) :
    ySt w (k + 1) = mulV (fun i => ySt w k i + zSt w k i) := rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mulV_add (v w : Fin 8 → ℤ) :
    mulV (fun i => v i + w i) = fun i => mulV v i + mulV w i := by
  funext i
  fin_cases i <;> simp [mulV] <;> ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mulV_smul (c : ℤ) (v : Fin 8 → ℤ) :
    mulV (fun i => c * v i) = fun i => c * mulV v i := by
  funext i
  fin_cases i <;> simp [mulV] <;> ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma y_eq_mul (w : Fin 4) (k : ℕ) (i : Fin 8) :
    ySt w k i = (k : ℤ) * zSt w k i := by
  induction k generalizing i with
  | zero => simp [ySt]
  | succ k ih =>
    rw [y_step, z_step]
    have hlin : (fun i => ySt w k i + zSt w k i) =
        fun i => ((k : ℤ) + 1) * zSt w k i := by
      funext j
      rw [ih j]
      ring
    rw [hlin, mulV_smul]
    rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma s_dot (w : Fin 4) (k : ℕ) :
    sAt (eEnd w) (zSt w) (ySt w) k = ((k : ℤ) + 7) * dot8 (eEnd w) (zSt w k) := by
  simp only [sAt, pair]
  have hy : ySt w k = fun i => (k : ℤ) * zSt w k i := by
    funext i
    exact y_eq_mul w k i
  rw [hy, dot_smul_right, dot_smul_left]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def fastC (k : ℕ) : ℤ :=
  dot8 (eEnd 0) (zSt 0 k) + dot8 (eEnd 1) (zSt 1 k) +
    dot8 (eEnd 2) (zSt 2 k) + dot8 (eEnd 3) (zSt 3 k)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def literal : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => 18
  | 4 => 96
  | 5 => 265
  | 6 => 672
  | _ => 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def fastA (n : ℕ) : ℤ :=
  if n ≤ 6 then literal n else (n : ℤ) * fastC (n - 7)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma fastA_large (n : ℕ) (hn : 7 ≤ n) : fastA n = (n : ℤ) * fastC (n - 7) := by
  simp [fastA, show ¬ n ≤ 6 by omega]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma z_head (k : ℕ) : zSt 0 k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [z_step, mulV_zero, ih]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma z_head_mk {h : (0 : ℕ) < 4} (k : ℕ) : zSt ⟨0, h⟩ k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [z_step, mulV_zero, ih]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma horner_y_zero (w : Fin 4) (i : Fin 8) : (hornerRec (eEnd w) 12).2 i = 0 := by
  fin_cases w <;> fin_cases i <;> rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma horner_z_zero (w : Fin 4) (i : Fin 8) :
    (hornerRec (eEnd w) 12).1 i = if w.1 = 0 ∧ i.1 = 0 then -8 else 0 := by
  fin_cases w <;> fin_cases i <;> rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma horner_pair_zero (w : Fin 4) (k : ℕ) :
    pair (hornerRec (eEnd w) 12).1 (hornerRec (eEnd w) 12).2 (zSt w k) (ySt w k) = 0 := by
  fin_cases w <;> simp only [pair, dot8, horner_y_zero]
  · have h0 : (hornerRec (eEnd ⟨0, by omega⟩) 12).1 0 = -8 := by rfl
    have h1 : (hornerRec (eEnd ⟨0, by omega⟩) 12).1 1 = 0 := by rfl
    have h2 : (hornerRec (eEnd ⟨0, by omega⟩) 12).1 2 = 0 := by rfl
    have h3 : (hornerRec (eEnd ⟨0, by omega⟩) 12).1 3 = 0 := by rfl
    have h4 : (hornerRec (eEnd ⟨0, by omega⟩) 12).1 4 = 0 := by rfl
    have h5 : (hornerRec (eEnd ⟨0, by omega⟩) 12).1 5 = 0 := by rfl
    have h6 : (hornerRec (eEnd ⟨0, by omega⟩) 12).1 6 = 0 := by rfl
    have h7 : (hornerRec (eEnd ⟨0, by omega⟩) 12).1 7 = 0 := by rfl
    rw [h0, h1, h2, h3, h4, h5, h6, h7, z_head_mk]
    ring
  · have h0 : (hornerRec (eEnd ⟨1, by omega⟩) 12).1 0 = 0 := by rfl
    have h1 : (hornerRec (eEnd ⟨1, by omega⟩) 12).1 1 = 0 := by rfl
    have h2 : (hornerRec (eEnd ⟨1, by omega⟩) 12).1 2 = 0 := by rfl
    have h3 : (hornerRec (eEnd ⟨1, by omega⟩) 12).1 3 = 0 := by rfl
    have h4 : (hornerRec (eEnd ⟨1, by omega⟩) 12).1 4 = 0 := by rfl
    have h5 : (hornerRec (eEnd ⟨1, by omega⟩) 12).1 5 = 0 := by rfl
    have h6 : (hornerRec (eEnd ⟨1, by omega⟩) 12).1 6 = 0 := by rfl
    have h7 : (hornerRec (eEnd ⟨1, by omega⟩) 12).1 7 = 0 := by rfl
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    ring
  · have h0 : (hornerRec (eEnd ⟨2, by omega⟩) 12).1 0 = 0 := by rfl
    have h1 : (hornerRec (eEnd ⟨2, by omega⟩) 12).1 1 = 0 := by rfl
    have h2 : (hornerRec (eEnd ⟨2, by omega⟩) 12).1 2 = 0 := by rfl
    have h3 : (hornerRec (eEnd ⟨2, by omega⟩) 12).1 3 = 0 := by rfl
    have h4 : (hornerRec (eEnd ⟨2, by omega⟩) 12).1 4 = 0 := by rfl
    have h5 : (hornerRec (eEnd ⟨2, by omega⟩) 12).1 5 = 0 := by rfl
    have h6 : (hornerRec (eEnd ⟨2, by omega⟩) 12).1 6 = 0 := by rfl
    have h7 : (hornerRec (eEnd ⟨2, by omega⟩) 12).1 7 = 0 := by rfl
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    ring
  · have h0 : (hornerRec (eEnd ⟨3, by omega⟩) 12).1 0 = 0 := by rfl
    have h1 : (hornerRec (eEnd ⟨3, by omega⟩) 12).1 1 = 0 := by rfl
    have h2 : (hornerRec (eEnd ⟨3, by omega⟩) 12).1 2 = 0 := by rfl
    have h3 : (hornerRec (eEnd ⟨3, by omega⟩) 12).1 3 = 0 := by rfl
    have h4 : (hornerRec (eEnd ⟨3, by omega⟩) 12).1 4 = 0 := by rfl
    have h5 : (hornerRec (eEnd ⟨3, by omega⟩) 12).1 5 = 0 := by rfl
    have h6 : (hornerRec (eEnd ⟨3, by omega⟩) 12).1 6 = 0 := by rfl
    have h7 : (hornerRec (eEnd ⟨3, by omega⟩) 12).1 7 = 0 := by rfl
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma sector_ann (w : Fin 4) (k : ℕ) :
    ∑ t ∈ range 12, qAt t * sAt (eEnd w) (zSt w) (ySt w) (k + t) = 0 := by
  have hspec := horner_spec (eEnd w) (zSt w) (ySt w) (z_step w) (y_step w) 12 (by omega) k
  have hpair : pair (hornerRec (eEnd w) 12).1 (hornerRec (eEnd w) 12).2 (zSt w k) (ySt w k) = 0 :=
    horner_pair_zero w k
  rw [hpair] at hspec
  have href :
      ∑ j ∈ range 12, qAt (11 - j) * sAt (eEnd w) (zSt w) (ySt w) (k + (12 - 1 - j)) =
        ∑ t ∈ range 12, qAt t * sAt (eEnd w) (zSt w) (ySt w) (k + t) := by
    refine Finset.sum_bij' (fun a _ => 11 - a) (fun a _ => 11 - a) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [mem_range] at ha ⊢
      omega
    · intro a ha
      rw [mem_range] at ha ⊢
      omega
    · intro a ha
      rw [mem_range] at ha
      omega
    · intro a ha
      rw [mem_range] at ha
      omega
    · intro a ha
      rfl
  exact (hspec.trans href).symm

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma sectors_fast (k : ℕ) :
    sAt (eEnd 0) (zSt 0) (ySt 0) k + sAt (eEnd 1) (zSt 1) (ySt 1) k +
        sAt (eEnd 2) (zSt 2) (ySt 2) k + sAt (eEnd 3) (zSt 3) (ySt 3) k =
      fastA (k + 7) := by
  simp only [s_dot, fastA_large (k + 7) (by omega), fastC]
  have hk : (k + 7) - 7 = k := by omega
  rw [hk]
  push_cast
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma fast_ann (k : ℕ) :
    ∑ t ∈ range 12, qAt t * fastA (k + 7 + t) = 0 := by
  have h0 := sector_ann 0 k
  have h1 := sector_ann 1 k
  have h2 := sector_ann 2 k
  have h3 := sector_ann 3 k
  have hsum :
      ∑ t ∈ range 12,
          qAt t * (sAt (eEnd 0) (zSt 0) (ySt 0) (k + t) +
            sAt (eEnd 1) (zSt 1) (ySt 1) (k + t) +
            sAt (eEnd 2) (zSt 2) (ySt 2) (k + t) +
            sAt (eEnd 3) (zSt 3) (ySt 3) (k + t)) = 0 := by
    simp only [mul_add, sum_add_distrib, h0, h1, h2, h3, add_zero]
  rw [← hsum]
  refine Finset.sum_congr rfl ?_
  intro t ht
  rw [sectors_fast (k + t)]
  have : k + t + 7 = k + 7 + t := by omega
  rw [this]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma fast_rec (n : ℕ) (hn : 18 ≤ n) :
    ∑ j ∈ range 12, dAt j * fastA (n - j) = 0 := by
  have hann := fast_ann (n - 18)
  have hre :
      ∑ t ∈ range 12, qAt t * fastA ((n - 18) + 7 + t) =
        ∑ j ∈ range 12, dAt j * fastA (n - j) := by
    refine Finset.sum_bij' (fun t _ => 11 - t) (fun j _ => 11 - j) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_range] at ht ⊢
      omega
    · intro j hj
      rw [mem_range] at hj ⊢
      omega
    · intro t ht
      rw [mem_range] at ht
      omega
    · intro j hj
      rw [mem_range] at hj
      omega
    · intro t ht
      rw [mem_range] at ht
      have ht' : t ≤ 11 := by omega
      rw [qAt, if_pos ht']
      have hidx : (n - 18) + 7 + t = n - (11 - t) := by omega
      rw [hidx]
  exact hre.symm.trans hann

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def cauchy (n : ℕ) : ℤ :=
  ∑ k ∈ range (n + 1), (fastA k - pAt k) * dAt (n - k)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma cauchy_eq_rec (n : ℕ) (hn : 18 ≤ n) : cauchy n = 0 := by
  have hsplit := sum_range_add_sum_Ico
    (fun k => (fastA k - pAt k) * dAt (n - k)) (show n - 11 ≤ n + 1 by omega)
  have hlow : ∑ k ∈ range (n - 11), (fastA k - pAt k) * dAt (n - k) = 0 := by
    refine sum_eq_zero ?_
    intro k hk
    have hk' : k < n - 11 := by simpa [mem_range] using hk
    rw [dAt_high (by omega : 11 < n - k), mul_zero]
  have hhigh :
      ∑ k ∈ Ico (n - 11) (n + 1), (fastA k - pAt k) * dAt (n - k) =
        ∑ j ∈ range 12, dAt j * fastA (n - j) := by
    refine sum_bij' (fun k _ => n - k) (fun j _ => n - j) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_Ico] at hk
      rw [mem_range]
      omega
    · intro j hj
      rw [mem_range] at hj
      rw [mem_Ico]
      omega
    · intro k hk
      rw [mem_Ico] at hk
      omega
    · intro j hj
      rw [mem_range] at hj
      omega
    · intro k hk
      rw [mem_Ico] at hk
      have hp : pAt k = 0 := pAt_high (by omega)
      rw [hp, sub_zero]
      have hk' : n - (n - k) = k := by omega
      rw [hk']
      ring
  calc
    cauchy n = ∑ k ∈ range (n + 1), (fastA k - pAt k) * dAt (n - k) := rfl
    _ = (∑ k ∈ range (n - 11), (fastA k - pAt k) * dAt (n - k)) +
          ∑ k ∈ Ico (n - 11) (n + 1), (fastA k - pAt k) * dAt (n - k) := hsplit.symm
    _ = 0 + ∑ j ∈ range 12, dAt j * fastA (n - j) := by rw [hlow, hhigh]
    _ = 0 := by rw [zero_add, fast_rec n hn]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma cauchy_rhs (n : ℕ) : cauchy n = rhsAt n := by
  by_cases hn : n ≤ 17
  · interval_cases n <;> decide
  · rw [cauchy_eq_rec n (by omega)]
    exact (rhsAt_high (by omega)).symm

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
theorem fast_identity :
    (mk fastA - pSeries) * ((1 - X) ^ 2 * (1 - X - X ^ 2 - X ^ 3) ^ 3) =
      X ^ 3 * rhsInner := by
  ext n
  have hL (i : ℕ) : coeff i (mk fastA - pSeries) = fastA i - pAt i := by
    rw [map_sub, coeff_mk, coeff_pSeries]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk fastA - pSeries) * coeff j (((1 - X) ^ 2 *
      (1 - X - X ^ 2 - X ^ 3) ^ 3 : ℤ⟦X⟧)))]
  simp only [hL, coeff_den]
  rw [show (∑ x ∈ range n.succ, (fastA x - pAt x) * dAt (n - x)) = cauchy n from rfl]
  rw [cauchy_rhs, coeff_rhs]

end OMA.A005777Fast



open Finset

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def colR (i d : ℕ) : ℕ := i + 1 + d

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def hitsB (k : ℕ) (d : Fin k → Fin 4) (c : ℕ) : Bool :=
  (List.finRange k).any fun i => colR i.1 (d i).1 == c

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def okB (k : ℕ) (d : Fin k → Fin 4) : Bool :=
  ((List.finRange k).product (List.finRange k)).all fun p =>
    p.1 == p.2 || colR p.1.1 (d p.1).1 != colR p.2.1 (d p.2).1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def wrapOf (k : ℕ) (d : Fin k → Fin 4) : ℕ :=
  (if hitsB k d 1 then 1 else 0) + (if hitsB k d 2 then 2 else 0)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def maskOf (k : ℕ) (d : Fin k → Fin 4) : ℕ :=
  (if hitsB k d (k + 1) then 1 else 0) + (if hitsB k d (k + 2) then 2 else 0) +
    (if hitsB k d (k + 3) then 4 else 0)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def legalB (s b : ℕ) : Bool :=
  match b with
  | 0 => s % 2 == 0
  | 1 => (s / 2) % 2 == 0
  | 2 => s / 4 == 0
  | _ => true

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def nxt (s b : ℕ) : ℕ :=
  let b1 := (s / 2) % 2
  let b2 := s / 4
  match b with
  | 0 => b1 + 2 * b2
  | 1 => 1 + 2 * b2
  | 2 => b1 + 2
  | _ => b1 + 2 * b2 + 4

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def Pref (k w s : ℕ) : Finset (Fin k → Fin 4) :=
  univ.filter fun d => (okB k d && wrapOf k d == w && maskOf k d == s) = true

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def preCond (k w s : ℕ) (d : Fin k → Fin 4) (b : Fin 4) : Bool :=
  okB k d && wrapOf k d == w && legalB (maskOf k d) b.1 && nxt (maskOf k d) b.1 == s

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def Pre (k w s : ℕ) : Finset ((Fin k → Fin 4) × Fin 4) :=
  univ.filter fun p => preCond k w s p.1 p.2 = true

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def mulV (v : Fin 8 → ℤ) : Fin 8 → ℤ := fun i =>
  match i.1 with
  | 0 => v 0
  | 1 => v 0 + v 1 + v 2
  | 2 => v 0 + v 1 + v 4
  | 3 => v 2 + v 3 + v 4 + v 5 + v 6
  | 4 => v 0 + v 1
  | 5 => v 2 + v 3
  | 6 => v 4 + v 5
  | 7 => v 6 + v 7
  | _ => 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma sum_pred (f : Fin 8 → ℤ) (s : Fin 8) :
    (∑ t : Fin 8, ∑ b : Fin 4,
        if legalB t.1 b.1 = true ∧ nxt t.1 b.1 = s.1 then f t else 0) =
      mulV f s := by
  simp only [Fin.sum_univ_eight, Fin.sum_univ_four, legalB, nxt, mulV]
  fin_cases s <;> simp <;> ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def vInit : Fin 4 → Fin 8 → ℤ
  | ⟨0, _⟩ => fun i =>
      match i.1 with
      | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 4 | 4 => 0 | 5 => 2 | 6 => 1 | 7 => 1 | _ => 0
  | ⟨1, _⟩ => fun i =>
      match i.1 with
      | 0 => 0 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 0 | _ => 0
  | ⟨2, _⟩ => fun i =>
      match i.1 with
      | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 3 | 4 => 2 | 5 => 2 | 6 => 1 | 7 => 0 | _ => 0
  | ⟨3, _⟩ => fun i =>
      match i.1 with
      | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 0 | 6 => 0 | 7 => 0 | _ => 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def zSt (w : Fin 4) : ℕ → Fin 8 → ℤ
  | 0 => vInit w
  | k + 1 => mulV (zSt w k)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma z_step (w : Fin 4) (k : ℕ) : zSt w (k + 1) = mulV (zSt w k) := rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma okB_iff {k : ℕ} (d : Fin k → Fin 4) :
    okB k d = true ↔ ∀ i j : Fin k, i ≠ j → colR i.1 (d i).1 ≠ colR j.1 (d j).1 := by
  unfold okB
  rw [List.all_eq_true]
  constructor
  · intro h i j hne
    have hb := h (i, j) (List.mem_product.mpr ⟨List.mem_finRange i, List.mem_finRange j⟩)
    rw [Bool.or_eq_true_eq_eq_true_or_eq_true] at hb
    rcases hb with heq | hneq
    · exact absurd (beq_iff_eq.mp heq) hne
    · simpa [bne, Bool.not_eq_true_eq_eq_false, beq_iff_eq] using hneq
  · intro h x hx
    rcases List.mem_product.mp hx with ⟨-, -⟩
    by_cases heq : x.1 = x.2
    · apply (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mpr
      exact Or.inl (beq_iff_eq.mpr heq)
    · apply (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mpr
      exact Or.inr (by simpa [bne, Bool.not_eq_true_eq_eq_false, beq_iff_eq] using h x.1 x.2 heq)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma hits_iff {k : ℕ} (d : Fin k → Fin 4) (c : ℕ) :
    hitsB k d c = true ↔ ∃ i : Fin k, colR i.1 (d i).1 = c := by
  simp only [hitsB, List.any_eq_true, List.mem_finRange, beq_iff_eq, true_and]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma not_hits {k : ℕ} (d : Fin k → Fin 4) (c : ℕ) :
    hitsB k d c = false ↔ ∀ i : Fin k, colR i.1 (d i).1 ≠ c := by
  constructor
  · intro h i heq
    have ht := (hits_iff d c).mpr ⟨i, heq⟩
    rw [h] at ht
    cases ht
  · intro h
    cases hb : hitsB k d c
    · rfl
    · rcases (hits_iff d c).mp hb with ⟨i, hi⟩
      exact (h i hi).elim

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma colR_lt {k : ℕ} (d : Fin k → Fin 4) (i : Fin k) : colR i.1 (d i).1 < k + 4 := by
  have hd : (d i).1 ≤ 3 := by have h := (d i).isLt; omega
  have hi : i.1 ≤ k - 1 := by have h := i.isLt; omega
  simp only [colR]
  omega

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma hits_false_ge {k : ℕ} (d : Fin k → Fin 4) (c : ℕ) (hc : k + 4 ≤ c) :
    hitsB k d c = false := by
  rw [not_hits]
  intro i
  have := colR_lt d i
  omega

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def sn {k : ℕ} (d : Fin k → Fin 4) (b : Fin 4) : Fin (k + 1) → Fin 4 :=
  fun i => if h : i.1 < k then d ⟨i.1, h⟩ else b

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def un {k : ℕ} (f : Fin (k + 1) → Fin 4) : Fin k → Fin 4 :=
  fun i => f i.castSucc

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma sn_cast {k : ℕ} (d : Fin k → Fin 4) (b : Fin 4) (i : Fin k) :
    sn d b i.castSucc = d i := by
  have hlt : (i.castSucc : ℕ) < k := by
    rw [Fin.val_castSucc]
    exact i.isLt
  unfold sn
  rw [dif_pos hlt]
  apply congrArg d
  apply Fin.ext
  rw [Fin.val_castSucc]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma sn_last {k : ℕ} (d : Fin k → Fin 4) (b : Fin 4) :
    sn d b (Fin.last k) = b := by
  have hge : ¬ (Fin.last k).1 < k := by simp [Fin.val_last]
  simp only [sn, dif_neg hge]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma un_sn {k : ℕ} (d : Fin k → Fin 4) (b : Fin 4) : un (sn d b) = d := by
  funext i
  simp [un, sn_cast]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma sn_un {k : ℕ} (f : Fin (k + 1) → Fin 4) :
    sn (un f) (f (Fin.last k)) = f := by
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simp [sn_cast, un]
  · simp [sn_last]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma col_sn_cast {k : ℕ} (d : Fin k → Fin 4) (b : Fin 4) (i : Fin k) :
    colR (i.castSucc).1 (sn d b i.castSucc).1 = colR i.1 (d i).1 := by
  simp [sn_cast, Fin.coe_castSucc, colR]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma col_sn_last {k : ℕ} (d : Fin k → Fin 4) (b : Fin 4) :
    colR (Fin.last k).1 (sn d b (Fin.last k)).1 = k + 1 + b.1 := by
  simp [sn_last, Fin.val_last, colR]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma bool_eq_of_iff {a b : Bool} {P : Prop} (ha : a = true ↔ P) (hb : b = true ↔ P) : a = b := by
  cases a <;> cases b <;> simp_all

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma hits_snoc {k : ℕ} (d : Fin k → Fin 4) (b : Fin 4) (c : ℕ) :
    hitsB (k + 1) (sn d b) c = (hitsB k d c || (colR k b.1 == c)) := by
  have hL : hitsB (k + 1) (sn d b) c = true ↔
      (∃ i : Fin k, colR i.1 (d i).1 = c) ∨ colR k b.1 = c := by
    rw [hits_iff]
    constructor
    · rintro ⟨i, hi⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · refine Or.inl ⟨j, ?_⟩
        rw [← col_sn_cast (d := d) (b := b) (i := j)]
        exact hi
      · refine Or.inr ?_
        simp only [colR]
        rw [← col_sn_last (d := d) (b := b)]
        exact hi
    · rintro (⟨j, hj⟩ | hr)
      · refine ⟨j.castSucc, ?_⟩
        rw [col_sn_cast (d := d) (b := b) (i := j)]
        exact hj
      · refine ⟨Fin.last k, ?_⟩
        rw [col_sn_last (d := d) (b := b)]
        exact hr
  have hR : (hitsB k d c || (colR k b.1 == c)) = true ↔
      (∃ i : Fin k, colR i.1 (d i).1 = c) ∨ colR k b.1 = c := by
    simp [Bool.or_eq_true_eq_eq_true_or_eq_true, beq_iff_eq, hits_iff]
  exact bool_eq_of_iff hL hR

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma ok_snoc {k : ℕ} (d : Fin k → Fin 4) (b : Fin 4) :
    okB (k + 1) (sn d b) = true ↔
      okB k d = true ∧ hitsB k d (k + 1 + b.1) = false := by
  rw [okB_iff, okB_iff, not_hits]
  constructor
  · intro h
    constructor
    · intro i j hij
      have hne : (i.castSucc : Fin (k + 1)) ≠ j.castSucc :=
        fun he => hij (Fin.ext (by
          have hv := congrArg (fun x : Fin (k + 1) => (x : ℕ)) he
          rw [Fin.val_castSucc, Fin.val_castSucc] at hv
          exact hv))
      have hcol := h i.castSucc j.castSucc hne
      simpa only [col_sn_cast] using hcol
    · intro i heq
      have hne : (i.castSucc : Fin (k + 1)) ≠ Fin.last k := by
        intro he
        have hv := congrArg (fun i : Fin (k + 1) => (i : ℕ)) he
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        omega
      have hcol := h i.castSucc (Fin.last k) hne
      simp only [col_sn_cast, col_sn_last] at hcol
      exact hcol heq
  · rintro ⟨hok, hhit⟩ i j hij heq
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · have hcol : colR i'.1 (d i').1 = colR j'.1 (d j').1 := by
          simpa only [col_sn_cast] using heq
        exact hok i' j' (fun he => hij (congrArg Fin.castSucc he)) hcol
      · have hcol : colR i'.1 (d i').1 = k + 1 + b.1 := by
          simpa only [col_sn_cast, col_sn_last] using heq
        exact hhit i' hcol
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · have hcol : colR j'.1 (d j').1 = k + 1 + b.1 := by
          simpa only [col_sn_cast, col_sn_last] using heq.symm
        exact hhit j' hcol
      · exact hij rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma bits_cases {k : ℕ} (d : Fin k → Fin 4) {p : ℕ → Prop}
    (h : ∀ b1 b2 b3 : Bool,
      hitsB k d (k + 1) = b1 → hitsB k d (k + 2) = b2 → hitsB k d (k + 3) = b3 →
        p ((if b1 then 1 else 0) + (if b2 then 2 else 0) + (if b3 then 4 else 0))) :
    p (maskOf k d) := by
  have h1 : hitsB k d (k + 1) = true ∨ hitsB k d (k + 1) = false := by
    cases hitsB k d (k + 1) <;> simp
  have h2 : hitsB k d (k + 2) = true ∨ hitsB k d (k + 2) = false := by
    cases hitsB k d (k + 2) <;> simp
  have h3 : hitsB k d (k + 3) = true ∨ hitsB k d (k + 3) = false := by
    cases hitsB k d (k + 3) <;> simp
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    simpa [maskOf, h1, h2, h3] using h _ _ _ h1 h2 h3

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mask_lt {k : ℕ} (d : Fin k → Fin 4) : maskOf k d < 8 :=
  bits_cases d (p := fun m => m < 8) (by
    intro b1 b2 b3 _ _ _
    cases b1 <;> cases b2 <;> cases b3 <;> decide)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma legal_iff {k : ℕ} (d : Fin k → Fin 4) (b : Fin 4) :
    hitsB k d (k + 1 + b.1) = false ↔ legalB (maskOf k d) b.1 = true := by
  have H := bits_cases d (p := fun m => ∀ b : Fin 4,
      hitsB k d (k + 1 + b.1) = false ↔ legalB m b.1 = true) (by
    intro b1 b2 b3 hb1 hb2 hb3 b
    fin_cases b
    · cases b1 <;> cases b2 <;> cases b3 <;>
        simp only [legalB, Nat.add_zero, hb1] <;> decide
    · have hk : k + 1 + 1 = k + 2 := by omega
      cases b1 <;> cases b2 <;> cases b3 <;>
        simp only [legalB, hk, hb2] <;> decide
    · have hk : k + 1 + 2 = k + 3 := by omega
      cases b1 <;> cases b2 <;> cases b3 <;>
        simp only [legalB, hk, hb3] <;> decide
    · have hk : k + 1 + 3 = k + 4 := by omega
      have hh : hitsB k d (k + 4) = false := hits_false_ge d (k + 4) le_rfl
      cases b1 <;> cases b2 <;> cases b3 <;>
        simp only [legalB, hk, hh] <;> decide)
  exact H b

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma wrap_snoc {k : ℕ} (hk : 3 ≤ k) (d : Fin k → Fin 4) (b : Fin 4) :
    wrapOf (k + 1) (sn d b) = wrapOf k d := by
  have h1 : (colR k b.1 == 1) = false := by
    apply beq_false_of_ne
    simp only [colR]
    omega
  have h2 : (colR k b.1 == 2) = false := by
    apply beq_false_of_ne
    simp only [colR]
    omega
  simp only [wrapOf, hits_snoc, h1, h2, Bool.or_false]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma hit_shift {k : ℕ} (d : Fin k → Fin 4) (b : Fin 4) (t : ℕ) :
    hitsB (k + 1) (sn d b) (k + t) =
      (hitsB k d (k + t) || ((1 + b.1) == t)) := by
  rw [hits_snoc]
  have heq : colR k b.1 = k + (1 + b.1) := by simp only [colR]; omega
  have hbeq : (colR k b.1 == k + t) = ((1 + b.1) == t) := by
    rw [heq]
    by_cases h : 1 + b.1 = t
    · subst h
      have hbool : ∀ n : ℕ, (n == n) = true := fun n => beq_iff_eq.mpr rfl
      rw [hbool, hbool]
    · have hne : k + (1 + b.1) ≠ k + t := by omega
      rw [beq_false_of_ne h, beq_false_of_ne hne]
  rw [hbeq]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mask_snoc {k : ℕ} (d : Fin k → Fin 4) (b : Fin 4) :
    maskOf (k + 1) (sn d b) = nxt (maskOf k d) b.1 :=
  bits_cases d (p := fun m => ∀ b : Fin 4, maskOf (k + 1) (sn d b) = nxt m b.1) (by
    intro b1 b2 b3 hb1 hb2 hb3 b
    have e1 : (k + 1) + 1 = k + 2 := by omega
    have e2 : (k + 1) + 2 = k + 3 := by omega
    have e3 : (k + 1) + 3 = k + 4 := by omega
    have h1 := hit_shift d b 2
    have h2 := hit_shift d b 3
    have h3 := hit_shift d b 4
    have hno : hitsB k d (k + 4) = false := hits_false_ge d (k + 4) le_rfl
    fin_cases b <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp only [maskOf, nxt, e1, e2, e3, h1, h2, h3, hb1, hb2, hb3, hno] <;>
      decide) b

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma and3_iff {a b c : Bool} {A B C : Prop}
    (ha : a = true ↔ A) (hb : b = true ↔ B) (hc : c = true ↔ C) :
    (a && b && c) = true ↔ A ∧ B ∧ C := by
  simp only [Bool.and_eq_true, ha, hb, hc]
  constructor
  · rintro ⟨⟨hA, hB⟩, hC⟩
    exact ⟨hA, hB, hC⟩
  · rintro ⟨hA, hB, hC⟩
    exact ⟨⟨hA, hB⟩, hC⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma and4_iff {a b c d : Bool} {A B C D : Prop}
    (ha : a = true ↔ A) (hb : b = true ↔ B) (hc : c = true ↔ C) (hd : d = true ↔ D) :
    (a && b && c && d) = true ↔ A ∧ B ∧ C ∧ D := by
  simp only [Bool.and_eq_true, ha, hb, hc, hd]
  constructor
  · rintro ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩
    exact ⟨hA, hB, hC, hD⟩
  · rintro ⟨hA, hB, hC, hD⟩
    exact ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mem_pref {k w s : ℕ} {d : Fin k → Fin 4} :
    d ∈ Pref k w s ↔ okB k d = true ∧ wrapOf k d = w ∧ maskOf k d = s := by
  simp only [Pref, mem_filter, mem_univ, true_and]
  exact and3_iff Iff.rfl (beq_iff_eq (a := wrapOf k d) (b := w))
    (beq_iff_eq (a := maskOf k d) (b := s))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mem_pre {k w s : ℕ} {d : Fin k → Fin 4} {b : Fin 4} :
    (d, b) ∈ Pre k w s ↔
      okB k d = true ∧ wrapOf k d = w ∧ legalB (maskOf k d) b.1 = true ∧
        nxt (maskOf k d) b.1 = s := by
  unfold Pre preCond
  rw [mem_filter]
  simp only [mem_univ, true_and]
  exact and4_iff Iff.rfl (beq_iff_eq (a := wrapOf k d) (b := w)) Iff.rfl
    (beq_iff_eq (a := nxt (maskOf k d) b.1) (b := s))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma snoc_mem {k w s : ℕ} (hk : 3 ≤ k) {d : Fin k → Fin 4} {b : Fin 4} :
    sn d b ∈ Pref (k + 1) w s ↔
      okB k d = true ∧ wrapOf k d = w ∧ legalB (maskOf k d) b.1 = true ∧
        nxt (maskOf k d) b.1 = s := by
  rw [mem_pref]
  constructor
  · intro h
    rcases h with ⟨hok, hw, hm⟩
    rw [ok_snoc] at hok
    rcases hok with ⟨hok, hhit⟩
    rw [wrap_snoc hk] at hw
    rw [mask_snoc] at hm
    rw [legal_iff] at hhit
    exact ⟨hok, hw, hhit, hm⟩
  · rintro ⟨hok, hw, hleg, hm⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [ok_snoc]
      exact ⟨hok, (legal_iff d b).mpr hleg⟩
    · rw [wrap_snoc hk]
      exact hw
    · rw [mask_snoc]
      exact hm

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma pref_pre {k w s : ℕ} (hk : 3 ≤ k) :
    (Pref (k + 1) w s).card = (Pre k w s).card := by
  refine card_bij' (fun f _hf => (un f, f (Fin.last k))) (fun p _hp => sn p.1 p.2) ?_ ?_ ?_ ?_
  · intro f hf
    have hs : sn (un f) (f (Fin.last k)) = f := sn_un f
    have hf' : sn (un f) (f (Fin.last k)) ∈ Pref (k + 1) w s := by simpa [hs] using hf
    rw [mem_pre]
    exact (snoc_mem hk).mp hf'
  · intro p hp
    exact (snoc_mem hk).mpr (mem_pre.mp hp)
  · intro f _hf
    exact sn_un f
  · intro p _hp
    exact Prod.ext (un_sn p.1 p.2) (sn_last p.1 p.2)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma pair_inj {k : ℕ} (b : Fin 4) :
    Function.Injective (fun d : Fin k → Fin 4 => (d, b)) := by
  intro d1 d2 h
  exact congrArg Prod.fst h

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma pre_sum {k w s : ℕ} :
    (Pre k w s).card =
      ∑ t : Fin 8, ∑ b : Fin 4,
        if legalB t.1 b.1 = true ∧ nxt t.1 b.1 = s then (Pref k w t.1).card else 0 := by
  let piece : Fin 8 × Fin 4 → Finset ((Fin k → Fin 4) × Fin 4) := fun tb =>
    if legalB tb.1.1 tb.2.1 = true ∧ nxt tb.1.1 tb.2.1 = s then
      (Pref k w tb.1.1).image fun d => (d, tb.2)
    else
      ∅
  have hU : Pre k w s = (univ : Finset (Fin 8 × Fin 4)).biUnion piece := by
    ext p
    rcases p with ⟨d, b⟩
    constructor
    · intro hp
      have hm := mem_pre.mp hp
      have hcond : legalB (maskOf k d) b.1 = true ∧ nxt (maskOf k d) b.1 = s :=
        ⟨hm.2.2.1, hm.2.2.2⟩
      refine mem_biUnion.mpr ⟨(⟨maskOf k d, mask_lt d⟩, b), mem_univ _, ?_⟩
      have him : piece (⟨maskOf k d, mask_lt d⟩, b) =
          (Pref k w (maskOf k d)).image fun d' => (d', b) := by
        simp only [piece]
        rw [if_pos hcond]
      rw [him]
      exact mem_image.mpr ⟨d, mem_pref.mpr ⟨hm.1, hm.2.1, rfl⟩, rfl⟩
    · intro hp
      rcases mem_biUnion.mp hp with ⟨tb, -, hpiece⟩
      by_cases hcond : legalB tb.1.1 tb.2.1 = true ∧ nxt tb.1.1 tb.2.1 = s
      · simp only [piece] at hpiece
        rw [if_pos hcond] at hpiece
        rcases mem_image.mp hpiece with ⟨d', hd', hp'⟩
        have hd'' := mem_pref.mp hd'
        have hb : b = tb.2 := (congrArg Prod.snd hp').symm
        have hd0 : d = d' := (congrArg Prod.fst hp').symm
        subst hb
        subst hd0
        have hm : maskOf k d = tb.1.1 := hd''.2.2
        rw [← hm] at hcond
        exact mem_pre.mpr ⟨hd''.1, hd''.2.1, hcond.1, hcond.2⟩
      · simp only [piece] at hpiece
        rw [if_neg hcond] at hpiece
        exact (notMem_empty _ hpiece).elim
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin 8 × Fin 4))) piece := by
    intro tb1 _ tb2 _ hne
    rw [Function.onFun, disjoint_left]
    intro x hx hy
    by_cases h1 : legalB tb1.1.1 tb1.2.1 = true ∧ nxt tb1.1.1 tb1.2.1 = s
    · by_cases h2 : legalB tb2.1.1 tb2.2.1 = true ∧ nxt tb2.1.1 tb2.2.1 = s
      · simp only [piece] at hx hy
        rw [if_pos h1] at hx
        rw [if_pos h2] at hy
        rcases mem_image.mp hx with ⟨d1, hd1, rfl⟩
        rcases mem_image.mp hy with ⟨d2, hd2, heq⟩
        have hb : tb1.2 = tb2.2 := (congrArg Prod.snd heq).symm
        have hd : d2 = d1 := congrArg Prod.fst heq
        have hm1 := (mem_pref.mp hd1).2.2
        have hm2 := (mem_pref.mp hd2).2.2
        have ht : tb1.1 = tb2.1 := by
          apply Fin.ext
          calc
            tb1.1.1 = maskOf k d1 := hm1.symm
            _ = maskOf k d2 := by rw [hd]
            _ = tb2.1.1 := hm2
        exact hne (Prod.ext ht hb)
      · simp only [piece] at hy
        rw [if_neg h2] at hy
        exact notMem_empty _ hy
    · simp only [piece] at hx
      rw [if_neg h1] at hx
      exact notMem_empty _ hx
  rw [hU, card_biUnion hdisj]
  have hpiece : ∀ tb : Fin 8 × Fin 4, (piece tb).card =
      if legalB tb.1.1 tb.2.1 = true ∧ nxt tb.1.1 tb.2.1 = s then (Pref k w tb.1.1).card else 0 := by
    intro tb
    by_cases hcond : legalB tb.1.1 tb.2.1 = true ∧ nxt tb.1.1 tb.2.1 = s
    · have heq : piece tb = (Pref k w tb.1.1).image fun d => (d, tb.2) := by
        simp only [piece]
        rw [if_pos hcond]
      rw [heq, card_image_of_injective _ (pair_inj tb.2), if_pos hcond]
    · have heq : piece tb = ∅ := by
        simp only [piece]
        rw [if_neg hcond]
      rw [heq, card_empty, if_neg hcond]
  simp_rw [hpiece]
  rw [← univ_product_univ, sum_product]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma pref_step {k w s : ℕ} (hk : 3 ≤ k) :
    ((Pref (k + 1) w s).card : ℤ) =
      ∑ t : Fin 8, ∑ b : Fin 4,
        if legalB t.1 b.1 = true ∧ nxt t.1 b.1 = s then ((Pref k w t.1).card : ℤ) else 0 := by
  rw [pref_pre hk, pre_sum]
  simp [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma pref3 (w : Fin 4) (s : Fin 8) :
    ((Pref 3 w.1 s.1).card : ℤ) = vInit w s := by
  fin_cases w <;> fin_cases s <;> decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma pref_z (m : ℕ) (w : Fin 4) (s : Fin 8) :
    ((Pref (m + 3) w.1 s.1).card : ℤ) = zSt w m s := by
  induction m generalizing s with
  | zero =>
    change ((Pref 3 w.1 s.1).card : ℤ) = vInit w s
    exact pref3 w s
  | succ m ih =>
    rw [z_step, ← sum_pred]
    rw [pref_step (k := m + 3) (w := w.1) (s := s.1) (by omega)]
    refine Finset.sum_congr rfl ?_
    intro t _ht
    refine Finset.sum_congr rfl ?_
    intro b _hb
    by_cases hcond : legalB t.1 b.1 = true ∧ nxt t.1 b.1 = s.1
    · rw [if_pos hcond, if_pos hcond, ih t]
    · rw [if_neg hcond, if_neg hcond]




namespace A5B

open Finset OMA.S_oeis_a005777

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma add_n_mod (m n : ℕ) : (m + n) % n = m % n := by
  simpa [one_mul] using Nat.add_mul_mod_self_left m 1 n

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma shift_ok (n i j k : ℕ) (hn : 0 < n) (hi : i < n) (hj : j < n) (hk : k < n) :
    ((j + k) % n + n - (i + k) % n) % n = (j + n - i) % n := by
  have hjl : j + k < n + n := by omega
  have hil : i + k < n + n := by omega
  by_cases hjn : j + k < n
  · by_cases hin : i + k < n
    · have heq : j + k + n - (i + k) = j + n - i := by omega
      rw [Nat.mod_eq_of_lt hjn, Nat.mod_eq_of_lt hin, heq]
    · have hmodi : (i + k) % n = i + k - n := by
        rw [Nat.mod_eq_sub_mod (by omega : n ≤ i + k)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [Nat.mod_eq_of_lt hjn, hmodi]
      have heq : j + k + n - (i + k - n) = j + n - i + n := by omega
      rw [heq, add_n_mod]
  · by_cases hin : i + k < n
    · have hmodj : (j + k) % n = j + k - n := by
        rw [Nat.mod_eq_sub_mod (by omega : n ≤ j + k)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [Nat.mod_eq_of_lt hin, hmodj]
      have hc : j + k - n + n = j + k := Nat.sub_add_cancel (by omega)
      have heq : j + k - n + n - (i + k) = j - i := by
        rw [hc]
        exact Nat.add_sub_add_right j k i
      have hi_le : i ≤ j := by omega
      have hlt : j - i < n := by omega
      have hsum : j + n - i = j - i + n := by
        rw [Nat.add_comm j n, Nat.add_sub_assoc hi_le, Nat.add_comm]
      rw [heq, hsum, add_n_mod, Nat.mod_eq_of_lt hlt]
    · have hmodi : (i + k) % n = i + k - n := by
        rw [Nat.mod_eq_sub_mod (by omega : n ≤ i + k)]
        exact Nat.mod_eq_of_lt (by omega)
      have hmodj : (j + k) % n = j + k - n := by
        rw [Nat.mod_eq_sub_mod (by omega : n ≤ j + k)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmodi, hmodj]
      have heq : j + k - n + n - (i + k - n) = j + n - i := by omega
      rw [heq]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def offNat {n : ℕ} (r c : Fin n) : ℕ := (c.1 + n - r.1) % n

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mem_board {n : ℕ} (p : Fin n × Fin n) : p ∈ board n ↔ offNat p.1 p.2 < 4 := by
  simp [board, offNat, mem_filter]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma val_add {n : ℕ} (a b : Fin n) : (a + b).1 = (a.1 + b.1) % n := rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma off_shift {n : ℕ} (hn : 0 < n) (k : Fin n) (p : Fin n × Fin n) :
    offNat (p.1 + k) (p.2 + k) = offNat p.1 p.2 := by
  simp only [offNat, val_add]
  exact shift_ok n p.1.1 p.2.1 k.1 hn p.1.isLt p.2.isLt k.isLt

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def shift {n : ℕ} (k : Fin n) (p : Fin n × Fin n) : Fin n × Fin n := (p.1 + k, p.2 + k)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma fin_add_right_cancel {n : ℕ} {a b c : Fin n} (h : a + c = b + c) : a = b := by
  apply Fin.ext
  have hv : (a.1 + c.1) % n = (b.1 + c.1) % n := by simpa [Fin.val_add] using congrArg Fin.val h
  by_cases ha1 : a.1 + c.1 < n
  · by_cases hb1 : b.1 + c.1 < n
    · have hs : a.1 + c.1 = b.1 + c.1 := by
        rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hv
        exact hv
      omega
    · have hmodb : (b.1 + c.1) % n = b.1 + c.1 - n := by
        rw [Nat.mod_eq_sub_mod (by omega : n ≤ b.1 + c.1)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [Nat.mod_eq_of_lt ha1, hmodb] at hv
      omega
  · by_cases hb1 : b.1 + c.1 < n
    · have hmoda : (a.1 + c.1) % n = a.1 + c.1 - n := by
        rw [Nat.mod_eq_sub_mod (by omega : n ≤ a.1 + c.1)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmoda, Nat.mod_eq_of_lt hb1] at hv
      omega
    · have hmoda : (a.1 + c.1) % n = a.1 + c.1 - n := by
        rw [Nat.mod_eq_sub_mod (by omega : n ≤ a.1 + c.1)]
        exact Nat.mod_eq_of_lt (by omega)
      have hmodb : (b.1 + c.1) % n = b.1 + c.1 - n := by
        rw [Nat.mod_eq_sub_mod (by omega : n ≤ b.1 + c.1)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmoda, hmodb] at hv
      omega

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma shift_fst {n : ℕ} (k : Fin n) (p : Fin n × Fin n) : (shift k p).1 = p.1 + k := rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma shift_snd {n : ℕ} (k : Fin n) (p : Fin n × Fin n) : (shift k p).2 = p.2 + k := rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def shiftEmb {n : ℕ} (k : Fin n) : (Fin n × Fin n) ↪ (Fin n × Fin n) where
  toFun := shift k
  inj' := by
    intro p q h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    rw [shift_fst, shift_fst] at h1
    rw [shift_snd, shift_snd] at h2
    exact Prod.ext (fin_add_right_cancel (c := k) h1) (fin_add_right_cancel (c := k) h2)

@[simp] lemma shiftEmb_apply {n : ℕ} (k : Fin n) (p : Fin n × Fin n) :
    shiftEmb k p = shift k p := rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def rot {n : ℕ} (k : Fin n) (S : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  S.map (shiftEmb k)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma rot_card {n : ℕ} (k : Fin n) (S : Finset (Fin n × Fin n)) : (rot k S).card = S.card := by
  simp [rot, card_map]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma shift_zero {n : ℕ} [NeZero n] (p : Fin n × Fin n) : shift (0 : Fin n) p = p := by
  simp [shift]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma shift_add {n : ℕ} (k1 k2 : Fin n) (p : Fin n × Fin n) :
    shift k2 (shift k1 p) = shift (k1 + k2) p := by
  simp [shift, add_assoc]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma rot_zero {n : ℕ} [NeZero n] (S : Finset (Fin n × Fin n)) : rot (0 : Fin n) S = S := by
  ext p
  simp [rot, mem_map, shift_zero]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma rot_add {n : ℕ} (k1 k2 : Fin n) (S : Finset (Fin n × Fin n)) :
    rot k2 (rot k1 S) = rot (k1 + k2) S := by
  ext p
  simp only [rot, mem_map, shiftEmb_apply]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases hq with ⟨r, hr, rfl⟩
    exact ⟨r, hr, (shift_add k1 k2 r).symm⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨shift k1 r, ⟨r, hr, rfl⟩, shift_add k1 k2 r⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma fin_add_neg {n : ℕ} [NeZero n] (k : Fin n) : k + -k = 0 := by
  rw [← sub_eq_add_neg]
  exact sub_self k

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma fin_neg_add {n : ℕ} [NeZero n] (k : Fin n) : -k + k = 0 := by
  rw [add_comm, fin_add_neg]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma rot_neg {n : ℕ} [NeZero n] (k : Fin n) (S : Finset (Fin n × Fin n)) :
    rot (-k) (rot k S) = S := by
  rw [rot_add, fin_add_neg, rot_zero]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mem_rot_board {n : ℕ} (hn : 0 < n) (k : Fin n) (p : Fin n × Fin n) :
    p ∈ board n ↔ shift k p ∈ board n := by
  simp only [mem_board, shift]
  rw [off_shift hn k p]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma rot_subset_board {n : ℕ} (hn : 0 < n) (k : Fin n) (S : Finset (Fin n × Fin n)) :
    S ⊆ board n ↔ rot k S ⊆ board n := by
  constructor
  · intro h p hp
    rcases mem_map.1 hp with ⟨q, hq, rfl⟩
    exact (mem_rot_board hn k q).1 (h hq)
  · intro h p hp
    have hp' : shift k p ∈ rot k S := by
      simp only [rot, mem_map, shiftEmb_apply]
      exact ⟨p, hp, rfl⟩
    exact (mem_rot_board hn k p).2 (h hp')

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma rot_rook {n : ℕ} (k : Fin n) (S : Finset (Fin n × Fin n)) :
    IsRookPlacement S → IsRookPlacement (rot k S) := by
  intro h
  constructor
  · intro p hp q hq hpq
    rcases mem_map.1 hp with ⟨p0, hp0, rfl⟩
    rcases mem_map.1 hq with ⟨q0, hq0, rfl⟩
    have hrows : (shift k p0).1 = (shift k q0).1 := by simpa only [shiftEmb_apply] using hpq
    rw [shift_fst, shift_fst] at hrows
    have hrow : p0.1 = q0.1 := fin_add_right_cancel (c := k) hrows
    have heq : p0 = q0 := h.1 p0 hp0 q0 hq0 hrow
    simpa [shiftEmb_apply, heq]
  · intro p hp q hq hpq
    rcases mem_map.1 hp with ⟨p0, hp0, rfl⟩
    rcases mem_map.1 hq with ⟨q0, hq0, rfl⟩
    have hcols : (shift k p0).2 = (shift k q0).2 := by simpa only [shiftEmb_apply] using hpq
    rw [shift_snd, shift_snd] at hcols
    have hcol : p0.2 = q0.2 := fin_add_right_cancel (c := k) hcols
    have heq : p0 = q0 := h.2 p0 hp0 q0 hq0 hcol
    simpa [shiftEmb_apply, heq]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma rot_empty {n : ℕ} (k r : Fin n) (S : Finset (Fin n × Fin n)) :
    (∀ p ∈ S, p.1 ≠ r) ↔ (∀ p ∈ rot k S, p.1 ≠ r + k) := by
  constructor
  · intro h p hp hpr
    rcases mem_map.1 hp with ⟨p0, hp0, rfl⟩
    have hpr' : (shift k p0).1 = r + k := by simpa only [shiftEmb_apply] using hpr
    rw [shift_fst] at hpr'
    exact h p0 hp0 (fin_add_right_cancel (c := k) hpr')
  · intro h p hp hpr
    have hp' : shift k p ∈ rot k S := by
      simp only [rot, mem_map, shiftEmb_apply]
      exact ⟨p, hp, rfl⟩
    exact h _ hp' (by simpa [shift_fst, hpr])

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def Slice (n : ℕ) (r : Fin n) : Finset (Finset (Fin n × Fin n)) :=
  ((board n).powersetCard (n - 1)).filter fun S => IsRookPlacement S ∧ ∀ p ∈ S, p.1 ≠ r

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma slice_to_rot {n : ℕ} (hn : 0 < n) (k r : Fin n) (S : Finset (Fin n × Fin n))
    (h : S ∈ Slice n r) : rot k S ∈ Slice n (r + k) := by
  have hmem := mem_filter.mp h
  have hpow := mem_powersetCard.mp hmem.1
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(rot_subset_board hn k S).1 hpow.1,
    by simpa [rot_card] using hpow.2⟩, rot_rook k S hmem.2.1, (rot_empty k r S).1 hmem.2.2⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma slice_card_eq {n : ℕ} (hn : 0 < n) (r k : Fin n) :
    (Slice n r).card = (Slice n (r + k)).card := by
  letI : NeZero n := ⟨hn.ne'⟩
  refine card_nbij' (rot k) (rot (-k)) ?_ ?_ ?_ ?_
  · intro S hS
    exact slice_to_rot hn k r S hS
  · intro S hS
    have hmem := slice_to_rot hn (-k) (r + k) S hS
    simpa [fin_add_neg, add_zero] using hmem
  · intro S _hS
    exact rot_neg k S
  · intro S _hS
    rw [rot_add, fin_neg_add, rot_zero]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma row_inj {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hrow : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q) :
    Set.InjOn Prod.fst (↑S : Set (Fin n × Fin n)) := by
  intro p hp q hq h
  exact hrow p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) h

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma exists_empty {n : ℕ} (hn : 0 < n) (S : Finset (Fin n × Fin n))
    (hcard : S.card = n - 1) (hrow : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q) :
    ∃! r : Fin n, ∀ p ∈ S, p.1 ≠ r := by
  have himg : (S.image Prod.fst).card = n - 1 := by
    rw [card_image_of_injOn (row_inj hrow), hcard]
  have hex : ∃ r : Fin n, r ∉ S.image Prod.fst := by
    by_contra h
    have hsub : (univ : Finset (Fin n)) ⊆ S.image Prod.fst := by
      intro r _hr
      by_contra hr
      exact h ⟨r, hr⟩
    have := card_le_card hsub
    simp only [himg, card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨r, hr⟩ := hex
  refine ⟨r, ?_, ?_⟩
  · intro p hp hpr
    exact hr (mem_image.mpr ⟨p, hp, hpr⟩)
  · intro r' hr'
    by_contra hne
    have hsub : S.image Prod.fst ⊆ ((univ : Finset (Fin n)).erase r).erase r' := by
      intro x hx
      rcases mem_image.mp hx with ⟨p, hp, rfl⟩
      have hxr : p.1 ≠ r := fun hpr => hr (mem_image.mpr ⟨p, hp, hpr⟩)
      have hxr' : p.1 ≠ r' := hr' p hp
      simp [mem_erase, hxr, hxr']
    have hcard1 : ((univ : Finset (Fin n)).erase r).card = n - 1 := by
      rw [card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin]
    by_cases hn1 : n = 1
    · have hempty : ((univ : Finset (Fin n)).erase r).card = 0 := by simp [hcard1, hn1]
      have hr'mem : r' ∈ (univ : Finset (Fin n)).erase r := by simp [mem_erase, hne]
      have : ((univ : Finset (Fin n)).erase r) = ∅ := Finset.card_eq_zero.mp hempty
      simp [this] at hr'mem
    · have hr'mem : r' ∈ (univ : Finset (Fin n)).erase r := by simp [mem_erase, hne]
      have hcard2 : (((univ : Finset (Fin n)).erase r).erase r').card = n - 2 := by
        rw [card_erase_of_mem hr'mem, hcard1]
        omega
      have := card_le_card hsub
      rw [himg, hcard2] at this
      omega

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma a_of_pos {n : ℕ} (hn : 0 < n) :
    a n = (((board n).powersetCard (n - 1)).filter IsRookPlacement).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def finZero {n : ℕ} (hn : 0 < n) : Fin n := ⟨0, hn⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma a_mul {n : ℕ} (hn : 0 < n) : a n = n * (Slice n (finZero hn)).card := by
  rw [a_of_pos hn]
  let P := ((board n).powersetCard (n - 1)).filter IsRookPlacement
  have hU : P = (univ : Finset (Fin n)).biUnion fun r => Slice n r := by
    ext S
    constructor
    · intro hS
      have hmem := mem_filter.mp hS
      have hpow := mem_powersetCard.mp hmem.1
      obtain ⟨r, hr, -⟩ := exists_empty hn S hpow.2 hmem.2.1
      refine mem_biUnion.mpr ⟨r, mem_univ _, ?_⟩
      exact mem_filter.mpr ⟨hmem.1, hmem.2, hr⟩
    · intro hS
      rcases mem_biUnion.mp hS with ⟨r, -, hslice⟩
      have hmem := mem_filter.mp hslice
      exact mem_filter.mpr ⟨hmem.1, hmem.2.1⟩
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin n))) (Slice n) := by
    intro r _hr r' _hr' hne
    rw [Function.onFun, disjoint_left]
    intro S hS hS'
    have hmem := mem_filter.mp hS
    have hmem' := mem_filter.mp hS'
    have hpow := (mem_powersetCard.mp hmem.1).2
    obtain ⟨r0, -, huniq⟩ := exists_empty hn S hpow hmem.2.1.1
    exact hne ((huniq r hmem.2.2).trans (huniq r' hmem'.2.2).symm)
  rw [show (((board n).powersetCard (n - 1)).filter IsRookPlacement) = P from rfl, hU,
    card_biUnion hdisj]
  have hcard : ∀ r ∈ (univ : Finset (Fin n)), (Slice n r).card = (Slice n (finZero hn)).card := by
    letI : NeZero n := ⟨hn.ne'⟩
    intro r _hr
    have hz : finZero hn = (0 : Fin n) := rfl
    rw [hz]
    simpa [fin_add_neg] using slice_card_eq hn r (-r)
  rw [sum_const_nat hcard, card_univ, Fintype.card_fin]

end A5B




namespace A5O

open Finset OMA.S_oeis_a005777 Classical

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma add_n_mod (m n : ℕ) : (m + n) % n = m % n := by
  simp [Nat.add_mul_mod_self_left, one_mul]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma off_cancel (n r d : ℕ) (hn : 0 < n) (hr : r < n) (hd : d < n) :
    ((r + d) % n + n - r) % n = d := by
  by_cases hrd : r + d < n
  · rw [Nat.mod_eq_of_lt hrd]
    have : r + d + n - r = d + n := by omega
    rw [this, add_n_mod, Nat.mod_eq_of_lt hd]
  · have hge : n ≤ r + d := by omega
    have hmod : (r + d) % n = r + d - n := by
      rw [Nat.mod_eq_sub_mod hge]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have : r + d - n + n - r = d := by
      rw [Nat.sub_add_cancel hge]
      exact Nat.add_sub_cancel_left r d
    rw [this, Nat.mod_eq_of_lt hd]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma add_off (n r c : ℕ) (hn : 0 < n) (hr : r < n) (hc : c < n) :
    (r + (c + n - r) % n) % n = c := by
  by_cases hcr : r ≤ c
  · have hge : n ≤ c + n - r := by omega
    have hmod : (c + n - r) % n = c - r := by
      rw [Nat.mod_eq_sub_mod hge]
      have hsub : c + n - r - n = c - r := by omega
      rw [Nat.mod_eq_of_lt (by omega : c + n - r - n < n), hsub]
    rw [hmod, Nat.add_sub_of_le hcr, Nat.mod_eq_of_lt hc]
  · have hlt : c + n - r < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have : r + (c + n - r) = c + n := by omega
    rw [this, add_n_mod, Nat.mod_eq_of_lt hc]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def zRow {n : ℕ} (hn : 4 ≤ n) : Fin n := ⟨0, by omega⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def rowOf {n : ℕ} (t : Fin (n - 1)) : Fin n := ⟨t.1 + 1, by omega⟩

@[simp] lemma rowOf_val {n : ℕ} (t : Fin (n - 1)) : (rowOf t).1 = t.1 + 1 := rfl

@[simp] lemma zRow_val {n : ℕ} (hn : 4 ≤ n) : (zRow hn).1 = 0 := rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def colOf {n : ℕ} (hn : 4 ≤ n) (d : Fin (n - 1) → Fin 4) (t : Fin (n - 1)) : Fin n :=
  ⟨((rowOf t).1 + (d t).1) % n, Nat.mod_lt _ (by omega)⟩

@[simp] lemma colOf_val {n : ℕ} (hn : 4 ≤ n) (d : Fin (n - 1) → Fin 4) (t : Fin (n - 1)) :
    (colOf hn d t).1 = ((rowOf t).1 + (d t).1) % n := rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mem_board_off {n : ℕ} (p : Fin n × Fin n) :
    p ∈ board n ↔ (p.2.1 + n - p.1.1) % n < 4 := by
  simp [board, mem_filter]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma rowOf_inj {n : ℕ} (hn : 1 ≤ n) : Function.Injective (rowOf (n := n)) := by
  intro t1 t2 h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [rowOf_val] at this
  omega

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma rowOf_ne_zero {n : ℕ} (hn : 4 ≤ n) (t : Fin (n - 1)) : rowOf t ≠ zRow hn := by
  intro h
  have := congrArg Fin.val h
  simp only [rowOf_val, zRow_val] at this
  omega

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma cell_board {n : ℕ} (hn : 4 ≤ n) (d : Fin (n - 1) → Fin 4) (t : Fin (n - 1)) :
    (rowOf t, colOf hn d t) ∈ board n := by
  rw [mem_board_off]
  have hd : (d t).1 < n := by have h := (d t).isLt; omega
  have hcancel := off_cancel n (rowOf t).1 (d t).1 (by omega) (rowOf t).isLt hd
  simp only [colOf_val, rowOf_val] at hcancel ⊢
  rw [hcancel]
  exact (d t).isLt

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def goodOffB (n : ℕ) (d : Fin (n - 1) → Fin 4) : Bool :=
  ((List.finRange (n - 1)).product (List.finRange (n - 1))).all fun p =>
    p.1 == p.2 || (p.1.1 + 1 + (d p.1).1) % n != (p.2.1 + 1 + (d p.2).1) % n

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma goodOffB_iff {n : ℕ} (d : Fin (n - 1) → Fin 4) :
    goodOffB n d = true ↔
      ∀ t1 t2 : Fin (n - 1), t1 ≠ t2 →
        (t1.1 + 1 + (d t1).1) % n ≠ (t2.1 + 1 + (d t2).1) % n := by
  unfold goodOffB
  rw [List.all_eq_true]
  constructor
  · intro h t1 t2 hne
    have hb := h (t1, t2) (List.mem_product.mpr ⟨List.mem_finRange t1, List.mem_finRange t2⟩)
    rw [Bool.or_eq_true_eq_eq_true_or_eq_true] at hb
    rcases hb with heq | hneq
    · exact absurd (beq_iff_eq.mp heq) hne
    · simpa [bne, Bool.not_eq_true_eq_eq_false, beq_iff_eq] using hneq
  · intro h x hx
    rcases List.mem_product.mp hx with ⟨-, -⟩
    by_cases heq : x.1 = x.2
    · apply (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mpr
      exact Or.inl (beq_iff_eq.mpr heq)
    · apply (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mpr
      refine Or.inr ?_
      have hne := h x.1 x.2 heq
      simpa [bne, Bool.not_eq_true_eq_eq_false, beq_iff_eq] using hne

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def cells {n : ℕ} (hn : 4 ≤ n) (d : Fin (n - 1) → Fin 4) : Finset (Fin n × Fin n) :=
  (univ : Finset (Fin (n - 1))).image fun t => (rowOf t, colOf hn d t)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma cells_card {n : ℕ} (hn : 4 ≤ n) (d : Fin (n - 1) → Fin 4) :
    (cells hn d).card = n - 1 := by
  have hinj : Function.Injective (fun t : Fin (n - 1) => (rowOf t, colOf hn d t)) := by
    intro t1 t2 h
    exact rowOf_inj (by omega) (congrArg Prod.fst h)
  rw [cells, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma cells_row {n : ℕ} (hn : 4 ≤ n) (d : Fin (n - 1) → Fin 4) :
    ∀ p ∈ cells hn d, ∀ q ∈ cells hn d, p.1 = q.1 → p = q := by
  intro p hp q hq hpq
  rcases mem_image.mp hp with ⟨t1, -, rfl⟩
  rcases mem_image.mp hq with ⟨t2, -, rfl⟩
  have ht : t1 = t2 := rowOf_inj (by omega) hpq
  simp [ht]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma cells_col {n : ℕ} (hn : 4 ≤ n) (d : Fin (n - 1) → Fin 4)
    (hg : ∀ t1 t2 : Fin (n - 1), t1 ≠ t2 →
      (t1.1 + 1 + (d t1).1) % n ≠ (t2.1 + 1 + (d t2).1) % n) :
    ∀ p ∈ cells hn d, ∀ q ∈ cells hn d, p.2 = q.2 → p = q := by
  intro p hp q hq hpq
  rcases mem_image.mp hp with ⟨t1, -, rfl⟩
  rcases mem_image.mp hq with ⟨t2, -, rfl⟩
  have hvals : (colOf hn d t1).1 = (colOf hn d t2).1 := congrArg Fin.val hpq
  simp only [colOf_val, rowOf_val] at hvals
  have ht : t1 = t2 := by
    by_contra hne
    exact hg t1 t2 hne hvals
  simp [ht]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def Slice (n : ℕ) (r : Fin n) : Finset (Finset (Fin n × Fin n)) :=
  ((board n).powersetCard (n - 1)).filter fun S => IsRookPlacement S ∧ ∀ p ∈ S, p.1 ≠ r

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma cells_mem {n : ℕ} (hn : 4 ≤ n) (d : Fin (n - 1) → Fin 4)
    (hg : goodOffB n d = true) : cells hn d ∈ Slice n (zRow hn) := by
  have hiff := (goodOffB_iff d).mp hg
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, cells_card hn d⟩, ⟨cells_row hn d, cells_col hn d hiff⟩, ?_⟩
  · intro p hp
    rcases mem_image.mp hp with ⟨t, -, rfl⟩
    exact cell_board hn d t
  · intro p hp
    rcases mem_image.mp hp with ⟨t, -, rfl⟩
    exact rowOf_ne_zero hn t

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma rows_eq {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n × Fin n))
    (hS : S ∈ Slice n (zRow hn)) :
    S.image Prod.fst = (univ : Finset (Fin n)).erase (zRow hn) := by
  have hmem := mem_filter.mp hS
  have hpow := mem_powersetCard.mp hmem.1
  have hinj : Set.InjOn Prod.fst (↑S : Set (Fin n × Fin n)) := by
    intro p hp q hq h
    exact hmem.2.1.1 p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) h
  have hcard : (S.image Prod.fst).card = n - 1 := by
    rw [card_image_of_injOn hinj, hpow.2]
  have hsub : S.image Prod.fst ⊆ (univ : Finset (Fin n)).erase (zRow hn) := by
    intro x hx
    rcases mem_image.mp hx with ⟨p, hp, rfl⟩
    exact mem_erase.mpr ⟨hmem.2.2 p hp, mem_univ _⟩
  have herase : ((univ : Finset (Fin n)).erase (zRow hn)).card = n - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  exact eq_of_subset_of_card_le hsub (by rw [hcard, herase])

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma exists_unique_col {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n × Fin n))
    (hS : S ∈ Slice n (zRow hn)) (t : Fin (n - 1)) :
    ∃! c : Fin n, (rowOf t, c) ∈ S := by
  have hrows := rows_eq hn S hS
  have ht : rowOf t ∈ (univ : Finset (Fin n)).erase (zRow hn) :=
    mem_erase.mpr ⟨rowOf_ne_zero hn t, mem_univ _⟩
  rw [← hrows] at ht
  rcases mem_image.mp ht with ⟨p, hp, hp1⟩
  have hmem := mem_filter.mp hS
  refine ⟨p.2, ?_, ?_⟩
  · dsimp
    have hp' : p = (rowOf t, p.2) := Prod.ext hp1 rfl
    rw [← hp']
    exact hp
  · intro c hc
    have hsame : (rowOf t, c).1 = p.1 := by simp [hp1]
    have heq : (rowOf t, c) = p := hmem.2.1.1 (rowOf t, c) hc p hp hsame
    exact congrArg Prod.snd heq

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
noncomputable def theCol {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n × Fin n))
    (hS : S ∈ Slice n (zRow hn)) (t : Fin (n - 1)) : Fin n :=
  (exists_unique_col hn S hS t).choose

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma theCol_spec {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n × Fin n))
    (hS : S ∈ Slice n (zRow hn)) (t : Fin (n - 1)) :
    (rowOf t, theCol hn S hS t) ∈ S ∧
      ∀ c, (rowOf t, c) ∈ S → c = theCol hn S hS t :=
  (exists_unique_col hn S hS t).choose_spec

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
noncomputable def theOff {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n × Fin n))
    (hS : S ∈ Slice n (zRow hn)) (t : Fin (n - 1)) : Fin 4 :=
  ⟨((theCol hn S hS t).1 + n - (rowOf t).1) % n, by
    have hmem := mem_filter.mp hS
    have hpow := mem_powersetCard.mp hmem.1
    have hb := hpow.1 (theCol_spec hn S hS t).1
    rw [mem_board_off] at hb
    simpa using hb⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
noncomputable def offs {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n × Fin n))
    (hS : S ∈ Slice n (zRow hn)) : Fin (n - 1) → Fin 4 :=
  fun t => theOff hn S hS t

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma theOff_val {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n × Fin n))
    (hS : S ∈ Slice n (zRow hn)) (t : Fin (n - 1)) :
    (theOff hn S hS t).1 = ((theCol hn S hS t).1 + n - (rowOf t).1) % n := rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma colOf_offs {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n × Fin n))
    (hS : S ∈ Slice n (zRow hn)) (t : Fin (n - 1)) :
    colOf hn (offs hn S hS) t = theCol hn S hS t := by
  apply Fin.ext
  rw [colOf_val, offs, theOff_val, rowOf_val]
  exact add_off n (rowOf t).1 (theCol hn S hS t).1 (by omega) (rowOf t).isLt
    (theCol hn S hS t).isLt

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma cells_offs {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n × Fin n))
    (hS : S ∈ Slice n (zRow hn)) : cells hn (offs hn S hS) = S := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro p hp
    rcases mem_image.mp hp with ⟨t, -, rfl⟩
    rw [colOf_offs hn S hS t]
    exact (theCol_spec hn S hS t).1
  · rw [cells_card, (mem_powersetCard.mp (mem_filter.mp hS).1).2]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma offs_cols {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n × Fin n))
    (hS : S ∈ Slice n (zRow hn)) (t : Fin (n - 1)) :
    ((rowOf t).1 + (offs hn S hS t).1) % n = (theCol hn S hS t).1 := by
  have h := congrArg Fin.val (colOf_offs hn S hS t)
  simpa [colOf_val] using h

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma offs_good {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n × Fin n))
    (hS : S ∈ Slice n (zRow hn)) : goodOffB n (offs hn S hS) = true := by
  apply (goodOffB_iff (offs hn S hS)).mpr
  intro t1 t2 hne heq
  have hmem := mem_filter.mp hS
  have hc1 := offs_cols hn S hS t1
  have hc2 := offs_cols hn S hS t2
  have hcols : theCol hn S hS t1 = theCol hn S hS t2 := by
    apply Fin.ext
    simp only [rowOf_val] at hc1 hc2 heq
    omega
  have hp1 := (theCol_spec hn S hS t1).1
  have hp2 := (theCol_spec hn S hS t2).1
  have hsame : (rowOf t1, theCol hn S hS t1).2 = (rowOf t2, theCol hn S hS t2).2 := by
    simp [hcols]
  have heqp := hmem.2.1.2 _ hp1 _ hp2 hsame
  exact hne (rowOf_inj (by omega) (congrArg Prod.fst heqp))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma off_of_cell {n : ℕ} (hn : 4 ≤ n) (d : Fin (n - 1) → Fin 4)
    (hg : goodOffB n d = true) (t : Fin (n - 1)) :
    theOff hn (cells hn d) (cells_mem hn d hg) t = d t := by
  apply Fin.ext
  have hmem : (rowOf t, colOf hn d t) ∈ cells hn d :=
    mem_image.mpr ⟨t, mem_univ _, rfl⟩
  have hc : theCol hn (cells hn d) (cells_mem hn d hg) t = colOf hn d t :=
    ((theCol_spec hn (cells hn d) (cells_mem hn d hg) t).2 _ hmem).symm
  have hd : (d t).1 < n := by have h := (d t).isLt; omega
  have hcancel := off_cancel n (rowOf t).1 (d t).1 (by omega) (rowOf t).isLt hd
  change ((theCol hn (cells hn d) (cells_mem hn d hg) t).1 + n - (rowOf t).1) % n = (d t).1
  rw [hc]
  simp only [colOf_val]
  exact hcancel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma offs_cells {n : ℕ} (hn : 4 ≤ n) (d : Fin (n - 1) → Fin 4)
    (hg : goodOffB n d = true) :
    offs hn (cells hn d) (cells_mem hn d hg) = d := by
  funext t
  exact off_of_cell hn d hg t

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma slice_good {n : ℕ} (hn : 4 ≤ n) :
    (Slice n (zRow hn)).card =
      ((univ : Finset (Fin (n - 1) → Fin 4)).filter fun d => goodOffB n d = true).card := by
  refine card_bij' (fun S hS => offs hn S hS) (fun d _hd => cells hn d) ?_ ?_ ?_ ?_
  · intro S hS
    exact mem_filter.mpr ⟨mem_univ _, offs_good hn S hS⟩
  · intro d hd
    exact cells_mem hn d (mem_filter.mp hd).2
  · intro S hS
    exact cells_offs hn S hS
  · intro d hd
    exact offs_cells hn d (mem_filter.mp hd).2

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma good4 :
    ((univ : Finset (Fin (4 - 1) → Fin 4)).filter fun d => goodOffB 4 d = true).card = 24 := by
  decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma good5 :
    ((univ : Finset (Fin (5 - 1) → Fin 4)).filter fun d => goodOffB 5 d = true).card = 53 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma good6 :
    ((univ : Finset (Fin (6 - 1) → Fin 4)).filter fun d => goodOffB 6 d = true).card = 112 := by
  decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma slice4 : (Slice 4 (zRow (by decide : (4 : ℕ) ≤ 4))).card = 24 := by
  rw [slice_good]
  exact good4

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma slice5 : (Slice 5 (zRow (by decide : 4 ≤ 5))).card = 53 := by
  rw [slice_good]
  exact good5

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma slice6 : (Slice 6 (zRow (by decide : 4 ≤ 6))).card = 112 := by
  rw [slice_good]
  exact good6

end A5O



open Finset

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def absCol (f : Fin 3 → Fin 4) (j : Fin 3) : ℕ := j.1 + (f j).1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def forbiddenB (w s c : ℕ) : Bool :=
  ((c == 0) && (s % 2 == 1)) ||
    ((c == 1) && ((s / 2) % 2 == 1)) ||
    ((c == 2) && (s / 4 == 1)) ||
    ((c == 4) && (w % 2 == 1)) ||
    ((c == 5) && (w / 2 == 1))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def endOK (w s : ℕ) (f : Fin 3 → Fin 4) : Bool :=
  let c0 := absCol f 0
  let c1 := absCol f 1
  let c2 := absCol f 2
  c0 != c1 && c0 != c2 && c1 != c2 &&
    !forbiddenB w s c0 && !forbiddenB w s c1 && !forbiddenB w s c2

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def End (w s : ℕ) : Finset (Fin 3 → Fin 4) :=
  univ.filter fun f => endOK w s f = true

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mem_end {w s : ℕ} {f : Fin 3 → Fin 4} : f ∈ End w s ↔ endOK w s f = true := by
  simp [End, mem_filter]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma endOK_iff {w s : ℕ} {f : Fin 3 → Fin 4} :
    endOK w s f = true ↔
      absCol f 0 ≠ absCol f 1 ∧ absCol f 0 ≠ absCol f 2 ∧ absCol f 1 ≠ absCol f 2 ∧
        forbiddenB w s (absCol f 0) = false ∧ forbiddenB w s (absCol f 1) = false ∧
          forbiddenB w s (absCol f 2) = false := by
  simp only [endOK, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true_eq_eq_false]
  constructor
  · rintro ⟨⟨⟨⟨⟨h01, h02⟩, h12⟩, h0⟩, h1⟩, h2⟩
    exact ⟨h01, h02, h12, h0, h1, h2⟩
  · rintro ⟨h01, h02, h12, h0, h1, h2⟩
    exact ⟨⟨⟨⟨⟨h01, h02⟩, h12⟩, h0⟩, h1⟩, h2⟩

set_option maxHeartbeats 8000000 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma end_card (w : Fin 4) (s : Fin 8) : ((End w.1 s.1).card : ℤ) = OMA.A005777Fast.eEnd w s := by
  fin_cases w <;> fin_cases s <;> decide



open Finset
open OMA.S_oeis_a005777
open OMA.A005777Fast (fastA fastC eEnd literal pSeries rhsInner fastA_large fast_identity)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma heq_of (n : ℕ) (hn : 7 ≤ n) : (n - 4) + 3 = n - 1 := by omega

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def leftEmb {n : ℕ} (hn : 7 ≤ n) (i : Fin (n - 4)) : Fin (n - 1) :=
  (Fin.castAdd 3 i).cast (heq_of n hn)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def rightEmb {n : ℕ} (hn : 7 ≤ n) (j : Fin 3) : Fin (n - 1) :=
  (Fin.natAdd (n - 4) j).cast (heq_of n hn)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def prefOf {n : ℕ} (hn : 7 ≤ n) (d : Fin (n - 1) → Fin 4) : Fin (n - 4) → Fin 4 :=
  fun i => d (leftEmb hn i)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def endOf {n : ℕ} (hn : 7 ≤ n) (d : Fin (n - 1) → Fin 4) : Fin 3 → Fin 4 :=
  fun j => d (rightEmb hn j)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def joinOf {n : ℕ} (hn : 7 ≤ n) (p : Fin (n - 4) → Fin 4) (e : Fin 3 → Fin 4) :
    Fin (n - 1) → Fin 4 :=
  fun t => Fin.append p e (t.cast (heq_of n hn).symm)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma leftEmb_val {n : ℕ} (hn : 7 ≤ n) (i : Fin (n - 4)) : (leftEmb hn i : ℕ) = i := by
  unfold leftEmb
  rw [Fin.val_cast, Fin.val_castAdd]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma rightEmb_val {n : ℕ} (hn : 7 ≤ n) (j : Fin 3) :
    (rightEmb hn j : ℕ) = (n - 4) + j := by
  unfold rightEmb
  rw [Fin.val_cast, Fin.val_natAdd]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma pref_join {n : ℕ} (hn : 7 ≤ n) (p : Fin (n - 4) → Fin 4) (e : Fin 3 → Fin 4)
    (i : Fin (n - 4)) : prefOf hn (joinOf hn p e) i = p i := by
  unfold prefOf joinOf leftEmb
  have hc :
      ((Fin.castAdd 3 i).cast (heq_of n hn)).cast (heq_of n hn).symm = Fin.castAdd 3 i := by
    apply Fin.ext
    rfl
  rw [hc, Fin.append_left]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma end_join {n : ℕ} (hn : 7 ≤ n) (p : Fin (n - 4) → Fin 4) (e : Fin 3 → Fin 4)
    (j : Fin 3) : endOf hn (joinOf hn p e) j = e j := by
  unfold endOf joinOf rightEmb
  have hc :
      ((Fin.natAdd (n - 4) j).cast (heq_of n hn)).cast (heq_of n hn).symm =
        Fin.natAdd (n - 4) j := by
    apply Fin.ext
    rfl
  rw [hc, Fin.append_right]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma join_split {n : ℕ} (hn : 7 ≤ n) (d : Fin (n - 1) → Fin 4) :
    joinOf hn (prefOf hn d) (endOf hn d) = d := by
  funext t
  unfold joinOf prefOf endOf leftEmb rightEmb
  have happ :=
    Fin.append_castAdd_natAdd
      (f := fun x : Fin ((n - 4) + 3) => d (x.cast (heq_of n hn)))
  rw [happ]
  apply congrArg d
  apply Fin.ext
  rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma join_inj {n : ℕ} (hn : 7 ≤ n) :
    Function.Injective (fun pe : (Fin (n - 4) → Fin 4) × (Fin 3 → Fin 4) =>
      joinOf hn pe.1 pe.2) := by
  intro a b h
  have hp : a.1 = b.1 := by
    funext i
    have hi := congrFun (congrArg (prefOf hn) h) i
    simpa [pref_join] using hi
  have he : a.2 = b.2 := by
    funext j
    have hj := congrFun (congrArg (endOf hn) h) j
    simpa [end_join] using hj
  exact Prod.ext hp he

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma left_ne_right {n : ℕ} (hn : 7 ≤ n) (i : Fin (n - 4)) (j : Fin 3) :
    leftEmb hn i ≠ rightEmb hn j := by
  intro h
  have hv := congrArg Fin.val h
  rw [leftEmb_val, rightEmb_val] at hv
  have hi := i.isLt
  omega

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma emb_cases {n : ℕ} (hn : 7 ≤ n) (t : Fin (n - 1)) :
    (∃ i : Fin (n - 4), leftEmb hn i = t) ∨ (∃ j : Fin 3, rightEmb hn j = t) := by
  by_cases h : (t : ℕ) < n - 4
  · refine Or.inl ⟨⟨t.1, h⟩, ?_⟩
    apply Fin.ext
    rw [leftEmb_val]
  · refine Or.inr ⟨⟨t.1 - (n - 4), ?_⟩, ?_⟩
    · have ht := t.isLt
      omega
    · apply Fin.ext
      rw [rightEmb_val]
      exact Nat.add_sub_of_le (by omega)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
def phi (n c : ℕ) : ℕ := if c < 3 then n - 3 + c else c - 3

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mod_phi {n c : ℕ} (hn : 7 ≤ n) (hc : c ≤ 5) : (n - 3 + c) % n = phi n c := by
  unfold phi
  by_cases h : c < 3
  · rw [if_pos h]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [if_neg h]
    have heq : n - 3 + c = n + (c - 3) := by omega
    rw [heq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma col_low_mod {n : ℕ} (hn : 7 ≤ n) (d : Fin (n - 1) → Fin 4) (i : Fin (n - 4)) :
    ((leftEmb hn i).1 + 1 + (d (leftEmb hn i)).1) % n =
      colR (i : ℕ) (prefOf hn d i).1 := by
  have hv : (leftEmb hn i : ℕ) = i := leftEmb_val hn i
  have hlt : (leftEmb hn i).1 + 1 + (d (leftEmb hn i)).1 < n := by
    rw [hv]
    have hi := i.isLt
    have hd := (d (leftEmb hn i)).isLt
    omega
  rw [Nat.mod_eq_of_lt hlt, hv]
  simp [colR, prefOf]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma col_high {n : ℕ} (hn : 7 ≤ n) (d : Fin (n - 1) → Fin 4) (j : Fin 3) :
    ((rightEmb hn j).1 + 1 + (d (rightEmb hn j)).1) % n =
      phi n (absCol (endOf hn d) j) := by
  have hv := rightEmb_val hn j
  have habs : absCol (endOf hn d) j = j.1 + (d (rightEmb hn j)).1 := by
    simp [absCol, endOf]
  have hsum :
      (rightEmb hn j).1 + 1 + (d (rightEmb hn j)).1 =
        n - 3 + (j.1 + (d (rightEmb hn j)).1) := by
    rw [hv]
    omega
  rw [hsum, habs]
  exact mod_phi hn (by
    have hj := j.isLt
    have hd := (d (rightEmb hn j)).isLt
    simp [absCol, endOf]
    omega)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma absCol_le (f : Fin 3 → Fin 4) (j : Fin 3) : absCol f j ≤ 5 := by
  have hj := j.isLt
  have hd := (f j).isLt
  simp only [absCol]
  omega

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma phi_inj {n : ℕ} (hn : 7 ≤ n) {c1 c2 : ℕ} (h1 : c1 ≤ 5) (h2 : c2 ≤ 5)
    (h : phi n c1 = phi n c2) : c1 = c2 := by
  unfold phi at h
  by_cases hc1 : c1 < 3 <;> by_cases hc2 : c2 < 3
  · rw [if_pos hc1, if_pos hc2] at h
    omega
  · rw [if_pos hc1, if_neg hc2] at h
    omega
  · rw [if_neg hc1, if_pos hc2] at h
    omega
  · rw [if_neg hc1, if_neg hc2] at h
    omega

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mask_bit0 {k : ℕ} (d : Fin k → Fin 4) :
    maskOf k d % 2 = 1 ↔ hitsB k d (k + 1) = true :=
  bits_cases d (p := fun m => m % 2 = 1 ↔ hitsB k d (k + 1) = true) (by
    intro b1 b2 b3 hb1 _ _
    cases b1 <;> cases b2 <;> cases b3 <;> simp only [hb1] <;> decide)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mask_bit1 {k : ℕ} (d : Fin k → Fin 4) :
    (maskOf k d / 2) % 2 = 1 ↔ hitsB k d (k + 2) = true :=
  bits_cases d (p := fun m => (m / 2) % 2 = 1 ↔ hitsB k d (k + 2) = true) (by
    intro b1 b2 b3 _ hb2 _
    cases b1 <;> cases b2 <;> cases b3 <;> simp only [hb2] <;> decide)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mask_bit2 {k : ℕ} (d : Fin k → Fin 4) :
    maskOf k d / 4 = 1 ↔ hitsB k d (k + 3) = true :=
  bits_cases d (p := fun m => m / 4 = 1 ↔ hitsB k d (k + 3) = true) (by
    intro b1 b2 b3 _ _ hb3
    cases b1 <;> cases b2 <;> cases b3 <;> simp only [hb3] <;> decide)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma wrap_bit0 {k : ℕ} (d : Fin k → Fin 4) :
    wrapOf k d % 2 = 1 ↔ hitsB k d 1 = true := by
  cases h1 : hitsB k d 1 <;> cases h2 : hitsB k d 2 <;> simp only [wrapOf, h1, h2] <;> decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma wrap_bit1 {k : ℕ} (d : Fin k → Fin 4) :
    wrapOf k d / 2 = 1 ↔ hitsB k d 2 = true := by
  cases h1 : hitsB k d 1 <;> cases h2 : hitsB k d 2 <;> simp only [wrapOf, h1, h2] <;> decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma forbidden_c0 (w s : ℕ) : forbiddenB w s 0 = (s % 2 == 1) := by
  unfold forbiddenB
  cases h : s % 2 == 1 <;> simp [h]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma forbidden_c1 (w s : ℕ) : forbiddenB w s 1 = ((s / 2) % 2 == 1) := by
  unfold forbiddenB
  cases h : (s / 2) % 2 == 1 <;> simp [h]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma forbidden_c2 (w s : ℕ) : forbiddenB w s 2 = (s / 4 == 1) := by
  unfold forbiddenB
  cases h : s / 4 == 1 <;> simp [h]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma forbidden_c3 (w s : ℕ) : forbiddenB w s 3 = false := rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma forbidden_c4 (w s : ℕ) : forbiddenB w s 4 = (w % 2 == 1) := by
  unfold forbiddenB
  cases h : w % 2 == 1 <;> simp [h]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma forbidden_c5 (w s : ℕ) : forbiddenB w s 5 = (w / 2 == 1) := by
  unfold forbiddenB
  cases h : w / 2 == 1 <;> simp [h]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma forb_hit {n : ℕ} (hn : 7 ≤ n) (p : Fin (n - 4) → Fin 4) (c : ℕ) (hc : c ≤ 5) :
    forbiddenB (wrapOf (n - 4) p) (maskOf (n - 4) p) c = true ↔
      hitsB (n - 4) p (phi n c) = true := by
  interval_cases c
  · rw [forbidden_c0, beq_iff_eq]
    have hphi : phi n 0 = (n - 4) + 1 := by
      unfold phi
      rw [if_pos (by decide : (0 : ℕ) < 3)]
      omega
    rw [hphi]
    exact mask_bit0 p
  · rw [forbidden_c1, beq_iff_eq]
    have hphi : phi n 1 = (n - 4) + 2 := by
      unfold phi
      rw [if_pos (by decide : (1 : ℕ) < 3)]
      omega
    rw [hphi]
    exact mask_bit1 p
  · rw [forbidden_c2, beq_iff_eq]
    have hphi : phi n 2 = (n - 4) + 3 := by
      unfold phi
      rw [if_pos (by decide : (2 : ℕ) < 3)]
      omega
    rw [hphi]
    exact mask_bit2 p
  · rw [forbidden_c3]
    have hphi : phi n 3 = 0 := by
      unfold phi
      rw [if_neg (by decide : ¬ (3 : ℕ) < 3)]
    rw [hphi]
    constructor
    · intro h
      cases h
    · intro h
      have hno : hitsB (n - 4) p 0 = false := by
        rw [not_hits]
        intro i heq
        have hge : 1 ≤ colR i.1 (p i).1 := by
          simp [colR]
          omega
        omega
      rw [hno] at h
      cases h
  · rw [forbidden_c4, beq_iff_eq]
    have hphi : phi n 4 = 1 := by
      unfold phi
      rw [if_neg (by decide : ¬ (4 : ℕ) < 3)]
    rw [hphi]
    exact wrap_bit0 p
  · rw [forbidden_c5, beq_iff_eq]
    have hphi : phi n 5 = 2 := by
      unfold phi
      rw [if_neg (by decide : ¬ (5 : ℕ) < 3)]
    rw [hphi]
    exact wrap_bit1 p

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma end_abs_ne {w s : ℕ} {f : Fin 3 → Fin 4} (hf : endOK w s f = true)
    {j1 j2 : Fin 3} (hne : j1 ≠ j2) : absCol f j1 ≠ absCol f j2 := by
  have h := endOK_iff.mp hf
  fin_cases j1 <;> fin_cases j2
  · exact (hne rfl).elim
  · exact h.1
  · exact h.2.1
  · exact h.1.symm
  · exact (hne rfl).elim
  · exact h.2.2.1
  · exact h.2.1.symm
  · exact h.2.2.1.symm
  · exact (hne rfl).elim

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma end_forb {w s : ℕ} {f : Fin 3 → Fin 4} (hf : endOK w s f = true) (j : Fin 3) :
    forbiddenB w s (absCol f j) = false := by
  have h := endOK_iff.mp hf
  fin_cases j
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma suffix_abs_ne {n : ℕ} (hn : 7 ≤ n) (d : Fin (n - 1) → Fin 4)
    (hdist : ∀ t1 t2 : Fin (n - 1), t1 ≠ t2 →
      (t1.1 + 1 + (d t1).1) % n ≠ (t2.1 + 1 + (d t2).1) % n)
    {j1 j2 : Fin 3} (hne : j1 ≠ j2) :
    absCol (endOf hn d) j1 ≠ absCol (endOf hn d) j2 := by
  intro habs
  have hmod :
      ((rightEmb hn j1).1 + 1 + (d (rightEmb hn j1)).1) % n =
        ((rightEmb hn j2).1 + 1 + (d (rightEmb hn j2)).1) % n := by
    rw [col_high, col_high, habs]
  have hneR : rightEmb hn j1 ≠ rightEmb hn j2 := by
    intro h
    apply hne
    apply Fin.ext
    have hv := congrArg Fin.val h
    simp [rightEmb_val] at hv
    omega
  exact hdist _ _ hneR hmod

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma suffix_forb_false {n : ℕ} (hn : 7 ≤ n) (d : Fin (n - 1) → Fin 4)
    (hdist : ∀ t1 t2 : Fin (n - 1), t1 ≠ t2 →
      (t1.1 + 1 + (d t1).1) % n ≠ (t2.1 + 1 + (d t2).1) % n)
    (j : Fin 3) :
    forbiddenB (wrapOf (n - 4) (prefOf hn d)) (maskOf (n - 4) (prefOf hn d))
        (absCol (endOf hn d) j) = false := by
  cases hf : forbiddenB (wrapOf (n - 4) (prefOf hn d)) (maskOf (n - 4) (prefOf hn d))
      (absCol (endOf hn d) j)
  · rfl
  · have hhit :=
      (forb_hit hn (prefOf hn d) (absCol (endOf hn d) j) (absCol_le _ _)).mp hf
    rcases (hits_iff _ _).mp hhit with ⟨i, hi⟩
    have hmod :
        ((leftEmb hn i).1 + 1 + (d (leftEmb hn i)).1) % n =
          ((rightEmb hn j).1 + 1 + (d (rightEmb hn j)).1) % n := by
      rw [col_low_mod, hi, col_high]
    exact (hdist _ _ (left_ne_right hn i j) hmod).elim

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma good_iff {n : ℕ} (hn : 7 ≤ n) (d : Fin (n - 1) → Fin 4) :
    A5O.goodOffB n d = true ↔
      okB (n - 4) (prefOf hn d) = true ∧
        endOK (wrapOf (n - 4) (prefOf hn d)) (maskOf (n - 4) (prefOf hn d))
          (endOf hn d) = true := by
  constructor
  · intro hg
    have hdist := (A5O.goodOffB_iff d).mp hg
    refine ⟨?_, endOK_iff.mpr ?_⟩
    · rw [okB_iff]
      intro i j hne
      have hneL : leftEmb hn i ≠ leftEmb hn j := by
        intro h
        apply hne
        apply Fin.ext
        have hv := congrArg Fin.val h
        simp [leftEmb_val] at hv
        exact hv
      have hmod := hdist (leftEmb hn i) (leftEmb hn j) hneL
      rw [col_low_mod hn d i, col_low_mod hn d j] at hmod
      exact hmod
    · exact ⟨suffix_abs_ne hn d hdist (by decide : (0 : Fin 3) ≠ 1),
        suffix_abs_ne hn d hdist (by decide : (0 : Fin 3) ≠ 2),
        suffix_abs_ne hn d hdist (by decide : (1 : Fin 3) ≠ 2),
        suffix_forb_false hn d hdist 0,
        suffix_forb_false hn d hdist 1,
        suffix_forb_false hn d hdist 2⟩
  · intro hpair
    rcases hpair with ⟨hok, hend⟩
    rw [A5O.goodOffB_iff]
    intro t1 t2 hne heq
    rcases emb_cases hn t1 with ⟨i1, rfl⟩ | ⟨j1, rfl⟩
    · rcases emb_cases hn t2 with ⟨i2, rfl⟩ | ⟨j2, rfl⟩
      · have hine : i1 ≠ i2 := by
          intro hi
          apply hne
          subst hi
          rfl
        have hcol := (okB_iff (prefOf hn d)).mp hok i1 i2 hine
        rw [← col_low_mod hn d i1, ← col_low_mod hn d i2] at hcol
        exact hcol heq
      · have hforb := end_forb hend j2
        have hc : colR i1.1 (prefOf hn d i1).1 = phi n (absCol (endOf hn d) j2) := by
          rw [← col_low_mod hn d i1, heq, col_high hn d j2]
        have hhit := (hits_iff (prefOf hn d) _).mpr ⟨i1, hc⟩
        have htrue :=
          (forb_hit hn (prefOf hn d) (absCol (endOf hn d) j2) (absCol_le _ _)).mpr hhit
        rw [hforb] at htrue
        cases htrue
    · rcases emb_cases hn t2 with ⟨i2, rfl⟩ | ⟨j2, rfl⟩
      · have hforb := end_forb hend j1
        have hc : colR i2.1 (prefOf hn d i2).1 = phi n (absCol (endOf hn d) j1) := by
          rw [← col_low_mod hn d i2, ← heq, col_high hn d j1]
        have hhit := (hits_iff (prefOf hn d) _).mpr ⟨i2, hc⟩
        have htrue :=
          (forb_hit hn (prefOf hn d) (absCol (endOf hn d) j1) (absCol_le _ _)).mpr hhit
        rw [hforb] at htrue
        cases htrue
      · have hjne : j1 ≠ j2 := by
          intro hj
          apply hne
          subst hj
          rfl
        have habs : absCol (endOf hn d) j1 = absCol (endOf hn d) j2 :=
          phi_inj hn (absCol_le _ j1) (absCol_le _ j2) (by
            rw [← col_high hn d j1, ← col_high hn d j2]
            exact heq)
        exact end_abs_ne hend hjne habs

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma wrap_lt {k : ℕ} (d : Fin k → Fin 4) : wrapOf k d < 4 := by
  cases h1 : hitsB k d 1 <;> cases h2 : hitsB k d 2 <;> simp only [wrapOf, h1, h2] <;> decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma good_card {n : ℕ} (hn : 7 ≤ n) :
    ((univ : Finset (Fin (n - 1) → Fin 4)).filter fun d => A5O.goodOffB n d = true).card =
      ∑ w : Fin 4, ∑ s : Fin 8,
        (Pref (n - 4) w.1 s.1).card * (End w.1 s.1).card := by
  let good :=
    (univ : Finset (Fin (n - 1) → Fin 4)).filter fun d => A5O.goodOffB n d = true
  have hEq : good =
      (univ : Finset (Fin 4 × Fin 8)).biUnion fun ws =>
        ((Pref (n - 4) ws.1.1 ws.2.1) ×ˢ (End ws.1.1 ws.2.1)).image
          fun pe => joinOf hn pe.1 pe.2 := by
    ext d
    constructor
    · intro hd
      have hg := (mem_filter.mp hd).2
      have hiff := (good_iff hn d).mp hg
      let w : Fin 4 := ⟨wrapOf (n - 4) (prefOf hn d), wrap_lt _⟩
      let s : Fin 8 := ⟨maskOf (n - 4) (prefOf hn d), mask_lt _⟩
      refine mem_biUnion.mpr ⟨(w, s), mem_univ _, ?_⟩
      refine mem_image.mpr ⟨(prefOf hn d, endOf hn d), ?_, join_split hn d⟩
      refine mem_product.mpr ⟨?_, ?_⟩
      · exact mem_pref.mpr ⟨hiff.1, rfl, rfl⟩
      · exact mem_end.mpr hiff.2
    · intro hd
      rcases mem_biUnion.mp hd with ⟨ws, -, himg⟩
      rcases mem_image.mp himg with ⟨pe, hpe, rfl⟩
      rcases mem_product.mp hpe with ⟨hp, he⟩
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      apply (good_iff hn _).mpr
      have hmp := mem_pref.mp hp
      have hme := mem_end.mp he
      refine ⟨?_, ?_⟩
      · have hpfun : prefOf hn (joinOf hn pe.1 pe.2) = pe.1 := by
          funext i
          exact pref_join hn pe.1 pe.2 i
        rw [hpfun]
        exact hmp.1
      · have hpfun : prefOf hn (joinOf hn pe.1 pe.2) = pe.1 := by
          funext i
          exact pref_join hn pe.1 pe.2 i
        have hefun : endOf hn (joinOf hn pe.1 pe.2) = pe.2 := by
          funext j
          exact end_join hn pe.1 pe.2 j
        rw [hpfun, hefun, hmp.2.1, hmp.2.2]
        exact hme
  have hdisj : Set.PairwiseDisjoint
      (↑(univ : Finset (Fin 4 × Fin 8)) : Set (Fin 4 × Fin 8))
      (fun ws : Fin 4 × Fin 8 =>
        ((Pref (n - 4) ws.1.1 ws.2.1) ×ˢ (End ws.1.1 ws.2.1)).image
          fun pe => joinOf hn pe.1 pe.2) := by
    intro ws1 _ ws2 _ hne
    rw [Function.onFun, disjoint_left]
    intro d hd1 hd2
    rcases mem_image.mp hd1 with ⟨pe1, hpe1, rfl⟩
    rcases mem_image.mp hd2 with ⟨pe2, hpe2, hjoin⟩
    have hpe : pe1 = pe2 := join_inj hn hjoin.symm
    rcases mem_product.mp hpe1 with ⟨hp1, -⟩
    rcases mem_product.mp hpe2 with ⟨hp2, -⟩
    have hw : ws1.1.1 = ws2.1.1 := by
      have h1 := (mem_pref.mp hp1).2.1
      have h2 := (mem_pref.mp hp2).2.1
      rw [hpe] at h1
      exact h1.symm.trans h2
    have hs : ws1.2.1 = ws2.2.1 := by
      have h1 := (mem_pref.mp hp1).2.2
      have h2 := (mem_pref.mp hp2).2.2
      rw [hpe] at h1
      exact h1.symm.trans h2
    exact hne (Prod.ext (Fin.ext hw) (Fin.ext hs))
  have hfilter :
      ((univ : Finset (Fin (n - 1) → Fin 4)).filter fun d => A5O.goodOffB n d = true) =
        good := rfl
  rw [hfilter, hEq, card_biUnion hdisj]
  simp_rw [card_image_of_injective _ (join_inj hn), card_product]
  rw [← Finset.univ_product_univ, Finset.sum_product]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma good_card_z {n : ℕ} (hn : 7 ≤ n) :
    (((univ : Finset (Fin (n - 1) → Fin 4)).filter fun d => A5O.goodOffB n d = true).card : ℤ) =
      ∑ w : Fin 4, ∑ s : Fin 8,
        ((Pref (n - 4) w.1 s.1).card : ℤ) * ((End w.1 s.1).card : ℤ) := by
  rw [good_card hn, Nat.cast_sum]
  refine sum_congr rfl ?_
  intro w _
  rw [Nat.cast_sum]
  refine sum_congr rfl ?_
  intro s _
  exact Nat.cast_mul _ _

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma mulV_eq (v : Fin 8 → ℤ) : mulV v = OMA.A005777Fast.mulV v := by
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma zSt_eq (w : Fin 4) (m : ℕ) (s : Fin 8) :
    zSt w m s = OMA.A005777Fast.zSt w m s := by
  induction m generalizing s with
  | zero =>
    fin_cases w <;> fin_cases s <;> rfl
  | succ m ih =>
    rw [z_step, OMA.A005777Fast.z_step, mulV_eq]
    have hfun : zSt w m = OMA.A005777Fast.zSt w m := by
      funext t
      exact ih t
    rw [hfun]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma fastC_sum (k : ℕ) :
    fastC k = ∑ w : Fin 4, ∑ s : Fin 8, eEnd w s * OMA.A005777Fast.zSt w k s := by
  unfold fastC OMA.A005777Fast.dot8
  simp only [Fin.sum_univ_four, Fin.sum_univ_eight]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma pref_to_fast {n : ℕ} (hn : 7 ≤ n) :
    ∑ w : Fin 4, ∑ s : Fin 8,
        ((Pref (n - 4) w.1 s.1).card : ℤ) * ((End w.1 s.1).card : ℤ) =
      fastC (n - 7) := by
  have hsub : n - 4 = (n - 7) + 3 := by omega
  have hterm : ∀ (w : Fin 4) (s : Fin 8),
      ((Pref (n - 4) w.1 s.1).card : ℤ) * ((End w.1 s.1).card : ℤ) =
        eEnd w s * OMA.A005777Fast.zSt w (n - 7) s := by
    intro w s
    rw [hsub, pref_z (n - 7) w s, end_card w s, zSt_eq w (n - 7) s]
    ring
  simp_rw [hterm]
  exact (fastC_sum (n - 7)).symm

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma slice_fun (n : ℕ) : A5B.Slice n = A5O.Slice n := by
  funext r
  rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma finZero_zRow {n : ℕ} (h0 : 0 < n) (h4 : 4 ≤ n) :
    A5B.finZero h0 = A5O.zRow h4 := by
  apply Fin.ext
  rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma a_one : a 1 = 1 := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma a_two : a 2 = 4 := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma a_three : a 3 = 18 := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma a_four : a 4 = 96 := by
  have h0 : (0 : ℕ) < 4 := by decide
  rw [A5B.a_mul h0, slice_fun]
  suffices (A5O.Slice 4 (A5B.finZero h0)).card = 24 by
    rw [this]
  convert A5O.slice4
  apply Fin.ext
  rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma a_five : a 5 = 265 := by
  have h0 : (0 : ℕ) < 5 := by decide
  rw [A5B.a_mul h0, slice_fun]
  suffices (A5O.Slice 5 (A5B.finZero h0)).card = 53 by
    rw [this]
  convert A5O.slice5
  apply Fin.ext
  rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma a_six : a 6 = 672 := by
  have h0 : (0 : ℕ) < 6 := by decide
  rw [A5B.a_mul h0, slice_fun]
  suffices (A5O.Slice 6 (A5B.finZero h0)).card = 112 by
    rw [this]
  convert A5O.slice6
  apply Fin.ext
  rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma a_large {n : ℕ} (hn : 7 ≤ n) : (a n : ℤ) = fastA n := by
  have h0 : 0 < n := by omega
  have h4 : 4 ≤ n := by omega
  rw [A5B.a_mul h0, slice_fun, finZero_zRow h0 h4, A5O.slice_good h4, Nat.cast_mul,
    good_card_z hn, pref_to_fast hn, ← fastA_large n hn]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
lemma fast_match (n : ℕ) : (a n : ℤ) = fastA n := by
  by_cases hn : 7 ≤ n
  · exact a_large hn
  · have hle : n ≤ 6 := by omega
    interval_cases n
    · rfl
    · simp [a_one, fastA, literal]
    · simp [a_two, fastA, literal]
    · simp [a_three, fastA, literal]
    · simp [a_four, fastA, literal]
    · simp [a_five, fastA, literal]
    · simp [a_six, fastA, literal]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a005777.main := by
  have hfun : (fun n : ℕ => (a n : ℤ)) = fastA := by
    funext n
    exact fast_match n
  simpa [hfun, pSeries, rhsInner] using fast_identity

