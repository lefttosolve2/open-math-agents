import OMAStatements.S_arxiv_2607_11225
import Mathlib

/-!
# arxiv-2607.11225: order polynomials of fence posets

For a fence poset on `n` positions with descent set `D`, `n! · Ω(P, t) = ∑_σ t ^ bl(σ)`.

Outline of the proof.

* A valid block partition is found by one left-to-right scan: keep the root of the current block; an
  ascent element joins the block iff its label is below the root's label, a descent element iff its
  label is above. `rt` is the root of the block of a position and `cnt` the number of blocks. The
  scan partition is valid (`exists_valid`) and every valid block partition has the same roots
  (`sync`), so `bl = cnt` (`bl_eq`).
* The number `NN m u` of pattern-respecting maps on the first `m + 1` positions with last value
  `u` satisfies a prefix / suffix sum recursion (`cntΩ_eq`, `orderPoly_eq`).
* Appending a label at the last position (`ins`) gives a recursion for `WW m a`, the sum of
  `t ^ cnt` over the permutations of `m + 1` positions whose current root has exactly `a` smaller
  labels (`F_eq_WW`).
* The two recursions are linked by the refined identity (`main_id`)
  `(m+1)! · multichoose t (m+1) · NN m u
     = ∑ a, WW m a · multichoose (u+1) a · multichoose (t-u) (m-a)`,
  proved by induction on `m` from two multiset-coefficient identities (`T_diff`, `A_T`). Summing
  over `u` gives the theorem (`total_id`).
-/

namespace Fence

open Finset
open OMA.S_arxiv_2607_11225

theorem abs2 (n k : ℕ) : (k + 1) * Nat.multichoose n (k + 1) = (n + k) * Nat.multichoose n k := by
  cases n with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n =>
    rw [Nat.multichoose_eq, Nat.multichoose_eq]
    have e1 : n + 1 + (k + 1) - 1 = n + k + 1 := by omega
    have e2 : n + 1 + k - 1 = n + k := by omega
    rw [e1, e2]
    have h := Nat.add_one_mul_choose_eq (n + k) k
    linarith

theorem abs1 (w b : ℕ) : w * Nat.multichoose (w + 1) b = (w + b) * Nat.multichoose w b := by
  cases w with
  | zero =>
    cases b with
    | zero => simp
    | succ b => simp
  | succ w =>
    rw [Nat.multichoose_eq, Nat.multichoose_eq]
    have e1 : w + 1 + 1 + b - 1 = w + b + 1 := by omega
    have e2 : w + 1 + b - 1 = w + b := by omega
    rw [e1, e2]
    have h := Nat.choose_mul_succ_eq (w + b) b
    have e3 : w + b + 1 - b = w + 1 := by omega
    rw [e3] at h
    linarith

/-- `T r b v w = ∑_{j ≥ r, j ≤ r + b} Nat.multichoose v j * Nat.multichoose w (r + b - j)`: multisets of size `r + b` from
`v` low and `w` high values with at least `r` low elements. -/
def T : ℕ → ℕ → ℕ → ℕ → ℕ
  | r, 0, v, _ => Nat.multichoose v r
  | r, b+1, v, w => Nat.multichoose v r * Nat.multichoose w (b+1) + T (r+1) b v w

theorem T_diff : ∀ (b r v w : ℕ),
    T (r+1) b (v+1) w = T (r+1) b v (w+1) + Nat.multichoose (v+1) r * Nat.multichoose (w+1) b
  | 0, r, v, w => by
    simp only [T, Nat.multichoose_zero_right, mul_one]
    rw [Nat.multichoose_succ_succ]
  | b+1, r, v, w => by
    have ih := T_diff b (r+1) v w
    simp only [T]
    rw [ih, Nat.multichoose_succ_succ v r, Nat.multichoose_succ_succ w b]
    ring

theorem T_zero_left : ∀ (b r w : ℕ), T (r+1) b 0 w = 0
  | 0, r, w => by simp [T]
  | b+1, r, w => by simp [T, T_zero_left b (r+1) w]

theorem T_zero_right : ∀ (b r v : ℕ), T r b v 0 = Nat.multichoose v (r + b)
  | 0, r, v => by simp [T]
  | b+1, r, v => by
    simp only [T, Nat.multichoose_zero_succ, mul_zero, zero_add]
    rw [T_zero_right b (r+1) v]
    congr 1
    omega

def S (a b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | v+1, w => S a b v (w+1) + Nat.multichoose (v+1) a * Nat.multichoose (w+1) b

theorem S_eq_T (a b : ℕ) : ∀ (v w : ℕ), S a b v w = T (a+1) b v w
  | 0, w => by rw [S, T_zero_left]
  | v+1, w => by rw [S, S_eq_T a b v (w+1), T_diff]

theorem S_sum (a b : ℕ) : ∀ (v w : ℕ),
    ∑ i ∈ range v, Nat.multichoose (i+1) a * Nat.multichoose (v + w - i) b = S a b v w
  | 0, w => by simp [S]
  | v+1, w => by
    rw [Finset.sum_range_succ, S, ← S_sum a b v (w+1)]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      congr 2
      omega
    · congr 2
      omega

theorem A_T : ∀ (b r v w : ℕ),
    (v + w + r + b) * T r b v w = (v + w) * T r b v (w+1) + r * Nat.multichoose v r * Nat.multichoose (w+1) b
  | 0, r, v, w => by
    simp only [T, Nat.multichoose_zero_right]
    ring
  | b+1, r, v, w => by
    have ih := A_T b (r+1) v w
    have h1 := abs2 v r
    have h2 := abs2 w b
    have h3 := abs1 w b
    simp only [T]
    rw [Nat.multichoose_succ_succ w b]
    zify at ih h1 h2 h3 ⊢
    linear_combination ih + (Nat.multichoose (w+1) b : ℤ) * h1 + (Nat.multichoose v r : ℤ) * (h2 - h3)

theorem T_expand : ∀ (b r x y : ℕ),
    T r b x y = ∑ j ∈ range (r + b + 1), if r ≤ j then Nat.multichoose x j * Nat.multichoose y (r + b - j) else 0
  | 0, r, x, y => by
    rw [T, Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp
    · intro j hj
      have := Finset.mem_range.mp hj
      rw [if_neg (by omega)]
  | b+1, r, x, y => by
    rw [T, T_expand b (r+1) x y]
    have e : r + 1 + b + 1 = r + (b + 1) + 1 := by omega
    rw [e]
    have key : ∀ j ∈ range (r + (b+1) + 1),
        (if r ≤ j then Nat.multichoose x j * Nat.multichoose y (r + (b+1) - j) else 0) =
        (if j = r then Nat.multichoose x r * Nat.multichoose y (b+1) else 0) +
          (if r + 1 ≤ j then Nat.multichoose x j * Nat.multichoose y (r + 1 + b - j) else 0) := by
      intro j hj
      by_cases h1 : j = r
      · subst h1
        rw [if_pos le_rfl, if_pos rfl, if_neg (by omega), add_zero]
        congr 2
        omega
      · by_cases h2 : r ≤ j
        · rw [if_pos h2, if_neg h1, if_pos (by omega), zero_add]
          congr 2
          omega
        · rw [if_neg h2, if_neg h1, if_neg (by omega)]
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq' ,
      if_pos (Finset.mem_range.mpr (by omega))]

theorem V_sum (a b t : ℕ) :
    ∑ u ∈ range t, Nat.multichoose (u+1) a * Nat.multichoose (t - u) b = Nat.multichoose t (a + b + 1) := by
  have h := S_sum a b t 0
  rw [S_eq_T, T_zero_right] at h
  rw [← show a + 1 + b = a + b + 1 by omega, ← h]
  apply Finset.sum_congr rfl
  intro i _
  simp


theorem step (t m c : ℕ) (N W : ℕ → ℕ)
    (H : ∀ u, u < t → c * N u = ∑ a ∈ range (m+1), W a * Nat.multichoose (u+1) a * Nat.multichoose (t - u) (m - a)) :
    ∀ u, u < t → (t + m + 1) * c * ∑ u' ∈ range (u+1), N u' =
      ∑ a ∈ range (m+2),
        (t * ∑ a' ∈ range a, W a' + a * W (a - 1)) * Nat.multichoose (u+1) a * Nat.multichoose (t - u) (m + 1 - a) := by
  intro u hu
  have h1 : c * ∑ u' ∈ range (u+1), N u' =
      ∑ a ∈ range (m+1), W a * T (a+1) (m - a) (u+1) (t - u - 1) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun u' hu' =>
      H u' (by have := Finset.mem_range.mp hu'; omega)), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [← S_eq_T, ← S_sum a (m - a) (u+1) (t - u - 1), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u' hu'
    have := Finset.mem_range.mp hu'
    rw [show u + 1 + (t - u - 1) - u' = t - u' by omega]
    ring
  have h2 : ∀ a ∈ range (m+1), W a * ((t + m + 1) * T (a+1) (m - a) (u+1) (t - u - 1)) =
      t * (W a * T (a+1) (m - a) (u+1) (t - u)) +
        (a+1) * W a * Nat.multichoose (u+1) (a+1) * Nat.multichoose (t - u) (m - a) := by
    intro a ha
    have ha' := Finset.mem_range.mp ha
    have hA := A_T (m - a) (a+1) (u+1) (t - u - 1)
    rw [show u + 1 + (t - u - 1) + (a + 1) + (m - a) = t + m + 1 by omega,
      show u + 1 + (t - u - 1) = t by omega, show t - u - 1 + 1 = t - u by omega] at hA
    rw [hA]
    ring
  have h3 : ∑ a ∈ range (m+1), W a * T (a+1) (m - a) (u+1) (t - u) =
      ∑ j ∈ range (m+2), (∑ a' ∈ range j, W a') * (Nat.multichoose (u+1) j * Nat.multichoose (t - u) (m + 1 - j)) := by
    have e : ∀ a ∈ range (m+1), W a * T (a+1) (m - a) (u+1) (t - u) =
        ∑ j ∈ range (m+2),
          (if a < j then W a else 0) * (Nat.multichoose (u+1) j * Nat.multichoose (t - u) (m + 1 - j)) := by
      intro a ha
      have ha' := Finset.mem_range.mp ha
      rw [T_expand, show a + 1 + (m - a) + 1 = m + 2 by omega, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : a < j
      · rw [if_pos (by omega : a + 1 ≤ j), if_pos hj,
          show a + 1 + (m - a) - j = m + 1 - j by omega]
      · rw [if_neg (by omega : ¬ a + 1 ≤ j), if_neg hj]
        simp
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [← Finset.sum_mul]
    congr 1
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have h4 : ∑ a ∈ range (m+1), (a+1) * W a * Nat.multichoose (u+1) (a+1) * Nat.multichoose (t - u) (m - a) =
      ∑ a ∈ range (m+2), a * W (a - 1) * Nat.multichoose (u+1) a * Nat.multichoose (t - u) (m + 1 - a) := by
    rw [Finset.sum_range_succ'
      (fun a => a * W (a - 1) * Nat.multichoose (u+1) a * Nat.multichoose (t - u) (m + 1 - a)) (m+1)]
    simp only [zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro a _
    rw [show a + 1 - 1 = a by omega, show m + 1 - (a + 1) = m - a by omega]
  calc (t + m + 1) * c * ∑ u' ∈ range (u+1), N u'
      = (t + m + 1) * (c * ∑ u' ∈ range (u+1), N u') := by ring
    _ = ∑ a ∈ range (m+1), W a * ((t + m + 1) * T (a+1) (m - a) (u+1) (t - u - 1)) := by
        rw [h1, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ = t * ∑ a ∈ range (m+1), W a * T (a+1) (m - a) (u+1) (t - u) +
          ∑ a ∈ range (m+1), (a+1) * W a * Nat.multichoose (u+1) (a+1) * Nat.multichoose (t - u) (m - a) := by
        rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by
        rw [h3, h4, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _
        ring

theorem step' (t m c : ℕ) (N W : ℕ → ℕ)
    (H : ∀ u, u < t → c * N u = ∑ a ∈ range (m+1), W a * Nat.multichoose (u+1) a * Nat.multichoose (t - u) (m - a)) :
    ∀ u, u < t → (t + m + 1) * c * ∑ u' ∈ Ico u t, N u' =
      ∑ a ∈ range (m+2),
        (t * ∑ a' ∈ Ico a (m+1), W a' + (m + 1 - a) * W a) *
          Nat.multichoose (u+1) a * Nat.multichoose (t - u) (m + 1 - a) := by
  intro u hu
  have H' : ∀ v, v < t → c * N (t - 1 - v) =
      ∑ a ∈ range (m+1), W (m - a) * Nat.multichoose (v+1) a * Nat.multichoose (t - v) (m - a) := by
    intro v hv
    rw [H (t - 1 - v) (by omega)]
    conv_lhs => rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro a ha
    have := Finset.mem_range.mp ha
    rw [show m + 1 - 1 - a = m - a by omega, show t - 1 - v + 1 = t - v by omega,
      show t - (t - 1 - v) = v + 1 by omega, show m - (m - a) = a by omega]
    ring
  have key := step t m c (fun v => N (t - 1 - v)) (fun a => W (m - a)) H' (t - 1 - u) (by omega)
  beta_reduce at key
  have eL : ∑ u' ∈ Ico u t, N u' = ∑ u' ∈ range (t - 1 - u + 1), N (t - 1 - u') := by
    rw [Finset.sum_Ico_eq_sum_range, show t - 1 - u + 1 = t - u by omega]
    conv_lhs => rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    congr 1
    omega
  rw [eL, key]
  conv_lhs => rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' := Finset.mem_range.mp ha
  rw [show m + 2 - 1 - a = m + 1 - a by omega, show t - 1 - u + 1 = t - u by omega,
    show t - (t - 1 - u) = u + 1 by omega, show m + 1 - (m + 1 - a) = a by omega]
  have e1 : ∑ a' ∈ range (m + 1 - a), W (m - a') = ∑ a' ∈ Ico a (m+1), W a' := by
    rw [Finset.sum_Ico_eq_sum_range]
    conv_rhs => rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    congr 1
    omega
  have e2 : (m + 1 - a) * W (m - (m + 1 - a - 1)) = (m + 1 - a) * W a := by
    by_cases h : a = m + 1
    · subst h
      simp
    · rw [show m - (m + 1 - a - 1) = a by omega]
  rw [e1, e2]
  ring

/-- Number of pattern-respecting value sequences on positions `0..m` with last value `u`. -/
def NN (t : ℕ) (d : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m+1, u => if d (m+1) = true then ∑ u' ∈ Ico u t, NN t d m u'
              else ∑ u' ∈ range (u+1), NN t d m u'

/-- Weighted number of labellings of positions `0..m` whose current root has `a` labels below. -/
def WW (t : ℕ) (d : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, a => if a = 0 then t else 0
  | m+1, a => if d (m+1) = true then
                t * ∑ a' ∈ Ico a (m+1), WW t d m a' + (m + 1 - a) * WW t d m a
              else t * ∑ a' ∈ range a, WW t d m a' + a * WW t d m (a - 1)

theorem main_id (t : ℕ) (d : ℕ → Bool) : ∀ m u, u < t →
    (m+1).factorial * Nat.multichoose t (m+1) * NN t d m u =
      ∑ a ∈ range (m+1), WW t d m a * Nat.multichoose (u+1) a * Nat.multichoose (t - u) (m - a)
  | 0, u, hu => by
    simp [NN, WW]
  | m+1, u, hu => by
    have H := fun v hv => main_id t d m v hv
    have hc : (m+1+1).factorial * Nat.multichoose t (m+1+1) =
        (t + m + 1) * ((m+1).factorial * Nat.multichoose t (m+1)) := by
      have h := abs2 t (m+1)
      rw [Nat.factorial_succ (m+1)]
      calc (m + 1 + 1) * (m + 1).factorial * Nat.multichoose t (m + 1 + 1)
          = (m + 1).factorial * ((m + 1 + 1) * Nat.multichoose t (m + 1 + 1)) := by ring
        _ = _ := by rw [h]; ring
    by_cases hd : d (m+1) = true
    · have e1 : NN t d (m+1) u = ∑ u' ∈ Ico u t, NN t d m u' := by
        rw [NN, if_pos hd]
      have e2 : ∀ a, WW t d (m+1) a =
          t * ∑ a' ∈ Ico a (m+1), WW t d m a' + (m + 1 - a) * WW t d m a := by
        intro a
        rw [WW, if_pos hd]
      have e3 : ∑ a ∈ range (m+1+1), WW t d (m+1) a * Nat.multichoose (u+1) a * Nat.multichoose (t - u) (m + 1 - a) =
          ∑ a ∈ range (m+2), (t * ∑ a' ∈ Ico a (m+1), WW t d m a' + (m + 1 - a) * WW t d m a) *
            Nat.multichoose (u+1) a * Nat.multichoose (t - u) (m + 1 - a) :=
        Finset.sum_congr rfl (fun a _ => by rw [e2 a])
      rw [e1, hc, e3]
      exact step' t m _ (NN t d m) (WW t d m) H u hu
    · have e1 : NN t d (m+1) u = ∑ u' ∈ range (u+1), NN t d m u' := by
        rw [NN, if_neg hd]
      have e2 : ∀ a, WW t d (m+1) a =
          t * ∑ a' ∈ range a, WW t d m a' + a * WW t d m (a - 1) := by
        intro a
        rw [WW, if_neg hd]
      have e3 : ∑ a ∈ range (m+1+1), WW t d (m+1) a * Nat.multichoose (u+1) a * Nat.multichoose (t - u) (m + 1 - a) =
          ∑ a ∈ range (m+2), (t * ∑ a' ∈ range a, WW t d m a' + a * WW t d m (a - 1)) *
            Nat.multichoose (u+1) a * Nat.multichoose (t - u) (m + 1 - a) :=
        Finset.sum_congr rfl (fun a _ => by rw [e2 a])
      rw [e1, hc, e3]
      exact step t m _ (NN t d m) (WW t d m) H u hu

theorem mc_pos (t m : ℕ) (ht : 0 < t) : 0 < Nat.multichoose t m := by
  rw [Nat.multichoose_eq]
  exact Nat.choose_pos (by omega)

theorem total_id (t : ℕ) (d : ℕ → Bool) (m : ℕ) (ht : 0 < t) :
    (m+1).factorial * ∑ u ∈ range t, NN t d m u = ∑ a ∈ range (m+1), WW t d m a := by
  have h : Nat.multichoose t (m+1) * ((m+1).factorial * ∑ u ∈ range t, NN t d m u) =
      Nat.multichoose t (m+1) * ∑ a ∈ range (m+1), WW t d m a := by
    calc Nat.multichoose t (m+1) * ((m+1).factorial * ∑ u ∈ range t, NN t d m u)
        = ∑ u ∈ range t, (m+1).factorial * Nat.multichoose t (m+1) * NN t d m u := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro u _
          ring
      _ = ∑ u ∈ range t, ∑ a ∈ range (m+1), WW t d m a * Nat.multichoose (u+1) a * Nat.multichoose (t - u) (m - a) :=
          Finset.sum_congr rfl (fun u hu => main_id t d m u (Finset.mem_range.mp hu))
      _ = ∑ a ∈ range (m+1), WW t d m a * ∑ u ∈ range t, Nat.multichoose (u+1) a * Nat.multichoose (t - u) (m - a) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro u _
          ring
      _ = ∑ a ∈ range (m+1), WW t d m a * Nat.multichoose t (m+1) := by
          apply Finset.sum_congr rfl
          intro a ha
          have := Finset.mem_range.mp ha
          rw [V_sum, show a + (m - a) + 1 = m + 1 by omega]
      _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring
  exact Nat.eq_of_mul_eq_mul_left (mc_pos t (m+1) ht) h

/-- The pattern bit: position `i` (zero-indexed) is a descent element. -/
def dbit (D : Finset ℕ) (i : ℕ) : Bool := decide (i + 1 ∈ D)

/-- Pattern-respecting maps on positions `0..m`. -/
def GoodΩ (d : ℕ → Bool) {t : ℕ} (m : ℕ) (f : Fin (m+1) → Fin t) : Prop :=
  ∀ i : Fin m, if d (i.val+1) = true then f i.succ ≤ f i.castSucc else f i.castSucc ≤ f i.succ

theorem ite_iff {p q : Prop} {ip : Decidable p} {iq : Decidable q} (h : p ↔ q) :
    @ite ℕ p ip 1 0 = @ite ℕ q iq 1 0 := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

theorem mono_iff_cover {n t : ℕ} (D : Finset ℕ) (f : Fin n → Fin t) :
    (∀ x y, PLE D x y → f x ≤ f y) ↔ ∀ x y, Cover D x y → f x ≤ f y := by
  constructor
  · intro h x y hxy
    exact h x y (Relation.ReflTransGen.single hxy)
  · intro h x y hxy
    induction hxy with
    | refl => exact le_rfl
    | tail _ hbc ih => exact ih.trans (h _ _ hbc)

theorem cover_iff_good {m t : ℕ} (D : Finset ℕ) (f : Fin (m+1) → Fin t) :
    (∀ x y, Cover D x y → f x ≤ f y) ↔ GoodΩ (dbit D) m f := by
  constructor
  · intro h i
    by_cases hd : dbit D (i.val+1) = true
    · rw [if_pos hd]
      apply h
      right
      refine ⟨by simp, ?_⟩
      unfold IsDescent
      simpa [dbit] using hd
    · rw [if_neg hd]
      apply h
      left
      refine ⟨by simp, ?_⟩
      unfold IsDescent
      simpa [dbit] using hd
  · intro h x y hxy
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hx : x.val < m := by have := y.isLt; omega
      have e1 : x = (⟨x.val, hx⟩ : Fin m).castSucc := Fin.ext rfl
      have e2 : y = (⟨x.val, hx⟩ : Fin m).succ := Fin.ext (by simp [h1])
      have hg := h ⟨x.val, hx⟩
      have hd : ¬ dbit D (x.val + 1) = true := by
        unfold IsDescent at h2
        simp only [dbit, decide_eq_true_eq]
        rw [← h1]
        exact h2
      rw [if_neg hd] at hg
      rwa [← e1, ← e2] at hg
    · have hy : y.val < m := by have := x.isLt; omega
      have e1 : y = (⟨y.val, hy⟩ : Fin m).castSucc := Fin.ext rfl
      have e2 : x = (⟨y.val, hy⟩ : Fin m).succ := Fin.ext (by simp [h1])
      have hg := h ⟨y.val, hy⟩
      have hd : dbit D (y.val + 1) = true := by
        unfold IsDescent at h2
        simp only [dbit, decide_eq_true_eq]
        rw [← h1]
        exact h2
      rw [if_pos hd] at hg
      rwa [← e1, ← e2] at hg

theorem good_snoc (d : ℕ → Bool) {t m : ℕ} (f : Fin (m+1) → Fin t) (v : Fin t) :
    GoodΩ d (m+1) (Fin.snoc f v : Fin (m+2) → Fin t) ↔
      GoodΩ d m f ∧ (if d (m+1) = true then v ≤ f (Fin.last m) else f (Fin.last m) ≤ v) := by
  have key1 : ∀ i : Fin m, (Fin.snoc f v : Fin (m+2) → Fin t) i.castSucc.succ = f i.succ := by
    intro i
    rw [Fin.succ_castSucc, Fin.snoc_castSucc]
  have key2 : ∀ i : Fin m,
      (Fin.snoc f v : Fin (m+2) → Fin t) i.castSucc.castSucc = f i.castSucc := by
    intro i
    rw [Fin.snoc_castSucc]
  have key3 : (Fin.snoc f v : Fin (m+2) → Fin t) (Fin.last m).succ = v := by
    rw [Fin.succ_last, Fin.snoc_last]
  have key4 : (Fin.snoc f v : Fin (m+2) → Fin t) (Fin.last m).castSucc = f (Fin.last m) := by
    rw [Fin.snoc_castSucc]
  unfold GoodΩ
  rw [Fin.forall_fin_succ']
  simp only [key1, key2, key3, key4, Fin.val_castSucc, Fin.val_last]

open Classical in
/-- Number of pattern-respecting maps on positions `0..m` with last value `u`. -/
noncomputable def cntΩ (d : ℕ → Bool) (t m u : ℕ) : ℕ :=
  ∑ f : Fin (m+1) → Fin t, if GoodΩ d m f ∧ (f (Fin.last m)).val = u then 1 else 0

theorem cntΩ_succ (d : ℕ → Bool) (t m u' : ℕ) (hu' : u' < t) :
    cntΩ d t (m+1) u' = ∑ u ∈ range t,
      if (if d (m+1) = true then u' ≤ u else u ≤ u') then cntΩ d t m u else 0 := by
  classical
  have hs : ∀ (v : Fin t) (f : Fin (m+1) → Fin t),
      (Fin.snocEquiv (fun _ : Fin (m+2) => Fin t)) (v, f) =
        (Fin.snoc f v : Fin (m+2) → Fin t) := fun v f => rfl
  have L : cntΩ d t (m+1) u' = ∑ f : Fin (m+1) → Fin t,
      (if GoodΩ d m f ∧ (if d (m+1) = true then u' ≤ (f (Fin.last m)).val
        else (f (Fin.last m)).val ≤ u') then 1 else 0) := by
    unfold cntΩ
    rw [← (Fin.snocEquiv (fun _ : Fin (m+2) => Fin t)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.sum_eq_single (⟨u', hu'⟩ : Fin t)]
    · apply ite_iff
      rw [hs, good_snoc, Fin.snoc_last]
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩
        refine ⟨h1, ?_⟩
        by_cases hd : d (m+1) = true
        · rw [if_pos hd] at h2 ⊢
          exact h2
        · rw [if_neg hd] at h2 ⊢
          exact h2
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, rfl⟩
        by_cases hd : d (m+1) = true
        · rw [if_pos hd] at h2 ⊢
          exact h2
        · rw [if_neg hd] at h2 ⊢
          exact h2
    · intro v _ hv
      rw [hs, Fin.snoc_last, if_neg]
      intro h
      exact hv (Fin.ext h.2)
    · intro h
      exact absurd (Finset.mem_univ _) h
  have R : (∑ u ∈ range t,
      if (if d (m+1) = true then u' ≤ u else u ≤ u') then cntΩ d t m u else 0) =
      ∑ f : Fin (m+1) → Fin t,
      (if GoodΩ d m f ∧ (if d (m+1) = true then u' ≤ (f (Fin.last m)).val
        else (f (Fin.last m)).val ≤ u') then 1 else 0) := by
    unfold cntΩ
    have e : ∀ u ∈ range t,
        (if (if d (m+1) = true then u' ≤ u else u ≤ u') then
          (∑ f : Fin (m+1) → Fin t, if GoodΩ d m f ∧ (f (Fin.last m)).val = u then 1 else 0)
          else 0) =
        ∑ f : Fin (m+1) → Fin t,
          (if (f (Fin.last m)).val = u then
            (if GoodΩ d m f ∧ (if d (m+1) = true then u' ≤ (f (Fin.last m)).val
              else (f (Fin.last m)).val ≤ u') then 1 else 0) else 0) := by
      intro u _
      by_cases hc : (if d (m+1) = true then u' ≤ u else u ≤ u')
      · rw [if_pos hc]
        apply Finset.sum_congr rfl
        intro f _
        by_cases hf : (f (Fin.last m)).val = u
        · rw [if_pos hf]
          apply ite_iff
          rw [hf]
          constructor
          · intro h
            exact ⟨h.1, hc⟩
          · intro h
            exact ⟨h.1, rfl⟩
        · rw [if_neg hf, if_neg (fun h => hf h.2)]
      · rw [if_neg hc]
        symm
        apply Finset.sum_eq_zero
        intro f _
        by_cases hf : (f (Fin.last m)).val = u
        · rw [if_pos hf, if_neg]
          rw [hf]
          exact fun h => hc h.2
        · rw [if_neg hf]
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (f (Fin.last m)).isLt)]
  rw [L, R]

theorem cntΩ_zero (d : ℕ → Bool) (t u : ℕ) (hu : u < t) : cntΩ d t 0 u = 1 := by
  classical
  unfold cntΩ
  rw [Finset.sum_eq_single (fun _ => (⟨u, hu⟩ : Fin t))]
  · rw [if_pos]
    exact ⟨fun i => i.elim0, rfl⟩
  · intro f _ hf
    rw [if_neg]
    intro h
    apply hf
    funext i
    have hi : i = Fin.last 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    rw [hi]
    exact Fin.ext h.2
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem cntΩ_eq (d : ℕ → Bool) (t : ℕ) : ∀ m u, u < t → cntΩ d t m u = NN t d m u
  | 0, u, hu => by rw [cntΩ_zero d t u hu, NN]
  | m+1, u', hu' => by
    rw [cntΩ_succ d t m u' hu', NN]
    by_cases hd : d (m+1) = true
    · simp only [hd, if_true]
      rw [← Finset.sum_filter]
      have e : (range t).filter (fun u => u' ≤ u) = Ico u' t := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [e]
      apply Finset.sum_congr rfl
      intro u hu
      exact cntΩ_eq d t m u (Finset.mem_Ico.mp hu).2
    · have hd' : d (m+1) = false := by simpa using hd
      simp only [hd', Bool.false_eq_true, if_false]
      rw [← Finset.sum_filter]
      have e : (range t).filter (fun u => u ≤ u') = range (u'+1) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [e]
      apply Finset.sum_congr rfl
      intro u hu
      exact cntΩ_eq d t m u (by have := Finset.mem_range.mp hu; omega)

theorem orderPoly_eq {m t : ℕ} (D : Finset ℕ) :
    orderPoly (n := m+1) D t = ∑ u ∈ range t, NN t (dbit D) m u := by
  classical
  unfold orderPoly
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have e : ∀ f : Fin (m+1) → Fin t,
      (if (∀ x y, PLE D x y → f x ≤ f y) then 1 else 0) =
      ∑ u ∈ range t, if GoodΩ (dbit D) m f ∧ (f (Fin.last m)).val = u then 1 else 0 := by
    intro f
    have hiff : (∀ x y, PLE D x y → f x ≤ f y) ↔ GoodΩ (dbit D) m f := by
      rw [mono_iff_cover, cover_iff_good]
    by_cases hg : GoodΩ (dbit D) m f
    · rw [if_pos (hiff.mpr hg)]
      simp only [hg, true_and]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (f (Fin.last m)).isLt)]
    · rw [if_neg (fun h => hg (hiff.mp h))]
      simp only [hg, false_and, if_false, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl (fun f _ => e f), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  exact cntΩ_eq (dbit D) t m u (Finset.mem_range.mp hu)

/-- The join test: position `y` joins the block whose root is `r`. -/
def joinb (d : ℕ → Bool) (s : ℕ → ℕ) (r y : ℕ) : Bool :=
  if d y = true then decide (s r < s y) else decide (s y < s r)

/-- Root of the block of position `i` in the left-to-right scan. -/
def rt (d : ℕ → Bool) (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if joinb d s (rt d s i) (i+1) = true then rt d s i else i+1

/-- Number of blocks among positions `0..i`. -/
def cnt (d : ℕ → Bool) (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => if joinb d s (rt d s i) (i+1) = true then cnt d s i else cnt d s i + 1

theorem joinb_desc (d : ℕ → Bool) (s : ℕ → ℕ) (r y : ℕ) (hd : d y = true) :
    joinb d s r y = true ↔ s r < s y := by
  rw [joinb, if_pos hd, decide_eq_true_eq]

theorem joinb_asc (d : ℕ → Bool) (s : ℕ → ℕ) (r y : ℕ) (hd : d y = false) :
    joinb d s r y = true ↔ s y < s r := by
  have h : ¬ d y = true := by
    rw [hd]
    exact Bool.false_ne_true
  rw [joinb, if_neg h, decide_eq_true_eq]

theorem rt_zero (d : ℕ → Bool) (s : ℕ → ℕ) : rt d s 0 = 0 := by
  rw [rt]

theorem rt_succ_join (d : ℕ → Bool) (s : ℕ → ℕ) (i : ℕ)
    (h : joinb d s (rt d s i) (i+1) = true) : rt d s (i+1) = rt d s i := by
  rw [rt, if_pos h]

theorem rt_succ_new (d : ℕ → Bool) (s : ℕ → ℕ) (i : ℕ)
    (h : ¬ joinb d s (rt d s i) (i+1) = true) : rt d s (i+1) = i+1 := by
  rw [rt, if_neg h]

theorem cnt_zero (d : ℕ → Bool) (s : ℕ → ℕ) : cnt d s 0 = 1 := by
  rw [cnt]

theorem cnt_succ_join (d : ℕ → Bool) (s : ℕ → ℕ) (i : ℕ)
    (h : joinb d s (rt d s i) (i+1) = true) : cnt d s (i+1) = cnt d s i := by
  rw [cnt, if_pos h]

theorem cnt_succ_new (d : ℕ → Bool) (s : ℕ → ℕ) (i : ℕ)
    (h : ¬ joinb d s (rt d s i) (i+1) = true) : cnt d s (i+1) = cnt d s i + 1 := by
  rw [cnt, if_neg h]

theorem rt_le (d : ℕ → Bool) (s : ℕ → ℕ) : ∀ i, rt d s i ≤ i
  | 0 => (rt_zero d s).le
  | i+1 => by
    by_cases h : joinb d s (rt d s i) (i+1) = true
    · rw [rt_succ_join d s i h]
      exact (rt_le d s i).trans (Nat.le_succ i)
    · exact (rt_succ_new d s i h).le

theorem cnt_pos (d : ℕ → Bool) (s : ℕ → ℕ) : ∀ i, 1 ≤ cnt d s i
  | 0 => (cnt_zero d s).ge
  | i+1 => by
    by_cases h : joinb d s (rt d s i) (i+1) = true
    · rw [cnt_succ_join d s i h]
      exact cnt_pos d s i
    · rw [cnt_succ_new d s i h]
      exact Nat.le_add_left 1 _

/-- The labels of a permutation as a function on positions. -/
def lab {m : ℕ} (σ : Equiv.Perm (Fin (m+1))) (i : ℕ) : ℕ :=
  if h : i < m+1 then (σ ⟨i, h⟩).val else 0

theorem lab_val {m : ℕ} (σ : Equiv.Perm (Fin (m+1))) (x : Fin (m+1)) :
    lab σ x.val = (σ x).val := by
  unfold lab
  rw [dif_pos x.isLt]

theorem lab_le {m : ℕ} (σ : Equiv.Perm (Fin (m+1))) (i : ℕ) : lab σ i ≤ m := by
  unfold lab
  by_cases h : i < m+1
  · rw [dif_pos h]
    have := (σ ⟨i, h⟩).isLt
    omega
  · rw [dif_neg h]
    exact Nat.zero_le m

theorem rt_idem (d : ℕ → Bool) (s : ℕ → ℕ) : ∀ i, rt d s (rt d s i) = rt d s i
  | 0 => by
    rw [rt_zero, rt_zero]
  | i+1 => by
    by_cases h : joinb d s (rt d s i) (i+1) = true
    · rw [rt_succ_join d s i h]
      exact rt_idem d s i
    · rw [rt_succ_new d s i h]
      exact rt_succ_new d s i h

theorem rt_interval (d : ℕ → Bool) (s : ℕ → ℕ) :
    ∀ y w, rt d s y ≤ w → w ≤ y → rt d s w = rt d s y
  | 0, w, _, h2 => by
    have hw : w = 0 := by omega
    rw [hw]
  | y+1, w, h1, h2 => by
    by_cases hw : w = y+1
    · rw [hw]
    · by_cases h : joinb d s (rt d s y) (y+1) = true
      · rw [rt_succ_join d s y h] at h1 ⊢
        exact rt_interval d s y w h1 (by omega)
      · rw [rt_succ_new d s y h] at h1
        omega

theorem rt_join (d : ℕ → Bool) (s : ℕ → ℕ) :
    ∀ y, rt d s y ≠ y → joinb d s (rt d s y) y = true
  | 0, h => absurd (rt_zero d s) h
  | y+1, h => by
    by_cases hj : joinb d s (rt d s y) (y+1) = true
    · rw [rt_succ_join d s y hj]
      exact hj
    · exact absurd (rt_succ_new d s y hj) h

theorem run_asc (d : ℕ → Bool) (s : ℕ → ℕ) (y : ℕ) :
    ∀ k, (∀ w, y < w → w ≤ y + k → d w = false) → s (rt d s y) ≤ s (rt d s (y + k))
  | 0, _ => le_rfl
  | k+1, h => by
    have ih := run_asc d s y k (fun w h1 h2 => h w h1 (by omega))
    have hd : d (y + k + 1) = false := h (y + k + 1) (by omega) (by omega)
    have e : y + (k + 1) = y + k + 1 := by omega
    rw [e]
    by_cases hj : joinb d s (rt d s (y + k)) (y + k + 1) = true
    · rw [rt_succ_join d s (y + k) hj]
      exact ih
    · rw [rt_succ_new d s (y + k) hj]
      rw [joinb_asc d s _ _ hd] at hj
      omega

theorem run_desc (d : ℕ → Bool) (s : ℕ → ℕ) (y : ℕ) :
    ∀ k, (∀ w, y < w → w ≤ y + k → d w = true) → s (rt d s (y + k)) ≤ s (rt d s y)
  | 0, _ => le_rfl
  | k+1, h => by
    have ih := run_desc d s y k (fun w h1 h2 => h w h1 (by omega))
    have hd : d (y + k + 1) = true := h (y + k + 1) (by omega) (by omega)
    have e : y + (k + 1) = y + k + 1 := by omega
    rw [e]
    by_cases hj : joinb d s (rt d s (y + k)) (y + k + 1) = true
    · rw [rt_succ_join d s (y + k) hj]
      exact ih
    · rw [rt_succ_new d s (y + k) hj]
      rw [joinb_desc d s _ _ hd] at hj
      omega

theorem cnt_eq (d : ℕ → Bool) (s : ℕ → ℕ) :
    ∀ i, cnt d s i = ((range (i+1)).filter (fun y => rt d s y = y)).card
  | 0 => by
    rw [cnt_zero]
    have h : (range (0+1)).filter (fun y => rt d s y = y) = {0} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, _⟩
        omega
      · intro h
        rw [h]
        exact ⟨by omega, rt_zero d s⟩
    rw [h, Finset.card_singleton]
  | i+1 => by
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hj : joinb d s (rt d s i) (i+1) = true
    · have hne : ¬ rt d s (i+1) = i+1 := by
        rw [rt_succ_join d s i hj]
        have := rt_le d s i
        omega
      rw [cnt_succ_join d s i hj, if_neg hne, cnt_eq d s i]
    · have he : rt d s (i+1) = i+1 := rt_succ_new d s i hj
      rw [cnt_succ_new d s i hj, if_pos he, Finset.card_insert_of_notMem, cnt_eq d s i]
      simp

theorem card_roots (d : ℕ → Bool) (s : ℕ → ℕ) (m : ℕ) :
    (Finset.univ.filter (fun r : Fin (m+1) => rt d s r.val = r.val)).card = cnt d s m := by
  rw [cnt_eq, Finset.card_filter, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if rt d s i = i then 1 else 0) (m+1)

theorem joinb_iff {m : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin (m+1))) (x y : Fin (m+1)) :
    joinb (dbit D) (lab σ) x.val y.val = true ↔
      ((¬ IsDescent D y → σ y < σ x) ∧ (IsDescent D y → σ x < σ y)) := by
  by_cases h : y.val + 1 ∈ D
  · have e : dbit D y.val = true := by
      unfold dbit
      exact decide_eq_true h
    rw [joinb_desc _ _ _ _ e, lab_val, lab_val]
    constructor
    · intro hlt
      exact ⟨fun hn => absurd h hn, fun _ => hlt⟩
    · intro hh
      exact hh.2 h
  · have e : dbit D y.val = false := by
      unfold dbit
      exact decide_eq_false h
    rw [joinb_asc _ _ _ _ e, lab_val, lab_val]
    constructor
    · intro hlt
      exact ⟨fun _ => hlt, fun hd => absurd hd h⟩
    · intro hh
      exact hh.1 h

theorem ple_run {m : ℕ} (D : Finset ℕ) (y z : Fin (m+1)) (h : PLE D y z) :
    (y.val ≤ z.val ∧ ∀ w : ℕ, y.val < w → w ≤ z.val → dbit D w = false) ∨
    (z.val ≤ y.val ∧ ∀ w : ℕ, z.val < w → w ≤ y.val → dbit D w = true) := by
  induction h with
  | refl =>
    left
    exact ⟨le_rfl, fun w h1 h2 => by omega⟩
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hc' : dbit D c.val = false := by
        unfold dbit
        exact decide_eq_false h2
      rcases ih with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · left
        refine ⟨by omega, fun w hw1 hw2 => ?_⟩
        by_cases hw : w = c.val
        · rw [hw]
          exact hc'
        · exact h4 w hw1 (by omega)
      · by_cases hby : b.val = y.val
        · left
          refine ⟨by omega, fun w hw1 hw2 => ?_⟩
          have hw : w = c.val := by omega
          rw [hw]
          exact hc'
        · have h5 := h4 c.val (by omega) (by omega)
          rw [hc'] at h5
          exact absurd h5 (by decide)
    · have hb' : dbit D b.val = true := by
        unfold dbit
        exact decide_eq_true h2
      rcases ih with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · by_cases hby : b.val = y.val
        · right
          refine ⟨by omega, fun w hw1 hw2 => ?_⟩
          have hw : w = b.val := by omega
          rw [hw]
          exact hb'
        · have h5 := h4 b.val (by omega) le_rfl
          rw [hb'] at h5
          exact absurd h5 (by decide)
      · right
        refine ⟨by omega, fun w hw1 hw2 => ?_⟩
        by_cases hw : w = b.val
        · rw [hw]
          exact hb'
        · exact h4 w (by omega) hw2

theorem sync {m : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin (m+1)))
    (Q : Finpartition (Finset.univ : Finset (Fin (m+1)))) (hQ : IsValidBlockPartition D σ Q) :
    ∀ (i : ℕ) (y : Fin (m+1)), y.val = i →
      ∃ x ∈ Q.part y, (∀ w ∈ Q.part y, x ≤ w) ∧ x.val = rt (dbit D) (lab σ) i := by
  intro i
  induction i with
  | zero =>
    intro y hy
    have hB : Q.part y ∈ Q.parts := Q.part_mem.2 (Finset.mem_univ y)
    obtain ⟨_, _, x, hx, hmin, _⟩ := hQ.1 _ hB
    refine ⟨x, hx, hmin, ?_⟩
    have h1 : x ≤ y := hmin y (Q.mem_part (Finset.mem_univ y))
    have h2 : x.val ≤ y.val := h1
    rw [rt_zero]
    omega
  | succ i ih =>
    intro y' hy'
    have hi : i < m + 1 := by
      have := y'.isLt
      omega
    obtain ⟨y, hyv⟩ : ∃ y : Fin (m+1), y.val = i := ⟨⟨i, hi⟩, rfl⟩
    obtain ⟨x, hx, hmin, hxv⟩ := ih y hyv
    have hB : Q.part y ∈ Q.parts := Q.part_mem.2 (Finset.mem_univ y)
    have hC : Q.part y' ∈ Q.parts := Q.part_mem.2 (Finset.mem_univ y')
    have hyB : y ∈ Q.part y := Q.mem_part (Finset.mem_univ y)
    have hy'C : y' ∈ Q.part y' := Q.mem_part (Finset.mem_univ y')
    have hxy0 : x ≤ y := hmin y hyB
    have hxy : x.val ≤ y.val := hxy0
    by_cases hmem : y' ∈ Q.part y
    · have e : Q.part y' = Q.part y := Q.part_eq_of_mem hB hmem
      obtain ⟨_, _, x₁, hx₁, hmin₁, hcond⟩ := hQ.1 _ hB
      have hx₁x : x₁ = x := le_antisymm (hmin₁ x hx) (hmin x₁ hx₁)
      have hne : y' ≠ x₁ := by
        rw [hx₁x]
        intro h
        have h' := congrArg Fin.val h
        omega
      have hc := hcond y' hmem hne
      rw [hx₁x] at hc
      have hj : joinb (dbit D) (lab σ) (rt (dbit D) (lab σ) i) (i+1) = true := by
        have h' := (joinb_iff D σ x y').mpr hc
        rw [hxv, hy'] at h'
        exact h'
      rw [e]
      refine ⟨x, hx, hmin, ?_⟩
      rw [rt_succ_join _ _ i hj]
      exact hxv
    · obtain ⟨_, hconv, x₂, hx₂, hmin₂, _⟩ := hQ.1 _ hC
      have hBC : Q.part y ≠ Q.part y' := by
        intro h
        apply hmem
        rw [h]
        exact hy'C
      have hx₂y' : x₂ = y' := by
        by_contra hne
        have h1 : x₂ ≤ y' := hmin₂ y' hy'C
        have h1' : x₂.val ≤ y'.val := h1
        have h2 : x₂.val ≠ y'.val := fun h => hne (Fin.ext h)
        have h3 : x₂ ≤ y := by
          show x₂.val ≤ y.val
          omega
        have h4 : y ≤ y' := by
          show y.val ≤ y'.val
          omega
        have hyC : y ∈ Q.part y' := hconv x₂ hx₂ y' hy'C y h3 h4
        exact hBC (Q.eq_of_mem_parts hB hC hyB hyC)
      have hminC : ∀ w ∈ Q.part y', y' ≤ w := by
        intro w hw
        rw [← hx₂y']
        exact hmin₂ w hw
      have hj : ¬ joinb (dbit D) (lab σ) (rt (dbit D) (lab σ) i) (i+1) = true := by
        intro hjoin
        have hjoin' : joinb (dbit D) (lab σ) x.val y'.val = true := by
          rw [hxv, hy']
          exact hjoin
        have hc := (joinb_iff D σ x y').mp hjoin'
        have hne : y' ≠ y := by
          intro h
          have h' := congrArg Fin.val h
          omega
        by_cases hdesc : IsDescent D y'
        · have hcov : Cover D y' y := by
            unfold Cover
            exact Or.inr ⟨by omega, hdesc⟩
          have hplt : PLT D y' y := ⟨Relation.ReflTransGen.single hcov, hne⟩
          have hlt := hQ.2 _ hC _ hB (Ne.symm hBC) ⟨y', hy'C, y, hyB, hplt⟩ y' hy'C x hx hminC hmin
          exact lt_asymm hlt (hc.2 hdesc)
        · have hcov : Cover D y y' := by
            unfold Cover
            exact Or.inl ⟨by omega, hdesc⟩
          have hplt : PLT D y y' := ⟨Relation.ReflTransGen.single hcov, Ne.symm hne⟩
          have hlt := hQ.2 _ hB _ hC hBC ⟨y, hyB, y', hy'C, hplt⟩ x hx y' hy'C hmin hminC
          exact lt_asymm hlt (hc.1 hdesc)
      refine ⟨y', hy'C, hminC, ?_⟩
      rw [rt_succ_new _ _ i hj]
      exact hy'

theorem lower {m : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin (m+1)))
    (Q : Finpartition (Finset.univ : Finset (Fin (m+1)))) (hQ : IsValidBlockPartition D σ Q) :
    cnt (dbit D) (lab σ) m ≤ Q.parts.card := by
  rw [← card_roots]
  apply Finset.card_le_card_of_injOn (fun r => Q.part r)
  · intro r _
    exact Finset.mem_coe.mpr (Q.part_mem.2 (Finset.mem_univ r))
  · intro r hr r' hr' he
    have hr1 : rt (dbit D) (lab σ) r.val = r.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
    have hr2 : rt (dbit D) (lab σ) r'.val = r'.val :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hr')).2
    obtain ⟨x, hx, hmin, hxv⟩ := sync D σ Q hQ r.val r rfl
    obtain ⟨x', hx', hmin', hxv'⟩ := sync D σ Q hQ r'.val r' rfl
    have he' : Q.part r = Q.part r' := he
    rw [← he'] at hx' hmin'
    have hxx : x = x' := le_antisymm (hmin x' hx') (hmin' x hx)
    have hxx' : x.val = x'.val := congrArg Fin.val hxx
    apply Fin.ext
    omega

/-- The equivalence relation whose classes are the blocks found by the scan. -/
def scanSetoid {m : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin (m+1))) : Setoid (Fin (m+1)) where
  r a b := rt (dbit D) (lab σ) a.val = rt (dbit D) (lab σ) b.val
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

theorem exists_valid {m : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin (m+1))) :
    ∃ Q : Finpartition (Finset.univ : Finset (Fin (m+1))),
      IsValidBlockPartition D σ Q ∧ Q.parts.card ≤ cnt (dbit D) (lab σ) m := by
  classical
  obtain ⟨Q, hpart⟩ : ∃ Q : Finpartition (Finset.univ : Finset (Fin (m+1))),
      ∀ a b : Fin (m+1), b ∈ Q.part a ↔
        rt (dbit D) (lab σ) a.val = rt (dbit D) (lab σ) b.val :=
    ⟨Finpartition.ofSetoid (scanSetoid D σ), fun a b => Finpartition.mem_part_ofSetoid_iff_rel⟩
  have hroot : ∀ y : Fin (m+1), rt (dbit D) (lab σ) y.val < m + 1 :=
    fun y => lt_of_le_of_lt (rt_le _ _ _) y.isLt
  have hmemB : ∀ B ∈ Q.parts, ∀ y ∈ B, ∀ w : Fin (m+1),
      w ∈ B ↔ rt (dbit D) (lab σ) y.val = rt (dbit D) (lab σ) w.val := by
    intro B hB y hy w
    rw [← Q.part_eq_of_mem hB hy]
    exact hpart y w
  refine ⟨Q, ?_, ?_⟩
  · unfold IsValidBlockPartition
    refine ⟨?_, ?_⟩
    · intro B hB
      obtain ⟨x₀, hx₀⟩ := Q.nonempty_of_mem_parts hB
      have hm := hmemB B hB x₀ hx₀
      unfold IsBlock
      refine ⟨⟨x₀, hx₀⟩, ?_, ⟨rt (dbit D) (lab σ) x₀.val, hroot x₀⟩, ?_, ?_, ?_⟩
      · intro a ha c hc b hab hbc
        have h1 := (hm a).mp ha
        have h2 := (hm c).mp hc
        rw [hm b, h2]
        symm
        apply rt_interval
        · have h3 := rt_le (dbit D) (lab σ) a.val
          have hab' : a.val ≤ b.val := hab
          omega
        · exact hbc
      · rw [hm]
        exact (rt_idem _ _ _).symm
      · intro y hy
        have h1 := (hm y).mp hy
        show rt (dbit D) (lab σ) x₀.val ≤ y.val
        rw [h1]
        exact rt_le _ _ _
      · intro y hy hne
        have h1 := (hm y).mp hy
        have hne' : rt (dbit D) (lab σ) y.val ≠ y.val := by
          intro h
          apply hne
          apply Fin.ext
          show y.val = rt (dbit D) (lab σ) x₀.val
          omega
        have hj := rt_join (dbit D) (lab σ) y.val hne'
        rw [← h1] at hj
        exact (joinb_iff D σ ⟨rt (dbit D) (lab σ) x₀.val, hroot x₀⟩ y).mp hj
    · rintro B hB C hC hBC ⟨y, hy, z, hz, hplt⟩ x hx x' hx' hminx hminx'
      have hmB := hmemB B hB y hy
      have hmC := hmemB C hC z hz
      have hxv : x.val = rt (dbit D) (lab σ) y.val := by
        have h1 := (hmB x).mp hx
        have h2 : (⟨rt (dbit D) (lab σ) y.val, hroot y⟩ : Fin (m+1)) ∈ B := by
          rw [hmB]
          exact (rt_idem _ _ _).symm
        have h3 : x.val ≤ rt (dbit D) (lab σ) y.val := hminx _ h2
        have h4 := rt_le (dbit D) (lab σ) x.val
        omega
      have hxv' : x'.val = rt (dbit D) (lab σ) z.val := by
        have h1 := (hmC x').mp hx'
        have h2 : (⟨rt (dbit D) (lab σ) z.val, hroot z⟩ : Fin (m+1)) ∈ C := by
          rw [hmC]
          exact (rt_idem _ _ _).symm
        have h3 : x'.val ≤ rt (dbit D) (lab σ) z.val := hminx' _ h2
        have h4 := rt_le (dbit D) (lab σ) x'.val
        omega
      have hne : rt (dbit D) (lab σ) y.val ≠ rt (dbit D) (lab σ) z.val := by
        intro h
        exact hBC (Q.eq_of_mem_parts hB hC ((hmB z).mpr h) hz)
      have hle : lab σ (rt (dbit D) (lab σ) y.val) ≤ lab σ (rt (dbit D) (lab σ) z.val) := by
        rcases ple_run D y z hplt.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h3 := run_asc (dbit D) (lab σ) y.val (z.val - y.val)
            (fun w hw1 hw2 => h2 w hw1 (by omega))
          rwa [show y.val + (z.val - y.val) = z.val by omega] at h3
        · have h3 := run_desc (dbit D) (lab σ) z.val (y.val - z.val)
            (fun w hw1 hw2 => h2 w hw1 (by omega))
          rwa [show z.val + (y.val - z.val) = y.val by omega] at h3
      rw [← hxv, ← hxv', lab_val, lab_val] at hle
      have hne2 : σ x ≠ σ x' := by
        intro h
        have h' := σ.injective h
        apply hne
        rw [← hxv, ← hxv', h']
      exact lt_of_le_of_ne (Fin.le_def.mpr hle) hne2
  · rw [← card_roots]
    apply Finset.card_le_card_of_surjOn (fun r => Q.part r)
    intro B hB
    have hB' : B ∈ Q.parts := Finset.mem_coe.mp hB
    obtain ⟨x₀, hx₀⟩ := Q.nonempty_of_mem_parts hB'
    have hm := hmemB B hB' x₀ hx₀
    refine ⟨⟨rt (dbit D) (lab σ) x₀.val, hroot x₀⟩, ?_, ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rt_idem _ _ _⟩)
    · apply Q.part_eq_of_mem hB'
      rw [hm]
      exact (rt_idem _ _ _).symm

theorem bl_eq {m : ℕ} (D : Finset ℕ) (σ : Equiv.Perm (Fin (m+1))) :
    bl D σ = cnt (dbit D) (lab σ) m := by
  obtain ⟨Q, hQ, hc⟩ := exists_valid D σ
  have hmem : Q.parts.card ∈ {k | ∃ Q : Finpartition (Finset.univ : Finset (Fin (m+1))),
      IsValidBlockPartition D σ Q ∧ Q.parts.card = k} := ⟨Q, hQ, rfl⟩
  unfold bl
  apply le_antisymm
  · exact (Nat.sInf_le hmem).trans hc
  · apply le_csInf
    · exact ⟨_, hmem⟩
    · rintro k ⟨Q', hQ', rfl⟩
      exact lower D σ Q' hQ'

/-- Extend a labelling of positions `0..m` by the label `q` at position `m+1`. -/
def extl (m q : ℕ) (s : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < m + 1 then (if s i < q then s i else s i + 1) else if i = m + 1 then q else 0

theorem extl_lt (m q : ℕ) (s : ℕ → ℕ) (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
    extl m q s i < extl m q s j ↔ s i < s j := by
  unfold extl
  rw [if_pos (show i < m + 1 by omega), if_pos (show j < m + 1 by omega)]
  split_ifs <;> omega

theorem extl_old (m q : ℕ) (s : ℕ → ℕ) (i : ℕ) (hi : i ≤ m) :
    extl m q s i = if s i < q then s i else s i + 1 := by
  unfold extl
  rw [if_pos (show i < m + 1 by omega)]

theorem extl_new (m q : ℕ) (s : ℕ → ℕ) : extl m q s (m+1) = q := by
  unfold extl
  rw [if_neg (show ¬ m + 1 < m + 1 by omega), if_pos rfl]

theorem rt_cnt_congr (d : ℕ → Bool) (s s' : ℕ → ℕ) (m : ℕ)
    (h : ∀ i j, i ≤ m → j ≤ m → (s' i < s' j ↔ s i < s j)) :
    ∀ i, i ≤ m → rt d s' i = rt d s i ∧ cnt d s' i = cnt d s i
  | 0, _ => by
    rw [rt_zero, rt_zero, cnt_zero, cnt_zero]
    exact ⟨rfl, rfl⟩
  | i+1, hi => by
    obtain ⟨ih1, ih2⟩ := rt_cnt_congr d s s' m h i (by omega)
    have hr : rt d s i ≤ m := (rt_le d s i).trans (by omega)
    have hj : joinb d s' (rt d s i) (i+1) = true ↔ joinb d s (rt d s i) (i+1) = true := by
      cases hd : d (i+1)
      · rw [joinb_asc d s' _ _ hd, joinb_asc d s _ _ hd]
        exact h _ _ hi hr
      · rw [joinb_desc d s' _ _ hd, joinb_desc d s _ _ hd]
        exact h _ _ hr hi
    by_cases hjs : joinb d s (rt d s i) (i+1) = true
    · have hjs' : joinb d s' (rt d s' i) (i+1) = true := by
        rw [ih1]
        exact hj.mpr hjs
      rw [rt_succ_join d s' i hjs', rt_succ_join d s i hjs, cnt_succ_join d s' i hjs',
        cnt_succ_join d s i hjs]
      exact ⟨ih1, ih2⟩
    · have hjs' : ¬ joinb d s' (rt d s' i) (i+1) = true := by
        rw [ih1]
        exact fun h' => hjs (hj.mp h')
      rw [rt_succ_new d s' i hjs', rt_succ_new d s i hjs, cnt_succ_new d s' i hjs',
        cnt_succ_new d s i hjs, ih2]
      exact ⟨rfl, rfl⟩

theorem rt_extl (d : ℕ → Bool) (m q : ℕ) (s : ℕ → ℕ) (i : ℕ) (hi : i ≤ m) :
    rt d (extl m q s) i = rt d s i :=
  (rt_cnt_congr d s (extl m q s) m (fun i j hi hj => extl_lt m q s i j hi hj) i hi).1

theorem cnt_extl (d : ℕ → Bool) (m q : ℕ) (s : ℕ → ℕ) (i : ℕ) (hi : i ≤ m) :
    cnt d (extl m q s) i = cnt d s i :=
  (rt_cnt_congr d s (extl m q s) m (fun i j hi hj => extl_lt m q s i j hi hj) i hi).2

/-- Weight of a labelling whose current root has label `a`. -/
def wt (d : ℕ → Bool) (t m a : ℕ) (s : ℕ → ℕ) : ℕ :=
  if s (rt d s m) = a then t ^ cnt d s m else 0

theorem wt_extl_asc (d : ℕ → Bool) (t m a q : ℕ) (s : ℕ → ℕ) (hd : d (m+1) = false) :
    wt d t (m+1) a (extl m q s) =
      if q ≤ s (rt d s m) then (if s (rt d s m) + 1 = a then t ^ cnt d s m else 0)
      else (if q = a then t ^ (cnt d s m + 1) else 0) := by
  have hr : rt d s m ≤ m := rt_le d s m
  have e1 : rt d (extl m q s) m = rt d s m := rt_extl d m q s m le_rfl
  have e2 : cnt d (extl m q s) m = cnt d s m := cnt_extl d m q s m le_rfl
  have hj : joinb d (extl m q s) (rt d (extl m q s) m) (m+1) = true ↔ q ≤ s (rt d s m) := by
    rw [joinb_asc d _ _ _ hd, e1, extl_new, extl_old m q s _ hr]
    split_ifs <;> omega
  unfold wt
  by_cases hq : q ≤ s (rt d s m)
  · have hj' := hj.mpr hq
    rw [rt_succ_join d _ m hj', cnt_succ_join d _ m hj', e1, e2, extl_old m q s _ hr,
      if_neg (show ¬ s (rt d s m) < q by omega), if_pos hq]
  · have hj' : ¬ joinb d (extl m q s) (rt d (extl m q s) m) (m+1) = true :=
      fun h => hq (hj.mp h)
    rw [rt_succ_new d _ m hj', cnt_succ_new d _ m hj', e2, extl_new, if_neg hq]

theorem wt_extl_desc (d : ℕ → Bool) (t m a q : ℕ) (s : ℕ → ℕ) (hd : d (m+1) = true) :
    wt d t (m+1) a (extl m q s) =
      if s (rt d s m) < q then (if s (rt d s m) = a then t ^ cnt d s m else 0)
      else (if q = a then t ^ (cnt d s m + 1) else 0) := by
  have hr : rt d s m ≤ m := rt_le d s m
  have e1 : rt d (extl m q s) m = rt d s m := rt_extl d m q s m le_rfl
  have e2 : cnt d (extl m q s) m = cnt d s m := cnt_extl d m q s m le_rfl
  have hj : joinb d (extl m q s) (rt d (extl m q s) m) (m+1) = true ↔ s (rt d s m) < q := by
    rw [joinb_desc d _ _ _ hd, e1, extl_new, extl_old m q s _ hr]
    split_ifs <;> omega
  unfold wt
  by_cases hq : s (rt d s m) < q
  · have hj' := hj.mpr hq
    rw [rt_succ_join d _ m hj', cnt_succ_join d _ m hj', e1, e2, extl_old m q s _ hr,
      if_pos hq, if_pos hq]
  · have hj' : ¬ joinb d (extl m q s) (rt d (extl m q s) m) (m+1) = true :=
      fun h => hq (hj.mp h)
    rw [rt_succ_new d _ m hj', cnt_succ_new d _ m hj', e2, extl_new, if_neg hq]

theorem sum_q_asc (d : ℕ → Bool) (t m a : ℕ) (s : ℕ → ℕ) (hd : d (m+1) = false)
    (hs : s (rt d s m) ≤ m) (ha : a ≤ m+1) :
    ∑ q ∈ range (m+2), wt d t (m+1) a (extl m q s) =
      t * ∑ b ∈ range a, wt d t m b s + a * wt d t m (a - 1) s := by
  rw [Finset.sum_congr rfl (fun q _ => wt_extl_asc d t m a q s hd), Finset.sum_ite]
  have f1 : (range (m+2)).filter (fun q => q ≤ s (rt d s m)) = range (s (rt d s m) + 1) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have f2 : ∑ q ∈ (range (m+2)).filter (fun q => ¬ q ≤ s (rt d s m)),
      (if q = a then t ^ (cnt d s m + 1) else 0) =
      if s (rt d s m) < a then t ^ (cnt d s m + 1) else 0 := by
    rw [Finset.sum_ite_eq']
    by_cases h : s (rt d s m) < a
    · have hm : a ∈ (range (m+2)).filter (fun q => ¬ q ≤ s (rt d s m)) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [if_pos hm, if_pos h]
    · have hm : a ∉ (range (m+2)).filter (fun q => ¬ q ≤ s (rt d s m)) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [if_neg hm, if_neg h]
  have f3 : ∑ b ∈ range a, wt d t m b s = if s (rt d s m) < a then t ^ cnt d s m else 0 := by
    unfold wt
    rw [Finset.sum_ite_eq]
    by_cases h : s (rt d s m) < a
    · rw [if_pos (Finset.mem_range.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (Finset.mem_range.mp h')), if_neg h]
  rw [f1, f2, f3, Finset.sum_const, Finset.card_range, smul_eq_mul]
  unfold wt
  by_cases h1 : s (rt d s m) + 1 = a
  · have h2 : s (rt d s m) = a - 1 := by omega
    have h3 : s (rt d s m) < a := by omega
    rw [if_pos h1, if_pos h3, if_pos h3, if_pos h2, h1]
    ring
  · rw [if_neg h1]
    by_cases h3 : s (rt d s m) < a
    · have h2 : ¬ s (rt d s m) = a - 1 := by omega
      rw [if_pos h3, if_pos h3, if_neg h2]
      ring
    · have h4 : a * (if s (rt d s m) = a - 1 then t ^ cnt d s m else 0) = 0 := by
        by_cases h2 : s (rt d s m) = a - 1
        · have ha0 : a = 0 := by omega
          rw [ha0]
          simp
        · rw [if_neg h2]
          simp
      rw [if_neg h3, if_neg h3, h4]
      simp

theorem sum_q_desc (d : ℕ → Bool) (t m a : ℕ) (s : ℕ → ℕ) (hd : d (m+1) = true)
    (hs : s (rt d s m) ≤ m) (ha : a ≤ m+1) :
    ∑ q ∈ range (m+2), wt d t (m+1) a (extl m q s) =
      t * ∑ b ∈ Ico a (m+1), wt d t m b s + (m + 1 - a) * wt d t m a s := by
  rw [Finset.sum_congr rfl (fun q _ => wt_extl_desc d t m a q s hd), Finset.sum_ite]
  have f1 : (range (m+2)).filter (fun q => s (rt d s m) < q) =
      Ico (s (rt d s m) + 1) (m+2) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  have f2 : ∑ q ∈ (range (m+2)).filter (fun q => ¬ s (rt d s m) < q),
      (if q = a then t ^ (cnt d s m + 1) else 0) =
      if a ≤ s (rt d s m) then t ^ (cnt d s m + 1) else 0 := by
    rw [Finset.sum_ite_eq']
    by_cases h : a ≤ s (rt d s m)
    · have hm : a ∈ (range (m+2)).filter (fun q => ¬ s (rt d s m) < q) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [if_pos hm, if_pos h]
    · have hm : a ∉ (range (m+2)).filter (fun q => ¬ s (rt d s m) < q) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [if_neg hm, if_neg h]
  have f3 : ∑ b ∈ Ico a (m+1), wt d t m b s =
      if a ≤ s (rt d s m) then t ^ cnt d s m else 0 := by
    unfold wt
    rw [Finset.sum_ite_eq]
    by_cases h : a ≤ s (rt d s m)
    · have hm : s (rt d s m) ∈ Ico a (m+1) := by
        simp only [Finset.mem_Ico]
        omega
      rw [if_pos hm, if_pos h]
    · have hm : s (rt d s m) ∉ Ico a (m+1) := by
        simp only [Finset.mem_Ico]
        omega
      rw [if_neg hm, if_neg h]
  rw [f1, f2, f3, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  unfold wt
  by_cases h1 : s (rt d s m) = a
  · have h3 : a ≤ s (rt d s m) := by omega
    rw [if_pos h1, if_pos h3, if_pos h3, h1]
    have e : m + 2 - (a + 1) = m + 1 - a := by omega
    rw [e]
    ring
  · rw [if_neg h1]
    by_cases h3 : a ≤ s (rt d s m)
    · rw [if_pos h3, if_pos h3]
      ring
    · rw [if_neg h3, if_neg h3]
      simp

theorem ins_inj {m : ℕ} (q : Fin (m+2)) (σ : Equiv.Perm (Fin (m+1))) :
    Function.Injective
      (Fin.snoc (α := fun _ => Fin (m+2)) (fun i : Fin (m+1) => q.succAbove (σ i)) q) := by
  intro i j h
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
      exact absurd h.symm (Fin.succAbove_ne q _)
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
      exact absurd h (Fin.succAbove_ne q _)
    | cast j =>
      simp only [Fin.snoc_castSucc] at h
      rw [σ.injective (Fin.succAbove_right_injective h)]

/-- Insert the label `q` at the last position, bumping the labels `≥ q`. -/
noncomputable def ins {m : ℕ} (q : Fin (m+2)) (σ : Equiv.Perm (Fin (m+1))) :
    Equiv.Perm (Fin (m+2)) :=
  Equiv.ofBijective
    (Fin.snoc (α := fun _ => Fin (m+2)) (fun i : Fin (m+1) => q.succAbove (σ i)) q)
    (Finite.injective_iff_bijective.mp (ins_inj q σ))

theorem ins_last {m : ℕ} (q : Fin (m+2)) (σ : Equiv.Perm (Fin (m+1))) :
    ins q σ (Fin.last (m+1)) = q := by
  unfold ins
  rw [Equiv.ofBijective_apply]
  exact Fin.snoc_last _ _

theorem ins_castSucc {m : ℕ} (q : Fin (m+2)) (σ : Equiv.Perm (Fin (m+1))) (i : Fin (m+1)) :
    ins q σ i.castSucc = q.succAbove (σ i) := by
  unfold ins
  rw [Equiv.ofBijective_apply]
  exact Fin.snoc_castSucc _ _ _

theorem ins_pair_bij (m : ℕ) :
    Function.Bijective (fun p : Fin (m+2) × Equiv.Perm (Fin (m+1)) => ins p.1 p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨q, σ⟩ ⟨q', σ'⟩ h
    have h' : ins q σ = ins q' σ' := h
    have hq : q = q' := by
      have h1 := congrArg (fun e : Equiv.Perm (Fin (m+2)) => e (Fin.last (m+1))) h'
      simp only [ins_last] at h1
      exact h1
    subst hq
    have hσ : σ = σ' := by
      apply Equiv.ext
      intro i
      have h1 := congrArg (fun e : Equiv.Perm (Fin (m+2)) => e i.castSucc) h'
      simp only [ins_castSucc] at h1
      exact Fin.succAbove_right_injective h1
    rw [hσ]
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_perm]
    exact (Nat.factorial_succ (m+1)).symm

theorem lab_ins {m : ℕ} (q : Fin (m+2)) (σ : Equiv.Perm (Fin (m+1))) :
    lab (ins q σ) = extl m q.val (lab σ) := by
  funext i
  by_cases h1 : i < m + 1
  · have h2 : i < m + 1 + 1 := by omega
    have e : lab (ins q σ) i = (q.succAbove (σ ⟨i, h1⟩)).val := by
      unfold lab
      rw [dif_pos h2]
      have e' : (⟨i, h2⟩ : Fin (m+1+1)) = (⟨i, h1⟩ : Fin (m+1)).castSucc := rfl
      rw [e', ins_castSucc]
    have e3 : lab σ i = (σ ⟨i, h1⟩).val := lab_val σ ⟨i, h1⟩
    rw [e, extl_old m q.val (lab σ) i (by omega), e3]
    by_cases h3 : (σ ⟨i, h1⟩).castSucc < q
    · have h4 : (σ ⟨i, h1⟩).val < q.val := h3
      rw [Fin.succAbove_of_castSucc_lt q _ h3, if_pos h4]
      rfl
    · have h4 : ¬ (σ ⟨i, h1⟩).val < q.val := h3
      rw [Fin.succAbove_of_le_castSucc q _ (not_lt.mp h3), if_neg h4]
      rfl
  · by_cases h2 : i = m + 1
    · subst h2
      rw [extl_new]
      unfold lab
      rw [dif_pos (show m + 1 < m + 1 + 1 by omega)]
      have e' : (⟨m + 1, by omega⟩ : Fin (m+1+1)) = Fin.last (m+1) := rfl
      rw [e', ins_last]
    · have e : extl m q.val (lab σ) i = 0 := by
        unfold extl
        rw [if_neg h1, if_neg h2]
      rw [e]
      unfold lab
      rw [dif_neg (show ¬ i < m + 1 + 1 by omega)]

theorem sum_perm_succ {m : ℕ} (G : (ℕ → ℕ) → ℕ) :
    ∑ τ : Equiv.Perm (Fin (m+2)), G (lab τ) =
      ∑ σ : Equiv.Perm (Fin (m+1)), ∑ q ∈ range (m+2), G (extl m q (lab σ)) := by
  calc ∑ τ : Equiv.Perm (Fin (m+2)), G (lab τ)
      = ∑ p : Fin (m+2) × Equiv.Perm (Fin (m+1)), G (lab (ins p.1 p.2)) :=
        (Fintype.sum_bijective _ (ins_pair_bij m) _ _ (fun p => rfl)).symm
    _ = ∑ q : Fin (m+2), ∑ σ : Equiv.Perm (Fin (m+1)), G (lab (ins q σ)) :=
        Fintype.sum_prod_type _
    _ = ∑ σ : Equiv.Perm (Fin (m+1)), ∑ q : Fin (m+2), G (lab (ins q σ)) := Finset.sum_comm
    _ = ∑ σ : Equiv.Perm (Fin (m+1)), ∑ q ∈ range (m+2), G (extl m q (lab σ)) := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [← Fin.sum_univ_eq_sum_range (fun q => G (extl m q (lab σ))) (m+2)]
        apply Finset.sum_congr rfl
        intro q _
        rw [lab_ins]

/-- Sum of the weights over all permutations. -/
def F (d : ℕ → Bool) (t m a : ℕ) : ℕ :=
  ∑ σ : Equiv.Perm (Fin (m+1)), wt d t m a (lab σ)

theorem F_zero (d : ℕ → Bool) (t a : ℕ) : F d t 0 a = if a = 0 then t else 0 := by
  unfold F
  have h : ∀ σ : Equiv.Perm (Fin (0+1)), wt d t 0 a (lab σ) = if a = 0 then t else 0 := by
    intro σ
    unfold wt
    have h1 : lab σ 0 = 0 := by
      have h0 := lab_le σ 0
      omega
    rw [rt_zero, h1, cnt_zero, pow_one]
    by_cases h : a = 0
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  rw [Finset.sum_congr rfl (fun σ _ => h σ), Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  simp

theorem F_succ_asc (d : ℕ → Bool) (t m a : ℕ) (hd : d (m+1) = false) (ha : a ≤ m+1) :
    F d t (m+1) a = t * ∑ b ∈ range a, F d t m b + a * F d t m (a - 1) := by
  unfold F
  rw [sum_perm_succ (wt d t (m+1) a),
    Finset.sum_congr rfl (fun σ _ => sum_q_asc d t m a (lab σ) hd (lab_le σ _) ha),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]

theorem F_succ_desc (d : ℕ → Bool) (t m a : ℕ) (hd : d (m+1) = true) (ha : a ≤ m+1) :
    F d t (m+1) a = t * ∑ b ∈ Ico a (m+1), F d t m b + (m + 1 - a) * F d t m a := by
  unfold F
  rw [sum_perm_succ (wt d t (m+1) a),
    Finset.sum_congr rfl (fun σ _ => sum_q_desc d t m a (lab σ) hd (lab_le σ _) ha),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]

theorem F_eq_WW (d : ℕ → Bool) (t : ℕ) : ∀ m a, a ≤ m → F d t m a = WW t d m a
  | 0, a, _ => by
    rw [F_zero, WW]
  | m+1, a, ha => by
    have ih := fun b hb => F_eq_WW d t m b hb
    by_cases hd : d (m+1) = true
    · rw [F_succ_desc d t m a hd ha, WW, if_pos hd]
      congr 1
      · congr 1
        apply Finset.sum_congr rfl
        intro b hb
        exact ih b (by have := Finset.mem_Ico.mp hb; omega)
      · by_cases h : a = m + 1
        · rw [h]
          simp
        · rw [ih a (by omega)]
    · have hd' : d (m+1) = false := by simpa using hd
      rw [F_succ_asc d t m a hd' ha, WW, if_neg hd]
      congr 1
      · congr 1
        apply Finset.sum_congr rfl
        intro b hb
        exact ih b (by have := Finset.mem_range.mp hb; omega)
      · by_cases h : a = 0
        · rw [h]
          simp
        · rw [ih (a - 1) (by omega)]

theorem sum_F (d : ℕ → Bool) (t m : ℕ) :
    ∑ a ∈ range (m+1), F d t m a = ∑ σ : Equiv.Perm (Fin (m+1)), t ^ cnt d (lab σ) m := by
  unfold F
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  unfold wt
  have h : lab σ (rt d (lab σ) m) ∈ range (m+1) := by
    have h0 := lab_le σ (rt d (lab σ) m)
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.sum_ite_eq, if_pos h]

theorem case_succ {m : ℕ} (D : Finset ℕ) (t : ℕ) :
    (m+1).factorial * orderPoly (n := m+1) D t =
      ∑ σ : Equiv.Perm (Fin (m+1)), t ^ bl D σ := by
  have hb : ∑ σ : Equiv.Perm (Fin (m+1)), t ^ bl D σ =
      ∑ σ : Equiv.Perm (Fin (m+1)), t ^ cnt (dbit D) (lab σ) m :=
    Finset.sum_congr rfl (fun σ _ => by rw [bl_eq D σ])
  rw [hb, orderPoly_eq]
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    rw [Finset.range_zero, Finset.sum_empty, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro σ _
    have hc := cnt_pos (dbit D) (lab σ) m
    exact zero_pow (by omega)
  · rw [total_id t (dbit D) m ht, ← sum_F]
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := Finset.mem_range.mp ha
    exact (F_eq_WW (dbit D) t m a (by omega)).symm

theorem case_zero (D : Finset ℕ) (t : ℕ) :
    (0 : ℕ).factorial * orderPoly (n := 0) D t = ∑ σ : Equiv.Perm (Fin 0), t ^ bl D σ := by
  have h1 : orderPoly (n := 0) D t = 1 := by
    unfold orderPoly
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext (funext fun x => x.elim0)⟩,
      ⟨⟨fun x => x.elim0, fun x => x.elim0⟩⟩⟩
  have h2 : ∀ σ : Equiv.Perm (Fin 0), bl D σ = 0 := by
    intro σ
    have hmem : 0 ∈ {k | ∃ Q : Finpartition (Finset.univ : Finset (Fin 0)),
        IsValidBlockPartition D σ Q ∧ Q.parts.card = k} := by
      refine ⟨⊥, And.intro ?_ ?_, ?_⟩
      · intro B hB
        obtain ⟨x, _⟩ :=
          (⊥ : Finpartition (Finset.univ : Finset (Fin 0))).nonempty_of_mem_parts hB
        exact x.elim0
      · intro B hB
        obtain ⟨x, _⟩ :=
          (⊥ : Finpartition (Finset.univ : Finset (Fin 0))).nonempty_of_mem_parts hB
        exact x.elim0
      · rw [Finpartition.card_bot]
        rfl
    exact Nat.le_zero.mp (Nat.sInf_le hmem)
  have h3 : ∑ σ : Equiv.Perm (Fin 0), t ^ bl D σ = ∑ σ : Equiv.Perm (Fin 0), 1 :=
    Finset.sum_congr rfl (fun σ _ => by rw [h2 σ, pow_zero])
  rw [h1, h3]
  simp [Fintype.card_perm]

end Fence

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_11225.main := by
  intro n D _ t
  cases n with
  | zero => exact Fence.case_zero D t
  | succ m => exact Fence.case_succ D t
