import OMAStatements.S_oeis_a279561
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Proof of OEIS A279561

We prove that for every `n : ℕ`, the number `a n` of length `n` inversion sequences avoiding
101, 102, 201 and 210 equals the number `b n` of length `n` inversion sequences avoiding 021
and 120.

## Proof outline
1. Weakly increasing inversion sequences of length `n` are counted by `catalan n`. More generally,
   the number `wInc L d` of weakly increasing sequences `f : Fin L → ℕ` with `f t ≤ d + t` has
   generating function `C ^ (d + 1)` in `PowerSeries ℚ`, where `C` is the Catalan series
   satisfying `C = 1 + X * C ^ 2`.
2. Every sequence in `a n` is either weakly increasing or has a unique first descent at some
   `j ∈ {2, ..., n - 1}` followed by a constant tail. Using the ballot formula for weakly
   increasing inversion sequences by last entry, we obtain
   `a n = catalan n + ∑ j ∈ Icc 1 (n - 2), (2 * (j + 1)).choose (j - 1)`.
3. Every sequence in `b n` is either weakly increasing or has a unique last zero `r ∈ {2, ..., n - 1}`
   preceded by a positive entry; all positive entries before `r` share a common value `v ∈ {1, ..., r - 1}`,
   and the suffix after `r` is weakly increasing with values at least `v`. This gives
   `b n = catalan n + ∑ r ∈ Icc 2 (n - 1), ∑ s ∈ Icc 1 (r - 1), (2 ^ s - 1) * wInc (n - 1 - r) (s + 1)`.
4. Passing to `PowerSeries ℚ`, both `A_diff` and `B_diff` satisfy
   `(1 - X) * (1 - 2 * X * C) * (1 - X * C) * F = X ^ 3 * C ^ 3`.
   Since the multiplier has constant term `1` and is therefore a unit, `A_diff = B_diff`,
   hence `a n = b n` for all `n`.
-/

namespace OMA.P_oeis_a279561

open OMA.S_oeis_a279561
open Finset PowerSeries

/-! ### Section 1: Weakly increasing sequences and ballot numbers -/

/-- Weakly increasing sequences `f : Fin L → ℕ` satisfying `f t ≤ d + t`. -/
def wIncSet (L d : ℕ) : Finset (Fin L → ℕ) :=
  (Fintype.piFinset fun t : Fin L => Finset.range (d + t.val + 1)).filter Monotone

/-- Number of weakly increasing sequences `f : Fin L → ℕ` with `f t ≤ d + t`. -/
def wInc (L d : ℕ) : ℕ := (wIncSet L d).card

lemma mem_wIncSet {L d : ℕ} {f : Fin L → ℕ} :
    f ∈ wIncSet L d ↔ (∀ t : Fin L, f t ≤ d + t.val) ∧ Monotone f := by
  simp only [wIncSet, mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]

lemma wIncSet_zero_eq (n : ℕ) :
    wIncSet n 0 = (invSeq n).filter Monotone := by
  ext e
  simp [wIncSet, invSeq]

lemma wInc_zero (d : ℕ) : wInc 0 d = 1 := by
  have h : wIncSet 0 d = {Fin.elim0} := by
    ext f
    simp only [mem_wIncSet, mem_singleton]
    constructor
    · intro _; ext i; exact i.elim0
    · intro hf; refine ⟨fun i => i.elim0, fun i => i.elim0⟩
  simp [wInc, h]

lemma wInc_succ (L d : ℕ) :
    wInc (L + 1) d = ∑ x ∈ Finset.range (d + 1), wInc L (d + 1 - x) := by
  unfold wInc
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g : Fin (L + 1) → ℕ => g 0)
    (t := Finset.range (d + 1))]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [mem_range, Nat.lt_succ_iff] at hx
    refine Finset.card_bij (fun f _ => fun t : Fin L => f t.succ - x) ?_ ?_ ?_
    · intro f hf
      rw [mem_filter, mem_wIncSet] at hf
      obtain ⟨⟨hbd, hmon⟩, h0⟩ := hf
      rw [mem_wIncSet]
      refine ⟨fun t => ?_, fun t₁ t₂ ht => Nat.sub_le_sub_right (hmon (Fin.succ_le_succ_iff.mpr ht)) x⟩
      have h1 := hbd t.succ
      simp only [Fin.val_succ] at h1
      omega
    · intro f₁ hf₁ f₂ hf₂ heq
      rw [mem_filter, mem_wIncSet] at hf₁ hf₂
      ext i
      refine Fin.cases ?_ (fun t => ?_) i
      · rw [hf₁.2, hf₂.2]
      · have h1 : x ≤ f₁ t.succ := by rw [← hf₁.2]; exact hf₁.1.2 (Fin.zero_le _)
        have h2 : x ≤ f₂ t.succ := by rw [← hf₂.2]; exact hf₂.1.2 (Fin.zero_le _)
        have ht : f₁ t.succ - x = f₂ t.succ - x := congr_fun heq t
        omega
    · intro g hg
      rw [mem_wIncSet] at hg
      refine ⟨Fin.cons x (fun t : Fin L => g t + x), ?_, ?_⟩
      · rw [mem_filter, mem_wIncSet]
        refine ⟨⟨fun i => ?_, ?_⟩, rfl⟩
        · refine Fin.cases ?_ (fun t => ?_) i
          · simp; omega
          · simp only [Fin.cons_succ, Fin.val_succ]
            have := hg.1 t
            omega
        · intro i j
          refine Fin.cases (fun _ => ?_) (fun t₁ => ?_) i
          · refine Fin.cases (le_refl _) (fun t₂ => by simp) j
          · refine Fin.cases (fun h => absurd h (by simp)) (fun t₂ h => ?_) j
            simp only [Fin.cons_succ]
            exact Nat.add_le_add_right (hg.2 (Fin.succ_le_succ_iff.mp h)) x
      · ext t
        simp
  · intro f hf
    rw [Finset.mem_coe, mem_wIncSet] at hf
    rw [Finset.mem_coe, mem_range, Nat.lt_succ_iff]
    simpa using hf.1 0

lemma wInc_succ_zero (L : ℕ) : wInc (L + 1) 0 = wInc L 1 := by
  rw [wInc_succ]
  simp

lemma wInc_succ_sub (L d : ℕ) : wInc (L + 1) (d + 1) = wInc L (d + 2) + wInc (L + 1) d := by
  rw [wInc_succ L (d + 1), Finset.sum_range_succ']
  simp only [Nat.sub_zero, add_comm (wInc L (d + 2))]
  congr 1
  rw [wInc_succ L d]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  omega

/-- Weakly increasing inversion sequences of length `j + 1` ending in `m`. -/
def dpEndSet (j m : ℕ) : Finset (Fin (j + 1) → ℕ) :=
  (invSeq (j + 1)).filter fun e => Monotone e ∧ e (Fin.last j) = m

def dpEnd (j m : ℕ) : ℕ := (dpEndSet j m).card

lemma mem_dpEndSet {j m : ℕ} {e : Fin (j + 1) → ℕ} :
    e ∈ dpEndSet j m ↔ (∀ i : Fin (j + 1), e i ≤ i.val) ∧ Monotone e ∧ e (Fin.last j) = m := by
  simp only [dpEndSet, invSeq, mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]

lemma dpEnd_eq_zero_of_gt {j m : ℕ} (hm : j < m) : dpEnd j m = 0 := by
  unfold dpEnd
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_dpEndSet] at he
  have h1 := he.1 (Fin.last j)
  rw [he.2.2, Fin.val_last] at h1
  omega

lemma dpEnd_zero_zero : dpEnd 0 0 = 1 := by
  have h : dpEndSet 0 0 = {fun _ => 0} := by
    ext e
    simp only [mem_dpEndSet, mem_singleton]
    constructor
    · intro he; ext i; fin_cases i; exact he.2.2
    · rintro rfl; refine ⟨fun _ => Nat.zero_le _, monotone_const, rfl⟩
  simp [dpEnd, h]

lemma dpEnd_succ (j m : ℕ) (hm : m ≤ j + 1) :
    dpEnd (j + 1) m = ∑ u ∈ Finset.range (m + 1), dpEnd j u := by
  unfold dpEnd
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun e : Fin (j + 2) → ℕ => e (Fin.castSucc (Fin.last j)))
    (t := Finset.range (m + 1))]
  · refine Finset.sum_congr rfl fun u hu => ?_
    rw [mem_range, Nat.lt_succ_iff] at hu
    refine Finset.card_bij (fun e _ => fun i : Fin (j + 1) => e i.castSucc) ?_ ?_ ?_
    · intro e he
      rw [mem_filter, mem_dpEndSet] at he
      rw [mem_dpEndSet]
      exact ⟨fun i => he.1.1 i.castSucc, fun a b hab => he.1.2.1 (Fin.castSucc_le_castSucc_iff.mpr hab), he.2⟩
    · intro e₁ he₁ e₂ he₂ heq
      rw [mem_filter, mem_dpEndSet] at he₁ he₂
      ext i
      refine Fin.lastCases ?_ (fun k => congr_fun heq k) i
      rw [he₁.1.2.2, he₂.1.2.2]
    · intro f hf
      rw [mem_dpEndSet] at hf
      refine ⟨Fin.snoc f m, ?_, ?_⟩
      · rw [mem_filter, mem_dpEndSet]
        refine ⟨⟨fun i => ?_, ?_, by simp⟩, by simp [hf.2.2]⟩
        · refine Fin.lastCases ?_ (fun k => ?_) i
          · simpa using hm
          · simpa using hf.1 k
        · intro a b
          refine Fin.lastCases (fun _ => ?_) (fun k => ?_) b
          · refine Fin.lastCases (le_refl _) (fun k' => ?_) a
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact le_trans (hf.2.1 (Fin.le_last k')) (by rw [hf.2.2]; exact hu)
          · refine Fin.lastCases (fun h => absurd h (by simp [Fin.le_iff_val_le_val]; omega))
              (fun k' h => ?_) a
            simp only [Fin.snoc_castSucc]
            exact hf.2.1 (Fin.castSucc_le_castSucc_iff.mp h)
      · ext k
        simp
  · intro e he
    rw [Finset.mem_coe, mem_dpEndSet] at he
    rw [Finset.mem_coe, mem_range, Nat.lt_succ_iff]
    rw [← he.2.2]
    exact he.2.1 (Fin.le_last _)

lemma dpEnd_zero_right (j : ℕ) : dpEnd j 0 = 1 := by
  induction j with
  | zero => exact dpEnd_zero_zero
  | succ j ih =>
    rw [dpEnd_succ j 0 (Nat.zero_le _)]
    simpa using ih

lemma sum_choose_add (a M : ℕ) :
    ∑ u ∈ Finset.range (M + 1), (a + u).choose u = (a + M + 1).choose M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : a + (M + 1) + 1 = (a + M + 1) + 1 := by omega
    have h2 : a + (M + 1) = a + M + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (a + M + 1) M]

lemma dpEnd_ballot (j m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ j) :
    (dpEnd j m : ℤ) = ((j + m).choose m : ℤ) - ((j + m).choose (m - 1) : ℤ) := by
  induction j generalizing m with
  | zero => omega
  | succ j ih =>
    by_cases hmj : m = j + 1
    · subst hmj
      rw [dpEnd_succ j (j + 1) (le_refl _), Finset.sum_range_succ, dpEnd_eq_zero_of_gt (Nat.lt_succ_self j),
        add_zero, ← dpEnd_succ j j (Nat.le_succ j)]
      by_cases hj : j = 0
      · subst hj; simp [dpEnd_zero_right]
      · have h1 := ih j (by omega) (le_refl j)
        rw [dpEnd_succ j j (Nat.le_succ j)]
        -- Wait: we already had `∑ u ∈ range (j + 1), dpEnd j u = dpEnd (j + 1) j`
        -- Let us just compute `∑ u ∈ range (j + 1), dpEnd j u` directly via `ih`!
        have hsum : (∑ u ∈ Finset.range (j + 1), (dpEnd j u : ℤ)) =
            ((2 * j + 1).choose j : ℤ) - ((2 * j + 1).choose (j - 1) : ℤ) := by
          rw [Finset.sum_range_succ', dpEnd_zero_right]
          have hsub : ∑ x ∈ Finset.range j, (dpEnd j (x + 1) : ℤ) =
              ∑ x ∈ Finset.range j, (((j + (x + 1)).choose (x + 1) : ℤ) - ((j + (x + 1)).choose x : ℤ)) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [mem_range] at hx
            simpa using ih (x + 1) (by omega) (by omega)
          rw [hsub, Finset.sum_sub_distrib]
          have hs1 : (∑ x ∈ Finset.range j, ((j + (x + 1)).choose (x + 1) : ℤ)) + 1 =
              ((2 * j + 1).choose j : ℤ) := by
            have := sum_choose_add j j
            rw [Finset.sum_range_succ'] at this
            simp only [add_zero, Nat.choose_zero_right] at this
            have h2 : j + j + 1 = 2 * j + 1 := by omega
            rw [h2] at this
            exact_mod_cast this
          have hs2 : ∑ x ∈ Finset.range j, ((j + (x + 1)).choose x : ℤ) =
              ((2 * j + 1).choose (j - 1) : ℤ) := by
            obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
            have := sum_choose_add (j' + 2) j'
            have h2 : j' + 2 + j' + 1 = 2 * (j' + 1) + 1 := by omega
            rw [h2] at this
            have h3 : ∑ x ∈ Finset.range (j' + 1), (j' + 1 + (x + 1)).choose x =
                ∑ x ∈ Finset.range (j' + 1), (j' + 2 + x).choose x :=
              Finset.sum_congr rfl fun x _ => by congr 1; omega
            rw [← h3] at this
            exact_mod_cast this
          push_cast
          linarith
        have hstep : ((j + 1 + (j + 1)).choose (j + 1) : ℤ) - ((j + 1 + (j + 1)).choose j : ℤ) =
            ((2 * j + 1).choose j : ℤ) - ((2 * j + 1).choose (j - 1) : ℤ) := by
          have ha : j + 1 + (j + 1) = (2 * j + 1) + 1 := by omega
          rw [ha, Nat.choose_succ_succ (2 * j + 1) j]
          have hb : (2 * j + 1).choose (j + 1) = (2 * j + 1).choose j := by
            rw [← Nat.choose_symm (by omega : j ≤ 2 * j + 1)]
            congr 1; omega
          have hc : ((2 * j + 1) + 1).choose j = (2 * j + 1).choose j + (2 * j + 1).choose (j - 1) := by
            obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
            rw [Nat.choose_succ_succ]; simp [add_comm]
          rw [hb, hc]
          push_cast
          ring
        rw [Nat.cast_sum, hsum, ← hstep]
        rfl
    · have hmj' : m ≤ j := by omega
      rw [dpEnd_succ j m (by omega), Nat.cast_sum, Finset.sum_range_succ', dpEnd_zero_right]
      have hsub : ∑ x ∈ Finset.range m, (dpEnd j (x + 1) : ℤ) =
          ∑ x ∈ Finset.range m, (((j + (x + 1)).choose (x + 1) : ℤ) - ((j + (x + 1)).choose x : ℤ)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [mem_range] at hx
        simpa using ih (x + 1) (by omega) (by omega)
      rw [hsub, Finset.sum_sub_distrib]
      have hs1 : (∑ x ∈ Finset.range m, ((j + (x + 1)).choose (x + 1) : ℤ)) + 1 =
          ((j + 1 + m).choose m : ℤ) := by
        have := sum_choose_add j m
        rw [Finset.sum_range_succ'] at this
        simp only [add_zero, Nat.choose_zero_right] at this
        have h2 : j + m + 1 = j + 1 + m := by omega
        rw [h2] at this
        exact_mod_cast this
      have hs2 : ∑ x ∈ Finset.range m, ((j + (x + 1)).choose x : ℤ) =
          ((j + 1 + m).choose (m - 1) : ℤ) := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        have := sum_choose_add (j + 1) m'
        have h2 : j + 1 + m' + 1 = j + 1 + (m' + 1) := by omega
        rw [h2] at this
        have h3 : ∑ x ∈ Finset.range (m' + 1), (j + (x + 1)).choose x =
            ∑ x ∈ Finset.range (m' + 1), (j + 1 + x).choose x :=
          Finset.sum_congr rfl fun x _ => by congr 1; omega
        rw [← h3] at this
        exact_mod_cast this
      push_cast
      linarith

lemma wInc_zero_eq_catalan (n : ℕ) : wInc n 0 = catalan n := by
  rcases n with _ | j
  · simp [wInc_zero]
  · have hpart : wInc (j + 1) 0 = ∑ m ∈ Finset.range (j + 1), dpEnd j m := by
      rw [wInc, wIncSet_zero_eq]
      rw [Finset.card_eq_sum_card_fiberwise (f := fun e : Fin (j + 1) → ℕ => e (Fin.last j))
        (t := Finset.range (j + 1))]
      · refine Finset.sum_congr rfl fun m _ => ?_
        unfold dpEnd dpEndSet
        congr 1
        ext e
        simp [and_assoc]
      · intro e he
        rw [Finset.mem_coe, mem_filter] at he
        have h1 := he.1
        simp only [invSeq, Fintype.mem_piFinset, mem_range] at h1
        rw [Finset.mem_coe, mem_range]
        simpa using h1 (Fin.last j)
    rw [hpart, ← dpEnd_succ j j (Nat.le_succ j)]
    rcases j with _ | j'
    · simp [dpEnd_zero_right]
    · have hbal := dpEnd_ballot (j' + 2) (j' + 1) (by omega) (by omega)
      have hcat : catalan (j' + 2) * (j' + 3) = (2 * (j' + 2)).choose (j' + 2) := by
        rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
        exact Nat.div_mul_cancel (Nat.succ_dvd_centralBinom (j' + 2))
      have hmul : ((j' + 3 : ℕ) : ℤ) * (dpEnd (j' + 2) (j' + 1) : ℤ) =
          ((2 * (j' + 2)).choose (j' + 2) : ℤ) := by
        rw [hbal]
        have h1 : j' + 2 + (j' + 1) = 2 * j' + 3 := by omega
        rw [h1]
        have h2 : (2 * j' + 3).choose (j' + 1) * (j' + 1) =
            (2 * j' + 3).choose j' * (j' + 3) := by
          have := Nat.choose_succ_right_eq (2 * j' + 3) j'
          have hsub : 2 * j' + 3 - j' = j' + 3 := by omega
          rw [hsub] at this
          exact this
        have h3 : (2 * (j' + 2)).choose (j' + 2) = 2 * (2 * j' + 3).choose (j' + 1) := by
          have ha : 2 * (j' + 2) = (2 * j' + 3) + 1 := by omega
          rw [ha, Nat.choose_succ_succ (2 * j' + 3) (j' + 1)]
          have hb : (2 * j' + 3).choose (j' + 2) = (2 * j' + 3).choose (j' + 1) := by
            rw [← Nat.choose_symm (by omega : j' + 1 ≤ 2 * j' + 3)]
            congr 1; omega
          rw [hb]; ring
        rw [h3]
        have h2z : (((2 * j' + 3).choose (j' + 1) : ℤ) * ((j' + 1 : ℕ) : ℤ)) =
            (((2 * j' + 3).choose j' : ℤ) * ((j' + 3 : ℕ) : ℤ)) := by exact_mod_cast h2
        push_cast at h2z ⊢
        linarith
      have hcatz : ((j' + 3 : ℕ) : ℤ) * (catalan (j' + 2) : ℤ) =
          ((2 * (j' + 2)).choose (j' + 2) : ℤ) := by
        have := congr_arg (Int.ofNat) hcat
        push_cast at this ⊢
        linarith
      have heq : (dpEnd (j' + 2) (j' + 1) : ℤ) = (catalan (j' + 2) : ℤ) := by
        have hpos : ((j' + 3 : ℕ) : ℤ) ≠ 0 := by positivity
        exact mul_left_cancel₀ hpos (hmul.trans hcatz.symm)
      exact_mod_cast heq

/-! ### Section 2: Exact formula for `a n` -/

/-- Telescoping closed form for `∑ m ∈ Icc 1 M, m * dpEnd j m`. -/
lemma sum_mul_dpEnd_partial (j M : ℕ) (hM : M ≤ j) :
    (∑ m ∈ Finset.Icc 1 M, (m : ℤ) * (dpEnd j m : ℤ)) =
      if M = 0 then 0
      else if M = 1 then (j : ℤ) * ((j + 1).choose 0 : ℤ)
      else (j : ℤ) * ((j + M + 1).choose (M - 1) : ℤ) -
           ((j + 2 : ℕ) : ℤ) * ((j + M + 1).choose (M - 2) : ℤ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsum : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsum, Finset.sum_insert (by simp), ih (by omega)]
    rw [dpEnd_ballot j (M + 1) (by omega) hM]
    rcases M with _ | M'
    · simp only [zero_add, ↓reduceIte, add_zero, Nat.sub_self, Nat.choose_zero_right,
        Nat.choose_one_right, Nat.cast_one, Nat.cast_add, mul_one, one_mul, one_ne_zero]
      ring
    · rcases M' with _ | M''
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          show 1 + 1 = 2 from rfl, show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl,
          Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
        have hc2 : 2 * (j + 2).choose 2 = (j + 2) * (j + 1) := by
          have := Nat.choose_succ_right_eq (j + 2) 1
          simp only [Nat.choose_one_right] at this
          have hs : j + 2 - 1 = j + 1 := by omega
          rw [hs] at this
          linarith
        have hc2z : (2 : ℤ) * ((j + 2).choose 2 : ℤ) = ((j : ℤ) + 2) * ((j : ℤ) + 1) := by
          exact_mod_cast hc2
        push_cast
        linarith
      · set K := M'' + 2 with hK
        have hK2 : 2 ≤ K := by omega
        simp only [show K + 1 ≠ 0 by omega, show K + 1 ≠ 1 by omega, show K ≠ 0 by omega,
          show K ≠ 1 by omega, ↓reduceIte]
        have h1 : (j + (K + 1) + 1).choose K = (j + K + 1).choose K + (j + K + 1).choose (K - 1) := by
          have ha : j + (K + 1) + 1 = (j + K + 1) + 1 := by omega
          rw [ha]
          obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
          rw [hk', Nat.choose_succ_succ]; simp [add_comm]
        have h2 : (j + (K + 1) + 1).choose (K - 1) =
            (j + K + 1).choose (K - 1) + (j + K + 1).choose (K - 2) := by
          have ha : j + (K + 1) + 1 = (j + K + 1) + 1 := by omega
          rw [ha]
          obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K - 1 ≠ 0)
          have hb : K - 2 = k' := by omega
          rw [hk', hb, Nat.choose_succ_succ]; simp [add_comm]
        have h3 : (j + K + 1).choose (K + 1) * (K + 1) = (j + K + 1).choose K * (j + 1) := by
          have := Nat.choose_succ_right_eq (j + K + 1) K
          have hs : j + K + 1 - K = j + 1 := by omega
          rw [hs] at this; exact this
        have h4 : (j + K + 1).choose K * K = (j + K + 1).choose (K - 1) * (j + 2) := by
          obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
          have := Nat.choose_succ_right_eq (j + K + 1) k'
          have hs : j + K + 1 - k' = j + 2 := by omega
          have hk1 : k' + 1 = K := by omega
          have hk'' : K - 1 = k' := by omega
          rw [hs, hk1, ← hk''] at this; exact this
        have h1z : ((j + (K + 1) + 1).choose K : ℤ) =
            ((j + K + 1).choose K : ℤ) + ((j + K + 1).choose (K - 1) : ℤ) := by exact_mod_cast h1
        have h2z : ((j + (K + 1) + 1).choose (K - 1) : ℤ) =
            ((j + K + 1).choose (K - 1) : ℤ) + ((j + K + 1).choose (K - 2) : ℤ) := by exact_mod_cast h2
        have h3z : ((j + K + 1).choose (K + 1) : ℤ) * ((K + 1 : ℕ) : ℤ) =
            ((j + K + 1).choose K : ℤ) * ((j + 1 : ℕ) : ℤ) := by exact_mod_cast h3
        have h4z : ((j + K + 1).choose K : ℤ) * (K : ℤ) =
            ((j + K + 1).choose (K - 1) : ℤ) * ((j + 2 : ℕ) : ℤ) := by exact_mod_cast h4
        have ha1 : j + (K + 1) = j + K + 1 := by omega
        have ha2 : K + 1 - 1 = K := by omega
        have ha3 : K + 1 - 2 = K - 1 := by omega
        rw [ha2, ha3, h1z, h2z, ha1]
        push_cast at h3z h4z ⊢
        linarith

lemma sum_mul_dpEnd (j : ℕ) (hj : 1 ≤ j) :
    ∑ m ∈ Finset.Icc 1 j, m * dpEnd j m = (2 * (j + 1)).choose (j - 1) := by
  have hz : (∑ m ∈ Finset.Icc 1 j, (m : ℤ) * (dpEnd j m : ℤ)) =
      ((2 * (j + 1)).choose (j - 1) : ℤ) := by
    rw [sum_mul_dpEnd_partial j j (le_refl j)]
    rcases j with _ | j'
    · omega
    · rcases j' with _ | j''
      · simp
      · set K := j'' + 2
        simp only [show K ≠ 0 by omega, show K ≠ 1 by omega, ↓reduceIte]
        have h1 : (2 * (K + 1)).choose (K - 1) =
            (2 * K + 1).choose (K - 1) + (2 * K + 1).choose (K - 2) := by
          have ha : 2 * (K + 1) = (2 * K + 1) + 1 := by omega
          rw [ha]
          obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K - 1 ≠ 0)
          have hb : K - 2 = k' := by omega
          rw [hk', hb, Nat.choose_succ_succ]; simp [add_comm]
        have h2 : (2 * K + 1).choose (K - 1) * (K - 1) =
            (2 * K + 1).choose (K - 2) * (K + 3) := by
          obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K - 1 ≠ 0)
          have := Nat.choose_succ_right_eq (2 * K + 1) k'
          have hs : 2 * K + 1 - k' = K + 3 := by omega
          have hk1 : k' + 1 = K - 1 := by omega
          have hb : K - 2 = k' := by omega
          rw [hs, hk1, ← hb] at this; exact this
        have h1z : ((2 * (K + 1)).choose (K - 1) : ℤ) =
            ((2 * K + 1).choose (K - 1) : ℤ) + ((2 * K + 1).choose (K - 2) : ℤ) := by exact_mod_cast h1
        have h2z : ((2 * K + 1).choose (K - 1) : ℤ) * ((K - 1 : ℕ) : ℤ) =
            ((2 * K + 1).choose (K - 2) : ℤ) * ((K + 3 : ℕ) : ℤ) := by exact_mod_cast h2
        have hK1 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by
          have : 1 ≤ K := by omega
          omega
        have ha : K + K + 1 = 2 * K + 1 := by omega
        rw [ha, h1z]
        rw [hK1] at h2z
        push_cast at h2z ⊢
        linarith
  exact_mod_cast hz

/-- Inversion sequences counted by `a n`. -/
def aSet (n : ℕ) : Finset (Fin n → ℕ) :=
  (invSeq n).filter fun e => ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ e j < e i ∧ e j ≠ e k

lemma a_eq_formula (n : ℕ) :
    a n = catalan n + ∑ j ∈ Finset.Icc 1 (n - 2), (2 * (j + 1)).choose (j - 1) := by
  have ha_def : a n = (aSet n).card := rfl
  rw [ha_def, ← Finset.card_filter_add_card_filter_not (p := Monotone)]
  have hmon : (aSet n).filter Monotone = wIncSet n 0 := by
    ext e
    simp only [aSet, wIncSet_zero_eq, mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      rintro ⟨i, j, _, hij, _, hlt, _⟩
      exact absurd hlt (not_lt.mpr (h2 (le_of_lt hij)))
  rw [hmon, ← wInc, wInc_zero_eq_catalan]
  congr 1
  -- Biject non-monotone elements of `aSet n` with triples `(j, e_prefix, c)`
  -- where `j ∈ Icc 1 (n - 2)`, `m ∈ Icc 1 j`, `e_prefix ∈ dpEndSet j m`, `c ∈ range m`.
  have hsum_eq :
      ∑ j ∈ Finset.Icc 1 (n - 2), (2 * (j + 1)).choose (j - 1) =
        ∑ j ∈ Finset.Icc 1 (n - 2), ∑ m ∈ Finset.Icc 1 j, m * dpEnd j m := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mem_Icc] at hj
    exact (sum_mul_dpEnd j hj.1).symm
  rw [hsum_eq]
  -- Define the sigma finset of parameters
  let S := (Finset.Icc 1 (n - 2)).sigma fun j =>
    (Finset.Icc 1 j).sigma fun m =>
      dpEndSet j m ×ˢ Finset.range m
  have hScard : S.card = ∑ j ∈ Finset.Icc 1 (n - 2), ∑ m ∈ Finset.Icc 1 j, m * dpEnd j m := by
    simp only [S, Finset.card_sigma, Finset.card_product, Finset.card_range, dpEnd]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [← hScard]
  symm
  refine Finset.card_bij
    (fun x _ =>
      fun i : Fin n => if hi : i.val ≤ x.1 then x.2.2.1 ⟨i.val, Nat.lt_succ_of_le hi⟩ else x.2.2.2)
    ?_ ?_ ?_
  · rintro ⟨j, ⟨m, ⟨f, c⟩⟩⟩ hmem
    simp only [S, mem_sigma, mem_Icc, mem_product, mem_dpEndSet, mem_range] at hmem
    obtain ⟨⟨hj1, hj2⟩, ⟨hm1, hmj⟩, ⟨hfbd, hfmon, hflast⟩, hcm⟩ := hmem
    rw [mem_filter, aSet, mem_filter]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [invSeq, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]
      intro i
      split_ifs with hi
      · exact hfbd ⟨i.val, Nat.lt_succ_of_le hi⟩
      · omega
    · rintro ⟨i, p, k, hip, hpk, hlt, hne⟩
      by_cases hp : p.val ≤ j
      · have hi : i.val ≤ j := le_trans (le_of_lt hip) hp
        simp only [hp, hi, ↓reduceDIte] at hlt
        exact absurd hlt (not_lt.mpr (hfmon (show (⟨i.val, Nat.lt_succ_of_le hi⟩ : Fin (j + 1)) ≤ ⟨p.val, Nat.lt_succ_of_le hp⟩ from le_of_lt hip)))
      · have hk : ¬ k.val ≤ j := by omega
        simp only [hp, hk, ↓reduceDIte] at hne
        exact hne rfl
    · intro hmon
      have hj_lt : j + 1 < n := by omega
      have hle := hmon (show (⟨j, by omega⟩ : Fin n) ≤ ⟨j + 1, hj_lt⟩ by simp [Fin.le_iff_val_le_val])
      simp only [le_refl, ↓reduceDIte, show ¬ (j + 1 ≤ j) by omega] at hle
      have : f ⟨j, Nat.lt_succ_self j⟩ = m := hflast
      omega
  · rintro ⟨j₁, ⟨m₁, ⟨f₁, c₁⟩⟩⟩ h₁ ⟨j₂, ⟨m₂, ⟨f₂, c₂⟩⟩⟩ h₂ heq
    simp only [S, mem_sigma, mem_Icc, mem_product, mem_dpEndSet, mem_range] at h₁ h₂
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hv1 := congr_fun heq ⟨j₁, by omega⟩
        have hv2 := congr_fun heq ⟨j₁ + 1, by omega⟩
        simp only [le_refl, ↓reduceDIte, show ¬ (j₁ + 1 ≤ j₁) by omega,
          show j₁ ≤ j₂ by omega, show j₁ + 1 ≤ j₂ by omega] at hv1 hv2
        have hmon2 := h₂.2.2.1.2.1 (show (⟨j₁, by omega⟩ : Fin (j₂ + 1)) ≤ ⟨j₁ + 1, by omega⟩ by simp [Fin.le_iff_val_le_val])
        have hfl1 : f₁ ⟨j₁, Nat.lt_succ_self j₁⟩ = m₁ := h₁.2.2.1.2.2
        omega
      · have hv1 := congr_fun heq ⟨j₂, by omega⟩
        have hv2 := congr_fun heq ⟨j₂ + 1, by omega⟩
        simp only [le_refl, ↓reduceDIte, show ¬ (j₂ + 1 ≤ j₂) by omega,
          show j₂ ≤ j₁ by omega, show j₂ + 1 ≤ j₁ by omega] at hv1 hv2
        have hmon1 := h₁.2.2.1.2.1 (show (⟨j₂, by omega⟩ : Fin (j₁ + 1)) ≤ ⟨j₂ + 1, by omega⟩ by simp [Fin.le_iff_val_le_val])
        have hfl2 : f₂ ⟨j₂, Nat.lt_succ_self j₂⟩ = m₂ := h₂.2.2.1.2.2
        omega
    subst hj_eq
    have hc_eq : c₁ = c₂ := by
      have hv := congr_fun heq ⟨j₁ + 1, by omega⟩
      simp only [show ¬ (j₁ + 1 ≤ j₁) by omega, ↓reduceDIte] at hv
      exact hv
    have hf_eq : f₁ = f₂ := by
      ext i
      have hv := congr_fun heq ⟨i.val, by omega⟩
      simp only [show i.val ≤ j₁ from Nat.lt_succ_iff.mp i.isLt, ↓reduceDIte] at hv
      exact hv
    have hm_eq : m₁ = m₂ := by
      rw [← h₁.2.2.1.2.2, ← h₂.2.2.1.2.2, hf_eq]
    subst hm_eq hf_eq hc_eq
    rfl
  · intro e he
    rw [mem_filter, aSet, mem_filter] at he
    obtain ⟨⟨he_inv, he_avoid⟩, he_nmon⟩ := he
    simp only [invSeq, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff] at he_inv
    -- Find the smallest index `p : Fin n` with a descent `∃ i < p, e p < e i`
    have hex : ∃ p : Fin n, ∃ i : Fin n, i < p ∧ e p < e i := by
      by_contra h
      push Not at h
      exact he_nmon fun i j hij => by
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_refl _
        · exact h j i hlt
    let D := Finset.univ.filter fun p : Fin n => ∃ i : Fin n, i < p ∧ e p < e i
    have hDne : D.Nonempty := by
      obtain ⟨p, hp⟩ := hex
      exact ⟨p, mem_filter.mpr ⟨mem_univ p, hp⟩⟩
    let p := D.min' hDne
    have hp_mem : p ∈ D := Finset.min'_mem D hDne
    rw [mem_filter] at hp_mem
    obtain ⟨i₀, hi₀p, hi₀_lt⟩ := hp_mem.2
    have hp_pos : 2 ≤ p.val := by
      by_contra hlt
      have hp1 : p.val = 1 := by omega
      have hi0 : i₀.val = 0 := by omega
      have he0 : e i₀ = 0 := Nat.eq_zero_of_le_zero (by simpa [hi0] using he_inv i₀)
      omega
    let j := p.val - 1
    have hj_eq : j + 1 = p.val := by omega
    have hmon_pref : ∀ a b : Fin n, a ≤ b → b.val ≤ j → e a ≤ e b := by
      intro a b hab hbj
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_refl _
      · by_contra hgt
        push Not at hgt
        have hbD : b ∈ D := mem_filter.mpr ⟨mem_univ b, a, hlt, hgt⟩
        have hmin := Finset.min'_le D b hbD
        change p ≤ b at hmin
        have : p.val ≤ b.val := hmin
        omega
    have hj_lt_n : j < n := by omega
    let m := e ⟨j, hj_lt_n⟩
    let c := e p
    have hcm : c < m := by
      have h1 : e i₀ ≤ e ⟨j, hj_lt_n⟩ :=
        hmon_pref i₀ ⟨j, hj_lt_n⟩ (show i₀.val ≤ j by omega) (le_refl j)
      omega
    have hconst : ∀ k : Fin n, p ≤ k → e k = c := by
      intro k hpk
      rcases eq_or_lt_of_le hpk with rfl | hlt
      · rfl
      · by_contra hne
        exact he_avoid ⟨⟨j, hj_lt_n⟩, p, k, show (⟨j, hj_lt_n⟩ : Fin n) < p by simp [Fin.lt_def]; omega, hlt, hcm, Ne.symm hne⟩
    let f : Fin (j + 1) → ℕ := fun t => e ⟨t.val, by omega⟩
    refine ⟨⟨j, ⟨m, ⟨f, c⟩⟩⟩, ?_, ?_⟩
    · simp only [S, mem_sigma, mem_Icc, mem_product, mem_dpEndSet, mem_range]
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by simpa [m] using he_inv ⟨j, hj_lt_n⟩⟩,
        ⟨fun t => he_inv ⟨t.val, by omega⟩,
         fun a b hab => hmon_pref ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab (Nat.lt_succ_iff.mp b.isLt),
         rfl⟩, hcm⟩
    · ext i
      dsimp only
      split_ifs with hi
      · rfl
      · exact (hconst i (show p.val ≤ i.val by omega)).symm

/-! ### Section 3: Exact formula for `b n` -/

/-- Inversion sequences counted by `b n`. -/
def bSet (n : ℕ) : Finset (Fin n → ℕ) :=
  (invSeq n).filter fun e => ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ e i < e j ∧ e k < e j ∧ e i ≠ e k

/-- In any sequence in `bSet n`, every descent drops all the way to `0`. -/
lemma bSet_descent_eq_zero {n : ℕ} {e : Fin n → ℕ} (he : e ∈ bSet n)
    {j k : Fin n} (hjk : j < k) (hlt : e k < e j) : e k = 0 := by
  rw [bSet, mem_filter] at he
  obtain ⟨hinv, havoid⟩ := he
  simp only [invSeq, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff] at hinv
  have h0_lt : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have he0 : e ⟨0, h0_lt⟩ = 0 := Nat.eq_zero_of_le_zero (hinv ⟨0, h0_lt⟩)
  have hj_pos : (⟨0, h0_lt⟩ : Fin n) < j := by
    by_contra hle
    have hj0 : j = ⟨0, h0_lt⟩ := le_antisymm (not_lt.mp hle) (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    rw [hj0, he0] at hlt
    omega
  by_contra hne
  exact havoid ⟨⟨0, h0_lt⟩, j, k, hj_pos, hjk, by omega, hlt, by omega⟩

lemma b_eq_formula (n : ℕ) :
    b n = catalan n + ∑ r ∈ Finset.Icc 2 (n - 1), ∑ s ∈ Finset.Icc 1 (r - 1),
      (2 ^ s - 1) * wInc (n - 1 - r) (s + 1) := by
  have hb_def : b n = (bSet n).card := rfl
  rw [hb_def, ← Finset.card_filter_add_card_filter_not (p := Monotone)]
  have hmon : (bSet n).filter Monotone = wIncSet n 0 := by
    ext e
    simp only [bSet, wIncSet_zero_eq, mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      rintro ⟨_, j, k, _, hjk, _, hlt, _⟩
      exact absurd hlt (not_lt.mpr (h2 (le_of_lt hjk)))
  rw [hmon, ← wInc, wInc_zero_eq_catalan]
  congr 1
  -- Reindex `s = r - v` (`v ∈ Icc 1 (r - 1)`)
  have hreindex :
      ∑ r ∈ Finset.Icc 2 (n - 1), ∑ s ∈ Finset.Icc 1 (r - 1), (2 ^ s - 1) * wInc (n - 1 - r) (s + 1) =
        ∑ r ∈ Finset.Icc 2 (n - 1), ∑ v ∈ Finset.Icc 1 (r - 1),
          (2 ^ (r - v) - 1) * wInc (n - 1 - r) (r + 1 - v) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [mem_Icc] at hr
    refine Finset.sum_bij (fun s _ => r - s) ?_ ?_ ?_ ?_
    · intro s hs; rw [mem_Icc] at hs ⊢; omega
    · intro s₁ hs₁ s₂ hs₂ heq; rw [mem_Icc] at hs₁ hs₂; omega
    · intro v hv; rw [mem_Icc] at hv; exact ⟨r - v, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro s hs; rw [mem_Icc] at hs
      have h1 : r - (r - s) = s := by omega
      have h2 : r + 1 - (r - s) = s + 1 := by omega
      rw [h1, h2]
  rw [hreindex]
  -- Parameter sigma finset: `(r, v, T, g)` where `T` is a nonempty subset of `Fin (r - v)`
  -- and `g ∈ wIncSet (n - 1 - r) (r + 1 - v)`.
  let P := (Finset.Icc 2 (n - 1)).sigma fun r =>
    (Finset.Icc 1 (r - 1)).sigma fun v =>
      ((Finset.univ : Finset (Finset (Fin (r - v)))).filter Finset.Nonempty) ×ˢ
        wIncSet (n - 1 - r) (r + 1 - v)
  have hPcard : P.card =
      ∑ r ∈ Finset.Icc 2 (n - 1), ∑ v ∈ Finset.Icc 1 (r - 1),
        (2 ^ (r - v) - 1) * wInc (n - 1 - r) (r + 1 - v) := by
    simp only [P, Finset.card_sigma, Finset.card_product, wInc]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun v _ => ?_
    congr 1
    have hfilt : (Finset.univ : Finset (Finset (Fin (r - v)))).filter Finset.Nonempty =
        Finset.univ.erase ∅ := by
      ext T
      simp [Finset.nonempty_iff_ne_empty]
    rw [hfilt, Finset.card_erase_of_mem (mem_univ ∅), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  rw [← hPcard]
  symm
  refine Finset.card_bij
    (fun x _ =>
      fun i : Fin n =>
        if h1 : i.val < x.2.1 then 0
        else if h2 : i.val < x.1 then if (⟨i.val - x.2.1, by omega⟩ : Fin (x.1 - x.2.1)) ∈ x.2.2.1 then x.2.1 else 0
        else if h3 : i.val = x.1 then 0
        else x.2.2.2 ⟨i.val - (x.1 + 1), by omega⟩ + x.2.1)
    ?_ ?_ ?_
  · rintro ⟨r, ⟨v, ⟨T, g⟩⟩⟩ hmem
    simp only [P, mem_sigma, mem_Icc, mem_product, mem_filter, mem_univ, true_and, mem_wIncSet] at hmem
    obtain ⟨⟨hr2, hrn⟩, ⟨hv1, hvr⟩, hTne, ⟨hgbd, hgmon⟩⟩ := hmem
    rw [mem_filter, bSet, mem_filter]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [invSeq, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]
      intro i
      split_ifs with h1 h2 h3 h4
      · exact Nat.zero_le _
      · omega
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · have := hgbd ⟨i.val - (r + 1), by omega⟩
        dsimp at this
        omega
    · rintro ⟨i, j, k, hij, hjk, hlt1, hlt2, hne⟩
      dsimp only at hlt1 hlt2 hne
      -- Show `j.val < r`
      have hjr : j.val < r := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with hjeq | hjgt
        · simp only [show ¬ j.val < v by omega, hjeq, lt_irrefl, ↓reduceDIte] at hlt1
          omega
        · have hkgt : r < k.val := lt_trans hjgt hjk
          simp only [show ¬ j.val < v by omega, show ¬ j.val < r by omega, show j.val ≠ r by omega,
            show ¬ k.val < v by omega, show ¬ k.val < r by omega, show k.val ≠ r by omega,
            ↓reduceDIte] at hlt2
          have hle := hgmon (show (⟨j.val - (r + 1), by omega⟩ : Fin (n - 1 - r)) ≤
            ⟨k.val - (r + 1), by omega⟩ by simp [Fin.le_iff_val_le_val]; omega)
          omega
      -- Since `j.val < r` and `e j > e i ≥ 0`, we must have `e j = v`
      have hej : (if h1 : j.val < v then 0
          else if h2 : j.val < r then if (⟨j.val - v, by omega⟩ : Fin (r - v)) ∈ T then v else 0
          else if h3 : j.val = r then 0
          else g ⟨j.val - (r + 1), by omega⟩ + v) = v := by
        split_ifs at hlt1 ⊢ <;> omega
      -- Now `e i < v` with `i < j < r` forces `e i = 0`
      have hei : (if h1 : i.val < v then 0
          else if h2 : i.val < r then if (⟨i.val - v, by omega⟩ : Fin (r - v)) ∈ T then v else 0
          else if h3 : i.val = r then 0
          else g ⟨i.val - (r + 1), by omega⟩ + v) = 0 := by
        have hir : i.val < r := lt_trans hij hjr
        rw [hej] at hlt1
        split_ifs at hlt1 ⊢ <;> omega
      -- And `e k < v` forces `k ≤ r` and `e k = 0`
      have hek : (if h1 : k.val < v then 0
          else if h2 : k.val < r then if (⟨k.val - v, by omega⟩ : Fin (r - v)) ∈ T then v else 0
          else if h3 : k.val = r then 0
          else g ⟨k.val - (r + 1), by omega⟩ + v) = 0 := by
        rw [hej] at hlt2
        split_ifs at hlt2 ⊢ <;> omega
      exact hne (hei.trans hek.symm)
    · intro hmon
      obtain ⟨t, ht⟩ := hTne
      have hle := hmon (show (⟨v + t.val, by omega⟩ : Fin n) ≤ ⟨r, by omega⟩ by
        simp [Fin.le_iff_val_le_val]; omega)
      simp only [show ¬ (v + t.val < v) by omega, show v + t.val < r by omega,
        show ¬ (r < v) by omega, show ¬ (r < r) by omega, ↓reduceDIte] at hle
      have hmemT : (⟨v + t.val - v, by omega⟩ : Fin (r - v)) ∈ T := by
        convert ht using 1; ext; dsimp; omega
      simp only [hmemT, ↓reduceIte] at hle
      omega
  · rintro ⟨r₁, ⟨v₁, ⟨T₁, g₁⟩⟩⟩ h₁ ⟨r₂, ⟨v₂, ⟨T₂, g₂⟩⟩⟩ h₂ heq
    simp only [P, mem_sigma, mem_Icc, mem_product, mem_filter, mem_univ, true_and, mem_wIncSet] at h₁ h₂
    obtain ⟨⟨hr₁2, hr₁n⟩, ⟨hv₁1, hv₁r⟩, hT₁ne, _⟩ := h₁
    obtain ⟨⟨hr₂2, hr₂n⟩, ⟨hv₂1, hv₂r⟩, hT₂ne, _⟩ := h₂
    have hr_eq : r₁ = r₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hv := congr_fun heq ⟨r₂, by omega⟩
        simp only [show ¬ r₂ < v₁ by omega, show ¬ r₂ < r₁ by omega, show r₂ ≠ r₁ by omega,
          show ¬ r₂ < v₂ by omega, show ¬ r₂ < r₂ by omega, ↓reduceDIte] at hv
        omega
      · have hv := congr_fun heq ⟨r₁, by omega⟩
        simp only [show ¬ r₁ < v₁ by omega, show ¬ r₁ < r₁ by omega,
          show ¬ r₁ < v₂ by omega, show ¬ r₁ < r₂ by omega, show r₁ ≠ r₂ by omega,
          ↓reduceDIte] at hv
        omega
    subst hr_eq
    have hv_eq : v₁ = v₂ := by
      obtain ⟨t₁, ht₁⟩ := hT₁ne
      have hv := congr_fun heq ⟨v₁ + t₁.val, by omega⟩
      simp only [show ¬ v₁ + t₁.val < v₁ by omega, show v₁ + t₁.val < r₁ by omega, ↓reduceDIte] at hv
      have hmemT : (⟨v₁ + t₁.val - v₁, by omega⟩ : Fin (r₁ - v₁)) ∈ T₁ := by
        convert ht₁ using 1; ext; dsimp; omega
      simp only [hmemT, ↓reduceIte] at hv
      split_ifs at hv <;> omega
    subst hv_eq
    have hT_eq : T₁ = T₂ := by
      ext t
      have hv := congr_fun heq ⟨v₁ + t.val, by omega⟩
      simp only [show ¬ v₁ + t.val < v₁ by omega, show v₁ + t.val < r₁ by omega, ↓reduceDIte] at hv
      have heqt : (⟨v₁ + t.val - v₁, by omega⟩ : Fin (r₁ - v₁)) = t := by ext; dsimp; omega
      rw [heqt] at hv
      by_cases h1 : t ∈ T₁ <;> by_cases h2 : t ∈ T₂ <;> simp [h1, h2] at hv ⊢ <;> omega
    have hg_eq : g₁ = g₂ := by
      ext t
      have hv := congr_fun heq ⟨r₁ + 1 + t.val, by omega⟩
      simp only [show ¬ r₁ + 1 + t.val < v₁ by omega, show ¬ r₁ + 1 + t.val < r₁ by omega,
        show r₁ + 1 + t.val ≠ r₁ by omega, ↓reduceDIte] at hv
      have heqt : (⟨r₁ + 1 + t.val - (r₁ + 1), by omega⟩ : Fin (n - 1 - r₁)) = t := by
        ext; dsimp; omega
      rw [heqt] at hv
      omega
    subst hT_eq hg_eq
    rfl
  · intro e he
    rw [mem_filter] at he
    obtain ⟨he_b, he_nmon⟩ := he
    have he_b' := he_b
    rw [bSet, mem_filter] at he_b'
    obtain ⟨he_inv, he_avoid⟩ := he_b'
    simp only [invSeq, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff] at he_inv
    -- Find the largest index `r : Fin n` with `e r = 0` and `∃ p < r, 0 < e p`
    let Z := Finset.univ.filter fun r : Fin n => e r = 0 ∧ ∃ p : Fin n, p < r ∧ 0 < e p
    have hZne : Z.Nonempty := by
      have hex : ∃ j k : Fin n, j < k ∧ e k < e j := by
        by_contra h
        push Not at h
        exact he_nmon fun i j hij => by
          rcases eq_or_lt_of_le hij with rfl | hlt
          · exact le_refl _
          · exact h i j hlt
      obtain ⟨j, k, hjk, hlt⟩ := hex
      have hk0 : e k = 0 := bSet_descent_eq_zero he_b hjk hlt
      exact ⟨k, mem_filter.mpr ⟨mem_univ k, hk0, j, hjk, by omega⟩⟩
    let rFin := Z.max' hZne
    have hr_mem : rFin ∈ Z := Finset.max'_mem Z hZne
    rw [mem_filter] at hr_mem
    obtain ⟨her0, p₀, hp₀r, hp₀_pos⟩ := hr_mem.2
    have hr_ge2 : 2 ≤ rFin.val := by
      have h1 := he_inv p₀
      have h2 : p₀.val < rFin.val := hp₀r
      omega
    let v := e p₀
    -- Every positive entry before `rFin` equals `v`
    have hall_v : ∀ q : Fin n, q < rFin → 0 < e q → e q = v := by
      intro q hqr hqpos
      by_contra hne
      rcases lt_or_gt_of_ne (show p₀ ≠ q by rintro rfl; exact hne rfl) with hpq | hqp
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := bSet_descent_eq_zero he_b hpq hlt
          omega
        · exact he_avoid ⟨p₀, q, rFin, hpq, hqr, hgt, by omega, by omega⟩
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact he_avoid ⟨q, p₀, rFin, hqp, hp₀r, hlt, by omega, by omega⟩
        · have := bSet_descent_eq_zero he_b hqp hgt
          omega
    -- Every entry after `rFin` is at least `v`
    have hsuf_ge : ∀ k : Fin n, rFin < k → v ≤ e k := by
      intro k hrk
      by_contra hlt
      push Not at hlt
      have hk0 : e k = 0 := bSet_descent_eq_zero he_b (lt_trans hp₀r hrk) hlt
      have hkZ : k ∈ Z := mem_filter.mpr ⟨mem_univ k, hk0, p₀, lt_trans hp₀r hrk, hp₀_pos⟩
      have hle := Finset.le_max' Z k hkZ
      exact absurd hle (not_le.mpr hrk)
    -- Suffix after `rFin` is weakly increasing
    have hsuf_mon : ∀ j k : Fin n, rFin < j → j ≤ k → e j ≤ e k := by
      intro j k hrj hjk
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · exact le_refl _
      · by_contra hgt
        push Not at hgt
        have hk0 : e k = 0 := bSet_descent_eq_zero he_b hlt hgt
        have := hsuf_ge k (lt_trans hrj hlt)
        omega
    have hv_le : v ≤ rFin.val - 1 := by
      have h1 := he_inv p₀
      have h2 : p₀.val < rFin.val := hp₀r
      omega
    let r := rFin.val
    let T : Finset (Fin (r - v)) := Finset.univ.filter fun t => e ⟨v + t.val, by omega⟩ = v
    let g : Fin (n - 1 - r) → ℕ := fun t => e ⟨r + 1 + t.val, by omega⟩ - v
    refine ⟨⟨r, ⟨v, ⟨T, g⟩⟩⟩, ?_, ?_⟩
    · simp only [P, mem_sigma, mem_Icc, mem_product, mem_filter, mem_univ, true_and, mem_wIncSet]
      refine ⟨⟨hr_ge2, by omega⟩, ⟨hp₀_pos, hv_le⟩, ?_, ?_, ?_⟩
      · have hp₀_ge : v ≤ p₀.val := he_inv p₀
        have hp₀_lt : p₀.val < r := hp₀r
        refine ⟨⟨p₀.val - v, by omega⟩, ?_⟩
        simp only [T, mem_filter, mem_univ, true_and]
        have : (⟨v + (p₀.val - v), by omega⟩ : Fin n) = p₀ := by ext; dsimp; omega
        rw [this]
      · intro t
        have h1 := he_inv ⟨r + 1 + t.val, by omega⟩
        dsimp [g] at h1 ⊢
        omega
      · intro t₁ t₂ ht
        exact Nat.sub_le_sub_right
          (hsuf_mon ⟨r + 1 + t₁.val, by omega⟩ ⟨r + 1 + t₂.val, by omega⟩
            (show rFin.val < r + 1 + t₁.val by omega)
            (show r + 1 + t₁.val ≤ r + 1 + t₂.val by omega)) v
    · ext i
      dsimp only
      split_ifs with h1 h2 h3
      · by_contra hne
        have hpos : 0 < e i := Nat.pos_of_ne_zero (Ne.symm hne)
        have heq := hall_v i (show i.val < rFin.val by omega) hpos
        have hbd := he_inv i
        omega
      · simp only [T, mem_filter, mem_univ, true_and] at h3
        have : (⟨v + (i.val - v), by omega⟩ : Fin n) = i := by ext; dsimp; omega
        rw [this] at h3
        exact h3.symm
      · simp only [T, mem_filter, mem_univ, true_and] at h3
        have : (⟨v + (i.val - v), by omega⟩ : Fin n) = i := by ext; dsimp; omega
        rw [this] at h3
        by_contra hne
        exact h3 (hall_v i (show i.val < rFin.val by omega) (Nat.pos_of_ne_zero (Ne.symm hne)))
      · have hi_eq : i = rFin := Fin.ext (by omega)
        rw [hi_eq, her0]
      · have hi_gt : rFin < i := show rFin.val < i.val by omega
        have hge := hsuf_ge i hi_gt
        have heqi : (⟨r + 1 + (i.val - (r + 1)), by omega⟩ : Fin n) = i := by ext; dsimp; omega
        dsimp [g]
        rw [heqi]
        exact Nat.sub_add_cancel hge

/-! ### Section 4: Generating functions in `PowerSeries ℚ` -/

/-- The Catalan generating function `C(X) = ∑ catalan n * X^n`. -/
noncomputable def C_gf : PowerSeries ℚ :=
  PowerSeries.mk fun n => (catalan n : ℚ)

lemma coeff_C_gf (n : ℕ) : PowerSeries.coeff n C_gf = (catalan n : ℚ) := by
  simp [C_gf]

lemma C_gf_eq : C_gf = 1 + PowerSeries.X * C_gf ^ 2 := by
  ext n
  rcases n with _ | n
  · simp [C_gf]
  · rw [map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add,
      show PowerSeries.X * C_gf ^ 2 = PowerSeries.X ^ 1 * (C_gf * C_gf) by ring,
      show n + 1 = n + 1 from rfl, PowerSeries.coeff_X_pow_mul,
      PowerSeries.coeff_mul, coeff_C_gf, catalan_succ']
    push_cast
    refine Finset.sum_congr rfl fun ij _ => ?_
    simp [coeff_C_gf]

lemma C_gf_mul_one_sub : C_gf * (1 - PowerSeries.X * C_gf) = 1 := by
  linear_combination C_gf_eq

lemma one_sub_two_XC_sq : (1 - 2 * PowerSeries.X * C_gf) ^ 2 = 1 - 4 * PowerSeries.X := by
  linear_combination -4 * PowerSeries.X * C_gf_eq

/-- Helper: cancelling `PowerSeries.X` in `PowerSeries ℚ`. -/
lemma X_mul_cancel {f g : PowerSeries ℚ} (h : PowerSeries.X * f = PowerSeries.X * g) : f = g := by
  ext n
  have h1 := congr_arg (PowerSeries.coeff (n + 1)) h
  simpa only [show PowerSeries.X * f = PowerSeries.X ^ 1 * f by ring,
    show PowerSeries.X * g = PowerSeries.X ^ 1 * g by ring,
    PowerSeries.coeff_X_pow_mul] using h1

lemma coeff_X_pow_mul_eq_zero {p : PowerSeries ℚ} {m n : ℕ} (h : n < m) :
    PowerSeries.coeff n (PowerSeries.X ^ m * p) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  simp at hij
  rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]

/-- Generating function for `wInc · d`. -/
noncomputable def W_gf (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun L => (wInc L d : ℚ)

/-- Strong induction proof of `W_gf d = C_gf ^ (d + 1)`. -/
lemma W_gf_eq_C_pow (d : ℕ) : W_gf d = C_gf ^ (d + 1) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases d with _ | d1
    · ext n; simp [W_gf, C_gf, wInc_zero_eq_catalan]
    · rcases d1 with _ | d2
      · apply X_mul_cancel
        have h1 : PowerSeries.X * W_gf 1 = W_gf 0 - 1 := by
          ext n
          rcases n with _ | n
          · simp [W_gf, wInc_zero]
          · rw [show PowerSeries.X * W_gf 1 = PowerSeries.X ^ 1 * W_gf 1 by ring,
              PowerSeries.coeff_X_pow_mul, map_sub, PowerSeries.coeff_one,
              if_neg (Nat.succ_ne_zero n), sub_zero]
            simp [W_gf, wInc_succ_zero]
        rw [h1, ih 0 (by omega), pow_one]
        linear_combination C_gf_eq
      · apply X_mul_cancel
        have h1 : PowerSeries.X * W_gf (d2 + 2) = W_gf (d2 + 1) - W_gf d2 := by
          ext n
          rcases n with _ | n
          · simp [W_gf, wInc_zero]
          · rw [show PowerSeries.X * W_gf (d2 + 2) = PowerSeries.X ^ 1 * W_gf (d2 + 2) by ring,
              PowerSeries.coeff_X_pow_mul, map_sub]
            simp only [W_gf, PowerSeries.coeff_mk]
            have hsubq : (wInc (n + 1) (d2 + 1) : ℚ) = (wInc n (d2 + 2) : ℚ) + (wInc (n + 1) d2 : ℚ) := by
              exact_mod_cast wInc_succ_sub n d2
            linarith
        rw [h1, ih (d2 + 1) (by omega), ih d2 (by omega)]
        linear_combination C_gf ^ (d2 + 1) * C_gf_eq

/-- Binomial generating functions `Bin_gf r = ∑ C(2n + r, n) X^n`. -/
noncomputable def Bin_gf (r : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((2 * n + r).choose n : ℚ)

lemma coeff_ofNat_mul (k n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n ((k : PowerSeries ℚ) * f) = (k : ℚ) * PowerSeries.coeff n f := by
  rw [show (k : PowerSeries ℚ) * f = (k : ℚ) • f by simp [Algebra.smul_def], map_smul, smul_eq_mul]

lemma derivative_Bin_gf_zero :
    (1 - 4 * PowerSeries.X) * PowerSeries.derivative ℚ (Bin_gf 0) = 2 * Bin_gf 0 := by
  ext n
  have h1 : PowerSeries.coeff n ((1 - 4 * PowerSeries.X) * PowerSeries.derivative ℚ (Bin_gf 0)) =
      PowerSeries.coeff n (PowerSeries.derivative ℚ (Bin_gf 0)) -
        if n = 0 then 0 else 4 * PowerSeries.coeff (n - 1) (PowerSeries.derivative ℚ (Bin_gf 0)) := by
    rw [sub_mul, one_mul, map_sub]
    congr 1
    rcases n with _ | n'
    · simp [mul_assoc]
    · rw [show 4 * PowerSeries.X * PowerSeries.derivative ℚ (Bin_gf 0) =
          PowerSeries.X ^ 1 * (((4 : ℕ) : PowerSeries ℚ) * PowerSeries.derivative ℚ (Bin_gf 0)) by push_cast; ring,
        PowerSeries.coeff_X_pow_mul, coeff_ofNat_mul]
      simp
  have hrhs : PowerSeries.coeff n (2 * Bin_gf 0) = 2 * PowerSeries.coeff n (Bin_gf 0) := by
    simpa using coeff_ofNat_mul 2 n (Bin_gf 0)
  rw [h1, hrhs, PowerSeries.coeff_derivative]
  rcases n with _ | n'
  · simp [Bin_gf]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, PowerSeries.coeff_derivative,
      Bin_gf, PowerSeries.coeff_mk, add_zero]
    have hnat : (2 * (n' + 2)).choose (n' + 2) * (n' + 2) =
        (4 * n' + 6) * (2 * (n' + 1)).choose (n' + 1) := by
      have ha : (2 * (n' + 2)).choose (n' + 2) = 2 * (2 * n' + 3).choose (n' + 1) := by
        have h2 : 2 * (n' + 2) = (2 * n' + 3) + 1 := by omega
        rw [h2, Nat.choose_succ_succ (2 * n' + 3) (n' + 1)]
        have hb : (2 * n' + 3).choose (n' + 2) = (2 * n' + 3).choose (n' + 1) := by
          rw [← Nat.choose_symm (by omega : n' + 1 ≤ 2 * n' + 3)]
          congr 1; omega
        rw [hb]; ring
      have hb : (2 * n' + 3).choose (n' + 1) * (n' + 2) =
          (2 * n' + 3) * (2 * n' + 2).choose (n' + 1) := by
        have h4 : (2 * n' + 3).choose (n' + 1) =
            (2 * n' + 2).choose (n' + 1) + (2 * n' + 2).choose n' := by
          rw [show 2 * n' + 3 = (2 * n' + 2) + 1 by omega, Nat.choose_succ_succ]; ring
        have h5 := Nat.choose_succ_right_eq (2 * n' + 2) n'
        have hs : 2 * n' + 2 - n' = n' + 2 := by omega
        rw [hs] at h5
        rw [h4, add_mul, ← h5]
        ring
      have hc : 2 * (n' + 1) = 2 * n' + 2 := by omega
      rw [ha, hc]
      linarith
    have hq : (((2 * (n' + 2)).choose (n' + 2) : ℚ) * ((n' + 2 : ℕ) : ℚ)) =
        ((4 * n' + 6 : ℕ) : ℚ) * ((2 * (n' + 1)).choose (n' + 1) : ℚ) := by exact_mod_cast hnat
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hq ⊢
    linarith

lemma one_sub_two_XC_mul_Bin_zero : (1 - 2 * PowerSeries.X * C_gf) * Bin_gf 0 = 1 := by
  set U : PowerSeries ℚ := 1 - 2 * PowerSeries.X * C_gf
  have hU2 : U ^ 2 = 1 - 4 * PowerSeries.X := one_sub_two_XC_sq
  have hdU : 2 * U * PowerSeries.derivative ℚ U = -4 := by
    have h := congr_arg (PowerSeries.derivative ℚ) hU2
    rw [pow_two, Derivation.leibniz] at h
    simp only [smul_eq_mul] at h
    have hrhs : PowerSeries.derivative ℚ (1 - 4 * PowerSeries.X) = -4 := by
      have h4X : PowerSeries.derivative ℚ (4 * PowerSeries.X) = 4 := by
        rw [show (4 : PowerSeries ℚ) * PowerSeries.X = PowerSeries.C 4 * PowerSeries.X by
            exact congr_arg (· * PowerSeries.X) (map_ofNat PowerSeries.C 4).symm,
          Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul,
          smul_eq_mul, mul_one, mul_zero, add_zero, map_ofNat]
      rw [map_sub, Derivation.map_one_eq_zero, h4X, zero_sub]
    rw [hrhs] at h
    linear_combination h
  have hu2 : IsUnit (2 : PowerSeries ℚ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have : PowerSeries.constantCoeff (2 : PowerSeries ℚ) = 2 := map_ofNat _ 2
    rw [this]; norm_num
  have hdU' : U * PowerSeries.derivative ℚ U = -2 := by
    have h2 : (2 : PowerSeries ℚ) * (U * PowerSeries.derivative ℚ U - (-2)) = 0 := by
      linear_combination hdU
    exact sub_eq_zero.mp (hu2.mul_right_eq_zero.mp h2)
  set Q := U * Bin_gf 0
  have hdQ : (1 - 4 * PowerSeries.X) * PowerSeries.derivative ℚ Q = 0 := by
    have hder : PowerSeries.derivative ℚ Q =
        PowerSeries.derivative ℚ U * Bin_gf 0 + U * PowerSeries.derivative ℚ (Bin_gf 0) := by
      simp only [Q, Derivation.leibniz, smul_eq_mul]; ring
    rw [hder, mul_add]
    calc (1 - 4 * PowerSeries.X) * (PowerSeries.derivative ℚ U * Bin_gf 0) +
          (1 - 4 * PowerSeries.X) * (U * PowerSeries.derivative ℚ (Bin_gf 0))
        = U * (U * PowerSeries.derivative ℚ U) * Bin_gf 0 +
          U * ((1 - 4 * PowerSeries.X) * PowerSeries.derivative ℚ (Bin_gf 0)) := by
          rw [← hU2]; ring
      _ = U * (-2) * Bin_gf 0 + U * (2 * Bin_gf 0) := by rw [hdU', derivative_Bin_gf_zero]
      _ = 0 := by ring
  have hu : IsUnit (1 - 4 * PowerSeries.X : PowerSeries ℚ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have hdQ0 : PowerSeries.derivative ℚ Q = 0 := hu.mul_right_eq_zero.mp hdQ
  ext n
  rcases n with _ | n
  · simp [Q, U, Bin_gf]
  · have h0 := congr_arg (PowerSeries.coeff n) hdQ0
    rw [PowerSeries.coeff_derivative, map_zero] at h0
    have hpos : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hc : PowerSeries.coeff (n + 1) Q = 0 := (mul_eq_zero.mp h0).resolve_right hpos
    rw [hc, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)]

lemma one_sub_two_XC_mul_Bin (r : ℕ) :
    (1 - 2 * PowerSeries.X * C_gf) * Bin_gf r = C_gf ^ r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases r with _ | r1
    · simpa using one_sub_two_XC_mul_Bin_zero
    · rcases r1 with _ | r2
      · -- `r = 1`: `2 * X * Bin_gf 1 = Bin_gf 0 - 1`
        have h2X : 2 * PowerSeries.X * Bin_gf 1 = Bin_gf 0 - 1 := by
          ext n
          rcases n with _ | n
          · simp [Bin_gf]
          · rw [show 2 * PowerSeries.X * Bin_gf 1 = PowerSeries.X ^ 1 * (((2 : ℕ) : PowerSeries ℚ) * Bin_gf 1) by
                push_cast; ring,
              PowerSeries.coeff_X_pow_mul, coeff_ofNat_mul, map_sub, PowerSeries.coeff_one,
              if_neg (Nat.succ_ne_zero n), sub_zero]
            simp only [Bin_gf, PowerSeries.coeff_mk, add_zero]
            have hnat : 2 * (2 * n + 1).choose n = (2 * (n + 1)).choose (n + 1) := by
              have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
              rw [h2, Nat.choose_succ_succ (2 * n + 1) n]
              have hb : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
                rw [← Nat.choose_symm (by omega : n ≤ 2 * n + 1)]
                congr 1; omega
              rw [hb]; ring
            exact_mod_cast hnat
        have hmul : PowerSeries.X * ((2 : PowerSeries ℚ) * ((1 - 2 * PowerSeries.X * C_gf) * Bin_gf 1)) =
            PowerSeries.X * ((2 : PowerSeries ℚ) * C_gf) := by
          calc PowerSeries.X * ((2 : PowerSeries ℚ) * ((1 - 2 * PowerSeries.X * C_gf) * Bin_gf 1))
              = (1 - 2 * PowerSeries.X * C_gf) * (2 * PowerSeries.X * Bin_gf 1) := by ring
            _ = (1 - 2 * PowerSeries.X * C_gf) * (Bin_gf 0 - 1) := by rw [h2X]
            _ = (1 - 2 * PowerSeries.X * C_gf) * Bin_gf 0 - (1 - 2 * PowerSeries.X * C_gf) := by ring
            _ = 1 - (1 - 2 * PowerSeries.X * C_gf) := by rw [one_sub_two_XC_mul_Bin_zero]
            _ = PowerSeries.X * ((2 : PowerSeries ℚ) * C_gf) := by ring
        have hmul2 := X_mul_cancel hmul
        have hu2 : IsUnit (2 : PowerSeries ℚ) := by
          rw [PowerSeries.isUnit_iff_constantCoeff]
          have : PowerSeries.constantCoeff (2 : PowerSeries ℚ) = 2 := map_ofNat _ 2
          rw [this]; norm_num
        have hfin : (2 : PowerSeries ℚ) * ((1 - 2 * PowerSeries.X * C_gf) * Bin_gf 1 - C_gf) = 0 := by
          linear_combination hmul2
        simpa using sub_eq_zero.mp (hu2.mul_right_eq_zero.mp hfin)
      · -- `r = r2 + 2`: `X * Bin_gf (r2 + 2) = Bin_gf (r2 + 1) - Bin_gf r2`
        have hrec : PowerSeries.X * Bin_gf (r2 + 2) = Bin_gf (r2 + 1) - Bin_gf r2 := by
          ext n
          rcases n with _ | n
          · simp [Bin_gf]
          · rw [show PowerSeries.X * Bin_gf (r2 + 2) = PowerSeries.X ^ 1 * Bin_gf (r2 + 2) by ring,
              PowerSeries.coeff_X_pow_mul, map_sub]
            simp only [Bin_gf, PowerSeries.coeff_mk]
            have hnat : (2 * (n + 1) + (r2 + 1)).choose (n + 1) =
                (2 * (n + 1) + r2).choose (n + 1) + (2 * n + (r2 + 2)).choose n := by
              have h1 : 2 * (n + 1) + (r2 + 1) = (2 * (n + 1) + r2) + 1 := by omega
              have h2 : 2 * n + (r2 + 2) = 2 * (n + 1) + r2 := by omega
              rw [h1, h2, Nat.choose_succ_succ]
              ring
            have hq : ((2 * (n + 1) + (r2 + 1)).choose (n + 1) : ℚ) =
                ((2 * (n + 1) + r2).choose (n + 1) : ℚ) + ((2 * n + (r2 + 2)).choose n : ℚ) := by
              exact_mod_cast hnat
            linarith
        apply X_mul_cancel
        calc PowerSeries.X * ((1 - 2 * PowerSeries.X * C_gf) * Bin_gf (r2 + 2))
            = (1 - 2 * PowerSeries.X * C_gf) * (PowerSeries.X * Bin_gf (r2 + 2)) := by ring
          _ = (1 - 2 * PowerSeries.X * C_gf) * (Bin_gf (r2 + 1) - Bin_gf r2) := by rw [hrec]
          _ = (1 - 2 * PowerSeries.X * C_gf) * Bin_gf (r2 + 1) -
              (1 - 2 * PowerSeries.X * C_gf) * Bin_gf r2 := by ring
          _ = C_gf ^ (r2 + 1) - C_gf ^ r2 := by rw [ih (r2 + 1) (by omega), ih r2 (by omega)]
          _ = PowerSeries.X * C_gf ^ (r2 + 2) := by linear_combination C_gf ^ r2 * C_gf_eq

/-- Generating function for `a n - catalan n`. -/
noncomputable def A_diff : PowerSeries ℚ :=
  PowerSeries.mk fun n => (a n : ℚ) - (catalan n : ℚ)

/-- Generating function for `b n - catalan n`. -/
noncomputable def B_diff : PowerSeries ℚ :=
  PowerSeries.mk fun n => (b n : ℚ) - (catalan n : ℚ)

lemma A_diff_eq :
    (1 - PowerSeries.X) * (1 - 2 * PowerSeries.X * C_gf) * (1 - PowerSeries.X * C_gf) * A_diff =
      PowerSeries.X ^ 3 * C_gf ^ 3 := by
  have h1 : (1 - PowerSeries.X) * A_diff = PowerSeries.X ^ 3 * Bin_gf 4 := by
    ext n
    have hlhs : PowerSeries.coeff n ((1 - PowerSeries.X) * A_diff) =
        PowerSeries.coeff n A_diff - if n = 0 then 0 else PowerSeries.coeff (n - 1) A_diff := by
      rw [sub_mul, one_mul, map_sub]
      congr 1
      rcases n with _ | n'
      · simp
      · rw [show PowerSeries.X * A_diff = PowerSeries.X ^ 1 * A_diff by ring,
          PowerSeries.coeff_X_pow_mul]
        simp
    rw [hlhs]
    have hAdiff : ∀ m : ℕ, PowerSeries.coeff m A_diff =
        ∑ j ∈ Finset.Icc 1 (m - 2), ((2 * (j + 1)).choose (j - 1) : ℚ) := by
      intro m
      simp only [A_diff, PowerSeries.coeff_mk, a_eq_formula, Nat.cast_add, Nat.cast_sum]
      ring
    rcases n with _ | n1
    · simp [hAdiff]
    · rcases n1 with _ | n2
      · rw [coeff_X_pow_mul_eq_zero (by omega)]; simp [hAdiff]
      · rcases n2 with _ | n3
        · rw [coeff_X_pow_mul_eq_zero (by omega)]; simp [hAdiff]
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hAdiff]
          have hIcc : Finset.Icc 1 (n3 + 1) = insert (n3 + 1) (Finset.Icc 1 n3) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          have hsub1 : n3 + 3 - 2 = n3 + 1 := by omega
          have hsub2 : n3 + 2 - 2 = n3 := by omega
          rw [hsub1, hsub2, hIcc, Finset.sum_insert (by simp)]
          rw [show n3 + 3 = n3 + 3 from rfl, PowerSeries.coeff_X_pow_mul]
          simp only [Bin_gf, PowerSeries.coeff_mk, add_sub_cancel_right]
          have hchoose : 2 * (n3 + 1 + 1) = 2 * n3 + 4 := by omega
          have hsub3 : n3 + 1 - 1 = n3 := by omega
          rw [hchoose, hsub3]
  calc (1 - PowerSeries.X) * (1 - 2 * PowerSeries.X * C_gf) * (1 - PowerSeries.X * C_gf) * A_diff
      = (1 - PowerSeries.X * C_gf) * ((1 - 2 * PowerSeries.X * C_gf) * ((1 - PowerSeries.X) * A_diff)) := by ring
    _ = (1 - PowerSeries.X * C_gf) * ((1 - 2 * PowerSeries.X * C_gf) * (PowerSeries.X ^ 3 * Bin_gf 4)) := by rw [h1]
    _ = (1 - PowerSeries.X * C_gf) * (PowerSeries.X ^ 3 * ((1 - 2 * PowerSeries.X * C_gf) * Bin_gf 4)) := by ring
    _ = (1 - PowerSeries.X * C_gf) * (PowerSeries.X ^ 3 * C_gf ^ 4) := by rw [one_sub_two_XC_mul_Bin 4]
    _ = PowerSeries.X ^ 3 * C_gf ^ 3 * (C_gf * (1 - PowerSeries.X * C_gf)) := by ring
    _ = PowerSeries.X ^ 3 * C_gf ^ 3 := by rw [C_gf_mul_one_sub, mul_one]

/-- Intermediate series `S_gf = (1 - X) * B_diff`. -/
noncomputable def S_gf : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ s ∈ Finset.Icc 1 (n - 2), ((2 ^ s - 1 : ℕ) : ℚ) * (wInc (n - 2 - s) (s + 1) : ℚ)

lemma one_sub_X_mul_B_diff : (1 - PowerSeries.X) * B_diff = S_gf := by
  ext n
  have hlhs : PowerSeries.coeff n ((1 - PowerSeries.X) * B_diff) =
      PowerSeries.coeff n B_diff - if n = 0 then 0 else PowerSeries.coeff (n - 1) B_diff := by
    rw [sub_mul, one_mul, map_sub]
    congr 1
    rcases n with _ | n'
    · simp
    · rw [show PowerSeries.X * B_diff = PowerSeries.X ^ 1 * B_diff by ring,
        PowerSeries.coeff_X_pow_mul]
      simp
  rw [hlhs]
  have hBdiff : ∀ m : ℕ, PowerSeries.coeff m B_diff =
      ∑ r ∈ Finset.Icc 2 (m - 1), ∑ s ∈ Finset.Icc 1 (r - 1),
        ((2 ^ s - 1 : ℕ) : ℚ) * (wInc (m - 1 - r) (s + 1) : ℚ) := by
    intro m
    simp only [B_diff, PowerSeries.coeff_mk, b_eq_formula, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
    ring
  rcases n with _ | n'
  · simp [hBdiff, S_gf]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hBdiff, S_gf, PowerSeries.coeff_mk]
    have hswap : ∀ m : ℕ,
        ∑ r ∈ Finset.Icc 2 (m - 1), ∑ s ∈ Finset.Icc 1 (r - 1),
          ((2 ^ s - 1 : ℕ) : ℚ) * (wInc (m - 1 - r) (s + 1) : ℚ) =
        ∑ k ∈ Finset.range (m + 1),
          ∑ s ∈ Finset.Icc 1 (k - 2),
            ((2 ^ s - 1 : ℕ) : ℚ) * (wInc (k - 2 - s) (s + 1) : ℚ) := by
      intro m
      trans ∑ p ∈ (Finset.Icc 2 (m - 1)).sigma fun r => Finset.Icc 1 (r - 1),
          ((2 ^ p.2 - 1 : ℕ) : ℚ) * (wInc (m - 1 - p.1) (p.2 + 1) : ℚ)
      · rw [Finset.sum_sigma]
      trans ∑ p ∈ (Finset.range (m + 1)).sigma fun k => Finset.Icc 1 (k - 2),
          ((2 ^ p.2 - 1 : ℕ) : ℚ) * (wInc (p.1 - 2 - p.2) (p.2 + 1) : ℚ)
      · refine Finset.sum_bij (fun ⟨r, s⟩ _ => ⟨m + 1 + s - r, s⟩) ?_ ?_ ?_ ?_
        · rintro ⟨r, s⟩ h
          simp only [mem_sigma, mem_Icc, mem_range] at h ⊢
          omega
        · rintro ⟨r₁, s₁⟩ h₁ ⟨r₂, s₂⟩ h₂ heq
          simp only [mem_sigma, mem_Icc] at h₁ h₂
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          obtain ⟨hk, hs⟩ := heq
          subst hs
          congr 1; omega
        · rintro ⟨k, s⟩ h
          simp only [mem_sigma, mem_range, mem_Icc] at h
          refine ⟨⟨m + 1 + s - k, s⟩, ?_, ?_⟩
          · simp only [mem_sigma, mem_Icc]; omega
          · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; omega
        · rintro ⟨r, s⟩ h
          simp only [mem_sigma, mem_Icc] at h
          have : m + 1 + s - r - 2 - s = m - 1 - r := by omega
          rw [this]
      · rw [Finset.sum_sigma]
    have h1 := hswap (n' + 1)
    simp only [Nat.add_sub_cancel] at h1
    rw [h1, hswap n', Finset.sum_range_succ]
    ring

lemma coeff_mul_eq_of_coeff_eq {f g h : PowerSeries ℚ} {n : ℕ}
    (hfg : ∀ k ≤ n, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    PowerSeries.coeff n (h * f) = PowerSeries.coeff n (h * g) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  simp at hij
  rw [hfg ij.2 (by omega)]

lemma B_diff_eq :
    (1 - PowerSeries.X) * (1 - 2 * PowerSeries.X * C_gf) * (1 - PowerSeries.X * C_gf) * B_diff =
      PowerSeries.X ^ 3 * C_gf ^ 3 := by
  rw [show (1 - PowerSeries.X) * (1 - 2 * PowerSeries.X * C_gf) * (1 - PowerSeries.X * C_gf) * B_diff =
      ((1 - 2 * PowerSeries.X * C_gf) * (1 - PowerSeries.X * C_gf)) * ((1 - PowerSeries.X) * B_diff) by ring,
    one_sub_X_mul_B_diff]
  set T : PowerSeries ℚ := PowerSeries.X * C_gf
  ext n
  let S_trunc : PowerSeries ℚ :=
    ∑ s ∈ Finset.Icc 1 n, ((2 ^ s - 1 : ℕ) : ℚ) • (PowerSeries.X ^ 2 * C_gf ^ 2 * T ^ s)
  have hagree : ∀ k ≤ n, PowerSeries.coeff k S_gf = PowerSeries.coeff k S_trunc := by
    intro k hk
    simp only [S_gf, S_trunc, PowerSeries.coeff_mk, map_sum, map_smul, smul_eq_mul]
    have hterm : ∀ s : ℕ, 1 ≤ s →
        PowerSeries.coeff k (PowerSeries.X ^ 2 * C_gf ^ 2 * T ^ s) =
          if s ≤ k - 2 then (wInc (k - 2 - s) (s + 1) : ℚ) else 0 := by
      intro s hs
      have hpow : PowerSeries.X ^ 2 * C_gf ^ 2 * T ^ s =
          PowerSeries.X ^ (s + 2) * C_gf ^ (s + 2) := by
        simp only [T, mul_pow]; ring
      rw [hpow]
      by_cases hsk : s ≤ k - 2
      · rw [if_pos hsk]
        have hk_eq : k = (k - 2 - s) + (s + 2) := by omega
        conv_lhs => rw [hk_eq]
        rw [PowerSeries.coeff_X_pow_mul, ← W_gf_eq_C_pow (s + 1)]
        simp [W_gf]
      · rw [if_neg hsk]
        exact coeff_X_pow_mul_eq_zero (by omega)
    have hrew : ∑ s ∈ Finset.Icc 1 n,
          ((2 ^ s - 1 : ℕ) : ℚ) * PowerSeries.coeff k (PowerSeries.X ^ 2 * C_gf ^ 2 * T ^ s) =
        ∑ s ∈ Finset.Icc 1 n,
          if s ≤ k - 2 then ((2 ^ s - 1 : ℕ) : ℚ) * (wInc (k - 2 - s) (s + 1) : ℚ) else 0 := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [mem_Icc] at hs
      rw [hterm s hs.1]
      split_ifs <;> ring
    rw [hrew, ← Finset.sum_filter]
    congr 1
    ext s
    simp only [mem_Icc, mem_filter]
    omega
  rw [coeff_mul_eq_of_coeff_eq hagree]
  have hgeom : ∀ M : ℕ,
      (1 - 2 * T) * (1 - T) *
        (∑ s ∈ Finset.Icc 1 M, ((2 ^ s - 1 : ℕ) : ℚ) • T ^ s) =
      T - (1 - T) * (2 * T) ^ (M + 1) + (1 - 2 * T) * T ^ (M + 1) := by
    intro M
    induction M with
    | zero => simp; ring
    | succ M ih =>
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
      have hcast : (((2 ^ (M + 1) - 1 : ℕ) : ℚ)) • T ^ (M + 1) =
          (2 * T) ^ (M + 1) - T ^ (M + 1) := by
        have h1 : 1 ≤ 2 ^ (M + 1) := Nat.one_le_pow _ _ (by norm_num)
        rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
          Algebra.smul_def, map_sub, map_pow, map_one,
          show (algebraMap ℚ (PowerSeries ℚ) 2) = 2 from map_ofNat _ 2,
          mul_pow]
        ring
      rw [hcast]
      ring
  have hprod : (1 - 2 * PowerSeries.X * C_gf) * (1 - T) * S_trunc =
      PowerSeries.X ^ 3 * C_gf ^ 3 +
        PowerSeries.X ^ (n + 1) *
          (PowerSeries.X ^ 2 * C_gf ^ 2 *
            (-((1 - T) * (2 : PowerSeries ℚ) ^ (n + 1) * C_gf ^ (n + 1)) +
              (1 - 2 * T) * C_gf ^ (n + 1))) := by
    set G := ∑ s ∈ Finset.Icc 1 n, ((2 ^ s - 1 : ℕ) : ℚ) • T ^ s
    have hS : S_trunc = PowerSeries.X ^ 2 * C_gf ^ 2 * G := by
      simp only [S_trunc, G, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Algebra.mul_smul_comm]
    calc (1 - 2 * PowerSeries.X * C_gf) * (1 - T) * S_trunc
        = PowerSeries.X ^ 2 * C_gf ^ 2 * ((1 - 2 * T) * (1 - T) * G) := by
          rw [hS]; simp only [T]; ring
      _ = PowerSeries.X ^ 2 * C_gf ^ 2 *
          (T - (1 - T) * (2 * T) ^ (n + 1) + (1 - 2 * T) * T ^ (n + 1)) := by
          rw [hgeom n]
      _ = PowerSeries.X ^ 3 * C_gf ^ 3 +
          PowerSeries.X ^ (n + 1) *
            (PowerSeries.X ^ 2 * C_gf ^ 2 *
              (-((1 - T) * (2 : PowerSeries ℚ) ^ (n + 1) * C_gf ^ (n + 1)) +
                (1 - 2 * T) * C_gf ^ (n + 1))) := by
          simp only [T, mul_pow]; ring
  rw [hprod, map_add, coeff_X_pow_mul_eq_zero (Nat.lt_succ_self n), add_zero]

lemma main_eq : ∀ n : ℕ, a n = b n := by
  have hAB : A_diff = B_diff := by
    have hmul :
        (1 - PowerSeries.X) * (1 - 2 * PowerSeries.X * C_gf) * (1 - PowerSeries.X * C_gf) *
          (A_diff - B_diff) = 0 := by
      rw [mul_sub, A_diff_eq, B_diff_eq, sub_self]
    have hu : IsUnit ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X * C_gf) * (1 - PowerSeries.X * C_gf)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp
    exact sub_eq_zero.mp (hu.mul_right_eq_zero.mp hmul)
  intro n
  have hcoeff := congr_arg (PowerSeries.coeff n) hAB
  simp only [A_diff, B_diff, PowerSeries.coeff_mk] at hcoeff
  have hq : (a n : ℚ) = (b n : ℚ) := by linarith
  exact_mod_cast hq

end OMA.P_oeis_a279561

theorem OMA.solution : type_of% @OMA.S_oeis_a279561.main := by
  exact OMA.P_oeis_a279561.main_eq
