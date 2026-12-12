import OMAStatements.S_mo_488075
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic

open OMA.S_mo_488075
open Finset PowerSeries

namespace OMA.P_mo_488075

lemma d_add (r) (f g : KoszulChain r) (m S) :
    koszulD r (fun a T => f a T + g a T) m S = koszulD r f m S + koszulD r g m S := by
  induction r with
  | zero => cases m; cases S; simp [koszulD]
  | succ r ih =>
    cases m with | cons a m =>
    cases S with | cons b S =>
    cases b <;> cases a <;> simp only [koszulD, ih] <;> ring

lemma d_neg (r) (f : KoszulChain r) (m S) :
    koszulD r (fun a T => -f a T) m S = -koszulD r f m S := by
  induction r with
  | zero => cases m; cases S; simp [koszulD]
  | succ r ih =>
    cases m with | cons a m =>
    cases S with | cons b S =>
    cases b <;> cases a <;> simp only [koszulD, ih] <;> ring

lemma d_sq (r) (f : KoszulChain r) (m S) : koszulD r (koszulD r f) m S = 0 := by
  induction r with
  | zero => cases m; cases S; rfl
  | succ r ih =>
    cases m with | cons a m =>
    cases S with | cons b S =>
    cases b <;> cases a <;> simp [koszulD, d_add, d_neg, ih]

lemma d_zero (r) (m : Vec Nat r) (S : Vec Bool r) :
    koszulD r (fun _ _ => 0) m S = 0 := by
  have h := d_neg r (fun _ _ => 0) m S
  simp only [neg_zero] at h
  omega

lemma dh (r) (f : KoszulChain r) (m S) :
    koszulD r (koszulH r f) m S + koszulH r (koszulD r f) m S =
      if isZeroVec m && isFalseVec S then 0 else f m S := by
  induction r with
  | zero => cases m; cases S; rfl
  | succ r ih =>
    cases m with | cons a m =>
    cases S with | cons b S =>
    cases b <;> cases a <;> simp [koszulD, koszulH, isZeroVec, isFalseVec, ih, d_zero] <;> omega

lemma is_base (r) (m : Vec Nat r) (S : Vec Bool r)
    (h : (isZeroVec m && isFalseVec S) = true) : m = zeroVec r ∧ S = falseVec r := by
  induction r with
  | zero => cases m; cases S; exact ⟨rfl, rfl⟩
  | succ r ih =>
    cases m with | cons a m =>
    cases S with | cons b S =>
    cases b <;> cases a <;> simp_all [isZeroVec, isFalseVec, zeroVec, falseVec]
    exact ih m S h.1 h.2

lemma d_support {r} (w : Vec Nat r) (f : KoszulChain r) (m S)
    (h : ∀ a T, popcount T = popcount S + 1 → wtDeg w a T = wtDeg w m S → f a T = 0) :
    koszulD r f m S = 0 := by
  induction w with
  | nil => cases m; cases S; rfl
  | @cons r w ws ih =>
    cases m with | cons a m =>
    cases S with | cons b S =>
    have tail (a b) (hh : ∀ a' T, popcount T = popcount (.cons b S) + 1 →
        wtDeg (.cons w ws) a' T = wtDeg (.cons w ws) (.cons a m) (.cons b S) →
        f a' T = 0) : koszulD r (fun m' S' => f (.cons a m') (.cons b S')) m S = 0 := by
      apply ih
      intro m' S' hp hw
      apply hh <;> simp only [popcount, wtDeg, dotNat, dotBool] at * <;> omega
    cases b with
    | true =>
      rw [show koszulD (r + 1) f (.cons a m) (.cons true S) =
        -koszulD r (fun m' S' => f (.cons a m') (.cons true S')) m S by rfl, tail a true h, neg_zero]
    | false =>
      cases a with
      | zero => simp [koszulD, tail 0 false h]
      | succ a =>
        have hz : f (.cons a m) (.cons true S) = 0 := by
          apply h <;> simp [popcount, wtDeg, dotNat, dotBool, Nat.mul_succ] <;> omega
        simp [koszulD, hz, tail (a + 1) false h]

lemma h_support {r} (w : Vec Nat r) (f : KoszulChain r) (m S)
    (h : ∀ a T, popcount T + 1 = popcount S → wtDeg w a T = wtDeg w m S → f a T = 0) :
    koszulH r f m S = 0 := by
  induction w with
  | nil => cases m; cases S; rfl
  | @cons r w ws ih =>
    cases m with | cons a m =>
    cases S with | cons b S =>
    cases b with
    | true =>
      simp only [koszulH]
      apply h <;> simp [popcount, wtDeg, dotNat, dotBool, Nat.mul_succ] <;> omega
    | false =>
      cases a with
      | succ a => rfl
      | zero =>
        simp only [koszulH]
        apply ih
        intro m' S' hp hw
        apply h <;> simp only [popcount, wtDeg, dotNat, dotBool, Bool.false_eq_true, if_false]
          at * <;> omega

lemma sum_nat (n : ℕ) (f : ℕ → ℕ) : sumNat n f = ∑ i ∈ range (n + 1), f i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, sum_range_succ, ih]

lemma sum_int (n : ℕ) (f : ℕ → ℤ) : sumInt n f = ∑ i ∈ range (n + 1), f i := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => rw [sumInt, sum_range_succ, ih]

lemma ext_out {r} (w : Vec Nat r) (p q) (h : r < p ∨ sumVec w < q) :
    extRank w p q = 0 := by
  induction w generalizing p q with
  | nil => simp [sumVec] at h; simp [extRank]; omega
  | @cons r w ws ih =>
    simp only [extRank, sumVec] at *
    rw [ih p q (by omega)]
    split <;> rename_i h'
    · rw [ih _ _ (by omega), add_zero]
    · rfl

def sign (p : ℕ) : ℤ := if p % 2 = 0 then 1 else -1

lemma sign_succ (p : ℕ) : sign (p + 1) = -sign p := by
  unfold sign
  split_ifs <;> omega

lemma euler {r} (w : Vec Nat r) (q) :
    extEuler w q = ∑ p ∈ range (r + 1), sign p * (extRank w p q : ℤ) := by
  induction w generalizing q with
  | nil => simp [extEuler, extRank, sign]
  | @cons r w ws ih =>
    simp only [extEuler, extRank, Nat.cast_add, mul_add, sum_add_distrib]
    rw [sum_range_succ (f := fun p => sign p * (extRank ws p q : ℤ)),
      ext_out ws _ _ (Or.inl (by omega)), Nat.cast_zero, mul_zero, add_zero,
      sum_range_succ' (f := fun p => sign p *
        ((if 1 ≤ p ∧ w ≤ q then extRank ws (p - 1) (q - w) else 0 : ℕ) : ℤ)), ← ih]
    by_cases h : w ≤ q
    · simp [h, sign_succ, ← sum_neg_distrib, ih (q - w), sub_eq_add_neg]
    · simp [h]

lemma diagonal (r p q) (h : p ≠ q) : extRank (onesVec r) p q = 0 := by
  induction r generalizing p q with
  | zero => simp [onesVec, extRank]; omega
  | succ r ih =>
    simp only [onesVec, extRank, ih p q h, zero_add]
    split <;> rename_i h'
    · exact ih _ _ (by omega)
    · rfl

lemma no_one {r} (w : Vec Nat r) (h : AllGeTwo w) :
    polyRank w 1 = 0 ∧ extRank w 1 1 = 0 := by
  induction w with
  | nil => simp [polyRank, extRank]
  | cons w ws ih =>
    obtain ⟨hw, hs⟩ := h
    obtain ⟨hp, he⟩ := ih hs
    simp [polyRank, extRank, show w ≠ 0 by omega, show ¬ w ≤ 1 by omega,
      Nat.div_eq_of_lt (show 1 < w by omega), sumNat, hp, he]

lemma q_shift (w t : ℕ) (f : ℕ → ℕ) :
    (∑ q ∈ range (w + t), if w ≤ q then f (q - w) else 0) = ∑ q ∈ range t, f q := by
  rw [sum_range_add]
  simp +contextual [Nat.not_le_of_lt, Nat.le_add_right]

lemma total {r} (ws : Vec Nat r) (p q : ℕ) (hp : r ≤ p) (hq : sumVec ws ≤ q) :
    (∑ i ∈ range (p + 1), ∑ j ∈ range (q + 1), extRank ws i j) = 2 ^ r := by
  induction ws generalizing p q with
  | nil =>
    simp [extRank, ite_and, sum_ite_eq', mem_range]
  | @cons r w ws ih =>
    change w + sumVec ws ≤ q at hq
    obtain ⟨p, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    simp only [extRank, sum_add_distrib]
    rw [sum_range_succ (f := fun i => ∑ j ∈ range (q + 1), extRank ws i j),
      sum_range_succ' (f := fun i => ∑ j ∈ range (q + 1),
        if 1 ≤ i ∧ w ≤ j then extRank ws (i - 1) (j - w) else 0)]
    have hz : (∑ j ∈ range (q + 1), extRank ws (p + 1) j) = 0 :=
      sum_eq_zero fun j _ => ext_out ws _ _ (Or.inl (by omega))
    have hs (i : ℕ) :
        (∑ j ∈ range (q + 1), if w ≤ j then extRank ws i (j - w) else 0) =
          ∑ j ∈ range (q - w + 1), extRank ws i j := by
      conv_lhs => rw [show q + 1 = w + (q - w + 1) by omega]
      exact q_shift w _ _
    simp only [hz, add_zero, (show ¬ (1 : ℕ) ≤ 0 by decide), false_and, if_false, sum_const_zero,
      zero_add, Nat.le_add_left, true_and, Nat.add_sub_cancel, hs]
    rw [ih p q (by omega) (by omega), ih p (q - w) (by omega) (by omega), pow_succ]
    ring

lemma sum_nat_head (n : ℕ) (f : ℕ → ℕ) :
    sumNat (n + 1) f = f 0 + sumNat n (fun i => f (i + 1)) := by
  simp only [sum_nat]
  rw [sum_range_succ' f (n + 1), add_comm]

lemma poly_step {r} (w : ℕ) (ws : Vec Nat r) (hw : 0 < w) (n : ℕ) :
    polyRank (.cons w ws) n =
      polyRank ws n + (if w ≤ n then polyRank (.cons w ws) (n - w) else 0) := by
  by_cases h : w ≤ n
  · have hn : n = n - w + 1 * w := by omega
    have hd : n / w = (n - w) / w + 1 := by
      conv_lhs => rw [hn]
      exact Nat.add_mul_div_right _ _ hw
    simp only [polyRank, hw.ne', if_false, if_pos h, hd, sum_nat_head, zero_mul, Nat.sub_zero]
    congr 1
    congr 1
    funext k
    rw [Nat.add_mul]
    congr 1
    omega
  · simp [polyRank, hw.ne', h, Nat.div_eq_of_lt (not_le.mp h), sumNat]

def P {r} (w : Vec Nat r) : PowerSeries ℤ := PowerSeries.mk fun n => polyRank w n

def E {r} (w : Vec Nat r) : PowerSeries ℤ := PowerSeries.mk (extEuler w)

lemma hilbert {r} (w : Vec Nat r) (hw : AllPos w) : P w * E w = 1 := by
  induction w with
  | nil =>
    have hp : P (Vec.nil : Vec Nat 0) = 1 := by
      ext n; simp [P, coeff_one, polyRank]
    have he : E (Vec.nil : Vec Nat 0) = 1 := by ext n; simp [E, coeff_one, extEuler]
    simp [hp, he]
  | @cons r w ws ih =>
    obtain ⟨hw, hs⟩ := hw
    have hp : P (.cons w ws) * (1 - X ^ w) = P ws := by
      ext n
      simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow', P, coeff_mk]
      rw [poly_step w ws hw n, Nat.cast_add]
      split <;> simp_all
    have he : E (.cons w ws) = (1 - X ^ w) * E ws := by
      ext n
      simp [sub_mul, coeff_X_pow_mul', E, extEuler]
    rw [he, ← mul_assoc, hp, ih hs]

end OMA.P_mo_488075

open OMA.P_mo_488075

theorem OMA.solution : type_of% @OMA.S_mo_488075.main := by
  refine ⟨⟨d_sq, dh, ?_, ?_, ?_⟩, ⟨?_, diagonal, fun _ w => no_one w, ?_⟩, ?_, ?_⟩
  · intro r f hd h0
    have hdf : koszulD r f = fun _ _ => 0 := funext fun m => funext (hd m)
    refine ⟨koszulH r f, fun m S => ?_⟩
    have hh := dh r f m S
    rw [hdf, h_support (zeroVec r) _ m S (by intros; rfl), add_zero] at hh
    rw [hh]
    split <;> rename_i hz
    · obtain ⟨rfl, rfl⟩ := is_base r m S hz
      exact h0.symm
    · rfl
  · intro r w p q f h m S hbad
    apply d_support w
    intro a T hp hw
    exact h a T (by omega)
  · intro r w p q f h m S hbad
    apply h_support w
    intro a T hp hw
    exact h a T (by omega)
  · intro r w n
    simpa only [sum_int, sign] using euler w n
  · intro r w
    simpa only [sum_nat] using total w r (sumVec w) le_rfl le_rfl
  · intro r w hw n
    have h := congrArg (PowerSeries.coeff n) (hilbert w hw)
    simp only [coeff_mul, P, E, coeff_mk, coeff_one] at h
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun ij => (polyRank w ij.1 : ℤ) * extEuler w ij.2)] at h
    simpa only [sum_int] using h
  · exact ⟨⟨by decide, by decide, trivial⟩, ⟨by decide, by decide, trivial⟩, by decide +kernel⟩
