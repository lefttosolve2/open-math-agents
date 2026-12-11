import OMAStatements.S_mo_141165
import Mathlib

-- Problem: mo-141165
-- Upstream: https://mathoverflow.net/questions/141165
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_141165

open OMA.S_mo_141165
open scoped BigOperators

private theorem natChoose_eq (n k : ℕ) : natChoose n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [natChoose, Nat.choose_succ_succ, ih]

private theorem sumTo_eq (n : ℕ) (f : ℕ → ℕ) :
    sumTo n f = ∑ i ∈ Finset.range (n + 1), f i := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, Finset.sum_range_succ, ih]

private theorem fVector_eq (n : ℕ) (P : SimplePolytopeH n) (k : ℕ) :
    (fVector n P k : ℤ) = ∑ i ∈ Finset.range (n + 1), (i.choose k : ℤ) * P.h i := by
  simp [fVector, sumTo_eq, natChoose_eq]

private def central (n k : ℕ) : ℤ :=
  ((n / 2).choose k : ℤ) + ((n + 1) / 2).choose k

private theorem den_eq (k n : ℕ) : (nikulinDen k n : ℤ) = central n (k + 1) := by
  simp [nikulinDen, central, natChoose_eq]

private theorem num_eq (k n : ℕ) (h : k ≤ n) :
    (nikulinNum k n : ℤ) = ((n : ℤ) - k) * central n k := by
  simp [nikulinNum, central, natChoose_eq, Nat.cast_sub h]

private theorem den_pos (k n : ℕ) (hn : 2 * k + 1 ≤ n) : 0 < nikulinDen k n := by
  unfold nikulinDen
  simp only [natChoose_eq]
  have h : 0 < ((n + 1) / 2).choose (k + 1) := Nat.choose_pos (by omega)
  omega

private theorem choose_succ_int (i k : ℕ) :
    ((k : ℤ) + 1) * (i.choose (k + 1) : ℤ) = ((i : ℤ) - k) * (i.choose k : ℤ) := by
  by_cases h : k ≤ i
  · have hc := congrArg (fun t : ℕ => (t : ℤ)) (Nat.choose_succ_right_eq i k)
    simpa [Nat.cast_sub h, mul_comm] using hc
  · have hz : i.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hzs : i.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hz, hzs]

private def gap (n k i : ℕ) : ℤ :=
  central n k * (i.choose (k + 1) : ℤ) - central n (k + 1) * (i.choose k : ℤ)

-- Expand the paired difference into the contribution from distance to the middle
-- and the contribution from the difference between the two middle indices.
private theorem pair_gap_eq (n k x y : ℕ) (hxy : x + y = n) :
    let b := n / 2
    let a := (n + 1) / 2
    ((k : ℤ) + 1) * (gap n k x + gap n k y) =
      central n k * ((b : ℤ) - x) * ((y.choose k : ℤ) - x.choose k) +
        ((a : ℤ) - b) * ((b.choose k : ℤ) * y.choose k - (a.choose k : ℤ) * x.choose k) := by
  dsimp only
  have hn : n / 2 + (n + 1) / 2 = n := by omega
  have hd : ((y : ℤ) - (↑((n + 1) / 2) : ℤ)) = (↑(n / 2) : ℤ) - x := by omega
  have hcenter : ((k : ℤ) + 1) * central n (k + 1) =
      ((↑(n / 2) : ℤ) - k) * ((n / 2).choose k : ℤ) +
      ((↑((n + 1) / 2) : ℤ) - k) * (((n + 1) / 2).choose k : ℤ) := by
    unfold central
    rw [mul_add, choose_succ_int, choose_succ_int]
  unfold gap
  calc
    _ = central n k * (((k : ℤ) + 1) * (x.choose (k + 1) : ℤ) +
          ((k : ℤ) + 1) * (y.choose (k + 1) : ℤ)) -
        (((k : ℤ) + 1) * central n (k + 1)) * ((x.choose k : ℤ) + y.choose k) := by ring
    _ = _ := by
      rw [choose_succ_int, choose_succ_int, hcenter]
      unfold central
      linear_combination
        (((n / 2).choose k : ℤ) + ((n + 1) / 2).choose k) * (y.choose k : ℤ) * hd

private theorem pair_gap_terms (n k x y : ℕ) (hxy : x + y = n) (h : x ≤ y) :
    let b := n / 2
    let a := (n + 1) / 2
    0 ≤ (b : ℤ) - x ∧ 0 ≤ (y.choose k : ℤ) - x.choose k ∧
      0 ≤ ((a : ℤ) - b) * ((b.choose k : ℤ) * y.choose k - (a.choose k : ℤ) * x.choose k) := by
  dsimp only
  have hxb : x ≤ n / 2 := by omega
  have hay : (n + 1) / 2 ≤ y := by omega
  have hx : (x.choose k : ℤ) ≤ (n / 2).choose k := by
    exact_mod_cast Nat.choose_le_choose k hxb
  have hy : (((n + 1) / 2).choose k : ℤ) ≤ y.choose k := by
    exact_mod_cast Nat.choose_le_choose k hay
  refine ⟨by omega, sub_nonneg.mpr ?_, mul_nonneg (by omega) (sub_nonneg.mpr ?_)⟩
  · exact_mod_cast Nat.choose_le_choose k h
  · calc
      _ ≤ (((n + 1) / 2).choose k : ℤ) * (n / 2).choose k :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      _ = ((n / 2).choose k : ℤ) * ((n + 1) / 2).choose k := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hy (by positivity)

private theorem pair_gap_nonneg (n k x y : ℕ) (hxy : x + y = n) :
    0 ≤ gap n k x + gap n k y := by
  suffices ordered : ∀ u v : ℕ, u + v = n → u ≤ v → 0 ≤ gap n k u + gap n k v by
    rcases le_total x y with h | h
    · exact ordered x y hxy h
    · rw [add_comm]
      exact ordered y x (by omega) h
  intro u v huv h
  obtain ⟨hd, hc, hr⟩ := pair_gap_terms n k u v huv h
  have hpair : 0 ≤ ((k : ℤ) + 1) * (gap n k u + gap n k v) := by
    rw [pair_gap_eq n k u v huv]
    exact add_nonneg (mul_nonneg (mul_nonneg (by unfold central; positivity) hd) hc) hr
  exact nonneg_of_mul_nonneg_right hpair (by positivity)

private theorem endpoint_gap_pos (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    0 < gap n k 0 + gap n k n := by
  obtain ⟨_, _, hr⟩ := pair_gap_terms n k 0 n (by omega) (Nat.zero_le n)
  have hc : 0 < central n k := by
    have hc' : 0 < (n / 2).choose k := Nat.choose_pos (by omega)
    unfold central
    positivity
  have hd : 0 < (↑(n / 2) : ℤ) - (↑(0 : ℕ) : ℤ) := by omega
  have hdiff : 0 < (n.choose k : ℤ) - ((0 : ℕ).choose k : ℤ) := by
    rw [Nat.choose_eq_zero_of_lt (n := 0) (k := k) (by omega)]
    have hc' : 0 < n.choose k := Nat.choose_pos (by omega)
    simpa only [Nat.cast_zero, sub_zero] using
      (show (0 : ℤ) < (n.choose k : ℤ) by exact_mod_cast hc')
  have hpair : 0 < ((k : ℤ) + 1) * (gap n k 0 + gap n k n) := by
    rw [pair_gap_eq n k 0 n (by omega)]
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hc hd) hdiff) hr
  exact pos_of_mul_pos_right hpair (by positivity)

theorem strict_bound (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    0 < nikulinDen k n ∧
    ∀ P : SimplePolytopeH n,
      (n - k) * fVector n P k * nikulinDen k n <
        fVector n P (k + 1) * nikulinNum k n := by
  refine ⟨den_pos k n hn, ?_⟩
  intro P
  let term (i : ℕ) : ℤ := (P.h i : ℤ) * gap n k i
  have hpair (i : ℕ) (hi : i ≤ n) :
      term i + term (n - i) = (P.h i : ℤ) * (gap n k i + gap n k (n - i)) := by
    change (P.h i : ℤ) * gap n k i + (P.h (n - i) : ℤ) * gap n k (n - i) = _
    rw [← P.h_symm i hi, mul_add]
  have hsum : 0 < ∑ i ∈ Finset.range (n + 1), (term i + term (n - i)) := by
    apply Finset.sum_pos'
    · intro i hi
      have hi' : i ≤ n := by simpa using hi
      exact hpair i hi' ▸ mul_nonneg (by positivity) (pair_gap_nonneg n k i (n - i) (by omega))
    · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      rw [hpair 0 (Nat.zero_le n), P.h_zero, Nat.sub_zero]
      simpa using endpoint_gap_pos n k hk hn
  rw [Finset.sum_add_distrib, show
    (∑ i ∈ Finset.range (n + 1), term (n - i)) = ∑ i ∈ Finset.range (n + 1), term i by
      simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect term (n + 1)] at hsum
  have hsingle : 0 < ∑ i ∈ Finset.range (n + 1), term i := by linarith
  have hsum_eq :
      (∑ i ∈ Finset.range (n + 1), term i) =
        central n k * (fVector n P (k + 1) : ℤ) - central n (k + 1) * (fVector n P k : ℤ) := by
    rw [fVector_eq, fVector_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold term gap
    ring
  rw [hsum_eq, sub_pos] at hsingle
  have hkn : k ≤ n := by omega
  have hcast :
      ((n : ℤ) - k) * (fVector n P k : ℤ) * (nikulinDen k n : ℤ) <
        (fVector n P (k + 1) : ℤ) * (nikulinNum k n : ℤ) := by
    rw [num_eq k n hkn, den_eq]
    calc
      _ = ((n : ℤ) - k) * (central n (k + 1) * (fVector n P k : ℤ)) := by ring
      _ < ((n : ℤ) - k) * (central n k * (fVector n P (k + 1) : ℤ)) :=
        mul_lt_mul_of_pos_left hsingle (by omega)
      _ = _ := by ring
  rw [← Nat.cast_sub hkn] at hcast
  exact_mod_cast hcast

private theorem bound_formula (k n : ℕ) (hn : 2 * k + 1 ≤ n) :
    nikulinNum k n * ((n + 1) / 2 - k) =
      (k + 1) * (2 * ((n + 1) / 2 - k) + k) * nikulinDen k n := by
  let a := (n + 1) / 2
  let b := n / 2
  have ha : k ≤ a := by dsimp [a]; omega
  have hkn : k ≤ n := by omega
  have hsum : (n : ℤ) = (a : ℤ) + b := by dsimp [a, b]; omega
  change nikulinNum k n * (a - k) = (k + 1) * (2 * (a - k) + k) * nikulinDen k n
  zify [ha]
  rw [num_eq k n hkn, den_eq]
  change ((n : ℤ) - k) * ((b.choose k : ℤ) + a.choose k) * ((a : ℤ) - k) =
    ((k : ℤ) + 1) * (2 * ((a : ℤ) - k) + k) *
      ((b.choose (k + 1) : ℤ) + a.choose (k + 1))
  have hden : ((k : ℤ) + 1) * ((b.choose (k + 1) : ℤ) + a.choose (k + 1)) =
      ((b : ℤ) - k) * (b.choose k : ℤ) + ((a : ℤ) - k) * (a.choose k : ℤ) := by
    rw [mul_add, choose_succ_int, choose_succ_int]
  have hparity : b = a ∨ b + 1 = a := by dsimp [a, b]; omega
  rcases hparity with hab | hab
  · rw [hab] at hsum hden ⊢
    rw [hsum]
    linear_combination - (2 * (a : ℤ) - k) * hden
  · have hbalance : ((a : ℤ) - k) * (a.choose k : ℤ) = (a : ℤ) * (b.choose k : ℤ) := by
      have hh := Nat.choose_mul_succ_eq b k
      rw [hab] at hh
      have hh' := congrArg (fun t : ℕ => (t : ℤ)) hh
      simpa [Nat.cast_sub ha, mul_comm] using hh'.symm
    have hden' : ((k : ℤ) + 1) * ((b.choose (k + 1) : ℤ) + a.choose (k + 1)) =
        ((n : ℤ) - k) * (b.choose k : ℤ) := by
      rw [hsum]
      linear_combination hden + hbalance
    linear_combination ((n : ℤ) - k) * hbalance - (2 * (a : ℤ) - k) * hden'

theorem closed_form (k m : ℕ) (_ : 1 ≤ k) (hm : k ≤ m) :
    nikulinNum k (2 * m + 1) * (m + 1 - k) =
      (k + 1) * (2 * m + 2 - k) * nikulinDen k (2 * m + 1) ∧
    nikulinNum k (2 * m + 2) * (m + 1 - k) =
      (k + 1) * (2 * m + 2 - k) * nikulinDen k (2 * m + 2) := by
  have h (n : ℕ) (hn : 2 * k + 1 ≤ n) (ha : (n + 1) / 2 = m + 1) :
      nikulinNum k n * (m + 1 - k) =
        (k + 1) * (2 * m + 2 - k) * nikulinDen k n := by
    simpa only [ha, show 2 * (m + 1 - k) + k = 2 * m + 2 - k by omega] using
      bound_formula k n hn
  exact ⟨h _ (by omega) (by omega), h _ (by omega) (by omega)⟩

theorem bound_mono (k n₁ n₂ : ℕ) (hn₁ : 2 * k + 1 ≤ n₁) (hle : n₁ ≤ n₂) :
    nikulinNum k n₂ * nikulinDen k n₁ ≤ nikulinNum k n₁ * nikulinDen k n₂ := by
  let d₁ := (n₁ + 1) / 2 - k
  let d₂ := (n₂ + 1) / 2 - k
  have hd : d₁ ≤ d₂ := by dsimp [d₁, d₂]; omega
  have hp : 0 < d₁ * d₂ := by
    have hp₁ : 0 < d₁ := by dsimp [d₁]; omega
    exact Nat.mul_pos hp₁ (lt_of_lt_of_le hp₁ hd)
  have he₁ : nikulinNum k n₁ * d₁ = (k + 1) * (2 * d₁ + k) * nikulinDen k n₁ :=
    bound_formula k n₁ hn₁
  have he₂ : nikulinNum k n₂ * d₂ = (k + 1) * (2 * d₂ + k) * nikulinDen k n₂ :=
    bound_formula k n₂ (hn₁.trans hle)
  have hcompare : (2 * d₂ + k) * d₁ ≤ (2 * d₁ + k) * d₂ := by
    calc
      _ = 2 * d₁ * d₂ + k * d₁ := by ring
      _ ≤ 2 * d₁ * d₂ + k * d₂ := Nat.add_le_add_left (Nat.mul_le_mul_left k hd) _
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = (nikulinNum k n₂ * d₂) * (nikulinDen k n₁ * d₁) := by ring
    _ = ((k + 1) * nikulinDen k n₁ * nikulinDen k n₂) * ((2 * d₂ + k) * d₁) := by
      rw [he₂]
      ring
    _ ≤ ((k + 1) * nikulinDen k n₁ * nikulinDen k n₂) * ((2 * d₁ + k) * d₂) :=
      Nat.mul_le_mul_left _ hcompare
    _ = (nikulinNum k n₁ * d₁) * (nikulinDen k n₂ * d₂) := by
      rw [he₁]
      ring
    _ = _ := by ring

theorem barrier (k base cap : ℕ) (hk : 1 ≤ k) (hbase : 2 * k + 1 ≤ base)
    (hcap : nikulinNum k base ≤ cap * nikulinDen k base)
    (n : ℕ) (hn : base ≤ n) (P : SimplePolytopeH n) :
    (n - k) * fVector n P k < cap * fVector n P (k + 1) := by
  have hupper : nikulinNum k n ≤ cap * nikulinDen k n := by
    apply le_of_mul_le_mul_right _ (den_pos k base hbase)
    calc
      _ ≤ nikulinNum k base * nikulinDen k n := bound_mono k base n hbase hn
      _ ≤ (cap * nikulinDen k base) * nikulinDen k n := Nat.mul_le_mul_right _ hcap
      _ = _ := by ring
  obtain ⟨hden, hstrict⟩ := strict_bound k n hk (hbase.trans hn)
  apply lt_of_mul_lt_mul_right _ hden.le
  calc
    _ < fVector n P (k + 1) * nikulinNum k n := hstrict P
    _ ≤ fVector n P (k + 1) * (cap * nikulinDen k n) := Nat.mul_le_mul_left _ hupper
    _ = _ := by ring

theorem witness_three : ∃ P : SimplePolytopeH 3,
    fVector 3 P 0 = 20 ∧ fVector 3 P 1 = 30 ∧ fVector 3 P 2 = 12 ∧
    (3 - 1) * fVector 3 P 1 = 5 * fVector 3 P 2 := by
  let h (i : ℕ) := if i = 0 ∨ i = 3 then 1 else 9
  let P : SimplePolytopeH 3 := ⟨h, rfl, by
    intro i hi
    interval_cases i <;> decide⟩
  exact ⟨P, by decide⟩

theorem witness_four : ∃ P : SimplePolytopeH 4,
    fVector 4 P 0 = 600 ∧ fVector 4 P 1 = 1200 ∧ fVector 4 P 2 = 720 ∧
    fVector 4 P 3 = 120 ∧ (4 - 1) * fVector 4 P 1 = 5 * fVector 4 P 2 := by
  let h (i : ℕ) := if i = 0 ∨ i = 4 then 1 else if i = 2 then 366 else 116
  let P : SimplePolytopeH 4 := ⟨h, rfl, by
    intro i hi
    interval_cases i <;> decide⟩
  exact ⟨P, by decide⟩

end OMA.Aux_mo_141165

theorem OMA.solution : type_of% @OMA.S_mo_141165.main := by
  exact ⟨OMA.Aux_mo_141165.strict_bound,
    OMA.Aux_mo_141165.closed_form,
    fun k n _ hn => OMA.Aux_mo_141165.bound_mono k n (n + 1) hn (Nat.le_succ n),
    OMA.Aux_mo_141165.barrier 1 5 5 (by decide) (by decide) (by decide),
    OMA.Aux_mo_141165.barrier 3 7 24 (by decide) (by decide) (by decide),
    OMA.Aux_mo_141165.barrier 5 13 27 (by decide) (by decide) (by decide),
    OMA.Aux_mo_141165.witness_three, OMA.Aux_mo_141165.witness_four⟩
