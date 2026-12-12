import OMAStatements.S_mo_323540

namespace OMA.S_mo_323540

open scoped BigOperators

private lemma diag_left_zero {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (T : AlgCurv4 K)
    (i k l : Fin 4) : T.R i i k l = 0 := by
  have h := T.skew_left i i k l
  have h2r : (2 : K) * T.R i i k l = 0 := by
    calc
      (2 : K) * T.R i i k l = T.R i i k l + T.R i i k l := by ring
      _ = T.R i i k l + (-T.R i i k l) := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2r).resolve_left h2

private lemma diag_right_zero {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (T : AlgCurv4 K)
    (i j k : Fin 4) : T.R i j k k = 0 := by
  rw [T.pair_symm]
  exact diag_left_zero h2 T k i j

/-- Collapse a 2-index sum of a symmetric function of a skew pair `i, j : Fin 4` to 6 pairs. -/
private lemma sum_pair_symm {K : Type} [CommRing K] (G : Fin 4 → Fin 4 → K)
    (hdiag : ∀ i, G i i = 0) (hsym : ∀ i j, G j i = G i j) :
    (∑ i : Fin 4, ∑ j : Fin 4, G i j) =
    2 * (G 0 1 + G 0 2 + G 0 3 + G 1 2 + G 1 3 + G 2 3) := by
  simp only [Fin.sum_univ_four]
  rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3]
  rw [hsym 0 1, hsym 0 2, hsym 0 3, hsym 1 2, hsym 1 3, hsym 2 3]
  ring

private lemma lc_skew_left {K : Type} [CommRing K] (i j k l : Fin 4) :
    (leviCivita4 j i k l : K) = -(leviCivita4 i j k l : K) := by
  have hz : leviCivita4 j i k l = -leviCivita4 i j k l := by revert i j k l; decide
  have hc := congrArg (Int.cast (R := K)) hz
  simpa only [Int.cast_neg] using hc

private lemma lc_skew_right {K : Type} [CommRing K] (i j k l : Fin 4) :
    (leviCivita4 i j l k : K) = -(leviCivita4 i j k l : K) := by
  have hz : leviCivita4 i j l k = -leviCivita4 i j k l := by revert i j k l; decide
  have hc := congrArg (Int.cast (R := K)) hz
  simpa only [Int.cast_neg] using hc

private lemma lc_diag_left {K : Type} [CommRing K] (i k l : Fin 4) :
    (leviCivita4 i i k l : K) = 0 := by
  have hz : leviCivita4 i i k l = 0 := by revert i k l; decide
  have hc := congrArg (Int.cast (R := K)) hz
  simpa only [Int.cast_zero] using hc

private lemma lc_diag_right {K : Type} [CommRing K] (i j k : Fin 4) :
    (leviCivita4 i j k k : K) = 0 := by
  have hz : leviCivita4 i j k k = 0 := by revert i j k; decide
  have hc := congrArg (Int.cast (R := K)) hz
  simpa only [Int.cast_zero] using hc

private lemma lc_eval {K : Type} [CommRing K] (i j k l : Fin 4) (v : ℤ)
    (hv : leviCivita4 i j k l = v) : (leviCivita4 i j k l : K) = (v : K) :=
  congrArg (Int.cast (R := K)) hv

/-- Collapse a 4-index Levi-Civita contraction of a bi-skew-symmetric tensor to 6 terms. -/
private lemma sum_leviCivita4 {K : Type} [CommRing K]
    (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → K)
    (h1 : ∀ i j k l, F j i k l = -F i j k l)
    (h2 : ∀ i j k l, F i j l k = -F i j k l) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      (leviCivita4 i j k l : K) * F i j k l) =
    4 * (F 0 1 2 3 - F 0 2 1 3 + F 0 3 1 2 + F 2 3 0 1 - F 1 3 0 2 + F 1 2 0 3) := by
  have hinner : ∀ i j : Fin 4,
      (∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 i j k l : K) * F i j k l) =
      2 * ((leviCivita4 i j 0 1 : K) * F i j 0 1 + (leviCivita4 i j 0 2 : K) * F i j 0 2 +
           (leviCivita4 i j 0 3 : K) * F i j 0 3 + (leviCivita4 i j 1 2 : K) * F i j 1 2 +
           (leviCivita4 i j 1 3 : K) * F i j 1 3 + (leviCivita4 i j 2 3 : K) * F i j 2 3) := by
    intro i j
    exact sum_pair_symm (fun k l => (leviCivita4 i j k l : K) * F i j k l)
      (fun k => by rw [lc_diag_right, zero_mul])
      (fun k l => by rw [lc_skew_right, h2]; ring)
  have houter :
      (∑ i : Fin 4, ∑ j : Fin 4,
        (∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 i j k l : K) * F i j k l)) =
      2 * ((∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 0 1 k l : K) * F 0 1 k l) +
           (∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 0 2 k l : K) * F 0 2 k l) +
           (∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 0 3 k l : K) * F 0 3 k l) +
           (∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 1 2 k l : K) * F 1 2 k l) +
           (∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 1 3 k l : K) * F 1 3 k l) +
           (∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 2 3 k l : K) * F 2 3 k l)) := by
    exact sum_pair_symm (fun i j => ∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 i j k l : K) * F i j k l)
      (fun i => by
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
        rw [lc_diag_left, zero_mul])
      (fun i j => by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [lc_skew_left, h1]; ring)
  rw [houter, hinner 0 1, hinner 0 2, hinner 0 3, hinner 1 2, hinner 1 3, hinner 2 3]
  have e01_01 : (leviCivita4 0 1 0 1 : K) = 0 := by simpa using lc_eval (K := K) 0 1 0 1 0 (by decide)
  have e01_02 : (leviCivita4 0 1 0 2 : K) = 0 := by simpa using lc_eval (K := K) 0 1 0 2 0 (by decide)
  have e01_03 : (leviCivita4 0 1 0 3 : K) = 0 := by simpa using lc_eval (K := K) 0 1 0 3 0 (by decide)
  have e01_12 : (leviCivita4 0 1 1 2 : K) = 0 := by simpa using lc_eval (K := K) 0 1 1 2 0 (by decide)
  have e01_13 : (leviCivita4 0 1 1 3 : K) = 0 := by simpa using lc_eval (K := K) 0 1 1 3 0 (by decide)
  have e01_23 : (leviCivita4 0 1 2 3 : K) = 1 := by simpa using lc_eval (K := K) 0 1 2 3 1 (by decide)
  have e02_01 : (leviCivita4 0 2 0 1 : K) = 0 := by simpa using lc_eval (K := K) 0 2 0 1 0 (by decide)
  have e02_02 : (leviCivita4 0 2 0 2 : K) = 0 := by simpa using lc_eval (K := K) 0 2 0 2 0 (by decide)
  have e02_03 : (leviCivita4 0 2 0 3 : K) = 0 := by simpa using lc_eval (K := K) 0 2 0 3 0 (by decide)
  have e02_12 : (leviCivita4 0 2 1 2 : K) = 0 := by simpa using lc_eval (K := K) 0 2 1 2 0 (by decide)
  have e02_13 : (leviCivita4 0 2 1 3 : K) = -1 := by simpa using lc_eval (K := K) 0 2 1 3 (-1) (by decide)
  have e02_23 : (leviCivita4 0 2 2 3 : K) = 0 := by simpa using lc_eval (K := K) 0 2 2 3 0 (by decide)
  have e03_01 : (leviCivita4 0 3 0 1 : K) = 0 := by simpa using lc_eval (K := K) 0 3 0 1 0 (by decide)
  have e03_02 : (leviCivita4 0 3 0 2 : K) = 0 := by simpa using lc_eval (K := K) 0 3 0 2 0 (by decide)
  have e03_03 : (leviCivita4 0 3 0 3 : K) = 0 := by simpa using lc_eval (K := K) 0 3 0 3 0 (by decide)
  have e03_12 : (leviCivita4 0 3 1 2 : K) = 1 := by simpa using lc_eval (K := K) 0 3 1 2 1 (by decide)
  have e03_13 : (leviCivita4 0 3 1 3 : K) = 0 := by simpa using lc_eval (K := K) 0 3 1 3 0 (by decide)
  have e03_23 : (leviCivita4 0 3 2 3 : K) = 0 := by simpa using lc_eval (K := K) 0 3 2 3 0 (by decide)
  have e12_01 : (leviCivita4 1 2 0 1 : K) = 0 := by simpa using lc_eval (K := K) 1 2 0 1 0 (by decide)
  have e12_02 : (leviCivita4 1 2 0 2 : K) = 0 := by simpa using lc_eval (K := K) 1 2 0 2 0 (by decide)
  have e12_03 : (leviCivita4 1 2 0 3 : K) = 1 := by simpa using lc_eval (K := K) 1 2 0 3 1 (by decide)
  have e12_12 : (leviCivita4 1 2 1 2 : K) = 0 := by simpa using lc_eval (K := K) 1 2 1 2 0 (by decide)
  have e12_13 : (leviCivita4 1 2 1 3 : K) = 0 := by simpa using lc_eval (K := K) 1 2 1 3 0 (by decide)
  have e12_23 : (leviCivita4 1 2 2 3 : K) = 0 := by simpa using lc_eval (K := K) 1 2 2 3 0 (by decide)
  have e13_01 : (leviCivita4 1 3 0 1 : K) = 0 := by simpa using lc_eval (K := K) 1 3 0 1 0 (by decide)
  have e13_02 : (leviCivita4 1 3 0 2 : K) = -1 := by simpa using lc_eval (K := K) 1 3 0 2 (-1) (by decide)
  have e13_03 : (leviCivita4 1 3 0 3 : K) = 0 := by simpa using lc_eval (K := K) 1 3 0 3 0 (by decide)
  have e13_12 : (leviCivita4 1 3 1 2 : K) = 0 := by simpa using lc_eval (K := K) 1 3 1 2 0 (by decide)
  have e13_13 : (leviCivita4 1 3 1 3 : K) = 0 := by simpa using lc_eval (K := K) 1 3 1 3 0 (by decide)
  have e13_23 : (leviCivita4 1 3 2 3 : K) = 0 := by simpa using lc_eval (K := K) 1 3 2 3 0 (by decide)
  have e23_01 : (leviCivita4 2 3 0 1 : K) = 1 := by simpa using lc_eval (K := K) 2 3 0 1 1 (by decide)
  have e23_02 : (leviCivita4 2 3 0 2 : K) = 0 := by simpa using lc_eval (K := K) 2 3 0 2 0 (by decide)
  have e23_03 : (leviCivita4 2 3 0 3 : K) = 0 := by simpa using lc_eval (K := K) 2 3 0 3 0 (by decide)
  have e23_12 : (leviCivita4 2 3 1 2 : K) = 0 := by simpa using lc_eval (K := K) 2 3 1 2 0 (by decide)
  have e23_13 : (leviCivita4 2 3 1 3 : K) = 0 := by simpa using lc_eval (K := K) 2 3 1 3 0 (by decide)
  have e23_23 : (leviCivita4 2 3 2 3 : K) = 0 := by simpa using lc_eval (K := K) 2 3 2 3 0 (by decide)
  rw [e01_01, e01_02, e01_03, e01_12, e01_13, e01_23,
      e02_01, e02_02, e02_03, e02_12, e02_13, e02_23,
      e03_01, e03_02, e03_03, e03_12, e03_13, e03_23,
      e12_01, e12_02, e12_03, e12_12, e12_13, e12_23,
      e13_01, e13_02, e13_03, e13_12, e13_13, e13_23,
      e23_01, e23_02, e23_03, e23_12, e23_13, e23_23]
  ring

private lemma eulerForm4_reduced {K : Type} [CommRing K] (T : AlgCurv4 K) :
    eulerForm4 T =
      16 * (
        (T.R 0 1 0 1 * T.R 2 3 2 3 - T.R 0 1 0 2 * T.R 2 3 1 3 + T.R 0 1 0 3 * T.R 2 3 1 2 +
         T.R 0 1 2 3 * T.R 2 3 0 1 - T.R 0 1 1 3 * T.R 2 3 0 2 + T.R 0 1 1 2 * T.R 2 3 0 3) -
        (T.R 0 2 0 1 * T.R 1 3 2 3 - T.R 0 2 0 2 * T.R 1 3 1 3 + T.R 0 2 0 3 * T.R 1 3 1 2 +
         T.R 0 2 2 3 * T.R 1 3 0 1 - T.R 0 2 1 3 * T.R 1 3 0 2 + T.R 0 2 1 2 * T.R 1 3 0 3) +
        (T.R 0 3 0 1 * T.R 1 2 2 3 - T.R 0 3 0 2 * T.R 1 2 1 3 + T.R 0 3 0 3 * T.R 1 2 1 2 +
         T.R 0 3 2 3 * T.R 1 2 0 1 - T.R 0 3 1 3 * T.R 1 2 0 2 + T.R 0 3 1 2 * T.R 1 2 0 3) +
        (T.R 2 3 0 1 * T.R 0 1 2 3 - T.R 2 3 0 2 * T.R 0 1 1 3 + T.R 2 3 0 3 * T.R 0 1 1 2 +
         T.R 2 3 2 3 * T.R 0 1 0 1 - T.R 2 3 1 3 * T.R 0 1 0 2 + T.R 2 3 1 2 * T.R 0 1 0 3) -
        (T.R 1 3 0 1 * T.R 0 2 2 3 - T.R 1 3 0 2 * T.R 0 2 1 3 + T.R 1 3 0 3 * T.R 0 2 1 2 +
         T.R 1 3 2 3 * T.R 0 2 0 1 - T.R 1 3 1 3 * T.R 0 2 0 2 + T.R 1 3 1 2 * T.R 0 2 0 3) +
        (T.R 1 2 0 1 * T.R 0 3 2 3 - T.R 1 2 0 2 * T.R 0 3 1 3 + T.R 1 2 0 3 * T.R 0 3 1 2 +
         T.R 1 2 2 3 * T.R 0 3 0 1 - T.R 1 2 1 3 * T.R 0 3 0 2 + T.R 1 2 1 2 * T.R 0 3 0 3)) := by
  let Inner : Fin 4 → Fin 4 → Fin 4 → Fin 4 → K := fun i j k l =>
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (leviCivita4 a b c d : K) * (T.R i j a b * T.R k l c d)
  have heuler : eulerForm4 T =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        (leviCivita4 i j k l : K) * Inner i j k l := by
    dsimp only [eulerForm4, Inner]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have hInner_eq : ∀ i j k l : Fin 4,
      Inner i j k l =
        4 * (T.R i j 0 1 * T.R k l 2 3 - T.R i j 0 2 * T.R k l 1 3 +
             T.R i j 0 3 * T.R k l 1 2 + T.R i j 2 3 * T.R k l 0 1 -
             T.R i j 1 3 * T.R k l 0 2 + T.R i j 1 2 * T.R k l 0 3) := by
    intro i j k l
    exact sum_leviCivita4 (fun a b c d => T.R i j a b * T.R k l c d)
      (fun a b c d => by rw [T.skew_right i j a b]; ring)
      (fun a b c d => by rw [T.skew_right k l c d]; ring)
  have hInner_l : ∀ i j k l, Inner j i k l = -Inner i j k l := by
    intro i j k l
    rw [hInner_eq, hInner_eq]
    rw [T.skew_left i j 0 1, T.skew_left i j 0 2, T.skew_left i j 0 3,
        T.skew_left i j 2 3, T.skew_left i j 1 3, T.skew_left i j 1 2]
    ring
  have hInner_r : ∀ i j k l, Inner i j l k = -Inner i j k l := by
    intro i j k l
    rw [hInner_eq, hInner_eq]
    rw [T.skew_left k l 2 3, T.skew_left k l 1 3, T.skew_left k l 1 2,
        T.skew_left k l 0 1, T.skew_left k l 0 2, T.skew_left k l 0 3]
    ring
  rw [heuler, sum_leviCivita4 Inner hInner_l hInner_r]
  simp only [hInner_eq]
  ring

private lemma pontForm4_reduced {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (T : AlgCurv4 K) :
    pontForm4 T =
      8 * (
        (T.R 0 1 0 1 * T.R 0 1 2 3 - T.R 0 1 0 2 * T.R 0 1 1 3 + T.R 0 1 0 3 * T.R 0 1 1 2 +
         T.R 0 1 2 3 * T.R 0 1 0 1 - T.R 0 1 1 3 * T.R 0 1 0 2 + T.R 0 1 1 2 * T.R 0 1 0 3) +
        (T.R 0 2 0 1 * T.R 0 2 2 3 - T.R 0 2 0 2 * T.R 0 2 1 3 + T.R 0 2 0 3 * T.R 0 2 1 2 +
         T.R 0 2 2 3 * T.R 0 2 0 1 - T.R 0 2 1 3 * T.R 0 2 0 2 + T.R 0 2 1 2 * T.R 0 2 0 3) +
        (T.R 0 3 0 1 * T.R 0 3 2 3 - T.R 0 3 0 2 * T.R 0 3 1 3 + T.R 0 3 0 3 * T.R 0 3 1 2 +
         T.R 0 3 2 3 * T.R 0 3 0 1 - T.R 0 3 1 3 * T.R 0 3 0 2 + T.R 0 3 1 2 * T.R 0 3 0 3) +
        (T.R 1 2 0 1 * T.R 1 2 2 3 - T.R 1 2 0 2 * T.R 1 2 1 3 + T.R 1 2 0 3 * T.R 1 2 1 2 +
         T.R 1 2 2 3 * T.R 1 2 0 1 - T.R 1 2 1 3 * T.R 1 2 0 2 + T.R 1 2 1 2 * T.R 1 2 0 3) +
        (T.R 1 3 0 1 * T.R 1 3 2 3 - T.R 1 3 0 2 * T.R 1 3 1 3 + T.R 1 3 0 3 * T.R 1 3 1 2 +
         T.R 1 3 2 3 * T.R 1 3 0 1 - T.R 1 3 1 3 * T.R 1 3 0 2 + T.R 1 3 1 2 * T.R 1 3 0 3) +
        (T.R 2 3 0 1 * T.R 2 3 2 3 - T.R 2 3 0 2 * T.R 2 3 1 3 + T.R 2 3 0 3 * T.R 2 3 1 2 +
         T.R 2 3 2 3 * T.R 2 3 0 1 - T.R 2 3 1 3 * T.R 2 3 0 2 + T.R 2 3 1 2 * T.R 2 3 0 3)) := by
  let Inner : Fin 4 → Fin 4 → K := fun i j =>
    ∑ k : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
      (leviCivita4 k l a b : K) * (T.R i j k l * T.R i j a b)
  have hpont : pontForm4 T = ∑ i : Fin 4, ∑ j : Fin 4, Inner i j := by
    dsimp only [pontForm4, Inner]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hInner_eq : ∀ i j : Fin 4,
      Inner i j =
        4 * (T.R i j 0 1 * T.R i j 2 3 - T.R i j 0 2 * T.R i j 1 3 +
             T.R i j 0 3 * T.R i j 1 2 + T.R i j 2 3 * T.R i j 0 1 -
             T.R i j 1 3 * T.R i j 0 2 + T.R i j 1 2 * T.R i j 0 3) := by
    intro i j
    exact sum_leviCivita4 (fun k l a b => T.R i j k l * T.R i j a b)
      (fun k l a b => by rw [T.skew_right i j k l]; ring)
      (fun k l a b => by rw [T.skew_right i j a b]; ring)
  rw [hpont, sum_pair_symm Inner]
  · simp only [hInner_eq]
    ring
  · intro i
    rw [hInner_eq]
    simp only [diag_left_zero h2 T]
    ring
  · intro i j
    rw [hInner_eq, hInner_eq]
    rw [T.skew_left i j 0 1, T.skew_left i j 0 2, T.skew_left i j 0 3,
        T.skew_left i j 1 2, T.skew_left i j 1 3, T.skew_left i j 2 3]
    ring

private lemma normCurvSq4_reduced {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (T : AlgCurv4 K) :
    normCurvSq4 T =
      4 * (
        (T.R 0 1 0 1 ^ 2 + T.R 0 1 0 2 ^ 2 + T.R 0 1 0 3 ^ 2 +
         T.R 0 1 1 2 ^ 2 + T.R 0 1 1 3 ^ 2 + T.R 0 1 2 3 ^ 2) +
        (T.R 0 2 0 1 ^ 2 + T.R 0 2 0 2 ^ 2 + T.R 0 2 0 3 ^ 2 +
         T.R 0 2 1 2 ^ 2 + T.R 0 2 1 3 ^ 2 + T.R 0 2 2 3 ^ 2) +
        (T.R 0 3 0 1 ^ 2 + T.R 0 3 0 2 ^ 2 + T.R 0 3 0 3 ^ 2 +
         T.R 0 3 1 2 ^ 2 + T.R 0 3 1 3 ^ 2 + T.R 0 3 2 3 ^ 2) +
        (T.R 1 2 0 1 ^ 2 + T.R 1 2 0 2 ^ 2 + T.R 1 2 0 3 ^ 2 +
         T.R 1 2 1 2 ^ 2 + T.R 1 2 1 3 ^ 2 + T.R 1 2 2 3 ^ 2) +
        (T.R 1 3 0 1 ^ 2 + T.R 1 3 0 2 ^ 2 + T.R 1 3 0 3 ^ 2 +
         T.R 1 3 1 2 ^ 2 + T.R 1 3 1 3 ^ 2 + T.R 1 3 2 3 ^ 2) +
        (T.R 2 3 0 1 ^ 2 + T.R 2 3 0 2 ^ 2 + T.R 2 3 0 3 ^ 2 +
         T.R 2 3 1 2 ^ 2 + T.R 2 3 1 3 ^ 2 + T.R 2 3 2 3 ^ 2)) := by
  let Inner : Fin 4 → Fin 4 → K := fun i j =>
    ∑ k : Fin 4, ∑ l : Fin 4, T.R i j k l * T.R i j k l
  have hInner_eq : ∀ i j : Fin 4,
      Inner i j =
        2 * (T.R i j 0 1 ^ 2 + T.R i j 0 2 ^ 2 + T.R i j 0 3 ^ 2 +
             T.R i j 1 2 ^ 2 + T.R i j 1 3 ^ 2 + T.R i j 2 3 ^ 2) := by
    intro i j
    rw [show Inner i j = ∑ k : Fin 4, ∑ l : Fin 4, T.R i j k l * T.R i j k l from rfl]
    rw [sum_pair_symm (fun k l => T.R i j k l * T.R i j k l)]
    · ring
    · intro k; rw [diag_right_zero h2 T, zero_mul]
    · intro k l; rw [T.skew_right]; ring
  change (∑ i : Fin 4, ∑ j : Fin 4, Inner i j) = _
  rw [sum_pair_symm Inner]
  · simp only [hInner_eq]
    ring
  · intro i
    rw [hInner_eq]
    simp only [diag_left_zero h2 T]
    ring
  · intro i j
    rw [hInner_eq, hInner_eq]
    rw [T.skew_left i j 0 1, T.skew_left i j 0 2, T.skew_left i j 0 3,
        T.skew_left i j 1 2, T.skew_left i j 1 3, T.skew_left i j 2 3]
    ring

/-- Part 1: Chern-Gauss-Bonnet Pfaffian identity on all 4D algebraic curvature tensors. -/
lemma gauss_bonnet_4d (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (T : AlgCurv4 K) :
    eulerForm4 T = 4 * (normCurvSq4 T - 4 * normRicciSq4 T + (scalar4 T) ^ 2) := by
  rw [eulerForm4_reduced T, normCurvSq4_reduced h2 T]
  dsimp only [normRicciSq4, scalar4, ricci4]
  simp only [Fin.sum_univ_four]
  -- Normalize all T.R entries to the 21 upper-triangular ordered-pair entries
  have hd : ∀ i k l, T.R i i k l = 0 := diag_left_zero h2 T
  have hdr : ∀ i j k, T.R i j k k = 0 := diag_right_zero h2 T
  -- Rewrite every non-canonical entry in terms of the 21 canonical entries
  simp only [hd, hdr]
  have e1 : T.R 1 0 1 0 = T.R 0 1 0 1 := by rw [T.skew_left 0 1, T.skew_right 0 1 0 1, neg_neg]
  have e2 : T.R 2 0 2 0 = T.R 0 2 0 2 := by rw [T.skew_left 0 2, T.skew_right 0 2 0 2, neg_neg]
  have e3 : T.R 3 0 3 0 = T.R 0 3 0 3 := by rw [T.skew_left 0 3, T.skew_right 0 3 0 3, neg_neg]
  have e4 : T.R 2 1 2 1 = T.R 1 2 1 2 := by rw [T.skew_left 1 2, T.skew_right 1 2 1 2, neg_neg]
  have e5 : T.R 3 1 3 1 = T.R 1 3 1 3 := by rw [T.skew_left 1 3, T.skew_right 1 3 1 3, neg_neg]
  have e6 : T.R 3 2 3 2 = T.R 2 3 2 3 := by rw [T.skew_left 2 3, T.skew_right 2 3 2 3, neg_neg]
  -- Off-diagonal Ricci entries
  have r01a : T.R 2 0 2 1 = T.R 0 2 1 2 := by rw [T.skew_left 0 2, T.skew_right 0 2 1 2, neg_neg]
  have r01b : T.R 3 0 3 1 = T.R 0 3 1 3 := by rw [T.skew_left 0 3, T.skew_right 0 3 1 3, neg_neg]
  have r10a : T.R 2 1 2 0 = T.R 0 2 1 2 := by rw [T.pair_symm, r01a]
  have r10b : T.R 3 1 3 0 = T.R 0 3 1 3 := by rw [T.pair_symm, r01b]
  have r02a : T.R 1 0 1 2 = -T.R 0 1 1 2 := by rw [T.skew_left 0 1]
  have r02b : T.R 3 0 3 2 = T.R 0 3 2 3 := by rw [T.skew_left 0 3, T.skew_right 0 3 2 3, neg_neg]
  have r20a : T.R 1 2 1 0 = -T.R 0 1 1 2 := by rw [T.pair_symm, r02a]
  have r20b : T.R 3 2 3 0 = T.R 0 3 2 3 := by rw [T.pair_symm, r02b]
  have r03a : T.R 1 0 1 3 = -T.R 0 1 1 3 := by rw [T.skew_left 0 1]
  have r03b : T.R 2 0 2 3 = -T.R 0 2 2 3 := by rw [T.skew_left 0 2]
  have r30a : T.R 1 3 1 0 = -T.R 0 1 1 3 := by rw [T.pair_symm, r03a]
  have r30b : T.R 2 3 2 0 = -T.R 0 2 2 3 := by rw [T.pair_symm, r03b]
  have r12a : T.R 3 1 3 2 = T.R 1 3 2 3 := by rw [T.skew_left 1 3, T.skew_right 1 3 2 3, neg_neg]
  have r21a : T.R 3 2 3 1 = T.R 1 3 2 3 := by rw [T.pair_symm, r12a]
  have r13a : T.R 2 1 2 3 = -T.R 1 2 2 3 := by rw [T.skew_left 1 2]
  have r31a : T.R 2 3 2 1 = -T.R 1 2 2 3 := by rw [T.pair_symm, r13a]
  -- Pair symmetry to reduce 36 to 21
  have p1 : T.R 0 2 0 1 = T.R 0 1 0 2 := T.pair_symm 0 1 0 2
  have p2 : T.R 0 3 0 1 = T.R 0 1 0 3 := T.pair_symm 0 1 0 3
  have p3 : T.R 1 2 0 1 = T.R 0 1 1 2 := T.pair_symm 0 1 1 2
  have p4 : T.R 1 3 0 1 = T.R 0 1 1 3 := T.pair_symm 0 1 1 3
  have p5 : T.R 2 3 0 1 = T.R 0 1 2 3 := T.pair_symm 0 1 2 3
  have p6 : T.R 0 3 0 2 = T.R 0 2 0 3 := T.pair_symm 0 2 0 3
  have p7 : T.R 1 2 0 2 = T.R 0 2 1 2 := T.pair_symm 0 2 1 2
  have p8 : T.R 1 3 0 2 = T.R 0 2 1 3 := T.pair_symm 0 2 1 3
  have p9 : T.R 2 3 0 2 = T.R 0 2 2 3 := T.pair_symm 0 2 2 3
  have p10 : T.R 1 2 0 3 = T.R 0 3 1 2 := T.pair_symm 0 3 1 2
  have p11 : T.R 1 3 0 3 = T.R 0 3 1 3 := T.pair_symm 0 3 1 3
  have p12 : T.R 2 3 0 3 = T.R 0 3 2 3 := T.pair_symm 0 3 2 3
  have p13 : T.R 1 3 1 2 = T.R 1 2 1 3 := T.pair_symm 1 2 1 3
  have p14 : T.R 2 3 1 2 = T.R 1 2 2 3 := T.pair_symm 1 2 2 3
  have p15 : T.R 2 3 1 3 = T.R 1 3 2 3 := T.pair_symm 1 3 2 3
  rw [e1, e2, e3, e4, e5, e6, r01a, r01b, r10a, r10b, r02a, r02b, r20a, r20b,
      r03a, r03b, r30a, r30b, r12a, r21a, r13a, r31a,
      p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15]
  ring

private lemma reflectSign_sq {K : Type} [CommRing K] (i : Fin 4) :
    (reflectSign i : K) * (reflectSign i : K) = 1 := by
  have hz : reflectSign i * reflectSign i = 1 := by revert i; decide
  have hc := congrArg (Int.cast (R := K)) hz
  simpa only [Int.cast_mul, Int.cast_one] using hc

private lemma leviCivita4_reflectSign_prod {K : Type} [CommRing K] (i j k l : Fin 4) :
    (leviCivita4 i j k l : K) *
      ((reflectSign i : K) * (reflectSign j : K) * (reflectSign k : K) * (reflectSign l : K)) =
    -(leviCivita4 i j k l : K) := by
  have hz : leviCivita4 i j k l * (reflectSign i * reflectSign j * reflectSign k * reflectSign l) =
      -leviCivita4 i j k l := by
    revert i j k l
    decide
  have hcast := congrArg (Int.cast (R := K)) hz
  simpa only [Int.cast_mul, Int.cast_neg] using hcast

/-- Part 2: O(4) parity dichotomy under orientation-reversing reflection. -/
lemma reflection_parity (K : Type) [CommRing K] (T : AlgCurv4 K) :
    ∃ T' : AlgCurv4 K, IsReflected4 T T' ∧
      normCurvSq4 T' = normCurvSq4 T ∧
      normRicciSq4 T' = normRicciSq4 T ∧
      scalar4 T' = scalar4 T ∧
      eulerForm4 T' = eulerForm4 T ∧
      pontForm4 T' = -pontForm4 T := by
  let T' : AlgCurv4 K :=
    { R := fun i j k l =>
        (reflectSign i : K) * (reflectSign j : K) * (reflectSign k : K) * (reflectSign l : K) *
          T.R i j k l
      skew_left := fun i j k l => by rw [T.skew_left]; ring
      skew_right := fun i j k l => by rw [T.skew_right]; ring
      pair_symm := fun i j k l => by rw [T.pair_symm]; ring
      bianchi := fun i j k l => by
        have hb := T.bianchi i j k l
        calc
          (reflectSign i : K) * (reflectSign j : K) * (reflectSign k : K) * (reflectSign l : K) *
                T.R i j k l +
              (reflectSign i : K) * (reflectSign k : K) * (reflectSign l : K) * (reflectSign j : K) *
                T.R i k l j +
              (reflectSign i : K) * (reflectSign l : K) * (reflectSign j : K) * (reflectSign k : K) *
                T.R i l j k
            = (reflectSign i : K) * (reflectSign j : K) * (reflectSign k : K) * (reflectSign l : K) *
                (T.R i j k l + T.R i k l j + T.R i l j k) := by ring
          _ = 0 := by rw [hb, mul_zero] }
  have hRic : ∀ i j : Fin 4, ricci4 T' i j = (reflectSign i : K) * (reflectSign j : K) * ricci4 T i j := by
    intro i j
    dsimp only [ricci4, T']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (reflectSign k : K) * (reflectSign k : K) = 1 := reflectSign_sq k
    calc
      (reflectSign k : K) * (reflectSign i : K) * (reflectSign k : K) * (reflectSign j : K) *
          T.R k i k j
        = ((reflectSign k : K) * (reflectSign k : K)) *
            ((reflectSign i : K) * (reflectSign j : K) * T.R k i k j) := by ring
      _ = (reflectSign i : K) * (reflectSign j : K) * T.R k i k j := by rw [hk, one_mul]
  refine ⟨T', fun _ _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [normCurvSq4, T']
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    calc
      (reflectSign i : K) * (reflectSign j : K) * (reflectSign k : K) * (reflectSign l : K) *
            T.R i j k l *
          ((reflectSign i : K) * (reflectSign j : K) * (reflectSign k : K) * (reflectSign l : K) *
            T.R i j k l)
        = ((reflectSign i : K) * (reflectSign i : K)) *
          ((reflectSign j : K) * (reflectSign j : K)) *
          ((reflectSign k : K) * (reflectSign k : K)) *
          ((reflectSign l : K) * (reflectSign l : K)) * (T.R i j k l * T.R i j k l) := by ring
      _ = T.R i j k l * T.R i j k l := by
          rw [reflectSign_sq, reflectSign_sq, reflectSign_sq, reflectSign_sq]
          ring
  · dsimp only [normRicciSq4]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hRic i j]
    calc
      (reflectSign i : K) * (reflectSign j : K) * ricci4 T i j *
          ((reflectSign i : K) * (reflectSign j : K) * ricci4 T i j)
        = ((reflectSign i : K) * (reflectSign i : K)) *
          ((reflectSign j : K) * (reflectSign j : K)) * (ricci4 T i j * ricci4 T i j) := by ring
      _ = ricci4 T i j * ricci4 T i j := by rw [reflectSign_sq, reflectSign_sq]; ring
  · dsimp only [scalar4]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hRic i i, reflectSign_sq, one_mul]
  · dsimp only [eulerForm4, T']
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    have h1 := leviCivita4_reflectSign_prod (K := K) i j k l
    have h2 := leviCivita4_reflectSign_prod (K := K) a b c d
    calc
      (leviCivita4 i j k l : K) * (leviCivita4 a b c d : K) *
          ((reflectSign i : K) * (reflectSign j : K) * (reflectSign a : K) * (reflectSign b : K) *
            T.R i j a b) *
          ((reflectSign k : K) * (reflectSign l : K) * (reflectSign c : K) * (reflectSign d : K) *
            T.R k l c d)
        = ((leviCivita4 i j k l : K) *
            ((reflectSign i : K) * (reflectSign j : K) * (reflectSign k : K) * (reflectSign l : K))) *
          ((leviCivita4 a b c d : K) *
            ((reflectSign a : K) * (reflectSign b : K) * (reflectSign c : K) * (reflectSign d : K))) *
          T.R i j a b * T.R k l c d := by ring
      _ = (leviCivita4 i j k l : K) * (leviCivita4 a b c d : K) * T.R i j a b * T.R k l c d := by
          rw [h1, h2]
          ring
  · dsimp only [pontForm4, T']
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 := leviCivita4_reflectSign_prod (K := K) k l a b
    calc
      (leviCivita4 k l a b : K) *
          ((reflectSign i : K) * (reflectSign j : K) * (reflectSign k : K) * (reflectSign l : K) *
            T.R i j k l) *
          ((reflectSign i : K) * (reflectSign j : K) * (reflectSign a : K) * (reflectSign b : K) *
            T.R i j a b)
        = ((reflectSign i : K) * (reflectSign i : K)) *
          ((reflectSign j : K) * (reflectSign j : K)) *
          ((leviCivita4 k l a b : K) *
            ((reflectSign k : K) * (reflectSign l : K) * (reflectSign a : K) * (reflectSign b : K))) *
          T.R i j k l * T.R i j a b := by ring
      _ = -((leviCivita4 k l a b : K) * T.R i j k l * T.R i j a b) := by
          rw [reflectSign_sq, reflectSign_sq, h1]
          ring

/-! ### Four Explicit 4D Algebraic Curvature Tensors (`S^4`, `S^2 × R^2`, `W^+`, `W^-`) -/

private def constR (i j k l : Fin 4) : ℤ :=
  (if i = k ∧ j = l then 1 else 0) - (if i = l ∧ j = k then 1 else 0)

private def planeR (i j k l : Fin 4) : ℤ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then constR i j k l else 0

private def skewE1p (i j : Fin 4) : ℤ :=
  if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1
  else if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 2) then -1
  else 0

private def skewE2p (i j : Fin 4) : ℤ :=
  if (i = 0 ∧ j = 2) ∨ (i = 3 ∧ j = 1) then 1
  else if (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) then -1
  else 0

private def skewE1m (i j : Fin 4) : ℤ :=
  if (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 2) then 1
  else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) then -1
  else 0

private def skewE2m (i j : Fin 4) : ℤ :=
  if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 1
  else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then -1
  else 0

private def wPlusR (i j k l : Fin 4) : ℤ :=
  skewE1p i j * skewE1p k l - skewE2p i j * skewE2p k l

private def wMinusR (i j k l : Fin 4) : ℤ :=
  skewE1m i j * skewE1m k l - skewE2m i j * skewE2m k l

private def mkAlgCurvFromInt (K : Type) [CommRing K]
    (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℤ)
    (hsl : ∀ i j k l, f j i k l = -f i j k l)
    (hsr : ∀ i j k l, f i j l k = -f i j k l)
    (hps : ∀ i j k l, f k l i j = f i j k l)
    (hbi : ∀ i j k l, f i j k l + f i k l j + f i l j k = 0) : AlgCurv4 K where
  R i j k l := (f i j k l : K)
  skew_left i j k l := by
    have h := congrArg (Int.cast (R := K)) (hsl i j k l)
    simpa only [Int.cast_neg] using h
  skew_right i j k l := by
    have h := congrArg (Int.cast (R := K)) (hsr i j k l)
    simpa only [Int.cast_neg] using h
  pair_symm i j k l := congrArg (Int.cast (R := K)) (hps i j k l)
  bianchi i j k l := by
    have h := congrArg (Int.cast (R := K)) (hbi i j k l)
    simpa only [Int.cast_add, Int.cast_zero] using h

private abbrev curvConst (K : Type) [CommRing K] : AlgCurv4 K :=
  mkAlgCurvFromInt K constR (by decide) (by decide) (by decide) (by decide)

private abbrev curvPlane (K : Type) [CommRing K] : AlgCurv4 K :=
  mkAlgCurvFromInt K planeR (by decide) (by decide) (by decide) (by decide)

private abbrev curvWPlus (K : Type) [CommRing K] : AlgCurv4 K :=
  mkAlgCurvFromInt K wPlusR (by decide) (by decide) (by decide) (by decide)

private abbrev curvWMinus (K : Type) [CommRing K] : AlgCurv4 K :=
  mkAlgCurvFromInt K wMinusR (by decide) (by decide) (by decide) (by decide)

private lemma normCurvSq4_int (K : Type) [Field K] (h2 : (2 : K) ≠ 0)
    (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℤ)
    (hsl : ∀ i j k l, f j i k l = -f i j k l)
    (hsr : ∀ i j k l, f i j l k = -f i j k l)
    (hps : ∀ i j k l, f k l i j = f i j k l)
    (hbi : ∀ i j k l, f i j k l + f i k l j + f i l j k = 0)
    (v : ℤ)
    (hv : 4 * (
      (f 0 1 0 1 ^ 2 + f 0 1 0 2 ^ 2 + f 0 1 0 3 ^ 2 +
       f 0 1 1 2 ^ 2 + f 0 1 1 3 ^ 2 + f 0 1 2 3 ^ 2) +
      (f 0 2 0 1 ^ 2 + f 0 2 0 2 ^ 2 + f 0 2 0 3 ^ 2 +
       f 0 2 1 2 ^ 2 + f 0 2 1 3 ^ 2 + f 0 2 2 3 ^ 2) +
      (f 0 3 0 1 ^ 2 + f 0 3 0 2 ^ 2 + f 0 3 0 3 ^ 2 +
       f 0 3 1 2 ^ 2 + f 0 3 1 3 ^ 2 + f 0 3 2 3 ^ 2) +
      (f 1 2 0 1 ^ 2 + f 1 2 0 2 ^ 2 + f 1 2 0 3 ^ 2 +
       f 1 2 1 2 ^ 2 + f 1 2 1 3 ^ 2 + f 1 2 2 3 ^ 2) +
      (f 1 3 0 1 ^ 2 + f 1 3 0 2 ^ 2 + f 1 3 0 3 ^ 2 +
       f 1 3 1 2 ^ 2 + f 1 3 1 3 ^ 2 + f 1 3 2 3 ^ 2) +
      (f 2 3 0 1 ^ 2 + f 2 3 0 2 ^ 2 + f 2 3 0 3 ^ 2 +
       f 2 3 1 2 ^ 2 + f 2 3 1 3 ^ 2 + f 2 3 2 3 ^ 2)) = v) :
    normCurvSq4 (mkAlgCurvFromInt K f hsl hsr hps hbi) = (v : K) := by
  rw [normCurvSq4_reduced h2]
  dsimp only [mkAlgCurvFromInt]
  have hcast := congrArg (Int.cast (R := K)) hv
  simpa only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat] using hcast

private lemma normRicciSq4_int (K : Type) [CommRing K]
    (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℤ)
    (hsl : ∀ i j k l, f j i k l = -f i j k l)
    (hsr : ∀ i j k l, f i j l k = -f i j k l)
    (hps : ∀ i j k l, f k l i j = f i j k l)
    (hbi : ∀ i j k l, f i j k l + f i k l j + f i l j k = 0)
    (v : ℤ)
    (hv : (∑ i : Fin 4, ∑ j : Fin 4,
      (∑ k : Fin 4, f k i k j) * (∑ k : Fin 4, f k i k j)) = v) :
    normRicciSq4 (mkAlgCurvFromInt K f hsl hsr hps hbi) = (v : K) := by
  dsimp only [normRicciSq4, ricci4, mkAlgCurvFromInt]
  have hcast := congrArg (Int.cast (R := K)) hv
  simpa only [Int.cast_sum, Int.cast_mul] using hcast

private lemma scalar4_int (K : Type) [CommRing K]
    (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℤ)
    (hsl : ∀ i j k l, f j i k l = -f i j k l)
    (hsr : ∀ i j k l, f i j l k = -f i j k l)
    (hps : ∀ i j k l, f k l i j = f i j k l)
    (hbi : ∀ i j k l, f i j k l + f i k l j + f i l j k = 0)
    (v : ℤ)
    (hv : (∑ i : Fin 4, ∑ k : Fin 4, f k i k i) = v) :
    scalar4 (mkAlgCurvFromInt K f hsl hsr hps hbi) = (v : K) := by
  dsimp only [scalar4, ricci4, mkAlgCurvFromInt]
  have hcast := congrArg (Int.cast (R := K)) hv
  simpa only [Int.cast_sum] using hcast

private lemma pontForm4_int (K : Type) [Field K] (h2 : (2 : K) ≠ 0)
    (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℤ)
    (hsl : ∀ i j k l, f j i k l = -f i j k l)
    (hsr : ∀ i j k l, f i j l k = -f i j k l)
    (hps : ∀ i j k l, f k l i j = f i j k l)
    (hbi : ∀ i j k l, f i j k l + f i k l j + f i l j k = 0)
    (v : ℤ)
    (hv : 8 * (
      (f 0 1 0 1 * f 0 1 2 3 - f 0 1 0 2 * f 0 1 1 3 + f 0 1 0 3 * f 0 1 1 2 +
       f 0 1 2 3 * f 0 1 0 1 - f 0 1 1 3 * f 0 1 0 2 + f 0 1 1 2 * f 0 1 0 3) +
      (f 0 2 0 1 * f 0 2 2 3 - f 0 2 0 2 * f 0 2 1 3 + f 0 2 0 3 * f 0 2 1 2 +
       f 0 2 2 3 * f 0 2 0 1 - f 0 2 1 3 * f 0 2 0 2 + f 0 2 1 2 * f 0 2 0 3) +
      (f 0 3 0 1 * f 0 3 2 3 - f 0 3 0 2 * f 0 3 1 3 + f 0 3 0 3 * f 0 3 1 2 +
       f 0 3 2 3 * f 0 3 0 1 - f 0 3 1 3 * f 0 3 0 2 + f 0 3 1 2 * f 0 3 0 3) +
      (f 1 2 0 1 * f 1 2 2 3 - f 1 2 0 2 * f 1 2 1 3 + f 1 2 0 3 * f 1 2 1 2 +
       f 1 2 2 3 * f 1 2 0 1 - f 1 2 1 3 * f 1 2 0 2 + f 1 2 1 2 * f 1 2 0 3) +
      (f 1 3 0 1 * f 1 3 2 3 - f 1 3 0 2 * f 1 3 1 3 + f 1 3 0 3 * f 1 3 1 2 +
       f 1 3 2 3 * f 1 3 0 1 - f 1 3 1 3 * f 1 3 0 2 + f 1 3 1 2 * f 1 3 0 3) +
      (f 2 3 0 1 * f 2 3 2 3 - f 2 3 0 2 * f 2 3 1 3 + f 2 3 0 3 * f 2 3 1 2 +
       f 2 3 2 3 * f 2 3 0 1 - f 2 3 1 3 * f 2 3 0 2 + f 2 3 1 2 * f 2 3 0 3)) = v) :
    pontForm4 (mkAlgCurvFromInt K f hsl hsr hps hbi) = (v : K) := by
  rw [pontForm4_reduced h2]
  dsimp only [mkAlgCurvFromInt]
  have hcast := congrArg (Int.cast (R := K)) hv
  simpa only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat] using hcast

private lemma curvConst_vals (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    normCurvSq4 (curvConst K) = 24 ∧
    normRicciSq4 (curvConst K) = 36 ∧
    scalar4 (curvConst K) = 12 ∧
    pontForm4 (curvConst K) = 0 ∧
    eulerForm4 (curvConst K) = 96 := by
  have h1 : normCurvSq4 (curvConst K) = 24 := by
    simpa only [Int.cast_ofNat] using normCurvSq4_int K h2 constR _ _ _ _ 24 (by decide)
  have h2' : normRicciSq4 (curvConst K) = 36 := by
    simpa only [Int.cast_ofNat] using normRicciSq4_int K constR _ _ _ _ 36 (by decide)
  have h3 : scalar4 (curvConst K) = 12 := by
    simpa only [Int.cast_ofNat] using scalar4_int K constR _ _ _ _ 12 (by decide)
  have h4 : pontForm4 (curvConst K) = 0 := by
    simpa only [Int.cast_zero] using pontForm4_int K h2 constR _ _ _ _ 0 (by decide)
  have h5 : eulerForm4 (curvConst K) = 96 := by
    rw [gauss_bonnet_4d K h2, h1, h2', h3]; ring
  exact ⟨h1, h2', h3, h4, h5⟩

private lemma curvPlane_vals (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    normCurvSq4 (curvPlane K) = 4 ∧
    normRicciSq4 (curvPlane K) = 2 ∧
    scalar4 (curvPlane K) = 2 ∧
    pontForm4 (curvPlane K) = 0 ∧
    eulerForm4 (curvPlane K) = 0 := by
  have h1 : normCurvSq4 (curvPlane K) = 4 := by
    simpa only [Int.cast_ofNat] using normCurvSq4_int K h2 planeR _ _ _ _ 4 (by decide)
  have h2' : normRicciSq4 (curvPlane K) = 2 := by
    simpa only [Int.cast_ofNat] using normRicciSq4_int K planeR _ _ _ _ 2 (by decide)
  have h3 : scalar4 (curvPlane K) = 2 := by
    simpa only [Int.cast_ofNat] using scalar4_int K planeR _ _ _ _ 2 (by decide)
  have h4 : pontForm4 (curvPlane K) = 0 := by
    simpa only [Int.cast_zero] using pontForm4_int K h2 planeR _ _ _ _ 0 (by decide)
  have h5 : eulerForm4 (curvPlane K) = 0 := by
    rw [gauss_bonnet_4d K h2, h1, h2', h3]; ring
  exact ⟨h1, h2', h3, h4, h5⟩

private lemma curvWPlus_vals (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    normCurvSq4 (curvWPlus K) = 32 ∧
    normRicciSq4 (curvWPlus K) = 0 ∧
    scalar4 (curvWPlus K) = 0 ∧
    pontForm4 (curvWPlus K) = 64 ∧
    eulerForm4 (curvWPlus K) = 128 := by
  have h1 : normCurvSq4 (curvWPlus K) = 32 := by
    simpa only [Int.cast_ofNat] using normCurvSq4_int K h2 wPlusR _ _ _ _ 32 (by decide)
  have h2' : normRicciSq4 (curvWPlus K) = 0 := by
    simpa only [Int.cast_zero] using normRicciSq4_int K wPlusR _ _ _ _ 0 (by decide)
  have h3 : scalar4 (curvWPlus K) = 0 := by
    simpa only [Int.cast_zero] using scalar4_int K wPlusR _ _ _ _ 0 (by decide)
  have h4 : pontForm4 (curvWPlus K) = 64 := by
    simpa only [Int.cast_ofNat] using pontForm4_int K h2 wPlusR _ _ _ _ 64 (by decide)
  have h5 : eulerForm4 (curvWPlus K) = 128 := by
    rw [gauss_bonnet_4d K h2, h1, h2', h3]; ring
  exact ⟨h1, h2', h3, h4, h5⟩

private lemma curvWMinus_vals (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    normCurvSq4 (curvWMinus K) = 32 ∧
    normRicciSq4 (curvWMinus K) = 0 ∧
    scalar4 (curvWMinus K) = 0 ∧
    pontForm4 (curvWMinus K) = -64 ∧
    eulerForm4 (curvWMinus K) = 128 := by
  have h1 : normCurvSq4 (curvWMinus K) = 32 := by
    simpa only [Int.cast_ofNat] using normCurvSq4_int K h2 wMinusR _ _ _ _ 32 (by decide)
  have h2' : normRicciSq4 (curvWMinus K) = 0 := by
    simpa only [Int.cast_zero] using normRicciSq4_int K wMinusR _ _ _ _ 0 (by decide)
  have h3 : scalar4 (curvWMinus K) = 0 := by
    simpa only [Int.cast_zero] using scalar4_int K wMinusR _ _ _ _ 0 (by decide)
  have h4 : pontForm4 (curvWMinus K) = -64 := by
    simpa only [Int.cast_neg, Int.cast_ofNat] using pontForm4_int K h2 wMinusR _ _ _ _ (-64) (by decide)
  have h5 : eulerForm4 (curvWMinus K) = 128 := by
    rw [gauss_bonnet_4d K h2, h1, h2', h3]; ring
  exact ⟨h1, h2', h3, h4, h5⟩

/-- Part 3: Exact algebraic characterization of the Chern-Weil subspace in dimension 4. -/
lemma chern_weil_subspace_char (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (a b c d : K) :
    (∃ c₁ c₂ : K, ∀ T : AlgCurv4 K,
      a * normCurvSq4 T + b * normRicciSq4 T + c * (scalar4 T) ^ 2 + d * pontForm4 T =
        c₁ * eulerForm4 T + c₂ * pontForm4 T) ↔
    (b = -4 * a ∧ c = a) := by
  constructor
  · rintro ⟨c₁, c₂, hT⟩
    have hc := hT (curvConst K)
    have hp := hT (curvPlane K)
    have hwp := hT (curvWPlus K)
    have hwm := hT (curvWMinus K)
    obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := curvConst_vals K h2
    obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := curvPlane_vals K h2
    obtain ⟨hwp1, hwp2, hwp3, hwp4, hwp5⟩ := curvWPlus_vals K h2
    obtain ⟨hwm1, hwm2, hwm3, hwm4, hwm5⟩ := curvWMinus_vals K h2
    rw [hc1, hc2, hc3, hc4, hc5] at hc
    rw [hp1, hp2, hp3, hp4, hp5] at hp
    rw [hwp1, hwp2, hwp3, hwp4, hwp5] at hwp
    rw [hwm1, hwm2, hwm3, hwm4, hwm5] at hwm
    have h64 : (64 : K) ≠ 0 := by
      have : (64 : K) = (2 : K) ^ 6 := by ring
      rw [this]
      exact pow_ne_zero 6 h2
    have h36 : (36 : K) ≠ 0 := by
      have : (36 : K) = (2 : K) ^ 2 * (3 : K) ^ 2 := by ring
      rw [this]
      exact mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 2 h3)
    have ha4c1 : a = 4 * c₁ := by
      have hsum : (64 : K) * (a - 4 * c₁) = 0 := by
        calc
          (64 : K) * (a - 4 * c₁)
            = (a * 32 + b * 0 + c * 0 ^ 2 + d * 64 - (c₁ * 128 + c₂ * 64)) +
              (a * 32 + b * 0 + c * 0 ^ 2 + d * (-64) - (c₁ * 128 + c₂ * (-64))) := by ring
          _ = 0 := by rw [hwp, hwm]; ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left h64)
    have hb4c : b = -4 * c := by
      have hbc : (36 : K) * (b + 4 * c) = 0 := by
        calc
          (36 : K) * (b + 4 * c)
            = (a * 24 + b * 36 + c * 12 ^ 2 + d * 0) - (c₁ * 96 + c₂ * 0) -
              24 * (a - 4 * c₁) := by ring
          _ = 0 := by rw [hc, ha4c1]; ring
      rw [neg_mul]; exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hbc).resolve_left h36)
    have hca : c = a := by
      have h4 : (4 : K) ≠ 0 := by
        have : (4 : K) = (2 : K) ^ 2 := by ring
        rw [this]
        exact pow_ne_zero 2 h2
      have hca0 : (4 : K) * (a - c) = 0 := by
        calc
          (4 : K) * (a - c)
            = (a * 4 + b * 2 + c * 2 ^ 2 + d * 0) - (c₁ * 0 + c₂ * 0) - 2 * (b + 4 * c) := by ring
          _ = 0 := by rw [hp, hb4c]; ring
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hca0).resolve_left h4)).symm
    exact ⟨by rw [hb4c, hca], hca⟩
  · rintro ⟨hb, hc⟩
    refine ⟨a / 4, d, fun T => ?_⟩
    rw [gauss_bonnet_4d K h2 T, hb, hc]
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = (2 : K) ^ 2 := by ring
      rw [this]
      exact pow_ne_zero 2 h2
    have ha4 : a / 4 * 4 = a := div_mul_cancel₀ a h4
    calc
      a * normCurvSq4 T + -4 * a * normRicciSq4 T + a * scalar4 T ^ 2 + d * pontForm4 T
        = (a / 4 * 4) * (normCurvSq4 T - 4 * normRicciSq4 T + scalar4 T ^ 2) + d * pontForm4 T := by
            rw [ha4]; ring
      _ = a / 4 * (4 * (normCurvSq4 T - 4 * normRicciSq4 T + scalar4 T ^ 2)) + d * pontForm4 T := by
            ring

/-- Part 4: Strict containment (type (2) strictly larger than type (1)). -/
lemma strict_containment (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (¬ ∃ c₁ c₂ : K, ∀ T : AlgCurv4 K, normCurvSq4 T = c₁ * eulerForm4 T + c₂ * pontForm4 T) ∧
    (¬ ∃ c₁ c₂ : K, ∀ T : AlgCurv4 K, normRicciSq4 T = c₁ * eulerForm4 T + c₂ * pontForm4 T) ∧
    (¬ ∃ c₁ c₂ : K, ∀ T : AlgCurv4 K, (scalar4 T) ^ 2 = c₁ * eulerForm4 T + c₂ * pontForm4 T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h' : ∃ c₁ c₂ : K, ∀ T : AlgCurv4 K,
        1 * normCurvSq4 T + 0 * normRicciSq4 T + 0 * (scalar4 T) ^ 2 + 0 * pontForm4 T =
          c₁ * eulerForm4 T + c₂ * pontForm4 T := by
      rcases h with ⟨c₁, c₂, hT⟩
      exact ⟨c₁, c₂, fun T => by simpa using hT T⟩
    have ⟨_, h01⟩ := (chern_weil_subspace_char K h2 h3 1 0 0 0).mp h'
    exact zero_ne_one h01
  · intro h
    have h' : ∃ c₁ c₂ : K, ∀ T : AlgCurv4 K,
        0 * normCurvSq4 T + 1 * normRicciSq4 T + 0 * (scalar4 T) ^ 2 + 0 * pontForm4 T =
          c₁ * eulerForm4 T + c₂ * pontForm4 T := by
      rcases h with ⟨c₁, c₂, hT⟩
      exact ⟨c₁, c₂, fun T => by simpa using hT T⟩
    have ⟨h10, _⟩ := (chern_weil_subspace_char K h2 h3 0 1 0 0).mp h'
    rw [mul_zero] at h10
    exact one_ne_zero h10
  · intro h
    have h' : ∃ c₁ c₂ : K, ∀ T : AlgCurv4 K,
        0 * normCurvSq4 T + 0 * normRicciSq4 T + 1 * (scalar4 T) ^ 2 + 0 * pontForm4 T =
          c₁ * eulerForm4 T + c₂ * pontForm4 T := by
      rcases h with ⟨c₁, c₂, hT⟩
      exact ⟨c₁, c₂, fun T => by simpa using hT T⟩
    have ⟨_, h10⟩ := (chern_weil_subspace_char K h2 h3 0 0 1 0).mp h'
    exact one_ne_zero h10

end OMA.S_mo_323540

theorem OMA.solution : type_of% @OMA.S_mo_323540.main :=
  ⟨OMA.S_mo_323540.gauss_bonnet_4d,
   OMA.S_mo_323540.reflection_parity,
   OMA.S_mo_323540.chern_weil_subspace_char,
   OMA.S_mo_323540.strict_containment⟩
