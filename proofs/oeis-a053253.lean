import OMAStatements.S_oeis_a053253
import Mathlib

namespace OMA.P_oeis_a053253

open OMA.S_oeis_a053253 PowerSeries

/-!
## Part 1: Power series expansion of `omegaTerm k` as pairs of odd-part multiplicity vectors
-/

private def geomSeries (d : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun m => if d ∣ m then (1 : ℚ) else 0

private lemma one_sub_X_pow_mul_geom (d : ℕ) (hd : 0 < d) :
    (1 - (X : ℚ⟦X⟧) ^ d) * geomSeries d = 1 := by
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [geomSeries, PowerSeries.coeff_mk]
  by_cases hdm : d ≤ m
  · rw [if_pos hdm]
    have hm0 : m ≠ 0 := by omega
    rw [if_neg hm0]
    have hdvd : d ∣ m - d ↔ d ∣ m := by
      constructor
      · rintro ⟨q, hq⟩; exact ⟨q + 1, by rw [mul_add, mul_one]; omega⟩
      · rintro ⟨q, hq⟩
        have hq1 : 1 ≤ q := by
          by_contra h0
          have hq0 : q = 0 := by omega
          subst hq0; simp at hq; omega
        exact ⟨q - 1, by rw [Nat.mul_sub_left_distrib, mul_one]; omega⟩
    by_cases h : d ∣ m
    · rw [if_pos h, if_pos (hdvd.mpr h), sub_self]
    · rw [if_neg h, if_neg (fun h' => h (hdvd.mp h')), sub_self]
  · rw [if_neg hdm, sub_zero]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [if_neg hm0, if_neg]
      intro hdvd
      exact hdm (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd)

private lemma inv_one_sub_X_pow (d : ℕ) (hd : 0 < d) :
    ((1 - (X : ℚ⟦X⟧) ^ d))⁻¹ = geomSeries d := by
  have hc : constantCoeff (1 - (X : ℚ⟦X⟧) ^ d) = 1 := by
    simp [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : d ≠ 0)]
  have hne : constantCoeff (1 - (X : ℚ⟦X⟧) ^ d) ≠ 0 := by rw [hc]; exact one_ne_zero
  have hu : IsUnit (1 - (X : ℚ⟦X⟧) ^ d) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hc]; exact isUnit_one)
  have hmul : (1 - (X : ℚ⟦X⟧) ^ d) * ((1 - (X : ℚ⟦X⟧) ^ d))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hne
  have heq : (1 - (X : ℚ⟦X⟧) ^ d) * ((1 - (X : ℚ⟦X⟧) ^ d))⁻¹ =
      (1 - (X : ℚ⟦X⟧) ^ d) * geomSeries d := by
    rw [hmul, one_sub_X_pow_mul_geom d hd]
  exact hu.mul_left_cancel heq

private def oddVecSet (k m : ℕ) : Finset (Fin (k + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (k + 1) => Finset.range (m + 1)).filter
    fun f => ∑ j : Fin (k + 1), (2 * j.val + 1) * f j = m

private lemma mem_oddVecSet {k m : ℕ} {f : Fin (k + 1) → ℕ} :
    f ∈ oddVecSet k m ↔ ∑ j : Fin (k + 1), (2 * j.val + 1) * f j = m := by
  unfold oddVecSet
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨fun j => Finset.mem_range.mpr ?_, hsum⟩
    have hle : (2 * j.val + 1) * f j ≤ ∑ i : Fin (k + 1), (2 * i.val + 1) * f i :=
      Finset.single_le_sum (f := fun i : Fin (k + 1) => (2 * i.val + 1) * f i) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    have h1 : f j ≤ (2 * j.val + 1) * f j := Nat.le_mul_of_pos_left _ (by omega)
    omega

private lemma prod_one_sub_inv_coeff (k : ℕ) :
    ∀ m : ℕ, coeff m (∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1)))⁻¹ =
      ((oddVecSet k m).card : ℚ) := by
  induction k with
  | zero =>
    intro m
    simp only [Finset.range_one, Finset.prod_singleton, mul_zero, zero_add]
    rw [inv_one_sub_X_pow 1 (by omega)]
    simp only [geomSeries, PowerSeries.coeff_mk]
    rw [if_pos (one_dvd m)]
    have hcard : (oddVecSet 0 m).card = 1 := by
      have heq : oddVecSet 0 m = {fun _ => m} := by
        ext f
        rw [mem_oddVecSet, Finset.mem_singleton]
        rw [Fin.sum_univ_one]
        simp only [Fin.val_zero, mul_zero, zero_add, one_mul]
        constructor
        · intro h; ext j; fin_cases j; exact h
        · rintro rfl; rfl
      rw [heq, Finset.card_singleton]
    rw [hcard]; simp
  | succ k ih =>
    intro m
    have hc1 : constantCoeff (∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1))) = 1 := by
      rw [map_prod]
      have : ∀ j ∈ Finset.range (k + 1), constantCoeff (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1)) = 1 := by
        intro j _
        simp [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : 2 * j + 1 ≠ 0)]
      rw [Finset.prod_congr rfl this, Finset.prod_const_one]
    have hc2 : constantCoeff (1 - (X : ℚ⟦X⟧) ^ (2 * (k + 1) + 1)) = 1 := by
      simp [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : 2 * (k + 1) + 1 ≠ 0)]
    have hu1 : IsUnit (∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1))) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hc1]; exact isUnit_one)
    have hu2 : IsUnit (1 - (X : ℚ⟦X⟧) ^ (2 * (k + 1) + 1)) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hc2]; exact isUnit_one)
    have hprod_inv :
        (∏ j ∈ Finset.range (k + 2), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1)))⁻¹ =
        (∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1)))⁻¹ *
          (1 - (X : ℚ⟦X⟧) ^ (2 * (k + 1) + 1))⁻¹ := by
      rw [Finset.prod_range_succ]
      have hmul :
          ((∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1))) *
            (1 - (X : ℚ⟦X⟧) ^ (2 * (k + 1) + 1))) *
          ((∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1)))⁻¹ *
            (1 - (X : ℚ⟦X⟧) ^ (2 * (k + 1) + 1))⁻¹) = 1 := by
        calc _ = ((∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1))) *
                  (∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1)))⁻¹) *
                 ((1 - (X : ℚ⟦X⟧) ^ (2 * (k + 1) + 1)) *
                  (1 - (X : ℚ⟦X⟧) ^ (2 * (k + 1) + 1))⁻¹) := by ring
          _ = 1 * 1 := by
            rw [PowerSeries.mul_inv_cancel _ (by rw [hc1]; exact one_ne_zero),
                PowerSeries.mul_inv_cancel _ (by rw [hc2]; exact one_ne_zero)]
          _ = 1 := one_mul 1
      have hmul' := PowerSeries.mul_inv_cancel
        ((∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1))) *
          (1 - (X : ℚ⟦X⟧) ^ (2 * (k + 1) + 1)))
        (by rw [map_mul, hc1, hc2, mul_one]; exact one_ne_zero)
      exact (hu1.mul hu2).mul_left_cancel (hmul'.trans hmul.symm)
    rw [hprod_inv, inv_one_sub_X_pow (2 * (k + 1) + 1) (by omega), PowerSeries.coeff_mul]
    simp_rw [ih, geomSeries, PowerSeries.coeff_mk]
    have hcard_eq : (oddVecSet (k + 1) m).card =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, if (2 * (k + 1) + 1) ∣ p.2 then (oddVecSet k p.1).card else 0 := by
      let S := (Finset.HasAntidiagonal.antidiagonal m).filter (fun p => (2 * (k + 1) + 1) ∣ p.2)
      rw [← Finset.sum_filter]
      change (oddVecSet (k + 1) m).card = ∑ p ∈ S, (oddVecSet k p.1).card
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun f _ => ⟨(∑ j : Fin (k + 1), (2 * j.val + 1) * f (Fin.castSucc j),
                      (2 * (k + 1) + 1) * f (Fin.last (k + 1))),
                     fun j => f (Fin.castSucc j)⟩) ?_ ?_ ?_
      · intro f hf
        rw [mem_oddVecSet, Fin.sum_univ_castSucc] at hf
        rw [Finset.mem_sigma]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr hf, dvd_mul_right _ _⟩,
                mem_oddVecSet.mpr rfl⟩
      · intro f1 _ f2 _ heq
        have h1 := congrArg Sigma.fst heq
        have h2 := congrArg Sigma.snd heq
        dsimp only at h1 h2
        have h2' : ∀ j : Fin (k + 1), f1 (Fin.castSucc j) = f2 (Fin.castSucc j) := by
          intro j
          have hpair : (fun j : Fin (k + 1) => f1 (Fin.castSucc j)) = (fun j : Fin (k + 1) => f2 (Fin.castSucc j)) := by
            exact eq_of_heq (by simpa using h2)
          exact congrFun hpair j
        have hlast : f1 (Fin.last (k + 1)) = f2 (Fin.last (k + 1)) := by
          have hsnd := congrArg Prod.snd h1
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * (k + 1) + 1) hsnd
        ext j
        refine Fin.lastCases hlast h2' j
      · rintro ⟨⟨m1, m2⟩, g⟩ hmem
        rw [Finset.mem_sigma, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, mem_oddVecSet] at hmem
        rcases hmem with ⟨⟨hadd, ⟨q, hq⟩⟩, hg⟩
        dsimp only at hadd hq hg
        let f : Fin (k + 2) → ℕ := Fin.snoc g q
        refine ⟨f, mem_oddVecSet.mpr ?_, ?_⟩
        · rw [Fin.sum_univ_castSucc]
          simp only [f, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
          omega
        · apply Sigma.ext
          · apply Prod.ext
            · simp [f, hg]
            · simp [f, hq]
          · simp [f]
    rw [hcard_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp

private lemma omegaTerm_coeff (k n : ℕ) :
    coeff n (omegaTerm k) =
      if 2 * k * (k + 1) ≤ n then
        ((Finset.HasAntidiagonal.antidiagonal (n - 2 * k * (k + 1))).sum fun p =>
          (oddVecSet k p.1).card * (oddVecSet k p.2).card : ℚ)
      else 0 := by
  unfold omegaTerm
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · have hc : constantCoeff (∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1))) = 1 := by
      rw [map_prod]
      have : ∀ j ∈ Finset.range (k + 1), constantCoeff (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1)) = 1 := by
        intro j _
        simp [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : 2 * j + 1 ≠ 0)]
      rw [Finset.prod_congr rfl this, Finset.prod_const_one]
    have hu : IsUnit (∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1))) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hc]; exact isUnit_one)
    have hsq_inv :
        ((∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1))) ^ 2)⁻¹ =
        (∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1)))⁻¹ *
          (∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1)))⁻¹ := by
      rw [sq]
      have hmul :
          ((∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1))) *
            (∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1)))) *
          ((∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1)))⁻¹ *
            (∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1)))⁻¹) = 1 := by
        calc _ = ((∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1))) *
                  (∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1)))⁻¹) ^ 2 := by ring
          _ = 1 ^ 2 := by rw [PowerSeries.mul_inv_cancel _ (by rw [hc]; exact one_ne_zero)]
          _ = 1 := one_pow 2
      have hmul' := PowerSeries.mul_inv_cancel
        ((∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1))) *
          (∏ j ∈ Finset.range (k + 1), (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1))))
        (by rw [map_mul, hc, mul_one]; exact one_ne_zero)
      exact (hu.mul hu).mul_left_cancel (hmul'.trans hmul.symm)
    rw [hsq_inv, PowerSeries.coeff_mul]
    simp_rw [prod_one_sub_inv_coeff]
  · rfl

/-!
## Part 2: The Durfee-Square Bijection for `OddRowsCols` partitions of `2 * n + 1`
-/

/-- The RHS finite set for fixed `n`: triples `(k, f, g)` with `k ≤ n` and
`2 * k * (k + 1) + ∑ j : Fin (k + 1), (2 * j + 1) * (f j + g j) = n`. -/
private def rhsFinset (n : ℕ) : Finset (Σ k : Fin (n + 1), (Fin (k.val + 1) → ℕ) × (Fin (k.val + 1) → ℕ)) :=
  Finset.univ.sigma fun k =>
    if 2 * k.val * (k.val + 1) ≤ n then
      (Finset.HasAntidiagonal.antidiagonal (n - 2 * k.val * (k.val + 1))).biUnion fun p =>
        oddVecSet k.val p.1 ×ˢ oddVecSet k.val p.2
    else ∅

private lemma a_eq_card_rhsFinset (n : ℕ) : a n = ((rhsFinset n).card : ℚ) := by
  unfold a
  have hcard : (rhsFinset n).card =
      ∑ k ∈ Finset.range (n + 1),
        if 2 * k * (k + 1) ≤ n then
          (Finset.HasAntidiagonal.antidiagonal (n - 2 * k * (k + 1))).sum fun p =>
            (oddVecSet k p.1).card * (oddVecSet k p.2).card
        else 0 := by
    unfold rhsFinset
    rw [Finset.card_sigma]
    have hfin_range : ∀ F : ℕ → ℕ, (∑ a : Fin (n + 1), F a.val) = ∑ k ∈ Finset.range (n + 1), F k :=
      fun F => Fin.sum_univ_eq_sum_range F (n + 1)
    have hstep_card : ∀ a : Fin (n + 1),
        (if 2 * a.val * (a.val + 1) ≤ n then
          (Finset.HasAntidiagonal.antidiagonal (n - 2 * a.val * (a.val + 1))).biUnion fun p =>
            oddVecSet a.val p.1 ×ˢ oddVecSet a.val p.2
        else ∅).card =
        if 2 * a.val * (a.val + 1) ≤ n then
          (Finset.HasAntidiagonal.antidiagonal (n - 2 * a.val * (a.val + 1))).sum fun p =>
            (oddVecSet a.val p.1).card * (oddVecSet a.val p.2).card
        else 0 := by
      intro a
      split_ifs with hle
      · rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun p _ => Finset.card_product _ _
        · intro p1 _ p2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          rintro ⟨f, g⟩ h1 h2
          rw [Finset.mem_product, mem_oddVecSet, mem_oddVecSet] at h1 h2
          apply hne
          exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
      · simp
    simp_rw [hstep_card]
    exact hfin_range fun k =>
      if 2 * k * (k + 1) ≤ n then
        (Finset.HasAntidiagonal.antidiagonal (n - 2 * k * (k + 1))).sum fun p =>
          (oddVecSet k p.1).card * (oddVecSet k p.2).card
      else 0
  rw [hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [omegaTerm_coeff]
  split_ifs <;> simp

private lemma mem_rhsFinset {n : ℕ} {q : Σ k : Fin (n + 1), (Fin (k.val + 1) → ℕ) × (Fin (k.val + 1) → ℕ)} :
    q ∈ rhsFinset n ↔
      2 * q.1.val * (q.1.val + 1) +
        ∑ j : Fin (q.1.val + 1), (2 * j.val + 1) * (q.2.1 j + q.2.2 j) = n := by
  rcases q with ⟨k, f, g⟩
  unfold rhsFinset
  rw [Finset.mem_sigma]
  simp only [Finset.mem_univ, true_and]
  have hdist : (∑ j : Fin (k.val + 1), (2 * j.val + 1) * (f j + g j)) =
      (∑ j : Fin (k.val + 1), (2 * j.val + 1) * f j) +
      (∑ j : Fin (k.val + 1), (2 * j.val + 1) * g j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdist]
  split_ifs with hle
  · rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨m1, m2⟩, hm, hfg⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hm
      rw [Finset.mem_product, mem_oddVecSet, mem_oddVecSet] at hfg
      dsimp only at hm hfg
      omega
    · intro hsum
      refine ⟨(∑ j : Fin (k.val + 1), (2 * j.val + 1) * f j,
               ∑ j : Fin (k.val + 1), (2 * j.val + 1) * g j),
              Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega),
              Finset.mem_product.mpr ⟨mem_oddVecSet.mpr rfl, mem_oddVecSet.mpr rfl⟩⟩
  · simp only [Finset.notMem_empty, false_iff]
    omega

/-- Given `(k, f, g) ∈ rhsFinset n`, construct the multiset of parts of the partition of `2n + 1`. -/
private def buildParts (k : ℕ) (f g : Fin (k + 1) → ℕ) : Multiset ℕ :=
  -- Top `2k + 1` rows: row `i` (0-indexed) has length `(2k + 1) + 2 * ∑_{j : i < 2j + 1} f j`.
  ((Finset.range (2 * k + 1)).val.map fun i =>
    (2 * k + 1) + 2 * ∑ j : Fin (k + 1), if i < 2 * j.val + 1 then f j else 0) +
  -- Bottom rows: for each `j`, `2 * g j` copies of `2j + 1`.
  ∑ j : Fin (k + 1), Multiset.replicate (2 * g j) (2 * j.val + 1)

private lemma buildParts_sum (k : ℕ) (f g : Fin (k + 1) → ℕ) :
    (buildParts k f g).sum =
      (2 * k + 1) ^ 2 + 2 * ∑ j : Fin (k + 1), (2 * j.val + 1) * (f j + g j) := by
  unfold buildParts
  rw [Multiset.sum_add, Multiset.sum_sum]
  have htop : ((Finset.range (2 * k + 1)).val.map fun i =>
      (2 * k + 1) + 2 * ∑ j : Fin (k + 1), if i < 2 * j.val + 1 then f j else 0).sum =
      (2 * k + 1) ^ 2 + 2 * ∑ j : Fin (k + 1), (2 * j.val + 1) * f j := by
    change ∑ i ∈ Finset.range (2 * k + 1),
        ((2 * k + 1) + 2 * ∑ j : Fin (k + 1), if i < 2 * j.val + 1 then f j else 0) = _
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← sq,
        ← Finset.mul_sum, Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (2 * k + 1)).filter (fun i => i < 2 * j.val + 1) =
        Finset.range (2 * j.val + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]
      have hj := j.isLt
      omega
    rw [hfilt, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hbot : (∑ j : Fin (k + 1), (Multiset.replicate (2 * g j) (2 * j.val + 1)).sum) =
      2 * ∑ j : Fin (k + 1), (2 * j.val + 1) * g j := by
    simp only [Multiset.sum_replicate, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [htop, hbot]
  have hdist : (∑ j : Fin (k + 1), (2 * j.val + 1) * (f j + g j)) =
      (∑ j : Fin (k + 1), (2 * j.val + 1) * f j) +
      (∑ j : Fin (k + 1), (2 * j.val + 1) * g j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdist]; ring

private lemma buildParts_odd (k : ℕ) (f g : Fin (k + 1) → ℕ) :
    ∀ p ∈ buildParts k f g, Odd p := by
  intro p hp
  unfold buildParts at hp
  rw [Multiset.mem_add] at hp
  rcases hp with htop | hbot
  · rw [Multiset.mem_map] at htop
    rcases htop with ⟨i, _, rfl⟩
    exact ⟨k + ∑ j : Fin (k + 1), if i < 2 * j.val + 1 then f j else 0, by ring⟩
  · rw [Multiset.mem_sum] at hbot
    rcases hbot with ⟨j, _, hj⟩
    rw [Multiset.mem_replicate] at hj
    exact ⟨j.val, hj.2⟩

private lemma buildParts_colLen_lt (k : ℕ) (f g : Fin (k + 1) → ℕ) (c : ℕ) (hc : c < 2 * k + 1) :
    ((buildParts k f g).filter (fun p => c < p)).card =
      (2 * k + 1) + 2 * ∑ j : Fin (k + 1), if c < 2 * j.val + 1 then g j else 0 := by
  unfold buildParts
  rw [Multiset.filter_add, Multiset.card_add]
  have htop : (((Finset.range (2 * k + 1)).val.map fun i =>
      (2 * k + 1) + 2 * ∑ j : Fin (k + 1), if i < 2 * j.val + 1 then f j else 0).filter
      (fun p => c < p)).card = 2 * k + 1 := by
    rw [Multiset.filter_eq_self.mpr]
    · simp
    · intro p hp
      rw [Multiset.mem_map] at hp
      rcases hp with ⟨i, _, rfl⟩
      omega
  have hbot : ((∑ j : Fin (k + 1), Multiset.replicate (2 * g j) (2 * j.val + 1)).filter
      (fun p => c < p)).card =
      2 * ∑ j : Fin (k + 1), if c < 2 * j.val + 1 then g j else 0 := by
    have hfs : ∀ (S : Finset (Fin (k + 1))) (F : Fin (k + 1) → Multiset ℕ),
        (∑ j ∈ S, F j).filter (fun p => c < p) = ∑ j ∈ S, (F j).filter (fun p => c < p) := by
      intro S F
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.filter_add, ih]
    rw [hfs, Multiset.card_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hcj : c < 2 * j.val + 1
    · rw [if_pos hcj, Multiset.filter_eq_self.mpr]
      · simp
      · intro p hp; rw [Multiset.mem_replicate] at hp; rw [hp.2]; exact hcj
    · rw [if_neg hcj, Multiset.filter_eq_nil.mpr]
      · simp
      · intro p hp; rw [Multiset.mem_replicate] at hp; rw [hp.2]; exact hcj
  rw [htop, hbot]

private lemma buildParts_colLen_ge (k : ℕ) (f g : Fin (k + 1) → ℕ) (c : ℕ) (hc : 2 * k + 1 ≤ c) :
    ((buildParts k f g).filter (fun p => c < p)).card =
      ((Finset.range (2 * k + 1)).filter fun i =>
        (c - (2 * k + 1)) / 2 < ∑ j : Fin (k + 1), if i < 2 * j.val + 1 then f j else 0).card := by
  unfold buildParts
  rw [Multiset.filter_add, Multiset.card_add]
  have hbot : ((∑ j : Fin (k + 1), Multiset.replicate (2 * g j) (2 * j.val + 1)).filter
      (fun p => c < p)).card = 0 := by
    rw [Multiset.filter_eq_nil.mpr]
    · simp
    · intro p hp
      rw [Multiset.mem_sum] at hp
      rcases hp with ⟨j, _, hj⟩
      rw [Multiset.mem_replicate] at hj
      have hjlt := j.isLt
      omega
  rw [hbot, add_zero]
  rw [Multiset.filter_map, Multiset.card_map]
  change ((Finset.range (2 * k + 1)).filter fun i =>
      c < (2 * k + 1) + 2 * ∑ j : Fin (k + 1), if i < 2 * j.val + 1 then f j else 0).card = _
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hi, hlt⟩; exact ⟨hi, by omega⟩
  · rintro ⟨hi, hlt⟩; exact ⟨hi, by omega⟩

private lemma buildParts_colLen_ge_val (k : ℕ) (f g : Fin (k + 1) → ℕ) (t : ℕ) :
    let col := ((buildParts k f g).filter (fun p => 2 * k + 1 + 2 * t < p)).card
    col = 0 ∨ ∃ j : Fin (k + 1), col = 2 * j.val + 1 := by
  dsimp only
  rw [buildParts_colLen_ge k f g (2 * k + 1 + 2 * t) (by omega)]
  have hdiv : (2 * k + 1 + 2 * t - (2 * k + 1)) / 2 = t := by omega
  rw [hdiv]
  let S (i : ℕ) := ∑ j : Fin (k + 1), if i < 2 * j.val + 1 then f j else 0
  have hmono : ∀ a b : ℕ, a ≤ b → S b ≤ S a := by
    intro a b hab
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs <;> omega
  have hpair_eq : ∀ j : Fin (k + 1), S (2 * j.val) = S (2 * j.val + 1) + f j := by
    intro j
    dsimp [S]
    have hsplit : ∀ i : Fin (k + 1),
        (if 2 * j.val < 2 * i.val + 1 then f i else 0) =
        (if 2 * j.val + 1 < 2 * i.val + 1 then f i else 0) + (if i = j then f j else 0) := by
      intro i
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp only [hij, ↓reduceIte, add_zero]
        by_cases h : j.val < i.val
        · rw [if_pos (by omega), if_pos (by omega)]
        · rw [if_neg (by omega), if_neg (by omega)]
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hpair_same : ∀ j : ℕ, j < k → S (2 * j + 1) = S (2 * j + 2) := by
    intro j _
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : j < i.val
    · rw [if_pos (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
  by_cases h0 : t < S 0
  · right
    -- Let `j` be the largest index in `Fin (k + 1)` with `t < S (2 * j.val)`!
    let J := (Finset.univ : Finset (Fin (k + 1))).filter (fun j => t < S (2 * j.val))
    have hJne : J.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h0⟩⟩
    let jmax := J.max' hJne
    have hjmax_mem : t < S (2 * jmax.val) := (Finset.mem_filter.mp (Finset.max'_mem J hJne)).2
    have hfilt : ((Finset.range (2 * k + 1)).filter (fun i => t < S i)) = Finset.range (2 * jmax.val + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi, hti⟩
        by_contra hge
        have hgt : 2 * jmax.val + 1 ≤ i := by omega
        -- Since `i < 2k + 1`, `j := i / 2` satisfies `jmax < j ≤ k`, and `2 * j ≤ i`, so `t < S i ≤ S (2 * j)`!
        have hjlt : i / 2 < k + 1 := by omega
        let j' : Fin (k + 1) := ⟨i / 2, hjlt⟩
        have hj'_mem : j' ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_lt_of_le hti (hmono (2 * j'.val) i (by dsimp [j']; omega))⟩
        have hle := Finset.le_max' J j' hj'_mem
        have hj'_gt : jmax.val < j'.val := by
          dsimp [j']
          by_cases heven : i = 2 * jmax.val + 1
          · -- Wait: `i = 2 * jmax.val + 1`! Check if `S (2 * jmax.val + 1) = S (2 * (jmax.val + 1))`!
            exfalso
            by_cases hjk : jmax.val < k
            · have hsame := hpair_same jmax.val hjk
              rw [heven, hsame] at hti
              let j1 : Fin (k + 1) := ⟨jmax.val + 1, by omega⟩
              have hj1_mem : j1 ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [j1, mul_add] using hti⟩
              have := Finset.le_max' J j1 hj1_mem
              have : j1.val ≤ jmax.val := this
              dsimp [j1] at this; omega
            · have hjkeq : jmax.val = k := by have := jmax.isLt; omega
              omega
          · omega
        have : j'.val ≤ jmax.val := hle
        omega
      · intro hi
        have hlt2k : i < 2 * k + 1 := by have := jmax.isLt; omega
        refine ⟨hlt2k, lt_of_lt_of_le hjmax_mem (hmono i (2 * jmax.val) (by omega))⟩
    refine ⟨jmax, ?_⟩
    rw [hfilt, Finset.card_range]
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have := hmono 0 i (Nat.zero_le i)
    dsimp only [S] at h0 this
    omega

private lemma buildParts_oddRowsCols (k : ℕ) (f g : Fin (k + 1) → ℕ) (n : ℕ)
    (hsum : 2 * k * (k + 1) + ∑ j : Fin (k + 1), (2 * j.val + 1) * (f j + g j) = n) :
    let μ : Nat.Partition (2 * n + 1) :=
      ⟨buildParts k f g,
       fun {p} hp => (buildParts_odd k f g p hp).pos,
       by rw [buildParts_sum]; nlinarith⟩
    OddRowsCols μ := by
  intro μ
  refine ⟨buildParts_odd k f g, fun c hne => ?_⟩
  unfold colLen at hne ⊢
  by_cases hc : c < 2 * k + 1
  · rw [buildParts_colLen_lt k f g c hc]
    exact ⟨k + ∑ j : Fin (k + 1), if c < 2 * j.val + 1 then g j else 0, by ring⟩
  · have hstep : ((buildParts k f g).filter (fun p => c < p)).card =
        ((buildParts k f g).filter (fun p => 2 * k + 1 + 2 * ((c - (2 * k + 1)) / 2) < p)).card := by
      rw [buildParts_colLen_ge k f g c (by omega),
          buildParts_colLen_ge k f g (2 * k + 1 + 2 * ((c - (2 * k + 1)) / 2)) (by omega)]
      have heq : (2 * k + 1 + 2 * ((c - (2 * k + 1)) / 2) - (2 * k + 1)) / 2 = (c - (2 * k + 1)) / 2 := by omega
      rw [heq]
    rw [hstep] at hne ⊢
    rcases buildParts_colLen_ge_val k f g ((c - (2 * k + 1)) / 2) with h0 | ⟨j, hj⟩
    · exact absurd h0 hne
    · exact ⟨j.val, hj⟩

/-- Extract `(k, f, g)` from any `μ : Nat.Partition (2 * n + 1)` with `OddRowsCols μ`. -/
private lemma extract_durfee {n : ℕ} (μ : Nat.Partition (2 * n + 1)) (hμ : OddRowsCols μ) :
    ∃ k : Fin (n + 1), ∃ f g : Fin (k.val + 1) → ℕ,
      ⟨k, f, g⟩ ∈ rhsFinset n ∧ buildParts k.val f g = μ.parts := by
  -- Step 1: find the unique `k` such that `colLen μ (2*k) ≥ 2*k + 1` and `colLen μ (2*k + 1) ≤ 2*k + 1`.
  have hcol_antitone : Antitone (colLen μ) := by
    intro a b hab
    unfold colLen
    exact Multiset.card_le_card (Multiset.le_iff_count.mpr fun x => by
      rw [Multiset.count_filter, Multiset.count_filter]; split_ifs <;> omega)
  have hcol_bound : ∀ c, 2 * n + 1 ≤ c → colLen μ c = 0 := by
    intro c hc
    unfold colLen
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro p hp
    have hle : p ≤ μ.parts.sum := Multiset.le_sum_of_mem hp
    rw [μ.parts_sum] at hle
    omega
  have hcol0_pos : 1 ≤ colLen μ 0 := by
    have hne : μ.parts ≠ 0 := by
      intro h0; have := μ.parts_sum; rw [h0] at this; simp at this
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne
    have hp_pos : 0 < p := μ.parts_pos hp
    exact Multiset.card_pos_iff_exists_mem.mpr ⟨p, Multiset.mem_filter.mpr ⟨hp, hp_pos⟩⟩
  let Kset := (Finset.range (n + 1)).filter (fun k => 2 * k + 1 ≤ colLen μ (2 * k))
  have hK_ne : Kset.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcol0_pos⟩⟩
  let k0 := Kset.max' hK_ne
  have hk0_le : k0 < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem Kset hK_ne)).1
  have hk0_ge : 2 * k0 + 1 ≤ colLen μ (2 * k0) := (Finset.mem_filter.mp (Finset.max'_mem Kset hK_ne)).2
  have hcol_even_eq : ∀ t : ℕ, colLen μ (2 * t + 1) = colLen μ (2 * t + 2) := by
    intro t
    unfold colLen
    congr 1
    refine Multiset.filter_congr fun p hp => ?_
    have hodd := hμ.1 p hp
    rcases hodd with ⟨m, rfl⟩
    omega
  have hk0_next : colLen μ (2 * k0 + 1) ≤ 2 * k0 + 1 := by
    rw [hcol_even_eq k0]
    have hlt : colLen μ (2 * k0 + 2) < 2 * k0 + 3 := by
      by_cases hkn : k0 + 1 < n + 1
      · by_contra hge
        have h2k : 2 * (k0 + 1) = 2 * k0 + 2 := by omega
        have hmem : k0 + 1 ∈ Kset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn, by rw [h2k]; omega⟩
        have := Finset.le_max' Kset (k0 + 1) hmem
        omega
      · have h0 := hcol_bound (2 * k0 + 2) (by omega)
        omega
    by_cases hz : colLen μ (2 * k0 + 2) = 0
    · omega
    · rcases hμ.2 (2 * k0 + 2) hz with ⟨m, hm⟩
      omega
  -- Notice `colLen μ c - colLen μ (c + 1) = μ.parts.count (c + 1)`:
  have hcol_diff : ∀ c : ℕ, colLen μ c = colLen μ (c + 1) + μ.parts.count (c + 1) := by
    intro c
    unfold colLen
    have hsplit : μ.parts.filter (fun p => c < p) =
        μ.parts.filter (fun p => c + 1 < p) + μ.parts.filter (fun p => p = c + 1) := by
      ext x
      rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
      by_cases h1 : c + 1 < x
      · rw [if_pos (by omega), if_pos h1, if_neg (by omega), add_zero]
      · by_cases h2 : x = c + 1
        · rw [if_pos (by omega), if_neg h1, if_pos h2, zero_add]
        · rw [if_neg (by omega), if_neg h1, if_neg h2, add_zero]
    rw [hsplit, Multiset.card_add, Multiset.filter_eq', Multiset.card_replicate]
  -- Define `g : Fin (k0 + 1) → ℕ`:
  -- for `j < k0`: `g j = (μ.parts.count (2*j + 1)) / 2` (which is even since `colLen (2*j)` and `colLen (2*j+1)` are both odd!)
  -- for `j = k0`: `g k0 = (colLen μ (2*k0) - (2*k0 + 1)) / 2` (even since `colLen (2*k0)` is odd!)
  let g : Fin (k0 + 1) → ℕ := fun j =>
    if j.val < k0 then (μ.parts.count (2 * j.val + 1)) / 2
    else (colLen μ (2 * k0) - (2 * k0 + 1)) / 2
  -- Define `f : Fin (k0 + 1) → ℕ`:
  -- `f j = #{t < n + 1 | colLen μ (2*k0 + 1 + 2*t) = 2*j + 1}`!
  let f : Fin (k0 + 1) → ℕ := fun j =>
    ((Finset.range (n + 1)).filter fun t => colLen μ (2 * k0 + 1 + 2 * t) = 2 * j.val + 1).card
  -- Key helper: for every `c`, `colLen (buildParts k0 f g) c = colLen μ c`!
  -- Because two multisets of positive integers with identical column lengths `colLen` are EQUAL!
  have hparts_eq_of_colLen : ∀ (M1 M2 : Multiset ℕ),
      (∀ p ∈ M1, 0 < p) → (∀ p ∈ M2, 0 < p) →
      (∀ c : ℕ, (M1.filter (fun p => c < p)).card = (M2.filter (fun p => c < p)).card) →
      M1 = M2 := by
    intro M1 M2 h1 h2 hcol
    ext x
    cases x with
    | zero =>
      rw [Multiset.count_eq_zero.mpr (fun hm => by have := h1 0 hm; omega),
          Multiset.count_eq_zero.mpr (fun hm => by have := h2 0 hm; omega)]
    | succ c =>
      have hd : ∀ M : Multiset ℕ, (M.filter (fun p => c < p)).card =
          (M.filter (fun p => c + 1 < p)).card + M.count (c + 1) := by
        intro M
        have hsplit : M.filter (fun p => c < p) =
            M.filter (fun p => c + 1 < p) + M.filter (fun p => p = c + 1) := by
          ext y
          rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
          by_cases hlt : c + 1 < y
          · rw [if_pos (by omega), if_pos hlt, if_neg (by omega), add_zero]
          · by_cases heq : y = c + 1
            · rw [if_pos (by omega), if_neg hlt, if_pos heq, zero_add]
            · rw [if_neg (by omega), if_neg hlt, if_neg heq, add_zero]
        rw [hsplit, Multiset.card_add, Multiset.filter_eq', Multiset.card_replicate]
      have hA := hd M1
      have hB := hd M2
      have hc1 := hcol c
      have hc2 := hcol (c + 1)
      omega
  have hcol_match : ∀ c : ℕ, ((buildParts k0 f g).filter (fun p => c < p)).card = colLen μ c := by
    intro c
    by_cases hc : c < 2 * k0 + 1
    · rw [buildParts_colLen_lt k0 f g c hc]
      -- Compute `2 * ∑_{j : c < 2j+1} g j` by telescoping `colLen μ` from `2*k0` down to `c`!
      have hg_even : ∀ j : Fin (k0 + 1), j.val < k0 →
          2 * g j = μ.parts.count (2 * j.val + 1) := by
        intro j hjk
        simp only [g, hjk, ↓reduceIte]
        have hpos1 : colLen μ (2 * j.val) ≠ 0 := by
          have := hcol_antitone (show 2 * j.val ≤ 2 * k0 by omega); omega
        have hpos2 : colLen μ (2 * j.val + 1) ≠ 0 := by
          have := hcol_antitone (show 2 * j.val + 1 ≤ 2 * k0 by omega); omega
        rcases hμ.2 (2 * j.val) hpos1 with ⟨m1, hm1⟩
        rcases hμ.2 (2 * j.val + 1) hpos2 with ⟨m2, hm2⟩
        have hdiff := hcol_diff (2 * j.val)
        omega
      have hgk_even : 2 * g ⟨k0, by omega⟩ = colLen μ (2 * k0) - (2 * k0 + 1) := by
        simp only [g, lt_irrefl, ↓reduceIte]
        have hpos : colLen μ (2 * k0) ≠ 0 := by omega
        rcases hμ.2 (2 * k0) hpos with ⟨m, hm⟩
        omega
      -- Show `colLen μ c = colLen μ (2 * k0) + ∑_{j : c < 2j+1 ∧ j < k0} μ.parts.count (2j + 1)`!
      have htele : ∀ m : ℕ, m ≤ k0 →
          colLen μ (2 * m) = colLen μ (2 * k0) +
            ∑ j ∈ Finset.Ico m k0, μ.parts.count (2 * j + 1) := by
        intro m hm
        have hstep : ∀ d : ℕ,
            colLen μ (2 * m) = colLen μ (2 * (m + d)) +
              ∑ j ∈ Finset.Ico m (m + d), μ.parts.count (2 * j + 1) := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            have hadd : m + (d + 1) = (m + d) + 1 := by omega
            rw [hadd, Finset.sum_Ico_succ_top (by omega)]
            have h1 := hcol_diff (2 * (m + d))
            have h2 := hcol_even_eq (m + d)
            have heq : 2 * (m + d + 1) = 2 * (m + d) + 2 := by omega
            rw [heq, ← h2]
            omega
        have h := hstep (k0 - m)
        rw [show m + (k0 - m) = k0 by omega] at h
        exact h
      -- Split `c` into even `2 * m` or odd `2 * m - 1`:
      let m := (c + 1) / 2
      have hm_le : m ≤ k0 := by dsimp [m]; omega
      have hcol_c : colLen μ c = colLen μ (2 * m) := by
        by_cases hev : c % 2 = 0
        · have : c = 2 * m := by dsimp [m]; omega
          rw [this]
        · have hc_pos : 1 ≤ c := by omega
          have : c = 2 * (m - 1) + 1 := by dsimp [m]; omega
          have h2m : 2 * m = 2 * (m - 1) + 2 := by dsimp [m]; omega
          rw [this, h2m, hcol_even_eq]
      rw [hcol_c, htele m hm_le]
      -- Now match `2 * ∑ j : Fin (k0 + 1), if c < 2*j+1 then g j else 0`!
      rw [Finset.mul_sum, Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc, hc, ↓reduceIte]
      have hlast_g : 2 * g (Fin.last k0) = colLen μ (2 * k0) - (2 * k0 + 1) := hgk_even
      rw [hlast_g]
      have hsum_cast : (∑ j : Fin k0, 2 * if c < 2 * j.val + 1 then g (Fin.castSucc j) else 0) =
          ∑ j ∈ Finset.Ico m k0, μ.parts.count (2 * j + 1) := by
        have h1 : ∀ j : Fin k0,
            (2 * if c < 2 * j.val + 1 then g (Fin.castSucc j) else 0) =
            if m ≤ j.val then μ.parts.count (2 * j.val + 1) else 0 := by
          intro j
          have hiff : c < 2 * j.val + 1 ↔ m ≤ j.val := by dsimp [m]; omega
          simp only [hiff]
          split_ifs
          · exact hg_even (Fin.castSucc j) j.isLt
          · simp
        simp_rw [h1]
        rw [Fin.sum_univ_eq_sum_range (fun j => if m ≤ j then μ.parts.count (2 * j + 1) else 0),
            ← Finset.sum_filter]
        congr 1
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hsum_cast]
      omega
    · -- Case `c ≥ 2 * k0 + 1`:
      rw [buildParts_colLen_ge k0 f g c (by omega)]
      let t := (c - (2 * k0 + 1)) / 2
      have hcol_c : colLen μ c = colLen μ (2 * k0 + 1 + 2 * t) := by
        by_cases hpar : (c - (2 * k0 + 1)) % 2 = 0
        · have : c = 2 * k0 + 1 + 2 * t := by dsimp [t]; omega
          rw [this]
        · have : c = 2 * (k0 + t) + 2 := by dsimp [t]; omega
          have h2 : 2 * k0 + 1 + 2 * t = 2 * (k0 + t) + 1 := by omega
          rw [this, h2, ← hcol_even_eq]
      rw [hcol_c]
      -- Show `∀ i < 2*k0 + 1`, `t < ∑_{j : i < 2j+1} f j ↔ i < colLen μ (2*k0 + 1 + 2*t)`!
      have hS_eq : ∀ i : ℕ, i < 2 * k0 + 1 →
          (∑ j : Fin (k0 + 1), if i < 2 * j.val + 1 then f j else 0) =
          ((Finset.range (n + 1)).filter fun s => i < colLen μ (2 * k0 + 1 + 2 * s)).card := by
        intro i _
        -- Partition `{s ∈ range (n+1) | i < colLen μ (2*k0 + 1 + 2*s)}` by the odd value `colLen μ (2*k0 + 1 + 2*s) = 2*j + 1`!
        let S_i := (Finset.range (n + 1)).filter fun s => i < colLen μ (2 * k0 + 1 + 2 * s)
        have hpart : S_i = ((Finset.univ : Finset (Fin (k0 + 1))).filter (fun j => i < 2 * j.val + 1)).biUnion
            (fun j => (Finset.range (n + 1)).filter fun s => colLen μ (2 * k0 + 1 + 2 * s) = 2 * j.val + 1) := by
          ext s
          simp only [S_i, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hs, hilt⟩
            have hne : colLen μ (2 * k0 + 1 + 2 * s) ≠ 0 := by omega
            rcases hμ.2 (2 * k0 + 1 + 2 * s) hne with ⟨j, hj⟩
            have hle : colLen μ (2 * k0 + 1 + 2 * s) ≤ 2 * k0 + 1 :=
              le_trans (hcol_antitone (by omega)) hk0_next
            exact ⟨⟨j, by omega⟩, by dsimp; omega, hs, hj⟩
          · rintro ⟨j, hj, hs, heq⟩
            exact ⟨hs, by omega⟩
        change (∑ j : Fin (k0 + 1), if i < 2 * j.val + 1 then f j else 0) = S_i.card
        rw [hpart, Finset.card_biUnion]
        · rw [Finset.sum_filter]
        · intro j1 _ j2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro s h1 h2
          rw [Finset.mem_filter] at h1 h2
          have : j1.val = j2.val := by omega
          exact hne (Fin.ext this)
      have hfilt_eq : ((Finset.range (2 * k0 + 1)).filter fun i =>
            t < ∑ j : Fin (k0 + 1), if i < 2 * j.val + 1 then f j else 0) =
          Finset.range (colLen μ (2 * k0 + 1 + 2 * t)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        have hcle : colLen μ (2 * k0 + 1 + 2 * t) ≤ 2 * k0 + 1 :=
          le_trans (hcol_antitone (by omega)) hk0_next
        constructor
        · rintro ⟨hi, hti⟩
          rw [hS_eq i hi] at hti
          by_contra hge
          -- If `colLen μ (2*k0 + 1 + 2*t) ≤ i`, then for every `s ≥ t`, `colLen μ (2*k0 + 1 + 2*s) ≤ i`!
          have hsub : ((Finset.range (n + 1)).filter fun s => i < colLen μ (2 * k0 + 1 + 2 * s)) ⊆ Finset.range t := by
            intro s hs
            rw [Finset.mem_filter] at hs
            rw [Finset.mem_range]
            by_contra hst
            have := hcol_antitone (show 2 * k0 + 1 + 2 * t ≤ 2 * k0 + 1 + 2 * s by omega)
            omega
          have hc := Finset.card_le_card hsub
          rw [Finset.card_range] at hc
          omega
        · intro hilt
          have hi : i < 2 * k0 + 1 := by omega
          refine ⟨hi, ?_⟩
          rw [hS_eq i hi]
          have htn : t < n + 1 := by
            by_contra hge
            have h0 := hcol_bound (2 * k0 + 1 + 2 * t) (by omega)
            omega
          have hsub : Finset.range (t + 1) ⊆
              (Finset.range (n + 1)).filter fun s => i < colLen μ (2 * k0 + 1 + 2 * s) := by
            intro s hs
            rw [Finset.mem_range] at hs
            rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, lt_of_lt_of_le hilt (hcol_antitone (by omega))⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_range] at hc
          omega
      rw [hfilt_eq, Finset.card_range]
  have heq_parts : buildParts k0 f g = μ.parts :=
    hparts_eq_of_colLen (buildParts k0 f g) μ.parts
      (fun p hp => (buildParts_odd k0 f g p hp).pos)
      (fun p hp => μ.parts_pos hp)
      hcol_match
  have hsum_eq : 2 * k0 * (k0 + 1) + ∑ j : Fin (k0 + 1), (2 * j.val + 1) * (f j + g j) = n := by
    have hs := congrArg Multiset.sum heq_parts
    rw [buildParts_sum, μ.parts_sum] at hs
    have hs2 : 2 * (2 * k0 * (k0 + 1) + ∑ j : Fin (k0 + 1), (2 * j.val + 1) * (f j + g j)) + 1 = 2 * n + 1 := by
      rw [← hs]; ring
    omega
  exact ⟨⟨k0, hk0_le⟩, f, g, mem_rhsFinset.mpr hsum_eq, heq_parts⟩

/-- Uniqueness of `(k, f, g)` from `buildParts k f g`: `buildParts` is injective! -/
private lemma buildParts_inj {n : ℕ} {q1 q2 : Σ k : Fin (n + 1), (Fin (k.val + 1) → ℕ) × (Fin (k.val + 1) → ℕ)}
    (h1 : q1 ∈ rhsFinset n) (h2 : q2 ∈ rhsFinset n)
    (heq : buildParts q1.1.val q1.2.1 q1.2.2 = buildParts q2.1.val q2.2.1 q2.2.2) :
    q1 = q2 := by
  rcases q1 with ⟨k1, f1, g1⟩
  rcases q2 with ⟨k2, f2, g2⟩
  dsimp only at heq
  have hcol : ∀ c : ℕ, ((buildParts k1.val f1 g1).filter (fun p => c < p)).card =
      ((buildParts k2.val f2 g2).filter (fun p => c < p)).card := fun c => by rw [heq]
  have hk_eq : k1 = k2 := by
    ext
    have haux : ∀ (a : Fin (n + 1)) (fa ga : Fin (a.val + 1) → ℕ)
        (b : Fin (n + 1)) (fb gb : Fin (b.val + 1) → ℕ),
        (∀ c, ((buildParts a.val fa ga).filter (fun p => c < p)).card =
              ((buildParts b.val fb gb).filter (fun p => c < p)).card) →
        a.val < b.val → False := by
      intro a fa ga b fb gb hc hlt
      have hc1 := hc (2 * a.val + 1)
      rw [buildParts_colLen_ge a.val fa ga (2 * a.val + 1) le_rfl,
          buildParts_colLen_lt b.val fb gb (2 * a.val + 1) (by omega)] at hc1
      have hle : ((Finset.range (2 * a.val + 1)).filter fun i =>
          (2 * a.val + 1 - (2 * a.val + 1)) / 2 < ∑ j : Fin (a.val + 1), if i < 2 * j.val + 1 then fa j else 0).card ≤
          2 * a.val + 1 :=
        le_trans (Finset.card_filter_le _ _) (by simp)
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact haux k1 f1 g1 k2 f2 g2 hcol hlt
    · exact haux k2 f2 g2 k1 f1 g1 (fun c => (hcol c).symm) hgt
  subst hk_eq
  -- Now `k1 = k2`, prove `g1 = g2` and `f1 = f2`!
  have hg_eq : g1 = g2 := by
    ext j
    have hlt_j : 2 * j.val < 2 * k1.val + 1 := by have := j.isLt; omega
    have h1j := hcol (2 * j.val)
    rw [buildParts_colLen_lt k1.val f1 g1 (2 * j.val) hlt_j,
        buildParts_colLen_lt k1.val f2 g2 (2 * j.val) hlt_j] at h1j
    by_cases hlast : j.val = k1.val
    · have hfilt : ∀ g : Fin (k1.val + 1) → ℕ,
          (∑ i : Fin (k1.val + 1), if 2 * j.val < 2 * i.val + 1 then g i else 0) = g j := by
        intro g
        have hstep : ∀ i : Fin (k1.val + 1),
            (if 2 * j.val < 2 * i.val + 1 then g i else 0) = if i = j then g j else 0 := by
          intro i
          by_cases hij : i = j
          · subst hij; simp
          · have : i.val < k1.val := by have := i.isLt; have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
            rw [if_neg (by omega), if_neg hij]
        simp_rw [hstep]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hfilt g1, hfilt g2] at h1j
      omega
    · have hlt_j1 : 2 * j.val + 1 < 2 * k1.val + 1 := by have := j.isLt; omega
      have h2j := hcol (2 * j.val + 1)
      rw [buildParts_colLen_lt k1.val f1 g1 (2 * j.val + 1) hlt_j1,
          buildParts_colLen_lt k1.val f2 g2 (2 * j.val + 1) hlt_j1] at h2j
      have hdiff : ∀ g : Fin (k1.val + 1) → ℕ,
          (∑ i : Fin (k1.val + 1), if 2 * j.val < 2 * i.val + 1 then g i else 0) =
          (∑ i : Fin (k1.val + 1), if 2 * j.val + 1 < 2 * i.val + 1 then g i else 0) + g j := by
        intro g
        have hstep : ∀ i : Fin (k1.val + 1),
            (if 2 * j.val < 2 * i.val + 1 then g i else 0) =
            (if 2 * j.val + 1 < 2 * i.val + 1 then g i else 0) + if i = j then g j else 0 := by
          intro i
          by_cases hij : i = j
          · subst hij; simp
          · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
            simp only [hij, ↓reduceIte, add_zero]
            by_cases h : j.val < i.val
            · rw [if_pos (by omega), if_pos (by omega)]
            · rw [if_neg (by omega), if_neg (by omega)]
        simp_rw [hstep]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hdiff g1, hdiff g2] at h1j
      omega
  have hf_eq : f1 = f2 := by
    -- For every `t`, `colLen` at `2*k1 + 1 + 2*t` is equal, so for every `j : Fin (k1+1)`,
    -- the threshold `S_1 (2*j)` equals `S_2 (2*j)`!
    have hS_eq : ∀ i : ℕ, i < 2 * k1.val + 1 →
        (∑ j : Fin (k1.val + 1), if i < 2 * j.val + 1 then f1 j else 0) =
        (∑ j : Fin (k1.val + 1), if i < 2 * j.val + 1 then f2 j else 0) := by
      intro i hi
      let S1 := ∑ j : Fin (k1.val + 1), if i < 2 * j.val + 1 then f1 j else 0
      let S2 := ∑ j : Fin (k1.val + 1), if i < 2 * j.val + 1 then f2 j else 0
      have hge_iff : ∀ t : ℕ, t < S1 ↔ t < S2 := by
        intro t
        have hct := hcol (2 * k1.val + 1 + 2 * t)
        rw [buildParts_colLen_ge k1.val f1 g1 (2 * k1.val + 1 + 2 * t) (by omega),
            buildParts_colLen_ge k1.val f2 g2 (2 * k1.val + 1 + 2 * t) (by omega)] at hct
        have hdiv : (2 * k1.val + 1 + 2 * t - (2 * k1.val + 1)) / 2 = t := by omega
        rw [hdiv] at hct
        -- Both filters are downward-closed prefixes of `Finset.range (2 * k1 + 1)`, so equal card ↔ identical sets!
        have hpref : ∀ (f : Fin (k1.val + 1) → ℕ),
            ∀ a b : ℕ, a ≤ b → b < 2 * k1.val + 1 →
              t < (∑ j : Fin (k1.val + 1), if b < 2 * j.val + 1 then f j else 0) →
              t < (∑ j : Fin (k1.val + 1), if a < 2 * j.val + 1 then f j else 0) := by
          intro f a b hab _ hlt
          exact lt_of_lt_of_le hlt (Finset.sum_le_sum fun j _ => by split_ifs <;> omega)
        have hset_eq : ∀ (A B : Finset ℕ),
            (∀ a b, a ≤ b → b ∈ A → a ∈ A) → (∀ a b, a ≤ b → b ∈ B → a ∈ B) →
            A.card = B.card → A = B := by
          intro A B hA hB hcard
          by_contra hne
          have hsub : A ⊆ B ∨ B ⊆ A := by
            by_contra hnot
            rw [not_or] at hnot
            obtain ⟨a, haA, haB⟩ := Finset.not_subset.mp hnot.1
            obtain ⟨b, hbB, hbA⟩ := Finset.not_subset.mp hnot.2
            rcases le_total a b with hab | hba
            · exact haB (hB a b hab hbB)
            · exact hbA (hA b a hba haA)
          rcases hsub with h | h
          · exact hne (Finset.eq_of_subset_of_card_le h hcard.ge)
          · exact hne (Finset.eq_of_subset_of_card_le h hcard.le).symm
        have heq_f := hset_eq _ _
          (fun a b hab hb => by
            rw [Finset.mem_filter, Finset.mem_range] at hb ⊢
            exact ⟨by omega, hpref f1 a b hab hb.1 hb.2⟩)
          (fun a b hab hb => by
            rw [Finset.mem_filter, Finset.mem_range] at hb ⊢
            exact ⟨by omega, hpref f2 a b hab hb.1 hb.2⟩)
          hct
        have hmem := congrArg (fun S => i ∈ S) heq_f
        simp only [Finset.mem_filter, Finset.mem_range, hi, true_and, eq_iff_iff] at hmem
        exact hmem
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd ((hge_iff S1).mpr hlt) (lt_irrefl S1)
      · exact absurd ((hge_iff S2).mp hgt) (lt_irrefl S2)
    ext j
    have h1j := hS_eq (2 * j.val) (by have := j.isLt; omega)
    by_cases hlast : j.val = k1.val
    · have hfilt : ∀ f : Fin (k1.val + 1) → ℕ,
          (∑ i : Fin (k1.val + 1), if 2 * j.val < 2 * i.val + 1 then f i else 0) = f j := by
        intro f
        have hstep : ∀ i : Fin (k1.val + 1),
            (if 2 * j.val < 2 * i.val + 1 then f i else 0) = if i = j then f j else 0 := by
          intro i
          by_cases hij : i = j
          · subst hij; simp
          · have : i.val < k1.val := by have := i.isLt; have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
            rw [if_neg (by omega), if_neg hij]
        simp_rw [hstep]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hfilt f1, hfilt f2] at h1j
      exact h1j
    · have h2j := hS_eq (2 * j.val + 1) (by have := j.isLt; omega)
      have hdiff : ∀ f : Fin (k1.val + 1) → ℕ,
          (∑ i : Fin (k1.val + 1), if 2 * j.val < 2 * i.val + 1 then f i else 0) =
          (∑ i : Fin (k1.val + 1), if 2 * j.val + 1 < 2 * i.val + 1 then f i else 0) + f j := by
        intro f
        have hstep : ∀ i : Fin (k1.val + 1),
            (if 2 * j.val < 2 * i.val + 1 then f i else 0) =
            (if 2 * j.val + 1 < 2 * i.val + 1 then f i else 0) + if i = j then f j else 0 := by
          intro i
          by_cases hij : i = j
          · subst hij; simp
          · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
            simp only [hij, ↓reduceIte, add_zero]
            by_cases h : j.val < i.val
            · rw [if_pos (by omega), if_pos (by omega)]
            · rw [if_neg (by omega), if_neg (by omega)]
        simp_rw [hstep]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hdiff f1, hdiff f2] at h1j
      omega
  subst hg_eq; subst hf_eq; rfl

private lemma proof_main : type_of% @OMA.S_oeis_a053253.main := by
  intro n
  rw [a_eq_card_rhsFinset n]
  congr 1
  -- Establish bijection between `(rhsFinset n : Set _)` and `{μ : Nat.Partition (2 * n + 1) // OddRowsCols μ}`!
  have heq_card : (rhsFinset n).card = Nat.card {μ : Nat.Partition (2 * n + 1) // OddRowsCols μ} := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.ofBijective (fun q : rhsFinset n =>
      ⟨⟨buildParts q.1.1.val q.1.2.1 q.1.2.2,
        fun {p} hp => (buildParts_odd q.1.1.val q.1.2.1 q.1.2.2 p hp).pos,
        by rw [buildParts_sum]; have := mem_rhsFinset.mp q.2; nlinarith⟩,
       buildParts_oddRowsCols q.1.1.val q.1.2.1 q.1.2.2 n (mem_rhsFinset.mp q.2)⟩) ⟨?_, ?_⟩)
    · intro q1 q2 h
      apply Subtype.ext
      apply buildParts_inj q1.2 q2.2
      exact congrArg (fun x => x.1.parts) h
    · rintro ⟨μ, hμ⟩
      obtain ⟨k, f, g, hmem, hparts⟩ := extract_durfee μ hμ
      refine ⟨⟨⟨k, f, g⟩, hmem⟩, ?_⟩
      apply Subtype.ext
      apply Nat.Partition.ext
      exact hparts
  exact heq_card

end OMA.P_oeis_a053253

theorem OMA.solution : type_of% @OMA.S_oeis_a053253.main :=
  OMA.P_oeis_a053253.proof_main
