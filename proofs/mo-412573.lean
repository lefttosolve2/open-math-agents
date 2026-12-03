import OMAStatements.S_mo_412573
import Mathlib.Tactic.Ring

namespace OMA.S_mo_412573

open scoped BigOperators
open PowerSeries

variable {R : Type*} [CommRing R]

private theorem monomial_prod {ι : Type*} (s : Finset ι) (d : ι → ℕ) (a : ι → R) :
    monomial (∑ i ∈ s, d i) (∏ i ∈ s, a i) = ∏ i ∈ s, monomial (d i) (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi, ← monomial_mul_monomial, ← ih]

private theorem monomial_weight (n : ℕ) (a b : R) :
    monomial n (a * b) = C a * monomial n b := by
  rw [← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add]

private noncomputable def treeSeries (m : ℕ → R) (b h : ℕ) : PowerSeries R :=
  ∑ t : PlaneTree b h, monomial (t.leaves h) (t.weight m h)

private theorem forestSeries (m : ℕ → R) (b h d : ℕ) :
    (∑ f : Fin d → PlaneTree b h, ∏ i, monomial ((f i).leaves h) ((f i).weight m h)) =
      treeSeries m b h ^ d := by
  rw [← Fintype.prod_sum (fun (_ : Fin d) (t : PlaneTree b h) =>
    monomial (t.leaves h) (t.weight m h))]
  simp [treeSeries]

private theorem treeSeries_zero (m : ℕ → R) (b : ℕ) :
    treeSeries m b 0 = X := by
  change (∑ _ : Unit, monomial 1 (1 : R)) = X
  simp [X_eq]

private theorem treeSeries_succ (m : ℕ → R) (b h : ℕ) :
    treeSeries m b (h + 1) =
      X - ∑ k : Fin b, C (m (k.val + 1)) * treeSeries m b h ^ (k.val + 2) := by
  classical
  change (∑ t : Unit ⊕ (Σ k : Fin b, Fin (k.val + 2) → PlaneTree b h),
      monomial (PlaneTree.leaves (h + 1) t) (PlaneTree.weight m (h + 1) t)) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [PlaneTree.leaves, PlaneTree.weight, Fintype.sum_unique, ← X_eq]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [monomial_weight, monomial_prod, map_neg, neg_mul]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, forestSeries]

private noncomputable def partialCumulants (m : ℕ → R) (b : ℕ) (q : PowerSeries R) : PowerSeries R :=
  1 + ∑ k : Fin b, C (m (k.val + 1)) * q ^ (k.val + 1)

private theorem diagramSeries (m : ℕ → R) (b : ℕ) :
    (∑ t : Diagram b, monomial t.leaves (t.weight m)) =
      partialCumulants m b (treeSeries m b b) := by
  classical
  change (∑ t : Unit ⊕ (Σ k : Fin b, Fin (k.val + 1) → PlaneTree b b),
      monomial (Diagram.leaves t) (Diagram.weight m t)) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [Diagram.leaves, Diagram.weight, Fintype.sum_unique, monomial_zero_eq_C_apply,
    map_one, partialCumulants]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [monomial_weight, monomial_prod, ← Finset.mul_sum, forestSeries]

private theorem constantCoeff_inverseMoment (m : ℕ → R) :
    (inverseMomentSeries m).constantCoeff = 0 := by
  simp [inverseMomentSeries]

private theorem inverseMoment_mul (m : ℕ → R) :
    inverseMomentSeries m * freeCumulantSeries m = X := by
  have h := (X * normalizedMoments m).subst_substInvOfIsUnit_right
    (by simp) (by simp [coeff_succ_X_mul, normalizedMoments])
  change (X * normalizedMoments m).subst (inverseMomentSeries m) = X at h
  have hs := HasSubst.of_constantCoeff_zero (constantCoeff_inverseMoment m)
  rwa [subst_mul hs, subst_X hs] at h

private theorem moments_truncation (m : ℕ → R) (b : ℕ) :
    (X : PowerSeries R) ^ (b + 1) ∣ normalizedMoments m - partialCumulants m b X := by
  classical
  rw [X_pow_dvd_iff]
  intro j hj
  rw [map_sub, sub_eq_zero]
  cases j with
  | zero =>
    simp [normalizedMoments, partialCumulants]
  | succ j =>
    have hjb : j < b := by omega
    let k : Fin b := ⟨j, hjb⟩
    simp only [normalizedMoments, coeff_mk, partialCumulants, map_add, coeff_one,
      Nat.succ_ne_zero, if_false, zero_add, map_sum, coeff_C_mul_X_pow, Nat.succ.injEq]
    rw [Finset.sum_eq_single k]
    · simp [k]
    · intro i _ hi
      apply if_neg
      intro heq
      exact hi (Fin.ext heq.symm)
    · simp

private theorem substitute_partialCumulants (m : ℕ → R) (b : ℕ)
    {q : PowerSeries R} (hq : HasSubst q) :
    (partialCumulants m b X).subst q = partialCumulants m b q := by
  simp only [partialCumulants, ← coe_substAlgHom hq, map_add, map_one, map_sum,
    map_mul, map_pow, substAlgHom_X]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [coe_substAlgHom, subst_C]
  rfl

private theorem cumulants_truncation (m : ℕ → R) (b : ℕ) :
    (X : PowerSeries R) ^ (b + 1) ∣
      freeCumulantSeries m - partialCumulants m b (inverseMomentSeries m) := by
  let q := inverseMomentSeries m
  have hq : HasSubst q := HasSubst.of_constantCoeff_zero (constantCoeff_inverseMoment m)
  have hd : (X : PowerSeries R) ∣ q := X_dvd_iff.mpr (constantCoeff_inverseMoment m)
  obtain ⟨e, he⟩ := moments_truncation m b
  have hs := congrArg (substAlgHom (R := R) hq) he
  simp only [map_sub, map_mul, map_pow, substAlgHom_X] at hs
  simp only [coe_substAlgHom, substitute_partialCumulants m b hq] at hs
  change (X : PowerSeries R) ^ (b + 1) ∣
    (normalizedMoments m).subst q - partialCumulants m b q
  rw [hs]
  exact (pow_dvd_pow_of_dvd hd _).trans (dvd_mul_right _ _)

private theorem treeSeries_dvd (m : ℕ → R) (b h : ℕ) :
    (X : PowerSeries R) ∣ treeSeries m b h := by
  induction h with
  | zero => rw [treeSeries_zero]
  | succ h ih =>
    rw [treeSeries_succ]
    exact dvd_sub dvd_rfl (Finset.dvd_sum fun k _ =>
      dvd_mul_of_dvd_right (ih.pow (by omega)) _)

private theorem dvd_pow_sub_pow_succ {x u v : PowerSeries R} {a : ℕ}
    (hu : x ∣ u) (hv : x ∣ v) (hd : x ^ a ∣ u - v) (k : ℕ) :
    x ^ (a + 1) ∣ u ^ (k + 2) - v ^ (k + 2) := by
  induction k with
  | zero =>
    have he : u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
    rw [he, pow_succ]
    exact mul_dvd_mul hd (dvd_add hu hv)
  | succ k ih =>
    have he : u ^ (k + 1 + 2) - v ^ (k + 1 + 2) =
        (u ^ (k + 2) - v ^ (k + 2)) * u + v ^ (k + 2) * (u - v) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ, pow_succ v]
      ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_left ih _)
      (by rw [pow_succ, mul_comm (x ^ a) x]
          exact mul_dvd_mul (hv.pow (by omega)) hd)

private theorem inverseMoment_truncation (m : ℕ → R) (b : ℕ) :
    (X : PowerSeries R) ^ (b + 2) ∣
      inverseMomentSeries m -
        (X - ∑ k : Fin b, C (m (k.val + 1)) * inverseMomentSeries m ^ (k.val + 2)) := by
  let q := inverseMomentSeries m
  have hx : (X : PowerSeries R) ∣ q := X_dvd_iff.mpr (constantCoeff_inverseMoment m)
  have hp := mul_dvd_mul hx (cumulants_truncation m b)
  rw [← pow_succ', show b + 1 + 1 = b + 2 by omega, mul_sub, inverseMoment_mul] at hp
  have hmul : q * partialCumulants m b q =
      q + ∑ k : Fin b, C (m (k.val + 1)) * q ^ (k.val + 2) := by
    rw [partialCumulants, mul_add, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_assoc, mul_comm q (C _), mul_assoc, ← pow_succ']
  rw [hmul] at hp
  have he : q - (X - ∑ k : Fin b, C (m (k.val + 1)) * q ^ (k.val + 2)) =
      -(X - (q + ∑ k : Fin b, C (m (k.val + 1)) * q ^ (k.val + 2))) := by ring
  change (X : PowerSeries R) ^ (b + 2) ∣
    q - (X - ∑ k : Fin b, C (m (k.val + 1)) * q ^ (k.val + 2))
  rw [he, dvd_neg]
  exact hp

private theorem treeSeries_approx (m : ℕ → R) (b h : ℕ) (hh : h ≤ b) :
    (X : PowerSeries R) ^ (h + 1) ∣ inverseMomentSeries m - treeSeries m b h := by
  let q := inverseMomentSeries m
  have hx : (X : PowerSeries R) ∣ q := X_dvd_iff.mpr (constantCoeff_inverseMoment m)
  induction h with
  | zero =>
    rw [treeSeries_zero, Nat.zero_add, pow_one]
    exact dvd_sub hx dvd_rfl
  | succ h ih =>
    have hd := ih (by omega)
    have hr := (pow_dvd_pow (X : PowerSeries R) (show h + 1 + 1 ≤ b + 2 by omega)).trans
      (inverseMoment_truncation m b)
    have hs : (X : PowerSeries R) ^ (h + 1 + 1) ∣
        (∑ k : Fin b, C (m (k.val + 1)) * q ^ (k.val + 2)) -
          ∑ k : Fin b, C (m (k.val + 1)) * treeSeries m b h ^ (k.val + 2) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro k _
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (dvd_pow_sub_pow_succ hx (treeSeries_dvd m b h) hd k.val) _
    have ht := dvd_add hr (dvd_sub_comm.mp hs)
    rw [treeSeries_succ]
    convert ht using 1
    change q - (X - ∑ k : Fin b, C (m (k.val + 1)) * treeSeries m b h ^ (k.val + 2)) =
      q - (X - ∑ k : Fin b, C (m (k.val + 1)) * q ^ (k.val + 2)) +
        ((∑ k : Fin b, C (m (k.val + 1)) * treeSeries m b h ^ (k.val + 2)) -
          ∑ k : Fin b, C (m (k.val + 1)) * q ^ (k.val + 2))
    ring

private theorem diagram_approx (m : ℕ → R) (n : ℕ) :
    (X : PowerSeries R) ^ (n + 1) ∣
      freeCumulantSeries m - partialCumulants m n (treeSeries m n n) := by
  have h := cumulants_truncation m n
  have hd := treeSeries_approx m n n le_rfl
  have hs : (X : PowerSeries R) ^ (n + 1) ∣
      partialCumulants m n (inverseMomentSeries m) -
        partialCumulants m n (treeSeries m n n) := by
    simp only [partialCumulants, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      ← mul_sub]
    exact Finset.dvd_sum fun k _ =>
      dvd_mul_of_dvd_right (hd.trans (sub_dvd_pow_sub_pow _ _ _)) _
  simpa only [sub_add_sub_cancel] using dvd_add h hs

end OMA.S_mo_412573

open OMA.S_mo_412573 PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_412573.main := by
  intro R _ m n
  classical
  have h := X_pow_dvd_iff.mp (diagram_approx m n) n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero, ← diagramSeries] at h
  simpa only [map_sum, coeff_monomial, eq_comm (a := n)] using h
