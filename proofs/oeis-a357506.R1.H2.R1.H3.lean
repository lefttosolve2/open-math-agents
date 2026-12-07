import OMAReductions.R_oeis_a357506_R1_H2_R1

/-!
Jacobsthal's central binomial congruence for the Apéry reduction by @adammcarter.
Formalization by @manolosake. We work in ZMod (q^3) with q = p^r. Reflection
pairs off the linear terms. Doubling the reduced residues makes the remaining
quadratic contribution vanish. No division by p takes place in ZMod.
-/

open Finset

namespace CentralLift

private lemma linearProduct {R : Type} [CommRing R] (s : Finset ℕ)
    (x : R) (hx : x * x = 0) (f : ℕ → R) :
    ∏ i ∈ s, (1 - x * f i) = 1 - x * ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih]
    linear_combination (f a * ∑ i ∈ s, f i) * hx

private lemma unitCast {q i : ℕ} (h : q.Coprime i) :
    IsUnit (i : ZMod (q ^ 3)) :=
  (ZMod.isUnit_iff_coprime _ _).2 (h.symm.pow_right 3)

private lemma scale {q i j : ℕ} (hi : q.Coprime i) (hj : q.Coprime j)
    (hd : j ≡ 2 * i [MOD q]) :
    (q : ZMod (q ^ 3)) ^ 2 * ((i : ZMod (q ^ 3))⁻¹) ^ 2 =
      4 * ((q : ZMod (q ^ 3)) ^ 2 * ((j : ZMod (q ^ 3))⁻¹) ^ 2) := by
  have h := (hd.pow 2).mul_left' (q ^ 2)
  rw [← pow_succ, ← ZMod.natCast_eq_natCast_iff] at h
  push_cast at h
  have ai := ZMod.mul_inv_of_unit _ (unitCast hi)
  have aj := ZMod.mul_inv_of_unit _ (unitCast hj)
  calc
    _ = (q : ZMod (q ^ 3)) ^ 2 * (j : ZMod (q ^ 3)) ^ 2 *
        ((j : ZMod (q ^ 3))⁻¹) ^ 2 * ((i : ZMod (q ^ 3))⁻¹) ^ 2 := by
      rw [mul_assoc _ ((j : ZMod (q ^ 3)) ^ 2), ← mul_pow (j : ZMod (q ^ 3)), aj, one_pow, mul_one]
    _ = _ := by
      rw [h]
      calc
        _ = 4 * ((q : ZMod (q ^ 3)) ^ 2 * ((j : ZMod (q ^ 3))⁻¹) ^ 2) *
            ((i : ZMod (q ^ 3)) * (i : ZMod (q ^ 3))⁻¹) ^ 2 := by ring
        _ = _ := by rw [ai, one_pow, mul_one]

private lemma quadratic (q : ℕ) (hq : 2 < q) (h2 : q.Coprime 2) (h3 : q.Coprime 3) :
    (q : ZMod (q ^ 3)) ^ 2 *
      (∑ i ∈ range q with q.Coprime i, ((i : ZMod (q ^ 3))⁻¹) ^ 2) = 0 := by
  let s := (range q).filter (fun i => q.Coprime i)
  let d := fun i : ℕ => 2 * i % q
  have dm : ∀ i ∈ s, d i ∈ s := by
    intro i hi
    have h := h2.mul_right (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    apply Nat.Coprime.symm
    exact (Nat.mod_modEq (2 * i) q).gcd_eq.trans h.symm
  have inj : Set.InjOn d (s : Set ℕ) := by
    intro i hi j hj e
    have k : 2 * i ≡ 2 * j [MOD q] := e
    exact (k.cancel_left_of_coprime h2).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)
  have im : s.image d = s := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr dm
    · exact (card_image_iff.mpr inj).ge
  let t := fun i : ℕ => (q : ZMod (q ^ 3)) ^ 2 * ((i : ZMod (q ^ 3))⁻¹) ^ 2
  have sum : ∑ i ∈ s, t i = 4 * ∑ i ∈ s, t i := by
    calc
      _ = ∑ i ∈ s, 4 * t (d i) := by
        refine sum_congr rfl fun i hi => ?_
        exact scale (mem_filter.mp hi).2 (mem_filter.mp (dm i hi)).2 (Nat.mod_modEq _ _)
      _ = _ := by rw [← mul_sum, ← sum_image inj, im]
  rw [mul_sum]
  change ∑ i ∈ s, t i = 0
  have u : IsUnit (3 : ZMod (q ^ 3)) := by simpa using unitCast h3
  apply u.mul_left_cancel
  linear_combination -sum

/-- Reflection changes each paired factor into a difference of squares. -/
private lemma reducedProduct (q : ℕ) (hq : 2 < q) (h2 : q.Coprime 2) (h3 : q.Coprime 3) :
    (∏ i ∈ range q with q.Coprime i, ((q : ZMod (q ^ 3)) + i)) =
       ∏ i ∈ range q with q.Coprime i, (i : ZMod (q ^ 3)) := by
  let s := (range q).filter (fun i => q.Coprime i)
  have lt : ∀ i ∈ s, i < q := fun i hi => mem_range.mp (mem_filter.mp hi).1
  have ref : ∀ i ∈ s, q - i ∈ s := by
    intro i hi
    have c := (mem_filter.mp hi).2
    have h : i ≠ 0 := by
      rintro rfl
      have := (Nat.coprime_zero_right q).mp c
      omega
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      (Nat.coprime_self_sub_right (lt i hi).le).mpr c⟩
  have inv : ∀ i ∈ s, q - (q - i) = i := fun i hi => Nat.sub_sub_self (lt i hi).le
  have reflProd : (∏ i ∈ s, ((q : ZMod (q ^ 3)) - i)) = ∏ i ∈ s, (i : ZMod (q ^ 3)) := by
    apply prod_nbij' (q - ·) (q - ·) ref ref inv inv
    exact fun i hi => (Nat.cast_sub (lt i hi).le).symm
  have ev : Even s.card := Nat.totient_even hq
  have nul : (q : ZMod (q ^ 3)) ^ 2 * (q : ZMod (q ^ 3)) ^ 2 = 0 := by
    have h : (q : ZMod (q ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    calc
      _ = (q : ZMod (q ^ 3)) ^ 3 * q := by ring
      _ = _ := by rw [h, zero_mul]
  have correction : (∏ i ∈ s, (1 - (q : ZMod (q ^ 3)) ^ 2 *
      ((i : ZMod (q ^ 3))⁻¹) ^ 2)) = 1 := by
    rw [linearProduct _ _ nul, show (q : ZMod (q ^ 3)) ^ 2 *
      (∑ i ∈ s, ((i : ZMod (q ^ 3))⁻¹) ^ 2) = 0 from quadratic q hq h2 h3, sub_zero]
  have u : IsUnit (∏ i ∈ s, (i : ZMod (q ^ 3))) :=
    IsUnit.prod_iff.mpr fun i hi => unitCast (mem_filter.mp hi).2
  apply u.mul_right_cancel
  calc
    _ = ∏ i ∈ s, ((q : ZMod (q ^ 3)) + i) * ((q : ZMod (q ^ 3)) - i) := by
      rw [prod_mul_distrib, reflProd]
    _ = ∏ i ∈ s, (-(i : ZMod (q ^ 3)) * i) *
        (1 - (q : ZMod (q ^ 3)) ^ 2 * ((i : ZMod (q ^ 3))⁻¹) ^ 2) := by
      refine prod_congr rfl fun i hi => ?_
      have ai := ZMod.mul_inv_of_unit _ (unitCast (q := q) (i := i) (mem_filter.mp hi).2)
      calc
        _ = (q : ZMod (q ^ 3)) ^ 2 * ((i : ZMod (q ^ 3)) * (i : ZMod (q ^ 3))⁻¹) ^ 2 -
            (i : ZMod (q ^ 3)) ^ 2 := by rw [ai]; ring
        _ = _ := by ring
    _ = _ := by
      rw [prod_mul_distrib, correction, mul_one, prod_mul_distrib, prod_neg, ev.neg_one_pow, one_mul]

private lemma blocks (p m a : ℕ) (hp : 0 < p) :
    (∏ i ∈ Icc 1 (p * m), (p * a + i)) =
    p ^ m * (∏ i ∈ Icc 1 m, (a + i)) *
      ∏ i ∈ Icc 1 (p * m) with ¬p ∣ i, (p * a + i) := by
  rw [← prod_filter_mul_prod_filter_not (Icc 1 (p * m)) (fun i => p ∣ i)]
  congr 1
  have im : (Icc 1 (p * m)).filter (fun i => p ∣ i) = (Icc 1 m).image (p * ·) := by
    ext i
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, k, rfl⟩
      refine ⟨k, ⟨?_, Nat.le_of_mul_le_mul_left h2 hp⟩, rfl⟩
      by_contra! h
      simp [show k = 0 by omega] at h1
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hp h1, Nat.mul_le_mul_left _ h2⟩, dvd_mul_right _ _⟩
  rw [im, prod_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp e)]
  simp_rw [← Nat.mul_add, prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel]

private lemma rising (n a : ℕ) :
    (∏ i ∈ Icc 1 n, (a + i)) = n.factorial * (a + n).choose n := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range,
    ← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  exact prod_congr rfl fun i _ => (Nat.add_assoc _ _ _).symm

private lemma binomialIdentity (p m : ℕ) (hp : 0 < p) :
    (2 * (p * m)).choose (p * m) * (∏ i ∈ Icc 1 (p * m) with ¬p ∣ i, i) =
      (2 * m).choose m * ∏ i ∈ Icc 1 (p * m) with ¬p ∣ i, (p * m + i) := by
  have a := blocks p m m hp
  have b := blocks p m 0 hp
  rw [rising, rising, ← two_mul, ← two_mul] at a
  rw [rising, rising] at b
  simp only [mul_zero, zero_add, Nat.choose_self, mul_one] at b
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos hp m) (Nat.factorial_pos m))
  rw [b] at a
  convert a using 1 <;> ring

private lemma liftCentral (p m q : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (hm : q = p * m) (hq : 2 < q) (hc : ∀ i, q.Coprime i ↔ ¬p ∣ i) :
    (2 * q).choose q ≡ (2 * m).choose m [MOD q ^ 3] := by
  have s : (Icc 1 q).filter (fun i => ¬p ∣ i) = (range q).filter (fun i => q.Coprime i) := by
    ext i
    simp only [mem_filter, mem_Icc, mem_range, ← hc]
    by_cases h : q.Coprime i
    · have n : i ≠ 0 := by
        rintro rfl
        have := (Nat.coprime_zero_right q).mp h
        omega
      have ne : i ≠ q := by
        intro e
        subst i
        have : q = 1 := by simpa [Nat.Coprime] using h
        omega
      have a : (1 ≤ i ∧ i ≤ q) ↔ i < q := by omega
      rw [a]
    · simp [h]
  have h2 : q.Coprime 2 := (hc 2).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : q.Coprime 3 := (hc 3).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have b := binomialIdentity p m hp.pos
  rw [← hm, s] at b
  have e := congrArg (fun a : ℕ => (a : ZMod (q ^ 3))) b
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add] at e
  rw [reducedProduct q hq h2 h3] at e
  have u : IsUnit (∏ i ∈ range q with q.Coprime i, (i : ZMod (q ^ 3))) :=
    IsUnit.prod_iff.mpr fun i hi => unitCast (mem_filter.mp hi).2
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (u.mul_right_cancel e)

end CentralLift

theorem OMA.solution : OMA.R_oeis_a357506_R1_H2_R1.H3 := by
  intro p r hp h5 hr
  rw [mul_comm 3 r, pow_mul]
  apply CentralLift.liftCentral p (p ^ (r - 1)) (p ^ r) hp h5
  · nth_rw 1 [← Nat.sub_add_cancel hr]
    rw [pow_succ']
  · exact lt_of_lt_of_le (show 2 < p by omega) (Nat.le_self_pow (by omega) p)
  · intro i
    rw [Nat.coprime_pow_left_iff hr, hp.coprime_iff_not_dvd]
