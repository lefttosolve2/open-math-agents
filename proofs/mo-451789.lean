import OMAStatements.S_mo_451789
import Mathlib

/- Binomial formula for the iterated commutator, by induction on m. -/
theorem OMA.sol451789_aux1 (R : Type) [Ring R] (x y : R) (m : ℕ) :
    (OMA.S_mo_451789.ad x)^[m] y = ∑ i ∈ Finset.range (m + 1),
        (-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [OMA.S_mo_451789.ad]
    have hc : ∀ i : ℕ, x * ((-1 : R) ^ i * (m.choose i : R))
        = (-1 : R) ^ i * (m.choose i : R) * x :=
      fun i => ((((Commute.neg_one_left x).pow_left i).mul_left (Nat.cast_commute _ x)).eq).symm
    have hx : x * ∑ i ∈ Finset.range (m + 1),
          (-1 : R) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i
        = ∑ i ∈ Finset.range (m + 1),
          (-1 : R) ^ i * (m.choose i : R) * x ^ (m + 1 - i) * y * x ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : x * ((-1 : R) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i)
          = (x * ((-1 : R) ^ i * (m.choose i : R))) * x ^ (m - i) * y * x ^ i := by
        simp only [mul_assoc]
      rw [h1, hc i, Nat.succ_sub hi', pow_succ']
      simp only [mul_assoc]
    have hs : (∑ i ∈ Finset.range (m + 1),
          (-1 : R) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i) * x
        = ∑ i ∈ Finset.range (m + 1),
          (-1 : R) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ (i + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ, ← mul_assoc]
    have ht : ∑ i ∈ Finset.range (m + 1),
          (-1 : R) ^ i * (m.choose i : R) * x ^ (m + 1 - i) * y * x ^ i
        = ∑ i ∈ Finset.range (m + 1),
            (-1 : R) ^ (i + 1) * (m.choose (i + 1) : R) * x ^ (m - i) * y * x ^ (i + 1)
          + x ^ (m + 1) * y := by
      have h2 := Finset.sum_range_succ
        (fun i => (-1 : R) ^ i * (m.choose i : R) * x ^ (m + 1 - i) * y * x ^ i) (m + 1)
      have h3 := Finset.sum_range_succ'
        (fun i => (-1 : R) ^ i * (m.choose i : R) * x ^ (m + 1 - i) * y * x ^ i) (m + 1)
      simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero] at h2
      rw [← h2, h3]
      simp
    rw [hx, hs, ht, Finset.sum_range_succ' _ (m + 1)]
    simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right, Nat.choose_zero_right,
      Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero, mul_add, add_mul, pow_succ,
      Finset.sum_add_distrib, mul_neg, neg_mul, Finset.sum_neg_distrib]
    abel

/- In characteristic p only the terms i = 0 and i = p survive. -/
theorem OMA.sol451789_aux2 (R : Type) [Ring R] (p : ℕ) [Fact p.Prime] [CharP R p] (x y : R) :
    (OMA.S_mo_451789.ad x)^[p] y = OMA.S_mo_451789.ad (x ^ p) y := by
  have hp : p.Prime := Fact.out
  rw [OMA.sol451789_aux1, Finset.sum_range_succ, Finset.sum_eq_single 0]
  · simp [neg_one_pow_char R p, OMA.S_mo_451789.ad, sub_eq_add_neg]
  · intro i hi hi0
    have h0 : (p.choose i : R) = 0 :=
      (CharP.cast_eq_zero_iff R p _).mpr (hp.dvd_choose_self hi0 (Finset.mem_range.mp hi))
    rw [h0]
    simp
  · intro h
    exact absurd (Finset.mem_range.mpr hp.pos) h

/- Iterating the previous lemma. -/
theorem OMA.sol451789_aux3 (R : Type) [Ring R] (p : ℕ) [Fact p.Prime] [CharP R p] (x : R)
    (k : ℕ) : (OMA.S_mo_451789.ad x)^[p ^ k] = OMA.S_mo_451789.ad (x ^ (p ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    funext y
    rw [pow_succ, Function.iterate_mul, ih, OMA.sol451789_aux2, ← pow_mul]

theorem OMA.solution : type_of% @OMA.S_mo_451789.main := by
  refine ⟨fun R _ x y m => OMA.sol451789_aux1 R x y m,
    fun R _ p _ _ x y => OMA.sol451789_aux2 R p x y, fun R _ p _ _ x y k => ?_⟩
  rw [OMA.sol451789_aux3]
