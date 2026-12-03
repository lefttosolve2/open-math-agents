import OMAStatements.S_mo_451789
import Mathlib

open OMA.S_mo_451789

theorem part1_451789 (R : Type) [Ring R] (x y : R) (m : ℕ) :
    (ad x)^[m] y = ∑ i ∈ Finset.range (m + 1),
      (-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i := by
  let L : AddMonoid.End R := AddMonoidHom.mulLeft x
  let Rr : AddMonoid.End R := AddMonoidHom.mulRight x
  have mL : ∀ z : R, L z = x * z := fun _ => rfl
  have mR : ∀ z : R, Rr z = z * x := fun _ => rfl
  have mulA : ∀ (f g : AddMonoid.End R) (z : R), (f * g) z = f (g z) := fun _ _ _ => rfl
  have addA : ∀ (f g : AddMonoid.End R) (z : R), (f + g) z = f z + g z := fun _ _ _ => rfl
  have negA : ∀ (f : AddMonoid.End R) (z : R), (-f) z = -(f z) := fun _ _ => rfl
  have sumA : ∀ (s : Finset ℕ) (f : ℕ → AddMonoid.End R) (z : R),
      (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
    intro s f z
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, addA, ih]
  have hL : ∀ (i : ℕ) (z : R), (L ^ i) z = x ^ i * z := by
    intro i
    induction i with
    | zero => intro z; simp
    | succ i ih =>
      intro z
      rw [pow_succ, mulA, ih, mL, pow_succ, mul_assoc]
  have hR : ∀ (i : ℕ) (z : R), ((-Rr) ^ i) z = (-1) ^ i * z * x ^ i := by
    intro i
    induction i with
    | zero => intro z; simp
    | succ i ih =>
      intro z
      rw [pow_succ, mulA, ih]
      rw [negA, mR, pow_succ, pow_succ']
      noncomm_ring
  have hcomm : Commute (-Rr) L := by
    rw [Commute, SemiconjBy]
    ext z
    rw [mulA, mulA, negA, negA, mR, mL, mL, mR]
    noncomm_ring
  have had : ∀ (n : ℕ) (z : R), (ad x)^[n] z = ((-Rr + L) ^ n) z := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', ih, pow_succ', mulA]
      rw [addA, negA, mL, mR]
      simp only [ad]
      abel
  rw [had, hcomm.add_pow]
  rw [sumA]
  simp only [mulA, AddMonoid.End.natCast_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hL, hR, nsmul_eq_mul, ← mul_assoc (x ^ (m - i)), ← (Nat.cast_commute _ (x ^ (m - i))).eq]
  simp only [mul_assoc]

theorem part2_451789 (R : Type) [Ring R] (p : ℕ) [hp : Fact p.Prime] [CharP R p] (x y : R) :
    (ad x)^[p] y = ad (x ^ p) y := by
  rw [part1_451789]
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.out.pos).symm⟩
  have hmid : ∀ i ∈ Finset.range q,
      (-1 : R) ^ (i + 1) * (p.choose (i + 1) : R) * x ^ (p - (i + 1)) * y * x ^ (i + 1) = 0 := by
    intro i hi
    have hi' : i < q := Finset.mem_range.mp hi
    have hdvd : p ∣ p.choose (i + 1) := hp.out.dvd_choose_self (by omega) (by omega)
    rw [(CharP.cast_eq_zero_iff R p _).mpr hdvd]
    simp
  have hneg : (-1 : R) ^ p = -1 := neg_one_pow_expChar R p
  conv_lhs => rw [hq, Finset.sum_range_succ, Finset.sum_range_succ']
  rw [Finset.sum_eq_zero (by rw [← hq]; exact hmid), ← hq]
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, pow_zero,
    Nat.cast_one, mul_one, one_mul, zero_add, hneg, ad]
  noncomm_ring

theorem OMA.solution : type_of% @OMA.S_mo_451789.main := by
  refine ⟨part1_451789, fun R _ p _ _ x y => part2_451789 R p x y, ?_⟩
  intro R _ p _ _ x y k
  induction k generalizing x y with
  | zero => simp [ad]
  | succ k ih =>
    have hf : (ad x)^[p ^ k] = ad (x ^ (p ^ k)) := funext (fun z => ih x z)
    rw [pow_succ, Function.iterate_mul, hf, part2_451789, ← pow_mul]
