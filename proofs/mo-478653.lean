import OMAStatements.S_mo_478653

open OMA.S_mo_478653
open scoped BigOperators

namespace BinaryQuadraticSumProof

private lemma binary_sign_add (a b : ZMod 2) :
    sign (a + b) = sign a * sign b := by
  revert a b
  decide

private lemma binary_sign_square (a : ZMod 2) : sign a * sign a = 1 := by
  revert a
  decide

private lemma sum_translate {V : Type*} [AddCommGroup V] [Fintype V]
    (f : V → ℤ) (a : V) : (∑ x, f (a + x)) = ∑ x, f x := by
  let e : V ≃ V :=
    { toFun := fun x => a + x
      invFun := fun x => -a + x
      left_inv := by intro x; simp [← add_assoc]
      right_inv := by intro x; simp [← add_assoc] }
  exact e.sum_comp f

private lemma linear_sign_sum {V : Type*} [AddCommGroup V] [Fintype V]
    (f : V →+ ZMod 2) :
    (∑ x, sign (f x)) = if ∀ x, f x = 0 then (Fintype.card V : ℤ) else 0 := by
  classical
  by_cases h : ∀ x, f x = 0
  · simp [h, sign]
  · rw [if_neg h]
    obtain ⟨a, ha⟩ := not_forall.mp h
    have hs := sum_translate (fun x => sign (f x)) a
    have he : (∑ x, sign (f (a + x))) = -(∑ x, sign (f x)) := by
      simp_rw [map_add, binary_sign_add, show sign (f a) = -1 by simp [sign, ha]]
      simp
    linarith

private lemma quadratic_sign_pair {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (q : QuadraticForm (ZMod 2) V) (x y : V) :
    sign (q (x + y)) * sign (q y) = sign (q x) * sign (q.polarBilin x y) := by
  have hp : q (x + y) = q x + q y + q.polarBilin x y := by
    change q (x + y) = q x + q y + (q (x + y) - q x - q y)
    ring
  rw [hp, binary_sign_add, binary_sign_add]
  calc
    sign (q x) * sign (q y) * sign (q.polarBilin x y) * sign (q y) =
        (sign (q x) * sign (q.polarBilin x y)) * (sign (q y) * sign (q y)) := by ring
    _ = _ := by rw [binary_sign_square, mul_one]

private lemma quadratic_sum_identity {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] (q : QuadraticForm (ZMod 2) V) :
    (∑ x, sign (q x)) ^ 2 = (Fintype.card V : ℤ) *
      ∑ x, if ∀ y, q.polarBilin x y = 0 then sign (q x) else 0 := by
  classical
  calc
    (∑ x, sign (q x)) ^ 2 = ∑ y, ∑ x, sign (q (x + y)) * sign (q y) := by
      rw [pow_two, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_mul]
      simpa only [add_comm] using (sum_translate (fun x => sign (q x) * sign (q y)) y).symm
    _ = ∑ x, ∑ y, sign (q (x + y)) * sign (q y) := Finset.sum_comm
    _ = ∑ x, sign (q x) * ∑ y, sign (q.polarBilin x y) := by
      simp_rw [quadratic_sign_pair, Finset.mul_sum]
    _ = ∑ x, (Fintype.card V : ℤ) *
        (if ∀ y, q.polarBilin x y = 0 then sign (q x) else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hs := linear_sign_sum (q.polarBilin x).toAddMonoidHom
      change (∑ y, sign (q.polarBilin x y)) =
        (if ∀ y, q.polarBilin x y = 0 then (Fintype.card V : ℤ) else 0) at hs
      rw [hs]
      split_ifs <;> ring
    _ = _ := (Finset.mul_sum ..).symm

end BinaryQuadraticSumProof

theorem OMA.solution : type_of% @OMA.S_mo_478653.main := by
  classical
  intro n S q
  let _ := Fintype.ofFinite S
  change (∑ x : S, sign ((q.comp S.subtype) x)) ^ 2 =
    (Nat.card S : ℤ) * ∑ x : S,
      if ∀ y : S, (q.comp S.subtype).polarBilin x y = 0
      then sign ((q.comp S.subtype) x) else 0
  rw [Nat.card_eq_fintype_card]
  exact BinaryQuadraticSumProof.quadratic_sum_identity (q.comp S.subtype)
