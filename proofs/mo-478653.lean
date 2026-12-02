import OMAStatements.S_mo_478653
import Mathlib

theorem OMA.gauss478653 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (q : QuadraticForm (ZMod 2) V) [∀ x : V, Decidable (∀ y : V, q.polarBilin x y = 0)] :
    (∑ x : V, OMA.S_mo_478653.sign (q x)) ^ 2
      = (Fintype.card V : ℤ)
        * ∑ x : V, if ∀ y : V, q.polarBilin x y = 0 then OMA.S_mo_478653.sign (q x) else 0 := by
  have hs : ∀ a b : ZMod 2, OMA.S_mo_478653.sign (a + b)
      = OMA.S_mo_478653.sign a * OMA.S_mo_478653.sign b := by decide
  have hs1 : ∀ u : ZMod 2, u ≠ 0 → OMA.S_mo_478653.sign u = -1 := by decide
  have hs0 : OMA.S_mo_478653.sign 0 = 1 := by decide
  have hchar : ∀ z : V, ∑ x : V, OMA.S_mo_478653.sign (q.polarBilin z x)
      = if ∀ y : V, q.polarBilin z y = 0 then (Fintype.card V : ℤ) else 0 := by
    intro z
    split_ifs with h
    · rw [Finset.sum_congr rfl fun x _ => by rw [h x, hs0]]
      simp
    · push_neg at h
      obtain ⟨a, ha⟩ := h
      have h1 : ∑ x : V, OMA.S_mo_478653.sign (q.polarBilin z (x + a))
          = ∑ x : V, OMA.S_mo_478653.sign (q.polarBilin z x) :=
        Equiv.sum_comp (Equiv.addRight a) (fun x => OMA.S_mo_478653.sign (q.polarBilin z x))
      have h2 : ∀ x : V, OMA.S_mo_478653.sign (q.polarBilin z (x + a))
          = -OMA.S_mo_478653.sign (q.polarBilin z x) := by
        intro x
        rw [map_add, hs, hs1 _ ha]
        ring
      rw [Finset.sum_congr rfl (fun x _ => h2 x), Finset.sum_neg_distrib] at h1
      linarith
  have hterm : ∀ x z : V, OMA.S_mo_478653.sign (q x) * OMA.S_mo_478653.sign (q (x + z))
      = OMA.S_mo_478653.sign (q z) * OMA.S_mo_478653.sign (q.polarBilin z x) := by
    intro x z
    have hq : q (x + z) = q x + q z + q.polarBilin z x := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
      unfold QuadraticMap.polar
      ring
    rw [hq, ← hs, ← hs]
    congr 1
    have h2 : q x + q x = 0 := CharTwo.add_self_eq_zero (q x)
    linear_combination h2
  calc (∑ x : V, OMA.S_mo_478653.sign (q x)) ^ 2
      = ∑ x : V, ∑ y : V, OMA.S_mo_478653.sign (q x) * OMA.S_mo_478653.sign (q y) := by
        rw [sq, Finset.sum_mul_sum]
    _ = ∑ x : V, ∑ z : V, OMA.S_mo_478653.sign (q x) * OMA.S_mo_478653.sign (q (x + z)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact (Equiv.sum_comp (Equiv.addLeft x)
          (fun y => OMA.S_mo_478653.sign (q x) * OMA.S_mo_478653.sign (q y))).symm
    _ = ∑ x : V, ∑ z : V, OMA.S_mo_478653.sign (q z)
          * OMA.S_mo_478653.sign (q.polarBilin z x) := by
        simp only [hterm]
    _ = ∑ z : V, OMA.S_mo_478653.sign (q z)
          * ∑ x : V, OMA.S_mo_478653.sign (q.polarBilin z x) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = ∑ z : V, OMA.S_mo_478653.sign (q z)
          * (if ∀ y : V, q.polarBilin z y = 0 then (Fintype.card V : ℤ) else 0) := by
        simp only [hchar]
    _ = (Fintype.card V : ℤ)
        * ∑ x : V, if ∀ y : V, q.polarBilin x y = 0 then OMA.S_mo_478653.sign (q x) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_478653.main := by
  intro n S q
  classical
  letI : Fintype ↥S := Fintype.ofFinite ↥S
  have h := OMA.gauss478653 (q.comp S.subtype)
  simp only [OMA.S_mo_478653.quadraticSum, OMA.S_mo_478653.radicalSum]
  rw [Nat.card_eq_fintype_card]
  convert h
