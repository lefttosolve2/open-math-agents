import OMAStatements.S_oeis_a003989
import Mathlib

/-! Proof. `(addRight n)^i x = x + i • n`, so two labels lie in the same cycle iff their difference
lies in the cyclic subgroup `⟨n⟩` of `ZMod m`. The cycles are therefore the cosets of `⟨n⟩`, whose
number is the index `m / addOrderOf n = m / (m / gcd m n) = gcd m n`. -/

lemma OMA.P003989.zpow_addRight_apply {G : Type*} [AddCommGroup G] (x : G) :
    ∀ (i : ℤ) (a : G), ((Equiv.addRight x) ^ i) a = a + i • x := by
  intro i
  induction i using Int.induction_on with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, Equiv.coe_addRight, add_zsmul, one_zsmul]
    simp only [add_comm, add_left_comm, add_assoc]
  | pred k ih =>
    intro a
    have hinv : (Equiv.addRight x)⁻¹ a = a - x := by
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; simp
    rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih, sub_zsmul, one_zsmul]
    simp only [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

open OMA.S_oeis_a003989 in
theorem OMA.solution : type_of% @OMA.S_oeis_a003989.main := by
  intro m n hm hn
  have hm0 : m ≠ 0 := by omega
  have : NeZero m := ⟨hm0⟩
  set H : AddSubgroup (ZMod m) := AddSubgroup.zmultiples (n : ZMod m) with hH
  -- the cycle relation is the coset relation of `H`
  have hrel : Equiv.Perm.SameCycle.setoid (Equiv.addRight (n : ZMod m)) =
      QuotientAddGroup.leftRel H := by
    ext a b
    rw [QuotientAddGroup.leftRel_apply]
    show Equiv.Perm.SameCycle (Equiv.addRight (n : ZMod m)) a b ↔ -a + b ∈ H
    constructor
    · rintro ⟨i, hi⟩
      rw [OMA.P003989.zpow_addRight_apply] at hi
      rw [hH, AddSubgroup.mem_zmultiples_iff]
      exact ⟨i, by rw [← hi]; abel⟩
    · intro h
      rw [hH, AddSubgroup.mem_zmultiples_iff] at h
      obtain ⟨i, hi⟩ := h
      refine ⟨i, ?_⟩
      rw [OMA.P003989.zpow_addRight_apply, hi]
      abel
  have hcard : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (Equiv.addRight (n : ZMod m)))) =
      H.index := by
    rw [AddSubgroup.index]
    exact Nat.card_congr (Quotient.congr (Equiv.refl _) (fun a b => by rw [hrel]; rfl))
  rw [hcard]
  have hidx := AddSubgroup.index_mul_card H
  rw [hH, Nat.card_zmultiples, ZMod.addOrderOf_coe n hm0, Nat.card_zmod] at hidx
  have hg : 0 < m / m.gcd n := Nat.div_pos (Nat.gcd_le_left n (by omega)) (Nat.gcd_pos_of_pos_left n (by omega))
  have hdvd : m.gcd n ∣ m := Nat.gcd_dvd_left m n
  have hm' : m = m.gcd n * (m / m.gcd n) := (Nat.mul_div_cancel' hdvd).symm
  have : (AddSubgroup.zmultiples (n : ZMod m)).index * (m / m.gcd n) = m.gcd n * (m / m.gcd n) := by
    rw [hidx]; exact hm'
  exact Nat.eq_of_mul_eq_mul_right hg this
