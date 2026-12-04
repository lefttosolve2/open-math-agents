import OMAStatements.S_mo_478653

open OMA.S_mo_478653
open scoped BigOperators

private theorem sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  revert a b
  decide

private theorem sign_sq (a : ZMod 2) : sign a * sign a = 1 := by
  unfold sign
  split_ifs <;> norm_num

private theorem linear_sum {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (l : V →ₗ[ZMod 2] ZMod 2) :
    (∑ x : V, sign (l x)) = if ∀ x, l x = 0 then (Fintype.card V : ℤ) else 0 := by
  classical
  split_ifs with h
  · simp [h, sign]
  · push Not at h
    obtain ⟨u, hu⟩ := h
    have hsign : sign (l u) = -1 := by simp [sign, hu]
    have heq : (∑ x : V, sign (l (u + x))) = ∑ x : V, sign (l x) :=
      Fintype.sum_equiv (Equiv.addLeft u) _ _ (fun _ => rfl)
    simp only [map_add, sign_add, hsign, ← Finset.mul_sum] at heq
    omega

private theorem quadratic_identity {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (q : QuadraticForm (ZMod 2) V) :
    quadraticSum q ^ 2 = (Nat.card V : ℤ) * radicalSum q := by
  classical
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  unfold quadraticSum radicalSum
  have hpolar (u x : V) : q (u + x) = q u + q x + q.polarBilin u x := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
    abel
  have hcancel (u x : V) : sign (q x) * sign (q (u + x)) =
      sign (q u) * sign (q.polarBilin u x) := by
    rw [hpolar, sign_add, sign_add]
    calc
      _ = (sign (q x) * sign (q x)) * (sign (q u) * sign (q.polarBilin u x)) := by ring
      _ = _ := by rw [sign_sq, one_mul]
  calc
    _ = ∑ x : V, ∑ y : V, sign (q x) * sign (q y) := by
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ x : V, ∑ u : V, sign (q x) * sign (q (u + x)) := by
      apply Finset.sum_congr rfl
      intro x _
      exact Fintype.sum_equiv (Equiv.addRight x).symm _ _ (fun y => by simp)
    _ = ∑ u : V, sign (q u) * (∑ x : V, sign (q.polarBilin u x)) := by
      simp only [hcancel, Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [linear_sum (q.polarBilin u)]
      split_ifs <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_478653.main := by
  intro n S q
  exact quadratic_identity (q.comp S.subtype)
