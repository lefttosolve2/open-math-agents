import OMAStatements.S_mo_478653

namespace OMA_mo_478653

open OMA.S_mo_478653

private lemma sign_add (u v : ZMod 2) : sign (u + v) = sign u * sign v := by
  fin_cases u <;> fin_cases v <;> decide

private lemma sign_mul_self (u : ZMod 2) : sign u * sign u = 1 := by
  fin_cases u <;> decide

private lemma sign_ne_zero (u : ZMod 2) (hu : u ≠ 0) : sign u = -1 := by
  fin_cases u
  · exact absurd rfl hu
  · decide

private lemma sum_sign_polar {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (Q : QuadraticForm (ZMod 2) V) (x : V) :
    (∑ y : V, sign (Q.polarBilin x y)) =
      if ∀ y : V, Q.polarBilin x y = 0 then (Fintype.card V : ℤ) else 0 := by
  split_ifs with hrad
  · simp [hrad, sign]
  · push_neg at hrad
    obtain ⟨y₀, hy₀⟩ := hrad
    have hneg : (∑ y : V, sign (Q.polarBilin x y)) = -(∑ y : V, sign (Q.polarBilin x y)) := by
      have hshift : (∑ y : V, sign (Q.polarBilin x y)) =
          ∑ y : V, sign (Q.polarBilin x (y + y₀)) :=
        (Fintype.sum_equiv (Equiv.addRight y₀) _ _ fun _ => rfl).symm
      conv_lhs => rw [hshift]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hadd : Q.polarBilin x (y + y₀) = Q.polarBilin x y + Q.polarBilin x y₀ :=
        map_add (Q.polarBilin x) y y₀
      rw [hadd, sign_add, sign_ne_zero _ hy₀]
      ring
    linarith

end OMA_mo_478653

theorem OMA.solution : type_of% @OMA.S_mo_478653.main := by
  classical
  intro n S q
  let Q : QuadraticForm (ZMod 2) S := q.comp S.subtype
  let : Fintype S := Fintype.ofFinite S
  have hqsum : OMA.S_mo_478653.quadraticSum Q = ∑ x : S, OMA.S_mo_478653.sign (Q x) := by
    unfold OMA.S_mo_478653.quadraticSum
    exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl
  have hrsum : OMA.S_mo_478653.radicalSum Q =
      ∑ x : S, if ∀ y : S, Q.polarBilin x y = 0 then OMA.S_mo_478653.sign (Q x) else 0 := by
    unfold OMA.S_mo_478653.radicalSum
    exact Finset.sum_congr (by ext x; simp) fun _ _ => by split_ifs <;> rfl
  rw [hqsum, hrsum, Nat.card_eq_fintype_card, sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  -- Reindex each inner sum by y ↦ y + x? Better: swap sums and reindex x ↦ x + y
  calc ∑ x : S, ∑ y : S, OMA.S_mo_478653.sign (Q x) * OMA.S_mo_478653.sign (Q y)
      = ∑ y : S, ∑ x : S, OMA.S_mo_478653.sign (Q x) * OMA.S_mo_478653.sign (Q y) := Finset.sum_comm
    _ = ∑ y : S, ∑ x : S, OMA.S_mo_478653.sign (Q (x + y)) * OMA.S_mo_478653.sign (Q y) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        exact (Fintype.sum_equiv (Equiv.addRight y) _ _ fun _ => rfl).symm
    _ = ∑ x : S, ∑ y : S, OMA.S_mo_478653.sign (Q (x + y)) * OMA.S_mo_478653.sign (Q y) := Finset.sum_comm
    _ = ∑ x : S, OMA.S_mo_478653.sign (Q x) * ∑ y : S, OMA.S_mo_478653.sign (Q.polarBilin x y) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hpol : Q (x + y) = Q x + Q y + Q.polarBilin x y := by
          have h : Q.polarBilin x y = Q (x + y) - Q x - Q y := rfl
          linear_combination -h
        rw [hpol, OMA_mo_478653.sign_add, OMA_mo_478653.sign_add]
        have hsq := OMA_mo_478653.sign_mul_self (Q y)
        calc OMA.S_mo_478653.sign (Q x) * OMA.S_mo_478653.sign (Q y) *
              OMA.S_mo_478653.sign (Q.polarBilin x y) * OMA.S_mo_478653.sign (Q y)
            = OMA.S_mo_478653.sign (Q x) * (OMA.S_mo_478653.sign (Q y) * OMA.S_mo_478653.sign (Q y)) *
              OMA.S_mo_478653.sign (Q.polarBilin x y) := by ring
          _ = OMA.S_mo_478653.sign (Q x) * OMA.S_mo_478653.sign (Q.polarBilin x y) := by rw [hsq, mul_one]
    _ = ∑ x : S, OMA.S_mo_478653.sign (Q x) *
          (if ∀ y : S, Q.polarBilin x y = 0 then (Fintype.card S : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [OMA_mo_478653.sum_sign_polar Q x]
    _ = (Fintype.card S : ℤ) *
          ∑ x : S, if ∀ y : S, Q.polarBilin x y = 0 then OMA.S_mo_478653.sign (Q x) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
  rw [← Finset.mul_sum]
