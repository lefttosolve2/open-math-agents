import OMAStatements.S_mo_478653

-- Credit: @Oceanswave

open OMA.S_mo_478653

private lemma zsign_zero : sign 0 = 1 := rfl

private lemma zsign_one : sign 1 = -1 := rfl

private lemma zsign_add (u v : ZMod 2) : sign (u + v) = sign u * sign v := by
  fin_cases u <;> fin_cases v <;> decide

private lemma zsign_self_mul (u : ZMod 2) : sign u * sign u = 1 := by
  fin_cases u <;> decide

private lemma quadraticSum_sq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (Q : QuadraticForm (ZMod 2) V) :
    quadraticSum Q ^ 2 = (Nat.card V : ℤ) * radicalSum Q := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hqdef : quadraticSum Q = ∑ x : V, sign (Q x) := rfl
  have hrdef :
      radicalSum Q = ∑ z : V, if ∀ y : V, Q.polarBilin z y = 0 then sign (Q z) else 0 := by
    unfold radicalSum
    congr 1
  rw [hqdef, hrdef]
  calc (∑ x : V, sign (Q x)) ^ 2
      = (∑ x : V, sign (Q x)) * (∑ y : V, sign (Q y)) := sq _
    _ = ∑ x : V, ∑ y : V, sign (Q y) * sign (Q x) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => mul_comm _ _
    _ = ∑ x : V, ∑ z : V, sign (Q (z + x)) * sign (Q x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact (Fintype.sum_equiv (Equiv.addRight x) _ _ fun _ => rfl).symm
    _ = ∑ x : V, ∑ z : V, sign (Q z) * sign (Q.polarBilin z x) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
        have hq : Q (z + x) = Q.polarBilin z x + Q z + Q x := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
          abel
        rw [hq, zsign_add, zsign_add, mul_assoc, zsign_self_mul, mul_one, mul_comm]
    _ = ∑ z : V, sign (Q z) * ∑ x : V, sign (Q.polarBilin z x) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ z : V, (Nat.card V : ℤ) *
          if ∀ y : V, Q.polarBilin z y = 0 then sign (Q z) else 0 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : ∀ y : V, Q.polarBilin z y = 0
        · rw [if_pos hz]
          have hsum : (∑ x : V, sign (Q.polarBilin z x)) = (Nat.card V : ℤ) := by
            simp only [hz, zsign_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              Nat.card_eq_fintype_card]
          rw [hsum, mul_comm]
        · rw [if_neg hz, mul_zero]
          push Not at hz
          obtain ⟨y₀, hy₀⟩ := hz
          have hy1 : Q.polarBilin z y₀ = 1 := by
            have h2 : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by
              intro u hu
              fin_cases u
              · exact absurd rfl hu
              · rfl
            exact h2 _ hy₀
          have hneg : (∑ x : V, sign (Q.polarBilin z x)) =
              -(∑ x : V, sign (Q.polarBilin z x)) := by
            calc (∑ x : V, sign (Q.polarBilin z x))
                = ∑ x : V, sign (Q.polarBilin z (x + y₀)) :=
                  (Fintype.sum_equiv (Equiv.addRight y₀) _ _ fun _ => rfl).symm
              _ = ∑ x : V, -sign (Q.polarBilin z x) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [map_add, zsign_add, hy1, zsign_one, mul_neg_one]
              _ = -(∑ x : V, sign (Q.polarBilin z x)) := by rw [Finset.sum_neg_distrib]
          have hzero : (∑ x : V, sign (Q.polarBilin z x)) = 0 := by omega
          rw [hzero, mul_zero]
    _ = (Nat.card V : ℤ) *
          ∑ z : V, if ∀ y : V, Q.polarBilin z y = 0 then sign (Q z) else 0 :=
        (Finset.mul_sum _ _ _).symm

theorem OMA.solution : type_of% @OMA.S_mo_478653.main :=
  fun _ S q => quadraticSum_sq (q.comp S.subtype)
