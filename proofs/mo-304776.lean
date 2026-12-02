import OMAStatements.S_mo_304776
import Mathlib

namespace OMA.Aux304776

open OMA.S_mo_304776

lemma ite_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℕ) else 0) = if Q then 1 else 0 := by
  by_cases hp : P
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun q => hp (h.mpr q))]

lemma ite_mul_ite (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∧ Q)] :
    (if P then (1 : ℕ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

variable {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]

def phi (n : ℕ) (i j : V) : ℕ :=
  ∑ w : Fin (n + 1) → V,
    if (w 0 = i ∧ w (Fin.last n) = j ∧ ∀ t : Fin n, adj (w t.castSucc) (w t.succ)) then 1 else 0

lemma phi_zero (i j : V) : phi adj 0 i j = if i = j then 1 else 0 := by
  unfold phi
  rw [← (Equiv.funUnique (Fin 1) V).symm.sum_comp]
  rw [Finset.sum_eq_single i]
  · apply ite_iff
    constructor
    · rintro ⟨-, h, -⟩
      exact h
    · intro h
      exact ⟨rfl, h, fun t => Fin.elim0 t⟩
  · intro x _ hx
    rw [if_neg]
    rintro ⟨h, -⟩
    exact hx h
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma phi_succ (n : ℕ) (i j : V) :
    phi adj (n + 1) i j = ∑ k, (if adj i k then 1 else 0) * phi adj n k j := by
  have hM1 : phi adj (n + 1) i j = ∑ w' : Fin (n + 1) → V,
      if (adj i (w' 0) ∧ w' (Fin.last n) = j ∧ ∀ t : Fin n, adj (w' t.castSucc) (w' t.succ))
        then 1 else 0 := by
    unfold phi
    rw [← (Fin.consEquiv (fun _ : Fin (n + 2) => V)).sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · apply Finset.sum_congr rfl
      intro w' _
      apply ite_iff
      show ((Fin.cons i w' : Fin (n + 2) → V) 0 = i
        ∧ (Fin.cons i w' : Fin (n + 2) → V) (Fin.last (n + 1)) = j
        ∧ ∀ t : Fin (n + 1), adj ((Fin.cons i w' : Fin (n + 2) → V) t.castSucc)
            ((Fin.cons i w' : Fin (n + 2) → V) t.succ)) ↔ _
      rw [Fin.forall_fin_succ]
      have eL : (Fin.cons i w' : Fin (n + 2) → V) (Fin.last (n + 1)) = w' (Fin.last n) := by
        rw [← Fin.succ_last, Fin.cons_succ]
      have ets : ∀ t : Fin n,
          (Fin.cons i w' : Fin (n + 2) → V) t.succ.castSucc = w' t.castSucc := by
        intro t
        rw [← Fin.succ_castSucc, Fin.cons_succ]
      rw [eL]
      simp only [ets, Fin.cons_succ, Fin.cons_zero, Fin.castSucc_zero]
      tauto
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro w' _
      rw [if_neg]
      rintro ⟨h, -⟩
      exact hx h
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hM1]
  symm
  calc ∑ k, (if adj i k then 1 else 0) * phi adj n k j
      = ∑ k, ∑ w' : Fin (n + 1) → V, (if adj i k then 1 else 0)
          * (if (w' 0 = k ∧ w' (Fin.last n) = j
              ∧ ∀ t : Fin n, adj (w' t.castSucc) (w' t.succ)) then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        unfold phi
        rw [Finset.mul_sum]
    _ = ∑ w' : Fin (n + 1) → V, ∑ k, (if adj i k then 1 else 0)
          * (if (w' 0 = k ∧ w' (Fin.last n) = j
              ∧ ∀ t : Fin n, adj (w' t.castSucc) (w' t.succ)) then 1 else 0) := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl
        intro w' _
        rw [Finset.sum_eq_single (w' 0)]
        · rw [ite_mul_ite]
          apply ite_iff
          constructor
          · rintro ⟨h1, -, h2⟩
            exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1, rfl, h2⟩
        · intro k _ hk
          rw [ite_mul_ite]
          exact if_neg (fun h => hk h.2.1.symm)
        · intro h
          exact absurd (Finset.mem_univ _) h

lemma pow_apply (n : ℕ) : ∀ i j : V, (adjMat adj ^ n) i j = phi adj n i j := by
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply, phi_zero]
  | succ n ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply, phi_succ]
    apply Finset.sum_congr rfl
    intro k _
    rw [ih]
    rfl

end OMA.Aux304776

open OMA.S_mo_304776 OMA.Aux304776 in
theorem OMA.solution : type_of% @OMA.S_mo_304776.main := by
  intro V _ _ adj _ n
  have h1 : Matrix.trace (adjMat adj ^ n) = ∑ i, phi adj n i i := by
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro i _
    exact pow_apply adj n i i
  rw [h1]
  unfold closedWalks phi
  rw [Finset.card_filter, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_eq_single (w 0)]
  · apply ite_iff
    constructor
    · rintro ⟨-, h, c⟩
      exact ⟨h.symm, c⟩
    · rintro ⟨h, c⟩
      exact ⟨rfl, h.symm, c⟩
  · intro i _ hi
    rw [if_neg]
    rintro ⟨h, -⟩
    exact hi h.symm
  · intro h
    exact absurd (Finset.mem_univ _) h
