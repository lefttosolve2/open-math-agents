import OMAStatements.S_mo_298541
import Mathlib

namespace W253P

theorem tw_tw (n : ℕ) (r : Bool) (i : Fin n) :
    OMA.S_mo_298541.twist n r (OMA.S_mo_298541.twist n r i) = i := by
  cases r <;> simp [OMA.S_mo_298541.twist]

def graphOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ (σ i) = i) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ σ i = j
  symm := ⟨fun i j (h : i ≠ j ∧ σ i = j) => (⟨h.1.symm, by rw [← h.2, hσ]⟩ : j ≠ i ∧ σ j = i)⟩
  loopless := ⟨fun i (h : i ≠ i ∧ σ i = i) => h.1 rfl⟩

theorem graphOf_adj {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ (σ i) = i) (i j : Fin n) :
    (graphOf σ hσ).Adj i j ↔ i ≠ j ∧ σ i = j := Iff.rfl

open Classical in
noncomputable def sigmaOf {n : ℕ} (M : SimpleGraph (Fin n)) : Fin n → Fin n :=
  fun i => if h : ∃ j, M.Adj i j then h.choose else i

theorem sigmaOf_adj {n : ℕ} {M : SimpleGraph (Fin n)}
    (hM : ∀ ⦃i j k⦄, M.Adj i j → M.Adj i k → j = k) {i j : Fin n} (h : M.Adj i j) :
    sigmaOf M i = j := by
  have hex : ∃ j, M.Adj i j := ⟨j, h⟩
  unfold sigmaOf
  rw [dif_pos hex]
  exact hM hex.choose_spec h

theorem sigmaOf_not {n : ℕ} {M : SimpleGraph (Fin n)} {i : Fin n} (h : ¬ ∃ j, M.Adj i j) :
    sigmaOf M i = i := by
  unfold sigmaOf
  rw [dif_neg h]

theorem sigmaOf_invol {n : ℕ} {M : SimpleGraph (Fin n)}
    (hM : ∀ ⦃i j k⦄, M.Adj i j → M.Adj i k → j = k) : Function.Involutive (sigmaOf M) := by
  intro i
  by_cases h : ∃ j, M.Adj i j
  · obtain ⟨j, hj⟩ := h
    rw [sigmaOf_adj hM hj, sigmaOf_adj hM hj.symm]
  · rw [sigmaOf_not h, sigmaOf_not h]

theorem adj_iff {n : ℕ} {M : SimpleGraph (Fin n)}
    (hM : ∀ ⦃i j k⦄, M.Adj i j → M.Adj i k → j = k) (i j : Fin n) :
    M.Adj i j ↔ i ≠ j ∧ sigmaOf M i = j := by
  constructor
  · intro h
    exact ⟨M.ne_of_adj h, sigmaOf_adj hM h⟩
  · rintro ⟨hne, he⟩
    by_cases h : ∃ k, M.Adj i k
    · obtain ⟨k, hk⟩ := h
      rw [sigmaOf_adj hM hk] at he
      subst he
      exact hk
    · rw [sigmaOf_not h] at he
      exact absurd he.symm (Ne.symm hne)

theorem graphOf_matching {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ (σ i) = i) :
    ∀ ⦃i j k⦄, (graphOf σ hσ).Adj i j → (graphOf σ hσ).Adj i k → j = k :=
  fun _ _ _ hj hk => ((graphOf_adj σ hσ _ _).1 hj).2.symm.trans ((graphOf_adj σ hσ _ _).1 hk).2

theorem sigmaOf_graphOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ (σ i) = i) (j : Fin n) :
    sigmaOf (graphOf σ hσ) j = σ j := by
  by_cases hj : σ j = j
  · rw [hj]
    apply sigmaOf_not
    rintro ⟨k, hk⟩
    rw [graphOf_adj] at hk
    exact hk.1 (hk.2.symm.trans hj).symm
  · exact sigmaOf_adj (graphOf_matching σ hσ) ((graphOf_adj σ hσ _ _).2 ⟨fun h => hj (h ▸ rfl), rfl⟩)

theorem invol_of {n : ℕ} (r : Bool) (y : Equiv.Perm (Fin n))
    (hy : y⁻¹ = OMA.S_mo_298541.twist n r * y * OMA.S_mo_298541.twist n r) (i : Fin n) :
    (y * OMA.S_mo_298541.twist n r) ((y * OMA.S_mo_298541.twist n r) i) = i := by
  have h1 : y * OMA.S_mo_298541.twist n r * (y * OMA.S_mo_298541.twist n r) = 1 := by
    calc y * OMA.S_mo_298541.twist n r * (y * OMA.S_mo_298541.twist n r)
        = y * (OMA.S_mo_298541.twist n r * y * OMA.S_mo_298541.twist n r) := by group
      _ = 1 := by rw [← hy, mul_inv_cancel]
  have := congrArg (fun p : Equiv.Perm (Fin n) => p i) h1
  simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using this

end W253P

theorem OMA.solution : type_of% @OMA.S_mo_298541.main := by
  intro n r
  refine ⟨{ toFun := fun y => ⟨W253P.graphOf (y.val * OMA.S_mo_298541.twist n r)
                (W253P.invol_of r y.val y.2),
              W253P.graphOf_matching _ _⟩
            invFun := fun M => ⟨(Function.Involutive.toPerm _ (W253P.sigmaOf_invol M.2)) *
                OMA.S_mo_298541.twist n r, ?_⟩
            left_inv := ?_
            right_inv := ?_ }, fun y i j => W253P.graphOf_adj _ (W253P.invol_of r y.val y.2) i j⟩
  · apply inv_eq_of_mul_eq_one_right
    ext i
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Function.Involutive.coe_toPerm,
      W253P.tw_tw, W253P.sigmaOf_invol M.2 _]
  · intro y
    apply Subtype.ext
    ext i
    simp only [Equiv.Perm.mul_apply, Function.Involutive.coe_toPerm, W253P.sigmaOf_graphOf,
      W253P.tw_tw]
  · intro M
    apply Subtype.ext
    ext i j
    rw [W253P.graphOf_adj, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, W253P.tw_tw,
      Function.Involutive.coe_toPerm]
    exact (W253P.adj_iff M.2 i j).symm
