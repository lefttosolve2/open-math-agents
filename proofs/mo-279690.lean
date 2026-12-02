import OMAStatements.S_mo_279690
import Mathlib.GroupTheory.Perm.Fin

-- Row 0 is full and row i ≥ 1 is joined to columns i and i - 1. A perfect matching σ with
-- σ 0 = j must be the inverse of the cycle (0 1 ... j), so σ ↦ σ 0 is a bijection onto Fin (m+1).

namespace OMA.P279690

/-- The biadjacency relation. -/
def R (m : ℕ) (i j : Fin (m + 1)) : Bool :=
  decide (i.val = 0 ∨ j.val = i.val ∨ j.val + 1 = i.val)

theorem step {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))} (hv : ∀ i, R m i (σ i) = true)
    (i : Fin (m + 1)) (hi : i.val ≠ 0) : (σ i).val = i.val ∨ (σ i).val + 1 = i.val := by
  have h := hv i
  simp only [R, decide_eq_true_eq] at h
  omega

theorem up {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))} (hv : ∀ i, R m i (σ i) = true) :
    ∀ d : ℕ, ∀ i : Fin (m + 1), 1 ≤ i.val → (σ i).val = i.val →
      ∀ i' : Fin (m + 1), i'.val = i.val + d → (σ i').val = i'.val := by
  intro d
  induction d with
  | zero =>
    intro i _ h i' hi'
    have : i' = i := Fin.ext (by omega)
    rw [this]; exact h
  | succ d ih =>
    intro i h1 h i' hi'
    have hlt : i.val + d < m + 1 := by omega
    have e := ih i h1 h ⟨i.val + d, hlt⟩ rfl
    rcases step hv i' (by omega) with h2 | h2
    · exact h2
    · exfalso
      have : σ i' = σ ⟨i.val + d, hlt⟩ := Fin.ext (by simp only at e; omega)
      have := congrArg Fin.val (σ.injective this)
      simp only at this
      omega

theorem down {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))} (hv : ∀ i, R m i (σ i) = true) :
    ∀ d : ℕ, ∀ i : Fin (m + 1), (σ i).val + 1 = i.val →
      ∀ i' : Fin (m + 1), 1 ≤ i'.val → i'.val + d = i.val → (σ i').val + 1 = i'.val := by
  intro d
  induction d with
  | zero =>
    intro i h i' _ hi'
    have : i' = i := Fin.ext (by omega)
    rw [this]; exact h
  | succ d ih =>
    intro i h i' h1 hi'
    have hlt : i'.val + 1 < m + 1 := by omega
    have e := ih i h ⟨i'.val + 1, hlt⟩ (by simp) (by simp only; omega)
    rcases step hv i' (by omega) with h2 | h2
    · exfalso
      have : σ i' = σ ⟨i'.val + 1, hlt⟩ := Fin.ext (by simp only at e; omega)
      have := congrArg Fin.val (σ.injective this)
      simp only at this
      omega
    · exact h2

theorem valid_cycle (m : ℕ) (j : Fin (m + 1)) :
    ∀ i, R m i ((Fin.cycleRange j).symm i) = true := by
  have key : ∀ y, R m (Fin.cycleRange j y) y = true := by
    intro y
    simp only [R, decide_eq_true_eq]
    rcases lt_trichotomy y j with h | h | h
    · right; right
      rw [Fin.coe_cycleRange_of_lt h]
    · left
      rw [h, Fin.cycleRange_self]
      rfl
    · right; left
      rw [Fin.cycleRange_of_gt h]
  intro i
  have := key ((Fin.cycleRange j).symm i)
  rwa [Equiv.apply_symm_apply] at this

theorem unique {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))} (hv : ∀ i, R m i (σ i) = true) :
    σ = (Fin.cycleRange (σ 0)).symm := by
  ext1 i
  rw [eq_comm, Equiv.symm_apply_eq, eq_comm]
  by_cases hi : i.val = 0
  · have : i = 0 := Fin.ext hi
    rw [this, Fin.cycleRange_self]
  · rcases step hv i hi with h | h
    · have hlt : σ 0 < σ i := by
        rw [Fin.lt_def]
        by_contra hc
        have hj : 1 ≤ (σ 0).val := by omega
        have e := up hv ((σ 0).val - i.val) i (by omega) h ⟨(σ 0).val, (σ 0).isLt⟩ (by simp only; omega)
        have : σ ⟨(σ 0).val, (σ 0).isLt⟩ = σ 0 := Fin.ext e
        have := congrArg Fin.val (σ.injective this)
        simp only [Fin.val_zero] at this
        omega
      rw [Fin.cycleRange_of_gt hlt]
      exact Fin.ext h
    · have hlt : σ i < σ 0 := by
        rw [Fin.lt_def]
        by_contra hc
        have hlt' : (σ 0).val + 1 < m + 1 := by omega
        have e := down hv (i.val - ((σ 0).val + 1)) i h ⟨(σ 0).val + 1, hlt'⟩ (by simp)
          (by simp only; omega)
        have : σ ⟨(σ 0).val + 1, hlt'⟩ = σ 0 := Fin.ext (by simp only at e; omega)
        have := congrArg Fin.val (σ.injective this)
        simp only [Fin.val_zero] at this
        omega
      exact Fin.ext (by rw [Fin.coe_cycleRange_of_lt hlt]; exact h)

/-- Perfect matchings of the graph `R m` correspond to `Fin (m + 1)`. -/
def matchingsEquiv (m : ℕ) :
    {σ : Equiv.Perm (Fin (m + 1)) // ∀ i, R m i (σ i) = true} ≃ Fin (m + 1) where
  toFun σ := σ.1 0
  invFun j := ⟨(Fin.cycleRange j).symm, valid_cycle m j⟩
  left_inv σ := Subtype.ext (unique σ.2).symm
  right_inv j := Fin.cycleRange_symm_zero j

end OMA.P279690

open OMA.P279690 in
theorem OMA.solution : type_of% @OMA.S_mo_279690.main := by
  intro k
  rcases k with _ | m
  · refine ⟨1, by omega, fun _ _ => false, ?_⟩
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun σ => by simpa using σ.2 0⟩
  · refine ⟨m + 1, le_refl _ |>.trans (by omega), R m, ?_⟩
    rw [Fintype.card_congr (matchingsEquiv m), Fintype.card_fin]
