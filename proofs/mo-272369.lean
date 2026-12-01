import OMAStatements.S_mo_272369
import Mathlib

open OMA.S_mo_272369

theorem OMA.solution : type_of% @OMA.S_mo_272369.main := by
  intro n k
  set e : Fin (n + k) ≃ Fin (k + n) := finCongr (Nat.add_comm n k) with he
  have hval : ∀ x : Fin (n + k), ((e x : Fin (k + n)) : ℕ) = (x : ℕ) := fun x => rfl
  have hvals : ∀ x : Fin (k + n), ((e.symm x : Fin (n + k)) : ℕ) = (x : ℕ) := fun x => rfl
  apply Finset.card_bij' (fun π _ => e.permCongr π⁻¹) (fun σ _ => (e.symm.permCongr σ)⁻¹)
  · intro π hπ
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    intro j
    rw [Equiv.permCongr_apply, hval]
    have h := hπ (π⁻¹ (e.symm j))
    have h3 : π (π⁻¹ (e.symm j)) = e.symm j := by simp
    rw [h3, hvals] at h
    constructor <;> omega
  · intro σ hσ
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro j
    set i := (e.symm.permCongr σ)⁻¹ j with hi
    have h3 : (e.symm.permCongr σ) i = j := by simp [hi]
    rw [Equiv.permCongr_apply] at h3
    have h := hσ (e.symm.symm i)
    have h4 : ((σ (e.symm.symm i) : Fin (k + n)) : ℕ) = (j : ℕ) := by
      rw [← h3]; rfl
    rw [h4] at h
    have h5 : ((e.symm.symm i : Fin (k + n)) : ℕ) = (i : ℕ) := rfl
    rw [h5] at h
    constructor <;> omega
  · intro π _
    ext x
    simp [Equiv.permCongr_def, Equiv.Perm.inv_def]
  · intro σ _
    ext x
    simp [Equiv.permCongr_def, Equiv.Perm.inv_def]
