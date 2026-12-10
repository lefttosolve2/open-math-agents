import OMAStatements.S_mo_209368
import Mathlib

namespace MO209368Aux

open Finset

abbrev Adj {n : ℕ} (c d : Fin n) : Prop := c.val + 1 = d.val ∨ d.val + 1 = c.val

def N {n : ℕ} (a b : Fin n) : ℕ :=
  (univ.filter (fun σ : Equiv.Perm (Fin n) => Adj (σ a) (σ b))).card

def E (n : ℕ) : Finset (Fin n × Fin n) := univ.filter (fun p => p.1.val + 1 = p.2.val)

def A (n : ℕ) : ℕ := (univ.filter (fun p : Fin n × Fin n => Adj p.1 p.2)).card

theorem total (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin n), OMA.S_mo_209368.preserved σ = ∑ p ∈ E n, N p.1 p.2 := by
  unfold OMA.S_mo_209368.preserved N E
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h
  · exact Finset.sum_congr rfl fun σ _ => by simp [h]
  · exact Finset.sum_eq_zero fun σ _ => by simp [h]

theorem exists_perm {n : ℕ} (a b a' b' : Fin n) (hab : a ≠ b) (hab' : a' ≠ b') :
    ∃ τ : Equiv.Perm (Fin n), τ a' = a ∧ τ b' = b := by
  let τ1 := Equiv.swap a' a
  have h1 : τ1 a' = a := Equiv.swap_apply_left _ _
  have h2 : τ1 b' ≠ a := by
    intro h
    exact hab' (τ1.injective (h1.trans h.symm))
  let τ2 := Equiv.swap (τ1 b') b
  refine ⟨τ2 * τ1, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, h1]
    exact Equiv.swap_apply_of_ne_of_ne h2.symm hab
  · simp only [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left _ _

theorem N_eq {n : ℕ} (a b a' b' : Fin n) (hab : a ≠ b) (hab' : a' ≠ b') :
    N a b = N a' b' := by
  obtain ⟨τ, h1, h2⟩ := exists_perm a b a' b' hab hab'
  unfold N
  refine Finset.card_bij' (fun σ _ => σ * τ) (fun σ _ => σ * τ⁻¹) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, h1, h2] at hσ ⊢
    exact hσ
  · intro σ hσ
    have k1 : τ⁻¹ a = a' := by rw [← h1]; simp
    have k2 : τ⁻¹ b = b' := by rw [← h2]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, k1, k2] at hσ ⊢
    exact hσ
  · intro σ _; simp
  · intro σ _; simp

theorem sum_offDiag (n : ℕ) :
    ∑ p ∈ (univ : Finset (Fin n)).offDiag, N p.1 p.2 = n.factorial * A n := by
  unfold N A
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ σ : Equiv.Perm (Fin n),
      ∑ p ∈ (univ : Finset (Fin n)).offDiag, (if Adj (σ p.1) (σ p.2) then 1 else 0) =
      ∑ p : Fin n × Fin n, (if Adj p.1 p.2 then 1 else 0) := by
    intro σ
    rw [← Finset.card_filter, ← Finset.card_filter]
    refine Finset.card_bij' (fun p _ => (σ p.1, σ p.2)) (fun p _ => (σ⁻¹ p.1, σ⁻¹ p.2))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
      exact hp.2
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨?_, by simpa using hp⟩
      intro h
      have h' : p.1 = p.2 := σ⁻¹.injective h
      rw [h'] at hp
      omega
    · intro p _; simp
    · intro p _; simp
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

theorem key (n : ℕ) (hn : 2 ≤ n) :
    (n * n - n) * N (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ = n.factorial * A n := by
  rw [← sum_offDiag]
  have hc : (univ : Finset (Fin n)).offDiag.card = n * n - n := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  rw [← hc, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [Finset.mem_offDiag] at hp
  exact (N_eq _ _ _ _ hp.2.2 (by simp [Fin.ext_iff])).symm

theorem total' (n : ℕ) (hn : 2 ≤ n) :
    ∑ σ : Equiv.Perm (Fin n), OMA.S_mo_209368.preserved σ =
      (E n).card * N (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ := by
  rw [total, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact N_eq _ _ _ _ (by intro h; rw [h] at hp; omega) (by simp [Fin.ext_iff])

theorem fin_case (n : ℕ) (hn : 2 ≤ n) (hE : (E n).card = n - 1) (hA : A n = 2 * (n - 1)) :
    ∑ σ : Equiv.Perm (Fin n), OMA.S_mo_209368.preserved σ =
      2 * (n - 1) * Nat.factorial (n - 1) := by
  rw [total' n hn, hE]
  have hk := key n hn
  rw [hA] at hk
  have hf : n.factorial = n * (n - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
  have hnn : n * n - n = n * (n - 1) := by rw [Nat.mul_sub, mul_one]
  have hpos : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have hN : N (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ = 2 * (n - 1).factorial := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [← hnn, hk, hf, hnn]
    ring
  rw [hN]
  ring

end MO209368Aux

open MO209368Aux in
theorem OMA.solution : type_of% @OMA.S_mo_209368.main := by
  intro n h1 h2
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn
  · decide +kernel
  · interval_cases n <;> exact fin_case _ hn (by decide +kernel) (by decide +kernel)
