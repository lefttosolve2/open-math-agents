import OMAStatements.S_mo_300238
import Mathlib

open OMA.S_mo_300238

private lemma zmod6_pow_mem (a : ZMod 6) (k : ℕ) :
    a ^ k ∈ ({1, a, a * a} : Finset (ZMod 6)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hmul : ∀ b : ZMod 6, ∀ x ∈ ({1, b, b * b} : Finset (ZMod 6)),
        x * b ∈ ({1, b, b * b} : Finset (ZMod 6)) := by
      decide
    exact hmul a _ ih

private lemma zmod6_inv_eq_self (a b : ZMod 6) (h : a * b = 1) : b = a := by
  revert a b h
  decide

private lemma mat1_pow_entry (M : Matrix (Fin 1) (Fin 1) (ZMod 6)) (k : ℕ) :
    (M ^ k) 0 0 = (M 0 0) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]

private lemma mat1_isIntPow_mem (s v : Matrix (Fin 1) (Fin 1) (ZMod 6))
    (h : IsIntegerPower s v) :
    v 0 0 ∈ ({1, s 0 0, s 0 0 * s 0 0} : Finset (ZMod 6)) := by
  rcases h with ⟨k, rfl⟩ | ⟨b, hsb, _, k, rfl⟩
  · rw [mat1_pow_entry]
    exact zmod6_pow_mem (s 0 0) k
  · have hsb0 : s 0 0 * b 0 0 = 1 := by
      have := congrArg (fun M : Matrix (Fin 1) (Fin 1) (ZMod 6) => M 0 0) hsb
      simpa [Matrix.mul_apply] using this
    have hba : b 0 0 = s 0 0 := zmod6_inv_eq_self (s 0 0) (b 0 0) hsb0
    rw [mat1_pow_entry, hba]
    exact zmod6_pow_mem (s 0 0) k

private lemma zmod6_missing_prod :
    ∀ a b : ZMod 6, ∃ c : ZMod 6,
      ∀ s₁ ∈ ({1, a, a * a} : Finset (ZMod 6)),
      ∀ t₁ ∈ ({1, b, b * b} : Finset (ZMod 6)),
      ∀ s₂ ∈ ({1, a, a * a} : Finset (ZMod 6)),
      ∀ t₂ ∈ ({1, b, b * b} : Finset (ZMod 6)),
      ∀ s₃ ∈ ({1, a, a * a} : Finset (ZMod 6)),
        s₁ * t₁ * s₂ * t₂ * s₃ ≠ c := by
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300238.main) := by
  intro h
  obtain ⟨s, t, hrep⟩ := h 2 3 1 Nat.prime_two Nat.prime_three Nat.one_pos
  obtain ⟨c, hc⟩ := zmod6_missing_prod (s 0 0) (t 0 0)
  let x : Matrix (Fin 1) (Fin 1) (ZMod 6) := fun _ _ => c
  obtain ⟨s₁, t₁, s₂, t₂, s₃, hs₁, ht₁, hs₂, ht₂, hs₃, hx⟩ := hrep x
  have h00 : x 0 0 = s₁ 0 0 * t₁ 0 0 * s₂ 0 0 * t₂ 0 0 * s₃ 0 0 := by
    have := congrArg (fun M : Matrix (Fin 1) (Fin 1) (ZMod 6) => M 0 0) hx
    simpa [Matrix.mul_apply] using this
  exact hc (s₁ 0 0) (mat1_isIntPow_mem s s₁ hs₁)
    (t₁ 0 0) (mat1_isIntPow_mem t t₁ ht₁)
    (s₂ 0 0) (mat1_isIntPow_mem s s₂ hs₂)
    (t₂ 0 0) (mat1_isIntPow_mem t t₂ ht₂)
    (s₃ 0 0) (mat1_isIntPow_mem s s₃ hs₃) h00.symm
