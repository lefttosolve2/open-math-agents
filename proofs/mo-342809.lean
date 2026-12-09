import OMAStatements.S_mo_342809
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Abel

namespace OMA.P_mo_342809

private lemma card_perm_fin3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
  simp [Fintype.card_perm]
  rfl

private lemma sum_sign_perm_fin3 {k : Type} [Field k] (h2 : (2 : k) ≠ 0) :
    (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : k)) = 0 := by
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hs : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)
  have h1 : (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : k)) =
      ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign (s * σ) : ℤ) : k) :=
    (Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun _ => rfl).symm
  have h2' : (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign (s * σ) : ℤ) : k)) =
      -(∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : k)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, hs]
    simp
  have h3 : (2 : k) * (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : k)) = 0 := by
    have heq := h1.trans h2'
    calc (2 : k) * (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : k))
        = (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : k)) +
          (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : k)) := by ring
      _ = (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : k)) +
          -(∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : k)) := by rw [← heq]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h3).resolve_left h2

private lemma sign_sq_cast {k : Type} [Field k] (σ : Equiv.Perm (Fin 3)) :
    ((Equiv.Perm.sign σ : ℤ) : k) * ((Equiv.Perm.sign σ : ℤ) : k) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end OMA.P_mo_342809

theorem OMA.solution : type_of% @OMA.S_mo_342809.main := by
  intro k W _ _ _ h6 ρ
  dsimp only
  have h2 : (2 : k) ≠ 0 := by
    intro h20
    apply h6
    have : (6 : k) = (2 : k) * (3 : k) := by norm_num
    rw [this, h20, zero_mul]
  let S : Module.End k W := ∑ σ : Equiv.Perm (Fin 3), ρ σ
  let A : Module.End k W := ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : k) • ρ σ
  let P_sym : Module.End k W := (6 : k)⁻¹ • S
  let P_alt : Module.End k W := (6 : k)⁻¹ • A
  let P_mix : Module.End k W := 1 - P_sym - P_alt
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let P₁ : Module.End k W := (2 : k)⁻¹ • ((1 + ρ s) * P_mix)
  let P₂ : Module.End k W := (2 : k)⁻¹ • ((1 - ρ s) * P_mix)
  have hS_mul : ∀ τ : Equiv.Perm (Fin 3), S * ρ τ = S := fun τ => by
    dsimp [S]
    rw [Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => (map_mul ρ σ τ).symm
  have hmul_S : ∀ τ : Equiv.Perm (Fin 3), ρ τ * S = S := fun τ => by
    dsimp [S]
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => (map_mul ρ τ σ).symm
  have hA_mul : ∀ τ : Equiv.Perm (Fin 3), A * ρ τ = ((Equiv.Perm.sign τ : ℤ) : k) • A := fun τ => by
    dsimp [A]
    rw [Finset.sum_mul, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
    change ((Equiv.Perm.sign σ : ℤ) : k) • ρ σ * ρ τ =
      ((Equiv.Perm.sign τ : ℤ) : k) • ((Equiv.Perm.sign (σ * τ) : ℤ) : k) • ρ (σ * τ)
    rw [smul_mul_assoc, ← map_mul, smul_smul]
    congr 1
    rw [map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc,
      mul_comm ((Equiv.Perm.sign τ : ℤ) : k), mul_assoc,
      OMA.P_mo_342809.sign_sq_cast τ, mul_one]
  have hmul_A : ∀ τ : Equiv.Perm (Fin 3), ρ τ * A = ((Equiv.Perm.sign τ : ℤ) : k) • A := fun τ => by
    dsimp [A]
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
    change ρ τ * ((Equiv.Perm.sign σ : ℤ) : k) • ρ σ =
      ((Equiv.Perm.sign τ : ℤ) : k) • ((Equiv.Perm.sign (τ * σ) : ℤ) : k) • ρ (τ * σ)
    rw [mul_smul_comm, ← map_mul, smul_smul]
    congr 1
    rw [map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc,
      OMA.P_mo_342809.sign_sq_cast τ, one_mul]
  have hSS : S * S = (6 : k) • S := by
    calc S * S = ∑ τ : Equiv.Perm (Fin 3), S * ρ τ := Finset.mul_sum _ _ _
      _ = ∑ _τ : Equiv.Perm (Fin 3), S := Finset.sum_congr rfl fun τ _ => hS_mul τ
      _ = (6 : k) • S := by
        rw [Finset.sum_const, Finset.card_univ, OMA.P_mo_342809.card_perm_fin3,
          ← Nat.cast_smul_eq_nsmul k]
        norm_num
  have hAA : A * A = (6 : k) • A := by
    calc A * A = ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : k) • (A * ρ τ) := by
          dsimp [A]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun τ _ => mul_smul_comm _ _ _
      _ = ∑ _τ : Equiv.Perm (Fin 3), A := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [hA_mul τ, smul_smul, OMA.P_mo_342809.sign_sq_cast τ, one_smul]
      _ = (6 : k) • A := by
          rw [Finset.sum_const, Finset.card_univ, OMA.P_mo_342809.card_perm_fin3,
            ← Nat.cast_smul_eq_nsmul k]
          norm_num
  have hSA : S * A = 0 := by
    calc S * A = ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : k) • (S * ρ τ) := by
          dsimp [A]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun τ _ => mul_smul_comm _ _ _
      _ = ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : k) • S :=
          Finset.sum_congr rfl fun τ _ => by rw [hS_mul τ]
      _ = (∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : k)) • S :=
          Finset.sum_smul.symm
      _ = 0 := by rw [OMA.P_mo_342809.sum_sign_perm_fin3 h2, zero_smul]
  have hAS : A * S = 0 := by
    calc A * S = ∑ τ : Equiv.Perm (Fin 3), A * ρ τ := Finset.mul_sum _ _ _
      _ = ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : k) • A :=
          Finset.sum_congr rfl fun τ _ => hA_mul τ
      _ = (∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : k)) • A :=
          Finset.sum_smul.symm
      _ = 0 := by rw [OMA.P_mo_342809.sum_sign_perm_fin3 h2, zero_smul]
  have hPsym_sq : P_sym * P_sym = P_sym := by
    dsimp [P_sym]
    rw [smul_mul_assoc, mul_smul_comm, hSS, smul_smul, smul_smul,
      inv_mul_cancel_right₀ h6]
  have hPalt_sq : P_alt * P_alt = P_alt := by
    dsimp [P_alt]
    rw [smul_mul_assoc, mul_smul_comm, hAA, smul_smul, smul_smul,
      inv_mul_cancel_right₀ h6]
  have hPsym_Palt : P_sym * P_alt = 0 := by
    dsimp [P_sym, P_alt]
    rw [smul_mul_assoc, mul_smul_comm, hSA, smul_zero, smul_zero]
  have hPalt_Psym : P_alt * P_sym = 0 := by
    dsimp [P_sym, P_alt]
    rw [smul_mul_assoc, mul_smul_comm, hAS, smul_zero, smul_zero]
  have hPsym_Pmix : P_sym * P_mix = 0 := by
    dsimp [P_mix]
    rw [mul_sub, mul_sub, mul_one, hPsym_sq, hPsym_Palt, sub_self, sub_zero]
  have hPmix_Psym : P_mix * P_sym = 0 := by
    dsimp [P_mix]
    rw [sub_mul, sub_mul, one_mul, hPsym_sq, hPalt_Psym, sub_self, sub_zero]
  have hPalt_Pmix : P_alt * P_mix = 0 := by
    dsimp [P_mix]
    rw [mul_sub, mul_sub, mul_one, hPalt_Psym, sub_zero, hPalt_sq, sub_self]
  have hPmix_Palt : P_mix * P_alt = 0 := by
    dsimp [P_mix]
    rw [sub_mul, sub_mul, one_mul, hPsym_Palt, sub_zero, hPalt_sq, sub_self]
  have hPmix_sq : P_mix * P_mix = P_mix := by
    calc P_mix * P_mix = (1 - P_sym - P_alt) * P_mix := rfl
      _ = P_mix - P_sym * P_mix - P_alt * P_mix := by rw [sub_mul, sub_mul, one_mul]
      _ = P_mix := by rw [hPsym_Pmix, hPalt_Pmix, sub_zero, sub_zero]
  have hsum : P_sym + P_alt + P_mix = 1 := by
    dsimp [P_mix]; abel
  have hcomm : ∀ σ : Equiv.Perm (Fin 3), P_mix * ρ σ = ρ σ * P_mix := fun σ => by
    have h1 : P_sym * ρ σ = ρ σ * P_sym := by
      dsimp [P_sym]
      rw [smul_mul_assoc, mul_smul_comm, hS_mul σ, hmul_S σ]
    have h2' : P_alt * ρ σ = ρ σ * P_alt := by
      dsimp [P_alt]
      rw [smul_mul_assoc, mul_smul_comm, hA_mul σ, hmul_A σ]
    dsimp [P_mix]
    rw [sub_mul, sub_mul, one_mul, mul_sub, mul_sub, mul_one, h1, h2']
  have hs_sq : ρ s * ρ s = 1 := by
    rw [← map_mul]
    have hss : s * s = 1 := Equiv.swap_mul_self 0 1
    rw [hss, map_one]
  have hP12_sum : P₁ + P₂ = P_mix := by
    dsimp [P₁, P₂]
    rw [← smul_add, ← add_mul]
    have hadd : (1 + ρ s) + (1 - ρ s) = (2 : k) • (1 : Module.End k W) := by
      rw [show (2 : k) = 1 + 1 by norm_num, add_smul, one_smul]
      abel
    rw [hadd, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ h2, one_smul]
  have hP1_sq : P₁ * P₁ = P₁ := by
    dsimp [P₁]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmid : (1 + ρ s) * P_mix * ((1 + ρ s) * P_mix) = (2 : k) • ((1 + ρ s) * P_mix) := by
      have hc : P_mix * (1 + ρ s) = (1 + ρ s) * P_mix := by
        rw [mul_add, mul_one, add_mul, one_mul, hcomm s]
      calc (1 + ρ s) * P_mix * ((1 + ρ s) * P_mix)
          = (1 + ρ s) * (P_mix * (1 + ρ s)) * P_mix := by simp only [mul_assoc]
        _ = (1 + ρ s) * ((1 + ρ s) * P_mix) * P_mix := by rw [hc]
        _ = ((1 + ρ s) * (1 + ρ s)) * (P_mix * P_mix) := by simp only [mul_assoc]
        _ = ((1 + ρ s) * (1 + ρ s)) * P_mix := by rw [hPmix_sq]
        _ = (2 : k) • ((1 + ρ s) * P_mix) := by
            have hsq : (1 + ρ s) * (1 + ρ s) = (2 : k) • (1 + ρ s) := by
              rw [add_mul, mul_add, mul_add, show (2 : k) = 1 + 1 by norm_num, add_smul, one_smul]
              simp only [one_mul, mul_one, hs_sq]
              abel
            rw [hsq, smul_mul_assoc]
    rw [hmid, smul_smul, mul_assoc, inv_mul_cancel₀ h2, mul_one]
  have hP2_sq : P₂ * P₂ = P₂ := by
    dsimp [P₂]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmid : (1 - ρ s) * P_mix * ((1 - ρ s) * P_mix) = (2 : k) • ((1 - ρ s) * P_mix) := by
      have hc : P_mix * (1 - ρ s) = (1 - ρ s) * P_mix := by
        calc P_mix * (1 - ρ s) = P_mix - P_mix * ρ s := by rw [mul_sub, mul_one]
          _ = P_mix - ρ s * P_mix := by rw [hcomm s]
          _ = (1 - ρ s) * P_mix := by rw [sub_mul, one_mul]
      calc (1 - ρ s) * P_mix * ((1 - ρ s) * P_mix)
          = (1 - ρ s) * (P_mix * (1 - ρ s)) * P_mix := by simp only [mul_assoc]
        _ = (1 - ρ s) * ((1 - ρ s) * P_mix) * P_mix := by rw [hc]
        _ = ((1 - ρ s) * (1 - ρ s)) * (P_mix * P_mix) := by simp only [mul_assoc]
        _ = ((1 - ρ s) * (1 - ρ s)) * P_mix := by rw [hPmix_sq]
        _ = (2 : k) • ((1 - ρ s) * P_mix) := by
            have hsq : (1 - ρ s) * (1 - ρ s) = (2 : k) • (1 - ρ s) := by
              rw [sub_mul, mul_sub, mul_sub, show (2 : k) = 1 + 1 by norm_num, add_smul, one_smul]
              simp only [one_mul, mul_one, hs_sq]
              abel
            rw [hsq, smul_mul_assoc]
    rw [hmid, smul_smul, mul_assoc, inv_mul_cancel₀ h2, mul_one]
  have hP12 : P₁ * P₂ = 0 := by
    dsimp [P₁, P₂]
    rw [smul_mul_assoc, mul_smul_comm]
    have hc : P_mix * (1 - ρ s) = (1 - ρ s) * P_mix := by
      calc P_mix * (1 - ρ s) = P_mix - P_mix * ρ s := by rw [mul_sub, mul_one]
        _ = P_mix - ρ s * P_mix := by rw [hcomm s]
        _ = (1 - ρ s) * P_mix := by rw [sub_mul, one_mul]
    have h0 : (1 + ρ s) * (1 - ρ s) = 0 := by
      rw [add_mul, mul_sub, mul_sub]
      simp only [one_mul, mul_one, hs_sq]
      abel
    have hmid : (1 + ρ s) * P_mix * ((1 - ρ s) * P_mix) = 0 := by
      calc (1 + ρ s) * P_mix * ((1 - ρ s) * P_mix)
          = (1 + ρ s) * (P_mix * (1 - ρ s)) * P_mix := by simp only [mul_assoc]
        _ = (1 + ρ s) * ((1 - ρ s) * P_mix) * P_mix := by rw [hc]
        _ = ((1 + ρ s) * (1 - ρ s)) * (P_mix * P_mix) := by simp only [mul_assoc]
        _ = 0 := by rw [h0, zero_mul]
    rw [hmid, smul_zero, smul_zero]
  have hP21 : P₂ * P₁ = 0 := by
    dsimp [P₁, P₂]
    rw [smul_mul_assoc, mul_smul_comm]
    have hc : P_mix * (1 + ρ s) = (1 + ρ s) * P_mix := by
      rw [mul_add, mul_one, add_mul, one_mul, hcomm s]
    have h0 : (1 - ρ s) * (1 + ρ s) = 0 := by
      rw [sub_mul, mul_add, mul_add]
      simp only [one_mul, mul_one, hs_sq]
      abel
    have hmid : (1 - ρ s) * P_mix * ((1 + ρ s) * P_mix) = 0 := by
      calc (1 - ρ s) * P_mix * ((1 + ρ s) * P_mix)
          = (1 - ρ s) * (P_mix * (1 + ρ s)) * P_mix := by simp only [mul_assoc]
        _ = (1 - ρ s) * ((1 + ρ s) * P_mix) * P_mix := by rw [hc]
        _ = ((1 - ρ s) * (1 + ρ s)) * (P_mix * P_mix) := by simp only [mul_assoc]
        _ = 0 := by rw [h0, zero_mul]
    rw [hmid, smul_zero, smul_zero]
  exact ⟨hPsym_sq, hPalt_sq, hPmix_sq, hPsym_Palt, hPalt_Psym, hPsym_Pmix, hPmix_Psym,
    hPalt_Pmix, hPmix_Palt, hsum, hcomm, hP12_sum, hP1_sq, hP2_sq, hP12, hP21⟩
