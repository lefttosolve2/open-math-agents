import OMAStatements.S_arxiv_2407_10190
import Mathlib

-- Lemma 3.3 and Corollary 3.4 of arXiv:2407.10190. Everything rests on the absorption law
-- r + ω^β = ω^β for r < ω^β, together with division with remainder by ω^β. The existence of a
-- last Cantor normal form exponent is proved by well-founded induction using the base-ω logarithm.

namespace OMA.Proof_arxiv_2407_10190

open Ordinal

universe u

theorem last_exp : ∀ γ : Ordinal.{u}, γ ≠ 0 → ∃ γ' e : Ordinal.{u}, γ = γ' + ω ^ e := by
  intro γ
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro h0
    by_cases hr : γ % ω ^ log ω γ = 0
    · have hq : γ / ω ^ log ω γ < ω := div_opow_log_lt γ one_lt_omega0
      obtain ⟨n, hn⟩ := lt_omega0.1 hq
      have hd := div_add_mod γ (ω ^ log ω γ)
      rw [hr, add_zero, hn] at hd
      cases n with
      | zero =>
        rw [Nat.cast_zero, mul_zero] at hd
        exact absurd hd.symm h0
      | succ n =>
        refine ⟨ω ^ log ω γ * n, log ω γ, ?_⟩
        rw [Nat.cast_succ, mul_add, mul_one] at hd
        exact hd.symm
    · obtain ⟨γ', e', h⟩ := ih _ (mod_opow_log_lt_self ω h0) hr
      refine ⟨ω ^ log ω γ * (γ / ω ^ log ω γ) + γ', e', ?_⟩
      rw [add_assoc, ← h, div_add_mod]

theorem absorb {r β γ : Ordinal.{u}} (h : r < ω ^ β) (hγ : 0 < γ) :
    r + ω ^ β * γ = ω ^ β * γ := by
  rw [← Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.2 hγ.ne'), mul_add, mul_one,
    ← add_assoc, add_omega0_opow h]

theorem main_proof :
    (∀ α β : Ordinal.{u},
      OMA.S_arxiv_2407_10190.IsMultiple α (ω ^ β) ↔
        ∃ γ δ : Ordinal.{u}, α = γ + ω ^ δ ∧ β ≤ δ) ∧
    (∀ α₁ α₂ β : Ordinal.{u}, 0 < α₂ →
      (OMA.S_arxiv_2407_10190.IsMultiple (α₁ + α₂) (ω ^ β) ↔
        OMA.S_arxiv_2407_10190.IsMultiple α₂ (ω ^ β))) := by
  refine ⟨?_, ?_⟩
  · intro α β
    have hp : (ω : Ordinal.{u}) ^ β ≠ 0 := (opow_pos β omega0_pos).ne'
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      obtain ⟨γ', e, h⟩ := last_exp γ hγ.ne'
      refine ⟨ω ^ β * γ', β + e, ?_, le_self_add⟩
      rw [opow_add, ← mul_add, ← h]
    · rintro ⟨γ, δ, rfl, hle⟩
      have hδ : (ω : Ordinal.{u}) ^ δ = ω ^ β * ω ^ (δ - β) := by
        rw [← opow_add, Ordinal.add_sub_cancel_of_le hle]
      have hr : γ % ω ^ β + ω ^ δ = ω ^ δ :=
        add_omega0_opow ((mod_lt γ hp).trans_le (opow_le_opow_right omega0_pos hle))
      refine ⟨γ / ω ^ β + ω ^ (δ - β),
        lt_of_lt_of_le (opow_pos _ omega0_pos) (le_add_self), ?_⟩
      rw [mul_add, ← hδ]
      conv_lhs => rw [← div_add_mod γ (ω ^ β), add_assoc, hr]
  · intro α₁ α₂ β hpos
    have hp : (ω : Ordinal.{u}) ^ β ≠ 0 := (opow_pos β omega0_pos).ne'
    constructor
    · rintro ⟨γ, hγ, h⟩
      have hm : (α₁ + α₂) % ω ^ β = 0 := by rw [h, mul_mod]
      by_cases hlt : α₂ < ω ^ β
      · exfalso
        have h1 : α₁ % ω ^ β + α₂ < ω ^ β :=
          isPrincipal_add_omega0_opow β (mod_lt _ hp) hlt
        have h2 : (α₁ + α₂) % ω ^ β = α₁ % ω ^ β + α₂ := by
          conv_lhs => rw [← div_add_mod α₁ (ω ^ β), add_assoc, mul_add_mod_self, mod_eq_of_lt h1]
        rw [hm] at h2
        have h3 : α₂ ≤ 0 := (le_add_self : α₂ ≤ α₁ % ω ^ β + α₂).trans_eq h2.symm
        exact absurd h3 (not_le.2 hpos)
      · have hq : 0 < α₂ / ω ^ β := (div_pos hp).2 (not_lt.1 hlt)
        have h3 : α₁ + α₂ = ω ^ β * (α₁ / ω ^ β + α₂ / ω ^ β) + α₂ % ω ^ β := by
          rw [mul_add, add_assoc]
          conv_lhs => rw [← div_add_mod α₁ (ω ^ β), ← div_add_mod α₂ (ω ^ β), add_assoc,
            ← add_assoc (α₁ % ω ^ β), absorb (mod_lt _ hp) hq]
        rw [h3, mul_add_mod_self, mod_eq_of_lt (mod_lt _ hp)] at hm
        refine ⟨α₂ / ω ^ β, hq, ?_⟩
        conv_lhs => rw [← div_add_mod α₂ (ω ^ β), hm, add_zero]
    · rintro ⟨γ, hγ, rfl⟩
      refine ⟨α₁ / ω ^ β + γ, lt_of_lt_of_le hγ (le_add_self), ?_⟩
      rw [mul_add]
      conv_lhs => rw [← div_add_mod α₁ (ω ^ β), add_assoc, absorb (mod_lt _ hp) hγ]

end OMA.Proof_arxiv_2407_10190

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_10190.main :=
  OMA.Proof_arxiv_2407_10190.main_proof
