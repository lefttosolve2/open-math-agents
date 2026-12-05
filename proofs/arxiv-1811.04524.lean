import OMAStatements.S_arxiv_1811_04524
import Mathlib

/-!
If `v` is fixed by a finite subgroup `K`, every term of the dual average over `K` equals `φ v`,
so the dual average is `φ v`. If `φ` is invariant under `H`, then `φ` of the average of `v` over
`H` is `φ v` as well. Both sides of each claim are therefore the same multiple of `φ v`, after
cancelling the nonzero scalar `da + 1` (resp. `db + 1`).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_04524.main := by
  intro d V _ _ ρ H Hup Hdown _ _ _ da db φ hφ
  have hda : ((da : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero da
  have hdb : ((db : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero db
  have L1 : ∀ (K : Subgroup (Equiv.Perm (Fin d))) [Fintype K] (v : V),
      (∀ g : K, ρ g.1 v = v) → OMA.S_arxiv_1811_04524.dualAverage ρ K φ v = φ v := by
    intro K _ v hfix
    have hc : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hterm : ∀ g : K, φ (ρ (g.1⁻¹) v) = φ v := by
      intro g
      have h := hfix g⁻¹
      rw [Subgroup.coe_inv] at h
      rw [h]
    unfold OMA.S_arxiv_1811_04524.dualAverage
    rw [Finset.sum_congr rfl (fun g _ => hterm g), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have L2 : ∀ v : V, φ (OMA.S_arxiv_1811_04524.average ρ H v) = φ v := by
    intro v
    have hc : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    unfold OMA.S_arxiv_1811_04524.average
    rw [map_smul, map_sum, Finset.sum_congr rfl (fun g _ => hφ g v), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  refine ⟨fun _ v hv => ?_, fun _ v hv => ?_⟩
  · rw [L1 Hup v hv, map_smul, L2, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hda]
  · rw [L1 Hdown v hv, map_smul, L2, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hdb]
