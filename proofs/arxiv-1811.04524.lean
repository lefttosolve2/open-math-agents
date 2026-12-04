import OMAStatements.S_arxiv_1811_04524

open scoped BigOperators
open OMA.S_arxiv_1811_04524

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_04524.main := by
  intro d V _ _ ρ H Hup Hdown _ _ _ da db φ hφ
  have constantAverage (K : Subgroup (Equiv.Perm (Fin d))) [Fintype K] (z : ℂ) :
      (Fintype.card K : ℂ)⁻¹ * (∑ _ : K, z) = z := by
    have hcard : (Fintype.card K : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hcard, one_mul]
  have pairing (K : Subgroup (Equiv.Perm (Fin d))) [Fintype K]
      (a b : ℕ) (v : V) (hv : ∀ g : K, ρ g.1 v = v) :
      (b : ℂ) * dualAverage ρ K φ v =
        ((b : ℂ) / ((a : ℂ) + 1)) * φ (((a : ℂ) + 1) • average ρ H v) := by
    have hinv (g : K) : ρ (g.1⁻¹) v = v := by
      simpa only [Subgroup.coe_inv] using hv g⁻¹
    have hdual : dualAverage ρ K φ v = φ v := by
      simpa only [dualAverage, hinv] using constantAverage K (φ v)
    have havg : φ (average ρ H v) = φ v := by
      simpa only [average, map_smul, smul_eq_mul, map_sum, hφ] using constantAverage H (φ v)
    have hden : (a : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (Nat.succ_ne_zero a)
    rw [hdual, map_smul, havg, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hden]
  exact ⟨fun _ => pairing Hup da db, fun _ => pairing Hdown db da⟩
