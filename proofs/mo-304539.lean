import OMAStatements.S_mo_304539

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_304539.main := by
  classical
  intro G V _ _ _ _ _ ρ hirr
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨0, le_rfl, fun B ε _ _ => ⟨0, ?_⟩⟩
    have : B = 0 := Subsingleton.elim _ _
    simp [this]
  let c : ℂ := (Fintype.card G : ℂ)⁻¹
  refine ⟨‖c‖ * ∑ g : G, ‖ρ g⁻¹‖, by positivity, ?_⟩
  intro B ε hε hb
  let conjugate (g : G) : V →L[ℂ] V := ρ g * B * ρ g⁻¹
  let total : V →L[ℂ] V := ∑ g : G, conjugate g
  let average : V →L[ℂ] V := c • total
  have hg (g : G) : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hstep (g h : G) : conjugate (g * h) * ρ g = ρ g * conjugate h := by
    unfold conjugate
    rw [mul_inv_rev, map_mul ρ g h, map_mul ρ h⁻¹ g⁻¹]
    simp only [mul_assoc]
    rw [show ρ g⁻¹ * ρ g = 1 by rw [← map_mul, inv_mul_cancel, map_one]]
    simp
  have hcomm (g : G) : average * ρ g = ρ g * average := by
    change (c • total) * ρ g = ρ g * (c • total)
    rw [smul_mul_assoc, mul_smul_comm]
    congr 1
    unfold total
    rw [Finset.sum_mul, Finset.mul_sum]
    calc
      (∑ h : G, conjugate h * ρ g) =
          ∑ h : G, conjugate (g * h) * ρ g :=
        (Equiv.sum_comp (Equiv.mulLeft g) (fun h => conjugate h * ρ g)).symm
      _ = ∑ h : G, ρ g * conjugate h := Finset.sum_congr rfl fun h _ => hstep g h
  let A : Module.End ℂ V := average.toLinearMap
  obtain ⟨μ, hμ⟩ := A.exists_eigenvalue
  have hInv (g : G) (v : V) (hv : v ∈ A.eigenspace μ) : ρ g v ∈ A.eigenspace μ := by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change average (ρ g v) = μ • ρ g v
    have hc := congrArg (fun T : V →L[ℂ] V => T v) (hcomm g)
    change average (ρ g v) = ρ g (average v) at hc
    rw [hc, show average v = μ • v from hv, map_smul]
  have htop : A.eigenspace μ = ⊤ :=
    (hirr (A.eigenspace μ) hInv).resolve_left (Module.End.hasEigenvalue_iff.mp hμ)
  have hs : average = μ • (1 : V →L[ℂ] V) := by
    ext v
    exact Module.End.mem_eigenspace_iff.mp (htop ▸ Submodule.mem_top (x := v))
  refine ⟨μ, ?_⟩
  rw [← hs]
  have hcN : c * (Fintype.card G : ℂ) = 1 := by
    dsimp [c]
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  have hd : B - average = c • ∑ g : G, (B - conjugate g) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub]
    change B - c • total = c • (Fintype.card G • B) - c • total
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hcN, one_smul]
  rw [hd, norm_smul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    ‖∑ g : G, (B - conjugate g)‖ ≤ ∑ g : G, ‖B - conjugate g‖ :=
      norm_sum_le _ _
    _ ≤ ∑ g : G, ‖ρ g⁻¹‖ * ε := by
      apply Finset.sum_le_sum
      intro g _
      have hEq : B - conjugate g = (B * ρ g - ρ g * B) * ρ g⁻¹ := by
        unfold conjugate
        rw [sub_mul, mul_assoc B, hg, mul_one]
      rw [hEq, mul_comm ‖ρ g⁻¹‖ ε]
      exact ((B * ρ g - ρ g * B).opNorm_comp_le (ρ g⁻¹)).trans
        (mul_le_mul_of_nonneg_right (hb g) (norm_nonneg _))
    _ = (∑ g : G, ‖ρ g⁻¹‖) * ε := (Finset.sum_mul ..).symm
