import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R2

/-! Northcott finiteness for `RatEllipticCurve.heightLE`. -/

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R2.H2 := by
  intro H
  have hinj : Function.Injective (fun E : EllipticCurveRank.RatEllipticCurve => (E.A, E.B)) := by
    rintro ⟨A₁, B₁, _, _⟩ ⟨A₂, B₂, _, _⟩ h
    cases h
    rfl
  have hfin : ((Set.Icc (-(H : ℤ)) (H : ℤ)) ×ˢ (Set.Icc (-(H : ℤ)) (H : ℤ))).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  refine (hfin.preimage hinj.injOn).subset ?_
  intro E hE
  have hA : 4 * E.A.natAbs ^ 3 ≤ H := le_trans (le_max_left _ _) hE
  have hB : 27 * E.B.natAbs ^ 2 ≤ H := le_trans (le_max_right _ _) hE
  have hA1 : E.A.natAbs ≤ H := by
    have : E.A.natAbs ≤ 4 * E.A.natAbs ^ 3 := by
      rcases Nat.eq_zero_or_pos E.A.natAbs with h | h
      · simp [h]
      · nlinarith [pow_two E.A.natAbs]
    omega
  have hB1 : E.B.natAbs ≤ H := by
    have : E.B.natAbs ≤ 27 * E.B.natAbs ^ 2 := by
      rcases Nat.eq_zero_or_pos E.B.natAbs with h | h
      · simp [h]
      · nlinarith
    omega
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
