import OMAStatements.S_mo_262877

theorem OMA.solution : type_of% @OMA.S_mo_262877.main := by
  intro R _ _ _ _ K hK 𝒜 h𝒜 ε T hT
  let c : ℂ := 1 / 2
  let S : R := c • (T + star T)
  let D : R := S - T
  have hsmul (z : ℂ) {x : R} (hx : x ∈ K) : z • x ∈ K := by
    rw [Algebra.smul_def]
    exact K.mul_mem_left _ _ hx
  have hc : c + c = 1 := by
    norm_num [c]
  have hdouble (x : R) : c • x + c • x = x := by
    rw [← add_smul, hc, one_smul]
  have hD : D = c • (star T - T) := by
    calc
      D = (c • T + c • star T) - T := by simp only [D, S, smul_add]
      _ = (c • T + c • star T) - (c • T + c • T) := by rw [hdouble T]
      _ = c • (star T - T) := by rw [smul_sub]; abel
  have hleft (a : R) (ha : a ∈ 𝒜) : D * a ∈ K := by
    have hdefect := (hT a ha).2.2
    rw [hD, Algebra.smul_mul_assoc, show star T - T = -(T - star T) by abel, neg_mul]
    exact hsmul c (K.neg_mem hdefect)
  have hright (a : R) (ha : a ∈ 𝒜) : a * D ∈ K := by
    have hdefect : a * (star T - T) ∈ K := by
      simpa only [star_mul, star_sub, star_star] using
        hK _ (hT (star a) (h𝒜 a ha)).2.2
    rw [hD, Algebra.mul_smul_comm]
    exact hsmul c hdefect
  have hcstar : star c = c := by
    simp only [c, star_div₀, star_one, star_ofNat]
  have hSstar : star S = S := by
    simp only [S, star_smul, hcstar, star_add, star_star, add_comm]
  change OMA.S_mo_262877.IsKasparov K 𝒜 ε S ∧ (∀ a ∈ 𝒜, (T - S) * a ∈ K) ∧
    (∀ γ : R, γ * γ = 1 → star γ = γ → γ * T * γ = -T → γ * S * γ = -S)
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨hcomm, hsquare, _⟩ := hT a ha
    refine ⟨?_, ?_, ?_⟩
    · have hchange : S * a - ε a • (a * S) =
          (T * a - ε a • (a * T)) + (D * a - ε a • (a * D)) := by
        simp only [D, sub_mul, mul_sub, smul_sub]
        abel
      rw [hchange]
      exact K.add_mem hcomm (K.sub_mem (hleft a ha) (hsmul (ε a) (hright a ha)))
    · have hTa : T * a = (T * a - ε a • (a * T)) + ε a • (a * T) :=
        (sub_add_cancel _ _).symm
      have hDTa : D * (T * a) ∈ K := by
        rw [hTa, mul_add, Algebra.mul_smul_comm, ← mul_assoc]
        exact K.add_mem (K.mul_mem_left _ _ hcomm)
          (hsmul (ε a) (K.mul_mem_right _ _ (hleft a ha)))
      have hchange : (S * S - 1) * a =
          (T * T - 1) * a + (S * (D * a) + D * (T * a)) := by
        simp only [D, sub_mul, mul_sub, mul_assoc]
        abel
      rw [hchange]
      exact K.add_mem hsquare (K.add_mem (K.mul_mem_left _ _ (hleft a ha)) hDTa)
    · rw [hSstar, sub_self, zero_mul]
      exact K.zero_mem
  · intro a ha
    rw [show T - S = -D by dsimp only [D]; abel, neg_mul]
    exact K.neg_mem (hleft a ha)
  · intro γ _ hγ hOdd
    have hOddStar : γ * star T * γ = -star T := by
      simpa only [star_mul, star_neg, hγ, mul_assoc] using congrArg star hOdd
    dsimp only [S]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul, hOdd, hOddStar,
      ← neg_add, smul_neg]
