import OMAStatements.S_mo_262877

namespace OMA.P_mo_262877

open OMA.S_mo_262877

private lemma smul_mem_ideal {R : Type} [Ring R] [Algebra ℂ R] (K : TwoSidedIdeal R)
    (c : ℂ) {x : R} (hx : x ∈ K) : c • x ∈ K := by
  rw [Algebra.smul_def]
  exact K.mul_mem_left (algebraMap ℂ R c) x hx

theorem solution : type_of% @OMA.S_mo_262877.main := by
  intro R _ _ _ _ K hKstar 𝒜 h𝒜star ε T hT
  set S : R := (1 / 2 : ℂ) • (T + star T)
  set D : R := (1 / 2 : ℂ) • (T - star T)
  have hSD : T - S = D := by
    have hhalf : (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 := by norm_num
    calc T - S = (1 : ℂ) • T - (1 / 2 : ℂ) • (T + star T) := by rw [one_smul]
      _ = ((1 / 2 : ℂ) + (1 / 2 : ℂ)) • T - ((1 / 2 : ℂ) • T + (1 / 2 : ℂ) • star T) := by
            rw [hhalf, smul_add]
      _ = (1 / 2 : ℂ) • T - (1 / 2 : ℂ) • star T := by rw [add_smul]; abel
      _ = D := by rw [← smul_sub]
  have hS_eq : S = T - D := by rw [← hSD]; abel
  have hDa : ∀ a ∈ 𝒜, D * a ∈ K := fun a ha => by
    rw [show D * a = (1 / 2 : ℂ) • ((T - star T) * a) by simp [D]]
    exact smul_mem_ideal K _ (hT a ha).2.2
  have haD : ∀ a ∈ 𝒜, a * D ∈ K := fun a ha => by
    have h1 : (T - star T) * star a ∈ K := (hT (star a) (h𝒜star a ha)).2.2
    have h2 : star ((T - star T) * star a) ∈ K := hKstar _ h1
    rw [star_mul, star_star, star_sub, star_star] at h2
    have h3 : a * (T - star T) ∈ K := by
      have hneg := K.neg_mem h2
      have heq : -(a * (star T - T)) = a * (T - star T) := by noncomm_ring
      rwa [heq] at hneg
    rw [show a * D = (1 / 2 : ℂ) • (a * (T - star T)) by simp [D]]
    exact smul_mem_ideal K _ h3
  have hstarS : star S = S := by
    simp only [S, star_smul, star_add, star_star, star_div₀, star_one, star_ofNat, add_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    refine ⟨?_, ?_, ?_⟩
    · have hid : S * a - ε a • (a * S) =
          (T * a - ε a • (a * T)) - D * a + ε a • (a * D) := by
        rw [hS_eq, sub_mul, mul_sub, smul_sub]
        abel
      rw [hid]
      exact K.add_mem (K.sub_mem (hT a ha).1 (hDa a ha))
        (smul_mem_ideal K (ε a) (haD a ha))
    · have hDTa : D * (T * a) ∈ K := by
        have hid : D * (T * a) = D * (T * a - ε a • (a * T)) + ε a • ((D * a) * T) := by
          rw [mul_sub, mul_smul_comm, mul_assoc, smul_mul_assoc]
          abel
        rw [hid]
        exact K.add_mem (K.mul_mem_left D _ (hT a ha).1)
          (smul_mem_ideal K (ε a) (K.mul_mem_right _ T (hDa a ha)))
      have hid : (S * S - 1) * a =
          (T * T - 1) * a - T * (D * a) - D * (T * a) + D * (D * a) := by
        rw [hS_eq]
        simp only [sub_mul, mul_sub, one_mul, mul_assoc]
        abel
      rw [hid]
      exact K.add_mem
        (K.sub_mem (K.sub_mem (hT a ha).2.1 (K.mul_mem_left T _ (hDa a ha))) hDTa)
        (K.mul_mem_left D _ (hDa a ha))
    · rw [hstarS, sub_self, zero_mul]
      exact K.zero_mem
  · intro a ha
    rw [hSD]
    exact hDa a ha
  · intro γ _ hγstar hγT
    have hγTstar : γ * star T * γ = -star T := by
      have h := congrArg star hγT
      simpa [star_mul, hγstar, mul_assoc] using h
    calc γ * S * γ = (1 / 2 : ℂ) • (γ * T * γ + γ * star T * γ) := by
            simp only [S, mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
      _ = (1 / 2 : ℂ) • (-T + -star T) := by rw [hγT, hγTstar]
      _ = -S := by simp only [S, ← neg_add, smul_neg]

end OMA.P_mo_262877

theorem OMA.solution : type_of% @OMA.S_mo_262877.main :=
  OMA.P_mo_262877.solution
