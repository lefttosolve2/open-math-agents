import OMAStatements.S_mo_312483

open Matrix OMA.S_mo_312483
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_312483.main := by
  intro d A B hAB hBA
  have hdual (y : Fin d → ℤ) : dualLattice A y ↔ ∀ i, 0 ≤ (Aᵀ *ᵥ y) i := by
    have hdot (x : Fin d → ℝ) :
        (fun i => (y i : ℝ)) ⬝ᵥ (realMatrix A *ᵥ x) =
        (fun i => ((Aᵀ *ᵥ y) i : ℝ)) ⬝ᵥ x := by
      rw [dotProduct_mulVec, ← vecMul_transpose]
      change _ = _
      congr 1
      funext i
      simp [realMatrix, vecMul, dotProduct, mul_comm]
    constructor
    · intro hy i
      have h := hy (Pi.single i 1) (fun j => by by_cases h : j = i <;> simp [h])
      rw [hdot, dotProduct_single, mul_one] at h
      exact_mod_cast h
    · intro hy x hx
      rw [hdot]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg ((by change (0 : ℝ) ≤ ((Aᵀ *ᵥ y) i : ℝ); exact_mod_cast hy i)) (hx i))
  have h₁ : Aᵀ * Bᵀ = 1 := by
    simpa using congrArg Matrix.transpose hBA
  have h₂ : Bᵀ * Aᵀ = 1 := by
    simpa using congrArg Matrix.transpose hAB
  have hm (c : Fin d → ℤ) : Aᵀ *ᵥ (Bᵀ *ᵥ c) = c := by
    rw [mulVec_mulVec, h₁, one_mulVec]
  have hn (y : Fin d → ℤ) : Bᵀ *ᵥ (Aᵀ *ᵥ y) = y := by
    rw [mulVec_mulVec, h₂, one_mulVec]
  let a (j : Fin d) : Fin d → ℤ := Bᵀ *ᵥ Pi.single j 1
  have hsum (c : Fin d → ℕ) :
      (∑ j, (c j : ℤ) • a j) = Bᵀ *ᵥ (fun j => (c j : ℤ)) := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, a, mulVec_single_one, mulVec, dotProduct]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  refine ⟨a, (fun _ => 1) ᵥ* Aᵀ, ?_, ?_⟩
  · intro j
    constructor
    · rw [hdual]
      intro i
      change 0 ≤ (Aᵀ *ᵥ (Bᵀ *ᵥ Pi.single j 1)) i
      rw [hm]
      by_cases h : i = j <;> simp [h]
    · rw [← dotProduct_mulVec]
      change (fun _ : Fin d => (1 : ℤ)) ⬝ᵥ (Aᵀ *ᵥ (Bᵀ *ᵥ Pi.single j 1)) = 1
      rw [hm, dotProduct_single, mul_one]
  · intro y
    rw [hdual]
    constructor
    · intro hy
      refine ⟨fun i => ((Aᵀ *ᵥ y) i).toNat, ?_⟩
      rw [hsum]
      have hc : (fun i => (((Aᵀ *ᵥ y) i).toNat : ℤ)) = Aᵀ *ᵥ y :=
        funext fun i => Int.toNat_of_nonneg (hy i)
      rw [hc, hn]
    · rintro ⟨c, rfl⟩
      rw [hsum, hm]
      exact fun i => Int.natCast_nonneg (c i)
