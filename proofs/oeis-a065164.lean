import OMAStatements.S_oeis_a065164

/-! Solution of `OMA.S_oeis_a065164.main`: the permutation `t ↦ t+1` of `ℤ`, folded to `ℕ`. -/

private def Ffun (z : ℤ) : ℕ := if 0 ≤ z then (2 * z).toNat else (2 * (-z) - 1).toNat

private def Finv (n : ℕ) : ℤ :=
  if n % 2 = 0 then (((n / 2 : ℕ)) : ℤ) else -(((n / 2 : ℕ)) : ℤ) - 1

private lemma Ffun_natCast (k : ℕ) : Ffun (k : ℤ) = 2 * k := by
  have h0 : (0 : ℤ) ≤ (k : ℤ) := by exact_mod_cast Nat.zero_le k
  unfold Ffun
  rw [if_pos h0]
  have h2 : (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) := by push_cast; ring
  rw [h2, Int.toNat_natCast]

private lemma Ffun_negSucc (k : ℕ) : Ffun (-(k : ℤ) - 1) = 2 * k + 1 := by
  have h0 : ¬ ((0 : ℤ) ≤ -(k : ℤ) - 1) := by omega
  unfold Ffun
  rw [if_neg h0]
  have h2 : 2 * (-(-(k : ℤ) - 1)) - 1 = ((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h2, Int.toNat_natCast]

private lemma Finv_Ffun (z : ℤ) : Finv (Ffun z) = z := by
  by_cases hz : 0 ≤ z
  · have hF : Ffun z = (2 * z).toNat := by simp [Ffun, if_pos hz]
    rw [hF]
    have hn : (2 * z).toNat = 2 * z.toNat := by
      have h1 : (((2 * z).toNat : ℕ) : ℤ) = 2 * z := Int.toNat_of_nonneg (by omega)
      have h2 : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz
      omega
    rw [hn]
    have hmod : (2 * z.toNat) % 2 = 0 := by omega
    have hdiv : (2 * z.toNat) / 2 = z.toNat := by omega
    simp only [Finv, if_pos hmod, hdiv]
    exact Int.toNat_of_nonneg hz
  · have hlt : z < 0 := by omega
    have hF : Ffun z = (2 * (-z) - 1).toNat := by simp [Ffun, if_neg hz]
    rw [hF]
    have hn : (2 * (-z) - 1).toNat = 2 * (-z).toNat - 1 := by
      have h1 : (((2 * (-z) - 1).toNat : ℕ) : ℤ) = 2 * (-z) - 1 := Int.toNat_of_nonneg (by omega)
      have h2 : (((-z).toNat : ℕ) : ℤ) = -z := Int.toNat_of_nonneg (by omega)
      omega
    rw [hn]
    have hodd : ¬ (2 * (-z).toNat - 1) % 2 = 0 := by omega
    have hdiv : (2 * (-z).toNat - 1) / 2 = (-z).toNat - 1 := by omega
    simp only [Finv, if_neg hodd, hdiv]
    have h2 : (((-z).toNat : ℕ) : ℤ) = -z := Int.toNat_of_nonneg (by omega)
    omega

private lemma Ffun_Finv (n : ℕ) : Ffun (Finv n) = n := by
  by_cases hpar : n % 2 = 0
  · have hF : Finv n = (((n / 2 : ℕ)) : ℤ) := by simp [Finv, if_pos hpar]
    rw [hF, Ffun_natCast]
    omega
  · have hF : Finv n = -(((n / 2 : ℕ)) : ℤ) - 1 := by simp [Finv, if_neg hpar]
    rw [hF, Ffun_negSucc]
    omega

private noncomputable def F : ℤ ≃ ℕ :=
  { toFun := Ffun, invFun := Finv, left_inv := Finv_Ffun, right_inv := Ffun_Finv }

private noncomputable def aPerm : Equiv.Perm ℕ :=
  (F.symm.trans (Equiv.addRight (1 : ℤ))).trans F

theorem OMA.solution : type_of% @OMA.S_oeis_a065164.main := by
  refine ⟨F, aPerm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    exact Ffun_natCast m
  · intro m
    exact Ffun_negSucc m
  · intro k
    simp [aPerm, Equiv.trans_apply]
  · intro m
    have hsym : F.symm (2 * m) = (m : ℤ) := by
      rw [Equiv.symm_apply_eq]
      change (2 * m : ℕ) = Ffun ((m : ℕ) : ℤ)
      rw [Ffun_natCast]
    simp only [aPerm, Equiv.trans_apply]
    rw [hsym]
    change Ffun ((m : ℤ) + 1) = 2 * m + 2
    rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring]
    rw [Ffun_natCast]
    ring
  · have hsym : F.symm 1 = (-1 : ℤ) := by
      rw [Equiv.symm_apply_eq]
      change (1 : ℕ) = Ffun (-1 : ℤ)
      rw [show (-1 : ℤ) = -((0 : ℕ) : ℤ) - 1 by norm_num]
      rw [Ffun_negSucc]
    simp only [aPerm, Equiv.trans_apply]
    rw [hsym]
    change Ffun ((-1 : ℤ) + 1) = 0
    norm_num [Ffun]
  · intro m
    have hsym : F.symm (2 * m + 3) = (-(m : ℤ) - 2) := by
      rw [Equiv.symm_apply_eq]
      change (2 * m + 3 : ℕ) = Ffun (-(m : ℤ) - 2)
      rw [show (-(m : ℤ) - 2) = -((m + 1 : ℕ) : ℤ) - 1 by push_cast; ring]
      rw [Ffun_negSucc]
      ring
    simp only [aPerm, Equiv.trans_apply]
    rw [hsym]
    change Ffun (-(m : ℤ) - 2 + 1) = 2 * m + 1
    rw [show (-(m : ℤ) - 2 + 1) = -((m : ℕ) : ℤ) - 1 by ring]
    rw [Ffun_negSucc]
