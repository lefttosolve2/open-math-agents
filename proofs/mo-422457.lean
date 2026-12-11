import OMAStatements.S_mo_422457

-- Disproof against a statement another account has sent (pull request 119993); not merged yet.
-- At p = 3 the roots of unity are 1 and -1. Take F 1 = -((1+T)^(-1) - 1) and F (-1) = T.
-- The hypothesis sum is zero, but for alpha = 1 the conclusion element has T-coefficient 2,
-- which is not divisible by 3.

open PowerSeries

theorem OMA.bin1_422457 : PowerSeries.binomialSeries ℤ_[3] (1 : ℤ_[3]) - 1 = X := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp [binomialSeries_coeff]
  · have : Ring.choose (1 : ℤ_[3]) (n + 2) = 0 := by
      have h1 : ((1 : ℕ) : ℤ_[3]) = 1 := by simp
      rw [← h1, Ring.choose_natCast]
      simp [Nat.choose_eq_zero_of_lt (show 1 < n + 2 by omega)]
    simp [binomialSeries_coeff, this, coeff_X, coeff_one]

theorem OMA.hne3_422457 : (1 : ℤ_[3]) ≠ -1 := by
  intro e
  have := congrArg (PadicInt.toZMod (p := 3)) e
  simp at this
  revert this
  decide

theorem OMA.hS3_422457 [DecidableEq ℤ_[3]] :
    Polynomial.nthRootsFinset (3 - 1) (1 : ℤ_[3]) = {1, -1} := by
  ext x
  rw [Polynomial.mem_nthRootsFinset (by norm_num)]
  simp [sq_eq_one_iff]

theorem OMA.hsub3_422457 :
    HasSubst (PowerSeries.binomialSeries ℤ_[3] (-1 : ℤ_[3]) - 1) := by
  apply HasSubst.of_constantCoeff_zero
  have := binomialSeries_constantCoeff (A := ℤ_[3]) (-1 : ℤ_[3])
  rw [map_sub]
  exact sub_eq_zero.mpr this

theorem OMA.coeff1_422457 (c : ℤ_[3]) :
    coeff 1 (-(PowerSeries.binomialSeries ℤ_[3] (-1 : ℤ_[3]) - 1)
      - (PowerSeries.binomialSeries ℤ_[3] (-1 : ℤ_[3]) - 1) - C c) = 2 := by
  simp [binomialSeries_coeff]
  norm_num

theorem OMA.two_ne_zero_422457 : (2 : ZMod 3) ≠ 0 := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422457.main) := by
  classical
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  set B : PowerSeries ℤ_[3] := PowerSeries.binomialSeries ℤ_[3] (-1 : ℤ_[3]) with hB
  let F : ℤ_[3] → PowerSeries ℤ_[3] := fun a => if a = 1 then -(B - 1) else X
  have hF1 : F 1 = -(B - 1) := by simp [F]
  have hFm : F (-1) = X := by simp [F, Ne.symm OMA.hne3_422457]
  have hXs : (X : PowerSeries ℤ_[3]).subst (B - 1) = B - 1 := subst_X OMA.hsub3_422457
  have hyp : (∑ α ∈ Polynomial.nthRootsFinset (3 - 1) (1 : ℤ_[3]),
      (F α).subst (PowerSeries.binomialSeries ℤ_[3] α - 1)) ∈
        Ideal.span {((3 : ℕ) : PowerSeries ℤ_[3])} := by
    rw [OMA.hS3_422457, Finset.sum_pair OMA.hne3_422457, OMA.bin1_422457, hF1, hFm, X_subst,
      ← hB, hXs]
    simp
  have hmem : (1 : ℤ_[3]) ∈ Polynomial.nthRootsFinset (3 - 1) (1 : ℤ_[3]) := by
    rw [OMA.hS3_422457]; simp
  obtain ⟨c, hc⟩ := h 3 (by decide) F hyp 1 hmem
  rw [hF1, hFm, ← hB, hXs] at hc
  rw [Ideal.mem_span_singleton] at hc
  obtain ⟨q, hq⟩ := hc
  have h2 := congrArg (fun s => PadicInt.toZMod (p := 3) (coeff 1 s)) hq
  rw [OMA.coeff1_422457] at h2
  have h3 : coeff 1 (((3 : ℕ) : PowerSeries ℤ_[3]) * q) = ((3 : ℕ) : ℤ_[3]) * coeff 1 q := by
    rw [← map_natCast (C (R := ℤ_[3])) 3, coeff_C_mul]
  rw [h3, map_mul, map_natCast, ZMod.natCast_self, zero_mul] at h2
  have h5 : PadicInt.toZMod (p := 3) 2 = 2 := by
    rw [show (2 : ℤ_[3]) = ((2 : ℕ) : ℤ_[3]) by simp, map_natCast]
    rfl
  rw [h5] at h2
  exact OMA.two_ne_zero_422457 h2
