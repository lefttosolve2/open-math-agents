import OMAStatements.S_mo_422457

open PowerSeries

private theorem two_mod_three : (2 : ZMod 3) ≠ 0 := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422457.main) := by
  classical
  intro h
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let A : PowerSeries ℤ_[3] := PowerSeries.binomialSeries ℤ_[3] (-1 : ℤ_[3]) - 1
  let F : ℤ_[3] → PowerSeries ℤ_[3] := fun a => if a = 1 then -A else X
  have hn : (-1 : ℤ_[3]) ≠ 1 := by norm_num
  have hs : Polynomial.nthRootsFinset (3 - 1) (1 : ℤ_[3]) = {1,-1} := by
    ext a
    rw [Polynomial.mem_nthRootsFinset (by decide)]
    simp [sq_eq_one_iff]
  have hA : HasSubst A := by
    apply HasSubst.of_constantCoeff_zero
    change constantCoeff A = 0
    rw [← coeff_zero_eq_constantCoeff]
    simp [A,PowerSeries.binomialSeries]
  have h1 : PowerSeries.binomialSeries ℤ_[3] (1 : ℤ_[3]) - 1 = X := by
    have q := binomialSeries_nat (R := ℤ_[3]) (A := ℤ_[3]) 1
    simp at q
    rw [q]; abel
  have negval : (F (-1)).subst A = A := by simp [F,hn,subst_X hA]
  have hyp : (∑ a ∈ Polynomial.nthRootsFinset (3-1) (1 : ℤ_[3]), (F a).subst (PowerSeries.binomialSeries ℤ_[3] a - 1)) ∈ Ideal.span {(3 : PowerSeries ℤ_[3])} := by
    rw [hs, Finset.sum_pair hn.symm, h1, X_subst, show PowerSeries.binomialSeries ℤ_[3] (-1 : ℤ_[3]) - 1 = A from rfl, negval]
    simp [F]
  obtain ⟨c,hc⟩ := h 3 (by decide) F hyp 1 (by rw [hs]; simp)
  change F 1 - (F (-1)).subst A - C c ∈ Ideal.span {(3 : PowerSeries ℤ_[3])} at hc
  rw [negval, Ideal.mem_span_singleton] at hc
  obtain ⟨g,hg⟩ := hc
  have hc3 : (3 : PowerSeries ℤ_[3]) = C (3 : ℤ_[3]) := by rw [map_ofNat]
  rw [hc3] at hg
  have e := congrArg (coeff 1) hg
  have ca : coeff 1 A = -1 := by simp [A,PowerSeries.binomialSeries]
  simp [F,ca,coeff_C_mul] at e
  have z := congrArg PadicInt.toZMod e
  norm_num at z
  rw [map_ofNat, map_ofNat, show (3 : ZMod 3) = 0 by rfl, zero_mul] at z
  exact two_mod_three z
