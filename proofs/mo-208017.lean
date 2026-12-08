import OMAStatements.S_mo_208017

open OMA.S_mo_208017
open scoped DirectSum

theorem OMA.solution : type_of% @OMA.S_mo_208017.main := by
  intro φ C P hC hP heq
  have h8 := congrArg (fun x : ⨁ k : ℤ, Level11Form k => x 8) heq
  rw [ModularForm.directSum_of_pow, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at h8
  simp only [Nat.cast_ofNat, Int.reduceMul, DirectSum.of_eq_same, DirectSum.sum_apply] at h8
  rw [Finset.sum_eq_zero] at h8
  · refine hC (ModularForm.ext fun τ => pow_eq_zero_iff two_ne_zero |>.1 ?_)
    exact (congrFun (ModularForm.coe_pow C 2) τ).symm.trans (congrArg (fun f : Level11Form 8 => f τ) h8)
  · intro d hd
    have hdeg : d 0 + d 1 ≤ 2 := by
      have hsum : d.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hd
      rwa [hP, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hsum
    rw [Fin.prod_univ_two, ModularForm.directSum_of_pow, ModularForm.directSum_of_pow,
      DirectSum.of_mul_of, ← Algebra.smul_def, DirectSum.smul_apply, DirectSum.of_eq_of_ne,
      smul_zero]
    omega
