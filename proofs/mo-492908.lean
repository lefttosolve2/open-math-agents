import OMAStatements.S_mo_492908

open OMA.S_mo_492908

namespace OMA.Mo492908Proof

lemma realCastDeriv (t : ℝ) :
    HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
  exact Complex.ofRealCLM.hasDerivAt

lemma normalDeriv (t : ℝ) : HasDerivAt normal (tangent t) t := by
  change HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I))
    (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t
  rw [mul_comm Complex.I]
  simpa only [one_mul] using ((realCastDeriv t).mul_const Complex.I).cexp

lemma normalNorm (t : ℝ) : ‖normal t‖ = 1 := by
  simp [normal, Complex.norm_exp, Complex.mul_re]

lemma tangentDeriv (t : ℝ) : HasDerivAt tangent (-normal t) t := by
  change HasDerivAt (fun u => Complex.I * normal u) (-normal t) t
  simpa only [tangent, ← mul_assoc, Complex.I_mul_I, neg_one_mul] using
    (normalDeriv t).const_mul Complex.I

lemma boundaryMul (t : ℝ) (s : ℂ) : cBoundary t s = -Complex.I * s := by
  change -(starRingEnd ℂ (normal t)) * ((Complex.I * normal t) * s) = _
  have hn : normal t * starRingEnd ℂ (normal t) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, normalNorm]
    norm_num
  calc
    _ = -(normal t * starRingEnd ℂ (normal t)) * Complex.I * s := by ring
    _ = _ := by rw [hn]; ring

lemma frameDeriv (t : ℝ) :
    HasDerivAt frame (frame t * (-Complex.I / 2)) t := by
  change HasDerivAt (fun u : ℝ => Complex.exp (-(u : ℂ) * Complex.I / 2))
    (Complex.exp (-(t : ℂ) * Complex.I / 2) * (-Complex.I / 2)) t
  simpa only [Pi.neg_apply, neg_mul, one_mul] using (((realCastDeriv t).neg.mul_const Complex.I).div_const 2).cexp

end OMA.Mo492908Proof

open OMA.Mo492908Proof

theorem OMA.solution : type_of% @OMA.S_mo_492908.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨normalDeriv t, normalNorm t, ?_⟩
    intro a b hb
    have hc : HasDerivAt (fun u => (b u : ℂ)) (Complex.ofReal (deriv b t)) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hb.hasDerivAt
    have hd : deriv (fun u => (b u : ℂ) * tangent u) t = _ :=
      (hc.mul (tangentDeriv t)).deriv
    rw [hd]
    push_cast
    ring
  · intro ψ t
    have hs : spinConnection ψ t = deriv ψ t + Complex.I * ψ t / 2 := by
      rw [spinConnection, boundaryMul]
      ring
    refine ⟨hs, ?_⟩
    rw [dirac, boundaryMul, hs]
    linear_combination -(ψ t / 2) * Complex.I_mul_I
  · intro f t hf
    have hd : deriv (fun u => frame u * f u) t = _ :=
      ((frameDeriv t).mul hf.hasDerivAt).deriv
    rw [dirac, boundaryMul, spinConnection, boundaryMul, hd]
    ring
  · intro t
    unfold frame
    rw [show -(↑(t + 2 * Real.pi) : ℂ) * Complex.I / 2 =
        -(t : ℂ) * Complex.I / 2 + -((Real.pi : ℂ) * Complex.I) by
          push_cast
          ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp
