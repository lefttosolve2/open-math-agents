import OMAStatements.S_arxiv_2108_03188

open PowerSeries OMA.S_arxiv_2108_03188

private lemma odeUnique {R : Type} [CommRing R] [Algebra ℚ R]
    {u v a : PowerSeries R} (hc : constantCoeff u = constantCoeff v)
    (hu : derivative R u = u * a) (hv : derivative R v = v * a) : u = v := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using hc
    | succ n =>
      have hu' := congrArg (coeff n) hu
      have hv' := congrArg (coeff n) hv
      rw [coeff_derivative, coeff_mul] at hu' hv'
      have hunit : IsUnit (n + 1 : R) := by
        have hq : (n + 1 : ℚ) ≠ 0 := by positivity
        simpa using (isUnit_iff_ne_zero.mpr hq).map (algebraMap ℚ R)
      apply hunit.mul_left_inj.mp
      rw [hu', hv']
      apply Finset.sum_congr rfl
      intro ij hij
      have hle : ij.1 ≤ n := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        omega
      rw [ih ij.1 (Nat.lt_succ_of_le hle)]

private lemma substExpConstant {R : Type} [CommRing R] [Algebra ℚ R]
    {a : PowerSeries R} (ha : constantCoeff a = 0) :
    constantCoeff ((exp R).subst a) = 1 := by
  have hM : MvPowerSeries.constantCoeff a = 0 := ha
  have hz := constantCoeff_subst_eq_zero hM (exp R - 1) (by simp)
  have hsubst := HasSubst.of_constantCoeff_zero' ha
  have hone : (1 : PowerSeries R).subst a = 1 := by
    rw [← coe_substAlgHom hsubst, map_one]
  rw [subst_sub hsubst, hone, map_sub, map_one] at hz
  exact sub_eq_zero.mp hz

private lemma substExpAdd {R : Type} [CommRing R] [Algebra ℚ R]
    {a b : PowerSeries R} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    (exp R).subst (a + b) = (exp R).subst a * (exp R).subst b := by
  have hab : constantCoeff (a + b) = 0 := by simp [ha, hb]
  have hd (c : PowerSeries R) (hc : constantCoeff c = 0) :
      derivative R ((exp R).subst c) = (exp R).subst c * derivative R c := by
    rw [derivative_subst (HasSubst.of_constantCoeff_zero' hc), derivative_exp]
  apply odeUnique (a := derivative R (a + b))
  · rw [map_mul, substExpConstant hab, substExpConstant ha, substExpConstant hb, one_mul]
  · exact hd (a + b) hab
  · rw [(derivative R).leibniz, hd a ha, hd b hb, map_add]
    simp only [smul_eq_mul]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03188.main := by
  intro R _ _ p q n
  have hl (p : ℕ → R) (e : Bool) : constantCoeff (powerSumLog p e) = 0 := by
    simp [powerSumLog]
  have hadd (e : Bool) :
      powerSumLog (p + q) e = powerSumLog p e + powerSumLog q e := by
    ext k
    cases k <;> simp [powerSumLog, mul_add]
  have hs (e : Bool) : symmetricSeries (p + q) e =
      symmetricSeries p e * symmetricSeries q e := by
    simp only [symmetricSeries, hadd]
    exact substExpAdd (hl p e) (hl q e)
  exact ⟨by rw [hs, coeff_mul], by rw [hs, coeff_mul]⟩
