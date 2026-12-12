import OMAStatements.S_mo_337288

open OMA.S_mo_337288
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_337288.main := by
  intro n hn f hf δ ε hδ hε
  let E := EuclideanSpace ℂ (Fin n)
  let j : Fin n := ⟨0,hn⟩
  let e : Fin n → E := fun k => EuclideanSpace.single k 1
  let K : ℝ := (3*ε+1)/δ
  have hK : 0 < K := by dsimp [K];positivity
  have scale : δ*K=3*ε+1 := by dsimp [K];field_simp
  let A : E →L[ℝ] ℂ := (Complex.I*(K:ℂ)) •
    (Complex.ofRealCLM.comp (Complex.reCLM.comp ((EuclideanSpace.proj j).restrictScalars ℝ)))
  let g : E → ℂ := fun z => (δ:ℂ) * Complex.exp (A z)
  have phase (z : E) : A z = Complex.I*(K:ℂ)*((z j).re : ℂ) := rfl
  have unitPhase (z : E) : ‖Complex.exp (A z)‖ = 1 := by
    rw [Complex.norm_exp,phase]
    simp [Complex.mul_re]
  refine ⟨g,(contDiff_const.mul (Complex.contDiff_exp.comp A.contDiff)).contDiffOn,?_,?_⟩
  · intro z _
    simp [g,unitPhase,abs_of_pos hδ]
  intro z hz _
  have hz1 : z ∈ Metric.ball 0 (1 : ℝ) := Metric.ball_subset_ball (by norm_num) hz
  let F := fderiv ℂ f z
  have fd : HasFDerivAt f (F.restrictScalars ℝ) z :=
    ((hf z hz1).differentiableAt.hasFDerivAt).restrictScalars ℝ
  have gd := (((Complex.hasDerivAt_exp (A z)).hasFDerivAt.restrictScalars ℝ).comp z A.hasFDerivAt).const_smul (δ:ℂ)
  have derivative : HasFDerivAt (fun w => f w + g w) _ z := fd.add gd
  let D := fderiv ℝ (fun w => f w + g w) z
  let c := (δ:ℂ) * Complex.exp (A z) * (Complex.I * (K:ℂ))
  have ej : (e j) j = 1 := PiLp.single_eq_same _ _ _
  have Ae : A (e j) = Complex.I*(K:ℂ) := by rw [phase,ej];simp
  have Aie : A (Complex.I • e j) = 0 := by rw [phase,PiLp.smul_apply,ej];simp
  have de : D (e j) = F (e j) + c := by
    change (fderiv ℝ (fun w => f w + g w) z) _ = _
    rw [derivative.fderiv]
    change F (e j) + (δ:ℂ) * (A (e j) * Complex.exp (A z)) = _
    rw [Ae];dsimp [c]; ring
  have di : D (Complex.I • e j) = Complex.I * F (e j) := by
    change (fderiv ℝ (fun w => f w + g w) z) _ = _
    rw [derivative.fderiv]
    change F (Complex.I • e j) + (δ:ℂ) * (A (Complex.I • e j) * Complex.exp (A z)) = _
    rw [Aie,map_smul];simp [smul_eq_mul]
  have cEq : D (e j) + Complex.I * D (Complex.I • e j) = c := by
    rw [de,di,← mul_assoc,Complex.I_mul_I]; ring
  have cn : ‖c‖ = 3*ε+1 := by simp [c,norm_mul,unitPhase,abs_of_pos hK,abs_of_pos hδ,scale]
  have tr := norm_add_le (D (e j)) (Complex.I * D (Complex.I • e j))
  rw [cEq,cn,norm_mul,Complex.norm_I,one_mul] at tr
  let B : Fin n → ℝ := fun k => ‖D (e k)‖^2 + ‖D (Complex.I • e k)‖^2
  have nn (k : Fin n) : 0 ≤ B k := by dsimp [B];positivity
  have one := Finset.single_le_sum (s:=Finset.univ) (f:=B) (fun k _ => nn k) (Finset.mem_univ j)
  have ns : 0 ≤ ∑ k, B k := Finset.sum_nonneg (fun k _ => nn k)
  change ε < Real.sqrt (∑ k, B k)
  have square := Real.sq_sqrt ns
  change ‖D (e j)‖^2 + ‖D (Complex.I • e j)‖^2 ≤ ∑ k,B k at one
  nlinarith [sq_nonneg (‖D (e j)‖ - ‖D (Complex.I • e j)‖), Real.sqrt_nonneg (∑ k,B k),
    sq_nonneg (3*ε+1),mul_self_le_mul_self (by positivity : (0:ℝ) ≤ 3*ε+1) tr]
