import OMAStatements.S_mo_112703

open OMA.S_mo_112703 MeasureTheory ProbabilityTheory Set
theorem OMA.solution : type_of% @OMA.S_mo_112703.main := by
  classical
  intro N target w δ hN htarget hw hw1 hδ hδ1
  let l := Real.log (1/δ)
  let C := (N:ℝ)*l + 1
  let t := Real.log (C/δ) / (target/w - target)
  let E := Real.exp (target*t)
  let m := ⌈(N:ℝ)*l*E⌉₊
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hl : 0 < l := Real.log_pos ((lt_div_iff₀ hδ).mpr (by simpa using hδ1))
  have hC : 1 < C := by dsimp [C]; nlinarith [mul_pos hNr hl]
  have hC0 : 0 < C := by linarith
  have hwgap : 0 < target/w - target := by
    apply sub_pos.mpr
    apply (lt_div_iff₀ hw).mpr
    nlinarith [mul_pos htarget (sub_pos.mpr hw1)]
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))) hwgap.le
  have hE : 0 < E := Real.exp_pos _
  have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg htarget.le ht)
  have hm : (N:ℝ)*l*E ≤ m := Nat.le_ceil _
  have hm' : (m:ℝ) ≤ C*E := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ (N:ℝ)*l*E by positivity)
    dsimp only [m,C]
    nlinarith
  have hp : E * Real.exp (-(target/w)*t) = δ/C := by
    rw [show E = Real.exp (target*t) from rfl,← Real.exp_add]
    have hident : target*t + -(target/w)*t = -Real.log (C/δ) := by
      have hc : t * (target/w-target) = Real.log (C/δ) := div_mul_cancel₀ _ hwgap.ne'
      linarith only [hc, mul_comm t (target/w-target), mul_sub t (target/w) target, mul_comm t (target/w), mul_comm t target]
    rw [hident,Real.exp_neg,Real.exp_log (div_pos hC0 hδ)]
    field_simp
  refine ⟨ht,?_⟩
  intro rates hsep Ω _ μ _ X hmes hind htail
  let q := mixtureTail N rates t
  have tailEq (j : Fin m) : μ.real (X j ⁻¹' Ioi t) = q := htail j
  have upper (v : ℝ) (hh : ∀ j, v ≤ rates j) : q ≤ Real.exp (-v*t) := by
    change (∑ j, Real.exp (-(rates j)*t)) / N ≤ _
    apply (div_le_iff₀ hNr).mpr
    calc (∑ j, Real.exp (-(rates j)*t)) ≤ ∑ _j : Fin N, Real.exp (-v*t) := by
           apply Finset.sum_le_sum
           intro j _
           exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hh j)) ht)
         _ = _ := by simp [mul_comm]
  constructor
  · intro hnot
    have hq := upper (target/w) (fun j => (hsep j).resolve_left (hnot j))
    calc μ.real (⋃ j, X j ⁻¹' Ioi t) ≤ ∑ j, μ.real (X j ⁻¹' Ioi t) := measureReal_iUnion_fintype_le _
         _ = (m:ℝ)*q := by simp only [tailEq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] <;> rfl
         _ ≤ (C*E)*Real.exp (-(target/w)*t) := (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg m)).trans
             (mul_le_mul_of_nonneg_right hm' (Real.exp_pos _).le)
         _ = δ := by rw [mul_assoc,hp]; field_simp
  · rintro ⟨j,hj⟩
    have hq : E⁻¹ / N ≤ q := by
      apply div_le_div_of_nonneg_right _ hNr.le
      have hh := Finset.single_le_sum (f:=fun k => Real.exp (-(rates k)*t))
        (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ j)
      simpa [hj,neg_mul,Real.exp_neg,E] using hh
    have hq1 : q ≤ 1 := by
      have hh := upper 0 (fun i => (hsep i).elim (fun h => h.symm ▸ htarget.le)
        (le_trans (div_nonneg htarget.le hw.le)))
      simpa using hh
    have hml : l ≤ (m:ℝ)*q :=
      calc l = ((N:ℝ)*l*E)*(E⁻¹ / N) := by field_simp
           _ ≤ (m:ℝ)*(E⁻¹ / N) := mul_le_mul_of_nonneg_right hm (by positivity)
           _ ≤ _ := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg m)
    have hcomp (i : Fin m) : μ.real (X i ⁻¹' Iic t) = 1-q := by
      rw [← compl_Ioi,preimage_compl,probReal_compl_eq_one_sub ((hmes i) measurableSet_Ioi),tailEq]
    have hprod := hind.meas_iInter (s:=fun i => X i ⁻¹' Iic t)
      (fun i => ⟨Iic t,measurableSet_Iic,rfl⟩)
    calc μ.real (⋂ i, X i ⁻¹' Iic t) = ∏ i, μ.real (X i ⁻¹' Iic t) := by
           simpa only [Measure.real,ENNReal.toReal_prod] using congrArg ENNReal.toReal hprod
         _ = (1-q)^m := by simp only [hcomp,Finset.prod_const,Finset.card_univ,Fintype.card_fin] <;> rfl
         _ ≤ (Real.exp (-q))^m := pow_le_pow_left₀ (sub_nonneg.mpr hq1) (Real.one_sub_le_exp_neg _) _
         _ ≤ Real.exp (-l) := by rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; linarith
         _ = δ := by rw [show l = Real.log (1/δ) from rfl,Real.exp_neg,Real.exp_log (by positivity)]; simp
