import OMAStatements.S_mo_474279

open OMA.S_mo_474279 MeasureTheory
namespace OMA.UnitaryAux
universe u
abbrev V := EuclideanSpace ℂ (ULift.{u} (Fin 2))
abbrev A := V.{u} →L[ℂ] V.{u}
abbrev M := Matrix (Fin 2) (Fin 2) ℂ

noncomputable instance : NormedAlgebra ℚ A.{u} := NormedAlgebra.restrictScalars ℚ ℂ A.{u}

lemma evo_unitary {H : A.{u}} (h : IsSelfAdjoint H) (t : ℝ) : evolution H t ∈ unitary A.{u} := by
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  change star ((-Complex.I * (t : ℂ)) • H) = -((-Complex.I * (t : ℂ)) • H)
  rw [star_smul, h.star_eq]
  have hs : star (-Complex.I * (t : ℂ)) = -(-Complex.I * (t : ℂ)) := by simp
  rw [hs]
  exact neg_smul (-Complex.I * (t : ℂ)) H

lemma evo_eq (H : A.{u}) : evolution H = fun t : ℝ => NormedSpace.exp (t • ((-Complex.I) • H)) := by
  funext t
  change NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) =
    NormedSpace.exp ((t : ℂ) • ((-Complex.I) • H))
  rw [smul_smul, mul_comm]

lemma evo_deriv (H : A.{u}) (t : ℝ) :
    HasDerivAt (evolution H) (evolution H t * ((-Complex.I) • H)) t := by
  rw [evo_eq]
  exact hasDerivAt_exp_smul_const ((-Complex.I) • H) t

lemma evo_comm (H : A.{u}) (t : ℝ) : Commute H (evolution H t) := by
  apply Commute.exp_right
  exact (Commute.refl H).smul_right _

lemma first_bound (H B K : A.{u}) (h : IsSelfAdjoint H) (hK : B-H = H*K-K*H) (t : ℝ) :
    ‖firstTerm H B t‖ ≤ 2 * ‖K‖ := by
  let F : ℝ → A.{u} := fun s => (-Complex.I) • (evolution H (t-s) * K * evolution H s)
  have hd (s : ℝ) : HasDerivAt F (evolution H (t-s) * (B-H) * evolution H s) s := by
    have hs : HasDerivAt (fun x : ℝ => t-x) (-1) s := by
      have hh := (hasDerivAt_const s t).sub (hasDerivAt_id s)
      simp only [zero_sub] at hh
      exact hh
    have hleft : HasDerivAt (fun x : ℝ => evolution H (t-x))
        (-(evolution H (t-s) * ((-Complex.I) • H))) s := by
      have hh := (evo_deriv H (t-s)).scomp s hs
      simp only [neg_one_smul] at hh
      exact hh
    have hh := ((hleft.mul_const K).mul (evo_deriv H s)).const_smul (-Complex.I)
    have he : (-Complex.I) • (-(evolution H (t-s) * ((-Complex.I) • H)) * K * evolution H s +
        evolution H (t-s) * K * (evolution H s * ((-Complex.I) • H))) =
        evolution H (t-s) * (B-H) * evolution H s := by
      have hi : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
      rw [hK]
      simp only [mul_smul_comm, neg_mul, smul_mul_assoc, smul_add, smul_neg, smul_smul,
        hi, neg_one_smul, neg_neg, mul_assoc]
      rw [← (evo_comm H s).eq]
      noncomm_ring
    rw [← he]
    exact hh
  have hc : Continuous (evolution H) := continuous_iff_continuousAt.mpr fun s => (evo_deriv H s).continuousAt
  have hi : IntervalIntegrable (fun s => evolution H (t-s) * (B-H) * evolution H s) volume 0 t :=
    (((hc.comp (continuous_const.sub continuous_id)).mul continuous_const).mul hc).intervalIntegrable _ _
  rw [firstTerm, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi]
  have hz : evolution H 0 = 1 := by simp [evolution]
  simp only [F, sub_self, sub_zero, hz, one_mul, mul_one]
  erw [← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul]
  calc
    _ ≤ ‖K * evolution H t‖ + ‖evolution H t * K‖ := norm_sub_le _ _
    _ = 2 * ‖K‖ := by
      rw [CStarRing.norm_mul_mem_unitary K (evo_unitary h t),
        CStarRing.norm_mem_unitary_mul K (evo_unitary h t)]
      ring

noncomputable abbrev reidx : M ≃⋆ₐ[ℂ] Matrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℂ :=
  StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ ℂ Equiv.ulift.symm) (fun _ => rfl)
noncomputable abbrev mat : M ≃⋆ₐ[ℂ] A.{u} := reidx.trans Matrix.toEuclideanCLM
noncomputable def H (r : ℝ) : A.{u} := mat !![0, 0; 0, (r : ℂ)^2-1]
noncomputable def B (r : ℝ) : A.{u} := mat !![0, (r : ℂ); (r : ℂ), (r : ℂ)^2-1]
noncomputable def J : A.{u} := mat !![0, -1; 1, 0]
noncomputable def K (r : ℝ) : A.{u} := ((r : ℂ) / ((r : ℂ)^2-1)) • J
noncomputable def liftv (x : Fin 2 → ℂ) : V.{u} := WithLp.toLp 2 (fun i => x i.down)
noncomputable def v (r : ℝ) : V.{u} := liftv ![(r : ℂ), -1]
noncomputable def e (i : Fin 2) : V.{u} := EuclideanSpace.single (ULift.up i) 1

lemma mat_liftv (m : M) (x : Fin 2 → ℂ) : mat.{u} m (liftv x) = liftv (m.mulVec x) := by
  apply WithLp.ofLp_injective 2
  change ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ULift.{u} (Fin 2))) (reidx.{u} m) (liftv x)).ofLp = _
  rw [Matrix.ofLp_toEuclideanCLM]
  funext i
  change (∑ j : ULift.{u} (Fin 2), m i.down j.down * x j.down) = ∑ j : Fin 2, m i.down j * x j
  exact Fintype.sum_equiv (Equiv.ulift : ULift.{u} (Fin 2) ≃ Fin 2)
    (fun j => m i.down j.down * x j.down) (fun j => m i.down j * x j) (fun _ => rfl)

lemma H_self (r : ℝ) : IsSelfAdjoint (H.{u} r) := by
  change star (mat _) = mat _
  rw [← map_star]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma B_self (r : ℝ) : IsSelfAdjoint (B.{u} r) := by
  change star (mat _) = mat _
  rw [← map_star]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma bracket (r : ℝ) (hr : 2 ≤ r) : B.{u} r - H.{u} r = H.{u} r * K.{u} r - K.{u} r * H.{u} r := by
  have hr' : (r : ℂ)^2-1 ≠ 0 := by exact_mod_cast (show r^2-1 ≠ 0 by nlinarith)
  simp only [K, mul_smul_comm, smul_mul_assoc]
  simp only [H, B, J, ← map_mul, ← map_sub, ← map_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [div_mul_cancel₀ _ hr']
  field_simp [hr']
  ring

lemma Knorm (r : ℝ) (hr : 2 ≤ r) : ‖K.{u} r‖ ≤ (2/r) * ‖J.{u}‖ := by
  have hr0 : 0 < r := by linarith
  have hq : 0 < r^2-1 := by nlinarith
  have he : ((r : ℂ)^2-1) = ((r^2-1 : ℝ) : ℂ) := by push_cast; rfl
  rw [K, norm_smul, norm_div, he, Complex.norm_real, Complex.norm_real]
  simp only [Real.norm_eq_abs, abs_of_pos hr0, abs_of_pos hq]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (div_le_div_iff₀ hq hr0).mpr
  nlinarith

lemma e_eq (i : Fin 2) : e.{u} i = liftv (Pi.single i 1) := by
  apply WithLp.ofLp_injective 2
  funext j
  rcases j with ⟨j⟩
  by_cases h : j = i <;> simp [e, liftv, PiLp.single_apply, Pi.single_apply, h]

lemma decomp (r : ℝ) : v.{u} r = (r : ℂ) • e.{u} 0 - e.{u} 1 := by
  apply WithLp.ofLp_injective 2
  funext i
  rcases i with ⟨i⟩
  fin_cases i <;> simp [v, liftv, e]

lemma vnorm (r : ℝ) (hr : 0 ≤ r) : ‖v.{u} r‖ ≤ r+1 := by
  rw [decomp]
  refine (norm_sub_le _ _).trans_eq ?_
  simp [e, norm_smul, abs_of_nonneg hr]

lemma hv0 (r : ℝ) : H.{u} r (e.{u} 0) = (0 : ℂ) • e.{u} 0 := by
  rw [H, e_eq, mat_liftv]
  apply WithLp.ofLp_injective 2
  funext i
  rcases i with ⟨i⟩
  fin_cases i <;> simp [liftv, Matrix.mulVec, dotProduct]

lemma hv1 (r : ℝ) : H.{u} r (e.{u} 1) = ((r : ℂ)^2-1) • e.{u} 1 := by
  rw [H, e_eq, mat_liftv]
  apply WithLp.ofLp_injective 2
  funext i
  rcases i with ⟨i⟩
  fin_cases i <;> simp [liftv, Matrix.mulVec, dotProduct]

lemma bv (r : ℝ) : B.{u} r (v.{u} r) = (-1 : ℂ) • v.{u} r := by
  rw [B, v, mat_liftv]
  apply WithLp.ofLp_injective 2
  funext i
  rcases i with ⟨i⟩
  fin_cases i <;> simp [liftv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma exp_eigen (T : A.{u}) (x : V.{u}) (c : ℂ) (hc : T x = c • x) :
    NormedSpace.exp T x = Complex.exp c • x := by
  have hp (n : ℕ) : (T^n) x = c^n • x := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ', ih, hc, smul_smul, mul_comm]
  have hT := (ContinuousLinearMap.apply ℂ V.{u} x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T)
  have hC := ((ContinuousLinearMap.id ℂ ℂ).smulRight x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c)
  rw [← Complex.exp_eq_exp_ℂ] at hC
  exact HasSum.unique (by simpa [hp] using hT) (by simpa [mul_smul] using hC)

lemma evo_eigen (T : A.{u}) (x : V.{u}) (c : ℂ) (hc : T x = c • x) (t : ℝ) :
    evolution T t x = Complex.exp ((-Complex.I * (t : ℂ))*c) • x := by
  apply exp_eigen
  simp [hc, smul_smul]

noncomputable def δ : ℝ := ‖1 - Complex.exp (Complex.I * ((1/2 : ℝ) : ℂ))‖

lemma δpos : 0 < δ := by
  rw [δ, norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one]
  apply norm_pos_iff.mpr
  have h := Real.sin_pos_of_pos_of_lt_pi (x := (1/2 : ℝ)/2) (by norm_num) (by linarith [Real.pi_gt_three])
  positivity

lemma gap (r : ℝ) (hr : 1 ≤ r) : δ / 2 ≤ ‖evolution (H.{u} r) (1/2) - evolution (B.{u} r) (1/2)‖ := by
  let D := evolution (H.{u} r) (1/2) - evolution (B.{u} r) (1/2)
  change δ / 2 ≤ ‖D‖
  have he : (D (v r)).ofLp (ULift.up 0) = (1 - Complex.exp (Complex.I * ((1/2 : ℝ) : ℂ))) * (r : ℂ) := by
    have hcoef : -Complex.I * ((1/2 : ℝ) : ℂ) * (-1) = Complex.I * ((1/2 : ℝ) : ℂ) := by ring
    simp only [D, sub_apply, evo_eigen _ _ _ (bv r), hcoef]
    conv_lhs => arg 1; arg 1; rw [decomp]
    rw [map_sub, map_smul, evo_eigen _ _ _ (hv0 r), evo_eigen _ _ _ (hv1 r)]
    simp [v, liftv, e, sub_mul]
  have h := (PiLp.norm_apply_le (D (v r)) (ULift.up 0)).trans (D.le_opNorm (v r))
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ r), ← δ] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (vnorm r (by linarith)) (norm_nonneg D))
  have h'' := mul_le_mul_of_nonneg_left (show r+1 ≤ 2*r by linarith) (norm_nonneg D)
  apply (le_of_mul_le_mul_right _ (show 0 < r by linarith))
  nlinarith only [h', h'']

lemma no_const (C : ℝ) : ∃ r : ℝ,
    ¬ (sSup ((fun t : ℝ => ‖evolution (H.{u} r) t - evolution (B.{u} r) t‖) '' {t : ℝ | |t| < 1}) ≤
        C * sSup ((fun t : ℝ => ‖firstTerm (H.{u} r) (B.{u} r) t‖) '' {t : ℝ | |t| < 1})) := by
  let c := max C 0
  have hc : 0 ≤ c := le_max_right _ _
  let r := 2 + 8 * c * ‖J.{u}‖ / δ
  have hr : 2 ≤ r := le_add_of_nonneg_right (div_nonneg (by positivity) δpos.le)
  have hr0 : 0 < r := by linarith
  let S := (fun t : ℝ => ‖evolution (H.{u} r) t - evolution (B.{u} r) t‖) '' {t : ℝ | |t| < 1}
  let T := (fun t : ℝ => ‖firstTerm (H.{u} r) (B.{u} r) t‖) '' {t : ℝ | |t| < 1}
  refine ⟨r, ?_⟩
  change ¬ (sSup S ≤ C * sSup T)
  intro hST
  have hS : BddAbove S := by
    refine ⟨2, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    exact (norm_sub_le _ _).trans (by rw [CStarRing.norm_of_mem_unitary (evo_unitary (H_self r) t),
      CStarRing.norm_of_mem_unitary (evo_unitary (B_self r) t)]; norm_num)
  have hgap : δ/2 ≤ sSup S := (gap r (by linarith)).trans
    (le_csSup hS ⟨1/2, by norm_num, rfl⟩)
  have hTb : ∀ y ∈ T, y ≤ 2 * ‖K.{u} r‖ := by
    rintro _ ⟨t, _, rfl⟩
    exact first_bound _ _ _ (H_self r) (bracket r hr) t
  have hT0 : 0 ∈ T := ⟨0, by norm_num, by simp [firstTerm]⟩
  have hn : 0 ≤ sSup T := le_csSup ⟨_, hTb⟩ hT0
  have hT : sSup T ≤ 2 * ‖K.{u} r‖ := csSup_le ⟨_, hT0⟩ hTb
  have hi : δ/2 ≤ c * (2 * ((2/r) * ‖J.{u}‖)) := by
    calc
      δ/2 ≤ sSup S := hgap
      _ ≤ C * sSup T := hST
      _ ≤ c * sSup T := mul_le_mul_of_nonneg_right (le_max_left _ _) hn
      _ ≤ c * (2 * ((2/r) * ‖J.{u}‖)) :=
        mul_le_mul_of_nonneg_left (hT.trans (mul_le_mul_of_nonneg_left (Knorm r hr) (by norm_num))) hc
  have hbad := (le_div_iff₀ hr0).mp (show δ/2 ≤ (4*c*‖J.{u}‖)/r by
    convert hi using 1
    ring)
  have hh : δ * r = 2 * δ + 8 * c * ‖J.{u}‖ := by
    dsimp [r]
    field_simp [δpos.ne']
  nlinarith only [δpos, hbad, hh]

end OMA.UnitaryAux

open OMA.UnitaryAux

theorem OMA.solution : type_of% @OMA.S_mo_474279.main := by
  rintro ⟨C, hC⟩
  rcases no_const C with ⟨r, hr⟩
  apply hr
  exact hC V (H r) (B r) (H_self r) (B_self r)